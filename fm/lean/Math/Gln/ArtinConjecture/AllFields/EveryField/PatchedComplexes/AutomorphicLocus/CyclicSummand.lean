import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ResolvingSummand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.GoingDown
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteFreeModel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open CategoryTheory TensorProduct IsLocalRing
open ArtinAllFields.OperatorCalculus (tens RankAt)
open RankInduction₂ (Vec)
variable {R₀ R B Ω k ι : Type} {E : Type*} [CommRing R₀] [CommRing R] [CommRing B] [Algebra R B] [Field Ω] [Field k] [Fintype ι] [Ring E] {i j : ℤ}

theorem Kills.smul {Y : ArtinAllFields.OperatorCalculus.Cx R} {f : Y ⟶ Y} (h : Kills f i) (u : R) : Kills (u • f) i := fun x z => (LinearMap.range _).smul_mem u (h x z)

theorem Ext.alg {Y : ArtinAllFields.OperatorCalculus.Cx R₀} {Y' : ArtinAllFields.OperatorCalculus.Cx B} {a : E → (Y ⟶ Y)} {b : E → (Y' ⟶ Y')} {φ} (h : Ext a b φ) [al : Algebra R₀ B] (e : ∀ r, φ r = algebraMap R₀ B r) :
    ∃ e : ∀ i, B ⊗[R₀] Y.X i ≃ₗ[B] Y'.X i, (∀ i k x, (Y'.d i k).hom (e i x) = e k ((Y.d i k).hom.baseChange B x)) ∧
      ∀ T i x, ((b T).f i).hom (e i x) = e i (((a T).f i).hom.baseChange B x) := by
  obtain rfl : φ.toAlgebra = al := Algebra.algebra_ext _ _ e
  exact h.equiv

theorem kills_far {Y : ArtinAllFields.OperatorCalculus.Cx R} {u w : R} {r : ℤ →₀ ℕ} (h : RankAt (.id R) (w • 𝟙 Y) i (r i)) {f g : Y ⟶ Y} (k : i ∈ r.support → Kills (f ≫ (u • g)) i) :
    Kills (f ≫ g ≫ ((w * u) • 𝟙 Y)) i := by
  by_cases m : i ∈ r.support
  · simpa [Kills, smul_smul, mul_comm u] using (k m).smul w
  · obtain ⟨α, β, e⟩ := rank_zero.1 (Finsupp.notMem_support_iff.1 m ▸ h)
    simpa [Kills, smul_smul, mul_comm u] using Kills.left (f := w • 𝟙 Y) (j := i) (fun x z => ⟨α x, by rw [e, z]; simp⟩) (f ≫ (u • g))

theorem exists_finset [IsNoetherianRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} {r} (h : RankAt (.id R) (𝟙 Y) i r) {Z : Set (Y.X i)} (cyc : ∀ y ∈ Z, (Y.d i (i + 1)).hom y = 0) :
    ∃ σ : Finset (Y.X i), ↑σ ⊆ Z ∧ ∀ f : Y ⟶ Y, (∀ y ∈ σ, (f.f i).hom y ∈ (Y.d (i - 1) i).hom.range) → ∀ y ∈ Z, (f.f i).hom y ∈ (Y.d (i - 1) i).hom.range := by
  obtain ⟨a, b, s, t, h⟩ := FiniteFreeModel.rank_one h rfl
  obtain ⟨τ, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (s '' Z)).1 (IsNoetherian.noetherian _)
  obtain ⟨σ, le, rfl⟩ := Finset.subset_set_image_iff.1 sub
  refine ⟨σ, le, fun f k y m => ?_⟩
  have iff (y) (m : y ∈ Z) : s y ∈ (Y.d (i - 1) i).hom.range.comap ((f.f i).hom ∘ₗ t) ↔ (f.f i).hom y ∈ (Y.d (i - 1) i).hom.range := by
    rw [Submodule.mem_comap, LinearMap.comp_apply, ← h, cyc y m, map_zero, sub_zero, map_sub]
    exact Submodule.sub_mem_iff_left _ ⟨_, d_comm ..⟩
  refine (iff y m).1 (Submodule.span_le.2 ?_ (e.le (Submodule.subset_span ⟨y, m, rfl⟩)))
  exact Finset.forall_mem_image.2 fun y m => (iff y (le m)).2 (k y m)

theorem exists_scalar {Q : Type} [AddCommGroup Q] [Module R Q] (𝔮 : Ideal R) [𝔮.IsPrime] (c : ι → B) (m : ι → Q)
    (h : ∀ (𝔟 : Ideal B) [𝔟.IsPrime], 𝔟.under R ≤ 𝔮 → ∑ l, algebraMap B (Localization.AtPrime 𝔟) (c l) ⊗ₜ[R] m l = 0) : ∃ u ∉ 𝔮, ∑ l, c l ⊗ₜ[R] (u • m l) = 0 := by
  by_contra no
  obtain ⟨𝔟, _, le, dis⟩ := Ideal.exists_le_prime_disjoint (LinearMap.toSpanSingleton B _ (∑ l, c l ⊗ₜ[R] m l)).ker (𝔮.primeCompl.map (algebraMap R B)) <|
    Set.disjoint_right.2 fun _ ⟨u, n, e⟩ z => no ⟨u, n, by simpa [← e, Finset.smul_sum] using z⟩
  have := h 𝔟 fun u m => by_contra fun n => Set.disjoint_left.1 dis m ⟨u, n, rfl⟩
  obtain ⟨s, z⟩ := (IsLocalizedModule.eq_zero_iff 𝔟.primeCompl (AlgebraTensorModule.rTensor R Q (Algebra.linearMap B (Localization.AtPrime 𝔟))) (m := ∑ l, c l ⊗ₜ m l)).1 (by simpa)
  exact s.2 (le z)

variable (R₀ E) in
structure Fam where
  cx : ∀ {A : Type} [CommRing A], (R₀ →+* A) → ArtinAllFields.OperatorCalculus.Cx A
  op : ∀ {A : Type} [CommRing A] (x : R₀ →+* A), E → (cx x ⟶ cx x)
  hom : ∀ {A : Type} [CommRing A] (x : R₀ →+* A), ∃ f : E →+* End (cx x), ⇑f = op x
  iso : ∀ {A A' : Type} [CommRing A] [CommRing A'] (x : R₀ →+* A) (φ : A →+* A'), Ext (op x) (op (φ.comp x)) φ

variable (𝓒 : Fam R₀ E)

omit [Algebra R B] in
theorem Fam.to {x : R₀ →+* R} {x' : R₀ →+* B} (φ : R →+* B) (h : ∀ a, φ (x a) = x' a) : Ext (𝓒.op x) (𝓒.op x') φ := by
  obtain rfl : φ.comp x = x' := RingHom.ext h
  exact 𝓒.iso ..

def IsEig {Y : ArtinAllFields.OperatorCalculus.Cx R} (a : E → (Y ⟶ Y)) (j : ℤ) (θ : E → R) : Prop :=
  ∃ v : Vec Y j, ∀ T y, (Y.d j (j + 1)).hom y = 0 → v.ℓ (((a T).f j).hom y) = θ T * v.ℓ y

structure Fills (x : R₀ →+* R) (j : ℤ) (𝔮 : Ideal R) (c : ι → B) (T : ι → E) (I : Ideal B) (γ : B →+* Ω) (θ : E → Ω) : Prop where
  part : ∀ (𝔟 : Ideal B) [𝔟.IsPrime], 𝔟.under R ≤ 𝔮 → letI g := algebraMap B (Localization.AtPrime 𝔟)
    Nonempty (Split j (∑ l, g (c l) • 𝓒.op ((g.comp (algebraMap R B)).comp x) (T l)) (I.map g))
  prime : I.IsPrime
  le : (RingHom.ker γ).under R ≤ 𝔮
  height : (RingHom.ker γ).height ≤ I.height
  eig : ∃ x' : R₀ →+* Ω, (∀ a, γ (algebraMap R B (x a)) = x' a) ∧ IsEig (𝓒.op x') j θ
  ne : ∑ l, γ (c l) * θ (T l) ≠ 0

theorem exists_loc {C : Type} [CommRing C] (γ : B →+* C) (𝔟 : Ideal B) [𝔟.IsPrime] (h : ∀ b ∉ 𝔟, IsUnit (γ b)) :
    ∃ ψ : Localization.AtPrime 𝔟 →+* C, ∀ b, ψ (algebraMap _ _ b) = γ b := ⟨_, IsLocalization.lift_eq (M := 𝔟.primeCompl) fun b => h b.1 b.2⟩

namespace Fills
variable {𝓒} {x : R₀ →+* R} {𝔮 : Ideal R} {c : ι → B} {T : ι → E} {I : Ideal B} {γ : B →+* Ω} {θ : E → Ω} (h : Fills 𝓒 x j 𝔮 c T I γ θ)
include h

theorem eigen {C : Type} [CommRing C] {g : B →+* C} (s : Split j (∑ l, g (c l) • 𝓒.op ((g.comp (algebraMap R B)).comp x) (T l)) (I.map g)) (ψ : C →+* Ω) (e : ∀ b, ψ (g b) = γ b) :
    I.map g ≤ RingHom.ker ψ ∧ ∀ U y, ((𝓒.cx _).d j (j + 1)).hom y = 0 → ψ (s.ℓ (((𝓒.op _ U).f j).hom y)) = θ U * ψ (s.ℓ y) := by
  obtain ⟨x', k, v, eig⟩ := h.eig
  exact s.eigen (𝓒.to ψ fun a => (e _).trans (k a)) v eig (by simpa only [e] using h.ne)

theorem vec {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ω : Λ →+* Ω} (inj : Function.Injective ω) (γ₀ : B →+* Λ) (θ₀ : E → Λ) (eγ : ∀ b, ω (γ₀ b) = γ b)
    (eθ : ∀ U, ω (θ₀ U) = θ U) (un : ∀ a ∉ 𝔮, IsUnit (γ₀ (algebraMap R B a))) (ρ : Λ →+* k) (x' : R₀ →+* k) (ex : ∀ a, ρ (γ₀ (algebraMap R B (x a))) = x' a) :
    ∃ (c : ι → k) (v : Vec (𝓒.cx x') j), v.IsProj (∑ l, c l • 𝓒.op x' (T l)) ∧ ∀ U, v.val (𝓒.op x' U) = ρ (θ₀ U) := by
  obtain ⟨ψ, e⟩ := exists_loc γ₀ ((maximalIdeal Λ).comap γ₀) fun _ => not_not.1
  obtain ⟨s⟩ := h.part ((maximalIdeal Λ).comap γ₀) fun a m => by_contra fun n => m (un a n)
  obtain ⟨le, k⟩ := h.eigen s (ω.comp ψ) (by simp [e, eγ])
  obtain ⟨v, pr, val⟩ := s.vec (𝓒.to (x' := x') (ρ.comp ψ) (by simp [e, ex])) fun a m => by simp [(map_eq_zero_iff ω inj).1 (le m)]
  refine ⟨_, v, pr, fun U => (val U).trans (congrArg ρ (inj ((k U _ s.cyc).trans ?_)))⟩
  rw [(RingHom.sub_mem_ker_iff _).1 (le s.one), map_one, mul_one, eθ]

variable [IsNoetherianRing B]

theorem eq_ker : I = RingHom.ker γ := by
  have := RingHom.ker_isPrime γ
  have := h.prime
  obtain ⟨ψ, e⟩ := exists_loc γ (RingHom.ker γ) fun _ => Ne.isUnit
  have le : I ≤ RingHom.ker γ := fun b m => (e b).symm.trans ((h.eigen (h.part _ h.le).some ψ e).1 (Ideal.mem_map_of_mem _ m))
  exact le.eq_of_not_lt fun lt => (Ideal.height_strict_mono_of_isPrime lt).not_ge h.height

theorem kills (𝔟 : Ideal B) [𝔟.IsPrime] (le : 𝔟.under R ≤ 𝔮) {U} (z : i ≠ j ∨ θ U = 0) : letI g := algebraMap B (Localization.AtPrime 𝔟)
    Kills (𝓒.op _ U ≫ ∑ l, g (c l) • 𝓒.op ((g.comp (algebraMap R B)).comp x) (T l)) i := by
  obtain ⟨s⟩ := h.part 𝔟 le
  obtain ne | rfl := ne_or_eq i j
  · exact (s.kills i ne).left _
  refine fun y cy => s.bounds (x := ((𝓒.op _ U).f i).hom y) (by rw [d_comm, cy, map_zero]) ?_
  by_cases l : I ≤ 𝔟
  · obtain ⟨ψ, e⟩ := exists_loc γ 𝔟 fun b n => Ne.isUnit fun z => n (l (h.eq_ker.ge z))
    have : RingHom.ker ψ ≤ I.map (algebraMap _ _) := (IsLocalization.map_comap 𝔟.primeCompl _ _).ge.trans (Ideal.map_mono fun b m => h.eq_ker.ge ((e b).symm.trans m))
    exact this (((h.eigen s ψ e).2 U y cy).trans (by rw [z.neg_resolve_left rfl, zero_mul]))
  · exact (IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime 𝔟) l).ge trivial

variable [IsNoetherianRing R] [Module.Flat R B] [𝔮.IsPrime] {κ : B →+* k}

theorem degree {r} (fin : RankAt (.id R) (𝟙 (𝓒.cx x)) i r) {t : ι → k} (ne : ∑ l, κ (c l) * t l ≠ 0) : ∃ a : ι → R, ∑ l, κ (algebraMap R B (a l)) * t l ≠ 0 ∧
    ∃ u ∉ 𝔮, ∀ U, i ≠ j ∨ θ U = 0 → Kills (𝓒.op x U ≫ (u • ∑ l, a l • 𝓒.op x (T l))) i := by
  obtain ⟨σ, le, gen⟩ := exists_finset fin (Z := {z | ∃ U y, (i ≠ j ∨ θ U = 0) ∧ ((𝓒.cx x).d i (i + 1)).hom y = 0 ∧ z = ((𝓒.op x U).f i).hom y})
    fun _ ⟨U, y, _, z, e⟩ => by rw [e, d_comm, z, map_zero]
  obtain ⟨Q, q, ex⟩ : ∃ (Q : ModuleCat.{0} R) (q : (𝓒.cx x).X i →ₗ[R] Q), Function.Exact ((𝓒.cx x).d (i - 1) i).hom q := ⟨.of R (_ ⧸ _), _, LinearMap.exact_map_mkQ_range _⟩
  choose u nu z using fun y : σ => exists_scalar 𝔮 c (fun l => q (((𝓒.op x (T l)).f i).hom y)) fun 𝔟 _ l => by
    obtain ⟨U, y, z, cy, eq⟩ := le y.2
    obtain ⟨e, d, o⟩ := (𝓒.iso x ((algebraMap B (Localization.AtPrime 𝔟)).comp (algebraMap R B))).alg fun _ => rfl
    obtain ⟨w, k⟩ := h.kills 𝔟 l z (e i (1 ⊗ₜ y)) (by simp [d, cy])
    obtain ⟨w, rfl⟩ := (e _).surjective w
    have z : q.baseChange _ (((𝓒.cx x).d (i - 1) i).hom.baseChange _ w) = 0 := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ex.linearMap_comp_eq_zero]; simp
    simpa [d, o, z, sum_f, eq, smul_tmul', -algebraMap_smul] using congrArg (fun y => q.baseChange _ ((e i).symm y)) k.symm
  obtain ⟨a, k, ne⟩ := flat_rel _ z ne
  refine ⟨a, ne, ∏ y, u y, 𝔮.primeCompl.prod_mem fun y _ => nu y, fun U z y cy =>
    gen ((∏ y, u y) • ∑ l, a l • 𝓒.op x (T l)) (fun y m => (ex _).1 ?_) _ ⟨U, y, z, cy, rfl⟩⟩
  obtain ⟨w, e⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ ⟨y, m⟩)
  rw [e]
  simpa [sum_f, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm, mul_assoc] using congrArg (w • ·) (k ⟨y, m⟩)

theorem alone (fin : ∀ i, ∃ r, RankAt (.id R) (𝟙 (𝓒.cx x)) i r) (χ : E →+* k) (ne : ∑ l, κ (c l) * χ (T l) ≠ 0)
    (sc : ∀ a : R, ∃ U, 𝓒.op x U = a • 𝟙 _ ∧ χ U = κ (algebraMap R B a)) (Δ : Finset ℤ) :
    ∃ V, χ V ≠ 0 ∧ ∃ u ∉ 𝔮, ∀ i ∈ Δ, ∀ U, i ≠ j ∨ θ U = 0 → Kills (𝓒.op x U ≫ (u • 𝓒.op x V)) i := by
  choose s hs hχ using sc
  obtain ⟨f, hf⟩ := 𝓒.hom x
  induction Δ using Finset.induction with
  | empty => exact ⟨1, by simp, 1, 𝔮.primeCompl.one_mem, nofun⟩
  | insert i Δ _ ih =>
    obtain ⟨V, nV, u, nu, k⟩ := ih
    obtain ⟨a, na, w, nw, k'⟩ := h.degree (fin i).choose_spec ne
    obtain ⟨V', nV', e⟩ : ∃ V', χ V' ≠ 0 ∧ 𝓒.op x V' = ∑ l, a l • 𝓒.op x (T l) := ⟨∑ l, s (a l) * T l, by simpa [hχ] using na, by
      have sm (a : R) : f (s a) = a • 1 := hf ▸ hs a
      simp only [← hf, map_sum, map_mul, sm, smul_one_mul]⟩
    have mul (V V') : 𝓒.op x (V * V') = 𝓒.op x V' ≫ 𝓒.op x V := hf ▸ f.map_mul V V'
    rw [← e] at k'
    by_cases ij : i = j
    · refine ⟨V * V', by simp [nV, nV'], u * w, 𝔮.primeCompl.mul_mem nu nw, fun i' m U z => ?_⟩
      obtain rfl | n := eq_or_ne i' i
      · simpa [mul, smul_smul, mul_comm w] using (k' U z).right (u • 𝓒.op x V)
      · simpa [mul, smul_smul, mul_comm w] using (k i' (Finset.mem_of_mem_insert_of_ne m n) (V' * U) (.inl (ij ▸ n))).smul w
    · refine ⟨V' * V, by simp [nV, nV'], u * w, 𝔮.primeCompl.mul_mem nu nw, fun i' m U z => ?_⟩
      obtain rfl | m := Finset.mem_insert.1 m
      · simpa [mul, smul_smul, mul_comm w] using (k' (V * U) (.inl ij)).smul u
      · simpa [mul, smul_smul, mul_comm w] using (k i' m U z).right (w • 𝓒.op x V')

end ArtinAllFields.EF.Sh.AutomorphicLocus.Fills
