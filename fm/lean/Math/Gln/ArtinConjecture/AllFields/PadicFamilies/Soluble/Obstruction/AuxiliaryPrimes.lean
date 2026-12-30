import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.SL.SolubleObstruction
open ArtinSoluble ArtinSoluble.CA Gal Framed IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {α β ι R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
open Filter

theorem exists_word {G : Type} [Group G] (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (γ : α → G) {g : G} (h : g ∈ Subgroup.closure (Set.range γ) ⊔ N) :
    ∃ w : List α, (w.map γ).prod⁻¹ * g ∈ N := by
  have : QuotientGroup.mk' N g ∈ (Subgroup.closure (Set.range γ)).map (QuotientGroup.mk' N) := by
    rwa [← Subgroup.mem_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  rw [MonoidHom.map_closure, ← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid_of_finite, ← MonoidHom.map_mclosure, ← FreeMonoid.mrange_lift] at this
  obtain ⟨_, ⟨w, rfl⟩, e⟩ := this
  exact ⟨w.toList, FreeMonoid.lift_apply γ w ▸ QuotientGroup.eq.1 e⟩

theorem finite_pow [IsCNL R] [h : Finite (ResidueField R)] (a : ℕ) : Finite (R ⧸ maximalIdeal R ^ a) :=
  have : Finite (R ⧸ maximalIdeal R) := h
  Ideal.finite_quotient_pow (IsNoetherian.noetherian _) a

theorem exists_ultrafilter_limit₂ [IsCNL R] [Finite (ResidueField R)] (U : Ultrafilter α) (s : α → R) : ∃ b, ∀ a : ℕ, ∀ᶠ i in U, s i - b ∈ maximalIdeal R ^ a := by
  have (a : ℕ) : ∃ b, ∀ᶠ i in U, s i - b ∈ maximalIdeal R ^ a := by
    have := finite_pow (R := R) a
    obtain ⟨⟨b⟩, h⟩ := (U.eventually_exists_iff (P := fun b i => Ideal.Quotient.mk (maximalIdeal R ^ a) (s i) = b)).1 (.of_forall fun _ => ⟨_, rfl⟩)
    exact ⟨b, h.mono fun _ => Ideal.Quotient.eq.1⟩
  choose b h using this
  obtain ⟨L, e⟩ := IsPrecomplete.prec' (I := maximalIdeal R) b fun {a c} le => by
    obtain ⟨i, x, y⟩ := ((h a).and (h c)).exists
    simpa [SModEq.sub_mem] using sub_mem (Ideal.pow_le_pow_right le y) x
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at e
  exact ⟨L, fun a => (h a).mono fun i m => by simpa using add_mem m (e a)⟩

theorem geom_mem {O : Type} [Ring O] [Algebra R O] {I : Ideal R} {p : ℕ} (hp : (p : R) ∈ I) {u : O} (hu : u - 1 ∈ I • (⊤ : Submodule R O)) (k : ℕ) :
    ∑ i ∈ .range (p ^ k), u ^ i ∈ I ^ k • (⊤ : Submodule R O) := by
  have mul {J : Ideal R} {a b : O} (ha : a ∈ J • (⊤ : Submodule R O)) (hb : b ∈ I • (⊤ : Submodule R O)) : a * b ∈ (J * I) • (⊤ : Submodule R O) :=
    Submodule.smul_induction_on ha (fun r hr a _ => Submodule.smul_induction_on hb (fun s hs b _ => by
      rw [smul_mul_smul_comm]; exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) trivial) fun _ _ x y => by rw [mul_add]; exact add_mem x y)
      fun _ _ x y => by rw [add_mul]; exact add_mem x y
  have e (m q : ℕ) : ∑ i ∈ .range (m * q), u ^ i = (∑ i ∈ .range m, u ^ i) * ∑ j ∈ .range q, u ^ (m * j) := by
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add_one, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add, add_right_inj]; simp [Finset.sum_mul, ← pow_add, add_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, e]
    have (m : ℕ) : u ^ m - 1 ∈ I • (⊤ : Submodule R O) := by simpa [geom_sum_mul] using mul (J := ⊤) (a := ∑ i ∈ .range m, u ^ i) (by simp) hu
    refine mul ih ?_
    simpa [Nat.cast_smul_eq_nsmul] using
      add_mem (sum_mem (t := .range p) fun j _ => this (p ^ k * j)) (Submodule.smul_mem_smul hp (Submodule.mem_top (x := (1 : O))))

variable (S : F.Lev) in
structure PSm (z : F.G → α) : Prop where
  sm : IsLocallyConstantOfLevel S.set z
  pow : ∀ g, ∀ᶠ k in atTop, ∀ a b, z (a * (g ^ p ^ k * b)) = z (a * b)

variable {S : F.Lev} in
theorem PSm.comp₂ {z : F.G → α} {z' : F.G → β} (h : PSm S z) (h' : PSm S z') (f : α → β → ι) : PSm S fun g => f (z g) (z' g) :=
  ⟨h.1.comp₂ h'.1 f, fun g => ((h.2 g).and (h'.2 g)).mono fun _ e a b => congrArg₂ f (e.1 a b) (e.2 a b)⟩

variable (S : F.Lev)
theorem exists_words : ∃ (σ : Type) (_ : Fintype σ) (γ : σ → F.G), ∀ {α : Type} {z : F.G → α}, PSm S z → ∀ g, ∃ w : List σ, z (w.map γ).prod = z g := by
  obtain ⟨s, hs, H⟩ := exists_generators (K := F.K) S.isLevel.1
  refine ⟨s, inferInstance, fun i => ⟨i, hs _ i.2⟩, fun {α z} h g => ?_⟩
  let N : Subgroup F.G :=
    { carrier := {u | ∀ a b, z (a * (u * b)) = z (a * b)}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv a b => by rw [mul_assoc, hu, hv]
      inv_mem' := fun {u} hu a b => by rw [← hu, mul_inv_cancel_left] }
  have nN : N.Normal := ⟨fun u hu g a b => by simpa [mul_assoc] using hu (a * g) (g⁻¹ * b)⟩
  obtain ⟨V, hV⟩ := (h.1.mul S.isLevel.1.1).1
  have mem (u hu) : u ∈ N := fun a b => mul_assoc a u b ▸ congrFun (hV u hu a) b
  have := N.quotient_finite_of_isOpen (Subgroup.isOpen_mono (H₁ := V.toSubgroup.subgroupOf F.G) (fun u hu => mem u (.inl hu)) (V.isOpen'.preimage continuous_subtype_val))
  obtain ⟨k, hk⟩ := IsPGroup.exists_card_eq (p := p) (G := F.G ⧸ N)
    (QuotientGroup.forall_mk.2 fun g => (h.2 g).exists.imp fun _ e => (QuotientGroup.eq_one_iff _).2 e)
  have op := Subgroup.isOpen_mono (H₂ := N.map F.G.subtype) (H₁ := V.toSubgroup ⊓ F.G) (fun u hu => ⟨⟨u, hu.2⟩, mem _ (.inl hu.1), rfl⟩) (V.isOpen'.inter F.K.isOpen)
  have e := H ⟨_, op⟩
    ⟨op, Subgroup.map_subtype_le _, by rintro g hg _ ⟨u, hu, rfl⟩; exact ⟨_, nN.conj_mem u hu ⟨g, hg⟩, rfl⟩, k, fun g hg => hk ▸ ⟨_, N.pow_index_mem ⟨g, hg⟩, rfl⟩⟩
    fun w hw u hu => ⟨⟨u, hu.2⟩, mem _ (.inr ⟨w, hw, hu.1⟩), rfl⟩
  obtain ⟨w, hw⟩ := exists_word N (fun i : s => ⟨i, hs _ i.2⟩) (g := g) (by
    rw [← Subgroup.mem_map_iff_mem F.G.subtype_injective, Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]
    simpa [Function.comp_def] using e.ge g.2)
  exact ⟨w, by simpa only [mul_one, mul_inv_cancel_left] using (hw (w.map fun i : s => (⟨i, hs _ i.2⟩ : F.G)).prod 1).symm⟩

variable [Fintype ι] [DecidableEq ι]

structure IsSys [IsLocalRing R] (A : F.G → Matrix ι ι R) (z : F.G → ι → M) : Prop where
  sm : IsLocallyConstantOfLevel S.set z
  one : ∀ g i k, (A g - 1) i k ∈ maximalIdeal R
  mul : ∀ g, ∃ b : ι → M, ∀ h i, z (g * h) i = b i + ∑ k, A g i k • z h k

theorem mem_smul_top {I : Ideal R} {A : Matrix ι ι R} (h : ∀ i k, A i k ∈ I) : A ∈ I • (⊤ : Submodule R (Matrix ι ι R)) := by
  rw [A.matrix_eq_sum_single]
  exact sum_mem fun i _ => sum_mem fun k _ => by simpa using Submodule.smul_mem_smul (h i k) (Submodule.mem_top (x := Matrix.single i k (1 : R)))

variable (R) in
theorem eventually_pow [IsLocalRing R] [Finite R] : ∀ᶠ k in atTop, maximalIdeal R ^ k = ⊥ := by
  obtain ⟨m, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 inferInstance
  exact (eventually_ge_atTop m).mono fun _ l => pow_eq_zero_of_le l e

variable {S} in
theorem IsSys.psm [IsLocalRing R] [Finite R] {A : F.G → Matrix ι ι R} {z : F.G → ι → M} (h : IsSys S A z) (hp : (p : R) ∈ maximalIdeal R) : PSm S z := by
  choose b hb using h.mul
  refine ⟨h.sm, fun g => (eventually_pow R).mono fun k e a c => funext fun i => ?_⟩
  have z0 := geom_mem (u := A g) hp (mem_smul_top (A := A g - 1) (h.one g)) k
  rw [e, Submodule.bot_smul, Submodule.mem_bot] at z0
  have (m : ℕ) : ∀ i, z (g ^ m * c) i = z c i + ∑ k, (∑ j ∈ .range m, A g ^ j) i k • (z (g * c) k - z c k) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro i
      rw [pow_succ', mul_assoc, hb, geom_sum_succ]
      simp only [ih, smul_add, Finset.sum_add_distrib, ← add_assoc, ← hb, Matrix.add_apply, add_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      rw [Finset.sum_comm]
      simp [Matrix.one_apply]; abel
  simp [hb a, this, z0]

variable (ι) in
theorem exists_foxDerivative : ∃ (P σ : Type) (_ : CommRing P) (_ : IsNoetherianRing P) (_ : Fintype σ) (u : Bool → F.G → ι → σ → P),
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [Finite R], (p : R) ∈ maximalIdeal R → ∀ A : Bool → F.G → Matrix ι ι R,
    (∀ e g i k, (A e g - 1) i k ∈ maximalIdeal R) → ∃ f : P →+* R, ∀ e {M : Type} [AddCommGroup M] [Module R M] {z : F.G → ι → M}, IsSys S (A e) z →
      ∃ v : σ → M, ∀ g i, z g i = ∑ c, f (u e g i c) • v c := by
  classical
  obtain ⟨σ, _, γ, H⟩ := exists_words S
  have (g : F.G) : ∃ U : Ultrafilter (List σ), ∀ {α : Type} {z : F.G → α}, PSm S z → ∀ᶠ w : List σ in U, z (w.map γ).prod = z g := by
    let f : Filter (List σ) := ⟨{s | ∃ z : F.G → Prop, PSm S z ∧ z g ∧ ∀ w : List σ, z (w.map γ).prod → w ∈ s}, ⟨fun _ => True, ⟨.const _, by simp⟩, by simp⟩,
      fun ⟨z, a, b, c⟩ l => ⟨z, a, b, fun w h => l (c w h)⟩, fun ⟨z, a, b, c⟩ ⟨z', a', b', c'⟩ => ⟨_, a.comp₂ a' And, ⟨b, b'⟩, fun w h => ⟨c w h.1, c' w h.2⟩⟩⟩
    have : f.NeBot := forall_mem_nonempty_iff_neBot.1 fun s ⟨z, a, b, c⟩ => (H a g).imp fun w e => c w (e.mpr b)
    exact ⟨.of f, fun {_ z} h => Ultrafilter.of_le f ⟨_, h.comp₂ h fun a _ => a = z g, rfl, fun _ => id⟩⟩
  choose U hU using this
  let P := MvPowerSeries (Bool × σ × ι × ι) ℤ_[p]
  have : IsCNL P := {}
  have : Finite (ResidueField P) := by
    have : IsLocalHom (MvPowerSeries.constantCoeff : P →+* ℤ_[p]) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
    exact .of_injective _ (PadicInt.residueField.injective.comp (ResidueField.map (MvPowerSeries.constantCoeff : P →+* ℤ_[p])).injective)
  obtain ⟨D, nil, cons⟩ : ∃ D : Bool → List σ → ι → Option σ × ι → P, (∀ e i c, D e [] i c = if c = (none, i) then 1 else 0) ∧
      ∀ e s w i c, D e (s :: w) i c = (if c = (some s, i) then 1 else 0) + ∑ k, (.X (e, s, i, k) + if i = k then 1 else 0) * D e w k c :=
    ⟨fun e => List.foldr (fun s d i c => (if c = (some s, i) then 1 else 0) + ∑ k, (.X (e, s, i, k) + if i = k then 1 else 0) * d k c)
      fun i c => if c = (none, i) then 1 else 0, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  choose u hu using fun e g i c => exists_ultrafilter_limit₂ (U g) fun w => D e w i c
  refine ⟨P, _, inferInstance, inferInstance, inferInstance, u, fun {R} _ _ _ hp A one => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : P →+* R, ∀ a, f (.X a) = (A a.1 (γ a.2.1) - 1) a.2.2.1 a.2.2.2 := by
    obtain ⟨m, e⟩ := (eventually_pow R).exists
    let := ((ZMod.castHom (ringChar.dvd (R := R) (x := p ^ m) (by simpa [e] using Ideal.pow_mem_pow hp m)) R).comp (PadicInt.toZModPow m)).toAlgebra
    obtain ⟨f, h⟩ := exists_eval (R := ℤ_[p]) (maximalIdeal R) _ fun a : Bool × σ × ι × ι => one a.1 (γ a.2.1) a.2.2.1 a.2.2.2
    exact ⟨f, h⟩
  obtain ⟨m, le⟩ := (finite_quotient_iff (I := RingHom.ker f)).1 (.of_injective _ f.kerLift_injective)
  refine ⟨f, fun e M _ _ z h => ?_⟩
  choose b hb using h.mul
  refine ⟨fun c => c.1.elim (z 1) (fun s => b (γ s)) c.2, fun g i => ?_⟩
  obtain ⟨w, a, c⟩ := ((hU g (h.psm hp)).and (eventually_all.2 fun c => hu e g i c m)).exists
  simp only [← a, ← fun x => (RingHom.sub_mem_ker_iff f).1 (le (c x))]
  clear a c
  induction w generalizing i with
  | nil => simp [nil]
  | cons s w ih =>
    simp only [List.map_cons, List.prod_cons, hb, ih, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp [cons, hf, Matrix.one_apply, add_smul, Finset.sum_add_distrib, Finset.sum_smul, mul_smul]

variable (ι) in
def Detects (V : Set (Place p)) : Prop := ∀ {R M : Type} [CommRing R] [IsLocalRing R] [Finite R] [AddCommGroup M] [Module R M], (p : R) ∈ maximalIdeal R →
  ∀ {A B : F.G → Matrix ι ι R} {x : F.G → ι → R} {y : F.G → ι → M}, IsSys S A x → IsSys S B y →
    (∀ w ∈ V, w ∉ S → w.D ≤ F.G → ∀ g : F.G, w.IsFrob F.G g → ∑ i, x g i • y g i = 0) → ∀ g, F.ε g = 1 → ∑ i, x g i • y g i = 0

theorem eventually_aux : ∀ᶠ V in big F, Detects ι S V.set := by
  classical
  intro 𝒮 rich
  obtain ⟨P, σ, _, _, _, u, H⟩ := exists_foxDerivative ι S
  let q (a : {w // w ∈ 𝒮 ∧ Fresh w S} × F.G) (d c : σ) : P := ∑ i, u true (a.2 * frob a.1.1 * a.2⁻¹) i c * u false (a.2 * frob a.1.1 * a.2⁻¹) i d
  obtain ⟨t, sub, span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := P) (q '' .univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨t, -, rfl⟩ := Finset.subset_set_image_iff.1 sub
  refine ⟨t.image (·.1.1), Finset.forall_mem_image.2 fun a _ => ⟨a.1.2.1, a.1.2.2.deep⟩, fun V _ le R M _ _ _ _ _ hp A B x y hx hy z g ε => ?_⟩
  obtain ⟨f, hf⟩ := H hp (cond · A B) (Bool.forall_bool.2 ⟨hy.one, hx.one⟩)
  obtain ⟨v, ev⟩ := hf true hx
  obtain ⟨v', ev'⟩ := hf false hy
  let L : (σ → σ → P) →ₛₗ[f] M := ⟨⟨fun a => ∑ d, (∑ c, f (a d c) * v c) • v' d, fun _ _ => by simp [add_mul, add_smul, Finset.sum_add_distrib]⟩,
    fun _ _ => by simp [Finset.smul_sum, smul_smul, Finset.mul_sum, mul_assoc]⟩
  have eL (a) : L (q a) = ∑ i, x (a.2 * frob a.1.1 * a.2⁻¹) i • y (a.2 * frob a.1.1 * a.2⁻¹) i := by
    simp only [ev', Finset.smul_sum, smul_smul]
    refine .trans (Finset.sum_congr rfl fun d _ => ?_) Finset.sum_comm
    simp only [← Finset.sum_smul, q, ev, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [smul_eq_mul, mul_right_comm]
  have ker : Submodule.span P (q '' .univ) ≤ LinearMap.ker L := span.le.trans <| Submodule.span_le.2 <| Finset.forall_mem_image.2 fun a ha =>
    (eL a).trans <| z (a.2.1 • a.1.1.place) (V.isLevel.1.1 _ a.2.2 _ (V.mem_primes.1 (le (Finset.mem_image_of_mem _ ha))))
      (fun h => a.1.2.2.1 (S.mem_primes.2 ((S.isLevel.1.1.smul_mem_iff a.2.2).1 h)))
      (fun d hd => by simpa [mul_assoc] using mul_mem (mul_mem a.2.2 (a.1.2.2.split (Place.Aux.mem_D_smul.1 hd))) (inv_mem a.2.2)) _
      ((isFrob_frob _).conj fun _ => by rw [mul_mem_cancel_right (inv_mem a.2.2), mul_mem_cancel_left a.2.2])
  by_contra ne
  have sm := hx.sm.comp₂ hy.sm fun x y => ∑ i, x i • y i
  obtain ⟨w, a, b, h, c⟩ := rich S {g | ∃ h, ∑ i, x (h * g * h⁻¹) i • y (h * g * h⁻¹) i ≠ 0}
    ⟨by rw [Set.setOf_exists]; exact isOpen_iUnion fun h => (sm.isLocallyConstant {0}ᶜ).preimage (IsTopologicalGroup.continuous_conj h),
      fun g ⟨h, e⟩ k => ⟨h * k⁻¹, by simpa [mul_assoc] using e⟩,
      fun g ⟨h, e⟩ k hk => ⟨h, mul_assoc h g k ▸ (congrFun ((sm.mul S.isLevel.1.1).1.unr hk (h * g)) h⁻¹).trans_ne e⟩, g, ⟨1, by simpa using ne⟩, ε⟩
  exact c ((eL (⟨w, a, b⟩, h)).symm.trans (ker (Submodule.subset_span ⟨_, trivial, rfl⟩)))

end ArtinAllFields.SL.SolubleObstruction
