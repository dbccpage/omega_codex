import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
namespace ArtinAllFields.EF.Rat.ThinPolynomials.HartogsFormExtension
open CategoryTheory IsLocalRing RankInduction₂
open ArtinAllFields.OperatorCalculus (tens)
open MonoidAlgebra (single)
variable {P Ω : Type*} [Monoid P] {U R : Type} [CommRing U] [CommRing R] {x : U →+* R} {Y : ArtinAllFields.OperatorCalculus.Cx U} {j : ℤ} {k : ℕ} {𝔮 : Ideal U} {v : P → R}

theorem of_rankAt {f : Y ⟶ Y} {r} (h : ArtinAllFields.OperatorCalculus.RankAt (.id U) f j r) : ∃ (a : _ →ₗ[U] _) (b : _ →ₗ[U] _) (s : _ →ₗ[U] Fin r → U) (t : _ →ₗ[U] _),
    t ∘ₗ s = (f.f j).hom - (Y.d (j - 1) j).hom ∘ₗ a - b ∘ₗ (Y.d j (j + 1)).hom := by
  obtain ⟨_, ⟨u, rfl⟩, a, b, s, t, m⟩ := h
  rw [show RingHom.ker (RingHom.id U) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at m
  exact ⟨u⁻¹.val • a.hom, u⁻¹.val • b.hom, s.hom, u⁻¹.val • t.hom, LinearMap.ext fun x => by simpa [smul_sub, smul_smul] using congrArg (u⁻¹.val • ·.hom x) m.symm⟩

theorem exists_matrix {u r} (h : Sh.Betti u Y r) (un : IsUnit (x u)) (c : Vec ((tens x).cx.obj Y) j) : letI := x.toAlgebra
    ∃ M : (Y ⟶ Y) → Module.End U (Fin (r j) → U), ∀ g g' : Y ⟶ Y, ∃ L : _ →ₗ[U] R, ∀ f, c.val ((tens x).cx.map (g' ≫ f ≫ g)) = L (M f) := by
  let := x.toAlgebra
  obtain ⟨v, ℓ, cy, co, va⟩ := ThetaCoefficients.exists_pair c
  obtain ⟨k, h⟩ := h j
  obtain ⟨a, b, s, t, e⟩ := of_rankAt h
  obtain ⟨w, hw⟩ : IsUnit (algebraMap U R (u ^ k)) := by rw [map_pow]; exact un.pow k
  replace e (y) (z : (Y.d j (j + 1)).hom.baseChange R y = 0) : t.baseChange R (s.baseChange R y) = w.val • y - (Y.d (j - 1) j).hom.baseChange R (a.baseChange R y) := by
    rw [hw, algebraMap_smul]; simpa [LinearMap.baseChange_comp, z] using congrArg (LinearMap.baseChange R · y) e
  have key (v) (ℓ : _ →ₗ[R] R) (cy : (Y.d j (j + 1)).hom.baseChange R v = 0) (co : ∀ y, ℓ ((Y.d (j - 1) j).hom.baseChange R y) = 0) :
      ∃ L : Module.End U (Fin (r j) → U) →ₗ[U] R, ∀ f : Y ⟶ Y, ℓ ((f.f j).hom.baseChange R v) = L (s ∘ₗ (f.f j).hom ∘ₗ t) := by
    obtain ⟨L, hL⟩ : ∃ L : Module.End U (Fin (r j) → U) →ₗ[U] R, ∀ m, L m = ℓ (t.baseChange R (m.baseChange R (s.baseChange R v))) :=
      ⟨⟨⟨fun m => ℓ (t.baseChange R (m.baseChange R (s.baseChange R v))), by simp⟩, by simp⟩, fun _ => rfl⟩
    refine ⟨w⁻¹.val • w⁻¹.val • L, fun f => ?_⟩
    simp only [LinearMap.smul_apply, hL, LinearMap.baseChange_comp, LinearMap.comp_apply, e v cy]
    rw [e _ (by rw [ThetaCoefficients.d_comm]; simp [cy, ThetaCoefficients.dd])]; simp [← ThetaCoefficients.d_comm, co]
  refine ⟨fun f => s ∘ₗ (f.f j).hom ∘ₗ t, fun g g' => ?_⟩
  simpa only [va, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.baseChange_comp, LinearMap.comp_apply] using
    key ((g'.f j).hom.baseChange R v) (ℓ ∘ₗ (g.f j).hom.baseChange R) (by rw [ThetaCoefficients.d_comm, cy, map_zero]) fun y => by rw [LinearMap.comp_apply, ← ThetaCoefficients.d_comm, co]

theorem exists_coefs {u r} (h : Sh.Betti u Y r) (un : IsUnit (x u)) {Z : ArtinAllFields.OperatorCalculus.Cx R} (e : Z ≅ (tens x).cx.obj Y) {op : Ω → (Z ⟶ Z)}
    (nat : ∀ T, ∃ f, op T ≫ e.hom = e.hom ≫ (tens x).cx.map f) (c : Vec Z j) : ∃ (k : ℕ) (α : Fin k → Ω → Ω → R),
    ∀ T, ∃ t : Fin k → U, ∀ F F', c.val (op F' ≫ op T ≫ op F) = ∑ i, x (t i) * α i F F' := by
  let := x.toAlgebra
  choose f nat using nat
  obtain ⟨c', hc⟩ := InductionComplexes.vec_iso c e
  obtain ⟨M, H⟩ := exists_matrix h un c'
  choose L H using H
  obtain ⟨k, s, top⟩ := Module.Finite.exists_fin (R := U) (M := Module.End U (Fin (r j) → U))
  refine ⟨k, fun i F F' => L (f F) (f F') (s i), fun T => ?_⟩
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun U).1 (top.ge (Submodule.mem_top (x := M (f T))))
  refine ⟨t, fun F F' => ?_⟩
  rw [← (hc _ ((tens x).cx.map (f F' ≫ f T ≫ f F)) (by simp only [Functor.map_comp, Category.assoc, nat, reassoc_of% nat])).1, H, ← ht, map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul ..

theorem ev_coefs {α : Fin k → P → P → R} {t : P → Fin k → R} (h : ∀ T F F', v (F * T * F') = ∑ i, t T i * α i F F') (g g') :
    ∃ β : Fin k → R, ∀ T, ev v (g * single T 1 * g') = ∑ i, t T i * β i := by
  induction g using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b => obtain ⟨⟨β, a⟩, β', b⟩ := And.intro a b; exact ⟨β + β', by simp [add_mul, mul_add, a, b, Finset.sum_add_distrib]⟩
  | single F a =>
    induction g' using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ a b => obtain ⟨⟨β, a⟩, β', b⟩ := And.intro a b; exact ⟨β + β', fun T => by simp only [mul_add, map_add, a, b, Pi.add_apply, Finset.sum_add_distrib]⟩
    | single F' b => exact ⟨fun i => a * b * α i F F', fun T => by simp only [MonoidAlgebra.single_mul_single, ev_single, h, Finset.mul_sum, mul_one, mul_left_comm]⟩

theorem one_denom {K : Ideal U} (no : IsNoetherianRing (U ⧸ K)) (l : K ≤ RingHom.ker x) (q : 𝔮.IsPrime) {φ : Ω → R} {β : Fin k → R} {t : Ω → Fin k → U}
    (h : ∀ T, φ T = ∑ i, x (t T i) * β i) (H : ∀ T, ∃ a, ∃ u ∉ 𝔮, x u * φ T = x a) : ∃ u ∉ 𝔮, ∀ T, ∃ a, x u * φ T = x a := by
  let := (Ideal.Quotient.lift K x l).toAlgebra
  obtain ⟨L, hL⟩ : ∃ L : (Fin k → U ⧸ K) →ₗ[U ⧸ K] R, ∀ T, ∃ s, φ T = L s := ⟨Fintype.linearCombination _ β, fun T => ⟨fun i => Ideal.Quotient.mk K (t T i), h T⟩⟩
  obtain ⟨N, mem⟩ : ∃ N : U → Submodule (U ⧸ K) (Fin k → U ⧸ K), ∀ {u s}, s ∈ N u ↔ ∃ a, x u * L s = x a :=
    ⟨fun u => (1 : Submodule _ R).comap (x u • L), Submodule.mem_one.trans (Ideal.Quotient.mk_surjective.exists.trans (exists_congr fun _ => eq_comm))⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 inferInstance (N '' {u | u ∉ 𝔮}) ⟨_, 1, q.one_notMem, rfl⟩
  have le (u u') : N u ≤ N (u' * u) := fun s m => (mem.1 m).elim fun a e => mem.2 ⟨u' * a, by rw [map_mul, mul_assoc, e, map_mul]⟩
  refine ⟨u, hu, fun T => ?_⟩
  obtain ⟨⟨a, u', hu', e⟩, s, hs⟩ := And.intro (H T) (hL T)
  rw [hs, ← mem, (le u u').eq_of_not_lt (mx _ ⟨_, q.mul_notMem hu' hu, rfl⟩), mul_comm]
  exact le _ _ (mem.2 ⟨a, hs ▸ e⟩)

theorem form_denom {K : Ideal U} (no : IsNoetherianRing (U ⧸ K)) (l : K ≤ RingHom.ker x) (q : 𝔮.IsPrime) (α : Fin k → P → P → R) (t : P → Fin k → U)
    (h : ∀ T F F', v (F * T * F') = ∑ i, x (t T i) * α i F F') {g} (H : ∀ T, ∃ a, ∃ u ∉ 𝔮, x u * form (ev v) g (mp x T) = x a) :
    ∃ u ∉ 𝔮, ∀ T, ∃ a, x u * form (ev v) g (single T 1) = x a := by
  obtain ⟨β, e⟩ := ev_coefs h g g
  exact one_denom (t := t) (β := fun i => β i * Ring.inverse (ev v (g * g))) no l q (fun T => by rw [form, e]; simp only [Finset.sum_mul, mul_assoc])
    fun T => by simpa only [mp_single, map_one] using H (single T 1)

theorem form_regular [IsLocalRing R] (q : 𝔮.IsPrime) (l : (maximalIdeal R).comap x ≤ 𝔮) (c : IsCoef (ev v)) (H : ∀ T, ∃ a, ∃ u ∉ 𝔮, x u * v T = x a)
    {V : Type} [CommRing V] {f : V →+* U} {g T : MonoidAlgebra V P} {s t α β} (ht : f t ∉ 𝔮) (un : x.comp f s * ev v (mp (x.comp f) g) - x.comp f t ∈ maximalIdeal R)
    (sl : IsRankOneElement (ev v) (mp (x.comp f) g)) (e : x.comp f β * form (ev v) (mp (x.comp f) g) (mp (x.comp f) T) = x.comp f α) :
    ∃ a, ∃ u ∉ 𝔮, u * f α - a * f β ∈ RingHom.ker x := by
  have reg (F : MonoidAlgebra V P) : ∃ a, ∃ u ∉ 𝔮, x u * ev v (mp (x.comp f) F) = x a := by
    induction F using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 1, q.one_notMem, by simp⟩
    | add _ _ a b =>
      obtain ⟨⟨a, u, hu, e⟩, a', u', hu', e'⟩ := And.intro a b
      exact ⟨u' * a + u * a', _, q.mul_notMem hu hu', by simp only [map_add, map_mul, ← e, ← e']; ring⟩
    | single T r =>
      obtain ⟨a, u, hu, e⟩ := H T
      exact ⟨f r * a, u, hu, by rw [mp_single, ev_single, map_mul, ← e, mul_left_comm]; rfl⟩
  obtain ⟨⟨a, u, hu, k⟩, a', u', hu', k'⟩ := And.intro (reg (g * g)) (reg (g * T * g))
  rw [form_iff (sl.sq c)] at e
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at un
  simp only [map_mul, RingHom.comp_apply] at k k' e un
  have : u * (f t * f t) - f s * f s * a ∈ 𝔮 := l ((residue_eq_zero_iff _).1 (by simp only [map_sub, map_mul, ← k, ← un, c.mul]; ring))
  refine ⟨u * a', u' * a, q.mul_notMem hu' fun m => q.mul_notMem hu (q.mul_notMem ht ht) (by simpa using add_mem this (𝔮.mul_mem_left (f s * f s) m)), ?_⟩
  simp only [RingHom.mem_ker, map_sub, map_mul, ← k, ← k']
  linear_combination -x u * x u' * e

end ArtinAllFields.EF.Rat.ThinPolynomials.HartogsFormExtension
