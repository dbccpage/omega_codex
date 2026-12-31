import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.IrreducibilityStatement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def CyclicEvalMap (a : Module.End K V) (x : V) : K[X] →ₗ[K] V where
  toFun q := aeval a q x
  map_add' q r := by simp
  map_smul' c q := by simp

theorem cyclicEvalMap_apply (a : Module.End K V) (x : V) (q : K[X]) : CyclicEvalMap a x q = aeval a q x := rfl

theorem commute_aeval_end_of_commute₂ {a f : Module.End K V} (h : Commute f a) (q : K[X]) : Commute f (aeval a q) := by
  induction q using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact Algebra.commute_algebraMap_right c f
  | add q r hq hr => rw [map_add]; exact hq.add_right hr
  | monomial n c _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact (Algebra.commute_algebraMap_right c f).mul_right (h.pow_right (n+1))

theorem aeval_apply_mem_of_stable {a : Module.End K V} {W : Submodule K V} (hW : ∀ w ∈ W, a w ∈ W) {x : V} (hx : x ∈ W)
    (q : K[X]) : aeval a q x ∈ W := by
  induction q using Polynomial.induction_on with
  | C c => simpa [aeval_C] using W.smul_mem c hx
  | add q r hq hr => simpa using W.add_mem hq hr
  | monomial n c ih =>
    rw [show (C c * X ^ (n+1) : K[X]) = X * (C c * X ^ n) by ring, map_mul, aeval_X, Module.End.mul_apply]
    exact hW _ ih

theorem self_mem_range_cyclicEvalMap (a : Module.End K V) (x : V) : x ∈ LinearMap.range (CyclicEvalMap a x) := ⟨1, by simp [cyclicEvalMap_apply]⟩

theorem range_cyclicEvalMap_le_of_stable {a : Module.End K V} {W : Submodule K V} (hW : ∀ w ∈ W, a w ∈ W) {x : V} (hx : x ∈ W) :
    LinearMap.range (CyclicEvalMap a x) ≤ W := by
  rintro _ ⟨q, rfl⟩; exact aeval_apply_mem_of_stable hW hx q

theorem range_cyclicEvalMap_stable (a : Module.End K V) (x : V) :
    ∀ y ∈ LinearMap.range (CyclicEvalMap a x), a y ∈ LinearMap.range (CyclicEvalMap a x) := by
  rintro _ ⟨q, rfl⟩
  exact ⟨X * q, by simp [cyclicEvalMap_apply, Module.End.mul_apply]⟩

theorem finrank_degreeLT_eq (n : ℕ) : Module.finrank K (degreeLT K n) = n := by
  rw [(degreeLTEquiv K n).finrank_eq]; simp

theorem finrank_range_cyclicEvalMap_le_natDegree [FiniteDimensional K V] {a : Module.End K V} {p : K[X]} (hp0 : p ≠ 0) (hpa : aeval a p = 0) (x : V) :
    Module.finrank K (LinearMap.range (CyclicEvalMap a x)) ≤ p.natDegree := by
  set p' := p * C (p.leadingCoeff)⁻¹ with hp'
  have hu : (p.leadingCoeff)⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hp0)
  have hm : p'.Monic := monic_mul_leadingCoeff_inv hp0
  have hpa' : aeval a p' = 0 := by simp [hp', hpa]
  have hdeg : p'.natDegree = p.natDegree := by rw [hp', natDegree_mul_C hu]
  have e : LinearMap.range (CyclicEvalMap a x) = LinearMap.range ((CyclicEvalMap a x).comp (degreeLT K p.natDegree).subtype) := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      refine ⟨⟨q %ₘ p', ?_⟩, ?_⟩
      · rw [mem_degreeLT]
        have := degree_modByMonic_lt q hm
        rwa [degree_eq_natDegree hm.ne_zero, hdeg] at this
      · simp only [LinearMap.comp_apply, Submodule.subtype_apply, cyclicEvalMap_apply]
        conv_rhs => rw [← modByMonic_add_div q p']
        simp [hpa']
    · exact LinearMap.range_comp_le_range _ _
  rw [e]
  calc _ ≤ Module.finrank K (degreeLT K p.natDegree) := LinearMap.finrank_range_le _
    _ = _ := finrank_degreeLT_eq _

theorem natDegree_le_finrank_range_cyclicEvalMap [FiniteDimensional K V] {a : Module.End K V} {p : K[X]} (hp : Irreducible p) (hpa : aeval a p = 0)
    {x : V} (hx : x ≠ 0) : p.natDegree ≤ Module.finrank K (LinearMap.range (CyclicEvalMap a x)) := by
  have hinj : Function.Injective ((CyclicEvalMap a x).comp (degreeLT K p.natDegree).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨q, hq⟩ h0
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, cyclicEvalMap_apply] at h0
    by_contra hne
    have hq0 : q ≠ 0 := fun e => hne (by subst e; rfl)
    have hlt : q.natDegree < p.natDegree := by
      rw [mem_degreeLT] at hq; exact (natDegree_lt_iff_degree_lt hq0).mpr hq
    have hcop : IsCoprime p q :=
      hp.coprime_iff_not_dvd.mpr (fun hd => absurd (natDegree_le_of_dvd hd hq0) (not_le.mpr hlt))
    obtain ⟨u, v, huv⟩ := hcop
    apply hx
    have e : (aeval a (u * p + v * q)) x = x := by rw [huv, map_one]; rfl
    rw [map_add, map_mul, map_mul, hpa, mul_zero, zero_add, Module.End.mul_apply, h0, map_zero] at e
    exact e.symm
  calc p.natDegree = Module.finrank K (degreeLT K p.natDegree) := (finrank_degreeLT_eq _).symm
    _ = Module.finrank K (LinearMap.range ((CyclicEvalMap a x).comp (degreeLT K p.natDegree).subtype)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

end PadicSections.G.LocalCurveModels
