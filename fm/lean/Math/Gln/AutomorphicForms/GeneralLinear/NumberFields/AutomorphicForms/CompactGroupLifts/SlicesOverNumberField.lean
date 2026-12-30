import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SliceStatements
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.InducedFunctions

open NumberField Filter Complex
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Automorphic Automorphic.Curve

noncomputable section
namespace GeneralLinearForms.Local

section
variable {Z : Flow} {H : Subgroup Z} (o : IsOpen (H : Set Z))
include o

theorem continuous_extend (φ : C(H, ℂ)) : Continuous (extend φ) := by
  rw [← continuousOn_univ, ← Set.union_compl_self (H : Set Z)]
  refine ContinuousOn.union_of_isOpen ?_ (continuousOn_const.congr fun z hz => dite_eq_right hz) o (H.isClosed_of_isOpen o).isOpen_compl
  exact continuousOn_iff_continuous_domRestrict.2 (φ.continuous.congr fun z => by simp [extend, show z.1 ∈ H from z.2])

variable [Fintype (Z ⧸ H)]

def inducedContinuousMap : C(H, ℂ) →ₗ[ℂ] C(Z, ℂ) where
  toFun φ := ⟨ind φ, by
    have := continuous_extend o φ
    rw [funext (Curve.ind_eq (f := φ))]; fun_prop⟩
  map_add' φ ψ := by
    ext z
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Curve.ind_eq, ← Finset.sum_add_distrib, extend]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  map_smul' a φ := by
    ext z
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, Curve.ind_eq, Finset.smul_sum, extend]
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp

def Slices.sub (X : Slices Z) : Slices H where
  T k := {u | ∃ c : Z ⧸ H, ∃ t ∈ X.T k, c.out⁻¹ * t * c.out = u}
  E k := (X.E k).comp (inducedContinuousMap o)
  pow := by
    rintro k m u ⟨c, t, ht, e⟩
    exact ⟨c, _, X.pow k m t ht, by rw [Subgroup.coe_pow, ← e]; simpa using (conj_pow (a := c.out⁻¹)).symm⟩
  zero k φ h := X.zero k _ fun t ht => (Curve.ind_eq t).trans <| Finset.sum_eq_zero fun c _ => by
    unfold extend; split_ifs with m
    exacts [h _ ⟨c, t, ht, rfl⟩, rfl]
  faith := by
    rintro k φ h u ⟨c, t, ht, e⟩
    have := continuous_extend o φ
    let F (z : Z) : ℝ := ∑ c : Z ⧸ H, ‖extend φ (c.out⁻¹ * z * c.out)‖ ^ 2
    have F0 (z : Z) : 0 ≤ F z := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let ψ : C(Z, ℂ) := ⟨fun z => √(F z), by fun_prop⟩
    have eψ : ψ * star ψ = inducedContinuousMap o (φ * star φ) := by
      ext z
      show (√(F z) : ℂ) * star (√(F z) : ℂ) = ind _ z
      rw [star_def, conj_ofReal, ← ofReal_mul, Real.mul_self_sqrt (F0 z), Curve.ind_eq, ofReal_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      unfold extend; split_ifs <;> simp [mul_conj']
    have z := (Real.sqrt_eq_zero (F0 t)).1 (ofReal_eq_zero.1 (X.faith k ψ (eψ ▸ h) t ht))
    simpa [e, extend] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 z c (Finset.mem_univ c)
end

theorem s_sub : St_sub := by
  intro hQ L _ _ Z Θ N hE hA K _ _ Λ
  obtain ⟨X, hX⟩ := hQ L Z Θ N hE hA
  have o : IsOpen (Λ.group : Set Z) := Λ.2
  have := finite_cosets o
  have := Subgroup.finiteIndex_of_finite_quotient (H := Λ.group)
  let := Fintype.ofFinite (Z ⧸ Λ.group)
  refine ⟨fun p => (X p).sub o, fun φ γ ⟨⟨d, hd⟩, hγ⟩ => ?_⟩
  obtain ⟨e, he, h⟩ := Forms.exists_split o hd
  obtain ⟨n, f, hf, h'⟩ := he.isSpectrum
  obtain rfl : f = inducedContinuousMap o φ := funext fun z => pow_one z ▸ (h' z 1).trans (h z 1).symm
  obtain ⟨h1, h2⟩ := hX _ ⟨n, hf⟩
  refine ⟨h1, ?_⟩
  filter_upwards [h2, Λ.cycles, Maass.Legs.eventually_primesAbove.2 hγ] with p h2 hc hγ k
  obtain ⟨g, hg, hu⟩ := hc _ (isFrobenius_frob N p)
  choose u hu cu using hu
  have pw (v) : ((g v)⁻¹ * frob N p * g v) ^ primeDegree v.1 = u v := by rw [hu]; simpa using conj_pow (a := (g v)⁻¹)
  refine (h2 k).trans <| (Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, hg⟩ Function.surjective_id (fun v => primeDegree_pos v.1) pw
    (by rintro w _ rfl; exact ⟨w.2, rfl⟩) hd.map_conj (IsConj.refl _)).trans ?_
  rw [sm, show {v : RamanujanSelberg.Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = ↑(Maass.Legs.primesAbove K p) from Set.ext fun _ => Maass.Legs.mem_primesAbove.symm, finsum_mem_coe_finset,
    ← Finset.sum_coe_sort (Maass.Legs.primesAbove K p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hγ v v.2 (u v) ⟨cu v, p, _, v.2, by simpa using (isFrobenius_frob N p).conj (g v)⁻¹, (pw v).symm⟩]
  rfl

end GeneralLinearForms.Local
