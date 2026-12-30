import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorPushforward
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k']

lemma residueCard_pow_cpow_neg (v : Pl k) (n : ℕ) (s : ℂ) : ((((q v ^ n : ℝ)) : ℂ)) ^ (-s) = qs v s ^ n := by
  unfold qs q
  push_cast
  rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

lemma eul_res (hup : NumberFieldPlaces.St_up) (γ : Sys k) (w : Pl k') (s : ℂ) :
    eulerFactorPolynomial (res k' γ w) (qs w s) = ((γ (w.under (𝓞 k))).map fun z =>
      1 - z ^ w.asIdeal.inertiaDeg (𝓞 k) * qs (w.under (𝓞 k)) s ^ w.asIdeal.inertiaDeg (𝓞 k)).prod := by
  have hq := ((hup k k').2.2 w).2
  unfold eulerFactorPolynomial res
  have : qs w s = qs (w.under (𝓞 k)) s ^ w.asIdeal.inertiaDeg (𝓞 k) := by
    rw [← residueCard_pow_cpow_neg]; unfold qs; rw [hq]
  rw [this, Multiset.map_map]
  rfl

lemma eul_dbl (γ : Sys k) (κ : Pl k → ℂ) (v : Pl k) (X : ℂ) :
    eulerFactorPolynomial (dbl γ κ v) X = ((γ v).map fun z => (1 - z * X) * (1 - z * κ v * X)).prod := by
  unfold eulerFactorPolynomial dbl tw
  rw [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Multiset.prod_map_mul]
  rfl

end

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → St_eulPush := by
  intro _ hup k k' _ _ _ _ _ κ S S' γ L hlaw hov hL s hs
  have hL' := hL s hs
  let g : {w : Pl k' // w ∉ S'} → {v : Pl k // v ∉ S} :=
    fun w => ⟨w.1.under (𝓞 k), fun h => w.2 ((hov w.1).mpr h)⟩
  have h1 := (Equiv.hasProd_iff (Equiv.sigmaFiberEquiv g)).mpr hL'
  refine h1.sigma fun v => ?_
  show HasProd (fun c : {x // g x = v} => (eulerFactorPolynomial (res k' γ c.1.1) (qs c.1.1 s))⁻¹) _
  have hund : ∀ c : {x // g x = v}, c.1.1.under (𝓞 k) = v.1 := fun c => congrArg Subtype.val c.2
  have hnS : ∀ w : Pl k', w.under (𝓞 k) = v.1 → w ∉ S' := fun w hw h => v.2 (hw ▸ (hov w).mp h)
  rcases hlaw v.1 v.2 with ⟨hκ, w, w', hne, exists_place_above₆, hf, hf'⟩ | ⟨hκ, w, exists_place_above₆, hf⟩
  · have hw : w.under (𝓞 k) = v.1 := (exists_place_above₆ w).mpr (Or.inl rfl)
    have hw' : w'.under (𝓞 k) = v.1 := (exists_place_above₆ w').mpr (Or.inr rfl)
    let c1 : {x // g x = v} := ⟨⟨w, hnS w hw⟩, Subtype.ext hw⟩
    let c2 : {x // g x = v} := ⟨⟨w', hnS w' hw'⟩, Subtype.ext hw'⟩
    have hall : ∀ c : {x // g x = v}, c = c1 ∨ c = c2 := by
      intro c
      rcases (exists_place_above₆ _).mp (hund c) with h | h
      · left; exact Subtype.ext (Subtype.ext h)
      · right; exact Subtype.ext (Subtype.ext h)
    have h12 : c1 ≠ c2 := fun h => hne (congrArg (fun c : {x // g x = v} => c.1.1) h)
    have hp : HasProd (fun c : {x // g x = v} => (eulerFactorPolynomial (res k' γ c.1.1) (qs c.1.1 s))⁻¹)
        (∏ c ∈ ({c1, c2} : Finset _), (eulerFactorPolynomial (res k' γ c.1.1) (qs c.1.1 s))⁻¹) :=
      hasProd_prod_of_ne_finset_one (fun b hb => absurd (by rcases hall b with h | h <;> simp [h]) hb)
    rw [Finset.prod_pair h12] at hp
    convert hp using 1
    show (eulerFactorPolynomial (dbl γ κ v.1) (qs v.1 s))⁻¹ = (eulerFactorPolynomial (res k' γ w) (qs w s))⁻¹ * (eulerFactorPolynomial (res k' γ w') (qs w' s))⁻¹
    rw [← mul_inv, eul_res hup, eul_res hup, hw, hw', hf, hf', eul_dbl, hκ, ← Multiset.prod_map_mul]
    simp only [pow_one, mul_one]
  · have hw : w.under (𝓞 k) = v.1 := (exists_place_above₆ w).mpr rfl
    let c1 : {x // g x = v} := ⟨⟨w, hnS w hw⟩, Subtype.ext hw⟩
    have hall : ∀ c : {x // g x = v}, c = c1 := fun c => Subtype.ext (Subtype.ext ((exists_place_above₆ _).mp (hund c)))
    have hp : HasProd (fun c : {x // g x = v} => (eulerFactorPolynomial (res k' γ c.1.1) (qs c.1.1 s))⁻¹)
        ((eulerFactorPolynomial (res k' γ c1.1.1) (qs c1.1.1 s))⁻¹) :=
      hasProd_single c1 (fun b hb => absurd (hall b) hb)
    convert hp using 1
    show (eulerFactorPolynomial (dbl γ κ v.1) (qs v.1 s))⁻¹ = (eulerFactorPolynomial (res k' γ w) (qs w s))⁻¹
    rw [eul_res hup, hw, hf, eul_dbl, hκ]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    ring

end GeneralLinearForms.Proofs₂.EulerFactorPushforward
