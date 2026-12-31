import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.CongruenceIdeles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)

variable {k : Type} [Field k] [NumberField k]

def oh (v : Pl k) : (Ad k)ˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (ord v a)
  map_one' := by rw [ord_one]; rfl
  map_mul' a b := by rw [ord_mul]; rfl

theorem ord_zpow (v : Pl k) (a : (Ad k)ˣ) (n : ℤ) : ord v (a ^ n) = n * ord v a := by
  have := congrArg Multiplicative.toAdd (map_zpow (oh v) a n)
  rw [toAdd_zpow] at this
  simpa [oh] using this

theorem cp_mul_zpow_inv_eq_one (w : Pl k) (a b : (Ad k)ˣ) (n : ℤ) (ha : cp w (a : Ad k) = 1) (hb : cp w (b : Ad k) = 1) :
    cp w ((a * (b ^ n)⁻¹ : (Ad k)ˣ) : Ad k) = 1 := by
  have h1 : Units.map (cp w).toMonoidHom a = 1 := Units.ext ha
  have h2 : Units.map (cp w).toMonoidHom b = 1 := Units.ext hb
  have hu : Units.map (cp w).toMonoidHom (a * (b ^ n)⁻¹) = 1 := by
    rw [map_mul, map_inv, map_zpow, h1, h2, _root_.one_zpow, inv_one, mul_one]
  exact congrArg Units.val hu

theorem pinf_mul_zpow_inv_eq_one (a b : (Ad k)ˣ) (n : ℤ) (ha : pinf (a : Ad k) = 1) (hb : pinf (b : Ad k) = 1) :
    pinf ((a * (b ^ n)⁻¹ : (Ad k)ˣ) : Ad k) = 1 := by
  have h1 : ui a = 1 := Units.ext ha
  have h2 : ui b = 1 := Units.ext hb
  have hu : ui (a * (b ^ n)⁻¹) = 1 := by
    unfold ui at *
    rw [map_mul, map_inv, map_zpow, h1, h2, _root_.one_zpow, inv_one, mul_one]
  exact congrArg Units.val hu

theorem main : St_base → UnitaryCharacterExtension₂ → ExistsCharacterWithLocalComponents := by
  intro hB hX k _ _ S T e m hTS hS H
  have hp : Continuous (pinf (k := k)) := (hB.bas k).cont.1
  have hcp : ∀ v : Pl k, Continuous fun a : (Ad k)ˣ => cp v (a : Ad k) :=
    fun v => ((hB.bas k).cont.2.2 v).1.comp Units.continuous_val
  obtain ⟨g, hg, hgV⟩ := hX (Ad k)ˣ (U S T) (Units.map (algebraMap k (Ad k)).toMonoidHom).range (f S T e m hS) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    apply Circle.ext
    rw [f_coe]
    exact triv S T e m H y ha)
  have hgU : ∀ a (ha : a ∈ U S T), ((g a : Circle) : ℂ) = F S e m a := fun a ha => by
    have := hg ⟨a, ha⟩
    rw [this, f_coe]
  let N : Set (Ad k)ˣ := {a | ∀ v, ord v a = 0} ∩ {a | ∀ v ∈ T, Valued.v (cp v (a : Ad k) - 1) < 1}
  have hNU : ∀ a ∈ N, a ∈ U S T := fun a ha => ⟨fun v _ => ha.1 v, ha.2⟩
  have hgN : ∀ a ∈ N, ((g a : Circle) : ℂ) = om m (pinf (a : Ad k)) := fun a ha => by
    rw [hgU a (hNU a ha), F, Finset.prod_eq_one fun v _ => by rw [ha.1 v, zpow_zero], mul_one]
  have hNo : IsOpen N := by
    refine GeneralLinearForms.Proofs₂.IsobaricIdeleOrder.ord_open.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun v _ => (isOpen_near v).preimage (hcp v)
  have h1N : (1 : (Ad k)ˣ) ∈ N := ⟨fun v => ord_one v, fun v _ => by simp⟩
  have hom : Continuous fun a : (Ad k)ˣ => om m (pinf (a : Ad k)) :=
    continuous_archCharacter_comp m _ (hp.comp Units.continuous_val) (fun a w => placeCoord_unit_ne_zero w (ui a))
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have hχ : ∀ a, χ a = ((g a : Circle) : ℂ) := fun a => rfl
  have hcont : Continuous χ := by
    rw [continuous_iff_continuousAt]
    intro x
    have hO : IsOpen {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := hNo.preimage (continuous_const.mul continuous_id)
    have hx : x ∈ {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := by
      show x⁻¹ * x ∈ N
      rw [inv_mul_cancel]; exact h1N
    have hev : ∀ᶠ y in 𝓝 x, χ x * om m (pinf ((x⁻¹ * y : (Ad k)ˣ) : Ad k)) = χ y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      rw [hχ x, ← hgN _ hy, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      exact (hχ y).symm
    exact ((continuous_const.mul (hom.comp (continuous_const.mul continuous_id))).continuousAt).congr hev
  have hIC : IsChar χ := ⟨hcont, fun z => Circle.norm_coe _, fun y => by
    show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl⟩
  have hAt : AtInf m χ := by
    intro a ha
    have hN : a ∈ N := ⟨fun v => ord_eq_zero_of_component_eq_one v a (ha v), fun v _ => by
      rw [show cp v (a : Ad k) = 1 from ha v]; simp⟩
    rw [hχ, hgN a hN]
  let ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => Classical.choose (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  have hϖ : ∀ v, Valued.v ((ϖ v : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) :=
    fun v => Classical.choose_spec (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  refine ⟨χ, fun v => if v ∈ S then e v else χ (D v (ϖ v)), hIC, hAt, fun v hvT => ⟨?_, ?_⟩, fun v hv => if_pos hv⟩
  · intro t j ht
    show χ (D v t) = (if v ∈ S then e v else χ (D v (ϖ v))) ^ j
    by_cases hv : v ∈ S
    · rw [if_pos hv]
      have hD : D v t ∈ U S T := ⟨fun w hw => ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne v w t (fun h => hw (h ▸ hv))),
        fun w hw => by
          rw [cp_D_eq_one_of_ne v w t (fun h => Finset.disjoint_left.mp hTS hw (h ▸ hv))]; simp⟩
      rw [hχ, hgU _ hD, F, pinf_D_eq_one, archCharacter_one, one_mul,
        Finset.prod_eq_single v (fun w _ hw => by rw [ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne v w t hw), zpow_zero])
          (fun h => absurd hv h), ord_D v t j ht]
    · rw [if_neg hv]
      set y : (Ad k)ˣ := D v t * (D v (ϖ v) ^ j)⁻¹ with hy
      have hyv : ord v y = 0 := by
        rw [hy, ord_mul, ord_inv, ord_zpow, ord_D v t j ht, ord_D v (ϖ v) 1 (hϖ v)]; ring
      have hyw : ∀ w, w ≠ v → cp w (y : Ad k) = 1 := fun w hw =>
        cp_mul_zpow_inv_eq_one w _ _ j (cp_D_eq_one_of_ne v w t hw) (cp_D_eq_one_of_ne v w _ hw)
      have hyN : y ∈ N := ⟨fun w => by
          by_cases hw : w = v
          · rw [hw]; exact hyv
          · exact ord_eq_zero_of_component_eq_one w y (hyw w hw),
        fun w hw => by rw [hyw w (fun h => hvT (h ▸ hw))]; simp⟩
      have hg1 : g y = 1 := by
        apply Circle.ext
        rw [hgN y hyN, pinf_mul_zpow_inv_eq_one _ _ j (pinf_D_eq_one v t) (pinf_D_eq_one v (ϖ v)), archCharacter_one, Circle.coe_one]
      rw [hy, map_mul, map_inv, mul_inv_eq_one] at hg1
      rw [hχ, hχ, hg1, map_zpow, Circle.coe_zpow]
  · show ‖(if v ∈ S then e v else χ (D v (ϖ v)))‖ = 1
    by_cases hv : v ∈ S
    · rw [if_pos hv]; exact hS v hv
    · rw [if_neg hv, hχ]; exact Circle.norm_coe _

end GeneralLinearForms.Proofs₂.CharacterExtension₂
