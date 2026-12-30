import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.OrdersAtPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeCharacterOnUnitIdeles
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ProductsFromTransfers
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul ord_open)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (D pinf_D_eq_one cp_D_eq_one_of_ne ord_D ord_eq_zero_of_component_eq_one ord_one ord_inv ord_zpow cp_mul_zpow_inv_eq_one pinf_mul_zpow_inv_eq_one pinf_algebraMap_eq_mixedEmbedding ord_alg toC ui val_ui_eq_pinf)

variable {k : Type} [Field k] [NumberField k]

def fh (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) : GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅ →* Circle where
  toFun a := toC (Φ n t a.1) (Φ_norm n t a.1)
  map_one' := Circle.ext (Φ_one n t)
  map_mul' a b := Circle.ext (Φ_mul n t a.1 b.1)

theorem coe_unitIdeleCharacter (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (a : GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅) :
    ((fh n t a : Circle) : ℂ) = Φ n t a.1 := rfl

theorem Φ_alg (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ) (y : kˣ) :
    Φ n t (Units.map (algebraMap k (Ad k)).toMonoidHom y) = archimedeanTypeCharacter n t (mixedEmbedding k (y : k)) := by
  unfold Φ
  rw [Units.coe_map]
  erw [pinf_algebraMap_eq_mixedEmbedding]

theorem triv (n : InfinitePlace k → ℤ) (t : InfinitePlace k → ℝ)
    (hu : ∀ u : (𝓞 k)ˣ, archimedeanTypeCharacter n t (mixedEmbedding k ((u : 𝓞 k) : k)) = 1)
    (y : kˣ) (hy : Units.map (algebraMap k (Ad k)).toMonoidHom y ∈ GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅) :
    Φ n t (Units.map (algebraMap k (Ad k)).toMonoidHom y) = 1 := by
  obtain ⟨h1, -⟩ := hy
  have hv : ∀ v : Pl k, v.valuation k (y : k) = 1 := fun v => by
    have h := h1 v (Finset.notMem_empty v)
    rw [ord_alg, ConverseTheoremPreliminaries.placeOrder₆, neg_eq_zero] at h
    have hne : v.valuation k (y : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  obtain ⟨u, hyu⟩ := GeneralLinearForms.Proofs₂.SUnitsModuloPowers.unit_of (y : k) y.ne_zero hv
  rw [Φ_alg, hyu, hu u]

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.UnitaryCharacterExtension₂ → UnramifiedCharacterOfInfinityType := by
  intro hB hX k _ _ M s hu
  have hp : Continuous (pinf (k := k)) := (hB.bas k).cont.1
  obtain ⟨g, hg, hgV⟩ := hX (Ad k)ˣ (GeneralLinearForms.Proofs₂.CharacterExtension₂.U ∅ ∅) (Units.map (algebraMap k (Ad k)).toMonoidHom).range (fh M s) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    apply Circle.ext
    rw [coe_unitIdeleCharacter]
    exact triv M s hu y ha)
  let N : Set (Ad k)ˣ := {a | ∀ v, ord v a = 0}
  have hNU : ∀ a ∈ N, a ∈ GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅ :=
    fun a ha => ⟨fun v _ => ha v, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  have hgN : ∀ a ∈ N, ((g a : Circle) : ℂ) = Φ M s a := fun a ha => by
    rw [hg ⟨a, hNU a ha⟩, coe_unitIdeleCharacter]
  have hNo : IsOpen N := ord_open
  have h1N : (1 : (Ad k)ˣ) ∈ N := fun v => ord_one v
  have hom := Φ_cont M s hp
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have hχ : ∀ a, χ a = ((g a : Circle) : ℂ) := fun a => rfl
  have hcont : Continuous χ := by
    rw [continuous_iff_continuousAt]
    intro x
    have hO : IsOpen {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := hNo.preimage (continuous_const.mul continuous_id)
    have hx : x ∈ {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := by
      show x⁻¹ * x ∈ N
      rw [inv_mul_cancel]; exact h1N
    have hev : ∀ᶠ y in 𝓝 x, χ x * Φ M s (x⁻¹ * y) = χ y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      rw [hχ x, ← hgN _ hy, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      exact (hχ y).symm
    exact ((continuous_const.mul (hom.comp (continuous_const.mul continuous_id))).continuousAt).congr hev
  have hIC : IsChar χ := ⟨hcont, fun z => Circle.norm_coe _, fun y => by
    show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl⟩
  have hAt : HasInfinityType₃ M s χ := by
    intro a ha
    have hN : a ∈ N := fun v => ord_eq_zero_of_component_eq_one v a (ha v)
    rw [hχ, hgN a hN]
    rfl
  let ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => Classical.choose (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  have hϖ : ∀ v, Valued.v ((ϖ v : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) :=
    fun v => Classical.choose_spec (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  refine ⟨χ, fun v => χ (D v (ϖ v)), hIC, hAt, fun v => ?_, fun v γ j hγ => ?_⟩
  · intro t' j ht'
    show χ (D v t') = χ (D v (ϖ v)) ^ j
    set y : (Ad k)ˣ := D v t' * (D v (ϖ v) ^ j)⁻¹ with hy
    have hyv : ord v y = 0 := by
      rw [hy, ord_mul, ord_inv, ord_zpow, ord_D v t' j ht', ord_D v (ϖ v) 1 (hϖ v)]; ring
    have hyw : ∀ w, w ≠ v → cp w (y : Ad k) = 1 := fun w hw =>
      cp_mul_zpow_inv_eq_one w _ _ j (cp_D_eq_one_of_ne v w t' hw) (cp_D_eq_one_of_ne v w _ hw)
    have hyN : y ∈ N := fun w => by
      by_cases hw : w = v
      · rw [hw]; exact hyv
      · exact ord_eq_zero_of_component_eq_one w y (hyw w hw)
    have hg1 : g y = 1 := by
      apply Circle.ext
      rw [hgN y hyN, infinityTypeCharacter_eq_one_of_infinitePart_eq_one M s y (pinf_mul_zpow_inv_eq_one _ _ j (pinf_D_eq_one v t') (pinf_D_eq_one v (ϖ v))), Circle.coe_one]
    rw [hy, map_mul, map_inv, mul_inv_eq_one] at hg1
    rw [hχ, hχ, hg1, map_zpow, Circle.coe_zpow]
  · obtain ⟨h0, hov⟩ := order_eq_of_span_eq_pow v γ j hγ
    have h0' : (γ : k) ≠ 0 := fun h => h0 (by exact_mod_cast h)
    set c : kˣ := Units.mk0 (γ : k) h0' with hc
    set a : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom c with ha
    set b : (Ad k)ˣ := D v (ϖ v) ^ (j : ℤ) with hb
    have hbN : a * b⁻¹ ∈ N := fun w => by
      rw [ord_mul, ord_inv, hb, ord_zpow, ha, ord_alg, hc, Units.val_mk0]
      by_cases hw : w = v
      · rw [hw, hov, ord_D v (ϖ v) 1 (hϖ v)]; ring
      · rw [order_eq_zero_of_span_eq_pow_of_ne v w γ j hγ hw, ord_eq_zero_of_component_eq_one w _ (cp_D_eq_one_of_ne v w _ hw)]; ring
    have hΦb : Φ M s b⁻¹ = 1 := by
      have := pinf_mul_zpow_inv_eq_one 1 (D v (ϖ v)) j (by rw [Units.val_one, map_one]) (pinf_D_eq_one v (ϖ v))
      rw [one_mul] at this
      exact infinityTypeCharacter_eq_one_of_infinitePart_eq_one M s _ this
    have h1 : χ (a * b⁻¹) = archimedeanTypeCharacter M s (mixedEmbedding k (γ : k)) := by
      rw [hχ, hgN _ hbN, Φ_mul, hΦb, mul_one, ha, Φ_alg, hc, Units.val_mk0]
    have h2 : χ a = 1 := by
      rw [hχ, hgV _ ⟨c, rfl⟩]; rfl
    have h3 : χ b * χ (a * b⁻¹) = 1 := by
      rw [← map_mul, mul_comm a, mul_inv_cancel_left, h2]
    rw [← h1]
    show χ (D v (ϖ v)) ^ j * _ = 1
    rw [← h3, hb, zpow_natCast, map_pow]

end GeneralLinearForms.Proofs₂.HeckeCharacterOnUnitIdeles
