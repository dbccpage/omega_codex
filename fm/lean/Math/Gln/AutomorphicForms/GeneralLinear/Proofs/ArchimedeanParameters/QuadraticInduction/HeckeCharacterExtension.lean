import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul ord_open)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (D pinf_D_eq_one cp_D_eq_one_of_ne ord_D ord_eq_zero_of_component_eq_one ord_one ord_inv ord_zpow cp_mul_zpow_inv_eq_one pinf_mul_zpow_inv_eq_one pinf_algebraMap_eq_mixedEmbedding ord_alg toC U ui isOpen_near)

variable {k : Type} [Field k] [NumberField k]

theorem ui_algebraMap_eq_mixedEmbedding (y : kˣ) : ui (Units.map (algebraMap k (Ad k)).toMonoidHom y) = Units.map (mixedEmbedding k).toMonoidHom y :=
  Units.ext (pinf_algebraMap_eq_mixedEmbedding (y : k))

theorem ui_eq_one_of_pinf_eq_one (a : (Ad k)ˣ) (h : pinf (a : Ad k) = 1) : ui a = 1 := Units.ext h

def fh (T : Finset (Pl k)) (ω : (EE k)ˣ →* ℂ) (hn : ∀ x, ‖ω x‖ = 1) : U (∅ : Finset (Pl k)) T →* Circle where
  toFun a := toC (ω (ui a.1)) (hn _)
  map_one' := Circle.ext (by show ω (ui 1) = 1; rw [ui, map_one, map_one])
  map_mul' a b := Circle.ext (by show ω (ui (a.1 * b.1)) = ω (ui a.1) * ω (ui b.1); rw [ui, map_mul, map_mul]; rfl)

theorem su_and_valuation_sub_one_lt_of_mem (T : Finset (Pl k)) (y : kˣ) (hy : Units.map (algebraMap k (Ad k)).toMonoidHom y ∈ U (∅ : Finset (Pl k)) T) :
    SU ∅ (y : k) ∧ ∀ v ∈ T, v.valuation k ((y : k) - 1) < 1 := by
  obtain ⟨h1, h2⟩ := hy
  refine ⟨⟨y.ne_zero, fun v hv => ?_⟩, fun v hv => ?_⟩
  · have h := h1 v hv
    rw [ord_alg, ConverseTheoremPreliminaries.placeOrder₆, neg_eq_zero] at h
    have hne : v.valuation k (y : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  · have h := h2 v hv
    have e2 : cp v (((Units.map (algebraMap k (Ad k)).toMonoidHom y : (Ad k)ˣ)) : Ad k) - 1 =
        algebraMap k (v.adicCompletion k) ((y : k) - 1) := by
      rw [map_sub, map_one]; rfl
    have hv' : Valued.v (algebraMap k (v.adicCompletion k) ((y : k) - 1)) = v.valuation k ((y : k) - 1) :=
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v _
    rw [e2, hv'] at h
    exact h

theorem ext_char (hB : ConverseTheoremPreliminaries.St_base) (hX : ConverseTheoremPreliminaries.UnitaryCharacterExtension₂) (T : Finset (Pl k)) (ω : (EE k)ˣ →* ℂ) (hn : ∀ x, ‖ω x‖ = 1) (hc : Continuous ω)
    (H : ∀ y : kˣ, SU ∅ (y : k) → (∀ v ∈ T, v.valuation k ((y : k) - 1) < 1) → ω (Units.map (mixedEmbedding k).toMonoidHom y) = 1) :
    ∃ (χ : (Ad k)ˣ →* ℂ) (κ : Pl k → ℂ), IsChar χ ∧ (∀ a : (Ad k)ˣ, (∀ v, pv v a.val = 1) → χ a = ω (ui a)) ∧
      ∀ v ∉ T, IsUnramifiedWithValueAt χ v (κ v) ∧ ‖κ v‖ = 1 := by
  have hp : Continuous (pinf (k := k)) := (hB.bas k).cont.1
  have hcp : ∀ v : Pl k, Continuous fun a : (Ad k)ˣ => cp v (a : Ad k) :=
    fun v => ((hB.bas k).cont.2.2 v).1.comp Units.continuous_val
  obtain ⟨g, hg, hgV⟩ := hX (Ad k)ˣ (U ∅ T) (Units.map (algebraMap k (Ad k)).toMonoidHom).range (fh T ω hn) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    apply Circle.ext
    show ω (ui _) = 1
    rw [ui_algebraMap_eq_mixedEmbedding]
    exact H y (su_and_valuation_sub_one_lt_of_mem T y ha).1 (su_and_valuation_sub_one_lt_of_mem T y ha).2)
  let N : Set (Ad k)ˣ := {a | ∀ v, ord v a = 0} ∩ {a | ∀ v ∈ T, Valued.v (cp v (a : Ad k) - 1) < 1}
  have hNU : ∀ a ∈ N, a ∈ U (∅ : Finset (Pl k)) T := fun a ha => ⟨fun v _ => ha.1 v, ha.2⟩
  have hgN : ∀ a ∈ N, ((g a : Circle) : ℂ) = ω (ui a) := fun a ha => by
    rw [hg ⟨a, hNU a ha⟩]; rfl
  have hNo : IsOpen N := by
    refine ord_open.inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_biInter_finset fun v _ => (isOpen_near v).preimage (hcp v)
  have h1N : (1 : (Ad k)ˣ) ∈ N := ⟨fun v => ord_one v, fun v _ => by simp⟩
  have hom : Continuous fun a : (Ad k)ˣ => ω (ui a) := hc.comp (Continuous.units_map _ hp)
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have hχ : ∀ a, χ a = ((g a : Circle) : ℂ) := fun a => rfl
  have hcont : Continuous χ := by
    rw [continuous_iff_continuousAt]
    intro x
    have hO : IsOpen {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := hNo.preimage (continuous_const.mul continuous_id)
    have hx : x ∈ {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := by
      show x⁻¹ * x ∈ N
      rw [inv_mul_cancel]; exact h1N
    have hev : ∀ᶠ y in 𝓝 x, χ x * ω (ui (x⁻¹ * y)) = χ y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      rw [hχ x, ← hgN _ hy, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      exact (hχ y).symm
    exact ((continuous_const.mul (hom.comp (continuous_const.mul continuous_id))).continuousAt).congr hev
  have hIC : IsChar χ := ⟨hcont, fun z => Circle.norm_coe _, fun y => by
    show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl⟩
  have hAt : ∀ a : (Ad k)ˣ, (∀ v, pv v a.val = 1) → χ a = ω (ui a) := by
    intro a ha
    have hN : a ∈ N := ⟨fun v => ord_eq_zero_of_component_eq_one v a (ha v), fun v _ => by
      have : cp v (a : Ad k) = 1 := ha v
      rw [this]; simp⟩
    rw [hχ, hgN a hN]
  let ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => Classical.choose (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  have hϖ : ∀ v, Valued.v ((ϖ v : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) :=
    fun v => Classical.choose_spec (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  refine ⟨χ, fun v => χ (D v (ϖ v)), hIC, hAt, fun v hvT => ⟨?_, Circle.norm_coe _⟩⟩
  intro t' j ht'
  show χ (D v t') = χ (D v (ϖ v)) ^ j
  set y : (Ad k)ˣ := D v t' * (D v (ϖ v) ^ j)⁻¹ with hy
  have hyv : ord v y = 0 := by
    rw [hy, ord_mul, ord_inv, ord_zpow, ord_D v t' j ht', ord_D v (ϖ v) 1 (hϖ v)]; ring
  have hyw : ∀ w, w ≠ v → cp w (y : Ad k) = 1 := fun w hw =>
    cp_mul_zpow_inv_eq_one w _ _ j (cp_D_eq_one_of_ne v w t' hw) (cp_D_eq_one_of_ne v w _ hw)
  have hyN : y ∈ N := ⟨fun w => by
    by_cases hw : w = v
    · rw [hw]; exact hyv
    · exact ord_eq_zero_of_component_eq_one w y (hyw w hw), fun w hw => by
    rw [hyw w (fun h => hvT (h ▸ hw))]; simp⟩
  have hg1 : g y = 1 := by
    apply Circle.ext
    rw [hgN y hyN, ui_eq_one_of_pinf_eq_one y (pinf_mul_zpow_inv_eq_one _ _ j (pinf_D_eq_one v t') (pinf_D_eq_one v (ϖ v))), map_one, Circle.coe_one]
  rw [hy, map_mul, map_inv, mul_inv_eq_one] at hg1
  rw [hχ, hχ, hg1, map_zpow, Circle.coe_zpow]

end GeneralLinearForms.Proofs₂.CharacterExtension
