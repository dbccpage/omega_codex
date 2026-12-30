import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.SUnitLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.HeckeCharacterConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul ord_open)
open GeneralLinearForms.Proofs₂.CharacterExtension₂ (D pinf_D_eq_one cp_D_eq_one_of_ne ord_D ord_eq_zero_of_component_eq_one ord_one ord_inv ord_zpow cp_mul_zpow_inv_eq_one pinf_mul_zpow_inv_eq_one pinf_algebraMap_eq_mixedEmbedding ord_alg toC)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k]

def r (s : (k →+* ℂ) → ℝ) (a : (Ad k)ˣ) : ℝ := ∑ τ, s τ * Real.log |grA τ (a : Ad k)|

def Φ (s : (k →+* ℂ) → ℝ) (a : (Ad k)ˣ) : ℂ := exp (I * (r s a : ℂ))

theorem adeleRealComponent_eq (τ : k →+* ℂ) (x : Ad k) :
    grA τ x = (pinf x).1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := rfl

theorem adeleRealComponent_ne_zero (τ : k →+* ℂ) (a : (Ad k)ˣ) : grA τ (a : Ad k) ≠ 0 :=
  (a.isUnit.map (grA τ)).ne_zero

theorem r_mul (s : (k →+* ℂ) → ℝ) (a b : (Ad k)ˣ) : r s (a * b) = r s a + r s b := by
  unfold r
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.val_mul, map_mul, abs_mul, Real.log_mul (abs_ne_zero.2 (adeleRealComponent_ne_zero τ a)) (abs_ne_zero.2 (adeleRealComponent_ne_zero τ b)), mul_add]

theorem r_eq_zero_of_pinf_eq_one (s : (k →+* ℂ) → ℝ) (a : (Ad k)ˣ) (h : pinf (a : Ad k) = 1) : r s a = 0 := by
  unfold r
  refine Finset.sum_eq_zero fun τ _ => ?_
  rw [adeleRealComponent_eq, h]
  simp

theorem Φ_mul (s : (k →+* ℂ) → ℝ) (a b : (Ad k)ˣ) : Φ s (a * b) = Φ s a * Φ s b := by
  unfold Φ
  rw [r_mul, ofReal_add, mul_add, Complex.exp_add]

theorem character_eq_one_of_infinitePart_eq_one (s : (k →+* ℂ) → ℝ) (a : (Ad k)ˣ) (h : pinf (a : Ad k) = 1) : Φ s a = 1 := by
  unfold Φ
  rw [r_eq_zero_of_pinf_eq_one s a h]
  simp

theorem Φ_one (s : (k →+* ℂ) → ℝ) : Φ s 1 = 1 := character_eq_one_of_infinitePart_eq_one s 1 (by rw [Units.val_one, map_one])

theorem Φ_norm (s : (k →+* ℂ) → ℝ) (a : (Ad k)ˣ) : ‖Φ s a‖ = 1 := by
  unfold Φ
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

theorem Φ_cont (s : (k →+* ℂ) → ℝ) (hp : Continuous (pinf (k := k))) : Continuous fun a : (Ad k)ˣ => Φ s a := by
  unfold Φ r
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ?_))
  refine continuous_finsetSum _ fun τ _ => continuous_const.mul ?_
  have hg : Continuous fun a : (Ad k)ˣ => grA τ (a : Ad k) := by
    simp only [adeleRealComponent_eq]
    exact (continuous_apply _).comp (continuous_fst.comp (hp.comp Units.continuous_val))
  exact (continuous_abs.comp hg).log fun a => abs_ne_zero.2 (adeleRealComponent_ne_zero τ a)

theorem abs_adeleRealComponent_algebraMap (τ : k →+* ℂ) (x : k) : |grA τ (algebraMap k (Ad k) x)| = ‖τ x‖ := by
  rw [adeleRealComponent_eq]
  erw [pinf_algebraMap_eq_mixedEmbedding]
  rw [mixedEmbedding.mixedEmbedding_apply_isReal, ← Real.norm_eq_abs, InfinitePlace.norm_embedding_of_isReal]
  rfl

def fh (s : (k →+* ℂ) → ℝ) : GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅ →* Circle where
  toFun a := toC (Φ s a.1) (Φ_norm s a.1)
  map_one' := Circle.ext (Φ_one s)
  map_mul' a b := Circle.ext (Φ_mul s a.1 b.1)

theorem coe_circleCharacter (s : (k →+* ℂ) → ℝ) (a : GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅) :
    ((fh s a : Circle) : ℂ) = Φ s a.1 := rfl

theorem triv (t : (k →+* ℂ) → ℝ) (n0 : ℕ)
    (hu : ∀ u : (𝓞 k)ˣ, ∃ n : ℤ, ∑ τ, t τ * Real.log ‖τ ((u : 𝓞 k) : k)‖ = 2 * Real.pi * n)
    (y : kˣ) (hy : Units.map (algebraMap k (Ad k)).toMonoidHom y ∈ GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅) :
    Φ (fun τ => n0 * t τ) (Units.map (algebraMap k (Ad k)).toMonoidHom y) = 1 := by
  obtain ⟨h1, -⟩ := hy
  have hv : ∀ v : Pl k, v.valuation k (y : k) = 1 := fun v => by
    have h := h1 v (Finset.notMem_empty v)
    rw [ord_alg, ConverseTheoremPreliminaries.placeOrder₆, neg_eq_zero] at h
    have hne : v.valuation k (y : k) ≠ 0 := (Valuation.ne_zero_iff _).mpr y.ne_zero
    rw [← WithZero.exp_log hne, h, WithZero.exp_zero]
  obtain ⟨u, hyu⟩ := GeneralLinearForms.Proofs₂.SUnitsModuloPowers.unit_of (y : k) y.ne_zero hv
  obtain ⟨n, hn⟩ := hu u
  have hr : r (fun τ => n0 * t τ) (Units.map (algebraMap k (Ad k)).toMonoidHom y) = n0 * (2 * Real.pi * n) := by
    unfold r
    rw [← hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Units.coe_map]
    erw [abs_adeleRealComponent_algebraMap]
    rw [hyu]; ring
  unfold Φ
  rw [hr, Complex.exp_eq_one_iff]
  refine ⟨n0 * n, ?_⟩
  push_cast; ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.UnitaryCharacterExtension₂ → St_hk0 → ExistsUnramifiedHeckeCharacters := by
  intro hB hX h0 k _ _ _
  obtain ⟨t, ht, hu⟩ := h0 k
  refine ⟨t, ht, fun n0 => ?_⟩
  set s : (k →+* ℂ) → ℝ := fun τ => n0 * t τ with hs
  have hp : Continuous (pinf (k := k)) := (hB.bas k).cont.1
  obtain ⟨g, hg, hgV⟩ := hX (Ad k)ˣ (GeneralLinearForms.Proofs₂.CharacterExtension₂.U ∅ ∅) (Units.map (algebraMap k (Ad k)).toMonoidHom).range (fh s) (by
    rintro ⟨a, ha⟩ ⟨y, rfl⟩
    apply Circle.ext
    rw [coe_circleCharacter]
    exact triv t n0 hu y ha)
  let N : Set (Ad k)ˣ := {a | ∀ v, ord v a = 0}
  have hNU : ∀ a ∈ N, a ∈ GeneralLinearForms.Proofs₂.CharacterExtension₂.U (∅ : Finset (Pl k)) ∅ :=
    fun a ha => ⟨fun v _ => ha v, fun v hv => absurd hv (Finset.notMem_empty v)⟩
  have hgN : ∀ a ∈ N, ((g a : Circle) : ℂ) = Φ s a := fun a ha => by
    rw [hg ⟨a, hNU a ha⟩, coe_circleCharacter]
  have hNo : IsOpen N := ord_open
  have h1N : (1 : (Ad k)ˣ) ∈ N := fun v => ord_one v
  have hom := Φ_cont s hp
  let χ : (Ad k)ˣ →* ℂ := Circle.coeHom.comp g
  have hχ : ∀ a, χ a = ((g a : Circle) : ℂ) := fun a => rfl
  have hcont : Continuous χ := by
    rw [continuous_iff_continuousAt]
    intro x
    have hO : IsOpen {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := hNo.preimage (continuous_const.mul continuous_id)
    have hx : x ∈ {y : (Ad k)ˣ | x⁻¹ * y ∈ N} := by
      show x⁻¹ * x ∈ N
      rw [inv_mul_cancel]; exact h1N
    have hev : ∀ᶠ y in 𝓝 x, χ x * Φ s (x⁻¹ * y) = χ y := by
      filter_upwards [hO.mem_nhds hx] with y hy
      rw [hχ x, ← hgN _ hy, ← Circle.coe_mul, ← map_mul, mul_inv_cancel_left]
      exact (hχ y).symm
    exact ((continuous_const.mul (hom.comp (continuous_const.mul continuous_id))).continuousAt).congr hev
  have hIC : IsChar χ := ⟨hcont, fun z => Circle.norm_coe _, fun y => by
    show ((g _ : Circle) : ℂ) = 1
    rw [hgV _ ⟨y, rfl⟩]; rfl⟩
  have hAt : AtT (fun τ => n0 * t τ) χ := by
    intro a ha
    have hN : a ∈ N := fun v => ord_eq_zero_of_component_eq_one v a (ha v)
    rw [hχ, hgN a hN]
    rfl
  let ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => Classical.choose (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  have hϖ : ∀ v, Valued.v ((ϖ v : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-(1 : ℤ)) :=
    fun v => Classical.choose_spec (hB.uniformiserAndDetCompatibility₂ k 1 v).1
  refine ⟨χ, fun v => χ (D v (ϖ v)), hIC, hAt, fun v => ?_⟩
  intro t' j ht'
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
    rw [hgN y hyN, character_eq_one_of_infinitePart_eq_one s y (pinf_mul_zpow_inv_eq_one _ _ j (pinf_D_eq_one v t') (pinf_D_eq_one v (ϖ v))), Circle.coe_one]
  rw [hy, map_mul, map_inv, mul_inv_eq_one] at hg1
  rw [hχ, hχ, hg1, map_zpow, Circle.coe_zpow]

end GeneralLinearForms.GodementJacquet.HeckeCharacterConstruction
