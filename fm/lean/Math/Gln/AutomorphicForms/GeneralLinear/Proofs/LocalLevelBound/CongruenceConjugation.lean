import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.AdditiveCharacterConductor

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound GeneralLinearForms.RecurrencesAndSeparation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def Good (F : G k n → ℂ) : Prop := Continuous F ∧ (∃ C : ℝ, ∀ g, ‖F g‖ ≤ C) ∧ ∀ (γ : GL (Fin n) k) g, F (rat γ * g) = F g

theorem good_cl [AdeleTopologyProperties k] {f : Form k} {φ : G k f.n → ℂ} (h : InCuspidalClass f φ) : Good φ := by
  obtain ⟨h, -⟩ := h
  exact ⟨h.cont, h.bdd, h.inv⟩

theorem Good_of_mem_spn [AdeleTopologyProperties k] (hs : LocalZetaFunction.ClassClosedUnderSpan) {f : Form k} {φ F : G k f.n → ℂ} {S : Finset (Pl k)} (h : InCuspidalClass f φ) (hF : F ∈ spn S φ) : Good F := by
  by_cases h0 : F = 0
  · subst h0
    exact ⟨continuous_const, ⟨0, fun g => by simp⟩, fun _ _ => rfl⟩
  · exact good_cl (hs k f φ F S h hF h0)

theorem InvQ_of_Good {F : G k n → ℂ} (h : Good F) : IsInvariantRationalUnipotentFromRow n F := fun γ g _ => h.2.2 γ g

theorem coE [AdeleTopologyProperties k] (hcc : RecurrencesAndSeparation.WhittakerCoefficientTranslate) {F : G k n → ℂ} (h : Good F) (e c : kˣ) (y : G k n) :
    co e.val 0 F y = co c.val 0 F (rat ((dc n c)⁻¹ * dc n e) * y) := by
  obtain ⟨C, hC⟩ := h.2.1
  have h1 := hcc k n e (BoundedContinuousFunction.ofNormedAddCommGroup F h.1 C hC) (InvQ_of_Good h) 0 y
  have h2 := hcc k n c (BoundedContinuousFunction.ofNormedAddCommGroup F h.1 C hC) (InvQ_of_Good h) 0 (rat ((dc n c)⁻¹ * dc n e) * y)
  rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h1 h2
  rw [h1, h2, ← mul_assoc, ← map_mul, mul_inv_cancel_left]

theorem lev_R (hb : St_bas) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (w : GL (Fin n) (v.adicCompletion k)) {t : v.adicCompletion k} (ht : t ≠ 0) :
    ∃ t' : v.adicCompletion k, t' ≠ 0 ∧ ‖t'‖ < 1 ∧ ∀ φ : G k n → ℂ, HasLevelAlong v (finitePlaceEmbedding v) t φ → HasLevelAlong v (finitePlaceEmbedding v) t' (fun g => φ (g * finitePlaceEmbedding v w)) := by
  obtain ⟨t', h0, h1, -, h⟩ := GeneralLinearForms.Proofs₂.GammaInductiveStep.conj_kl' (hb k) hϖ w ht
  refine ⟨t', h0, h1, fun φ hφ κ hκ g => ?_⟩
  have := hφ _ (h κ hκ) (g * finitePlaceEmbedding v w)
  show φ (g * finitePlaceEmbedding v κ * finitePlaceEmbedding v w) = φ (g * finitePlaceEmbedding v w)
  rw [← this]
  congr 1
  rw [map_mul, map_mul, map_inv]
  group

theorem lev_ex (hm : LocalZetaFunction.ModulusWithGivenComponent) (hl : LocalZetaFunction.LevelIffLocalLevel) (v : Pl k) (n : ℕ) {t : v.adicCompletion k} (h0 : t ≠ 0) (h1 : ‖t‖ ≤ 1) :
    ∃ M : (Ad k)ˣ, ∀ φ : G k n → ℂ, Lev {v} M φ ↔ HasLevelAlong v (finitePlaceEmbedding v) t φ := by
  obtain ⟨M, -, hM⟩ := hm k v t h0 h1
  exact ⟨M, fun φ => by rw [hl k v n M φ, hM]⟩

theorem localComponent_rational_diagonal (v : Pl k) (t : Fin n → kˣ) : (gv v (rat (dg t))).val = diagonal (fun i => pv v (algebraMap k (Ad k) (t i).val)) ∧
    ((gv v (rat (dg t)))⁻¹).val = diagonal fun i => pv v (algebraMap k (Ad k) ((t i)⁻¹).val) := by
  constructor
  · refine Matrix.ext fun a b => ?_
    show pv v (algebraMap k (Ad k) ((diagonal fun i => (t i).val) a b)) = _
    by_cases h : a = b
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  · rw [← map_inv, ← map_inv]
    refine Matrix.ext fun a b => ?_
    show pv v (algebraMap k (Ad k) ((diagonal fun i => ((t i)⁻¹).val) a b)) = _
    by_cases h : a = b
    · subst h; simp
    · simp [diagonal_apply_ne _ h]

theorem dc_inv_mul_dc_eq_dg (c e : kˣ) : (dc n c)⁻¹ * dc n e = dg fun i => (c⁻¹ * e) ^ (n - 1 - i.val) := by
  apply Units.ext
  show (diagonal fun i : Fin n => ((c ^ (n - 1 - i.val))⁻¹ : kˣ).val) * (diagonal fun i : Fin n => (e ^ (n - 1 - i.val) : kˣ).val) = diagonal fun i : Fin n => ((c⁻¹ * e) ^ (n - 1 - i.val) : kˣ).val
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Units.val_mul, mul_pow, inv_pow]

theorem tau_conj (hb : St_bas) (hc : St_cmp) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {c e : kˣ} (d N : ℕ)
    (hC : ‖pv v (algebraMap k (Ad k) c.val)‖ = ‖(ϖ.val ^ d)⁻¹‖) (he : ‖pv v (algebraMap k (Ad k) e.val)‖ = 1)
    {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) (ϖ.val ^ (N + (m + 1) * d))) :
    gv v (rat ((dc (m + 1) c)⁻¹ * dc (m + 1) e)) * κ * (gv v (rat ((dc (m + 1) c)⁻¹ * dc (m + 1) e)))⁻¹ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) (ϖ.val ^ N) := by
  obtain ⟨r1, r0⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif (hb k) hϖ
  set r := ‖ϖ.val‖ with hr
  rw [dc_inv_mul_dc_eq_dg]
  obtain ⟨g1, g2⟩ := localComponent_rational_diagonal v fun i : Fin (m + 1) => (c⁻¹ * e) ^ (m + 1 - 1 - i.val)
  have hQ : ‖pv v (algebraMap k (Ad k) c.val)‖ = (r ^ d)⁻¹ := by rw [hC, norm_inv, norm_pow]
  have hci : ‖pv v (algebraMap k (Ad k) (c⁻¹).val)‖ = r ^ d := by
    have : ‖pv v (algebraMap k (Ad k) c.val)‖ * ‖pv v (algebraMap k (Ad k) (c⁻¹).val)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one, norm_one]
    rw [hQ] at this
    field_simp at this
    exact this
  have hei : ‖pv v (algebraMap k (Ad k) (e⁻¹).val)‖ = 1 := by
    have : ‖pv v (algebraMap k (Ad k) e.val)‖ * ‖pv v (algebraMap k (Ad k) (e⁻¹).val)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one, norm_one]
    rwa [he, one_mul] at this
  have rd1 : r ^ d ≤ 1 := pow_le_one₀ r0.le r1.le
  have rd0 : 0 < r ^ d := pow_pos r0 d
  refine diagonal_conj₂ hb hc v hκ _ _ _ g1 g2 (B := ((r ^ d)⁻¹) ^ m) (fun a b => ?_) ?_ ?_
  · have e1 : ‖pv v (algebraMap k (Ad k) ((c⁻¹ * e) ^ (m + 1 - 1 - a.val) : kˣ).val)‖ = (r ^ d) ^ (m + 1 - 1 - a.val) := by
      rw [Units.val_pow_eq_pow_val, map_pow, map_pow, norm_pow, Units.val_mul, map_mul, map_mul, norm_mul, hci, he, mul_one]
    have e2 : ‖pv v (algebraMap k (Ad k) (((c⁻¹ * e) ^ (m + 1 - 1 - b.val))⁻¹ : kˣ).val)‖ = ((r ^ d)⁻¹) ^ (m + 1 - 1 - b.val) := by
      rw [← inv_pow, Units.val_pow_eq_pow_val, map_pow, map_pow, norm_pow, mul_inv, inv_inv, Units.val_mul, map_mul, map_mul, norm_mul, hQ, hei, mul_one]
    rw [e1, e2]
    calc (r ^ d) ^ (m + 1 - 1 - a.val) * ((r ^ d)⁻¹) ^ (m + 1 - 1 - b.val) ≤ 1 * ((r ^ d)⁻¹) ^ m :=
          mul_le_mul (pow_le_one₀ rd0.le rd1) (pow_le_pow_right₀ ((one_le_inv₀ rd0).2 rd1) (by omega)) (by positivity) zero_le_one
      _ = _ := one_mul _
  · rw [norm_pow, norm_pow, ← hr]
    have : ((r ^ d)⁻¹) ^ m * r ^ (N + (m + 1) * d) = r ^ N * r ^ d := by
      rw [pow_add, add_mul, one_mul, pow_add, mul_comm m d, pow_mul, inv_pow]
      field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) rd1
  · rw [norm_pow]; exact pow_le_one₀ r0.le r1.le

end GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
