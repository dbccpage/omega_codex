import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.FlatFamilies.ElementaryTimesTriangular
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.Operator.BallIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.CosetPermutation

open NumberField IsDedekindDomain Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.Proofs₂.IntertwiningWhittakerValue (norm_ex)
open GeneralLinearForms.Proofs₂.IwahoriOperatorFixedVectors (nrm_unif)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def lw (ϖ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) : Fin n → ℤ :=
  Classical.epsilon fun l => ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ l j) * x

structure In (k : Type) [Field k] [NumberField k] (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) : Prop where
  bs : AdeleComponentProperties k
  cm : AdelicGLComponentProperties k n
  mt : MatApi (v.adicCompletion k) n
  q2 : 2 ≤ q v
  un : Unif v ϖ
  existsUniqueIwasawaExponent : ∀ g : GL (Fin n) (v.adicCompletion k), ∃! l : Fin n → ℤ, ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ l j) * x

variable {ϖ : (v.adicCompletion k)ˣ}

theorem iwasawaExponent_spec₂ (I : In k v n ϖ) (g : GL (Fin n) (v.adicCompletion k)) : ∃ y x, Uni y ∧ x ∈ KO v n ∧ g = y * dg (fun j => ϖ ^ lw ϖ g j) * x :=
  Classical.epsilon_spec (I.existsUniqueIwasawaExponent g).exists

theorem lw_eq_of_iwasawa_decomposition (I : In k v n ϖ) {g y x : GL (Fin n) (v.adicCompletion k)} {l : Fin n → ℤ} (hy : Uni y) (hx : x ∈ KO v n)
    (e : g = y * dg (fun j => ϖ ^ l j) * x) : lw ϖ g = l :=
  (I.existsUniqueIwasawaExponent g).unique (iwasawaExponent_spec₂ I g) ⟨y, x, hy, hx, e⟩

theorem q_inj (I : In k v n ϖ) {a b : ℤ} (h : (q v : ℝ) ^ a = q v ^ b) : a = b :=
  zpow_right_injective₀ (by linarith [I.q2]) (by linarith [I.q2]) h

theorem norm_uniformiser_zpow (I : In k v n ϖ) (e : ℤ) : ‖((ϖ ^ e : (v.adicCompletion k)ˣ)).val‖ = (q v : ℝ) ^ (-e) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif I.bs I.un, _root_.inv_zpow, _root_.zpow_neg]

theorem diagonal_mem_integralGL_of_norm_eq_one₂ (I : In k v n ϖ) {ε : Fin n → (v.adicCompletion k)ˣ} (h : ∀ i, ‖(ε i).val‖ = 1) : dg ε ∈ KO v n := by
  refine (I.cm.ko v _).2 fun a b => ⟨?_, ?_⟩
  · show ‖(diagonal fun i => (ε i).val) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs
    · exact (h a).le
    · simp
  · show ‖(diagonal fun i => ((ε i)⁻¹ : (v.adicCompletion k)ˣ).val) a b‖ ≤ 1
    rw [Matrix.diagonal_apply]; split_ifs
    · rw [Units.val_inv_eq_inv_val, norm_inv, h a, inv_one]
    · simp

theorem transvection_mem_integralGL₃ (I : In k v n ϖ) (i j : Fin n) (h : i ≠ j) {c : v.adicCompletion k} (hc : ‖c‖ ≤ 1) : tv i j h c ∈ KO v n := by
  refine (I.cm.ko v _).2 fun a b => ⟨?_, ?_⟩
  · rw [transvection_val_apply₃]; split_ifs <;> simp [hc]
  · show ‖(tv i j h (-c)).val a b‖ ≤ 1
    rw [transvection_val_apply₃]; split_ifs <;> simp [hc]

theorem nrm (I : In k v n ϖ) {g y x : GL (Fin n) (v.adicCompletion k)} {τ : Fin n → (v.adicCompletion k)ˣ} (hy : Uni y) (hx : x ∈ KO v n)
    (e : g = y * dg τ * x) (i : Fin n) : ‖(τ i).val‖ = (q v : ℝ) ^ (-lw ϖ g i) := by
  choose m hm using fun i => norm_ex (v := v) I.bs (τ i).ne_zero
  set ε : Fin n → (v.adicCompletion k)ˣ := fun i => (ϖ ^ (-m i))⁻¹ * τ i with hε
  have h1 : ∀ i, ‖(ε i).val‖ = 1 := fun i => by
    rw [hε]; simp only [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv]
    rw [norm_uniformiser_zpow I, hm, neg_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by linarith [I.q2]))]
  have h2 : τ = (fun j => ϖ ^ (-m j)) * ε := by funext j; simp [hε]
  have h3 : lw ϖ g = fun j => -m j := lw_eq_of_iwasawa_decomposition I hy ((KO v n).mul_mem (diagonal_mem_integralGL_of_norm_eq_one₂ I h1) hx) (by
    rw [e, h2, I.mt.dg.1, mul_assoc, mul_assoc, mul_assoc])
  rw [h3, hm, neg_neg]

theorem lw_mul_of_mem_KO (I : In k v n ϖ) (g : GL (Fin n) (v.adicCompletion k)) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) : lw ϖ (g * κ) = lw ϖ g := by
  obtain ⟨y, x, hy, hx, e⟩ := iwasawaExponent_spec₂ I g
  exact lw_eq_of_iwasawa_decomposition I hy ((KO v n).mul_mem hx hκ) (by rw [← mul_assoc, ← e])

theorem diagonal_one_completion : dg (1 : Fin n → (v.adicCompletion k)ˣ) = 1 := Units.ext (by simp [dg])

theorem iwasawaExponent_eq_zero_of_mem_integralGL (I : In k v n ϖ) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (i : Fin n) : lw ϖ κ i = 0 := by
  have h := nrm I (g := κ) (y := 1) (τ := 1) ((I.mt.z0 1).2.1.2 (I.mt.zs 0).1) hκ (by rw [diagonal_one_completion, one_mul, one_mul]) i
  have h' : (q v : ℝ) ^ (0 : ℤ) = q v ^ (-lw ϖ κ i) := by rw [← h]; simp
  have := q_inj I h'
  omega

theorem lw_uni_mul_dg_mul (I : In k v n ϖ) {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (τ : Fin n → (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k))
    (i : Fin n) (e : ℤ) (he : ‖(τ i).val‖ = (q v : ℝ) ^ (-e)) : lw ϖ (y * dg τ * g) i = e + lw ϖ g i := by
  obtain ⟨y', x, hy', hx, eg⟩ := iwasawaExponent_spec₂ I g
  have hi : (dg τ⁻¹)⁻¹ = dg τ := by
    rw [inv_eq_iff_mul_eq_one, ← I.mt.dg.1, inv_mul_cancel, diagonal_one_completion]
  have u1 : Uni (dg τ * y' * dg τ⁻¹) := by
    have := I.mt.dg.2.2.2 0 τ⁻¹ y' ((I.mt.z0 y').2.1.1 hy')
    rw [hi] at this
    exact (I.mt.z0 _).2.1.2 this
  have u2 : Uni (y * (dg τ * y' * dg τ⁻¹)) := (I.mt.z0 _).2.1.2 ((I.mt.zs 0).2.1 _ _ ((I.mt.z0 y).2.1.1 hy) ((I.mt.z0 _).2.1.1 u1))
  have e2 : y * dg τ * g = y * (dg τ * y' * dg τ⁻¹) * dg (τ * fun j => ϖ ^ lw ϖ g j) * x := by
    conv_lhs => rw [eg]
    rw [I.mt.dg.1]
    have : dg τ⁻¹ * dg τ = 1 := by rw [← I.mt.dg.1, inv_mul_cancel, diagonal_one_completion]
    simp only [mul_assoc]
    rw [← mul_assoc (dg τ⁻¹) (dg τ), this, one_mul]
  have h := nrm I u2 hx e2 i
  rw [Pi.mul_apply, Units.val_mul, norm_mul, he, norm_uniformiser_zpow I, ← zpow_add₀ (by linarith [I.q2])] at h
  have := q_inj I h
  omega

theorem lI_eq_tv {K : Type} [Field K] (a b : Fin n) (hab : a.val + 1 = b.val) (h : b ≠ a) (z : K) : (lI a.val z : GL (Fin n) K) = tv b a h z := by
  have e : (of fun r s : Fin n => if r = s then (1 : K) else if r.val = a.val + 1 ∧ s.val = a.val then z else 0) = (tv b a h z).val := by
    ext r s
    rw [transvection_val_apply₃, of_apply]
    simp only [Fin.ext_iff, hab]
  unfold lI mkG
  rw [dif_pos (e ▸ (tv b a h z).isUnit)]
  exact Units.ext e

end GeneralLinearForms.Proofs₂.IntertwiningFlatFamilies
