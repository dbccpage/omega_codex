import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConstantIsOne
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
section
set_option autoImplicit false
open NumberField Filter Topology Polynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open BaseChangeAndInduction AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K}
lemma differentiable_evq (P : ℂ[X]) : Differentiable ℂ (evq v P) :=
  P.differentiable.comp (differentiable_neg.const_cpow (.inl (by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne')))
lemma eventually_evq_ne_zero (P : ℂ[X]) (h : P.eval 0 = 1) : ∀ᶠ s in lR, evq v P s ≠ 0 := by
  have t : Tendsto (fun s : ℂ => ((SymplecticTransfer.qv v : ℂ) ^ (-s))) lR (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have q1 := SymplecticTransfer.one_lt_residueCard₇ v
    have : Tendsto (fun s : ℂ => SymplecticTransfer.qv v ^ (-s.re)) lR (𝓝 0) :=
      ((tendsto_rpow_atBot_of_base_gt_one _ q1).comp (tendsto_neg_atTop_atBot.comp tendsto_comap))
    refine this.congr fun s => ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v), Complex.neg_re]
  exact t.eventually ((P.continuous.tendsto 0).eventually_ne (by rw [h]; exact one_ne_zero))
lemma meromorphic_evq (P : ℂ[X]) (h : P.eval 0 = 1) : IsMeromorphicNowhereLocallyZero (evq v P) :=
  let ⟨_, hs⟩ := (eventually_evq_ne_zero (v := v) P h).exists; isMeromorphicNowhereLocallyZero_of_entire (differentiable_evq P) hs
lemma ent_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : f =ᶠ[lR] g) : f = g := by
  obtain ⟨x0, hx⟩ := ev_lR.1 h
  have o : IsOpen {s : ℂ | x0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have e := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ
    (Set.mem_univ ((x0 + 1 : ℝ) : ℂ)) (Filter.eventually_of_mem (o.mem_nhds (by simp)) fun s hs => hx s hs)
  exact funext fun s => e (Set.mem_univ s)
theorem gam_rel {P Pd Pa Pda : ℂ[X]} {ε εa e e' ea ea' M M' : ℂ → ℂ} {sg : ℂ} (hsg : sg ≠ 0)
    (FE : ∀ s, e' (1 - s) = sg * ε s * e s) (FEa : ∀ s, ea' (1 - s) = sg * εa s * ea s)
    (R1 : ∀ s, ea s * evq v P s = M s * e s * evq v Pa s) (R2 : ∀ t, ea' t * evq v Pd t = M' t * e' t * evq v Pda t)
    (de : Differentiable ℂ e) (ne : ∃ s, e s ≠ 0) (hd : Pd.eval 0 = 1) (hda : Pda.eval 0 = 1) :
    MeromorphicEq (fun s => M s * (εa s * evq v Pa s / evq v Pda (1 - s)))
      (fun s => M' (1 - s) * (ε s * evq v P s / evq v Pd (1 - s))) := by
  obtain ⟨z, hz⟩ := ne
  have k1 : IsMeromorphicNowhereLocallyZero fun s => sg * e s := (isMeromorphicNowhereLocallyZero_const hsg).mul (isMeromorphicNowhereLocallyZero_of_entire de hz)
  have k2 : IsMeromorphicNowhereLocallyZero fun s => evq v Pd (1 - s) * evq v Pda (1 - s) :=
    ((meromorphic_evq (v := v) Pd hd).refl 1).mul ((meromorphic_evq (v := v) Pda hda).refl 1)
  have A : ∀ s, (sg * e s) * (M s * εa s * evq v Pa s * evq v Pd (1 - s)) =
      (sg * e s) * (M' (1 - s) * ε s * evq v P s * evq v Pda (1 - s)) := fun s => by
    have h1 := R2 (1 - s)
    rw [FEa, FE] at h1
    linear_combination (-(sg * εa s * evq v Pd (1 - s))) * R1 s + evq v P s * h1
  refine MeromorphicEq.cancel_right k2 ?_
  have B := MeromorphicEq.cancel_left k1 (MeromorphicEq.of_eq A)
  have n1 := ((meromorphic_evq (v := v) Pd hd).refl 1).ne
  have n2 := ((meromorphic_evq (v := v) Pda hda).refl 1).ne
  unfold MeromorphicEq at B ⊢
  filter_upwards [B, n1, n2] with s hB h1 h2
  field_simp
  linear_combination hB
lemma quot_rel {P Pa : ℂ[X]} {Ψ Ψa e ea M : ℂ → ℂ} (q : Quot v P Ψ e) (qa : Quot v Pa Ψa ea)
    (hM : Differentiable ℂ M) (h : ∀ s, Ψa s = M s * Ψ s) : ∀ s, ea s * evq v P s = M s * e s * evq v Pa s := by
  have : (fun s => ea s * evq v P s) = fun s => M s * e s * evq v Pa s :=
    ent_eq (((RankinSelbergTheory.quot_ent qa).1).mul (differentiable_evq P)) ((hM.mul (RankinSelbergTheory.quot_ent q).1).mul (differentiable_evq Pa)) (by
    obtain ⟨x0, h0⟩ := q.2
    obtain ⟨x1, h1⟩ := qa.2
    refine ev_lR.2 ⟨max x0 x1, fun s hs => ?_⟩
    simp only [Pi.mul_apply]
    rw [h1 s (lt_of_le_of_lt (le_max_right _ _) hs), h0 s (lt_of_le_of_lt (le_max_left _ _) hs), h]
    unfold evq; ring)
  exact fun s => congrFun this s
lemma gen_ne {𝓘 : Set (ℂ → ℂ)} {P : ℂ[X]} (G : GeneratesLFactorIdeal v 𝓘 P) : ∃ Ψ ∈ 𝓘, ∃ e, Quot v P Ψ e ∧ ∃ s, e s ≠ 0 := by
  by_contra H
  push Not at H
  have ev := eventually_evq_ne_zero (v := v) P G.1
  have z : ∀ Ψ ∈ Submodule.span ℂ 𝓘, Ψ =ᶠ[lR] 0 := fun Ψ hΨ => by
    induction hΨ using Submodule.span_induction with
    | mem Ψ h =>
      obtain ⟨e, q⟩ := G.2.1 Ψ h
      obtain ⟨x0, h0⟩ := q.2
      filter_upwards [ev, ev_lR.2 ⟨x0, fun s hs => h0 s hs⟩] with s a b
      rw [H Ψ h e q s] at b
      exact (mul_eq_zero.1 b.symm).resolve_right a
    | zero => exact .rfl
    | add f g _ _ hf hg => filter_upwards [hf, hg] with s a b; simp [a, b]
    | smul c f _ hf => filter_upwards [hf] with s a; simp [a]
  obtain ⟨Ψ, hΨ, q⟩ := G.2.2
  obtain ⟨x0, h0⟩ := q.2
  obtain ⟨s, a, b⟩ := ((z Ψ hΨ).and (ev_lR.2 ⟨x0, fun s hs => h0 s hs⟩)).exists
  simp [a] at b
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}
abbrev dA (n : ℕ) (a : (Fv F v)ˣ) : GLv (Fin n) v := dg fun i => a ^ (-(i : ℤ))
theorem whittaker_mulShift {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv F v) Circle} {W : GLv (Fin n) v → ℂ}
    (h : W ∈ Wh ρ ψ) (a : (Fv F v)ˣ) : (fun g => W (dA n a * g)) ∈ Wh ρ (ψ.mulShift a) := by
  obtain ⟨Λ, b, y, rfl⟩ := h
  refine ⟨Λ ∘ₗ ρ.π (dA n a), fun u hu x => ?_, y, funext fun g => by simp [← Module.End.mul_apply, ← map_mul]⟩
  have e : supA (dA n a * u * (dA n a)⁻¹).val = a * supA u.val := by
    rw [superdiagonalSum_fin, superdiagonalSum_fin, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [diagonalGL_conj_val, h, mul_right_comm, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add]; simp
    · simp
  have := b (dA n a * u * (dA n a)⁻¹) (hu.conj_diagonalGL _) (ρ.π (dA n a) x)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this
  exact this.trans (by rw [AddChar.mulShift_apply, ← e]; rfl)
theorem δnh_add (μ μ' : Fin m → ℤ) : δnh v (μ + μ') = δnh v μ * δnh v μ' := by
  unfold δnh
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (residueCard_pos₃ v)]; simp only [Pi.add_apply]; push_cast; ring_nf
theorem δnh_pos (μ : Fin m → ℤ) : 0 < δnh v μ := prod_pos fun i _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem dg_mem_integralGL_of_norm_eq_one (u : Fin m → (Fv F v)ˣ) (hu : ∀ i, ‖(u i : Fv F v)‖ = 1) : dg u ∈ IntegralGLSubgroup v (Fin m) := by
  refine mem_integralGLSubgroup.2 ⟨fun i j => ?_, fun i j => ?_⟩
  · simp only [dg, diagonal_apply]; split_ifs <;> simp [hu]
  · simp only [dg, Units.inv_mk, diagonal_apply]; split_ifs <;> simp [hu]
set_option synthInstance.maxHeartbeats 400000 in
theorem intN_dg_mul_torus (u : Fin m → (Fv F v)ˣ) (hu : ∀ i, ‖(u i : Fv F v)‖ = 1) (μ : Fin m → ℤ) (f : GLv (Fin m) v → ℂ) :
    intN (fun h => f (dg u * tμ m v μ * h)) = (δnh v μ ^ 2 : ℝ) * intN f := by
  have hK := dg_mem_integralGL_of_norm_eq_one u hu
  have e : ∀ μ' (k : IntegralGLSubgroup v (Fin m)), dg u * tμ m v μ * (tμ m v μ' * k.1) =
      tμ m v (μ + μ') * ((⟨dg u, hK⟩ : IntegralGLSubgroup v (Fin m)) * k).1 := fun μ' k => by
    simp only [tμ, Subgroup.coe_mul, ← mul_assoc, ← diagonalGL_mul₂]
    congr 2; funext i; simp only [Pi.mul_apply, Pi.add_apply]; rw [_root_.zpow_add, mul_assoc, mul_comm]
  unfold intN
  conv_rhs => rw [← (Equiv.addLeft μ).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun μ' => ?_
  simp_rw [e μ']
  rw [integral_mul_left_eq_self (μ := normalizedHaar _ Set.univ) (fun k : IntegralGLSubgroup v (Fin m) => f (tμ m v (μ + μ') * k.1)) ⟨dg u, hK⟩]
  simp only [Equiv.coe_addLeft, δnh_add]
  have h1 : (δnh v μ : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos (v := v) μ).ne'
  have h2 : (δnh v μ' : ℂ) ≠ 0 := by exact_mod_cast (δnh_pos (v := v) μ').ne'
  push_cast
  field_simp
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}
def HasCentralScalarCharacter (W : GLv (Fin n) v → ℂ) (c : (Fv F v)ˣ → ℂ) : Prop :=
  ∀ z g, W (GeneralLinearGroup.scalar (Fin n) z * g) = c z * W g
theorem centralCharacter_whittaker {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv F v) Circle} {W : GLv (Fin n) v → ℂ}
    {ω : (Fv F v)ˣ →* ℂˣ} (h : W ∈ Wh ρ ψ) (hω : IsLocalCentralCharacter ρ ω) : HasCentralScalarCharacter W fun z => (ω z : ℂ) := by
  obtain ⟨Λ, -, y, rfl⟩ := h
  intro z g
  simp only [map_mul, Module.End.mul_apply, hω z, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
theorem cc_conj {W : GLv (Fin n) v → ℂ} {c : (Fv F v)ˣ → ℂ} (h : HasCentralScalarCharacter W c) (x y : GLv (Fin n) v) :
    HasCentralScalarCharacter (fun g => W (x * g * y)) c := fun z g => by
  simp only
  rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute z x, mul_assoc, mul_assoc, h, ← mul_assoc]
theorem centralCharacter_rightTranslate {W : GLv (Fin n) v → ℂ} {c : (Fv F v)ˣ → ℂ} (h : HasCentralScalarCharacter W c) (y : GLv (Fin n) v) : HasCentralScalarCharacter (rt y W) c :=
  fun z g => by simp only [rt]; rw [mul_assoc, h]
theorem invT_invT (g : GLv (Fin n) v) : invTranspose (invTranspose g) = g := Units.ext (by simp [invTranspose])
theorem invT_mul' (g h : GLv (Fin n) v) : invTranspose (g * h) = invTranspose g * invTranspose h := Units.ext (by simp [invTranspose, Matrix.transpose_mul])
theorem invT_scalar (z : (Fv F v)ˣ) : invTranspose (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) z⁻¹ :=
  Units.ext (by simp [invTranspose, GeneralLinearGroup.coe_scalar, Matrix.transpose_nonsing_inv])
theorem cc_tilde {W : GLv (Fin n) v → ℂ} {c : (Fv F v)ˣ → ℂ} (h : HasCentralScalarCharacter W c) : HasCentralScalarCharacter (tilde W) fun z => c z⁻¹ := fun z g => by
  rw [RankinSelbergTheory.tilde_eq, RankinSelbergTheory.tilde_eq, invT_mul', invT_scalar, ← mul_assoc, ← GeneralLinearGroup.scalar_commute, mul_assoc, h]
theorem tilde_conj (W : GLv (Fin n) v → ℂ) (x y : GLv (Fin n) v) :
    tilde (fun g => W (x * g * y)) = fun g => tilde W (starGL x * g * invTranspose y) := funext fun g => by
  rw [RankinSelbergTheory.tilde_eq, RankinSelbergTheory.tilde_eq, starGL_eq]
  congr 1
  have J2 : Jn n (Fv F v) * Jn n (Fv F v) = 1 := Jn_mul_self_eq_one
  simp only [invT_mul', invT_invT, LocalHarmonicAnalysis.WhittakerTypeLFactors.inverseTranspose_antidiagonal_eq_self]
  simp only [← mul_assoc, J2, one_mul]
def unitValuation (a : (Fv F v)ˣ) : ℤ := -(exists_norm_zpow (v := v) a.ne_zero).choose
theorem norm_eq_qv_zpow_neg_ordv (a : (Fv F v)ˣ) : ‖(a : Fv F v)‖ = qv v ^ (-unitValuation a) := by
  simp only [unitValuation, neg_neg]; exact (exists_norm_zpow (v := v) a.ne_zero).choose_spec
theorem ordv_eq_of_norm_eq {a : (Fv F v)ˣ} {k : ℤ} (h : ‖(a : Fv F v)‖ = qv v ^ (-k)) : unitValuation a = k :=
  neg_injective (zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' ((norm_eq_qv_zpow_neg_ordv a).symm.trans h))
theorem unitValuation_mul (a b : (Fv F v)ˣ) : unitValuation (a * b) = unitValuation a + unitValuation b :=
  ordv_eq_of_norm_eq (by rw [Units.val_mul, norm_mul, norm_eq_qv_zpow_neg_ordv, norm_eq_qv_zpow_neg_ordv, ← zpow_add₀ (residueCard_pos₃ v).ne']; ring_nf)
theorem ordv_zpow_eq_mul (a : (Fv F v)ˣ) (k : ℤ) : unitValuation (a ^ k) = k * unitValuation a :=
  ordv_eq_of_norm_eq (by rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_eq_qv_zpow_neg_ordv, ← _root_.zpow_mul]; ring_nf)
theorem ordv_uniformizer : unitValuation (unif v) = 1 := ordv_eq_of_norm_eq (by simpa using norm_unif_zpow (v := v) 1)
theorem sum_fin_id (m : ℕ) : ∑ i : Fin m, ((i : ℕ) : ℝ) = m * (m - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
theorem δnh_const (k : ℤ) : δnh v (fun _ : Fin m => k) = 1 := by
  unfold δnh
  rw [← Real.rpow_sum_of_pos (residueCard_pos₃ v)]
  have : ∑ i : Fin m, (-(((m : ℝ) - 1) / 2 - ((i : ℕ) : ℝ)) * (k : ℝ)) = 0 := by
    rw [← Finset.sum_mul]
    simp only [neg_sub, Finset.sum_sub_distrib, sum_fin_id, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  simp only [this, Real.rpow_zero]
theorem δnh_add_const (μ : Fin m → ℤ) (k : ℤ) : δnh v (fun i => μ i + k) = δnh v μ := by
  rw [show (fun i => μ i + k) = μ + fun _ => k from rfl, δnh_add, δnh_const, mul_one]
set_option synthInstance.maxHeartbeats 400000 in
theorem intN_dg_mul (t : Fin m → (Fv F v)ˣ) (f : GLv (Fin m) v → ℂ) :
    intN (fun h => f (dg t * h)) = (δnh v (fun i => unitValuation (t i)) ^ 2 : ℝ) * intN f := by
  let u : Fin m → (Fv F v)ˣ := fun i => t i * unif v ^ (-unitValuation (t i))
  have hu : ∀ i, ‖(u i : Fv F v)‖ = 1 := fun i => by
    show ‖((t i * unif v ^ (-unitValuation (t i)) : (Fv F v)ˣ) : Fv F v)‖ = 1
    rw [Units.val_mul, norm_mul, norm_unif_zpow, norm_eq_qv_zpow_neg_ordv, neg_neg, ← zpow_add₀ (residueCard_pos₃ v).ne', neg_add_cancel, zpow_zero]
  have e : dg t = dg u * tμ m v (fun i => unitValuation (t i)) := by
    rw [tμ, ← diagonalGL_mul₂]; congr 1; funext i
    simp only [u, Pi.mul_apply, mul_assoc]
    rw [← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [e]
  exact intN_dg_mul_torus u hu _ f
theorem Zt_dg_mul_left (c : ℂ) (t : Fin m → (Fv F v)ˣ) (f : GLv (Fin m) v → ℂ) (s : ℂ) :
    QuotientZetaIntegral c (fun g => f (dg t * g)) s = nd (c - s) (dg t) * (δnh v (fun i => unitValuation (t i)) ^ 2 : ℝ) * QuotientZetaIntegral c f s := by
  unfold QuotientZetaIntegral
  have : ∀ g, f (dg t * g) * nd (s - c) g = nd (c - s) (dg t) * ((fun g => f g * nd (s - c) g) (dg t * g)) := by
    intro g
    have h1 : nd (c - s) (dg t) * nd (s - c) (dg t) = 1 := by rw [← normDetPow_add]; simp [SymplecticTransfer.E2.nd]
    simp only [normDetPow_mul]
    linear_combination (-(f (dg t * g) * nd (s - c) g)) * h1
  simp_rw [this]
  have h2 := intN_dg_mul t (fun g => f g * nd (s - c) g)
  rw [RankinSelbergTheory.intN_const_mul₃, h2]; ring
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open RankinSelbergTheory (IsIrreducibleGeneric₂)
open SymplecticTransfer.E2 (nd)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
def fac {F : Type} [Field F] [NumberField F] {v : Pl F} (a : (Fv F v)ˣ) (ω ω' : (Fv F v)ˣ →* ℂˣ) (n m : ℕ) (s : ℂ) : ℂ :=
  (ω a : ℂ) ^ m * (ω' a : ℂ) ^ n * ((‖(a : Fv F v)‖ : ℂ) ^ ((n * m : ℂ) * (s - 1 / 2)))
def rA {F : Type} [Field F] [NumberField F] {v : Pl F} (n m : ℕ) (a : (Fv F v)ˣ) : GLv (Fin n) v :=
  dg fun i => if (i : ℕ) < m then 1 else a ^ (-(i : ℤ))
def SelfDualMeasureShift : Prop := ∀ {F : Type} [Field F] [NumberField F] {v : Pl F} (ψ : AddChar (Fv F v) Circle),
  Continuous ψ → ψ ≠ 1 → ∀ a : (Fv F v)ˣ, selfDualVolume₂ (ψ.mulShift a) = selfDualVolume₂ ψ * ‖(a : Fv F v)‖ ^ (1 / 2 : ℝ)
def DualZetaIntegralMulShift : Prop := ∀ {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}, m < n →
  ∀ (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (ψ : AddChar (Fv F v) Circle) (ω ω' : (Fv F v)ˣ →* ℂˣ),
  IsLocalCentralCharacter ρ ω → IsLocalCentralCharacter ρ' ω' → Continuous ψ → ψ ≠ 1 → IsIrreducibleGeneric₂ ρ ψ → IsIrreducibleGeneric₂ ρ' ψ⁻¹ → ∀ W W', W ∈ Wh ρ ψ → W' ∈ Wh ρ' ψ⁻¹ →
  ∀ a : (Fv F v)ˣ, ∃ C1 : ℂ → ℂ, Differentiable ℂ C1 ∧
    (∀ s, PsiJ (ψ.mulShift a) (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde fun g => W (dA n a * g * (rA n m a)⁻¹)))
      (tilde fun g => W' (dA m a * g)) s = C1 s * PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W') s) ∧
    ∀ s, C1 (1 - s) = fac a ω ω' n m s *
      (nd ((((n : ℂ) - m) / 2) - s) (dA m a) * ((δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))) ^ 2 : ℝ))
def EqualRankZetaIntegralMulShift : Prop := ∀ {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}, 0 < n →
  ∀ (ρ ρ' : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv F v) Circle) (ω ω' : (Fv F v)ˣ →* ℂˣ),
  IsLocalCentralCharacter ρ ω → IsLocalCentralCharacter ρ' ω' → Continuous ψ → ψ ≠ 1 → IsIrreducibleGeneric₂ ρ ψ → IsIrreducibleGeneric₂ ρ' ψ⁻¹ → ∀ W W', W ∈ Wh ρ ψ → W' ∈ Wh ρ' ψ⁻¹ →
  ∀ Φ ∈ SchwartzBruhatSpace n v, ∀ a : (Fv F v)ˣ, ∃ C0 C1 : ℂ → ℂ, Differentiable ℂ C0 ∧ Differentiable ℂ C1 ∧ (∀ s, C0 s ≠ 0) ∧
    (∀ s, PsiE (fun g => W (dA n a * g)) (fun g => W' (dA n a * g)) Φ s = C0 s * PsiE W W' Φ s) ∧
    (∀ s, PsiE (tilde fun g => W (dA n a * g)) (tilde fun g => W' (dA n a * g)) (hat (ψ.mulShift a) Φ) s =
      C1 s * PsiE (tilde W) (tilde W') (hat ψ Φ) s) ∧
    ∀ s, C1 (1 - s) = fac a ω ω' n n s * C0 s
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open RankinSelbergTheory (IsIrreducibleGeneric₂ psiJ_eq_zeta_integrand fJ xI xI_zero rightTranslate_mem_whittakerModel)
open SymplecticTransfer.E2 (nd)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}
theorem rA_mul_emb_comm (hm : m ≤ n) (a : (Fv F v)ˣ) (h : GLv (Fin m) v) : rA n m a * emb hm h = emb hm h * rA n m a := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [rA, Units.val_mul, diagonalGL_val, emb_val, upperLeftEmbedMatrix_apply, diagonal_mul, mul_diagonal, one_apply]
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj] <;> split_ifs <;> simp_all [Fin.ext_iff]
theorem dA_eq_emb_mul_rA (hm : m ≤ n) (a : (Fv F v)ˣ) : dA n a = emb hm (dA m a) * rA n m a := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp only [dA, rA, Units.val_mul, diagonalGL_val, emb_val, upperLeftEmbedMatrix_apply, mul_diagonal, diagonal_apply, one_apply]
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj, Fin.ext_iff] <;> split_ifs <;> simp_all [Fin.ext_iff]
theorem whittaker_mulShift_mul_right {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv F v) Circle} {W : GLv (Fin n) v → ℂ} (h : W ∈ Wh ρ ψ)
    (a : (Fv F v)ˣ) (r : GLv (Fin n) v) : (fun g => W (dA n a * g * r)) ∈ Wh ρ (ψ.mulShift a) := by
  simpa [rt, mul_assoc] using whittaker_mulShift (rightTranslate_mem_whittakerModel h r) a
theorem psiJ_mulShift (hm : m < n) {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv F v) Circle} {W : GLv (Fin n) v → ℂ}
    (h : W ∈ Wh ρ ψ) (W' : GLv (Fin m) v → ℂ) (a : (Fv F v)ˣ) (s : ℂ) :
    PsiJ (ψ.mulShift a) 0 (fun g => W (dA n a * g * (rA n m a)⁻¹)) (fun g => W' (dA m a * g)) s =
      nd ((((n : ℂ) - m) / 2) - s) (dA m a) * ((δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))) ^ 2 : ℝ) *
        PsiJ ψ 0 W W' s := by
  have e : fJ (ψ.mulShift a) 0 (fun g => W (dA n a * g * (rA n m a)⁻¹)) (fun g => W' (dA m a * g)) =
      fun g => fJ ψ 0 W W' (dA m a * g) := funext fun g => by
    simp only [fJ, zero_mul, pow_zero, xI_zero hm.le (whittaker_mulShift_mul_right h a _), xI_zero hm.le h, map_mul]
    rw [dA_eq_emb_mul_rA hm.le a, mul_assoc (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm.le (dA m a)) (rA n m a), rA_mul_emb_comm hm.le, ← mul_assoc, mul_inv_cancel_right]
  rw [psiJ_eq_zeta_integrand, psiJ_eq_zeta_integrand, e]
  exact Zt_dg_mul_left _ (fun i => a ^ (-(i : ℤ))) (fJ ψ 0 W W') s
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
open scoped Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open AdelicSymplecticBasics (Fv Pl)
theorem sdvShift : SelfDualMeasureShift := by
  intro F _ _ v ψ _ _ a
  have ha : (a : Fv F v) ≠ 0 := a.ne_zero
  have hn : 0 < ‖(a : Fv F v)‖ := norm_pos_iff.2 ha
  have hS : {r : ℝ | ∃ x : Fv F v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ.mulShift a y = 1} =
      ‖(a : Fv F v)‖⁻¹ • {r : ℝ | ∃ x : Fv F v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} := by
    ext r
    rw [Set.mem_inv_smul_set_iff₀ hn.ne']
    constructor
    · rintro ⟨x, rfl, h⟩
      refine ⟨a * x, by simp [smul_eq_mul], fun y hy => ?_⟩
      have := h ((a : Fv F v)⁻¹ * y) (by
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hn]; simpa [smul_eq_mul] using hy)
      simpa [AddChar.mulShift_apply, ha] using this
    · rintro ⟨x, e, h⟩
      refine ⟨(a : Fv F v)⁻¹ * x, ?_, fun y hy => ?_⟩
      · rw [norm_mul, norm_inv, e, smul_eq_mul, inv_mul_cancel_left₀ hn.ne']
      · rw [AddChar.mulShift_apply]
        exact h _ (by rw [norm_mul, smul_eq_mul]; exact mul_le_mul_of_nonneg_left hy hn.le)
  have h0 : 0 ≤ sSup {r : ℝ | ∃ x : Fv F v, ‖x‖ = r ∧ ∀ y, ‖y‖ ≤ r → ψ y = 1} :=
    Real.sSup_nonneg (by rintro _ ⟨x, rfl, _⟩; exact norm_nonneg x)
  rw [selfDualVolume₂, selfDualVolume₂, hS, Real.sSup_smul_of_nonneg (inv_nonneg.2 hn.le), smul_eq_mul,
    Real.mul_rpow (inv_nonneg.2 hn.le) h0, Real.inv_rpow hn.le, ← Real.rpow_neg hn.le, mul_comm]
  norm_num
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open RankinSelbergTheory (IsIrreducibleGeneric₂ xI fJ)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m j : ℕ}
namespace AddCharDiagonalTwist
theorem dg_val_eq_diagonal (t : Fin n → (Fv F v)ˣ) : (dg t).val = diagonal fun i => (t i : Fv F v) := rfl
theorem wnm_mul_dg (hm : m ≤ n) (t : Fin n → (Fv F v)ˣ) : partialLongWeylElement₂ n m v * dg t = dg (fun i => t (sg hm i)) * partialLongWeylElement₂ n m v :=
  mul_inv_eq_iff_eq_mul.1 (Units.ext (Matrix.ext fun a b => by
    rw [w_conj hm, dg_val_eq_diagonal, dg_val_eq_diagonal]
    simp only [diagonal_apply, EmbeddingLike.apply_eq_iff_eq]))
theorem invT_inv_dg (t : Fin n → (Fv F v)ˣ) : invTranspose (dg t)⁻¹ = dg t := Units.ext (by
  simp only [invTranspose, inv_inv, dg_val_eq_diagonal, diagonal_transpose])
theorem scalar_eq_dg (z : (Fv F v)ˣ) : GeneralLinearGroup.scalar (Fin n) z = dg fun _ => z := Units.ext (by
  rw [dg_val_eq_diagonal]; simp [GeneralLinearGroup.coe_scalar])
theorem blk_val (hm : m ≤ n) (h : GLv (Fin m) v) (x : Fin j → Fin m → Fv F v) (a b : Fin n) :
    (blk n h x).val a b = if hb : b.val < m then
      (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then x ⟨a - m, hj⟩ ⟨b, hb⟩ else 0) else if a = b then 1 else 0 := by
  rw [blk_eq hm, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply]
  simp only [of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem dg_mul_blk_mul_dg (hm : m ≤ n) (t t' : Fin n → (Fv F v)ˣ) (z : (Fv F v)ˣ) (p : Fin m → (Fv F v)ˣ) (q : Fin j → (Fv F v)ˣ)
    (h1 : ∀ i : Fin n, i.val < m → t' i = 1) (h2 : ∀ i : Fin n, ¬ i.val < m → t i * t' i = z)
    (h3 : ∀ (i : Fin n) (hi : i.val < m), t i = z * p ⟨i, hi⟩)
    (h4 : ∀ (i : Fin n) (hi : i.val - m < j), ¬ i.val < m → t i = z * q ⟨i - m, hi⟩)
    (h : GLv (Fin m) v) (x : Fin j → Fin m → Fv F v) :
    dg t * blk n h x * dg t' =
      GeneralLinearGroup.scalar (Fin n) z * blk n (dg p * h) (of.symm (HMul.hMul (dg q).val (of x))) :=
  Units.ext (Matrix.ext fun a b => by
    rw [scalar_eq_dg]
    simp only [Units.val_mul, dg_val_eq_diagonal, diagonal_mul, mul_diagonal, blk_val hm, of_symm_apply, of_apply]
    split_ifs with hb ha hj e
    · rw [h1 b hb, h3 a ha]; simp [mul_assoc]
    · rw [h1 b hb, h4 a hj ha]; simp [mul_assoc]
    · simp
    · subst e; rw [← h2 a hb]; simp
    · simp)
theorem nd_dg_zpow_eq_exp (a : (Fv F v)ˣ) (k : Fin n → ℤ) (z : ℂ) :
    nd z (dg fun i => a ^ k i) = Complex.exp (Real.log ‖(a : Fv F v)‖ * (∑ i, (k i : ℂ)) * z) := by
  have h : 0 < ‖(a : Fv F v)‖ := norm_pos_iff.2 a.ne_zero
  have e : ‖(dg fun i => a ^ k i).val.det‖ = Real.exp (Real.log ‖(a : Fv F v)‖ * ∑ i, (k i : ℝ)) := by
    rw [det_diagonalGL₂, norm_prod, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, ← Real.rpow_def_of_pos h, Real.rpow_intCast]
  rw [nd, e, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'), ← Complex.ofReal_log (Real.exp_pos _).le,
    Real.log_exp]
  push_cast; rfl
theorem sum_aff (m : ℕ) (c : ℤ) : ∑ i : Fin m, ((c - (i : ℕ) : ℤ) : ℂ) = m * c - m * (m - 1) / 2 := by
  have := congrArg (fun x : ℝ => (x : ℂ)) (sum_fin_id m)
  push_cast at this ⊢
  rw [sum_sub_distrib, this]; simp
theorem xI_shift (hm : m ≤ n) {V : GLv (Fin n) v → ℂ} {c} (hV : HasCentralScalarCharacter V c) (a : (Fv F v)ˣ) (h : GLv (Fin m) v) :
    xI j (rt (partialLongWeylElement₂ n m v) fun g => V (starGL (dA n a) * g * invTranspose (rA n m a)⁻¹)) h =
      c (a ^ (-(m : ℤ))) * nd (-m) (dg fun k : Fin j => a ^ ((n : ℤ) - 1 - (k : ℕ))) *
        xI j (rt (partialLongWeylElement₂ n m v) V) (dg (fun i : Fin m => a ^ ((m : ℤ) + n - 1 - (i : ℕ))) * h) := by
  have I := LocalHarmonicAnalysis.RankinSelbergGammaFactors.int_left' (dg fun k : Fin j => a ^ ((n : ℤ) - 1 - (k : ℕ)))
    fun x => rt (partialLongWeylElement₂ n m v) V (blk n (dg (fun i : Fin m => a ^ ((m : ℤ) + n - 1 - (i : ℕ))) * h) (of.symm x))
  rw [mul_assoc]
  refine Eq.trans ?_ (congrArg _ I)
  rw [← integral_const_mul]
  refine congrArg _ (funext fun x => ?_)
  rw [← centralCharacter_rightTranslate hV, rA, invT_inv_dg, starGL_diagonalGL, ← dg_mul_blk_mul_dg hm (fun i => (a ^ (-(i.rev : ℤ)))⁻¹)
    (fun i => if (sg hm i : ℕ) < m then 1 else a ^ (-(sg hm i : ℤ)))]
  · simp only [rt, mul_assoc, wnm_mul_dg hm]
  · intro i hi; simp [tailReversal_val, hi]
  · intro i hi
    have := i.2
    simp only [tailReversal_val, hi, if_false]
    rw [if_neg (by omega), ← _root_.zpow_neg, ← _root_.zpow_add, Fin.val_rev]; congr 1; omega
  · intro i hi
    have := i.2
    rw [← _root_.zpow_neg, ← _root_.zpow_add, Fin.val_rev]; congr 1; simp only; omega
  · intro i hi hi'
    have := i.2
    rw [← _root_.zpow_neg, ← _root_.zpow_add, Fin.val_rev]; congr 1; simp only; omega
theorem tilde_dA_mul {W : GLv (Fin m) v → ℂ} {c} (hV : HasCentralScalarCharacter (tilde W) c) (a : (Fv F v)ˣ) (n : ℕ) (h : GLv (Fin m) v) :
    tilde (fun g => W (dA m a * g)) h =
      c (a ^ (-(n : ℤ))) * tilde W (dg (fun i : Fin m => a ^ ((m : ℤ) + n - 1 - (i : ℕ))) * h) := by
  have := congrFun (tilde_conj W (dA m a) 1) h
  simp only [mul_one] at this
  rw [this, ← hV, starGL_diagonalGL, scalar_eq_dg, ← mul_assoc, ← diagonalGL_mul₂, show invTranspose (1 : GLv (Fin m) v) = 1 from Units.ext (by simp [invTranspose]),
    mul_one]
  congr 3; funext i
  have := i.2
  rw [Pi.mul_apply, ← _root_.zpow_neg, ← _root_.zpow_add, Fin.val_rev]; congr 1; omega
end AddCharDiagonalTwist
open AddCharDiagonalTwist
theorem dualZetaIntegralMulShift_of_measureShift (hS : SelfDualMeasureShift) : DualZetaIntegralMulShift := by
  intro F _ _ v n m hm ρ ρ' ψ ω ω' hω hω' hc h1 _ _ W W' hW hW' a
  have V := cc_tilde (centralCharacter_whittaker hW hω)
  have V' := cc_tilde (centralCharacter_whittaker hW' hω')
  have h0 : 0 < ‖(a : Fv F v)‖ := norm_pos_iff.2 a.ne_zero
  obtain ⟨j, hj⟩ : ∃ j, n = m + j + 1 := ⟨n - m - 1, by omega⟩
  rw [show n - m - 1 = j by omega]
  let p : Fin m → (Fv F v)ˣ := fun i => a ^ ((m : ℤ) + n - 1 - (i : ℕ))
  let K : ℂ := ((‖(a : Fv F v)‖ ^ (1 / 2 : ℝ)) ^ (j * m) : ℝ) * (ω a : ℂ) ^ m * (ω' a : ℂ) ^ n *
    nd (-m) (dg fun k : Fin j => a ^ ((n : ℤ) - 1 - (k : ℕ)))
  refine ⟨fun s => K * (nd (((n : ℂ) - m) / 2 - s) (dg p) * (δnh v (fun i => unitValuation (p i)) ^ 2 : ℝ)), ?_, fun s => ?_,
    fun s => ?_⟩
  · simp only [p, nd_dg_zpow_eq_exp]; fun_prop
  · rw [RankinSelbergTheory.psiJ_eq_zeta_integrand, RankinSelbergTheory.psiJ_eq_zeta_integrand, mul_assoc, ← Zt_dg_mul_left, ← RankinSelbergTheory.zeta_const_mul₂]
    congr 1; funext h
    simp only [fJ]
    rw [tilde_conj, xI_shift hm.le V, tilde_dA_mul V' a n, hS ψ hc h1]
    simp only [K, p, _root_.zpow_neg, inv_inv, zpow_natCast, map_pow, Units.val_pow_eq_pow_val, mul_pow]
    push_cast; ring
  · have e : (δnh v fun i => unitValuation (p i)) = δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ))) := by
      refine Eq.trans ?_ (δnh_add_const _ (((m : ℤ) + n - 1) * unitValuation a))
      congr 1; funext i; simp only [p, ordv_zpow_eq_mul]; ring
    have e2 : ∀ i : Fin m, -((i : ℕ) : ℤ) = 0 - (i : ℕ) := fun i => by ring
    have e3 : (((‖(a : Fv F v)‖ ^ (1 / 2 : ℝ)) ^ (j * m) : ℝ) : ℂ) =
        Complex.exp (Real.log ‖(a : Fv F v)‖ * (j * m / 2)) := by
      rw [Real.rpow_def_of_pos h0, ← Real.exp_nat_mul]; push_cast; congr 1; ring
    rw [e, fac, Complex.cpow_def_of_ne_zero (by exact_mod_cast h0.ne'), ← Complex.ofReal_log h0.le]
    simp only [K, p, e3, dA]
    generalize (((δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))) ^ 2 : ℝ) : ℂ) = d
    simp only [e2, nd_dg_zpow_eq_exp, sum_aff]
    generalize ((Real.log ‖(a : Fv F v)‖ : ℝ) : ℂ) = L
    have : ∀ A B C D E : ℂ, A + B + C = D + E → ∀ x y : ℂ, Complex.exp A * x * y * Complex.exp B * (Complex.exp C * d) =
        x * y * Complex.exp D * (Complex.exp E * d) := fun A B C D E h x y => by
      have := congrArg Complex.exp h
      simp only [Complex.exp_add] at this
      linear_combination x * y * d * this
    apply this
    subst hj
    push_cast; ring
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg
open RankinSelbergTheory (IsIrreducibleGeneric₂)
open SymplecticTransfer.E2 (nd)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem psiE_eq_zt (W W' : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (s : ℂ) :
    PsiE W W' Φ s = QuotientZetaIntegral 0 (fun g => W g * W' g * Φ (eA n _ ᵥ* g.val)) s := by
  simp only [PsiE, QuotientZetaIntegral, sub_zero, SymplecticTransfer.E2.nd]
theorem eA_vecMul_dg_mul (t : Fin (n + 1) → (Fv F v)ˣ) (g : GLv (Fin (n + 1)) v) :
    eA (n + 1) _ ᵥ* (dg t * g).val = (t (Fin.last n) : Fv F v) • (eA (n + 1) _ ᵥ* g.val) := by
  rw [Units.val_mul, ← vecMul_vecMul, ← smul_vecMul]
  congr 1
  funext i
  simp only [dg, vecMul_diagonal, eA, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [show i = Fin.last n from Fin.ext (by simpa using h), mul_comm]
  · simp
theorem psiE_dg_translate (t : Fin (n + 1) → (Fv F v)ˣ) (W W' U U' : GLv (Fin (n + 1)) v → ℂ) (Φ Φ' : (Fin (n + 1) → Fv F v) → ℂ)
    (c c' e : ℂ) (h : ∀ g, U g = c * W (dg t * g)) (h' : ∀ g, U' g = c' * W' (dg t * g))
    (hΦ : ∀ y, Φ' y = e * Φ ((t (Fin.last n) : Fv F v) • y)) (s : ℂ) :
    PsiE U U' Φ' s = c * c' * e * (nd (0 - s) (dg t) * (δnh v (fun i => unitValuation (t i)) ^ 2 : ℝ)) * PsiE W W' Φ s := by
  rw [psiE_eq_zt, psiE_eq_zt, mul_assoc (c * c' * e), ← Zt_dg_mul_left]
  unfold QuotientZetaIntegral
  rw [← RankinSelbergTheory.intN_const_mul₃]
  congr 1; funext g
  simp only [h, h', hΦ, eA_vecMul_dg_mul]; ring
theorem nd_dg_zpow_eq_cpow (a : (Fv F v)ˣ) (e : Fin n → ℤ) (c : ℂ) :
    nd c (dg fun i => a ^ e i) = (‖(a : Fv F v)‖ : ℂ) ^ (c * ∑ i, (e i : ℂ)) := by
  have p : 0 < ‖(a : Fv F v)‖ := norm_pos_iff.2 a.ne_zero
  simp only [SymplecticTransfer.E2.nd, dg, det_diagonal, norm_prod, Units.val_zpow_eq_zpow_val, norm_zpow]
  rw [← Int.cast_sum, mul_comm, show ∏ i, ‖(a : Fv F v)‖ ^ e i = ‖(a : Fv F v)‖ ^ ((∑ i, e i : ℤ) : ℝ) by
    rw [Int.cast_sum, Real.rpow_sum_of_pos p]; simp, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos p _).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'), ← Complex.ofReal_log (Real.rpow_pos_of_pos p _).le,
    Real.log_rpow p, ← Complex.ofReal_log p.le]
  congr 1; push_cast; ring
theorem scalar_mul_dg (z : (Fv F v)ˣ) (t : Fin n → (Fv F v)ˣ) :
    (GeneralLinearGroup.scalar (Fin n) z * dg t : GLv (Fin n) v) = dg fun i => z * t i :=
  Units.ext (by simp [dg, GeneralLinearGroup.coe_scalar])
theorem hat_shift (hS : SelfDualMeasureShift) {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) (a : (Fv F v)ˣ)
    (Φ : (Fin n → Fv F v) → ℂ) (y : Fin n → Fv F v) :
    hat (ψ.mulShift a) Φ y = (‖(a : Fv F v)‖ : ℂ) ^ ((n : ℂ) / 2) * hat ψ Φ ((a : Fv F v) • y) := by
  have e : (((‖(a : Fv F v)‖ ^ (1 / 2 : ℝ)) ^ n : ℝ) : ℂ) = (‖(a : Fv F v)‖ : ℂ) ^ ((n : ℂ) / 2) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg _), Complex.ofReal_cpow (norm_nonneg _)]
    congr 1; push_cast; ring
  simp only [hat, hS ψ hc h1 a, AddChar.mulShift_apply, dotProduct_smul, smul_eq_mul, mul_pow, Complex.ofReal_mul, e]
  ring
theorem zetaE (hS : SelfDualMeasureShift) : EqualRankZetaIntegralMulShift := by
  intro F _ _ v n hn ρ ρ' ψ ω ω' hω hω' hc h1 _ _ W W' hW hW' Φ _ a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have p : (‖(a : Fv F v)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a.ne_zero).ne'
  have A : ∀ {U : GLv (Fin (k + 1)) v → ℂ} {c}, HasCentralScalarCharacter U c → ∀ g,
      U (dA (k + 1) a * g) = c (a ^ (-(k : ℤ))) * U (dg (fun i : Fin (k + 1) => a ^ ((k : ℤ) - i)) * g) := fun h g => by
    rw [← h, ← mul_assoc, scalar_mul_dg]
    unfold dA; congr 3; funext i; rw [← _root_.zpow_add]; congr 1; ring
  have B : ∀ {U : GLv (Fin (k + 1)) v → ℂ} {c}, HasCentralScalarCharacter U c → ∀ g, tilde (fun g => U (dA (k + 1) a * g)) g =
      c a * tilde U (dg (fun i : Fin (k + 1) => a ^ ((k : ℤ) + 1 - i)) * g) := fun {U c} h g => by
    have t := congrFun (tilde_conj U (dA (k + 1) a) 1) g
    have t1 : invTranspose (1 : GLv (Fin (k + 1)) v) = 1 := Units.ext (by simp [invTranspose])
    simp only [mul_one, t1] at t
    have u := cc_tilde h a⁻¹ (dg (fun i : Fin (k + 1) => a ^ ((k : ℤ) + 1 - i)) * g)
    simp only [inv_inv] at u
    rw [t, ← u, ← mul_assoc, scalar_mul_dg, starGL_diagonalGL]
    congr 3; funext i
    simp only [← _root_.zpow_neg, neg_neg]
    rw [← _root_.zpow_neg_one, ← _root_.zpow_add]; congr 1
    rw [Fin.val_rev]; omega
  have E0 := psiE_dg_translate _ W W' _ _ Φ Φ _ _ 1 (A (centralCharacter_whittaker hW hω)) (A (centralCharacter_whittaker hW' hω')) (by simp)
  have E1 := psiE_dg_translate _ _ _ _ _ (hat ψ Φ) (hat (ψ.mulShift a) Φ) _ _ ((‖(a : Fv F v)‖ : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2)) (B (centralCharacter_whittaker hW hω)) (B (centralCharacter_whittaker hW' hω'))
    (fun y => by rw [hat_shift hS hc h1]; simp)
  simp only [nd_dg_zpow_eq_cpow] at E0 E1
  refine ⟨_, _, ?_, ?_, fun s => ?_, E0, E1, fun s => ?_⟩
  · exact (((Differentiable.const_cpow (by fun_prop) (.inl p))).mul_const _).const_mul _
  · exact (((Differentiable.const_cpow (by fun_prop) (.inl p))).mul_const _).const_mul _
  · refine mul_ne_zero (by simp) (mul_ne_zero (by simp [p]) ?_)
    exact_mod_cast (pow_pos (δnh_pos _) 2).ne'
  · have d : δnh v (fun i : Fin (k + 1) => unitValuation (a ^ ((k : ℤ) + 1 - i))) =
        δnh v (fun i : Fin (k + 1) => unitValuation (a ^ ((k : ℤ) - i))) := by
      rw [← δnh_add_const (fun i : Fin (k + 1) => unitValuation (a ^ ((k : ℤ) - i))) (unitValuation a)]
      congr 1; funext i; simp only [ordv_zpow_eq_mul]; ring
    have S : ∑ i : Fin (k + 1), ((i : ℕ) : ℂ) = (k + 1) * k / 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) (sum_fin_id (k + 1))
      push_cast at this; rw [this]; ring
    have X : (‖(a : Fv F v)‖ : ℂ) ^ (((k + 1 : ℕ) : ℂ) / 2) *
        (‖(a : Fv F v)‖ : ℂ) ^ ((0 - (1 - s)) * ∑ i : Fin (k + 1), (((k : ℤ) + 1 - i : ℤ) : ℂ)) =
        (‖(a : Fv F v)‖ : ℂ) ^ (((k + 1 : ℕ) * (k + 1 : ℕ) : ℂ) * (s - 1 / 2)) *
        (‖(a : Fv F v)‖ : ℂ) ^ ((0 - s) * ∑ i : Fin (k + 1), (((k : ℤ) - i : ℤ) : ℂ)) := by
      rw [← Complex.cpow_add _ _ p, ← Complex.cpow_add _ _ p]
      congr 1
      push_cast
      simp only [Finset.sum_sub_distrib, S, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    have w : ∀ o : (Fv F v)ˣ →* ℂˣ, (o a : ℂ) = (o a : ℂ) ^ (k + 1) * o (a ^ (-(k : ℤ))) := fun o => by
      have := (o a).ne_zero
      simp [pow_succ]; field_simp
    simp only [fac, d]
    have w1 := w ω
    have w2 := w ω'
    generalize (ω (a ^ (-(k : ℤ))) : ℂ) = x1, (ω' (a ^ (-(k : ℤ))) : ℂ) = x2, (ω a : ℂ) ^ (k + 1) = y1,
      (ω' a : ℂ) ^ (k + 1) = y2 at w1 w2 ⊢
    rw [w1, w2]
    linear_combination (y1 * x1 * (y2 * x2) * ((δnh v (fun i : Fin (k + 1) => unitValuation (a ^ ((k : ℤ) - i))) ^ 2 : ℝ) : ℂ)) * X
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.MirabolicRankinSelberg BaseChangeAndInduction
open RankinSelbergTheory (IsIrreducibleGeneric₂ psiJ_eq_zeta_integrand fJ xI xI_zero rightTranslate_mem_whittakerModel feJ functional_equation_equal_rank isIrreducibleGeneric_of_generic)
open SymplecticTransfer.E2 (nd)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv Pl)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ}
theorem quot_uniq {P : Polynomial ℂ} {Ψ e e' : ℂ → ℂ} (q : Quot v P Ψ e) (q' : Quot v P Ψ e') : e = e' :=
  ent_eq (RankinSelbergTheory.quot_ent q).1 (RankinSelbergTheory.quot_ent q').1 (by
    obtain ⟨x0, h0⟩ := q.2
    obtain ⟨x1, h1⟩ := q'.2
    exact ev_lR.2 ⟨max x0 x1, fun s hs => (h0 s (lt_of_le_of_lt (le_max_left _ _) hs)).trans
      (h1 s (lt_of_le_of_lt (le_max_right _ _) hs)).symm⟩)
theorem psi_sh_ne {ψ : AddChar (Fv F v) Circle} (h1 : ψ ≠ 1) (a : (Fv F v)ˣ) : ψ.mulShift a ≠ 1 := fun e => h1 (by
  refine AddChar.ext _ _ fun y => ?_
  have := DFunLike.congr_fun e (((a⁻¹ : (Fv F v)ˣ) : Fv F v) * y)
  rwa [AddChar.mulShift_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at this)
theorem psi_sh_inv (ψ : AddChar (Fv F v) Circle) (a : (Fv F v)ˣ) : ψ⁻¹.mulShift a = (ψ.mulShift a)⁻¹ :=
  AddChar.ext _ _ fun y => by simp [AddChar.inv_apply]
theorem gw_mulShift {ρ : Rp (GLv (Fin n) v)} {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1) (S : IsIrreducibleGeneric₂ ρ ψ)
    (a : (Fv F v)ˣ) : IsIrreducibleGeneric₂ ρ (ψ.mulShift a) :=
  isIrreducibleGeneric_of_generic (_root_.RankinSelbergTheory.IsIrreducibleGeneric₂.good S) (hc.comp (continuous_const_mul _)) (psi_sh_ne h1 a) (_root_.RankinSelbergTheory.gen_shift (_root_.RankinSelbergTheory.IsIrreducibleGeneric₂.gen S) a)
theorem differentiable_nd_sub (g : GLv (Fin m) v) (c : ℂ) : Differentiable ℂ fun s => nd (c - s) g := by
  have : (‖g.val.det‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 (g.isUnit.map Matrix.detMonoidHom).ne_zero).ne'
  exact (differentiable_const _ |>.sub differentiable_id).const_cpow (Or.inl this)
theorem nd_ne_zero₂ (g : GLv (Fin m) v) (z : ℂ) : nd z g ≠ 0 := by
  have : (‖g.val.det‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 (g.isUnit.map Matrix.detMonoidHom).ne_zero).ne'
  exact Complex.cpow_ne_zero_iff.2 (Or.inl this)
theorem case_lt (hZ : DualZetaIntegralMulShift) (hm : m < n) {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)}
    {ψ : AddChar (Fv F v) Circle} {ω ω' : (Fv F v)ˣ →* ℂˣ} (hω : IsLocalCentralCharacter ρ ω) (hω' : IsLocalCentralCharacter ρ' ω') (hc : Continuous ψ)
    (h1 : ψ ≠ 1) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (a : (Fv F v)ˣ) {P Pd Pa Pda : Polynomial ℂ} {ε εa : ℂ → ℂ}
    (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) (La : LEpsilonFactorsOfLt ρ ρ' (ψ.mulShift a) Pa Pda εa) :
    MeromorphicEq (fun s => εa s * evq v Pa s / evq v Pda (1 - s))
      (fun s => fac a ω ω' n m s * (ε s * evq v P s / evq v Pd (1 - s))) := by
  obtain ⟨_, ⟨W, hW, W', hW', rfl⟩, e0, q0, z, hz⟩ := gen_ne L.1
  obtain ⟨e, e', q, q', FE⟩ := feJ S hm L hW hW'
  obtain rfl := quot_uniq q0 q
  have Sa := gw_mulShift hc h1 S a
  have hWa := whittaker_mulShift_mul_right hW a (rA n m a)⁻¹
  have hWa' : (fun g => W' (dA m a * g)) ∈ Wh ρ' (ψ.mulShift a)⁻¹ := psi_sh_inv ψ a ▸ whittaker_mulShift hW' a
  obtain ⟨ea, ea', qa, qa', FEa⟩ := feJ Sa hm La hWa hWa'
  obtain ⟨C1, dC1, hD, hr⟩ := hZ hm ρ ρ' ψ ω ω' hω hω' hc h1 S S' W W' hW hW' a
  have dC0 : Differentiable ℂ fun s => nd ((((n : ℂ) - m) / 2) - s) (dA m a) *
      (((δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))) ^ 2 : ℝ) : ℂ) := (differentiable_nd_sub _ _).mul (differentiable_const _)
  have nC0 : nd ((((n : ℂ) - m) / 2) - 0) (dA m a) * (((δnh v fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (nd_ne_zero₂ _ _) (by
      have := δnh_pos (v := v) (fun i : Fin m => unitValuation (a ^ (-(i : ℤ)))); exact_mod_cast (pow_pos this 2).ne')
  have R1 := quot_rel q qa dC0 (fun s => psiJ_mulShift hm hW W' a s)
  have R2 := quot_rel q' qa' dC1 hD
  have G := gam_rel (pow_ne_zero (n - 1) (LocalHarmonicAnalysis.MirabolicRankinSelberg.sgn_ne (RankinSelbergTheory.IsIrreducibleGeneric₂.good S'))) FE FEa R1 R2 (RankinSelbergTheory.quot_ent q).1 ⟨z, hz⟩
    L.2.1.1 La.2.1.1
  refine MeromorphicEq.cancel_left (isMeromorphicNowhereLocallyZero_of_entire dC0 nC0) (G.trans (MeromorphicEq.of_eq fun s => ?_))
  simp only [hr]; ring
theorem case_eq (hZ : EqualRankZetaIntegralMulShift) (hn : 0 < n) {ρ ρ' : Rp (GLv (Fin n) v)}
    {ψ : AddChar (Fv F v) Circle} {ω ω' : (Fv F v)ˣ →* ℂˣ} (hω : IsLocalCentralCharacter ρ ω) (hω' : IsLocalCentralCharacter ρ' ω') (hc : Continuous ψ)
    (h1 : ψ ≠ 1) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (a : (Fv F v)ˣ) {P Pd Pa Pda : Polynomial ℂ} {ε εa : ℂ → ℂ}
    (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) (La : LEpsilonFactorsOfEq ρ ρ' (ψ.mulShift a) Pa Pda εa) :
    MeromorphicEq (fun s => εa s * evq v Pa s / evq v Pda (1 - s))
      (fun s => fac a ω ω' n n s * (ε s * evq v P s / evq v Pd (1 - s))) := by
  obtain ⟨_, ⟨W, hW, W', hW', Φ, hΦ, rfl⟩, e0, q0, z, hz⟩ := gen_ne L.1
  obtain ⟨e, e', q, q', FE⟩ := functional_equation_equal_rank hc h1 L hW hW' hΦ
  obtain rfl := quot_uniq q0 q
  have hWa : (fun g => W (dA n a * g)) ∈ Wh ρ (ψ.mulShift a) := whittaker_mulShift hW a
  have hWa' : (fun g => W' (dA n a * g)) ∈ Wh ρ' (ψ.mulShift a)⁻¹ := psi_sh_inv ψ a ▸ whittaker_mulShift hW' a
  have hca : Continuous (ψ.mulShift a) := hc.comp (continuous_const_mul _)
  obtain ⟨ea, ea', qa, qa', FEa⟩ := functional_equation_equal_rank (ψ := ψ.mulShift a) hca (psi_sh_ne h1 a) La hWa hWa' hΦ
  obtain ⟨C0, C1, dC0, dC1, nC0, h0, hD, hr⟩ := hZ hn ρ ρ' ψ ω ω' hω hω' hc h1 S S' W W' hW hW' Φ hΦ a
  have R1 := quot_rel q qa dC0 h0
  have R2 := quot_rel q' qa' dC1 hD
  have G := gam_rel (pow_ne_zero (n - 1) (LocalHarmonicAnalysis.MirabolicRankinSelberg.sgn_ne (RankinSelbergTheory.IsIrreducibleGeneric₂.good S'))) FE FEa R1 R2 (RankinSelbergTheory.quot_ent q).1 ⟨z, hz⟩
    L.2.1.1 La.2.1.1
  refine MeromorphicEq.cancel_left (isMeromorphicNowhereLocallyZero_of_entire dC0 (nC0 0)) (G.trans (MeromorphicEq.of_eq fun s => ?_))
  simp only [hr]; ring
theorem fac_swap (a : (Fv F v)ˣ) (ω ω' : (Fv F v)ˣ →* ℂˣ) (n m : ℕ) (s : ℂ) : fac a ω' ω m n s = fac a ω ω' n m s := by
  simp only [fac]; rw [mul_comm (m : ℂ)]; ring
theorem gamR_mulShift (hZD : DualZetaIntegralMulShift) (hZE : EqualRankZetaIntegralMulShift) (hn : 0 < n) (hm : 0 < m) {ρ : Rp (GLv (Fin n) v)}
    {ρ' : Rp (GLv (Fin m) v)} {ψ : AddChar (Fv F v) Circle} {ω ω' : (Fv F v)ˣ →* ℂˣ} (hω : IsLocalCentralCharacter ρ ω)
    (hω' : IsLocalCentralCharacter ρ' ω') (hc : Continuous ψ) (h1 : ψ ≠ 1) (g : ρ.Good) (g' : ρ'.Good) (w : Generic ρ ψ)
    (w' : Generic ρ' ψ) (a : (Fv F v)ˣ) :
    MeromorphicEq (rankinSelbergGammaFactor ρ ρ' (ψ.mulShift a)) (fun s => fac a ω ω' n m s * rankinSelbergGammaFactor ρ ρ' ψ s) := by
  have hca : Continuous (ψ.mulShift a) := hc.comp (continuous_const_mul _)
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE ρ ρ' ψ hn hm g g' hc h1 w w'
  obtain ⟨Pa, Pda, εa, La⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE ρ ρ' (ψ.mulShift a) hn hm g g' hca (psi_sh_ne h1 a)
    (RankinSelbergTheory.gen_shift w a) (RankinSelbergTheory.gen_shift w' a)
  have Lt := Classical.epsilon_spec (p := fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2)
    ⟨(P, Pd, ε), L⟩
  have Lta := Classical.epsilon_spec
    (p := fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' (ψ.mulShift a) t.1 t.2.1 t.2.2) ⟨(Pa, Pda, εa), La⟩
  unfold rankinSelbergGammaFactor
  generalize Classical.epsilon (fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) => HasPairLAndEpsilonFactors ρ ρ' ψ t.1 t.2.1 t.2.2) = t at Lt ⊢
  generalize Classical.epsilon (fun t : Polynomial ℂ × Polynomial ℂ × (ℂ → ℂ) =>
    HasPairLAndEpsilonFactors ρ ρ' (ψ.mulShift a) t.1 t.2.1 t.2.2) = ta at Lta ⊢
  have S := isIrreducibleGeneric_of_generic g hc h1 w
  have S' := isIrreducibleGeneric_of_generic g' hc h1 w'
  rcases Lt with ⟨l, Lt⟩ | ⟨l, Lt⟩ | ⟨rfl, Lt⟩ <;> rcases Lta with ⟨l', Lta⟩ | ⟨l', Lta⟩ | ⟨e, Lta⟩ <;> try omega
  · exact case_lt hZD l hω hω' hc h1 S (RankinSelbergTheory.IsIrreducibleGeneric₂.inv S') a Lt Lta
  · simpa only [fac_swap] using case_lt hZD l hω' hω hc h1 S' (RankinSelbergTheory.IsIrreducibleGeneric₂.inv S) a Lt Lta
  · exact case_eq hZE hn hω hω' hc h1 S (RankinSelbergTheory.IsIrreducibleGeneric₂.inv S') a Lt Lta
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl Cu dm IsGenericClass cl_out dm_class_eq_card)
open AutomorphicComparison (Rp GLv)
theorem eig_mul {F F' : ℕ → ℂ} {p p' : ℂ} {d d' : ℕ} (h : ClassFieldsTheory.D.Eig F p) (h' : ClassFieldsTheory.D.Eig F' p') (hd : F 0 = d)
    (hd' : F' 0 = d') : ClassFieldsTheory.D.Eig (fun k => F k * F' k) (p ^ d' * p' ^ d) := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨M', hM', rfl⟩ := h'
  have c : Multiset.card M = d := by
    have := (hM 0).symm.trans hd; simp at this; exact_mod_cast this
  have c' : Multiset.card M' = d' := by
    have := (hM' 0).symm.trans hd'; simp at this; exact_mod_cast this
  refine ⟨M.bind fun y => M'.map (y * ·), fun k => ?_, ?_⟩
  · show F k * F' k = _
    rw [hM, hM']
    simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  · rw [Multiset.prod_bind, ← c, ← c']
    have e : ∀ y, (M'.map (y * ·)).prod = y ^ Multiset.card M' * M'.prod := fun y => by
      rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
    simp only [e]
    rw [Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
theorem cuspidal_out_good_generic {x : Pt} {a : Cl x} (h : Cu a) : 0 < dm a ∧ a.out.2.Good ∧ dm a = a.out.1 ∧ IsLocalCentralCharacter a.out.2 (cc a) ∧
    ∀ ψ : AddChar x.K Circle, GoodPsi x ψ → Generic a.out.2 ψ := by
  obtain ⟨n0, σ0, hsc, e⟩ := h
  have pa : 0 < dm a := by rw [← e, dm_class_eq_card hsc.2.1]; simpa using hsc.1
  obtain ⟨ga, ea⟩ := out_good pa
  have cc1 := cc_spec ga
  rw [cl_out] at cc1
  refine ⟨pa, ga, ea, cc1, fun ψ g => (generic_class_iff_generic ga).1 ?_⟩
  rw [cl_out, ← e]
  exact (generic_class_iff_generic hsc.2.1).2 (LocalHarmonicAnalysis.Ja.sc_gen g.1 g.2 hsc)
theorem psiCh_of (A : GaloisWeilCharacterProperties) (hZD : DualZetaIntegralMulShift) (hZE : EqualRankZetaIntegralMulShift) (hT : TateRatio) : AddCharChange := by
  intro x ψ ψ' a b σ σ' g g' ha hb hs hs' hd hd' H
  obtain ⟨α, hα⟩ := ClassFieldsTheory.X.dual g g'
  have eψ : ψ' = ψ.mulShift (α : x.K) := AddChar.ext _ _ fun u => hα u
  obtain ⟨w, hw⟩ := F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity x α
  have c1 : IsCh x.k x.P (dm a) (WeilDeligneTheory.ch σ) := ⟨σ, hs, rfl⟩
  have c2 : IsCh x.k x.P (dm b) (WeilDeligneTheory.ch σ') := ⟨σ', hs', rfl⟩
  have hθ : IsCh x.k x.P (dm a * dm b) (WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ') := ((isWeilCharacter_iff.1 c1).mul (isWeilCharacter_iff.1 c2)).isWeilCharacter₂
  have h1 := ((A x (dm a * dm b) 0 (WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ') 0).1 hθ).2.2.2.2.2.2.2
  have hD := eig_mul (LocalCoefficients.Stab.eigenvalues_character_pow_det σ w) (LocalCoefficients.Stab.eigenvalues_character_pow_det σ' w) (by simpa using (isWeilCharacter_iff.1 c1).one)
    (by simpa using (isWeilCharacter_iff.1 c2).one)
  have G := fun s => gD_change_additive_character g g' hα w hw hθ h1 hD s
  obtain ⟨pa, ga, ea, ca, wa⟩ := cuspidal_out_good_generic ha
  obtain ⟨pb, gb, eb, cb, wb⟩ := cuspidal_out_good_generic hb
  have J := gamR_mulShift hZD hZE (ea ▸ pa) (eb ▸ pb) ca cb g.1 g.2 ga gb (wa ψ g) (wb ψ g) α
  change MeromorphicEq (rankinSelbergGammaFactor a.out.2 b.out.2 ψ') _
  rw [eψ]
  refine J.trans ((MeromorphicEq.rfl.mul H).trans (MeromorphicEq.of_eq fun s => ?_))
  rw [← eψ, G s, hd, hd', hw, fac, hT x ψ ψ' α g g' hα s, ← ea, ← eb, ← Complex.cpow_nat_mul]
  push_cast; ring_nf
end LocalLanglandsCorrespondence.psi
theorem LocalLanglandsCorrespondence.psiCh (A : GaloisWeilCharacterProperties) (_B : GaloisDeligneFactorProperties) : AddCharChange :=
  LocalLanglandsCorrespondence.psi.psiCh_of A (LocalLanglandsCorrespondence.psi.dualZetaIntegralMulShift_of_measureShift LocalLanglandsCorrespondence.psi.sdvShift) (LocalLanglandsCorrespondence.psi.zetaE LocalLanglandsCorrespondence.psi.sdvShift) LocalLanglandsCorrespondence.psi.tateRatio
end
end
section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL
theorem M.as' : Asm := M.as (psiCh galA M.gb)
theorem end1_holds : CorrespondenceOfGlobalInputs := fun I => M.supercuspidalCorrespondence_of_addCharChange (psiCh galA M.gb) I
end LocalLanglandsCorrespondence
end
