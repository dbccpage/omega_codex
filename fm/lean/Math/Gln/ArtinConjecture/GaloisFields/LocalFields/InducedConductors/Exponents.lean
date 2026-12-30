import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.EpsilonOfSums
set_option autoImplicit false
open scoped Classical
open Matrix Complex
noncomputable section
namespace ArtinGaloisProofs.ConductorExponentInduction
open LocalCorrespondence LocalCorrespondence.LF
open LocalCorrespondence.LocalFieldBasicFacts (twistWeilDeligne₂)

variable {x y : LocalCorrespondence.LF} {n m : ℕ} {a : ArtinMapFamily} {ε : EpsilonFactorFunction}

theorem inv_stable (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inv, V.ρ Φ *ᵥ u ∈ V.inv := by
  intro u hu
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at hu ⊢
  intro w hw
  have hd : deg (Φ⁻¹ * w * Φ) = 0 := by
    rw [ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_mul, ArtinGaloisProofs.SmallParameterLocalFactorBounds.deg_inv, hw]; ring
  rw [Matrix.mulVec_mulVec, ← map_mul, show w * Φ = Φ * (Φ⁻¹ * w * Φ) by group, map_mul, ← Matrix.mulVec_mulVec,
    hu _ hd]

theorem invN_stable (V : WD x n) (Φ : x.W) : ∀ u ∈ V.inertiaInvariantsKerMonodromy, V.ρ Φ *ᵥ u ∈ V.inertiaInvariantsKerMonodromy := by
  intro u hu
  refine ⟨inv_stable V Φ u hu.1, ?_⟩
  have h0 : V.N *ᵥ u = 0 := hu.2
  have h := congrArg (· *ᵥ u) (V.rel Φ)
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at h
  show V.N *ᵥ (V.ρ Φ *ᵥ u) = 0
  exact (smul_eq_zero.1 h.symm).resolve_left (LocalCorrespondence.LocalFieldBasicFacts.nrm_ne 1 Φ)

theorem expo_detOn_finrank_mul_lq (V : WD x n) (Φ : x.W) (S : Submodule ℂ (Fin n → ℂ)) (hS : ∀ u ∈ S, V.ρ Φ *ᵥ u ∈ S) :
    IsExponentialMonomial (fun s => detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) S) (Module.finrank ℂ S * lq x) := by
  have hA : ∀ u ∈ S, (V.ρ Φ).mulVecLin u ∈ S := hS
  refine ⟨(-1) ^ Module.finrank ℂ S * LinearMap.det ((V.ρ Φ).mulVecLin.restrict hA), ?_, fun s => ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_).map (LinearMap.det (M := S) (A := ℂ))).ne_zero
    refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext ?_
    have h0 : V.ρ Φ *ᵥ (u : Fin n → ℂ) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hu)
    have h1 : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ (u : Fin n → ℂ)) = u := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at h1
    exact h1.symm
  · have hc : ∀ u ∈ S, (-(x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin u ∈ S := fun u hu => by
      rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec]; exact S.smul_mem _ (hS u hu)
    have hr : (-(x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hc =
        (-(x.q : ℂ) ^ (-s)) • (V.ρ Φ).mulVecLin.restrict hA :=
      LinearMap.ext fun u => Subtype.ext (by simp [Matrix.smul_mulVec])
    show detOn _ S = _
    rw [detOn, dif_pos hc, hr, LinearMap.det_smul, neg_pow, q_cpow, ← Complex.exp_nat_mul,
      show (Module.finrank ℂ S : ℂ) * ((lq x : ℂ) * -s) = -(((Module.finrank ℂ S * lq x : ℝ) : ℂ) * s) by
        push_cast; ring]
    ring

theorem expo_div_sub {G H : ℂ → ℂ} {g h : ℝ} (hG : IsExponentialMonomial G g) (hH : IsExponentialMonomial H h) : IsExponentialMonomial (fun s => G s / H s) (g - h) := by
  obtain ⟨b, hb, e⟩ := hG
  obtain ⟨b', hb', e'⟩ := hH
  refine ⟨b / b', div_ne_zero hb hb', fun s => ?_⟩
  show G s / H s = _
  rw [e, e', mul_div_mul_comm, ← Complex.exp_sub]
  congr 2
  push_cast; ring

theorem exponent_mul {G H : ℂ → ℂ} {g h : ℝ} (hG : IsExponentialMonomial G g) (hH : IsExponentialMonomial H h) : IsExponentialMonomial (fun s => G s * H s) (g + h) := by
  obtain ⟨b, hb, e⟩ := hG
  obtain ⟨b', hb', e'⟩ := hH
  refine ⟨b * b', mul_ne_zero hb hb', fun s => ?_⟩
  show G s * H s = _
  rw [e, e', mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem expo_prod_sum {ι : Type} (t : Finset ι) {G : ι → ℂ → ℂ} {g : ι → ℝ} (h : ∀ i ∈ t, IsExponentialMonomial (G i) (g i)) :
    IsExponentialMonomial (fun s => ∏ i ∈ t, G i s) (∑ i ∈ t, g i) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun s => by simp⟩
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact exponent_mul (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem eps_parts (hm : ArtinGalois.DeligneLocalConstants.EpsMono) {r : Rec} (hI : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) {Φ : x.W}
    (hΦ : deg Φ = -1) : ∃ (b : ℂ) (f : ℤ) (g : ℝ), b ≠ 0 ∧ (∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((f : ℂ) * s))) ∧
      IsExponentialMonomial (fun s => ε x D.ψ (V.tr * nrm s)) g ∧ |(f : ℝ) * lq x - g| ≤ n * lq x := by
  obtain ⟨⟨b, f, hb, hf⟩, -⟩ := hm a ε r hI x D n V Φ hΦ
  have h1 := expo_detOn_finrank_mul_lq V Φ V.inv (inv_stable V Φ)
  have h2 := expo_detOn_finrank_mul_lq V Φ V.inertiaInvariantsKerMonodromy (invN_stable V Φ)
  have h3 := expo_div_sub h1 h2
  have h4 : IsExponentialMonomial (fun s => V.eps ε Φ D.ψ s) (f * lq x) := ⟨b, hb, fun s => by
    show V.eps ε Φ D.ψ s = _
    rw [hf, q_cpow]; congr 2; push_cast; ring⟩
  have h5 := expo_div_sub h4 h3
  refine ⟨b, f, (f : ℝ) * lq x - (Module.finrank ℂ V.inv * lq x - Module.finrank ℂ V.inertiaInvariantsKerMonodromy * lq x), hb, hf, ?_, ?_⟩
  · convert h5 using 1
    funext s
    obtain ⟨c, hc, e⟩ := h3
    simp only at e
    rw [WD.eps, mul_div_assoc, div_self]
    · rw [mul_one]
    · rw [e]; exact mul_ne_zero hc (Complex.exp_ne_zero _)
  · rw [sub_sub_cancel, ← sub_mul, abs_mul, abs_of_pos (lq_pos x)]
    refine mul_le_mul_of_nonneg_right ?_ (lq_pos x).le
    have i1 : Module.finrank ℂ V.inertiaInvariantsKerMonodromy ≤ Module.finrank ℂ V.inv := Submodule.finrank_mono inf_le_left
    have i2 : Module.finrank ℂ V.inv ≤ n := (Submodule.finrank_le _).trans (by simp)
    rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 i1))]
    have := (Nat.cast_le (α := ℝ)).2 i2
    linarith [(Module.finrank ℂ V.inertiaInvariantsKerMonodromy).cast_nonneg (α := ℝ)]

theorem expo_epsilon_tensor_unramified (hE : IsEps a ε) (D : Ms x) {k l : ℕ} {C : WD x m} {P : WD x k} {V : WD x l}
    (ht : V.tr = C.tr * P.tr) (hP : P.inv = ⊤) {Φ : x.W} (hΦ : deg Φ = -1) {g : ℝ}
    (hg : IsExponentialMonomial (fun z => ε x D.ψ (C.tr * nrm z)) g) : IsExponentialMonomial (fun z => ε x D.ψ (V.tr * nrm z)) (k * g) := by
  obtain ⟨κ, _, c, hk, hc⟩ := unr_tr hP hΦ
  have e : ∀ z, ε x D.ψ (V.tr * nrm z) = ∏ i, ε x D.ψ (C.tr * nrm (c i + z)) := by
    intro z
    have h := eps_sum hE D (fun i => twistWeilDeligne₂ C (c i + z)) (twistWeilDeligne₂ V z) (by
      simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, ht, hc, Finset.mul_sum, Finset.sum_mul, nrm_add, mul_assoc])
    simp only [LocalCorrespondence.LocalFieldBasicFacts.tr_tw] at h
    exact h
  obtain ⟨b, hb, hbe⟩ := hg
  refine ⟨∏ i, b * Complex.exp (-((g : ℂ) * c i)), Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero hb (Complex.exp_ne_zero _), fun z => ?_⟩
  show ε x D.ψ (V.tr * nrm z) = _
  rw [e, show Complex.exp (-(((k * g : ℝ) : ℂ) * z)) = ∏ _i : κ, Complex.exp (-((g : ℂ) * z)) by
    rw [Finset.prod_const, Finset.card_univ, hk, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show ε x D.ψ (C.tr * nrm (c i + z)) = _ from hbe _, mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem epsilon_exponent_induced (hE : IsEps a ε) (e : Ext x y) {σ : ℝ}
    (hσ : ∀ w' w, e.Im w' w → ∀ s : ℂ, nrm s w = nrm ((σ : ℂ) * s) w') (D : Ms x) (D' : Ms y)
    (hD : ∀ b, D'.ψ b = D.ψ (e.tr b)) {V : WD y m} {U : WD x n}
    (h : WD.IsInd (fun _ : Unit => e) (fun _ => V) U) {g : ℝ} (hg : IsExponentialMonomial (fun z => ε y D'.ψ (V.tr * nrm z)) g) :
    IsExponentialMonomial (fun s => ε x D.ψ (U.tr * nrm s)) (σ * g) := by
  obtain ⟨b, hb, hbe⟩ := hg
  refine ⟨ε x D.ψ U.tr / ε y D'.ψ V.tr * b, mul_ne_zero (div_ne_zero (hE.ne x D n U) (hE.ne y D' m V)) hb, fun s => ?_⟩
  have h1 := hE.ind x y e D D' m n V (twistWeilDeligne₂ V ((σ : ℂ) * s)) U (twistWeilDeligne₂ U s) hD h (ind_tw e hσ h s)
  rw [LocalCorrespondence.LocalFieldBasicFacts.tr_tw, LocalCorrespondence.LocalFieldBasicFacts.tr_tw, show ε y D'.ψ (V.tr * nrm ((σ : ℂ) * s)) = _ from hbe _] at h1
  have hv := hE.ne y D' m V
  show ε x D.ψ (U.tr * nrm s) = _
  rw [show (((σ * g : ℝ) : ℂ)) * s = (g : ℂ) * ((σ : ℂ) * s) by push_cast; ring]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hv, ← h1]
  ring

end ArtinGaloisProofs.ConductorExponentInduction
