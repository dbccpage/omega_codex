import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.InertiaCompact
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InertiaMultiplicity.EigenvalueOneMultiplicity
set_option autoImplicit false
open scoped Classical
open Matrix
noncomputable section
namespace ArtinGaloisProofs.e_e53
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {m : ℕ}

def tw (V : WD x m) (μ : x.W →* ℂˣ) : x.W →* Mat m where
  toFun w := ((μ w)⁻¹ : ℂˣ).val • V.ρ w
  map_one' := by simp
  map_mul' a b := by simp [smul_smul, mul_comm]

theorem twApp (V : WD x m) (μ : x.W →* ℂˣ) (w) : tw V μ w = ((μ w)⁻¹ : ℂˣ).val • V.ρ w := rfl

theorem twTr (V : WD x m) (μ : x.W →* ℂˣ) (w) : (tw V μ w).trace = (μ w : ℂ)⁻¹ * V.tr w := by
  simp [twApp, WD.tr]

theorem twFix (V : WD x m) (μ : x.W →* ℂˣ) (w) (v : Fin m → ℂ) :
    v ∈ LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : Mat m)).mulVecLin ↔ tw V μ w *ᵥ v = v := by
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, sub_eq_zero, smul_mulVec, one_mulVec, twApp, smul_mulVec,
    Units.val_inv_eq_inv_val, inv_smul_eq_iff₀ (μ w).ne_zero]

theorem kerMem (f : x.W →* Mat m) (w : x.W) : w ∈ f.toHomUnits.ker ↔ f w = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; rfl

theorem twOpen (V : WD x m) {μ : x.W →* ℂˣ} (hμ : IsOpen {w | μ w = 1}) : IsOpen {w | tw V μ w = 1} := by
  let H : Subgroup x.W := V.ρ.toHomUnits.ker ⊓ μ.ker
  have e : (H : Set x.W) = {w | V.ρ w = 1} ∩ {w | μ w = 1} := by
    ext w
    simp only [H, SetLike.mem_coe, Subgroup.mem_inf, kerMem]
    rfl
  have := Subgroup.isOpen_mono (H₁ := H) (H₂ := (tw V μ).toHomUnits.ker) (fun w hw => by
    have h1 : V.ρ w = 1 ∧ μ w = 1 := by rw [← SetLike.mem_coe, e] at hw; exact hw
    rw [kerMem]; simp [twApp, h1]) (by rw [e]; exact V.smooth.inter hμ)
  convert this using 1
  ext w; rw [SetLike.mem_coe, kerMem]; rfl

theorem isSemisimple_twist (V : WD x m) (μ : x.W →* ℂˣ) (w) : Module.End.IsSemisimple (tw V μ w).mulVecLin := by
  have : (tw V μ w).mulVecLin = ((μ w)⁻¹ : ℂˣ).val • (V.ρ w).mulVecLin := by
    ext v; simp [twApp]
  rw [this]; exact Module.End.IsSemisimple_smul _ (V.ss w)

def d (V : WD x m) (μ : x.W →* ℂˣ) : ℕ := Module.finrank ℂ
  (⨅ w, ⨅ _ : deg w = 0, LinearMap.ker (V.ρ w - (μ w : ℂ) • (1 : Mat m)).mulVecLin : Submodule ℂ (Fin m → ℂ))

variable {ι : Type} [Fintype ι] {n : ι → ℕ} {Φ : x.W}

theorem avg (hΦ : deg Φ = -1) (V : ∀ i, WD x (n i)) (μ : ι → x.W →* ℂˣ) (hμ : ∀ i, IsOpen {w | μ i w = 1}) :
    ∃ T : Finset (∀ i, Mat (n i)), T.Nonempty ∧ (∀ g ∈ T, ∃ s, deg s = 0 ∧ ∀ i, g i = tw (V i) (μ i) s) ∧
      ∀ i, (∀ w, deg w = 0 → tw (V i) (μ i) w * ((T.card : ℂ)⁻¹ • ∑ g ∈ T, g i) = (T.card : ℂ)⁻¹ • ∑ g ∈ T, g i) ∧
        ∀ w, Commute (tw (V i) (μ i) w) ((T.card : ℂ)⁻¹ • ∑ g ∈ T, g i) := by
  let f : {w : x.W | deg w = 0} → ∀ i, Mat (n i) := fun s i => tw (V i) (μ i) s.1
  have := isCompact_iff_compactSpace.1 (isCompact_inertia_deg_eq_zero hΦ)
  have lc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun s => ?_
    have ho : IsOpen {t : x.W | ∀ i, tw (V i) (μ i) (s.1⁻¹ * t) = 1} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => (twOpen (V i) (hμ i)).preimage (continuous_const_mul _)
    have := (ho.preimage continuous_subtype_val).mem_nhds (x := s) (fun i => by
      show tw (V i) (μ i) (s.1⁻¹ * s.1) = 1
      rw [inv_mul_cancel, map_one])
    filter_upwards [this] with t ht
    funext i
    show tw (V i) (μ i) t.1 = tw (V i) (μ i) s.1
    have h := ht i
    rw [← mul_one (tw (V i) (μ i) s.1), ← h, ← map_mul, mul_inv_cancel_left]
  let T := lc.range_finite.toFinset
  have mem : ∀ g, g ∈ T ↔ ∃ s, f s = g := by simp [T]
  refine ⟨T, ⟨f ⟨1, weil_deg_one⟩, (mem _).2 ⟨_, rfl⟩⟩, fun g hg => ?_, fun i => ⟨fun w hw => ?_, fun w => ?_⟩⟩
  · obtain ⟨s, rfl⟩ := (mem g).1 hg
    exact ⟨s.1, s.2, fun i => rfl⟩
  · rw [mul_smul_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_bij' (fun g _ i => tw (V i) (μ i) w * g i) (fun g _ i => tw (V i) (μ i) w⁻¹ * g i)
      ?_ ?_ ?_ ?_ ?_
    · intro g hg
      obtain ⟨s, rfl⟩ := (mem g).1 hg
      exact (mem _).2 ⟨⟨w * s.1, show deg _ = 0 by rw [dgMul, hw, s.2]; rfl⟩, funext fun i => by simp [f]⟩
    · intro g hg
      obtain ⟨s, rfl⟩ := (mem g).1 hg
      exact (mem _).2 ⟨⟨w⁻¹ * s.1, show deg _ = 0 by rw [dgMul, deg_inv_weil, hw, s.2]; rfl⟩, funext fun i => by simp [f]⟩
    · intro g _; funext i; simp [← mul_assoc, ← map_mul]
    · intro g _; funext i; simp [← mul_assoc, ← map_mul]
    · intro g _; rfl
  · show _ = _
    · rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_bij' (fun g _ i => tw (V i) (μ i) w * g i * tw (V i) (μ i) w⁻¹)
        (fun g _ i => tw (V i) (μ i) w⁻¹ * g i * tw (V i) (μ i) w) ?_ ?_ ?_ ?_ ?_
      · intro g hg
        obtain ⟨s, rfl⟩ := (mem g).1 hg
        exact (mem _).2 ⟨⟨w * s.1 * w⁻¹, show deg _ = 0 by rw [dgMul, dgMul, deg_inv_weil, s.2]; ring⟩,
          funext fun i => by simp [f]⟩
      · intro g hg
        obtain ⟨s, rfl⟩ := (mem g).1 hg
        exact (mem _).2 ⟨⟨w⁻¹ * s.1 * w, show deg _ = 0 by rw [dgMul, dgMul, deg_inv_weil, s.2]; ring⟩,
          funext fun i => by simp [f]⟩
      · intro g _; funext i; simp [← mul_assoc, ← map_mul]; simp [mul_assoc, ← map_mul]
      · intro g _; funext i; simp [← mul_assoc, ← map_mul]; simp [mul_assoc, ← map_mul]
      · intro g _; simp [mul_assoc, ← map_mul]

theorem lin (hΦ : deg Φ = -1) (V : ∀ i, WD x (n i)) (μ : ι → x.W →* ℂˣ) (hμ : ∀ i, IsOpen {w | μ i w = 1}) (c : ι → ℂ) :
    ((∀ w, deg w = 0 → ∑ i, c i * ((μ i w : ℂ)⁻¹ * (V i).tr w) = 0) → ∑ i, c i * (d (V i) (μ i) : ℂ) = 0) ∧
    ((∀ w, ∑ i, c i * ((μ i w : ℂ)⁻¹ * (V i).tr w) = 0) → ∑ i, c i * (ArtinGalois.Par.mult (V i) (μ i) : ℂ) = 0) := by
  obtain ⟨T, hne, hT, hE⟩ := avg hΦ V μ hμ
  have hc : (T.card : ℂ) ≠ 0 := by simpa using hne.card_pos.ne'
  let E : ∀ i, Mat (n i) := fun i => (T.card : ℂ)⁻¹ • ∑ g ∈ T, g i
  have LevelThetaFixedPoints : ∀ i v, (∀ w, deg w = 0 → tw (V i) (μ i) w *ᵥ v = v) → E i *ᵥ v = v := by
    intro i v hv
    have : ∑ g ∈ T, g i *ᵥ v = (T.card : ℂ) • v := by
      rw [Finset.sum_congr rfl fun g hg => (show g i *ᵥ v = v by
        obtain ⟨s, hs, e⟩ := hT g hg; rw [e i, hv s hs]), Finset.sum_const, Nat.cast_smul_eq_nsmul]
    simp only [E, smul_mulVec, sum_mulVec, this, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have fixE : ∀ i v w, deg w = 0 → tw (V i) (μ i) w *ᵥ (E i *ᵥ v) = E i *ᵥ v := fun i v w hw => by
    rw [mulVec_mulVec, (hE i).1 w hw]
  have hd : ∀ i, (d (V i) (μ i) : ℂ) = (E i).trace := by
    intro i
    rw [← trMv]
    refine (LinearMap.IsProj.trace ⟨fun v => ?_, fun v hv => ?_⟩).symm
    · simp only [Submodule.mem_iInf, twFix]; exact fun w hw => fixE i v w hw
    · simp only [Submodule.mem_iInf, twFix] at hv; exact LevelThetaFixedPoints i v hv
  have Eidem : ∀ i, E i * E i = E i := fun i => by
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← mulVec_mulVec]
    exact LevelThetaFixedPoints i _ fun w hw => fixE i _ w hw
  constructor
  · intro h
    simp only [hd, E, trace_smul, trace_sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨s, hs, e⟩ := hT g hg
    simp only [e, twTr]
    rw [Finset.sum_congr rfl fun i _ => mul_left_comm (c i) _ _, ← Finset.mul_sum, h s hs, mul_zero]
  · intro h
    let A : ∀ i, Mat (n i) := fun i => tw (V i) (μ i) Φ * E i
    have hss : ∀ i, Module.End.IsSemisimple (A i).mulVecLin := by
      intro i
      rw [show (A i).mulVecLin = (tw (V i) (μ i) Φ).mulVecLin * (E i).mulVecLin from Matrix.mulVecLin_mul _ _]
      refine (isSemisimple_twist _ _ _).mul_of_commute ?_ ?_
      · show _ = _
        rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← mulVecLin_mul, ← mulVecLin_mul, ((hE i).2 Φ).eq]
      · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X * (Polynomial.X - 1)) ?_ ?_
        · exact (Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℂ)))
            ⟨1, -1, by ring⟩).squarefree
        · simp only [map_mul, map_sub, Polynomial.aeval_X, map_one, mul_sub, mul_one, sub_eq_zero]
          rw [Module.End.mul_eq_comp, ← mulVecLin_mul, Eidem i]
    have hm : ∀ i, ArtinGalois.Par.mult (V i) (μ i) = Module.finrank ℂ (Module.End.eigenspace (A i).mulVecLin 1) := by
      intro i
      unfold ArtinGalois.Par.mult
      refine congrArg (fun S : Submodule ℂ (Fin (n i) → ℂ) => Module.finrank ℂ S) ?_
      ext v
      simp only [Submodule.mem_iInf, twFix, Module.End.mem_eigenspace_iff, one_smul, mulVecLin_apply, A]
      constructor
      · intro hv
        rw [← mulVec_mulVec, LevelThetaFixedPoints i v fun w _ => hv w, hv Φ]
      · intro hv
        have hv2 : E i *ᵥ v = v := by
          conv_rhs => rw [← hv]
          conv_lhs => rw [← hv, mulVec_mulVec, ← mul_assoc, ← ((hE i).2 Φ).eq, mul_assoc, Eidem i]
        let S : Subgroup x.W :=
          { carrier := {w | tw (V i) (μ i) w *ᵥ v = v}
            one_mem' := by simp
            mul_mem' := fun {a b} ha hb => by
              show tw (V i) (μ i) (a * b) *ᵥ v = v
              rw [map_mul, ← mulVec_mulVec, hb, ha]
            inv_mem' := fun {a} ha => by
              show tw (V i) (μ i) a⁻¹ *ᵥ v = v
              conv_lhs => rw [← show tw (V i) (μ i) a *ᵥ v = v from ha]
              rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec] }
        have h1 : Φ ∈ S := by
          show tw (V i) (μ i) Φ *ᵥ v = v
          conv_lhs => rw [← hv2]
          rwa [mulVec_mulVec]
        intro w
        have h0 : w * Φ ^ deg w ∈ S := by
          show tw (V i) (μ i) _ *ᵥ v = v
          conv_lhs => rw [← hv2]
          conv_rhs => rw [← hv2]
          exact fixE i v _ (by rw [dgMul, weil_deg_zpow, hΦ]; ring)
        have := S.mul_mem h0 (S.inv_mem (S.zpow_mem h1 (deg w)))
        rwa [mul_inv_cancel_right] at this
    simp only [hm]
    refine linOne A c hss fun k hk => ?_
    have hk' : ∀ i, A i ^ k = tw (V i) (μ i) (Φ ^ k) * E i := fun i => by
      rw [show A i = tw (V i) (μ i) Φ * E i from rfl, ((hE i).2 Φ).mul_pow, map_pow,
        (show IsIdempotentElem (E i) from Eidem i).pow_eq hk.ne']
    simp only [hk', E, mul_smul_comm, Finset.mul_sum, trace_smul, trace_sum, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    obtain ⟨s, hs, e⟩ := hT g hg
    simp only [e, ← map_mul, twTr]
    rw [Finset.sum_congr rfl fun i _ => mul_left_comm (c i) _ _, ← Finset.mul_sum, h _, mul_zero]

end ArtinGaloisProofs.e_e53
