import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Point
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Witness

set_option autoImplicit false

open scoped MatrixGroups ModularForm Topology UpperHalfPlane Real
open Filter Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

namespace Transport

variable {K₀ : IntermediateField ℚ ℂ} {n g q l N : ℕ} [Fact q.Prime] {Φ : Raw K₀ n g} {Z : Lin n g}
  {A : Mat ℚ g} {v s y z : Fin n → ℂ} {io : ℂ ≃+* ℂ_[q]} {β : Φ.ι ≃ CharacteristicVector₂ (g + g)} {b₀ : CharacteristicVector₂ (g + g)}
  {χ : SL(2, ℚ)} {M : SL(2, ℂ_[q])}

def moebius (M : SL(2, ℂ_[q])) (w : ℂ_[q]) : ℂ_[q] := (M 0 0 * w + M 0 1) / (M 1 0 * w + M 1 1)

theorem isMultiple_of_actsAs {ι : Type} {j : ℂ →+* ℂ_[q]} {k : ℤ} {f : ι → ℍ → ℂ}
    (hf : ∀ i, ActsAs j χ M k (f i)) {w : ℂ_[q]} (hw : ‖w‖ ≤ (q : ℝ)⁻¹) (hM : M 1 0 * w + M 1 1 ≠ 0) :
    IsMultiple (fun i => taylorSum j (f i ∣[k] toReal 1) (moebius M w))
      fun i => taylorSum j (f i ∣[k] toReal χ) w :=
  ⟨(M 1 0 * w + M 1 1) ^ k, fun i => by
    simp only [map_one, SlashAction.slash_one, hf i w hw, _root_.zpow_neg,
      mul_inv_cancel_left₀ (zpow_ne_zero k hM), moebius]⟩

theorem mul_limit_eq_one [Fact l.Prime] {ι : Type} {L : Filter ι} [L.NeBot] {γ : Mx g ℤ_[l]}
    {V : ι → Mx g ℚ_[l]} {V₀ : Mx g ℚ_[l]} (hV : Tendsto V L (𝓝 V₀))
    (h : ∀ a m, ∀ᶠ t in L, ∃ U : Mx g ℤ, V t = U.map (↑) ∧ C.IsMulVecModPow a γ (U *ᵥ m) m) : ql γ * V₀ = 1 := by
  ext i k
  have hc : Continuous fun X : Mx g ℚ_[l] => ‖(ql γ * X) i k - (1 : Mx g ℚ_[l]) i k‖ :=
    (((continuous_const.matrix_mul continuous_id).matrix_elem i k).sub continuous_const).norm
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨a, ha⟩ := PadicInt.exists_pow_neg_lt l hε
  rw [dist_eq_norm]
  refine le_trans (le_of_tendsto ((hc.tendsto _).comp hV) ?_) ha.le
  filter_upwards [h a (Pi.single k 1)] with t ⟨U, hU, hm⟩
  have key : ‖(γ * U.map ((↑) : ℤ → ℤ_[l])) i k - (1 : Mx g ℤ_[l]) i k‖ ≤ (l : ℝ) ^ (-a : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
    simpa [mul_apply, mulVec, dotProduct, one_apply, Pi.single_apply] using (congrFun hm i).symm
  have hnorm (x : ℤ_[l]) : ‖x‖ = ‖PadicInt.Coe.ringHom x‖ := rfl
  rw [hnorm] at key
  refine le_of_eq_of_le (congrArg norm ?_) key
  simp only [hU, mul_apply, one_apply, map_sub, map_sum, map_mul, map_apply, map_intCast,
    apply_ite PadicInt.Coe.ringHom, map_one, map_zero]
  rfl

namespace Setting

variable (h : Setting l N Φ Z A v io β)
include h

theorem isMultiple_at_zero {ι : Type} {b : ι → CharacteristicVector₂ (g + g)} {x : Vr g} (hM : M 1 1 ≠ 0)
    (hf : ∀ i, ActsAs io.toRingHom χ M g (thetaForm A b₀ (b i) x)) :
    IsMultiple (fun i => taylorSum io.toRingHom (thetaForm A b₀ (b i) x ∣[(g : ℤ)] toReal 1) (moebius M 0))
      fun i => io.toRingHom (X0 (Z (curvePoint v χ UpperHalfPlane.I)) (b i) x) := by
  obtain ⟨κ, -, hκ⟩ := h.thetaForm_slash b₀ χ UpperHalfPlane.I
  exact (isMultiple_of_actsAs hf (by simp) (by simpa using hM)).trans
    ⟨io.toRingHom κ, fun i => by simp only [taylorSum_at_zero, hκ, map_mul]⟩

theorem sieg (hz : Complex.I • v ∈ Φ.T) (τ : ℍ) : Sieg (Z ((τ : ℂ) • v)) := by
  obtain ⟨c, hS⟩ := h.std
  refine ⟨((hS.rng.2 _).1 ⟨_, rfl⟩).1, ?_⟩
  have e : (Z ((τ : ℂ) • v)).map Complex.im = τ.im • (Z (Complex.I • v)).map Complex.im := by
    rw [h.curve, h.curve]
    ext
    simp [curvePeriod]
  exact e ▸ (hS.sieg _ hz).1.2.smul τ.im_pos

theorem centre (hz : Complex.I • v ∈ Φ.T) (hM : M 1 1 ≠ 0) (hy : curvePoint v χ UpperHalfPlane.I = y)
    (hf : ∀ b, ActsAs io.toRingHom χ M g (thetaForm A b₀ b 0))
    (hs : HasParameter l Φ Z A z io β b₀ 1 s (moebius M 0)) :
    C.MemDiscOf Φ K₀ io.toRingHom y z ∧ Φ.y y = Φ.y s ∧ nul (Z y) b₀ ≠ 0 := by
  obtain ⟨c, hS⟩ := h.std
  have hm := h.isMultiple_at_zero hM hf
  simp only [LevelRing.Z.X0_zero, hy] at hm
  obtain ⟨a, ha⟩ := ((hm.symm hs.ne_zero).trans hs.null).exists_smul
  have hT := hS.sat s hs.close.1 y a (hy ▸ h.sieg hz _) ha
  have e := regular_eq_of_thetaNull_eq_smul hS hT hs.close.1 ha
  exact ⟨⟨hT, fun G hG => e G hG ▸ hs.close.2 G hG⟩,
    funext fun i => e (Φ.y · i) (pol_le (coordinate_mem_polynomialSubring i)), (map_ne_zero _).1 (hm.ne_zero hs.ne_zero)⟩

variable [Fact l.Prime] {γ : Mx g ℤ_[l]}

theorem legendre (y) (hy : y ∈ Φ.T) : AH.Leg ((2 * π * Complex.I : ℂ) • Φ.per y) :=
  h.std.elim fun c hS => ((preRow K₀ n g Φ Z c l hS h.fam).1.dom.2.2 y hy).2

theorem tate {u : SL(2, ℚ_[l])} {L : Ultrafilter SL(2, ℚ)} (hu : Tendsto (toPadic l) L (𝓝 u))
    (hL : ∀ k f, IsFormOver (integersAt io.toRingHom) k f → ∀ᶠ χ in L, ActsAs io.toRingHom χ M k f)
    (hχ : ∀ᶠ χ' in L, ∃ δ ∈ CongruenceSubgroup.Gamma N, χ = toRat δ * χ') (hM : M 1 1 ≠ 0)
    (hy : curvePoint v χ UpperHalfPlane.I = y) (hz : C.G0 Φ io.toRingHom z)
    (hγ : Tr Φ io.toRingHom y z γ) (hs : HasParameter l Φ Z A z io β b₀ 1 s (moebius M 0))
    (e : Φ.y y = Φ.y s) : ql γ * (curveAction A χ).map ((↑) : ℚ → ℚ_[l]) = curveAction A u := by
  suffices key : ql γ * curveAction A (toPadic l χ * u⁻¹) = 1 by
    rw [← one_mul (curveAction A u), ← key, mul_assoc, curveAction_mul_curveAction h.det,
      inv_mul_cancel_right, ratCast_curveAction]
  refine mul_limit_eq_one ((continuous_curveAction.tendsto _).comp (hu.inv.const_mul _)) fun a m => ?_
  filter_upwards [hχ, eventually_all.2 fun i => hL _ _ (h.isForm b₀ (β i) a (8 • m))]
    with χ' ⟨δ, hδ, hχ⟩ hf
  obtain ⟨U, hU, hθ⟩ := h.level.transform δ hδ
  refine ⟨U, ?_, ?_⟩
  · rw [Function.comp_apply, hχ, map_mul, mul_inv_cancel_right, ← ratCast_curveAction, ← hU]
    ext
    simp [zq]
  have hx := (hs.close.symm hz.1).near C.near_self
  obtain ⟨i, hi⟩ := ((C.pt_val h.standing hz hx).sep h.standing a m).1
  refine ((C.towerPointData_of_transition h.standing hz hγ hx).iff a _ m).1
    (IsMultiple.trans ?_ (((hs.torsion a m).trans (h.isMultiple_at_zero hM hf)).symm hi))
  rw [← e, C.val_self h.standing hγ.1]
  obtain ⟨κ, -, hκ⟩ := hθ (toReal χ' • UpperHalfPlane.I)
  obtain ⟨ν, hν⟩ := h.theta y hγ.1
  have hτ : toReal χ • UpperHalfPlane.I = δ • toReal χ' • UpperHalfPlane.I := by
    rw [hχ, map_mul, mul_smul]
    exact congrArg (· • _) (Units.ext (by ext; simp) : _ = Matrix.SpecialLinearGroup.mapGL ℝ δ)
  have hr : rr (l ^ a) (8 • U *ᵥ m) = qr (zq U) *ᵥ rr (l ^ a) (8 • m) := by
    rw [← mulVec_smul]
    ext
    simp [rr, qr, zq, mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
  refine IsMultiple.map ⟨ν * κ, fun i => ?_⟩ io.toRingHom
  simp only [hν]
  rw [← hy, curvePoint, curvePoint, h.curve, h.curve, hτ, hr, hκ, mul_assoc]

theorem isUnit_transport (hz : z ∈ Φ.T) (hg : Φ.Good io.toRingHom z) {x : Fin n → ℂ_[q]}
    (hx : Φ.Near io.toRingHom z x) : IsUnit (Jm Φ io.toRingHom z x) :=
  .of_mul_eq_one _ ((LevelRing.Z.mul_adj one_ne_zero
    ((C.frameMatrix_isSymplectic h.fam h.legendre hz hg hx).trans (one_smul _ _).symm)).2.1.trans (one_smul _ _))

theorem deRham {B : SL(2, ℂ_[q])}
    (hB : ∀ w, (io.toRingHom Complex.I + io.toRingHom (2 * π * Complex.I)⁻¹ * w) * (B 1 0 * w + B 1 1) =
      B 0 0 * w + B 0 1)
    (hz : z ∈ Φ.T) (hg : Φ.Good io.toRingHom z) (hγ : Tr Φ io.toRingHom y z γ) (hM : M 1 1 ≠ 0)
    (hf : ∀ b, ActsAs io.toRingHom χ M g (thetaForm A b₀ b 0))
    (h₁ : ∀ᶠ w in 𝓝 (moebius M 0), ∃ s, HasParameter l Φ Z A z io β b₀ 1 s w)
    (h₂ : ∀ᶠ w in 𝓝 0, ∃ s, HasParameter l Φ Z A y io β b₀ χ s w) : ∃ o : Mat ℂ_[q] g, o.det ≠ 0 ∧
      Jm Φ io.toRingHom y (io.toRingHom ∘ Φ.y z) * ((Φ.per y).map io.toRingHom *
        frame A (Matrix.SpecialLinearGroup.map (Rat.castHom ℂ_[q]) χ)) =
      (Φ.per z).map io.toRingHom * frame A (B * M * B⁻¹) * AH.blk o 0 0 o := by
  obtain ⟨c, hS⟩ := h.std
  have hgy := (C.tr_good h.standing h.legendre hz hg hγ).1
  obtain ⟨γ', hγ'⟩ := C.tr_of_cl h.standing (C.g0 hγ.1 hgy)
    ((C.cl_of_tr h.standing (C.g0 hz hg) hγ).symm hz)
  have hunit {t} (ht : t ∈ Φ.T) (m : SL(2, ℂ_[q])) : IsUnit ((Φ.per t).map io.toRingHom * frame A m) :=
    (((isUnit_iff_isUnit_det _).2 (h.fam.per_unit ht)).map io.toRingHom.mapMatrix).mul
      (isUnit_frame h.det m)
  have hleft := (h.isUnit_transport hγ.1 hgy hγ.2.1).mul
    (hunit hγ.1 (Matrix.SpecialLinearGroup.map (Rat.castHom ℂ_[q]) χ))
  obtain ⟨X, hX⟩ := (hunit hz (B * M * B⁻¹)).dvd (a := hleft.unit.1)
  rw [IsUnit.unit_spec] at hX
  suffices ∃ o, X = AH.blk o 0 0 o by
    obtain ⟨o, rfl⟩ := this
    rw [hX, isUnit_iff_isUnit_det, det_mul, det_blk] at hleft
    exact ⟨o, right_ne_zero_of_mul (right_ne_zero_of_mul hleft.ne_zero), hX⟩
  have hinj := (add_right_injective (io.toRingHom Complex.I)).comp
    (mul_right_injective₀ ((map_ne_zero io.toRingHom).2 (inv_ne_zero Complex.two_pi_I_ne_zero)))
  refine eq_blk_of_infinite fun hfin => infinite_of_mem_nhds (0 : ℂ_[q]) ?_ (hfin.preimage hinj.injOn)
  have hden : ContinuousAt (fun w => M 1 0 * w + M 1 1) 0 := by fun_prop
  have hmoe : ContinuousAt (moebius M) 0 := ContinuousAt.div (by fun_prop) hden (by simpa using hM)
  filter_upwards [hmoe.eventually h₁, h₂, hden.eventually_ne (y := 0) (by simpa using hM),
    Metric.closedBall_mem_nhds (0 : ℂ_[q]) (inv_pos.2 (one_pos.trans (W.p1 (p := q))))]
    with w ⟨s, hs⟩ ⟨t, ht⟩ hw hq
  obtain ⟨a, ha⟩ := (((hs.null.symm hs.ne_zero).trans
    (isMultiple_of_actsAs hf (mem_closedBall_zero_iff.1 hq) hw)).trans ht.null).exists_smul
  have e : Φ.y s = Φ.y t :=
    funext fun i => regular_eq_of_thetaNull_eq_smul hS hs.close.1 ht.close.1 ha (Φ.y · i) (pol_le (coordinate_mem_polynomialSubring i))
  refine ⟨_, (h.isUnit_transport hz hg ((hs.close.symm hz).near C.near_self)).mul
    (hunit hz (B * M * B⁻¹)), ?_, ?_⟩
  · have key := ((hs.slope.mul_dualAction B (hB _)).mul_dualAction M (div_mul_cancel₀ _ hw)).mul_dualAction
      (τ := io.toRingHom Complex.I + io.toRingHom (2 * π * Complex.I)⁻¹ * w) B⁻¹ (by
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
        change w * (-B 1 0 * _ + B 0 0) = B 1 1 * _ + -B 0 1
        linear_combination -hB w)
    simpa only [mul_assoc, ← map_mul (dualAction g), ← frame_mul, map_one, one_mul,
      Function.comp_apply] using key
  · rw [mul_assoc, ← hX, ← mul_assoc, e,
      (C.tr_good h.standing h.legendre hγ.1 hgy hγ').2 _ ((ht.close.symm hγ.1).near C.near_self),
      ← mul_assoc]
    exact ht.slope

end Setting

theorem exists_affine (a : ℂ_[q]) {b : ℂ_[q]} (hb : b ≠ 0) :
    ∃ B : SL(2, ℂ_[q]), ∀ w, (a + b * w) * (B 1 0 * w + B 1 1) = B 0 0 * w + B 0 1 := by
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_eq_mul_self b
  have hr := left_ne_zero_of_mul hb
  refine ⟨⟨!![r, a / r; 0, r⁻¹], by simp [hr]⟩, fun w => ?_⟩
  change _ * (0 * w + r⁻¹) = r * w + a / r
  field_simp
  ring

end Transport

open Transport in
theorem transportStep (hF : FormsStep) : TransportStep := by
  intro K₀ n g Φ Z c l _ hS hΦ A v N q _ io hg hA hv hN hqN hq ⟨hz, _⟩ hgood
  obtain ⟨β, hβ⟩ := hS.th
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn => by
    subst hn
    have := (hS.sieg _ hz).1.2.diag_pos (i := ⟨0, hg⟩)
    rw [Subsingleton.elim (Complex.I • v) 0, map_zero] at this
    simp at this
  have h : Setting l N Φ Z A v io β := ⟨⟨c, hS⟩, hΦ, hn, hA, fun τ => by simp [hv, curvePeriod], hN, hqN,
    fun hd => hgood.1 ((hd.mul_left 2).trans hΦ.b_dvd.2.2), hq, hF,
    fun z hz => (hβ z hz).imp fun ν hν M m i => by
      rw [← hν.2, Raw.Y]
      congr 1
      ext
      simp [rc, rr, rq]⟩
  obtain ⟨i, hi⟩ := ((C.pt_ev (RingHom.id ℂ) hz).sep h.standing 0 0).1
  have hpar := h.eventually_hasParameter (χ := 1)
    (fun a b => ⟨0, if a = b then 1 else 0, by simp [one_apply]⟩) (by simp [curvePoint]) hz hgood
    ((h.null_multiple hz _).ne_zero hi)
  obtain ⟨B, hB⟩ := exists_affine (io.toRingHom Complex.I)
    ((map_ne_zero io.toRingHom).2 (inv_ne_zero Complex.two_pi_I_ne_zero))
  have hlim : Tendsto (fun M : SL(2, ℂ_[q]) => moebius M 0) (𝓝 1) (𝓝 0) := by
    simpa [moebius, Pi.div_def] using ((Transport.continuous_entry (F := ℂ_[q]) 0 1).tendsto 1).div
      ((Transport.continuous_entry 1 1).tendsto 1) (by simp)
  refine ⟨B, ?_⟩
  filter_upwards [hlim.eventually hpar.eventually_nhds,
    ((Transport.continuous_entry (F := ℂ_[q]) 1 1).continuousAt (x := 1)).eventually_ne (y := 0) (by simp)]
    with M hpar hM u hu
  obtain ⟨L, hu, hl, hL⟩ := exists_ultrafilter hu
  obtain ⟨χ, hχ, hcong, hf⟩ := (hl.and ((eventually_congruent hu hl hN.ne_zero).and
    (eventually_all.2 fun b => hL _ _ (h.isForm_null (β i) b)))).exists
  obtain ⟨s, hs⟩ := hpar.self_of_nhds
  obtain ⟨hcl, e, h0⟩ := h.centre hz hM rfl hf hs
  obtain ⟨γ, hγ⟩ := C.tr_of_cl h.standing (C.g0 hz hgood) hcl
  have hgy := (C.tr_good h.standing h.legendre hz hgood hγ).1
  obtain ⟨o, ho, key⟩ :=
    h.deRham hB hz hgood hγ hM hf hpar (h.eventually_hasParameter hχ rfl hγ.1 hgy h0)
  refine ⟨χ, curvePoint v χ UpperHalfPlane.I, γ, o, rfl, hgy, hγ,
    h.tate hu hL hcong hM rfl (C.g0 hz hgood) hγ hs e, ho, ?_⟩
  rw [map_ratCast_mul, ratCast_curveAction, mul_assoc _ (curveAction A _), curveAction_mul_basis_inv hA,
    curveAction_mul_basis_inv hA, mul_assoc]
  exact key

end MainClauses.AnabelianReciprocity.ProP.Seeds
