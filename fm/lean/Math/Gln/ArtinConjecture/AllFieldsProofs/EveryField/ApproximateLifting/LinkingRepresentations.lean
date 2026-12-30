import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.CentralLifting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TruncatedPowerSeriesRing.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

namespace LinkingRepresentations
open IsLocalRing

set_option linter.unusedSectionVars false
variable {n : ℕ} {E : PField p} [FiniteDimensional ℚ_[p] E] {j : ℕ} {H H₀ : LimitField p}

abbrev qm {R : Type} [CommRing R] (J : Ideal R) : Mat n R →+* Mat n (R ⧸ J) := (Ideal.Quotient.mk J).mapMatrix

theorem quotientMatrix_eq_iff {R : Type} [CommRing R] {J : Ideal R} {a b : Mat n R} : qm J a = qm J b ↔ ∀ i k, (a - b) i k ∈ J :=
  ⟨fun h i k => Ideal.Quotient.eq.1 (congrFun (congrFun h i) k), fun h => Matrix.ext fun i k => Ideal.Quotient.eq.2 (h i k)⟩

theorem qm_eq_one_iff_sub_one_mem {R : Type} [CommRing R] {J : Ideal R} {a : Mat n R} : qm J a = 1 ↔ ∀ i k, (a - 1) i k ∈ J := by
  rw [← map_one (qm (n := n) J), quotientMatrix_eq_iff]

theorem cong_iff {R : Type} [CommRing R] {J : Ideal R} {a b : Mat n R} (hb : IsUnit b) :
    Cong (J • ⊤) a b ↔ qm J a = qm J b :=
  ⟨fun h => Cong.map_eq _ (Ideal.mk_ker.ge) h, fun h => cong_of_sub hb (quotientMatrix_eq_iff.1 h)⟩

theorem isUnit_of_quotientMatrix_eq_one {a : Mat n (Rg E j)} (h : qm (TruncatedRadical₂ E j) a = 1) : IsUnit a :=
  isUnit_of_sub_one (truncatedRadical_le_jacobson E j) (qm_eq_one_iff_sub_one_mem.1 h)

theorem eq_of_le {J J' : Ideal (Rg E j)} (le : J' ≤ J) {a b : Mat n (Rg E j)} (h : qm J' a = qm J' b) : qm J a = qm J b :=
  quotientMatrix_eq_iff.2 fun i k => le (quotientMatrix_eq_iff.1 h i k)

theorem map_eq_of_le {S : Type} [CommRing S] {J : Ideal (Rg E j)} (π : Rg E j →+* S) (le : J ≤ RingHom.ker π) {a b : Mat n (Rg E j)}
    (h : qm J a = qm J b) : π.mapMatrix a = π.mapMatrix b :=
  Matrix.ext fun i k => sub_eq_zero.1 (by
    have := le (quotientMatrix_eq_iff.1 h i k)
    simpa [RingHom.mem_ker] using this)

theorem qm_IA_eq_of_mapMatrix_eq {a b : Mat n (Rg E j)} (hA : (πA E j).mapMatrix a = (πA E j).mapMatrix b)
    (hB : (πB E j).mapMatrix a = (πB E j).mapMatrix b) : qm (JointProjectionKernel E j) a = qm (JointProjectionKernel E j) b :=
  quotientMatrix_eq_iff.2 fun i k =>
    ⟨by simpa [sub_eq_zero] using congrFun (congrFun hA i) k, by simpa [sub_eq_zero] using congrFun (congrFun hB i) k⟩

theorem eq_one_of_mul {M : Type} [Monoid M] {a : M} (h : a = a * a) (u : IsUnit a) : a = 1 :=
  u.mul_left_cancel (h.symm.trans (mul_one a).symm)

variable (E j) in
def constantSection₂ : IntegerSubring₂ E ⧸ PrimePowerIdeal E j →+* Rg E j :=
  Ideal.Quotient.lift _ (cst E j) fun a ha =>
    (cst_eq E j (a := a) (b := 0) (by rw [map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero _)

variable (E j) in
abbrev reducedMatrix (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (g : 𝔾 p) : Mat n (IntegerSubring₂ E ⧸ PrimePowerIdeal E j) := qm (PrimePowerIdeal E j) (r g)

variable (E j) in
abbrev ρ (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (g : 𝔾 p) : Mat n (Rg E j) := (constantSection₂ E j).mapMatrix (reducedMatrix E j r g)

theorem πA_ρ (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (g : 𝔾 p) : (πA E j).mapMatrix (ρ E j r g) = reducedMatrix E j r g :=
  Matrix.ext fun i k => πA_cst E j (r g i k)

variable (E j) in
structure ReducedRepresentationData (H : LimitField p) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) : Prop where
  one : reducedMatrix E j r 1 = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, reducedMatrix E j r (g * h) = reducedMatrix E j r g * reducedMatrix E j r h
  cont : IsLocallyConstant fun g : H => reducedMatrix E j r g
  fx : ∀ g ∈ H, toAbsoluteGalois p g = 1 → reducedMatrix E j r g = 1
  res : ∀ g ∈ H, qm (TruncatedRadical₂ E j) (ρ E j r g) = 1

variable (E j) in
structure Approx (H : LimitField p) (J : Ideal (Rg E j)) (r : 𝔾 p → Mat n (IntegerSubring₂ E)) (y : Arc p n)
    (x : 𝔾 p → Mat n (Rg E j)) : Prop where
  cont : IsLocallyConstant fun g : H => x g
  fx : ∀ g ∈ H, toAbsoluteGalois p g = 1 → qm J (x g) = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, qm J (x (g * h)) = qm J (x g) * qm J (x h)
  unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ H.toSubgroup, qm J (x g) = 1
  baseA : ∀ g ∈ H, (πA E j).mapMatrix (x g) = reducedMatrix E j r g
  baseB : ∀ g ∈ H, (πB E j).mapMatrix (x g) = (ψ E j).mapMatrix (y g)
  res : ∀ g ∈ H, qm (TruncatedRadical₂ E j) (x g) = 1
  frame : ∀ w ∈ pPlaces p, ∃ F, qm (TruncatedRadical₂ E j) F = 1 ∧ (πA E j).mapMatrix F = 1 ∧
    ∀ g ∈ w.D ⊓ H.toSubgroup, qm J (F * x g) = qm J (ρ E j r g * F)

theorem isLocallyConstant_mono {X : Type} {f : 𝔾 p → X} (le : H ≤ H₀) (h : IsLocallyConstant fun g : H₀ => f g) :
    IsLocallyConstant fun g : H => f g :=
  h.comp_continuous (f := fun g : H => (⟨g, le g.2⟩ : H₀)) (continuous_subtype_val.subtype_mk _)

theorem ReducedRepresentationData.mono {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (h : ReducedRepresentationData E j H₀ r) (le : H ≤ H₀) : ReducedRepresentationData E j H r :=
  ⟨h.one, fun g a g' b => h.mul g (le a) g' (le b), isLocallyConstant_mono le h.cont, fun g a => h.fx g (le a),
    fun g a => h.res g (le a)⟩

theorem Approx.mono {J : Ideal (Rg E j)} {r : 𝔾 p → Mat n (IntegerSubring₂ E)} {y : Arc p n} {x : 𝔾 p → Mat n (Rg E j)}
    (h : Approx E j H₀ J r y x) (le : H ≤ H₀) : Approx E j H J r y x where
  cont := isLocallyConstant_mono le h.cont
  fx g a := h.fx g (le a)
  mul g a g' b := h.mul g (le a) g' (le b)
  unr w hw g a := h.unr w hw g ⟨a.1, le a.2⟩
  baseA g a := h.baseA g (le a)
  baseB g a := h.baseB g (le a)
  res g a := h.res g (le a)
  frame w hw := by
    obtain ⟨F, a, b, c⟩ := h.frame w hw
    exact ⟨F, a, b, fun g hg => c g ⟨hg.1, le hg.2⟩⟩

theorem further_le {D D' : Setting p} {T T' : Finset ℕ} (h : Further D T T' D') : D'.K.K ≤ D.K.K := by
  obtain ⟨F', e, -, rfl⟩ := h
  exact inf_le_left

theorem frame_all {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (R : ReducedRepresentationData E j H r) {J : Ideal (Rg E j)} {x : 𝔾 p → Mat n (Rg E j)}
    (mul : ∀ g ∈ H, ∀ h ∈ H, qm J (x (g * h)) = qm J (x g) * qm J (x h))
    (baseA : ∀ g ∈ H, (πA E j).mapMatrix (x g) = reducedMatrix E j r g) (res : ∀ g ∈ H, qm (TruncatedRadical₂ E j) (x g) = 1)
    {v : Place p} {G : Mat n (Rg E j)} (GN : qm (TruncatedRadical₂ E j) G = 1) (GA : (πA E j).mapMatrix G = 1)
    (hG : ∀ g ∈ v.D ⊓ H.toSubgroup, qm J (G * x g) = qm J (ρ E j r g * G)) {h : 𝔾 p} (hh : h ∈ H) :
    ∃ F, qm (TruncatedRadical₂ E j) F = 1 ∧ (πA E j).mapMatrix F = 1 ∧ ∀ g ∈ (h • v).D ⊓ H.toSubgroup, qm J (F * x g) = qm J (ρ E j r g * F) := by
  have hi : h⁻¹ ∈ H := inv_mem hh
  have rm : ∀ g ∈ H, ∀ g' ∈ H, qm J (ρ E j r (g * g')) = qm J (ρ E j r g) * qm J (ρ E j r g') := fun g a g' b => by
    rw [ρ, R.mul g a g' b, map_mul, map_mul]
  refine ⟨ρ E j r h * G * x h⁻¹, ?_, ?_, fun g hg => ?_⟩
  · rw [map_mul, map_mul, R.res h hh, GN, res _ hi, one_mul, one_mul]
  · rw [map_mul, map_mul, πA_ρ, GA, baseA _ hi, mul_one, ← R.mul _ hh _ hi, mul_inv_cancel, R.one]
  · have kD : h⁻¹ * g * h ∈ v.D := Place.mem_D_smul.1 hg.1
    have gH : g ∈ H := hg.2
    have kH : h⁻¹ * g * h ∈ H := mul_mem (mul_mem hi gH) hh
    have hk := hG _ ⟨kD, kH⟩
    rw [map_mul, map_mul] at hk
    simp only [map_mul]
    calc qm J (ρ E j r h) * qm J G * qm J (x h⁻¹) * qm J (x g)
        = qm J (ρ E j r h) * qm J G * qm J (x (h⁻¹ * g)) := by rw [mul h⁻¹ hi g gH]; simp only [mul_assoc]
      _ = qm J (ρ E j r h) * qm J G * (qm J (x (h⁻¹ * g * h)) * qm J (x h⁻¹)) := by
        rw [← mul _ kH _ hi, mul_inv_cancel_right]
      _ = qm J (ρ E j r h) * qm J (ρ E j r (h⁻¹ * g * h)) * qm J G * qm J (x h⁻¹) := by
        simp only [← mul_assoc]; rw [mul_assoc (qm J (ρ E j r h)) (qm J G), hk]; simp only [← mul_assoc]
      _ = qm J (ρ E j r g) * (qm J (ρ E j r h) * qm J G * qm J (x h⁻¹)) := by
        rw [← rm _ hh _ kH, show h * (h⁻¹ * g * h) = g * h by group, rm _ gH _ hh]; simp only [mul_assoc]

theorem stage {D : Setting p} {T T' : Finset ℕ} (G : Guards D T T') {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (R : ReducedRepresentationData E j D.K.K r)
    {y : Arc p n} {J J' : Ideal (Rg E j)} (hJ : J ≤ JointProjectionKernel E j) (hJ' : J' ≤ J) (hN : TruncatedRadical₂ E j * J ≤ J')
    {x : 𝔾 p → Mat n (Rg E j)} (hx : Approx E j D.K.K J r y x) :
    ∃ D' x', Further D T T' D' ∧ Approx E j D'.K.K J' r y x' := by
  obtain ⟨m, v, hv⟩ := (isLevel_pPlaces D.K.K.toSubgroup).toIsPrimeSet.exists_reps
  choose F₁ FN FA Fx using fun i => hx.frame (v i) (hv.mem i)
  choose U hU using fun i => isUnit_of_quotientMatrix_eq_one (FN i)
  have fxH : IsFixedField D.K.K.toSubgroup := D.fixed_K
  have hC : TotallyComplex D.K.K.toSubgroup := D.complex_k.mono D.K_le_k
  have JN : J ≤ TruncatedRadical₂ E j := hJ.trans (truncatedSeries_IA_le_Nm E j)
  have xu : ∀ g ∈ D.K.K, IsUnit (x g) := fun g a => isUnit_of_quotientMatrix_eq_one (hx.res g a)
  obtain ⟨x', Q, -, hQX, cont', fx', cg, mul', unr', fr⟩ :=
    lift (p := p) D.K.odd fxH hC (isLevel_pPlaces _) (fun w hw => ⟨p, hw⟩) hv hJ' JN hN (p_mem_truncatedRadical E j) (x := x)
      (fun g a => qm_eq_one_iff_sub_one_mem.1 (hx.res g a)) hx.cont
      (fun g a h => (cong_iff isUnit_one).2 ((hx.fx g a h).trans (map_one _).symm))
      (fun g a g' b => (cong_iff ((xu g a).mul (xu g' b))).2 ((hx.mul g a g' b).trans (map_mul _ _ _).symm))
      (fun w hw g a => (cong_iff isUnit_one).2 ((hx.unr w hw g a).trans (map_one _).symm))
      (fun i g => (↑(U i)⁻¹ : Mat n (Rg E j)) * ρ E j r g * U i)
      (fun i => (isLocallyConstant_mono (H₀ := D.K.K) le_rfl R.cont).comp_continuous
        (f := fun g : ((v i).D ⊓ D.K.K.toSubgroup : Subgroup (𝔾 p)) => (⟨g, g.2.2⟩ : D.K.K))
        (continuous_subtype_val.subtype_mk _) |>.comp fun a => (↑(U i)⁻¹ : Mat n (Rg E j)) * (constantSection₂ E j).mapMatrix a * U i)
      (fun i g a h => by
        simp only [ρ, R.fx g a.2 h, map_one, mul_one, Units.inv_mul]
        exact cong_refl _)
      (fun i g a => (cong_iff (xu g a.2)).2 (by
        have := Fx i g a
        rw [← hU i] at this
        rw [mul_assoc, map_mul, ← this, ← map_mul, Units.inv_mul_cancel_left]))
      (fun i g a g' b => by
        simp only [ρ, R.mul g a.2 g' b.2, map_mul, mul_assoc, Units.mul_inv_cancel_left]
        exact cong_refl _)
      T
  have cong1 : ∀ {K : Ideal (Rg E j)} {a : Mat n (Rg E j)}, Cong (K • ⊤) a 1 → qm K a = 1 := fun h =>
    ((cong_iff isUnit_one).1 h).trans (map_one _)
  have old : ∀ g ∈ D.K.K, qm J (x' g) = qm J (x g) := fun g a => (cong_iff (xu g a)).1 (cg g a)
  have res' : ∀ g ∈ D.K.K, qm (TruncatedRadical₂ E j) (x' g) = 1 := fun g a => (eq_of_le JN (old g a)).trans (hx.res g a)
  have mulq : ∀ g ∈ D.K.K, ∀ h ∈ D.K.K, qm J' (x' (g * h)) = qm J' (x' g) * qm J' (x' h) := fun g a h b =>
    ((cong_iff ((isUnit_of_quotientMatrix_eq_one (res' g a)).mul (isUnit_of_quotientMatrix_eq_one (res' h b)))).1 (mul' g a h b)).trans (map_mul _ _ _)
  have A' : ∀ g ∈ D.K.K, (πA E j).mapMatrix (x' g) = reducedMatrix E j r g := fun g a =>
    (map_eq_of_le _ (hJ.trans inf_le_left) (old g a)).trans (hx.baseA g a)
  have B' : ∀ g ∈ D.K.K, (πB E j).mapMatrix (x' g) = (ψ E j).mapMatrix (y g) := fun g a =>
    (map_eq_of_le _ (hJ.trans inf_le_right) (old g a)).trans (hx.baseB g a)
  have one' : qm J' (x' 1) = 1 := cong1 (fx' 1 (one_mem _) (map_one _))
  have fxM : IsFixedField (kernelLimitField D.K.K (fun g => qm J' (x' g)) mulq one' (cont'.comp _)).toSubgroup := fun g h =>
    mem_kernelLimitField.2 ⟨fxH g h, cong1 (fx' g (fxH g h) h)⟩
  obtain ⟨D', hF, hI, -⟩ := exists_further G fxM
  have le : D'.K.K ≤ D.K.K := further_le hF
  refine ⟨D', x', hF, {
    cont := isLocallyConstant_mono le cont'
    fx := fun g a h => cong1 (fx' g (le a) h)
    mul := fun g a h b => mulq g (le a) h (le b)
    unr := fun w hw g a => ?_
    baseA := fun g a => A' g (le a)
    baseB := fun g a => B' g (le a)
    res := fun g a => res' g (le a)
    frame := fun w hw => ?_ }⟩
  · by_cases hT : w ∈ above p T
    · obtain ⟨l, hl, e⟩ := hT
      refine cong1 (unr' w hw ⟨l, e⟩ (fun ⟨l', hl', e'⟩ => ?_) g ⟨a.1, le a.2⟩)
      exact Finset.disjoint_left.1 hQX hl' ((Filter.Germ.const_inj.1 (e.symm.trans e') : l = l') ▸ hl)
    · exact (hI w (fun h => h.elim hw hT) ⟨a.1, D'.K_le_F a.2⟩).2
  · obtain ⟨i, h, hh, rfl⟩ := hv.surj w hw
    obtain ⟨e, he, hE⟩ := fr i
    have eJ : qm J (1 + e) = qm J 1 := quotientMatrix_eq_iff.2 fun a b => by simpa using mem_smul_top.1 he a b
    have GN : qm (TruncatedRadical₂ E j) ((U i : Mat n (Rg E j)) * (1 + e)) = 1 := by rw [map_mul, hU, FN, eq_of_le JN eJ, map_one, one_mul]
    have GA : (πA E j).mapMatrix ((U i : Mat n (Rg E j)) * (1 + e)) = 1 := by
      rw [map_mul, hU, FA, map_eq_of_le _ (hJ.trans inf_le_left) eJ, map_one, one_mul]
    obtain ⟨F, a, b, c⟩ := frame_all R mulq A' res' (v := v i) GN GA (fun g hg => by
      have := Cong.map_eq (Ideal.Quotient.mk J') Ideal.mk_ker.ge (hE g hg)
      calc qm J' ((U i : Mat n (Rg E j)) * (1 + e) * x' g) = qm J' (U i : Mat n (Rg E j)) * qm J' ((1 + e) * x' g) := by rw [mul_assoc, map_mul]
        _ = qm J' (ρ E j r g * ((U i : Mat n (Rg E j)) * (1 + e))) := by
          rw [show qm J' ((1 + e) * x' g) = _ from this, ← map_mul]
          simp only [mul_assoc, Units.mul_inv_cancel_left]) hh
    exact ⟨F, a, b, fun g hg => c g ⟨hg.1, le hg.2⟩⟩

variable (E j) in
abbrev PowMulIdealFiltration (i : ℕ) : Ideal (Rg E j) := TruncatedRadical₂ E j ^ i * JointProjectionKernel E j

theorem stages {D : Setting p} {T T' : Finset ℕ} (G : Guards D T T') {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (R : ReducedRepresentationData E j D.K.K r)
    {y : Arc p n} {x : 𝔾 p → Mat n (Rg E j)} (hx : Approx E j D.K.K (JointProjectionKernel E j) r y x) (i : ℕ) :
    ∃ D' x', Further D T T' D' ∧ Approx E j D'.K.K (PowMulIdealFiltration E j i) r y x' := by
  induction i with
  | zero =>
    have e : PowMulIdealFiltration E j 0 = JointProjectionKernel E j := by rw [PowMulIdealFiltration, pow_zero, one_mul]
    exact ⟨D, x, Further.refl D, e ▸ hx⟩
  | succ i ih =>
    obtain ⟨D₁, x₁, h₁, a₁⟩ := ih
    have le : PowMulIdealFiltration E j (i + 1) ≤ PowMulIdealFiltration E j i := Ideal.mul_mono_left (Ideal.pow_le_pow_right i.le_succ)
    obtain ⟨D₂, x₂, h₂, a₂⟩ := stage (J := PowMulIdealFiltration E j i) (J' := PowMulIdealFiltration E j (i + 1)) (h₁.guards G) (R.mono (further_le h₁))
      Ideal.mul_le_right le (le_of_eq (by rw [PowMulIdealFiltration, PowMulIdealFiltration, pow_succ', mul_assoc])) a₁
    exact ⟨D₂, x₂, h₁.trans h₂, a₂⟩

theorem exists_rData {D : Setting p} {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) : ReducedRepresentationData E j D.K.K r := by
  have res0 : ∀ g ∈ D.K.K, ∀ i k, (r g - 1) i k ∈ maximalIdeal (IntegerSubring₂ E) := fun g a i k =>
    (mem_maximalIdeal _).2 (hr.res ⟨g, a⟩ i k)
  have mul : ∀ g ∈ D.K.K, ∀ h ∈ D.K.K, reducedMatrix E j r (g * h) = reducedMatrix E j r g * reducedMatrix E j r h := fun g a h b => by
    rw [reducedMatrix, reducedMatrix, reducedMatrix, ← map_mul]; exact congrArg _ (hr.mul ⟨g, a⟩ ⟨h, b⟩)
  have one : reducedMatrix E j r 1 = 1 :=
    eq_one_of_mul (by simpa using mul 1 (one_mem _) 1 (one_mem _))
      ((isUnit_of_sub_one (by rw [ringJacobson_eq_maximalIdeal]) (res0 1 (one_mem _))).map _)
  obtain ⟨k, hk⟩ := exists_pow_le E j
  have cont : IsLocallyConstant fun g : D.K.K => reducedMatrix E j r g :=
    isLocallyConstant_mk hr.cont (PrimePowerIdeal E j) (k := k) (by rwa [ringJacobson_eq_maximalIdeal])
  refine ⟨one, mul, cont, fun g _ h => eq_one_of_unramified_of_toAbsGaloisRat_eq_one D.fixed_K _ mul one cont
    (fun w hw g a => by rw [reducedMatrix, unr w hw g a, map_one]) h, fun g a => qm_eq_one_iff_sub_one_mem.2 fun i l => ?_⟩
  have e : (ρ E j r g - 1) i l = mk E j (PowerSeries.C ((r g - 1) i l)) := by
    rw [← map_one ((cst E j).mapMatrix : Mat n (IntegerSubring₂ E) →+* Mat n (Rg E j))]
    exact (map_sub (cst E j) _ _).symm
  rw [e]
  refine mem_truncatedRadical_of_not_isUnit E j ?_
  rw [PowerSeries.coeff_zero_C]
  exact (mem_maximalIdeal _).1 (res0 g a i l)

theorem exists_approx {D D₁ : Setting p} (le : D₁.K.K ≤ D.K.K) {r : 𝔾 p → Mat n (IntegerSubring₂ E)}
    (hr : IsLift fun g : D.K.G => r g) (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) {y : Arc p n}
    (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) y) :
    ∃ x, Approx E j D₁.K.K (JointProjectionKernel E j) r y x := by
  have R := exists_rData (j := j) hr unr
  let x : 𝔾 p → Mat n (Rg E j) := fun g => Matrix.of fun i k => mk E j (pair E (r g i k) (y g i k))
  let f : 𝔾 p → Mat n (IntegerSubring₂ E ⧸ PrimePowerIdeal E j) × Mat n (Kx E j) := fun g => (reducedMatrix E j r g, (ψ E j).mapMatrix (y g))
  have kk : ∀ g ∈ D.K.K, g ∈ D.k := fun g a => D.K_le_k a
  have ker : (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ (j + 1)}) ≤ RingHom.ker (ψ E j) := fun a ha => by
    have ha' : a - 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ j} := by
      rw [sub_zero, Ideal.mem_span_singleton] at *
      exact (pow_dvd_pow _ j.le_succ).trans ha
    exact (ψ_eq E j ha').trans (map_zero _)
  have mul : ∀ g ∈ D.K.K, ∀ h ∈ D.K.K, f (g * h) = f g * f h := fun g a h b =>
    Prod.ext (R.mul g a h b) ((Cong.map_eq _ ker (hy.mul g (kk g a) h (kk h b))).trans (map_mul _ _ _))
  have yres : ∀ g ∈ D.K.K, ∀ i k, (y g - 1) i k ∈ maximalIdeal (PowerSeries (ZMod p)) := fun g a i k =>
    (mem_maximalIdeal _).2 (hy.res g (kk g a) i k)
  have one : f 1 = 1 := Prod.ext R.one (eq_one_of_mul
    (by simpa using congrArg Prod.snd (mul 1 (one_mem _) 1 (one_mem _)))
    ((isUnit_of_sub_one (by rw [ringJacobson_eq_maximalIdeal]) (yres 1 (one_mem _))).map _))
  have lcY : IsLocallyConstant fun g : D.K.K =>
      (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ j})).mapMatrix (y g) :=
    (isLocallyConstant_mk hy.cont _ (jacobson_pow_X (p := p) j)).comp_continuous
      (f := fun g : D.K.K => (⟨g, kk g g.2⟩ : D.k.toSubgroup)) (continuous_subtype_val.subtype_mk _)
  have near : ∀ g : D.K.K, ∀ᶠ h : D.K.K in nhds g, reducedMatrix E j r h = reducedMatrix E j r g ∧
      ∀ i k, y h i k - y g i k ∈ Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ j} := fun g => by
    filter_upwards [R.cont.eventually_eq g, lcY.eventually_eq g] with h a b
    exact ⟨a, fun i k => Ideal.Quotient.eq.1 (congrFun (congrFun b i) k)⟩
  have contx : IsLocallyConstant fun g : D.K.K => x g := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [near g] with h a
    exact Matrix.ext fun i k => pair_eq E j (congrFun (congrFun a.1 i) k) (a.2 i k)
  have cont : IsLocallyConstant fun g : D.K.K => f g := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    filter_upwards [near g] with h a
    exact Prod.ext a.1 (Matrix.ext fun i k => ψ_eq E j (a.2 i k))
  have unrf : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.K.toSubgroup, f g = 1 := fun w hw g a =>
    Prod.ext (by simp only [f, reducedMatrix, unr w hw g a, map_one, Prod.fst_one])
      ((Cong.map_eq _ ker (hy.unr w hw g a.1 (kk g a.2))).trans (map_one _))
  have A : ∀ g, (πA E j).mapMatrix (x g) = reducedMatrix E j r g := fun g => Matrix.ext fun i k => πA_pair E j _ _
  have B : ∀ g ∈ D.K.K, (πB E j).mapMatrix (x g) = (ψ E j).mapMatrix (y g) := fun g a => Matrix.ext fun i k => by
    refine πB_pair E j ?_
    have e1 : residue (IntegerSubring₂ E) ((r g - 1) i k) = 0 :=
      (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (hr.res ⟨g, a⟩ i k))
    have e2 : PowerSeries.coeff 0 ((y g - 1) i k) = 0 := by
      have := yres g a i k
      rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at this
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases eq_or_ne i k with rfl | h
    · simp only [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_eq_zero, PowerSeries.coeff_zero_one] at e1 e2
      rw [e1, e2, map_one]
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero] at e1 e2
      rw [e1, e2, map_zero]
  have q1 : ∀ g ∈ D.K.K, f g = 1 → qm (JointProjectionKernel E j) (x g) = 1 := fun g a h =>
    (qm_IA_eq_of_mapMatrix_eq (b := 1) ((A g).trans ((congrArg Prod.fst h).trans (map_one _).symm))
      ((B g a).trans ((congrArg Prod.snd h).trans (map_one _).symm))).trans (map_one _)
  refine ⟨x, {
    cont := isLocallyConstant_mono le contx
    fx := fun g a h => q1 g (le a) (eq_one_of_unramified_of_toAbsGaloisRat_eq_one D.fixed_K f mul one cont unrf h)
    mul := fun g a h b => (qm_IA_eq_of_mapMatrix_eq (b := x g * x h) ?_ ?_).trans (map_mul _ _ _)
    unr := fun w hw g a => q1 g (le a.2) (unrf w hw g ⟨a.1, le a.2⟩)
    baseA := fun g _ => A g
    baseB := fun g a => B g (le a)
    res := fun g a => qm_eq_one_iff_sub_one_mem.2 fun i k => ?_
    frame := fun w hw => ⟨1, map_one _, map_one _, fun g a => ?_⟩ }⟩
  · rw [map_mul, A, A, A]; exact R.mul g (le a) h (le b)
  · rw [map_mul, B _ (mul_mem (le a) (le b)), B g (le a), B h (le b)]
    exact congrArg Prod.snd (mul g (le a) h (le b))
  · rw [Matrix.sub_apply]
    have e : mk E j (pair E (r g i k) (y g i k)) - (1 : Mat n (Rg E j)) i k =
        mk E j (pair E (r g i k) (y g i k) - PowerSeries.C ((1 : Mat n (IntegerSubring₂ E)) i k)) := by
      rcases eq_or_ne i k with rfl | h <;> simp [*]
    rw [show x g i k = mk E j (pair E (r g i k) (y g i k)) from rfl, e]
    refine mem_truncatedRadical_of_not_isUnit E j ?_
    rw [map_sub, pair, PowerSeries.coeff_mk, if_pos rfl, PowerSeries.coeff_zero_C]
    exact hr.res ⟨g, le a⟩ i k
  · rw [one_mul, mul_one]
    refine qm_IA_eq_of_mapMatrix_eq ?_ (Matrix.ext fun i k => ?_)
    · rw [A, πA_ρ]
    · rw [B g (le a.2), hy.wild w hw g a.1 (kk g (le a.2)), map_one]
      have h1 : residue (IntegerSubring₂ E) ((r g - 1) i k) = 0 :=
        (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (hr.res ⟨g, le a.2⟩ i k))
      refine Eq.trans ?_ (πB_cst E j (r g i k)).symm
      rcases eq_or_ne i k with rfl | h
      · simp only [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one, sub_eq_zero] at h1
        rw [Matrix.one_apply_eq, h1, map_one, map_one]
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne h, sub_zero] at h1
        rw [Matrix.one_apply_ne h, h1, map_zero, map_zero]

theorem exists_isLink {K : LimitField p} {r : 𝔾 p → Mat n (IntegerSubring₂ E)} {y : Arc p n} {x' : 𝔾 p → Mat n (Rg E j)}
    (h : Approx E j K ⊥ r y x') : ∃ x, IsLink K.toSubgroup j r y x := by
  have bot : ∀ {a b : Mat n (Rg E j)}, qm (⊥ : Ideal (Rg E j)) a = qm ⊥ b → a = b := fun {a b} e =>
    Matrix.ext fun i k => sub_eq_zero.1 (quotientMatrix_eq_iff.1 e i k)
  let x : 𝔾 p → Mat n (PowerSeries (IntegerSubring₂ E)) := fun g => (x' g).map Quotient.out
  have mx : ∀ g, (mk E j).mapMatrix (x g) = x' g := fun g => Matrix.ext fun i k => Ideal.Quotient.mk_out _
  have toBd : ∀ {a b : Mat n (PowerSeries (IntegerSubring₂ E))}, (mk E j).mapMatrix a = (mk E j).mapMatrix b →
      ∀ i k, ∀ m < j, (p : IntegerSubring₂ E) ^ j ∣ PowerSeries.coeff m ((a - b) i k) := fun {a b} e i k =>
    (mem_Bd E j).1 (Ideal.Quotient.eq.1 (congrFun (congrFun e i) k))
  refine ⟨x, {
    cont := h.cont.comp fun a => a.map Quotient.out
    mul := fun g a g' b => toBd ?_
    unr := fun w hw g a => toBd ?_
    left := fun g a i k => ?_
    right := fun g a i k m hm => ?_
    frame := fun w hw => ?_ }⟩
  · rw [map_mul, mx, mx, mx]; exact bot ((h.mul g a g' b).trans (map_mul _ _ _).symm)
  · rw [map_one, mx]; exact bot ((h.unr w hw g a).trans (map_one _).symm)
  · have e := congrFun (congrFun (h.baseA g a) i) k
    rw [← mx g] at e
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact e
  · have e : πB E j (mk E j (x g i k)) = ψ E j (y g i k) := by
      rw [show mk E j (x g i k) = x' g i k from Ideal.Quotient.mk_out _]
      exact congrFun (congrFun (h.baseB g a) i) k
    rw [πB_mk, ψ, RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at e
    have e' := e m hm
    rw [map_sub, PowerSeries.coeff_map, PowerSeries.coeff_map, φ_eq, ← map_sub, residue_eq_zero_iff] at e'
    exact (mem_maximalIdeal _).1 e'
  · obtain ⟨F, FN, FA, Fx⟩ := h.frame w hw
    obtain ⟨U, rfl⟩ := isUnit_of_quotientMatrix_eq_one FN
    have UA : (πA E j).mapMatrix (↑U⁻¹ : Mat n (Rg E j)) = 1 := by
      have := congrArg (πA E j).mapMatrix U.mul_inv
      rwa [map_mul, FA, one_mul, map_one] at this
    let a : Mat n (PowerSeries (IntegerSubring₂ E)) := ((↑U⁻¹ : Mat n (Rg E j)) - 1).map Quotient.out
    let e : Mat n (PowerSeries (IntegerSubring₂ E)) := a - a.map fun f => PowerSeries.C (PowerSeries.coeff 0 f)
    refine ⟨e, fun i k => ?_, fun g hg => toBd ?_⟩
    · simp [e]
    · have ea : ∀ i k, mk E j (a i k) = ((↑U⁻¹ : Mat n (Rg E j)) - 1) i k := fun i k => Ideal.Quotient.mk_out _
      have ec : ∀ i k, mk E j (PowerSeries.C (PowerSeries.coeff 0 (a i k))) = 0 := fun i k => by
        refine (cst_eq E j (b := 0) ?_).trans (map_zero _)
        rw [map_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← πA_mk, ea, Matrix.sub_apply, map_sub,
          show πA E j ((↑U⁻¹ : Mat n (Rg E j)) i k) = (1 : Mat n (IntegerSubring₂ E ⧸ PrimePowerIdeal E j)) i k from congrFun (congrFun UA i) k]
        rcases eq_or_ne i k with rfl | h <;> simp [*]
      have ee : (mk E j).mapMatrix (1 + e) = (↑U⁻¹ : Mat n (Rg E j)) := by
        rw [map_add, map_one, show (mk E j).mapMatrix e = (↑U⁻¹ : Mat n (Rg E j)) - 1 from Matrix.ext fun i k => by
          show mk E j (a i k - PowerSeries.C (PowerSeries.coeff 0 (a i k))) = _
          rw [map_sub, ec, ea, sub_zero], add_sub_cancel]
      rw [map_mul, map_mul, mx, ee, show (mk E j).mapMatrix ((r g).map PowerSeries.C) = ρ E j r g from rfl]
      rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, bot (Fx g hg), mul_assoc, U.mul_inv, mul_one]

theorem isLink_mono {K K' : LimitField p} (le : K' ≤ K) {r : 𝔾 p → Mat n (IntegerSubring₂ E)} {y : Arc p n}
    {x : 𝔾 p → Mat n (PowerSeries (IntegerSubring₂ E))} (h : IsLink K.toSubgroup j r y x) : IsLink K'.toSubgroup j r y x where
  cont := isLocallyConstant_mono le h.cont
  mul g a g' b := h.mul g (le a) g' (le b)
  unr w hw g a := h.unr w hw g ⟨a.1, le a.2⟩
  left g a := h.left g (le a)
  right g a := h.right g (le a)
  frame w hw := by
    obtain ⟨e, a, b⟩ := h.frame w hw
    exact ⟨e, a, fun g hg => b g ⟨hg.1, le hg.2⟩⟩

theorem exists_link {D D₁ : Setting p} {T T' : Finset ℕ} (G : Guards D T T') (h₁ : Further D T T' D₁)
    {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g) (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1)
    {y : Arc p n} (hy : IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) y) :
    ∃ D', Further D₁ T T' D' ∧ ∃ x, IsLink D'.K.G j r y x := by
  obtain ⟨x, hx⟩ := exists_approx (j := j) (further_le h₁) hr unr hy
  obtain ⟨k, hk⟩ := exists_truncatedRadical_pow_mul_le_bot E j
  obtain ⟨D', x', hF, a⟩ := stages (h₁.guards G) ((exists_rData hr unr).mono (further_le h₁)) hx k
  exact ⟨D', hF, exists_isLink ((eq_bot_iff.2 hk : PowMulIdealFiltration E j k = ⊥) ▸ a)⟩

end LinkingRepresentations

open PowerSeries in
theorem links {D : Setting p} {T T' : Finset ℕ} {n j : ℕ} {ι : Type} (G : Guards D T T') [Finite ι] {E : PField p} [FiniteDimensional ℚ_[p] E]
    {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g) (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) {y : ι → Arc p n}
    (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) (y i)) :
    ∃ D', Further D T T' D' ∧ ∀ i, ∃ x, IsLink D'.K.G j r (y i) x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ D', Further D T T' D' ∧ ∀ i ∈ s, ∃ x, IsLink D'.K.G j r (y i) x by
    obtain ⟨D', h, all⟩ := this Finset.univ
    exact ⟨D', h, fun i => all i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨D, Further.refl D, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨D₁, h₁, all⟩ := ih
    obtain ⟨D₂, h₂, x, hx⟩ := LinkingRepresentations.exists_link G h₁ hr unr (hy i)
    refine ⟨D₂, h₁.trans h₂, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact ⟨x, hx⟩
    · exact (all k hk).imp fun _ h => LinkingRepresentations.isLink_mono (LinkingRepresentations.further_le h₂) h

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation
