import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevels.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy

variable {R : Type} [CommRing R] {n : ℕ}

theorem matInv_mem (𝒜 : Subalgebra R (Mat n R)) {a : Mat n R} (ha : a ∈ 𝒜) (hu : IsUnit a.det) : a⁻¹ ∈ 𝒜 := by
  set P := a.charpoly with hP
  have h0 : IsUnit (P.coeff 0) := by
    rw [Matrix.det_eq_sign_charpoly_coeff a] at hu
    exact isUnit_of_mul_isUnit_right hu
  have e1 : a * Polynomial.aeval a P.divX = -(P.coeff 0 • (1 : Mat n R)) := by
    have h := Matrix.aeval_self_charpoly a
    rw [← hP, ← Polynomial.X_mul_divX_add P, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have e2 : a * ((-(h0.unit⁻¹ : Rˣ) : R) • Polynomial.aeval a P.divX) = 1 := by
    rw [Matrix.mul_smul, e1, smul_neg, smul_smul, neg_mul, neg_smul, neg_neg]
    rw [show ((h0.unit⁻¹ : Rˣ) : R) * P.coeff 0 = 1 from h0.val_inv_mul, one_smul]
  rw [Matrix.inv_eq_right_inv e2]
  refine 𝒜.smul_mem ?_ _
  have : Polynomial.aeval a P.divX = ((Polynomial.aeval (⟨a, ha⟩ : 𝒜) P.divX : 𝒜) : Mat n R) :=
    (Polynomial.aeval_subalgebra_coe P.divX 𝒜 ⟨a, ha⟩).symm
  rw [this]; exact Subtype.property _

theorem det_unit [IsLocalRing R] {y : Mat n R} (h : IsResiduallyTrivial y) : IsUnit y.det := by
  have hm : (y.map (IsLocalRing.residue R)) = 1 := by
    ext i k
    have := h i k
    have e : (IsLocalRing.residue R) ((y - 1) i k) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 this
    simp only [Matrix.sub_apply, map_sub] at e
    rw [Matrix.map_apply, sub_eq_zero.1 e]
    by_cases hik : i = k
    · subst hik; simp
    · simp [Matrix.one_apply_ne hik]
  have : IsLocalRing.residue R y.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, Matrix.det_one]
  by_contra hn
  rw [(IsLocalRing.residue_eq_zero_iff _).2 hn] at this
  exact zero_ne_one this


variable (𝒜 : Subalgebra R (Mat n R))

def Nrm (u : Mat n R) : Prop := IsUnit u.det ∧ ∀ a ∈ 𝒜, u * a * u⁻¹ ∈ 𝒜

variable {𝒜}

theorem mul_mem_smul_left {I : Ideal R} {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ 𝒜) :
    a * b ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr m hm => ?_) (fun x y hx hy => ?_)
  · rw [smul_mul_assoc]; exact Submodule.smul_mem_smul hr (𝒜.mul_mem hm hb)
  · rw [add_mul]; exact add_mem hx hy

theorem mul_mem_smul_right {I : Ideal R} {a b : Mat n R} (ha : a ∈ 𝒜) (hb : b ∈ I • 𝒜.toSubmodule) :
    a * b ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hb (fun r hr m hm => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm]; exact Submodule.smul_mem_smul hr (𝒜.mul_mem ha hm)
  · rw [mul_add]; exact add_mem hx hy

theorem mul_mem_smul_smul {I J : Ideal R} {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ J • 𝒜.toSubmodule) :
    a * b ∈ (I * J) • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on ha (fun r hr m hm => ?_) (fun x y hx hy => ?_)
  · refine Submodule.smul_induction_on hb (fun s hs k hk => ?_) (fun x y hx hy => ?_)
    · rw [smul_mul_smul_comm]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) (𝒜.mul_mem hm hk)
    · rw [mul_add]; exact add_mem hx hy
  · rw [add_mul]; exact add_mem hx hy

theorem smul_le_A (I : Ideal R) : I • 𝒜.toSubmodule ≤ 𝒜.toSubmodule := Submodule.smul_le_right

theorem mem_A_of_smul {I : Ideal R} {a : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) : a ∈ 𝒜 := smul_le_A I ha

theorem conj_mem_smul {u : Mat n R} (hu : Nrm 𝒜 u) {I : Ideal R} {m : Mat n R} (hm : m ∈ I • 𝒜.toSubmodule) :
    u * m * u⁻¹ ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hm (fun r hr a ha => ?_) (fun x y hx hy => ?_)
  · rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem_smul hr (hu.2 a ha)
  · rw [mul_add, add_mul]; exact add_mem hx hy

variable (𝒜) (𝔟 𝔪 : Ideal R)

abbrev IdealSmulOrder : Submodule R (Mat n R) := 𝔟 • 𝒜.toSubmodule
abbrev BA₀ : Submodule R (IdealSmulOrder 𝒜 𝔟) := ((𝔪 * 𝔟) • 𝒜.toSubmodule).comap (IdealSmulOrder 𝒜 𝔟).subtype
abbrev Kern : Type := IdealSmulOrder 𝒜 𝔟 ⧸ BA₀ 𝒜 𝔟 𝔪

def conjLin (u : Mat n R) : Mat n R →ₗ[R] Mat n R := (LinearMap.mulLeft R u).comp (LinearMap.mulRight R u⁻¹)

theorem conjLin_apply (u m : Mat n R) : conjLin u m = u * m * u⁻¹ := by
  simp [conjLin, mul_assoc]

open Classical in
def cj (u : Mat n R) : Kern 𝒜 𝔟 𝔪 →ₗ[R] Kern 𝒜 𝔟 𝔪 :=
  if h : Nrm 𝒜 u then
    (BA₀ 𝒜 𝔟 𝔪).mapQ (BA₀ 𝒜 𝔟 𝔪) ((conjLin u).restrict (p := IdealSmulOrder 𝒜 𝔟) (q := IdealSmulOrder 𝒜 𝔟)
      fun m hm => by rw [conjLin_apply]; exact conj_mem_smul h hm)
      fun m hm => by
        simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.coe_restrict_apply, conjLin_apply] at hm ⊢
        exact conj_mem_smul h hm
  else LinearMap.id

variable {𝒜 𝔟 𝔪}

theorem conjAction_quotient_mk {u : Mat n R} (h : Nrm 𝒜 u) (m : IdealSmulOrder 𝒜 𝔟) :
    cj 𝒜 𝔟 𝔪 u (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨u * m * u⁻¹, by exact conj_mem_smul h m.2⟩ := by
  rw [cj, dif_pos h, Submodule.mapQ_apply]
  congr 1
  exact Subtype.ext (conjLin_apply u m)

theorem entry_mem {I : Ideal R} {e : Mat n R} (he : e ∈ I • 𝒜.toSubmodule) (i k : Fin (n + 1)) : e i k ∈ I := by
  refine Submodule.smul_induction_on he (fun r hr _ _ => ?_) (fun x y hx hy => ?_)
  · rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr
  · rw [Matrix.add_apply]; exact add_mem hx hy

theorem res1_one_add [IsLocalRing R] {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) {e : Mat n R}
    (he : e ∈ I • 𝒜.toSubmodule) : IsResiduallyTrivial (1 + e) := fun i k => by
  rw [add_sub_cancel_left]
  exact (IsLocalRing.mem_maximalIdeal _).1 (hI (entry_mem he i k))

theorem Nrm.mul {u v : Mat n R} (hu : Nrm 𝒜 u) (hv : Nrm 𝒜 v) : Nrm 𝒜 (u * v) := by
  refine ⟨by rw [Matrix.det_mul]; exact hu.1.mul hv.1, fun a ha => ?_⟩
  rw [Matrix.mul_inv_rev]
  have := hu.2 _ (hv.2 a ha)
  simpa only [mul_assoc] using this

theorem nrm_of_mem {u : Mat n R} (hu : u ∈ 𝒜) (hd : IsUnit u.det) : Nrm 𝒜 u :=
  ⟨hd, fun a ha => 𝒜.mul_mem (𝒜.mul_mem hu ha) (matInv_mem 𝒜 hu hd)⟩

theorem kernelConj_mul₂ {u v : Mat n R} (hu : Nrm 𝒜 u) (hv : Nrm 𝒜 v) :
    cj 𝒜 𝔟 𝔪 (u * v) = cj 𝒜 𝔟 𝔪 u ∘ₗ cj 𝒜 𝔟 𝔪 v := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, conjAction_quotient_mk (hu.mul hv), conjAction_quotient_mk hv, conjAction_quotient_mk hu]
  congr 1
  apply Subtype.ext
  simp only [Matrix.mul_inv_rev, mul_assoc]

theorem conjAction_one_add_eq_id [IsLocalRing R] (h𝔪 : 𝔪 ≤ IsLocalRing.maximalIdeal R) {e : Mat n R} (he : e ∈ 𝔪 • 𝒜.toSubmodule) :
    cj 𝒜 𝔟 𝔪 (1 + e) = LinearMap.id := by
  have hd : IsUnit (1 + e).det := det_unit (res1_one_add h𝔪 he)
  have hA : 1 + e ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul he)
  have hN := nrm_of_mem hA hd
  have hi : (1 + e)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  refine Submodule.linearMap_qext _ (LinearMap.ext fun m => ?_)
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, conjAction_quotient_mk hN, LinearMap.id_comp]
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  have hinv : (1 + e) * (1 + e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have key : (1 + e) * (m : Mat n R) * (1 + e)⁻¹ - m = (e * m - m * e) * (1 + e)⁻¹ := by
    have h1 : (e * (m : Mat n R) - m * e) * (1 + e)⁻¹ = ((1 + e) * m - m * (1 + e)) * (1 + e)⁻¹ := by
      congr 1; noncomm_ring
    rw [h1, sub_mul, mul_assoc (m : Mat n R), hinv, mul_one]
  rw [key]
  refine mul_mem_smul_left (sub_mem (mul_mem_smul_smul he m.2) ?_) hi
  rw [mul_comm 𝔪 𝔟]
  exact mul_mem_smul_smul m.2 he

section Rep
variable [IsLocalRing R] {G : Type} [Group G] {K : Subgroup G}

theorem nrm_one_add (h𝔪 : 𝔪 ≤ IsLocalRing.maximalIdeal R) {e : Mat n R} (he : e ∈ 𝔪 • 𝒜.toSubmodule) :
    Nrm 𝒜 (1 + e) :=
  nrm_of_mem (add_mem (one_mem 𝒜) (mem_A_of_smul he)) (det_unit (res1_one_add h𝔪 he))

variable (𝒜 𝔟 𝔪) in
def rep (h𝔟 : 𝔟 ≤ 𝔪) (h𝔪 : 𝔪 ≤ IsLocalRing.maximalIdeal R) (X : K → Mat n R) (hN : ∀ g, Nrm 𝒜 (X g))
    (hX : ∀ g h, ∃ e ∈ 𝔟 • 𝒜.toSubmodule, X (g * h) = (1 + e) * (X g * X h)) : Representation R K (Kern 𝒜 𝔟 𝔪) where
  toFun g := cj 𝒜 𝔟 𝔪 (X g)
  map_one' := by
    obtain ⟨e, he, h1⟩ := hX 1 1
    have he' : e ∈ 𝔪 • 𝒜.toSubmodule := Submodule.smul_mono_left h𝔟 he
    have hd : IsUnit (1 + e).det := det_unit (res1_one_add (h𝔟.trans h𝔪) he)
    have hA : 1 + e ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul he)
    have hi : (1 + e)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
    have hX1 : X 1 = 1 + (-((1 + e)⁻¹ * e)) := by
      have hu : IsUnit (X 1).det := (hN 1).1
      have e2 : (1 : Mat n R) = (1 + e) * X 1 := by
        have := congrArg (· * (X 1)⁻¹) h1
        simp only [mul_one] at this
        rw [Matrix.mul_nonsing_inv _ hu, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] at this
        exact this
      have e3 : X 1 = (1 + e)⁻¹ := by
        rw [Matrix.inv_eq_right_inv e2.symm]
      rw [e3]
      have hinv : (1 + e)⁻¹ * (1 + e) = 1 := Matrix.nonsing_inv_mul _ hd
      calc (1 + e)⁻¹ = (1 + e)⁻¹ * (1 + e) - (1 + e)⁻¹ * e + 0 := by noncomm_ring
        _ = _ := by rw [hinv]; abel
    change cj 𝒜 𝔟 𝔪 (X 1) = LinearMap.id
    rw [hX1]
    exact conjAction_one_add_eq_id h𝔪 (neg_mem (mul_mem_smul_right hi he'))
  map_mul' g h := by
    obtain ⟨e, he, hgh⟩ := hX g h
    have he' : e ∈ 𝔪 • 𝒜.toSubmodule := Submodule.smul_mono_left h𝔟 he
    change cj 𝒜 𝔟 𝔪 (X (g * h)) = cj 𝒜 𝔟 𝔪 (X g) * cj 𝒜 𝔟 𝔪 (X h)
    rw [hgh, kernelConj_mul₂ (nrm_one_add h𝔪 he') ((hN g).mul (hN h)), conjAction_one_add_eq_id h𝔪 he', LinearMap.id_comp,
      kernelConj_mul₂ (hN g) (hN h)]
    rfl

theorem rep_apply (h𝔟 : 𝔟 ≤ 𝔪) (h𝔪 : 𝔪 ≤ IsLocalRing.maximalIdeal R) (X : K → Mat n R) (hN : ∀ g, Nrm 𝒜 (X g))
    (hX : ∀ g h, ∃ e ∈ 𝔟 • 𝒜.toSubmodule, X (g * h) = (1 + e) * (X g * X h)) (g : K) (m : IdealSmulOrder 𝒜 𝔟) :
    rep 𝒜 𝔟 𝔪 h𝔟 h𝔪 X hN hX g (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨X g * m * (X g)⁻¹, conj_mem_smul (hN g) m.2⟩ := conjAction_quotient_mk (hN g) m

end Rep

end ArtinAllFieldsProofs.OrderLiftingStep
