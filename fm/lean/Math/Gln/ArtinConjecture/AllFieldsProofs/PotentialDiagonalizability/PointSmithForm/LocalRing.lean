import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmithFormComponentLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime]

def toD (E : PadicCoeffField p) : IntegersTensorAinf E →+* BdRPlusWithCoefficients p (OE E) := (coeffAinfToBdRPlus p (OE E)).comp (toR (inc (le_refl E)))

theorem toDeRham_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (r : IntegersTensorAinf E) :
    toD E r = coeffAinfToBdRPlus p (OE E) (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r) := by
  have hinc : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by ext; rfl
  simp only [toD, RingHom.comp_apply, hinc, tensorAinfMap_id]

theorem component_toDeRham_tmul {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (σ : Sg E) (a : OE E) (x : Ainf p) :
    G.piD σ (toD E (a ⊗ₜ x)) = G.fD p (σ (G.toE E a)) * aD p x := by
  rw [toDeRham_eq, show (a ⊗ₜ[ℤ_[p]] x : IntegersTensorAinf E) = (a ⊗ₜ 1) * (1 ⊗ₜ x) by simp, map_mul, map_mul, map_mul]
  rw [show algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (a ⊗ₜ 1) = aR p (OE E) a from rfl,
    show algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (1 ⊗ₜ x) = iR p (OE E) x from rfl, G.deRhamProj_coeff, ← jD_aD_eq_rD_iR, G.deRhamProj_inclusion]

theorem isTheta_comp_toDeRham {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (σ : Sg E) :
    IsTh σ ((thD p).comp ((G.piD σ).comp (toD E))) := fun a x => by
  simp only [RingHom.comp_apply, component_toDeRham_tmul, map_mul, G.thetaBdR_algClosureToBdRPlus, G.thetaBdR_ainfToBdRPlus]
  rfl

theorem xB_dvd_of_thD_eq_zero {x : BdRPlus p} (hx : thD p x = 0) : G.xiBdRPlus p ∣ x := by
  have : x ∈ IsLocalRing.maximalIdeal (BdRPlus p) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, G.D_unit]; simpa using hx
  rwa [G.prime_xB.irreducible.maximalIdeal_eq, Ideal.mem_span_singleton] at this

variable {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem ringTau (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x)
    {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h)
    (τ : SgK B.𝒦 E) (hI : Nonempty {σ : Sg E // Lies σ τ})
    (gLies : ∀ g ∈ B.M.fixingSubgroup, ∀ (σ : Sg E) (τ : SgK B.𝒦 E), Lies σ τ →
        Lies ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ) τ) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : ValuationRing R) (d : R)
        (ι : {σ : Sg E // Lies σ τ} → R →+* BdRPlus p) (w : {σ : Sg E // Lies σ τ} → (BdRPlus p)ˣ)
        (𝒜τ : Matrix (Fin n) (Fin n) R),
        (∀ x : R, x ≠ 0 → ∃ (k : ℕ) (u : Rˣ), x = d ^ k * u) ∧
        (∀ σ, 𝒜τ.map (ι σ) =
          (((X.mat st h).map (toR (inc (le_refl E)))).map (coeffAinfToBdRPlus p (OE E))).map (G.piD σ.1)) ∧
        (∀ σ, ι σ d = G.xiBdRPlus p * (w σ).val) ∧
        (∀ g (hg : g ∈ B.M.fixingSubgroup) σ,
          (σDp g).comp (ι σ) = ι ⟨(g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ.1, gLies g hg σ.1 τ σ.2⟩) := by
  classical
  obtain ⟨S₀, hS₀⟩ := (BreuilKisin.sf (BreuilKisin.rg p) BreuilKisin.wkR B.𝒦 X.u ⟨B.plain.fd, B.π,
    ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩, by rw [hX]; exact B.h5.untilt⟩).ring 1 one_pos
  rw [pow_one] at hS₀
  let 𝔖 := BreuilKisin.E.SO E S₀
  have mem𝔖 : ∀ r, r ∈ 𝔖 ↔ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E X.u := fun r => by rw [← BreuilKisin.E.SO_eq S₀ hS₀]; rfl
  let ev : IntegersTensorAinf E →+* ({σ : Sg E // Lies σ τ} → BdRPlus p) := RingHom.pi fun σ => (G.piD σ.1).comp (toD E)
  have ev_apply : ∀ r σ, ev r σ = G.piD σ.1 (toD E r) := fun _ _ => rfl
  have kerS : ∀ σ : {σ : Sg E // Lies σ τ}, ∀ r ∈ 𝔖, thD p (ev r σ) = 0 → ∃ s ∈ 𝔖, r = X.ξ τ * s :=
    fun σ r hr h0 => by
      obtain ⟨-, k⟩ := X.ker σ.1 τ _ σ.2 (isTheta_comp_toDeRham σ.1)
      obtain ⟨s, hs, e⟩ := k r ((mem𝔖 r).1 hr) h0
      exact ⟨s, (mem𝔖 s).2 hs, e⟩
  have thξ : ∀ σ : {σ : Sg E // Lies σ τ}, thD p (ev (X.ξ τ) σ) = 0 :=
    fun σ => (X.ker σ.1 τ _ σ.2 (isTheta_comp_toDeRham σ.1)).1
  have unif : ∀ r ∈ 𝔖, ∀ σ σ' : {σ : Sg E // Lies σ τ}, thD p (ev r σ) = 0 → thD p (ev r σ') = 0 :=
    fun r hr σ σ' h0 => by
      obtain ⟨s, -, rfl⟩ := kerS σ r hr h0
      simp only [map_mul, Pi.mul_apply, thξ σ', zero_mul]
  have unitE : ∀ r ∈ 𝔖, ∀ σ : {σ : Sg E // Lies σ τ}, thD p (ev r σ) ≠ 0 → IsUnit (ev r) :=
    fun r hr σ hσ => Pi.isUnit_iff.2 fun σ' => (G.D_unit _).2 fun h' => hσ (unif r hr σ' σ h')
  have hd : ∀ σ : {σ : Sg E // Lies σ τ}, ∃ w : (BdRPlus p)ˣ, ev (X.ξ τ) σ = G.xiBdRPlus p * w := fun σ => by
    obtain ⟨c, hc⟩ := xB_dvd_of_thD_eq_zero (thξ σ)
    have hc0 : thD p c ≠ 0 := by
      intro hc0
      obtain ⟨c', hc'⟩ := xB_dvd_of_thD_eq_zero hc0
      have h1 : G.xiBdRPlus p ^ 2 ∣ ev (∏ τ', X.ξ τ') σ := by
        rw [map_prod, Finset.prod_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
        exact Dvd.dvd.mul_right ⟨c', by rw [hc, hc']; ring⟩ _
      have h2 : ev ((1 : OE E) ⊗ₜ xi p) σ = G.xiBdRPlus p := by
        rw [ev_apply, toDeRham_eq, show algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) ((1 : OE E) ⊗ₜ xi p) = iR p (OE E) (xi p) from rfl]
        exact G.deRhamProj_xi σ.1
      obtain ⟨u, hu⟩ := X.prod
      have h3 := congrArg (fun r => ev r σ) hu
      simp only [map_mul, Pi.mul_apply, h2] at h3
      obtain ⟨k, hk⟩ : G.xiBdRPlus p ^ 2 ∣ G.xiBdRPlus p := h3 ▸ h1.mul_right _
      have : G.xiBdRPlus p * (G.xiBdRPlus p * k) = G.xiBdRPlus p * 1 := by rw [mul_one, ← mul_assoc, ← sq]; exact hk.symm
      exact G.prime_xB.not_isUnit (IsUnit.of_mul_eq_one _ (mul_left_cancel₀ G.xB_ne_zero this))
    exact ⟨((G.D_unit c).2 hc0).unit, by rw [hc, IsUnit.unit_spec]⟩
  choose w hw using hd
  let R : Subring ({σ : Sg E // Lies σ τ} → BdRPlus p) :=
    { carrier := {b | ∃ r s, r ∈ 𝔖 ∧ s ∈ 𝔖 ∧ IsUnit (ev s) ∧ b * ev s = ev r}
      mul_mem' := by
        rintro a b ⟨r, s, hr, hs, us, e⟩ ⟨r', s', hr', hs', us', e'⟩
        exact ⟨r * r', s * s', mul_mem hr hr', mul_mem hs hs', by rw [map_mul]; exact us.mul us', by
          rw [map_mul, map_mul, ← e, ← e']; ring⟩
      one_mem' := ⟨1, 1, one_mem _, one_mem _, by rw [map_one]; exact isUnit_one, by simp⟩
      add_mem' := by
        rintro a b ⟨r, s, hr, hs, us, e⟩ ⟨r', s', hr', hs', us', e'⟩
        exact ⟨r * s' + r' * s, s * s', add_mem (mul_mem hr hs') (mul_mem hr' hs), mul_mem hs hs',
          by rw [map_mul]; exact us.mul us', by rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring⟩
      zero_mem' := ⟨0, 1, zero_mem _, one_mem _, by rw [map_one]; exact isUnit_one, by simp⟩
      neg_mem' := by
        rintro a ⟨r, s, hr, hs, us, e⟩
        exact ⟨-r, s, neg_mem hr, hs, us, by rw [map_neg, ← e]; ring⟩ }
  have memR : ∀ r ∈ 𝔖, ev r ∈ R := fun r hr => ⟨r, 1, hr, one_mem _, by rw [map_one]; exact isUnit_one, by simp⟩
  have fac : ∀ (m : ℕ) (r : IntegersTensorAinf E), r ∈ 𝔖 → ∀ (σ : {σ : Sg E // Lies σ τ}) (u : (BdRPlus p)ˣ),
      ev r σ = G.xiBdRPlus p ^ m * u →
      ∃ (k : ℕ) (r' : IntegersTensorAinf E), r' ∈ 𝔖 ∧ IsUnit (ev r') ∧ ev r = ev (X.ξ τ) ^ k * ev r' := by
    intro m
    induction m with
    | zero =>
      intro r hr σ u e
      refine ⟨0, r, hr, unitE r hr σ ?_, by simp⟩
      rw [e, pow_zero, one_mul]; exact (G.D_unit _).1 u.isUnit
    | succ m ih =>
      intro r hr σ u e
      have h0 : thD p (ev r σ) = 0 := by rw [e]; simp [pow_succ, G.thetaBdR_xi]
      obtain ⟨s, hs, rfl⟩ := kerS σ r hr h0
      have e1 : G.xiBdRPlus p * ((w σ : BdRPlus p) * ev s σ) = G.xiBdRPlus p * (G.xiBdRPlus p ^ m * u) := by
        have e' := e
        rw [map_mul, Pi.mul_apply, hw σ] at e'
        rw [← mul_assoc, e', pow_succ]; ring
      have e2 := mul_left_cancel₀ G.xB_ne_zero e1
      have e3 : ev s σ = G.xiBdRPlus p ^ m * ((u * (w σ)⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) := by
        rw [Units.val_mul, ← mul_assoc, ← e2, mul_comm ((w σ : BdRPlus p)), mul_assoc, Units.mul_inv, mul_one]
      obtain ⟨k, r', hr', ur', e4⟩ := ih s hs σ _ e3
      exact ⟨k + 1, r', hr', ur', by rw [map_mul, e4, pow_succ]; ring⟩
  have fac' : ∀ r ∈ 𝔖, ev r ≠ 0 →
      ∃ (k : ℕ) (r' : IntegersTensorAinf E), r' ∈ 𝔖 ∧ IsUnit (ev r') ∧ ev r = ev (X.ξ τ) ^ k * ev r' := by
    intro r hr hne
    obtain ⟨σ, hσ⟩ : ∃ σ, ev r σ ≠ 0 := by
      by_contra hc; push_neg at hc; exact hne (funext hc)
    obtain ⟨m, u, e⟩ := G.D_fac hσ
    exact fac m r hr σ u e
  have qmem : ∀ r s, r ∈ 𝔖 → s ∈ 𝔖 → ∀ (us : IsUnit (ev s)), ev r * ↑(us.unit⁻¹) ∈ R :=
    fun r s hr hs us => ⟨r, s, hr, hs, us, by rw [mul_assoc, Units.inv_mul_of_eq (IsUnit.unit_spec us), mul_one]⟩
  have qunit : ∀ r s (hr : r ∈ 𝔖) (hs : s ∈ 𝔖) (ur : IsUnit (ev r)) (us : IsUnit (ev s)),
      IsUnit (⟨ev r * ↑(us.unit⁻¹), qmem r s hr hs us⟩ : R) := fun r s hr hs ur us =>
    IsUnit.of_mul_eq_one (⟨ev s * ↑(ur.unit⁻¹), qmem s r hs hr ur⟩ : R) (Subtype.ext (by
      simp only [Subring.coe_mul, Subring.coe_one]
      calc ev r * ↑(us.unit⁻¹) * (ev s * ↑(ur.unit⁻¹))
          = (ev r * ↑(ur.unit⁻¹)) * (ev s * ↑(us.unit⁻¹)) := by ring
        _ = 1 := by rw [Units.mul_inv_of_eq (IsUnit.unit_spec ur), Units.mul_inv_of_eq (IsUnit.unit_spec us),
            mul_one]))
  let d : R := ⟨ev (X.ξ τ), memR _ ((mem𝔖 _).2 (X.ξS τ))⟩
  have hnf : ∀ x : R, x ≠ 0 → ∃ (k : ℕ) (u : Rˣ), x = d ^ k * u := by
    intro x hx
    obtain ⟨r, s, hr, hs, us, e⟩ := x.2
    have hr0 : ev r ≠ 0 := by
      intro h0; apply hx; apply Subtype.ext
      rw [h0] at e
      exact (us.mul_left_eq_zero).1 e
    obtain ⟨k, r', hr', ur', e'⟩ := fac' r hr hr0
    refine ⟨k, (qunit r' s hr' hs ur' us).unit, Subtype.ext ?_⟩
    rw [IsUnit.unit_spec, Subring.coe_mul, Subring.coe_pow]
    show x.1 = ev (X.ξ τ) ^ k * (ev r' * ↑(us.unit⁻¹))
    rw [← mul_assoc, ← e', ← e, mul_assoc, Units.mul_inv_of_eq (IsUnit.unit_spec us), mul_one]
  obtain ⟨σ0⟩ := hI
  have dpow : ∀ k : ℕ, (d ^ k : R) ≠ 0 := fun k h0 => by
    have := congrArg (fun z : R => z.1 σ0) h0
    simp only [Subring.coe_pow, Pi.pow_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at this
    rw [show (d : _) = ev (X.ξ τ) from rfl, hw σ0] at this
    exact pow_ne_zero _ (mul_ne_zero G.xB_ne_zero (w σ0).ne_zero) this
  haveI : Nonempty {σ : Sg E // Lies σ τ} := ⟨σ0⟩
  haveI : Nontrivial R := ⟨⟨0, 1, fun h0 => by
    have := congrArg (fun z : R => z.1 σ0) h0
    simp at this⟩⟩
  haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hc
    push_neg at hc
    obtain ⟨k, u, rfl⟩ := hnf a hc.1
    obtain ⟨m, v, rfl⟩ := hnf b hc.2
    have : d ^ k * ↑u * (d ^ m * ↑v) = d ^ (k + m) * ↑(u * v) := by rw [pow_add, Units.val_mul]; ring
    rw [this] at hab
    exact dpow (k + m) ((Units.mul_left_eq_zero _).1 hab)⟩
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  haveI : ValuationRing R := by
    refine ValuationRing.iff_dvd_total.2 ⟨fun a b => ?_⟩
    by_cases ha : a = 0
    · exact Or.inr (ha ▸ dvd_zero b)
    by_cases hb : b = 0
    · exact Or.inl (hb ▸ dvd_zero a)
    obtain ⟨k, u, rfl⟩ := hnf a ha
    obtain ⟨m, v, rfl⟩ := hnf b hb
    rcases le_total k m with hkm | hkm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      exact Or.inl ⟨d ^ j * ↑(u⁻¹ * v), by
        rw [pow_add, Units.val_mul]
        calc d ^ k * d ^ j * ↑v = d ^ k * d ^ j * (↑u * ↑u⁻¹) * ↑v := by rw [Units.mul_inv, mul_one]
          _ = _ := by ring⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
      exact Or.inr ⟨d ^ j * ↑(v⁻¹ * u), by
        rw [pow_add, Units.val_mul]
        calc d ^ m * d ^ j * ↑u = d ^ m * d ^ j * (↑v * ↑v⁻¹) * ↑u := by rw [Units.mul_inv, mul_one]
          _ = _ := by ring⟩
  let evR : 𝔖 →+* R := (ev.comp 𝔖.val.toRingHom).codRestrict R fun x => memR x.1 x.2
  let hS : Fin (N + 1) → Matrix (Fin n) (Fin n) 𝔖 := fun i => Matrix.of fun a b =>
    ⟨(h i).val a b, (mem𝔖 _).2 (hP.1 i a b).1⟩
  let DS : Fin N → Matrix (Fin n) (Fin n) 𝔖 := fun i => Dm n (⟨X.ξ (st i).1, (mem𝔖 _).2 (X.ξS _)⟩ : 𝔖) (st i).2
  have hmatS : (tup hS DS).map 𝔖.val.toRingHom = X.mat st h := by
    rw [tupleProduct_map]
    unfold DistinguishedElementData.mat
    congr 1 <;> funext i
    all_goals first | (rw [partialDiagonal_map]; rfl) | (ext a b; rfl)
  have fixD : ∀ g ∈ B.M.fixingSubgroup, ∀ r ∈ 𝔖, gD (OE E) g (toD E r) = toD E r := fun g hg r hr => by
    have hgK : g ∈ B.𝒦.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (B.hM.le hx)
    have hu : σF g X.u = X.u := by rw [hX]; exact B.hM.fix g hg
    rw [toDeRham_eq, gD_rD_eq_rD_galois]
    congr 1
    rw [show (mσ (OE E) g).R (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) r) =
      algebraMap _ _ (coeffTensorMap (OE E) (σA g) r) from compMap_of _ _ _ _ r, X.fixes_series_ring g hgK hu r ((mem𝔖 r).1 hr)]
  have eqv : ∀ g (hg : g ∈ B.M.fixingSubgroup) (σ : {σ : Sg E // Lies σ τ}) (b : R),
      σDp g (b.1 σ) = b.1 ⟨_, gLies g hg σ.1 τ σ.2⟩ := by
    intro g hg σ b
    obtain ⟨r, s, hr, hs, us, e⟩ := b.2
    have ev_g : ∀ t ∈ 𝔖, σDp g (ev t σ) = ev t ⟨_, gLies g hg σ.1 τ σ.2⟩ := fun t ht => by
      rw [ev_apply, ev_apply, ← G.deRhamProj_galois, fixD g hg t ht]
    have e1 := congrArg (fun z => σDp g (z σ)) e
    simp only [Pi.mul_apply, map_mul, ev_g r hr, ev_g s hs] at e1
    have e2 := congrFun e ⟨_, gLies g hg σ.1 τ σ.2⟩
    simp only [Pi.mul_apply] at e2
    exact ((Pi.isUnit_iff.1 us) _).mul_right_cancel (e1.trans e2.symm)
  refine ⟨R, inferInstance, inferInstance, inferInstance, d, fun σ => (Pi.evalRingHom _ σ).comp R.subtype, w,
    (tup hS DS).map evR, hnf, fun σ => ?_, fun σ => hw σ, fun g hg σ => RingHom.ext fun b => eqv g hg σ b⟩
  rw [Matrix.map_map, ← hmatS, Matrix.map_map, Matrix.map_map, Matrix.map_map]
  rfl

end ArtinAllFieldsProofs.SmithFormComponentLift
