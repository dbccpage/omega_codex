import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.IntegralForm.AdaptedBasis

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Je
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LU
open MvPowerSeries (coeff constantCoeff)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime]
  {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z}
  (𝒥 : BranchDataOverField r i D₀) (j : ℕ) {v : Plc K} (L : Lcl v)
variable {𝒥 j L}
theorem pt_map (D : c.NodeFrameData j L.O) (s u) : mA L.O.subtype (D.pt s u) = (D.map L.O.subtype).pt s u := by cases u <;> simp [NodeFrameData.pt, NodeFrameData.map]
theorem coefficientMap_injective : Function.Injective (mA (Ax := Ax) (n := n) L.O.subtype) := MvPolynomial.map_injective _ (up_inj Subtype.val_injective)
theorem coefficientMap_map_C {α β : Type} (t : Matrix α β (PS n L.O)) : (t.map MvPolynomial.C).map (mA (Ax := Ax) L.O.subtype) = (t.map L.up).map MvPolynomial.C :=
  Matrix.ext fun _ _ => MvPolynomial.map_C _ _
theorem map_smul_one_matrix₂ {R R' β : Type} [CommRing R] [CommRing R'] [DecidableEq β] (f : R →+* R') (x : R) : (x • (1 : Matrix β β R)).map f = f x • 1 := by
  ext a b; by_cases e : a = b <;> simp [e]
theorem ev_up {D : c.NodeFrameData j L.O} (e : (D.map L.O.subtype).pt = (𝒥.D j).pt) (t) (P : MvPolynomial c.V (𝓞 K)) :
    mA L.O.subtype (D.ev t (P.map (κL L))) = (𝒥.D j).ev t (P.map (algebraMap _ K)) :=
  RingHom.congr_fun (f := (mA L.O.subtype).comp ((D.ev t).comp (MvPolynomial.map (κL L)))) (g := ((𝒥.D j).ev t).comp (MvPolynomial.map (algebraMap _ K)))
    (MvPolynomial.ringHom_ext (fun x => by simp [NodeFrameData.ev]; rfl) fun u => by simp only [NodeFrameData.ev, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', pt_map, e]) P
theorem ex_w (E : JetsIntegralAt L D₀) (hd : Ax → r.d j ∉ v.I) (hw : ∀ u, (r.d j : K) • r.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) fun i => .C (s.y i) + .X i) :
    L.O.subtype ∘ E.y = s.y ∧ ∀ u, ∃ w, L.up w = r.w j u := by
  have y : ∀ i, (E.y i).1 = s.y i := fun i => (E.y_eq i).trans (Subtype.ext ((D₀.y_eq i).trans (s.eq.1 i).symm))
  refine ⟨funext y, fun u => ?_⟩
  obtain ⟨a, ha⟩ := (κ_unit L (hd u)).exists_left_inv
  refine ⟨.C a * (r.b j u).eval₂ (MvPowerSeries.C.comp (κL L)) fun i => .C (E.y i) + .X i, ?_⟩
  rw [map_mul, MvPolynomial.eval₂_comp_left, show L.up.comp (MvPowerSeries.C.comp (κL L)) = MvPowerSeries.C.comp (algebraMap _ K) from RingHom.ext fun x => MvPowerSeries.map_C L.O.subtype (κL L x),
    show (L.up ∘ fun i => .C (E.y i) + .X i) = fun i => .C (s.y i) + .X i from funext fun i => by simp [y], ← hw, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.map_C, ← mul_assoc, ← map_mul,
    show L.O.subtype a * (r.d j : K) = 1 from congrArg Subtype.val ha, map_one, one_mul]
theorem mu' {R R' : Type} [Ring R] [Ring R'] {μ : R →+* R'} {C : R'} {X X' Z Z'} (a : μ X * C = C * Z) (b : μ X' * C = C * Z') : μ (X * X') * C = C * (Z * Z') := by
  rw [map_mul, mul_assoc, b, ← mul_assoc, a, mul_assoc]
theorem ex_hom {S R R' : Type} [Ring S] [Ring R] [Ring R'] {μ : R →+* R'} {C : R'} (inj : ∀ {X X'}, μ X * C = μ X' * C → X = X') (T : Set S) (Ψ : S →+* R')
    (h : ∀ f ∈ T, ∃ X, μ X * C = C * Ψ f) : ∃ ψ : Subring.closure T →+* R, ∀ f, μ (ψ f) * C = C * Ψ f := by
  have : ∀ f ∈ Subring.closure T, ∃ X, μ X * C = C * Ψ f := fun f hf => by
    induction hf using Subring.closure_induction with
    | mem f hf => exact h f hf
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | add _ _ _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, by rw [map_add Ψ, mul_add, ← a, ← b, ← add_mul, ← map_add]⟩
    | neg _ _ a => exact let ⟨_, a⟩ := a; ⟨_, by rw [map_neg Ψ, mul_neg, ← a, ← neg_mul, ← map_neg]⟩
    | mul _ _ _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, by rw [map_mul Ψ, mu' a b]⟩
  choose ψ hψ using fun f : Subring.closure T => this f.1 f.2
  exact ⟨⟨⟨⟨ψ, inj (by simp [hψ])⟩, fun x y => inj (by rw [mu' (hψ x) (hψ y), hψ]; simp)⟩, inj (by simp [hψ]),
    fun x y => inj (by rw [map_add, add_mul, hψ, hψ, hψ]; simp [mul_add])⟩, hψ⟩
theorem cj {R : Type} [Monoid R] (B : Rˣ) (X X' : R) : B.1 * X * B⁻¹.1 * (B.1 * X' * B⁻¹.1) = B.1 * (X * X') * B⁻¹.1 := by simp only [mul_assoc, Units.inv_mul_cancel_left]
theorem ex_ε (o : IntegralJetForm 𝒥.J j L) {N : ℕ} (un : IsUnit (N : L.O)) (a : App (Ψ₀ 𝒥 j) N (pj br _) ∧ ∀ γ, App (Ψ₀ 𝒥 j) N (pj br _ * (𝒥.D j).e γ * pj br _)) :
    ∃ (o : IntegralJetForm 𝒥.J j L) (B : (Matrix (c.β.ι j) (c.β.ι j) (PS n K))ˣ) (ε : (c.AffineMapsAtLevel j)ˣ → Matrix (c.β.ι j) (c.β.ι j) (PS n L.O)), pj br _ * B.1 = B.1 * pj br _ ∧
      o.E.map L.up = B.1 * (𝒥.D j).U ∧ (∀ f, B.1 * Ψ₀ 𝒥 j f * B⁻¹.1 = (o.Λ f).map L.up) ∧ (∀ γ, (ε γ).map L.up = B.1 * (𝒥.D j).e γ * B⁻¹.1) ∧
      (∀ γ x x', ¬br x ∨ ¬br x' → ε γ x x' = if γ = 1 ∧ x = x' then 1 else 0) ∧ ∀ (a : ℕ) (F : PS n L.O →+* PS n v.k), (∀ x, F x = L.dn x ^ v.p.1 ^ a) →
        ∃ u : Matrix (c.β.ι j) (c.β.ι j) (PS n v.k), IsUnit u ∧ pj br _ * u = u * pj br _ ∧ u *ᵥ (F ∘ o.ω) = L.dn ∘ o.ω ∧ (∀ γ, u * (ε γ).map F = (ε γ).map L.dn * u) ∧
          ∀ f, u * (o.Λ f).map F = (o.Λ f).map L.dn ^ v.p.1 ^ a * u := by
  obtain ⟨o, bp⟩ := adj o un a.1
  obtain ⟨B, hB⟩ := o.eq.1.mul (Uu 𝒥 j)⁻¹.isUnit
  rw [← hB] at bp
  obtain ⟨-, -, -, -, is, -⟩ := 𝒥.is j
  have BU : o.E.map L.up = B.1 * (𝒥.D j).U := by rw [hB, ← adaptedBasis_matrix_val_eq, Units.inv_mul_cancel_right]
  have e : ∀ f, B.1 * Ψ₀ 𝒥 j f * B⁻¹.1 = (o.Λ f).map L.up := fun f => by
    rw [Units.mul_inv_eq_iff_eq_mul, hB, Ψ₀, ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, ← o.eq.2.2, mul_assoc]
  have pb : B.1 * pj br _ * B⁻¹.1 = pj br _ := by rw [← bp, Units.mul_inv_cancel_right]
  have aP : App o.Λ N (pj br _) := by
    obtain ⟨π, hπ, b⟩ := App.int L.O un (by simpa only [e] using a.1.conj B.1 B⁻¹.1)
    rwa [upI L (hπ.trans (pb.trans (projector_map₃ _).symm))] at b
  choose Y hY aY using fun γ => App.int L.O un (by simpa only [e] using (a.2 γ).conj B.1 B⁻¹.1)
  obtain ⟨ε, hε⟩ : ∃ ε : _ → Matrix _ _ (PS n L.O), ∀ γ, ε γ = Y γ + if γ = 1 then 1 - pj br _ else 0 := ⟨_, fun _ => rfl⟩
  have mε : ∀ {R} [CommRing R] (F : PS n L.O →+* R) γ, (ε γ).map F = (Y γ).map F + if γ = 1 then 1 - pj br _ else 0 := fun F γ => by
    rw [hε, ← projector_map₃ F]; simp only [← RingHom.mapMatrix_apply, map_add, apply_ite F.mapMatrix, map_sub, map_one, map_zero]
  have eε : ∀ γ, (ε γ).map L.up = B.1 * (𝒥.D j).e γ * B⁻¹.1 := fun γ => by
    rw [mε, hY]; conv_rhs => rw [e_eq]
    rw [mul_add, add_mul]; split_ifs <;> simp only [mul_sub, sub_mul, pb, mul_one, Units.mul_inv, mul_zero, zero_mul]
  have pe : ∀ γ, pj br _ * (𝒥.D j).e γ = (𝒥.D j).e γ * pj br _ := fun γ => blk_iff.1 fun x x' n =>
    ((is.idm.2 γ).2.2 x x' (by tauto)).trans (if_neg fun e : _ ∧ x = x' => n (e.2 ▸ Iff.rfl))
  have pY : ∀ γ, pj br _ * Y γ * pj br _ = Y γ := fun γ => upI L (by
    rw [Matrix.map_mul, Matrix.map_mul, projector_map₃, hY]
    calc _ = B.1 * pj br _ * B⁻¹.1 * (B.1 * (pj br _ * (𝒥.D j).e γ * pj br _) * B⁻¹.1) * (B.1 * pj br _ * B⁻¹.1) := by rw [pb]
      _ = _ := by rw [cj, cj, ← mul_assoc (pj br _), ← mul_assoc (pj br _), projector_mul_self₂, mul_assoc _ (pj br _), projector_mul_self₂])
  have iY : ∀ γ, Y γ * Y γ = Y γ := fun γ => upI L (by
    rw [Matrix.map_mul, hY, cj, pe, mul_assoc _ (pj br _) (pj br _), projector_mul_self₂, mul_assoc ((𝒥.D j).e γ), ← mul_assoc (pj br _), pe, mul_assoc _ (pj br _), projector_mul_self₂, ← mul_assoc ((𝒥.D j).e γ),
      (is.idm.2 γ).1, if_pos rfl])
  refine ⟨o, B, ε, bp, BU, e, eε, fun γ x x' b => ?_, fun a F hF => ?_⟩
  · rw [hε, ← pY]
    simp only [pj, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.ite_apply, Matrix.sub_apply, one_apply, diagonal_apply, Matrix.zero_apply]
    by_cases e : x = x'
    · subst e; simp [b.elim id id]
    · rcases b with b | b <;> simp [b, e]
  · have : CharP v.k v.p.1 := (CharP.charP_iff_prime_eq_zero v.p.2).2 ((map_natCast v.ρ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 v.mem))
    have : CharP (PS n v.k) v.p.1 := charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective _
    obtain ⟨u, iu, b, d⟩ := o.pow a (iterateFrobenius _ v.p.1 a) fun _ => rfl
    obtain rfl : F = (iterateFrobenius _ v.p.1 a).comp L.dn := RingHom.ext hF
    have q0 := pow_ne_zero a v.p.2.ne_zero
    have P := aP.frob projector_mul_self₂ un L.ρ q0 hF d
    rw [projector_map₃, projector_map₃] at P
    refine ⟨u, iu, P.symm, b, fun γ => ?_, d⟩
    · simp only [mε, mul_add, add_mul, (aY γ).frob (iY γ) un L.ρ q0 hF d]
      split_ifs <;> simp [mul_sub, sub_mul, P]
theorem nonempty_integralForm (E : JetsIntegralAt L D₀) (o : IntegralJetForm 𝒥.J j L) {N : ℕ} (un : IsUnit (N : L.O)) (a : App (Ψ₀ 𝒥 j) N (pj br _) ∧ ∀ γ, App (Ψ₀ 𝒥 j) N (pj br _ * (𝒥.D j).e γ * pj br _))
    (hd : Ax → r.d j ∉ v.I) (hw : ∀ u, (r.d j : K) • r.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) fun i => .C (s.y i) + .X i) : Nonempty (IntegralFormWithFrobenius 𝒥 j E) := by
  obtain ⟨o, B, ε, bp, BU, e, eε, of, pw⟩ := ex_ε o un a
  obtain ⟨-, -, hy, hw', is, hp⟩ := 𝒥.is j
  obtain ⟨ey, ew⟩ := ex_w E hd hw
  choose w ew using ew
  let D : c.NodeFrameData j L.O := ⟨E.y, w, o.E, o.E', ε⟩
  have pt : (D.map L.O.subtype).pt = (𝒥.D j).pt := by
    funext t; unfold NodeFrameData.pt; rw [hy, hw', ← ey, ← funext ew]; rfl
  obtain ⟨C, hC⟩ : ∃ C : Matrix _ _ (Aj Ax n K), C = B.1.map MvPolynomial.C := ⟨_, rfl⟩
  have uC : IsUnit C := hC ▸ B.isUnit.map (MvPolynomial.C (σ := Ax)).mapMatrix
  let μ := (mA (Ax := Ax) (n := n) L.O.subtype).mapMatrix (m := c.β.ι j)
  have inj : ∀ {X X'}, μ X * C = μ X' * C → X = X' := fun e => Matrix.map_injective coefficientMap_injective (uC.mul_right_cancel e)
  have cB : ∀ {X : Matrix _ _ (PS n L.O)} {X'}, X.map L.up = B.1 * X' * B⁻¹.1 → μ (X.map MvPolynomial.C) * C = C * X'.map MvPolynomial.C := fun e => by
    rw [RingHom.mapMatrix_apply, coefficientMap_map_C, e, hC, ← Matrix.map_mul, ← Matrix.map_mul, Units.inv_mul_cancel_right]
  have em : ∀ t f, μ ((o.Λ f).map MvPolynomial.C) * C = C * 𝒥.Ψ j t (c.em j f) := fun t f => by rw [Ψ_eq, cB (e f).symm]
  have sc : ∀ x, μ (x • 1) * C = C * (mA L.O.subtype x • 1) := fun x => by rw [RingHom.mapMatrix_apply, map_smul_one_matrix₂, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have : ∀ t, ∃ ψ : c.IntegralFunctionSubring j →+* _, ∀ f, μ (ψ f) * C = C * 𝒥.Ψ j t f := fun t => ex_hom inj _ _ (by
    rintro _ (⟨f, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨_, em t f⟩
    · exact ⟨D.pt t u • 1, by rw [sc, pt_map, pt, hp, NodeFrameData.ev, MvPolynomial.eval₂Hom_X']⟩)
  choose ψ hψ using this
  have ψe : ∀ t (f : (c.X j).S) h, ψ t ⟨c.em j f, h⟩ = (o.Λ f).map MvPolynomial.C := fun t f h => inj ((hψ _ _).trans (em t f).symm)
  have pC : μ (pj br _) * C = C * pj br _ := by
    have := cB (X' := pj br _) ((projector_map₃ L.up).trans (by rw [← bp, Units.mul_inv_cancel_right]))
    rwa [projector_map₃, projector_map₃] at this
  refine ⟨⟨D, κL L, ψ, o.ω, B, ⟨pt, rfl, fun _ => rfl, B.isUnit, blk_iff.2 bp, BU, fun γ => by
      rw [show (D.e γ).map _ = _ from eε γ, Units.inv_mul_cancel_right], fun t f => hC ▸ hψ t f⟩, ⟨⟨fun t P h => ?_, ⟨fun t h => ?_, fun t x h => ?_⟩, fun t f => ?_,
      fun f h => ⟨_, fun t => ψe t f h⟩, fun t f h x x' b => ?_, ?_, fun γ => ⟨fun γ' => ?_, fun t f => ?_, of γ⟩⟩, fun u => κ_unit L (hd u)⟩, fun a F hF => ?_⟩⟩
  · exact inj ((hψ t _).trans (by rw [sc, ev_up pt]; exact congrArg _ (hp t _)))
  · obtain ⟨f, hf, -⟩ := h_em (c := c) j
    refine (congrArg (ψ t) (Subtype.ext hf)).trans ((ψe t f (hf ▸ h)).trans (congrArg (Matrix.map · MvPolynomial.C) (upI L (o.eq.1.mul_right_cancel ?_))))
    rw [o.eq.2.2, ← hf, ← o.inv]; simp only [D, Matrix.map_mul, mul_assoc]
  · obtain ⟨f, hf⟩ := fr_em j x
    have : (o.Λ f).map L.up *ᵥ (L.up ∘ o.ω) = fun y => L.up (o.E y x) := by
      rw [← o.eq.2.1, mulVec_mulVec, o.eq.2.2, ← mulVec_mulVec, ← hf, 𝒥.J.M_u, mulVec_single_one]; rfl
    refine (congrArg (· *ᵥ _) ((congrArg (ψ t) (Subtype.ext hf)).trans (ψe t f (hf ▸ h)))).trans (funext fun y => ?_)
    exact (RingHom.map_mulVec _ _ _ y).symm.trans (congrArg _ (up_inj Subtype.val_injective ((L.up.map_mulVec _ _ y).trans (congrFun this y))))
  · exact blk_iff.2 (inj ((mu' pC (hψ t f)).trans ((congrArg _ (blk_iff.1 (is.blk t ⟨f, trivial⟩))).trans (mu' (hψ t f) pC).symm)))
  · have : pj br _ * ψ t ⟨_, h⟩ = pj br _ * (MvPolynomial.C (E.s f) : Aj Ax n _) • 1 := inj ((mu' pC (hψ t _)).trans (((mu' pC (sc _)).trans (congrArg _ (Matrix.ext fun y y' => by
      simp only [pj, diagonal_mul]
      split_ifs with b
      · rw [show 𝒥.Ψ j t (c.em j f) y y' = _ from is.reg t f trivial y y' b, MvPolynomial.map_C, E.s_eq]; by_cases e : y = y' <;> simp [e]
      · rw [zero_mul, zero_mul]))).symm))
    have := congrFun₂ this x x'
    simp only [pj, diagonal_mul, if_pos b, one_mul] at this
    exact this.trans (by by_cases e : x = x' <;> simp [e])
  · refine upI L ((map_sum L.up.mapMatrix _ _).trans ?_)
    simp only [RingHom.mapMatrix_apply, D, eε, ← Finset.sum_mul, ← Finset.mul_sum, is.idm.1]; simp
  · refine upI L ?_
    simp only [D, Matrix.map_mul, eε, cj, (is.idm.2 γ).1]
    split_ifs <;> simp only [eε, mul_zero, zero_mul, Matrix.map_zero _ (map_zero L.up)]
  · exact inj ((mu' (cB (eε γ)) (hψ t f)).trans ((congrArg _ ((is.idm.2 γ).2.1 t ⟨f, trivial⟩)).trans (mu' (hψ t f) (cB (eε γ))).symm))
  · obtain ⟨u, iu, a, b, d, p⟩ := pw a F hF
    exact ⟨u, iu, blk_iff.2 a, b, d, fun f h t e => C_inj ((ψe 0 f h).symm.trans e) ▸ p f⟩

end TranscendenceDegreeOne.E.Je
