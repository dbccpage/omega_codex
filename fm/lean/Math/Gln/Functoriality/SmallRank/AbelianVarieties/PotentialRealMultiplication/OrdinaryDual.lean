import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.DiagonalCharacters
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialRealMultiplication.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Oddness
section
open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsOpenKernelHom)
open TotallyRealModularity.G (repOverIntegralClosure)
open DerivedPatching.DiagonalCharacterPair
noncomputable section
namespace ModularityOverCMFields.OrdinaryMemberDual
variable {l : ℕ} [Fact l.Prime] {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}
  {X : GL (Fin 2) (kl l)}

structure ReducibleMemberCharacterData (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]) : Prop where
  rep : IsRep (Gal k) (repOverIntegralClosure ρ)
  det : ∀ g ∈ Gal k, (ρ g).val.det * (ez l g : ℤ_[l]) ^ 1 = 1
  frob : ∀ P : Ideal Zb, P.IsMaximal → Off B P → (l : Zb) ∉ P → Unram k P ρ ∧
    ∀ φ, IsFrob k P φ → (((ρ φ⁻¹).val.trace : ℤ_[l]) : ℚ_[l]) = lam (a P)

def dl (ρ : Rep 2 ℤ_[l]) : Rep 2 ℤ_[l] := fun g =>
  ⟨((ρ g)⁻¹.val)ᵀ, (ρ g).valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
theorem dualRep_eq_baseChange_dual (ρ : Rep 2 ℤ_[l]) : EllipticTateModule.du ρ = repOverIntegralClosure (dl ρ) := rfl
theorem inv_eq (h : IsHom (Gal k) ρ) {g : G} (hg : g ∈ Gal k) : (ρ g)⁻¹ = ρ g⁻¹ := by
  have o : ρ 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  exact inv_eq_of_mul_eq_one_right (by rw [← h _ hg _ (inv_mem hg), mul_inv_cancel, o])
theorem dualRep_val_eq_transpose_inv (h : IsHom (Gal k) ρ) {g : G} (hg : g ∈ Gal k) : (dl ρ g).val = ((ρ g⁻¹).val)ᵀ := by
  rw [← inv_eq h hg]; rfl
theorem dualRep_map_mul (h : IsHom (Gal k) ρ) {x y : G} (hx : x ∈ Gal k) (hy : y ∈ Gal k) : dl ρ (x * y) = dl ρ x * dl ρ y :=
  Units.ext (by
    show (((ρ (x * y))⁻¹).val)ᵀ = (((ρ x)⁻¹).val)ᵀ * (((ρ y)⁻¹).val)ᵀ
    rw [h x hx y hy, mul_inv_rev, Units.val_mul, Matrix.transpose_mul])
theorem gen_val (r : Rep 2 ℤ_[l]) (g : G) : (gen (repOverIntegralClosure r) g).val = (r g).val.map (AbelianSurfaceModularity.zq l) := by
  ext i j
  by_cases c : i = j
  · subst c; simp [gen, repOverIntegralClosure, zO]; rfl
  · simp [gen, repOverIntegralClosure, zO]; rfl

theorem wk (h : TotallyRealModularity.LatticeSystemMember k M a B lam ρ) : ReducibleMemberCharacterData k M a B lam (dl ρ) := by
  refine ⟨⟨fun x hx y hy => ?_, ?_⟩, fun g hg => ?_, fun P hP ho hl => ⟨fun g hg => ?_, fun φ hφ => ?_⟩⟩
  · show Matrix.GeneralLinearGroup.map _ _ = _
    rw [dualRep_map_mul h.hom hx hy, map_mul]; rfl
  · have c0 : ContinuousOn (fun g => (ρ g⁻¹).val) (Gal k : Set G) :=
      h.cont.comp continuous_inv.continuousOn fun g hg => inv_mem hg
    have c1 : ContinuousOn (fun g => (dl ρ g).val) (Gal k : Set G) :=
      ((continuous_id.matrix_transpose).comp_continuousOn c0).congr fun g hg => dualRep_val_eq_transpose_inv h.hom hg
    simp only [gen_val]
    exact (continuous_id.matrix_map ((continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val)).comp_continuousOn c1
  · show (((ρ g)⁻¹).val)ᵀ.det * _ = 1
    rw [Matrix.det_transpose, pow_one, ← h.det g hg, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]
    simp
  · have e := (h.frob P hP ho hl).1 g hg
    exact Units.ext (by show (((ρ g)⁻¹).val)ᵀ = 1; rw [e]; simp)
  · rw [dualRep_val_eq_transpose_inv h.hom (inv_mem hφ.1), inv_inv, Matrix.trace_transpose]
    exact (h.frob P hP ho hl).2 φ hφ

theorem trace_reduction_dual_of_mem_inertia (hs : SplC l k) (h : TotallyRealModularity.LatticeSystemMember k M a B lam ρ) (P : Ideal Zb) (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) (g : G)
    (hg : g ∈ Ine P) : (md (dl ρ) g).val.trace = 1 + (md (dl ρ) g).val.det := by
  have hk : g ∈ Gal k := hs P hP hlP (Ine_le_Dec P hg)
  have hi : g⁻¹ ∈ Ine P := inv_mem hg
  have hik : g⁻¹ ∈ Gal k := inv_mem hk
  obtain ⟨Y, h1, h2⟩ := h.ord P hP hlP
  have a1 := h1 g⁻¹ ⟨Ine_le_Dec P hi, hik⟩
  have a2 := h2 g⁻¹ ⟨hi, hik⟩
  have t : (ρ g⁻¹).val.trace = (Y * ρ g⁻¹ * Y⁻¹).val.trace := (Matrix.trace_units_conj Y _).symm
  have d : (ρ g⁻¹).val.det = (Y * ρ g⁻¹ * Y⁻¹).val.det := (Matrix.det_units_conj Y _).symm
  rw [trace_md_eq_toZMod_trace, det_reduction_mod_eq_toZMod, dualRep_val_eq_transpose_inv h.hom hk, Matrix.trace_transpose, Matrix.det_transpose, t, d, Matrix.trace_fin_two,
    Matrix.det_fin_two, a1, a2]
  simp [add_comm]

theorem isHom_reduction_of_reducibleMember (h : ReducibleMemberCharacterData k M a B lam ρ) : IsHom (Gal k) (md ρ) := fun x hx y hy => by
  have mi : Function.Injective (Matrix.GeneralLinearGroup.map (ii l) : GL (Fin 2) (ZMod l) → _) := fun a b e =>
    Units.ext (Matrix.ext fun x y => (ii l).injective (congrArg (fun M : GL (Fin 2) (kl l) => M.val x y) e))
  exact mi (by
    rw [map_mul, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, ← TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, AutomorphyLiftingStatement.red, h.rep.1 x hx y hy, map_mul])

theorem reduction_trivial_on_finite_extension (h : ReducibleMemberCharacterData k M a B lam ρ) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, md ρ g = 1 := by
  have e : ∀ (g : G) i j, ((gen (repOverIntegralClosure ρ) g).val - 1) i j =
      algebraMap ℚ_[l] (Ql l) (((((ρ g).val - 1) i j : ℤ_[l])) : ℚ_[l]) := fun g i j => by
    by_cases c : i = j
    · subst c; simp [gen, repOverIntegralClosure, zO]; rfl
    · simp [gen, repOverIntegralClosure, zO, c]; rfl
  have o : repOverIntegralClosure ρ 1 = 1 := by
    have := h.rep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have c : Continuous fun g : Gal k => (gen (repOverIntegralClosure ρ) g).val := h.rep.2.domRestrict
  obtain ⟨N, hN, fz⟩ := EllipticTateModule.ImaginaryQuadraticHeckeChar.small_N (k := k) (s := {g | ∀ i j, ‖((gen (repOverIntegralClosure ρ) g).val - 1) i j‖ < 1})
    (IsOpen.mem_nhds (by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt ((c.sub continuous_const).matrix_elem i j).norm continuous_const) fun i j => by
      simp [gen, o])
  refine ⟨N, hN, fun g hg => Units.ext (Matrix.ext fun i j => ?_)⟩
  have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    have := fz ⟨g, hg.1⟩ hg.2 i j
    rw [e, norm_algebraMap'] at this
    exact PadicInt.mem_nonunits.2 this
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
  show ((ρ g).val.map PadicInt.toZMod) i j = _
  rw [Matrix.map_apply, h0]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

theorem tt_mul (h : ReducibleMemberCharacterData k M a B lam ρ) {x y : G} (hx : x ∈ Gal k) (hy : y ∈ Gal k) :
    TT X ρ (x * y) = TT X ρ x * TT X ρ y := by
  simp only [TT, AutomorphyLiftingStatement.red, h.rep.1 x hx y hy, map_mul]; group
theorem mul_d (h : ReducibleMemberCharacterData k M a B lam ρ) (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0) :
    (∀ x ∈ Gal k, ∀ y ∈ Gal k, (TT X ρ (x * y)).val 0 0 = (TT X ρ x).val 0 0 * (TT X ρ y).val 0 0) ∧
    ∀ x ∈ Gal k, ∀ y ∈ Gal k, (TT X ρ (x * y)).val 1 1 = (TT X ρ x).val 1 1 * (TT X ρ y).val 1 1 := by
  constructor <;> intro x hx y hy <;> rw [tt_mul h hx hy] <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, st x hx, st y hy]

theorem det_unit (h : ReducibleMemberCharacterData k M a B lam ρ) {g : G} (hg : g ∈ Gal k) :
    (md ρ g).val.det * (um l (ez l g) : ZMod l) = 1 := by
  have := congrArg PadicInt.toZMod (h.det g hg)
  rw [map_mul, map_pow, pow_one, map_one, ← det_reduction_mod_eq_toZMod] at this
  exact this

theorem exists_w (hl : 2 < l) (hs : SplC l k) (h : ReducibleMemberCharacterData k M a B lam ρ) (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0)
    (tr1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (md ρ g).val.trace = 1 + (md ρ g).val.det) :
    ∃ w : G → ZMod l, ∀ g ∈ Gal k, ii l (w g) = (TT X ρ g).val 0 0 := by
  have := TotallyRealModularity.CrystallineReductionInertia.chK (l := l)
  have nz : ∀ g ∈ Gal k, (TT X ρ g).val 0 0 * (TT X ρ g).val 1 1 ≠ 0 := fun g hg e => by
    rw [prod_d (st g hg)] at e
    have := det_unit h hg
    rw [(map_eq_zero _).1 e, zero_mul] at this
    exact zero_ne_one this
  rcases fix_or (Gal k) (ii l) (mul_d h st).1 (mul_d h st).2 (fun g hg => left_ne_zero_of_mul (nz g hg))
    (fun g hg => right_ne_zero_of_mul (nz g hg)) (fun g hg => ⟨_, _, sum_d g, prod_d (st g hg)⟩) with c | c
  · have : ∀ g, ∃ z, g ∈ Gal k → ii l z = (TT X ρ g).val 0 0 := fun g => by
      by_cases hg : g ∈ Gal k
      · obtain ⟨z, e⟩ := fix_mem (ii l) (c g hg)
        exact ⟨z, fun _ => e⟩
      · exact ⟨0, fun e => absurd e hg⟩
    choose w hw using this
    exact ⟨w, hw⟩
  · exfalso
    obtain ⟨P, hP, hlP, -⟩ := EllipticTateModule.DihedralCaseInduction.exists_P (l := l) (IsAlgClosed.lift : Qb →ₐ[ℚ] Ql l).toRingHom
    obtain ⟨u, hu⟩ := two_unit hl
    obtain ⟨g, hgI, rfl⟩ := EllipticTateModule.ine.2.1 l P hP hlP u
    have hg : g ∈ Gal k := hs P hP hlP (Ine_le_Dec P hgI)
    have e1 := sum_d (X := X) (ρ := ρ) g
    have e2 := prod_d (st g hg)
    have e3 := c g hg
    rw [tr1 P hP hlP g hgI, map_add, map_one] at e1
    generalize (TT X ρ g).val 0 0 = x at *
    generalize (TT X ρ g).val 1 1 = y at *
    have d1 : (md ρ g).val.det = 1 := (ii l).injective (by
      rw [map_one]
      have e4 : (x - 1) * (y - 1) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 e4 with e5 | e5
      · rw [sub_eq_zero.1 e5, one_pow] at e3
        rw [← e2, sub_eq_zero.1 e5, ← e3, one_mul]
      · have e6 : x = ii l (md ρ g).val.det := by rw [sub_eq_zero.1 e5] at e1; linear_combination e1
        rw [e6, ← map_pow, ZMod.pow_card, sub_eq_zero.1 e5] at e3
        exact e3)
    have := det_unit h hg
    rw [d1, one_mul] at this
    exact hu (Units.ext this)
theorem characterData_exists_of_inertia_trace (hl : 2 < l) (hfd : FiniteDimensional ℚ k) (hs : SplC l k) (h : ReducibleMemberCharacterData k M a B lam ρ)
    (st : ∀ g ∈ Gal k, (TT X ρ g).val 1 0 = 0)
    (tr1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (md ρ g).val.trace = 1 + (md ρ g).val.det) :
    ∃ χ, ReducibleMemberCharacters k M a B l lam χ := by
  obtain ⟨w, hw⟩ := exists_w hl hs h st tr1
  have ij := (ii l).injective
  have wm : ∀ x ∈ Gal k, ∀ y ∈ Gal k, w (x * y) = w x * w y := fun x hx y hy => ij (by
    rw [map_mul, hw _ (mul_mem hx hy), hw _ hx, hw _ hy, (mul_d h st).1 x hx y hy])
  have w2 : ∀ g ∈ Gal k, w g ^ 2 - (md ρ g).val.trace * w g + (md ρ g).val.det = 0 := fun g hg => ij (by
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    rw [hw g hg, ← sum_d (X := X), ← prod_d (st g hg)]; ring)
  have w0 : ∀ g ∈ Gal k, w g ≠ 0 := fun g hg e => by
    have e1 := w2 g hg
    have e2 := det_unit h hg
    rw [e] at e1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self, zero_add] at e1
    rw [e1, zero_mul] at e2
    exact zero_ne_one e2
  have w1 : ∀ g ∈ Gal k, md ρ g = 1 → w g = 1 := fun g hg e => ij (by
    rw [hw g hg, map_one, TT, TotallyRealModularity.CrystallineReductionInertia.red_zR_eq_map (ii l), e]; simp)
  let ψ : G → (ZMod l)ˣ := fun g => if hz : w g = 0 then 1 else Units.mk0 _ hz
  have hψ : ∀ g ∈ Gal k, (ψ g : ZMod l) = w g := fun g hg => by simp [ψ, w0 g hg]
  have hh : IsHom (Gal k) ψ := fun x hx y hy => Units.ext (by
    rw [Units.val_mul, hψ _ (mul_mem hx hy), hψ _ hx, hψ _ hy, wm x hx y hy])
  have hχ : IsHom (Gal k) fun g => (ψ g)⁻¹ := fun x hx y hy => by
    show (ψ (x * y))⁻¹ = _
    rw [hh x hx y hy, mul_inv]
  have m1 : md ρ 1 = 1 := by
    have := isHom_reduction_of_reducibleMember h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact left_eq_mul.1 this
  have c1 : ∀ g ∈ Gal k, md ρ g = 1 → (ψ g)⁻¹ = 1 := fun g hg e => inv_eq_one.2 (Units.ext (by
    rw [hψ g hg, w1 g hg e, Units.val_one]))
  obtain ⟨N, hN, hfz⟩ := reduction_trivial_on_finite_extension h
  refine ⟨fun g => (ψ g)⁻¹, hχ, ⟨hχ, N, hN, fun g hg => c1 g hg.1 (hfz g hg)⟩, fun P hP ho hlP g hg => c1 g hg.2 ?_, ?_, ?_⟩
  · show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [(h.frob P hP ho hlP).1 g hg, map_one]
  · intro P φ hP ho hlP hφ
    have hk : φ⁻¹ ∈ Gal k := inv_mem hφ.1
    have e1 : (ψ φ)⁻¹ = ψ φ⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
      rw [Units.val_mul, hψ _ hφ.1, hψ _ hk, ← wm _ hφ.1 _ hk, mul_inv_cancel, w1 1 (one_mem _) m1, Units.val_one]))
    have e2 : (um l (ez l φ) : ZMod l) = normOfPlaceUnder k P := by
      show PadicInt.toZMod _ = _
      rw [TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob hfd hP hlP hφ]; simp
    have e3 := det_unit h hφ.1
    have e4 : (md ρ φ).val.det * (md ρ φ⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, ← isHom_reduction_of_reducibleMember h _ hφ.1 _ hk, mul_inv_cancel, m1]; simp
    have e5 : (md ρ φ⁻¹).val.det = normOfPlaceUnder k P := by
      rw [← e2]; linear_combination (um l (ez l φ) : ZMod l) * e4 - (md ρ φ⁻¹).val.det * e3
    refine ⟨(ρ φ⁻¹).val.trace, (h.frob P hP ho hlP).2 φ hφ, ?_⟩
    have := w2 _ hk
    rw [e5, trace_md_eq_toZMod_trace, ← hψ _ hk, ← e1] at this
    exact this
  · intro P hP hlP g hg
    have hk : g ∈ Gal k := hs P hP hlP (Ine_le_Dec P hg)
    have e1 := w2 g hk
    rw [tr1 P hP hlP g hg] at e1
    have e2 : (w g - 1) * (w g - (md ρ g).val.det) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e2 with e | e
    · exact .inl (inv_eq_one.2 (Units.ext (by rw [hψ g hk, sub_eq_zero.1 e, Units.val_one])))
    · exact .inr (inv_eq_of_mul_eq_one_right (Units.ext (by
        rw [Units.val_mul, hψ g hk, sub_eq_zero.1 e, Units.val_one, det_unit h hk])))
end ModularityOverCMFields.OrdinaryMemberDual
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (SplC normOfPlaceUnder)
open DerivedPatching.DiagonalCharacterPair ModularityOverCMFields.OrdinaryMemberDual
open scoped Classical Matrix Pointwise
noncomputable section
theorem ModularityOverCMFields.S.muO : ModularityOverCMFields.S.MuO := by
  intro k M _ a B c _ _ hinf
  have hfd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨N₀, N0, hMB⟩ := EllipticTateModule.ResidualFullImage.bound k hfd B c
  obtain ⟨Φ, hΦ⟩ := ModularityOverCMFields.ModLCharacterType.exists_forall_of_finite_of_antitone (fun b Φ => ∃ (l : ℕ) (_ : Fact l.Prime) (j : Qb →+* Ql l) (χ : G → (ZMod l)ˣ),
      b < l ∧ SplC l k ∧ SystemInertialType k M a B Φ N₀ l j χ)
    (fun Φ b b' hb ⟨l, i, j, χ, h1, h2⟩ => ⟨l, i, j, χ, by omega, h2⟩) fun b => by
      obtain ⟨l, hl, lam, ρ, hlb, hsp, hcl, hm, X, hX⟩ := hinf (b + 2)
      have st : ∀ g ∈ Gal k, (TT X (dl ρ) g).val 1 0 = 0 := hX
      obtain ⟨χ, d⟩ := characterData_exists_of_inertia_trace (by omega) hfd hsp (wk hm) st (trace_reduction_dual_of_mem_inertia hsp hm)
      obtain ⟨j, hj⟩ := j_ex lam
      obtain ⟨Φ, h⟩ := exists_systemInertialType d hfd hsp hMB hcl j hj
      exact ⟨Φ, l, hl, j, χ, by omega, hsp, h⟩
  obtain ⟨B₁, hB, μ₀, ⟨U₀, hU₀o, hU₀⟩, hp, hunr⟩ := ModularityOverCMFields.M.muChar' k Φ (2 * N₀) B (by omega) (fun u => unitS hΦ u)
  obtain ⟨μ, hμ⟩ := exists_algebraic_character_of_inertial_type N0 hU₀o hU₀ hp hunr fun b => by
    obtain ⟨l, i, j, χ, h1, h2, h3⟩ := hΦ b
    exact ⟨l, i, j, χ, h1, h2, h3.mono hB⟩
  exact ⟨B₁, Φ, μ, hμ⟩
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter EllipticTateModule.ImaginaryQuadraticHeckeChar
open EllipticTateModule (normOfPlaceUnder ez)
open AbelianSurfaceModularity
open scoped NumberField Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.FrobeniusTraceRelation
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {M : Fld} {a : Ideal Zb → M} {B B' : Finset ℕ}
  {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ} {j : Qb →+* Ql l}

lemma zc : Continuous (AbelianSurfaceModularity.zq l) := (continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val

lemma tr_rel {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]} {θ : Gal k →* (Ql l)ˣ} (hj : ∀ x : M, j (x : Qb) = algebraMap ℚ_[l] (Ql l) (lam x))
    (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ) (mb : TotallyRealModularity.LatticeSystemMember k M a B lam ρ) (hc : Continuous θ) (hθ : hecke k θ = lAdicAvatarCharacter j Φ μ) (g : Gal k) :
    AbelianSurfaceModularity.zq l (ρ g).val.trace * (θ g : Ql l) = (θ g : Ql l) ^ 2 + eps l g := by
  have fk : FiniteDimensional ℚ k := inferInstance
  have cT : Continuous fun g : Gal k => AbelianSurfaceModularity.zq l (ρ g).val.trace :=
    zc.comp (continuousOn_iff_continuous_domRestrict.1 mb.cont).matrix_trace
  have cθ : Continuous fun g : Gal k => (θ g : Ql l) := Units.continuous_val.comp hc
  let Z₀ : Set (Gal k) := {g | AbelianSurfaceModularity.zq l (ρ g).val.trace * (θ g : Ql l) = (θ g : Ql l) ^ 2 + eps l g}
  have cl : IsClosed Z₀ := isClosed_eq (cT.mul cθ) ((cθ.pow 2).add ((GaloisComparison.eps_cont l).comp continuous_subtype_val))
  let Bp := (insert l (B ∪ B')).filter Nat.Prime
  have := mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) Bp (fun p hp => (Finset.mem_filter.1 hp).2)
    (Z := (fun g => g⁻¹) ⁻¹' Z₀) (cl.preimage continuous_inv) (fun P hP hB φ hφ => ?_) g⁻¹
  · simpa [Z₀] using this
  have hl : (l : Zb) ∉ P := hB l (Finset.mem_filter.2 ⟨by simp, Fact.out⟩)
  have o1 : Off B P := fun p hp pp => hB p (Finset.mem_filter.2 ⟨by simp [hp], pp⟩)
  have o2 : Off B' P := fun p hp pp => hB p (Finset.mem_filter.2 ⟨by simp [hp], pp⟩)
  have R := frob_root h hc hθ hP o2 hl φ hφ
  have t := (mb.frob P hP o1 hl).2 φ hφ
  have e : AbelianSurfaceModularity.zq l (ρ φ).val.trace = j (a P : Qb) := by
    rw [hj, ← t]; rfl
  have e2 := AbelianSurfaceModularity.PieceOddness.ep l fk hP hl hφ
  have m : (φ⁻¹)⁻¹ ∈ Z₀ := by
    rw [inv_inv]
    show AbelianSurfaceModularity.zq l (ρ φ).val.trace * (θ φ : Ql l) = (θ φ : Ql l) ^ 2 + eps l φ
    rw [e, e2]
    linear_combination -R
  exact m

def eU (l : ℕ) [Fact l.Prime] : G →* (Ql l)ˣ := (Units.map (AbelianSurfaceModularity.zq l).toMonoidHom).comp (.mk' (ez l) EllipticTateModule.ComplexConjugationCMFields.padicCyclotomic_mul₂)
lemma cyclotomicUnit_val (g : G) : (eU l g : Ql l) = eps l g := rfl
def th2 (θ : Gal k →* (Ql l)ˣ) : Gal k →* (Ql l)ˣ := (eU l).comp (Gal k).subtype / θ
lemma ext_hom' (θ : Gal k →* (Ql l)ˣ) : IsHom (Gal k) (ext1 θ) := fun a ha b hb => by
  rw [ext1_mem _ ha, ext1_mem _ hb, ext1_mem _ (mul_mem ha hb), ← map_mul]; rfl
lemma ext_cont {θ : Gal k →* (Ql l)ˣ} (hc : Continuous fun g : Gal k => (θ g : Ql l)) :
    ContinuousOn (fun g => ((ext1 θ g : (Ql l)ˣ) : Ql l)) (Gal k) :=
  continuousOn_iff_continuous_domRestrict.2 (hc.congr fun g => by
    simp only [Set.restrict_apply]
    rw [ext1_mem _ g.2])
end ModularityOverCMFields.FrobeniusTraceRelation

theorem ModularityOverCMFields.S.membersPotentiallyAbelian_holds : ModularityOverCMFields.S.MembersPotentiallyAbelian := by
  intro k M _ a B B' Φ μ l _ lam ρ cm _ h mb
  obtain ⟨_, _⟩ := cm
  open ModularityOverCMFields.FrobeniusTraceRelation in
  obtain ⟨j, hj⟩ := ext_j lam
  open ModularityOverCMFields.FrobeniusTraceRelation in
  obtain ⟨θ, hc, hθ⟩ := gal_of_hecke ClassFieldsTheory.classFieldTheory_of_reciprocity (lAdicAvatarCharacter j Φ μ) (lAdicAvatarCharacter_cont h.opn) (lAdicAvatarCharacter_principal_eq_one h.principalValue) (lAdicAvatarCharacter_inf h.opn)
  have fk : FiniteDimensional ℚ k := inferInstance
  have cθ : Continuous fun g : Gal k => (θ g : Ql l) := Units.continuous_val.comp hc
  have c2 : Continuous fun g : Gal k => (ModularityOverCMFields.FrobeniusTraceRelation.th2 θ g : Ql l) := by
    have : (fun g : Gal k => (ModularityOverCMFields.FrobeniusTraceRelation.th2 θ g : Ql l)) = fun g : Gal k => eps l g * ((θ g)⁻¹ : (Ql l)ˣ) := funext fun g => by
      simp [ModularityOverCMFields.FrobeniusTraceRelation.th2, div_eq_mul_inv, ModularityOverCMFields.FrobeniusTraceRelation.cyclotomicUnit_val]
    rw [this]
    exact ((GaloisComparison.eps_cont l).comp continuous_subtype_val).mul (Units.continuous_val.comp hc.inv)
  refine ⟨k, ![ext1 θ, ext1 (ModularityOverCMFields.FrobeniusTraceRelation.th2 θ)], le_rfl, fk, fun i => ?_, fun g hg => ?_⟩
  · fin_cases i
    · exact ⟨ModularityOverCMFields.FrobeniusTraceRelation.ext_hom' θ, ModularityOverCMFields.FrobeniusTraceRelation.ext_cont cθ⟩
    · exact ⟨ModularityOverCMFields.FrobeniusTraceRelation.ext_hom' _, ModularityOverCMFields.FrobeniusTraceRelation.ext_cont c2⟩
  · have t := ModularityOverCMFields.FrobeniusTraceRelation.tr_rel hj h mb hc hθ ⟨g, hg⟩
    have d := mb.det g hg
    have u : ((θ ⟨g, hg⟩ : (Ql l)ˣ) : Ql l) ≠ 0 := Units.ne_zero _
    have e2 : ((ModularityOverCMFields.FrobeniusTraceRelation.th2 θ ⟨g, hg⟩ : (Ql l)ˣ) : Ql l) * θ ⟨g, hg⟩ = eps l g := by
      simp [ModularityOverCMFields.FrobeniusTraceRelation.th2, div_eq_mul_inv, ModularityOverCMFields.FrobeniusTraceRelation.cyclotomicUnit_val]
    have tr : (up ρ g).val.trace = AbelianSurfaceModularity.zq l (ρ g).val.trace := by
      simp [up, Matrix.trace_fin_two]
    have de : (up ρ g).val.det = eps l g := by
      show ((ρ g).val.map (AbelianSurfaceModularity.zq l)).det = _
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, d]; rfl
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ext1_mem _ hg]
    rw [Matrix.charpoly_fin_two, tr, de]
    have s : AbelianSurfaceModularity.zq l (ρ g).val.trace = (θ ⟨g, hg⟩ : Ql l) + (ModularityOverCMFields.FrobeniusTraceRelation.th2 θ ⟨g, hg⟩ : Ql l) := mul_right_cancel₀ u (by
      rw [t, add_mul, e2]; ring_nf)
    rw [s, ← e2]
    simp only [map_add, map_mul]
    ring
end
end
