import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.Nonvanishing
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open WhittakerUnfolding B2 ConverseTheoremTwists HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
def uX (π : Kˣ) (ξ : Fin (k + 1) → Lo.κ x.1) : Matrix (Fin (k + 1)) (Fin (k + 1)) K := of fun a b => if b = Fin.last k then FunctionFieldLFunctionRoots.resLift x (ξ a) / π else 0
theorem lift_mem (a : Lo.κ x.1) : FunctionFieldLFunctionRoots.resLift x a ∈ x.1 := Subtype.property _
theorem red_res (a : Lo.κ x.1) : red x (FunctionFieldLFunctionRoots.resLift x a) = a := (red_coe _).trans (IsLocalRing.residue_surjective a).choose_spec
theorem red_iff {π : Kˣ} (hu : WhittakerUnfolding.IsUniformizerOfValuationSubring x.1 π) {o o' : K} (h : o ∈ x.1) (h' : o' ∈ x.1) : (o + o') / π ∈ x.1 ↔ red x o + red x o' = 0 := by
  rw [red_coe ⟨o, h⟩, red_coe ⟨o', h'⟩, ← map_add, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact hu _
theorem psb_red_eq_ps_div (E : GodementJacquetCoefficient.IsTwistedFormulaFrame F) (h0 : K0F F x = 0) {o : K} (h : o ∈ x.1) : residueAdditiveCharacter F x (red x o) = ps F.om F.ψ x (o / F.pi x) := by
  have : (FunctionFieldLFunctionRoots.resLift x (red x o) + -o) / F.pi x ∈ x.1 := (red_iff (E.un x) (lift_mem _) (neg_mem h)).2 (by
    rw [red_res, red_coe ⟨o, h⟩, show red x (-o) = _ from red_coe (-⟨o, h⟩), map_neg, add_neg_cancel])
  have e := E.ps_one (V := x) (by rw [h0]; exact dv0.2 this)
  rw [← one_mul (ps _ _ _ _), ← e, ← ps_add, ← add_div, neg_add_cancel_right]; rfl
theorem value_eq_ite_integral_character (E : GodementJacquetCoefficient.IsTwistedFormulaFrame F) (h0 : K0F F x = 0) (ξ : Fin (k + 1) → Lo.κ x.1) (c : GL (Fin (k + 1)) K) : LocalLatticeCosetCharacter F.om F.ψ F.pi x 0 0 (uX (F.pi x) ξ) c.val =
    if Lo.Int x.1 c then residueAdditiveCharacter F x ((((1 : ℤˣ) : ℤ) : Lo.κ x.1) * (vecMul (Pi.single (Fin.last k) 1) (c.val.map (red x)) ⬝ᵥ ξ)) else 0 := by
  refine if_ctx_congr (forall₂_congr fun a b => by simpa using dv0) (fun h => ?_) fun _ => rfl
  obtain ⟨a, b⟩ := red_vecMul (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i)) c.valᵀ (fun _ => lift_mem _) fun a b => h b a
  have b' := congrFun b (Fin.last k)
  have : (((1 : ℤˣ) : ℤ) : Lo.κ x.1) * (vecMul (Pi.single (Fin.last k) 1) (c.val.map (red x)) ⬝ᵥ ξ) = red x (vecMul (fun i => FunctionFieldLFunctionRoots.resLift x (ξ i)) c.valᵀ (Fin.last k)) := by
    refine Eq.trans ?_ b'.symm
    rw [single_one_vecMul]
    simp [vecMul, dotProduct, red_res, mul_comm]
  rw [this, psb_red_eq_ps_div E h0 (a _)]
  congr 1
  simp [trace, mul_apply, uX, vecMul, dotProduct, Finset.sum_div, mul_comm, ← mul_div_assoc]
theorem value_inv_eq_ite_integral_indicator (E : GodementJacquetCoefficient.IsTwistedFormulaFrame F) (ξ : Fin (k + 1) → Lo.κ x.1) (c : GL (Fin (k + 1)) K) :
    LocalLatticeCosetCharacter F.om F.ψ F.pi x (-uX (F.pi x) ξ) 0 0 (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1) * c)⁻¹.val =
      if Lo.Int x.1 c⁻¹ ∧ ξ = -mulVec (c⁻¹.val.map (red x)) (Pi.single (Fin.last k) 1) then 1 else 0 := by
  refine if_congr ?_ (by simp [ps_zero]) rfl
  have e : ∀ a b, ((Lo.pw (F.pi x) (Pi.single (Fin.last k) 1) * c)⁻¹.val - -uX (F.pi x) ξ) a b =
      if b = Fin.last k then (c⁻¹.val a b + FunctionFieldLFunctionRoots.resLift x (ξ a)) / F.pi x else c⁻¹.val a b := fun a b => by
    rw [_root_.mul_inv_rev, pw_inv_eq_pw_neg, Units.val_mul, uniformizerDiagonal_val₃, sub_neg_eq_add, Matrix.add_apply, mul_diagonal, uX, of_apply]
    split_ifs with h
    · subst h; simp [add_mul, div_eq_mul_inv]
    · simp [h]
  simp only [e, Pi.zero_apply, neg_zero, dv0, mulVec_single_one]
  constructor
  · intro h
    have i : Lo.Int x.1 c⁻¹ := fun a b => by
      have := h a b
      split_ifs at this
      · have := sub_mem (mul_mem this (((E.un x).zpow 1).2 zero_le_one)) (lift_mem (ξ a))
        rwa [zpow_one, div_mul_cancel₀ _ (F.pi x).ne_zero, add_sub_cancel_right] at this
      · exact this
    refine ⟨i, funext fun a => ?_⟩
    have := h a (Fin.last k)
    rw [if_pos rfl, red_iff (E.un x) (i _ _) (lift_mem _), red_res] at this
    exact eq_neg_of_add_eq_zero_right this
  · rintro ⟨i, rfl⟩ a b
    split_ifs with h
    · subst h; rw [red_iff (E.un x) (i _ _) (lift_mem _), red_res]; exact add_neg_cancel _
    · exact i a b
theorem split_x (h : Fam ka K k) : h = oneOnPlaces {x} h * Pi.mulSingle x (h x) := funext fun V => by
  by_cases e : V = x
  · subst e; simp [oneOnPlaces]
  · simp [oneOnPlaces, e]
theorem fo_invariant_away_from_place {sq A v} {φ : Fam ka K k → Om} (hφ : IsEigenformOrZero sq {v, x} A φ) {g h : Fam ka K k} (a : IsAdelicFamily g) (b : ∀ V, h V ∈ Kx k V) (c : h v = 1) : φ (g * oneOnPlaces {x} h) = φ g :=
  hφ.kk a (fun V => by unfold oneOnPlaces; split_ifs; exacts [one_mem _, b V]) fun V e => by
    unfold oneOnPlaces; split_ifs with d
    · rfl
    · obtain rfl : V = v := by simpa [show V ≠ x by simpa using d] using e
      exact c
theorem fs_apply {s : ℕ → Om} (hs : {n | s n ≠ 0}.Finite) (u : ℕ → ResidueVectorForm Om x k) (g y) : (∑ᶠ n, s n • u n) g y = ∑ᶠ n, s n * u n g y :=
  map_conv (⟨⟨fun f => f g y, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : ResidueVectorForm Om x k →ₗ[Om] Om) s hs u
theorem finsum_smul_eq_of_last_basis_vector {s s' : ℕ → Om} (hs : {n | s n ≠ 0}.Finite) (hs' : {n | s' n ≠ 0}.Finite) {u u' : ℕ → ResidueVectorForm Om x k} (h : ∀ n, LYp x (u n)) (h' : ∀ n, LYp x (u' n))
    (e : ∀ g, ∑ᶠ n, s n * u n g (Pi.single (Fin.last k) 1) = ∑ᶠ n, s' n * u' n g (Pi.single (Fin.last k) 1)) : ∑ᶠ n, s n • u n = ∑ᶠ n, s' n • u' n := by
  funext g y
  rw [fs_apply hs, fs_apply hs']
  by_cases a : y = 0
  · simp [a, (h _).1, (h' _).1]
  · obtain ⟨w, rfl⟩ := row_tr y a (Fin.last k)
    simp only [vecMul_reduction_eq_translate_of_lYp (h _), vecMul_reduction_eq_translate_of_lYp (h' _), e]
theorem power_identity_of_local_facts (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) : WhittakerTranslatePremises := by
  obtain ⟨-, -, -, -, g0, g1, -, -, -, dv, fs, fo, wu, -, -, -, sw, ln, -, tw, -, -, -, -, -, -, -, cj, e1, e2, ue, th, r0, r3, -⟩ := kf
  obtain ⟨iw, zm, pi, -, -, ch, -, -, -, se, -⟩ := kl
  exact ⟨g0, g1, dv, fs, fo, wu, sw, ln, tw, cj, e1, e2, ue, th, r0, r3, iw, zm, pi, ch, se⟩
theorem residueVectorTransform_single_last (E : GodementJacquetCoefficient.IsTwistedFormulaFrame F) {f : ResidueVectorForm Om x k} (h : LYm x f) (g) :
    ResidueVectorTransform F x f g (Pi.single (Fin.last k) 1) = f (g * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1) := by
  obtain ⟨-, ψ', hF, -⟩ := E.loc x
  have ex := ((E.kl.2.2.2.2.2.1 K x.1 _ Om ψ' k hF).1 _ ((forall_ym_lc_iff_lYm f).2 h g)).exists
  rw [ResidueVectorTransform, dif_pos ex, ex.choose_spec.2.2, one_mul, lc]
theorem pw1 {s c₀ : Om} (hs : s ≠ 0) (k a e : ℤ) : c₀ * (s ^ 2) ^ ((k + 1) * e) * s ^ (k * (a - e)) = s ^ (k * e) * (c₀ * s ^ ((k + 2) * a) * (s ^ 2)⁻¹ ^ (a - e)) := by
  rw [_root_.inv_zpow', ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_assoc, mul_assoc c₀, mul_left_comm _ c₀, ← zpow_add₀ hs, ← zpow_add₀ hs, ← zpow_add₀ hs]
  congr 2; push_cast; ring
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
