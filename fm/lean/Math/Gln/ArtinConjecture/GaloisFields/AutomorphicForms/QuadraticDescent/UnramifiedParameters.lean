import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaLift
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.UnramifiedCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open LocalCorrespondence (WD)
open ArtinGaloisProofs.DegreeOneTowerBaseChange (rho_one inv_top im_deg0)

variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem unr_of_res (e : LocalCorrespondence.Ext x y) (hlift : ∀ w : x.W, LocalCorrespondence.LF.deg w = 0 → ∃ w' : y.W, LocalCorrespondence.LF.deg w' = 0 ∧ e.Im w' w)
    {V : WD x n} {U : WD y n} (hr : WD.IsRes e V U) (hU : U.Unr) : V.Unr := by
  obtain ⟨X, hN, hρ⟩ := hr
  refine ⟨?_, inv_top fun w hw => ?_⟩
  · rw [hU.1, zero_mul] at hN
    exact X.isUnit.mul_right_eq_zero.1 hN.symm
  · obtain ⟨w', hw', hi⟩ := hlift w hw
    have h1 := hρ w' w hi
    rw [rho_one hU.2 hw', one_mul] at h1
    exact X.isUnit.mul_eq_left.1 h1.symm

theorem deg_lin (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) {Φ : y.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {w0 : x.W} (hi0 : e.Im Φ w0)
    (w' : y.W) (w : x.W) (hi : e.Im w' w) : LocalCorrespondence.LF.deg w = -LocalCorrespondence.LF.deg w' * LocalCorrespondence.LF.deg w0 := by
  have hmul : ∀ a b c d, e.Im a b → e.Im c d → e.Im (a * c) (b * d) := fun a b c d h1 h2 z => by
    show e.b (b.1.1 (d.1.1 z)) = a.1.1 (c.1.1 (e.b z))
    rw [h1, h2]
  have hinv : ∀ a b, e.Im a b → e.Im a⁻¹ b⁻¹ := fun a b h1 z => by
    show e.b (b.1.1.symm z) = a.1.1.symm (e.b z)
    rw [eq_comm, AlgEquiv.symm_apply_eq, ← h1, AlgEquiv.apply_symm_apply]
  have hone : e.Im 1 1 := fun z => rfl
  have hnat : ∀ k : ℕ, e.Im (Φ ^ k) (w0 ^ k) := fun k => by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ _ ih hi0
  have hint : ∀ k : ℤ, e.Im (Φ ^ k) (w0 ^ k) := fun k => by
    rcases k with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat k
    · rw [zpow_negSucc, zpow_negSucc]; exact hinv _ _ (hnat _)
  have hdz : ∀ {z : LocalCorrespondence.LF} (a : z.W) (k : ℤ), LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := fun {z} a k => by
    show Multiplicative.toAdd ((a.1.2) ^ k) = k * LocalCorrespondence.LF.deg a
    rw [toAdd_zpow, smul_eq_mul]
    rfl
  have hdm : ∀ {z : LocalCorrespondence.LF} (a b : z.W), LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := fun {z} _ _ => rfl
  have h0 := im_deg0 hL e (hmul _ _ _ _ hi (hint (LocalCorrespondence.LF.deg w'))) (by rw [hdm, hdz, hΦ]; ring)
  rw [hdm, hdz] at h0
  linarith

theorem deg_ne (e : LocalCorrespondence.Ext x y) {k : ℕ} (hq : y.q = x.q ^ k) (hk : 0 < k) {Φ : y.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    {w0 : x.W} (hi : e.Im Φ w0) : LocalCorrespondence.LF.deg w0 ≠ 0 := by
  intro h0
  have h1 : 1 < y.q := NumberField.HeightOneSpectrum.one_lt_absNorm y.v
  have hN : 0 < y.q ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero h1)
  haveI : CharZero y.Kb := charZero_of_injective_algebraMap (algebraMap y.K y.Kb).injective
  haveI : NeZero ((y.q ^ 2 - 1 : ℕ) : y.Kb) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot y.Kb (y.q ^ 2 - 1)
  have hz : ζ ^ y.q ^ 2 = ζ := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_pow 2 y.q (by omega)), pow_succ, hζ.pow_eq_one, one_mul]
  have hz' : e.b.symm ζ ^ x.q ^ (k * 2) = e.b.symm ζ := by rw [← map_pow, pow_mul, ← hq, hz]
  have hfix : Φ.1.1 ζ = ζ := by
    have := hi (e.b.symm ζ)
    rw [(AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self w0 (Nat.mul_pos hk two_pos) hz').1 h0, e.b.apply_symm_apply] at this
    exact this.symm
  have hmv := (AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self Φ two_pos hz).2 hΦ
  rw [map_pow, hfix] at hmv
  have h2 : ζ ^ (y.q - 1) = 1 := by
    have hne : ζ ≠ 0 := hζ.ne_zero hN.ne'
    apply mul_right_cancel₀ hne
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel h1.le, hmv]
  have h3 := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ h2)
  have : y.q < y.q ^ 2 := by nlinarith
  omega

theorem deg_open : IsOpen {w : x.W | LocalCorrespondence.LF.deg w = 0} :=
  (isOpen_discrete {d : Multiplicative ℤ | d.toAdd = 0}).preimage (continuous_snd.comp continuous_subtype_val)

def uW (z : ℂˣ) : WD x 1 where
  ρ := { toFun := fun w => (BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)
         map_one' := by simp
         map_mul' := fun a b => by simp [map_mul, smul_smul, mul_comm] }
  N := 0
  smooth := by
    have hd : ∀ a b : x.W, LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := fun _ _ => rfl
    refine isOpen_iff_forall_mem_open.2 fun w hw => ⟨{u | LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w}, fun u hu => ?_,
      (isOpen_discrete {d : Multiplicative ℤ | d.toAdd = LocalCorrespondence.LF.deg w}).preimage
        (continuous_snd.comp continuous_subtype_val), rfl⟩
    show ((z ^ (-LocalCorrespondence.LF.deg u) : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat 1) = 1
    rw [show LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w from hu]
    exact hw
  nil := IsNilpotent.zero
  rel := fun _ => by simp
  ss := fun w => by
    show Module.End.IsSemisimple (Matrix.mulVecLin ((BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)))
    rw [show Matrix.mulVecLin ((BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)) =
      (BaseChangeFibres.unramifiedCharacter z w : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] Fin 1 → ℂ) from by
        ext a i; simp]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X - Polynomial.C (BaseChangeFibres.unramifiedCharacter z w : ℂ)) (Polynomial.irreducible_X_sub_C _).squarefree ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact sub_self _

theorem uW_unramified (z : ℂˣ) : (uW z : WD x 1).Unr :=
  ⟨rfl, inv_top fun w hw => by
    show (BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1) = 1
    rw [BaseChangeFibres.unramifiedCharacter_zero z w hw, Units.val_one, one_smul]⟩

theorem char_ext (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) {k : ℕ} (hq : y.q = x.q ^ k) (hk : 0 < k) (z : ℂˣ) :
    ∃ χ : WD x 1, WD.IsRes e χ (uW z) := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 y).2.2
  obtain ⟨w0, hi0, -⟩ := hL.2.1.2.1 x y e Φ
  set c := LocalCorrespondence.LF.deg w0 with hc
  have hc0 : c ≠ 0 := deg_ne e hq hk hΦ hi0
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((z : ℂˣ) : ℂ) (Int.natAbs_pos.2 hc0)
  have hr0 : r ≠ 0 := fun h => z.ne_zero (by rw [← hr, h, zero_pow (Int.natAbs_ne_zero.2 hc0)])
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, s ^ (-c) = z := by
    have hu : Units.mk0 r hr0 ^ c.natAbs = z := Units.ext (by simpa using hr)
    rcases Int.natAbs_eq c with h | h
    · exact ⟨(Units.mk0 r hr0)⁻¹, by rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv, hu]⟩
    · exact ⟨Units.mk0 r hr0, by rw [h, neg_neg, zpow_natCast, hu]⟩
  refine ⟨uW s, 1, by simp [uW], fun w' w hi => ?_⟩
  rw [Units.val_one, mul_one, one_mul]
  show ((z ^ (-LocalCorrespondence.LF.deg w') : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat 1) = ((s ^ (-LocalCorrespondence.LF.deg w) : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat 1)
  rw [deg_lin hL e hΦ hi0 w' w hi, ← hs, ← hc, ← zpow_mul]
  congr 3
  ring

theorem sum_of_unr (hL : LocalCorrespondence.LLC) (V : WD x n) (hV : V.Unr) : ∃ z : Fin n → ℂˣ, WD.IsSum (fun i => uW (z i)) 0 V := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  set f := (V.ρ Φ).mulVecLin with hf
  have hint : DirectSum.IsInternal fun μ : ℂ => Module.End.eigenspace f μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Module.End.eigenspaces_iSupIndep f)
      (V.ss Φ).iSup_eigenspace_eq_top
  let B0 := hint.collectedBasis fun μ => Module.finBasis ℂ (Module.End.eigenspace f μ)
  haveI := FiniteDimensional.fintypeBasisIndex B0
  have hcard : Fintype.card (Σ μ : ℂ, Fin (Module.finrank ℂ (Module.End.eigenspace f μ))) = n := by
    rw [← Module.finrank_eq_card_basis B0, Module.finrank_fin_fun]
  let E := Fintype.equivFinOfCardEq hcard
  let B := B0.reindex E
  have hB : ∀ i, V.ρ Φ *ᵥ B i = (E.symm i).1 • B i := fun i => by
    show f (B i) = _
    rw [Module.Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem _ _)
  have hne : ∀ i, (E.symm i).1 ≠ 0 := fun i h => B.ne_zero i (by
    have := hB i
    rw [h, zero_smul] at this
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Group.isUnit Φ).map V.ρ) (this.trans (Matrix.mulVec_zero _).symm))
  refine ⟨fun i => Units.mk0 _ (hne i), by simp, fun i => Matrix.of fun a _ => B i a, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem i ⟨fun _ => 1, funext fun a => ?_⟩
    simp [Matrix.mulVec, dotProduct]
  · simp [uW, hV.1]
  · have hk : V.ρ w *ᵥ B i = ((Units.mk0 _ (hne i) : ℂˣ) ^ (-LocalCorrespondence.LF.deg w) : ℂˣ).val • B i := by
      let T : Subgroup x.W :=
        { carrier := {u | V.ρ u *ᵥ B i = ((BaseChangeFibres.unramifiedCharacter (Units.mk0 _ (hne i)) u : ℂˣ) : ℂ) • B i}
          one_mem' := by simp
          mul_mem' := fun {p q} hp hq => by
            simp only [Set.mem_setOf_eq] at hp hq ⊢
            rw [map_mul, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_smul, hp, smul_smul, map_mul, Units.val_mul,
              mul_comm]
          inv_mem' := fun {p} hp => by
            simp only [Set.mem_setOf_eq] at hp ⊢
            have e : V.ρ p⁻¹ *ᵥ (V.ρ p *ᵥ B i) = B i := by
              rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
            rw [hp, Matrix.mulVec_smul] at e
            rw [map_inv (BaseChangeFibres.unramifiedCharacter (Units.mk0 _ (hne i))) p, Units.val_inv_eq_inv_val,
              eq_inv_smul_iff₀ (Units.ne_zero _)]
            exact e }
      have hΦT : Φ ∈ T := by
        show _ = _
        rw [BaseChangeFibres.unramifiedCharacter_frob _ hΦ]
        exact hB i
      have hd : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by
        show Multiplicative.toAdd ((w.1.2) * (Φ.1.2) ^ LocalCorrespondence.LF.deg w) = 0
        rw [toAdd_mul, toAdd_zpow]
        show LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w • LocalCorrespondence.LF.deg Φ = 0
        rw [hΦ]; simp
      have hT : w * Φ ^ LocalCorrespondence.LF.deg w ∈ T := by
        show _ = _
        rw [rho_one hV.2 hd, BaseChangeFibres.unramifiedCharacter_zero _ _ hd, Matrix.one_mulVec, Units.val_one, one_smul]
      have hwT := T.mul_mem hT (T.inv_mem (T.zpow_mem hΦT (LocalCorrespondence.LF.deg w)))
      rw [mul_inv_cancel_right] at hwT
      exact hwT
    ext a b
    have h1 := congrFun hk a
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    show (V.ρ w *ᵥ B i) a = _
    rw [h1]
    simp only [LocalCorrespondence.LF.nrm, uW, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.of_apply, Pi.zero_apply, mul_zero, Complex.cpow_zero, one_smul, one_mul, smul_eq_mul]
    rfl

theorem unr_of_sum {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (hU : ∀ i, (U i).Unr) : V.Unr := by
  obtain ⟨-, j, hj, hc⟩ := h
  have key : ∀ A : LocalCorrespondence.Mat n, (∀ i, A * j i = 0) → A = 0 := fun A hA => by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [Matrix.zero_mulVec]
    have : (Pi.single a 1 : Fin n → ℂ) ∈ LinearMap.ker A.mulVecLin := by
      have hle : (⨆ i, LinearMap.range (j i).mulVecLin) ≤ LinearMap.ker A.mulVecLin := iSup_le fun i => by
        rintro _ ⟨b, rfl⟩
        simp [Matrix.mulVec_mulVec, hA i]
      exact hle (hj ▸ Submodule.mem_top)
    exact this
  refine ⟨key _ fun i => by rw [(hc i).1, (hU i).1, Matrix.mul_zero], inv_top fun w hw => sub_eq_zero.1 (key _ fun i => ?_)⟩
  rw [Matrix.sub_mul, Matrix.one_mul, (hc i).2 w, rho_one (hU i).2 hw, Matrix.mul_one]
  simp [LocalCorrespondence.LF.nrm, hw]

end ArtinGaloisProofs.QuadraticDescentOffP
end
