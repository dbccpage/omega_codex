import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GeneralLinearCount.ConjugatePlaceMultiplicity
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.ConjugatePlaceMultiplicity
section theta
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {w : AdelicSymplecticBasics.Pl k} {N : ℕ}

abbrev CompletedIntegers (w : AdelicSymplecticBasics.Pl k) : ValuationSubring (AdelicSymplecticBasics.Fv k w) := HeightOneSpectrum.adicCompletionIntegers k w

theorem congruenceSubgroup_eq_principalCongruenceSubgroupGL {m : ℕ} (hm : 0 < m) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m = SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m := by
  apply le_antisymm
  · rw [UnitaryTraceFormula.PrincipalCongruenceSubgroup₆, Subgroup.closure_le]
    rintro g ⟨-, hg⟩
    exact (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm).2 hg
  · intro g hg
    exact Subgroup.subset_closure ⟨SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hg, (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm).1 hg⟩

def toO (x : AdelicSymplecticBasics.Fv k w) : CompletedIntegers w := if h : x ∈ CompletedIntegers w then ⟨x, h⟩ else 0

theorem toIntegers_coe (x : CompletedIntegers w) : toO (x : AdelicSymplecticBasics.Fv k w) = x := by
  simp [toO]

theorem coe_toIntegers_of_norm_le_one {x : AdelicSymplecticBasics.Fv k w} (h : ‖x‖ ≤ 1) : ((toO x : CompletedIntegers w) : AdelicSymplecticBasics.Fv k w) = x := by
  simp [toO, (SymplecticTransfer.mem_int_iff x).2 h]

theorem norm_coe_le (x : CompletedIntegers w) : ‖(x : AdelicSymplecticBasics.Fv k w)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 x.2

def xOf (ϖ : AdelicSymplecticBasics.Fv k w) (m : ℕ) (g : AutomorphicComparison.GLv (Fin N) w) : Matrix (Fin N) (Fin N) (CompletedIntegers w) :=
  fun i j => toO ((ϖ ^ m)⁻¹ * (g.val - 1) i j)

theorem xOf_eq {ϖ : AdelicSymplecticBasics.Fv k w} (hϖ : ϖ ≠ 0) {m : ℕ} {g : AutomorphicComparison.GLv (Fin N) w} {X : Matrix (Fin N) (Fin N) (CompletedIntegers w)}
    (hg : g.val = 1 + (ϖ ^ m) • X.map (fun y => (y : AdelicSymplecticBasics.Fv k w))) : xOf ϖ m g = X := by
  ext i j
  simp only [xOf, hg, add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hϖ), one_mul, toIntegers_coe]

theorem norm_pi {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (h : RamanujanSelberg.Unif w ϖ) : ‖(ϖ : AdelicSymplecticBasics.Fv k w)‖ = (SymplecticTransfer.qv w)⁻¹ := by
  rw [SymplecticTransfer.norm_of_val w h, zpow_neg_one]

theorem mem_principalCongruenceSubgroup_iff {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ} (hm : 0 < m) (g : AutomorphicComparison.GLv (Fin N) w) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ ∃ X : Matrix (Fin N) (Fin N) (CompletedIntegers w), g.val = 1 + ((ϖ : AdelicSymplecticBasics.Fv k w) ^ m) • X.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) := by
  have hn := norm_pi hϖ
  have h0 : (ϖ : AdelicSymplecticBasics.Fv k w) ^ m ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have hq : 0 < (SymplecticTransfer.qv w)⁻¹ ^ m := pow_pos (SymplecticTransfer.inv_residueCard_pos₂ w) m
  rw [congruenceSubgroup_eq_principalCongruenceSubgroupGL hm, SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm]
  constructor
  · intro hc
    refine ⟨xOf (ϖ : AdelicSymplecticBasics.Fv k w) m g, ?_⟩
    ext i j
    have hle : ‖((ϖ : AdelicSymplecticBasics.Fv k w) ^ m)⁻¹ * (g.val - 1) i j‖ ≤ 1 := by
      rw [norm_mul, norm_inv, norm_pow, hn, inv_mul_le_iff₀ hq, mul_one]
      exact hc i j
    simp only [xOf, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, coe_toIntegers_of_norm_le_one hle]
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    simp
  · rintro ⟨X, hX⟩ i j
    rw [hX, add_sub_cancel_left, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul, norm_pow, hn]
    exact mul_le_of_le_one_right hq.le (norm_coe_le _)

theorem norm_pi_le {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (h : RamanujanSelberg.Unif w ϖ) : ‖(ϖ : AdelicSymplecticBasics.Fv k w)‖ ≤ 1 := by
  rw [norm_pi h]; exact (SymplecticTransfer.inv_residueCard_lt_one₂ w).le

theorem res_pi {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (h : RamanujanSelberg.Unif w ϖ) :
    IsLocalRing.residue (CompletedIntegers w) (toO (ϖ : AdelicSymplecticBasics.Fv k w)) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨u, hu⟩ := hu.exists_right_inv
  have e := congrArg (fun z : CompletedIntegers w => ‖(z : AdelicSymplecticBasics.Fv k w)‖) hu
  simp only [MulMemClass.coe_mul, norm_mul, coe_toIntegers_of_norm_le_one (norm_pi_le h), OneMemClass.coe_one, norm_one] at e
  have h1 := norm_coe_le u
  rw [norm_pi h] at e
  have h2 := SymplecticTransfer.one_lt_residueCard₇ w
  have h3 : (SymplecticTransfer.qv w)⁻¹ * ‖(u : AdelicSymplecticBasics.Fv k w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := mul_le_of_le_one_right (SymplecticTransfer.inv_residueCard_pos₂ w).le h1
  linarith [SymplecticTransfer.inv_residueCard_lt_one₂ w]

def theta (ϖ : (AdelicSymplecticBasics.Fv k w)ˣ) (m : ℕ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ)
    (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w))) (g : AutomorphicComparison.GLv (Fin N) w) : ℂ :=
  ψ₀ (Matrix.trace (β * (xOf (ϖ : AdelicSymplecticBasics.Fv k w) m g).map (IsLocalRing.residue (CompletedIntegers w))))

theorem theta_eq {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} {m : ℕ} (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ)
    (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w))) {g : AutomorphicComparison.GLv (Fin N) w} {X : Matrix (Fin N) (Fin N) (CompletedIntegers w)}
    (hg : g.val = 1 + ((ϖ : AdelicSymplecticBasics.Fv k w) ^ m) • X.map (fun y => (y : AdelicSymplecticBasics.Fv k w))) :
    theta ϖ m ψ₀ β g = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue (CompletedIntegers w)))) := by
  rw [theta, xOf_eq ϖ.ne_zero hg]

theorem one_add_smul_mul {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (c : R)
    (A B : Matrix n n R) : (1 + c • A) * (1 + c • B) = 1 + c • (A + B + c • (A * B)) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, smul_add, smul_add, smul_smul]
  abel

theorem theta_mul {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ} (hm : 0 < m)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ) (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)))
    {g h : AutomorphicComparison.GLv (Fin N) w} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) (hh : h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) :
    theta ϖ m ψ₀ β (g * h) = theta ϖ m ψ₀ β g * theta ϖ m ψ₀ β h := by
  obtain ⟨X, hX⟩ := (mem_principalCongruenceSubgroup_iff hϖ hm g).1 hg
  obtain ⟨Y, hY⟩ := (mem_principalCongruenceSubgroup_iff hϖ hm h).1 hh
  have hc : ((toO (ϖ : AdelicSymplecticBasics.Fv k w) ^ m : CompletedIntegers w) : AdelicSymplecticBasics.Fv k w) = (ϖ : AdelicSymplecticBasics.Fv k w) ^ m := by
    rw [SubmonoidClass.coe_pow, coe_toIntegers_of_norm_le_one (norm_pi_le hϖ)]
  let f : CompletedIntegers w →+* AdelicSymplecticBasics.Fv k w := (CompletedIntegers w).subtype
  let Z : Matrix (Fin N) (Fin N) (CompletedIntegers w) := X + Y + (toO (ϖ : AdelicSymplecticBasics.Fv k w) ^ m) • (X * Y)
  have e1 : Z.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) = X.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) +
      Y.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) +
      ((ϖ : AdelicSymplecticBasics.Fv k w) ^ m) • (X.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) * Y.map (fun y => (y : AdelicSymplecticBasics.Fv k w))) := by
    ext i j
    simp only [Z, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [AddMemClass.coe_add, AddMemClass.coe_add, MulMemClass.coe_mul, hc, AddSubmonoidClass.coe_finsetSum]
    simp only [MulMemClass.coe_mul]
  have hZ : (g * h).val = 1 + ((ϖ : AdelicSymplecticBasics.Fv k w) ^ m) • Z.map (fun y => (y : AdelicSymplecticBasics.Fv k w)) := by
    rw [Units.val_mul, hX, hY, e1, one_add_smul_mul]
  rw [theta_eq ψ₀ β hZ, theta_eq ψ₀ β hX, theta_eq ψ₀ β hY, ← AddChar.map_add_eq_mul, ← Matrix.trace_add,
    ← Matrix.mul_add]
  have e2 : Z.map (IsLocalRing.residue (CompletedIntegers w)) = X.map (IsLocalRing.residue (CompletedIntegers w)) + Y.map (IsLocalRing.residue (CompletedIntegers w)) := by
    ext i j
    simp only [Z, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_pow,
      res_pi hϖ, zero_pow hm.ne', zero_mul, add_zero]
  rw [e2]

theorem theta_one {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {m : ℕ}
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ) (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)))
    {g : AutomorphicComparison.GLv (Fin N) w} (hg : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m + 1)) : theta ϖ m ψ₀ β g = 1 := by
  obtain ⟨Z, hZ⟩ := (mem_principalCongruenceSubgroup_iff hϖ (Nat.succ_pos m) g).1 hg
  have h2 : g.val = 1 + ((ϖ : AdelicSymplecticBasics.Fv k w) ^ m) •
      (toO (ϖ : AdelicSymplecticBasics.Fv k w) • Z).map (fun y => (y : AdelicSymplecticBasics.Fv k w)) := by
    rw [hZ]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, MulMemClass.coe_mul, coe_toIntegers_of_norm_le_one (norm_pi_le hϖ),
      pow_succ, mul_assoc]
  rw [theta_eq ψ₀ β h2]
  have : (toO (ϖ : AdelicSymplecticBasics.Fv k w) • Z).map (IsLocalRing.residue (CompletedIntegers w)) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, res_pi hϖ, zero_mul, Matrix.zero_apply]
  rw [this, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one]

theorem mult_eq {ϖ : (AdelicSymplecticBasics.Fv k w)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {e : ℕ} (he : 2 ≤ e)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w)) ℂ) (β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf w))) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) :
    ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β σ = ArtinGalois.UnitaryFormCount.mlt (e - 1) (theta ϖ (e - 1) ψ₀ β) (ArtinGalois.GL.localGeneralLinearRep σ) := by
  have hs : {a : σ.V | ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a} = {y : (ArtinGalois.GL.localGeneralLinearRep σ).Y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1),
      (ArtinGalois.GL.localGeneralLinearRep σ).π g y = theta ϖ (e - 1) ψ₀ β g • y} := by
    ext a
    simp only [Set.mem_ofPred_eq, ArtinGalois.EllipticPrimeRank.IsoVec]
    constructor
    · intro h g hg
      obtain ⟨X, hX⟩ := (mem_principalCongruenceSubgroup_iff hϖ (by omega) g).1 hg
      rw [theta_eq ψ₀ β hX]
      exact h X g hX
    · intro h X g hg
      have hm : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1) := (mem_principalCongruenceSubgroup_iff hϖ (by omega) g).2 ⟨X, hg⟩
      rw [← theta_eq ψ₀ β hg]
      exact h g hm
  unfold ArtinGalois.EllipticPrimeRank.mult ArtinGalois.UnitaryFormCount.mlt
  rw [hs]
  rfl

theorem layer {R : Finset (AdelicSymplecticBasics.Fv k w)} (hR1 : ∀ r ∈ R, ‖r‖ ≤ 1)
    (hR2 : ∀ r ∈ R, ∀ r' ∈ R, ‖r - r'‖ < 1 → r = r') {m : ℕ} (hm : 0 < m) :
    R.card ^ (N * N) ≤ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m + 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m) := by
  rw [congruenceSubgroup_eq_principalCongruenceSubgroupGL hm, congruenceSubgroup_eq_principalCongruenceSubgroupGL (Nat.succ_pos m)]
  have hHK : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m + 1) ≤ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m := SymplecticTransfer.principalCongruenceSubgroupGL_anti (Nat.le_succ m)
  have hK : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m
  have hne : (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m + 1)).relIndex (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m) ≠ 0 := by
    have h1 := Subgroup.relIndex_mul_relIndex _ _ _ hHK hK
    have h2 : (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m + 1)).relIndex (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ≠ 0 :=
      (SymplecticTransfer.PrincipalCongruenceSubgroupGL_finIdx (v := w) (ι := Fin N) (m + 1)).index_ne_zero
    intro h
    rw [h, zero_mul] at h1
    exact h2 h1.symm
  have : ((SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m + 1)).subgroupOf (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m)).FiniteIndex := ⟨hne⟩
  have hq := SymplecticTransfer.inv_residueCard_pos₂ w
  have hu : ‖((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w) ^ m‖ = (SymplecticTransfer.qv w)⁻¹ ^ m := by
    rw [norm_pow, SymplecticTransfer.norm_unif]
  let M : (Fin N → Fin N → R) → Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv k w) :=
    fun X => 1 + (((SymplecticTransfer.unif w : (AdelicSymplecticBasics.Fv k w)ˣ) : AdelicSymplecticBasics.Fv k w) ^ m) • Matrix.of (fun i j => ((X i j : R) : AdelicSymplecticBasics.Fv k w))
  have hM : ∀ X, SymplecticTransfer.Cong w m (M X) := fun X i j => by
    simp only [M, add_sub_cancel_left, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, norm_mul, hu]
    exact mul_le_of_le_one_right (pow_pos hq m).le (hR1 _ (X i j).2)
  choose g hgK hgv using fun X => SymplecticTransfer.Cong.exists_gl hm (hM X)
  let f : (Fin N → Fin N → R) → (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) (m + 1)).subgroupOf (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin N) m) :=
    fun X => QuotientGroup.mk ⟨g X, hgK X⟩
  have hf : Function.Injective f := by
    intro X Y h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
    have hc := (SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos (Nat.succ_pos m)).1 (by simpa using h)
    have hI : SymplecticTransfer.IsIntegralMatrix₃ w (g X).val := ((hM X).integralMatrix_of_congruent : _) |> fun h' => by rw [← hgv X] at h'; exact h'
    funext i j
    apply Subtype.ext
    refine (hR2 _ (Y i j).2 _ (X i j).2 ?_).symm
    have e1 : (g Y).val - (g X).val = (g X).val * (((g X)⁻¹ * g Y).val - 1) := by
      rw [mul_sub, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
    have e2 := congrFun (congrFun e1 i) j
    rw [hgv X, hgv Y] at e2
    simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      add_sub_add_left_eq_sub] at e2
    have b := SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one (pow_pos hq (m + 1)).le (fun a b => (hgv X).symm ▸ hI a b) hc i j
    rw [← e2, ← mul_sub, norm_mul, hu, one_mul, pow_succ] at b
    have := le_of_mul_le_mul_left b (pow_pos hq m)
    exact this.trans_lt (SymplecticTransfer.inv_residueCard_lt_one₂ w)
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    ← pow_mul] at this
  rw [Subgroup.relIndex, Subgroup.index_eq_card]
  exact this

theorem index_bound (N e : ℕ) (he : 2 ≤ e) :
    SymplecticTransfer.qv w ^ (N ^ 2 * (e - 2)) ≤ ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) : ℝ) := by
  obtain ⟨R, hRc, hR1, hR2, -⟩ := SymplecticTransfer.exists_reps w
  have key : ∀ j : ℕ, R.card ^ (N * N * j) ≤ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (1 + j)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) := by
    intro j
    induction j with
    | zero => simp [Subgroup.relIndex_self]
    | succ j ih =>
      have hle : ∀ a b : ℕ, 0 < a → a ≤ b → UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a := fun a b ha hab => by
        rw [congruenceSubgroup_eq_principalCongruenceSubgroupGL ha, congruenceSubgroup_eq_principalCongruenceSubgroupGL (lt_of_lt_of_le ha hab)]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti hab
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, ← Subgroup.relIndex_mul_relIndex _ _ _
        (hle (1 + j) (1 + j + 1) (by omega) (by omega)) (hle 1 (1 + j) one_pos (by omega)),
        mul_add, mul_one, pow_add, mul_comm (R.card ^ (N * N * j))]
      exact Nat.mul_le_mul (layer hR1 hR2 (by omega)) ih
  have h := key (e - 2)
  rw [show 1 + (e - 2) = e - 1 by omega] at h
  have h' : ((R.card ^ (N * N * (e - 2)) : ℕ) : ℝ) ≤ ((UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (e - 1)).relIndex (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N 1) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_pow, hRc, ← sq] at h'
  exact h'

end theta
end ArtinGaloisProofs.ConjugatePlaceMultiplicity
