import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatFibreRanks
open DworkFibreRepresentation DworkSubstitutionScaling

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem character_labelNat_up_eq_one (w : Qb) : diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (up w) = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  by_cases e : k = 0
  · rw [e, DworkFibreLabels.labelNat_zero, pow_zero]
  · rw [up_ne _ e, map_one, one_pow]

abbrev hH (ξ : Fin (M + 1) → Qb) : Fin (M + 1) → Qb := ξ * up (∏ k, ξ k)⁻¹

theorem w_ne {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : ∏ k, ξ k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ e => by
    have := hξ k
    simp [e] at this

theorem w_pow {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : (∏ k, ξ k) ^ (M + 1) = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => hξ k

theorem hH_mem_diagonalGroup {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : hH ξ ∈ DiagonalProductOneGroup M := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [hH, Pi.mul_apply, mul_pow, hξ k, one_mul]
    exact up_pow (by rw [inv_pow, w_pow hξ, inv_one]) k
  · simp only [hH, Pi.mul_apply, Finset.prod_mul_distrib, prod_up]
    exact mul_inv_cancel₀ (w_ne hξ)

theorem substitution_eq_diagonal_comp_scaling {c : Qb} {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) :
    sm (iq hM n u c 0) ξ 1 = (fA hM n u c 0).h (hH ξ) ≫ (fA hM n u c 0).d (∏ k, ξ k) :=
  ScalesAndPermutesCoordinates.uniq (effP_substitution hM n u ξ 1 rfl hξ (by simp))
    (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u (hH_mem_diagonalGroup hξ)) (d_e hM n u (w_pow hξ) (by simp)))
      (RingHom.ext fun _ => rfl) (fun k => by
        simp only [Equiv.Perm.one_apply, RingHom.id_apply, hH, Pi.mul_apply, mul_assoc]
        rw [up_inv (w_ne hξ), mul_one]) (by simp))

theorem E_of {W : Type} [AddCommGroup W] [Module (Ql l) W] {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {v : W}
    (h : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ v = (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • v) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v := by
  have h0 : ((Nat.card (DiagonalProductOneGroup M) : ℕ) : Ql l) ≠ 0 := by
    rw [DworkFibreLabels.H_card]
    exact Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero _))
  rw [DworkFibreLabels.characterAverage_eq_smul_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have : ∀ ξ ∈ DworkFibreLabels.DiagonalProductOneFinset M, (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ • D ξ) v = v := fun ξ hξ => by
    rw [LinearMap.smul_apply, h ξ (DworkFibreLabels.mem_HF.1 hξ), smul_smul,
      mul_inv_cancel₀ (DworkFibreLabels.diagonalCharacter_ne_zero l j _ (DworkFibreLabels.mem_HF.1 hξ)), one_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, DworkFibreLabels.HF_card, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul,
    inv_mul_cancel₀ h0, one_smul]

variable {c : Qb} {r : ℕ}

theorem mem_eigenspace_iff_substitution (b : ZMod (M + 1)) (v : V l (geometricDworkFibre hM n u c 0) r) :
    v ∈ DiagonalEigenspace l j (iq hM n u c 0) (ab M n u b) r ↔ ∀ ξ : Fin (M + 1) → Qb, (∀ k, ξ k ^ (M + 1) = 1) →
      pb l (sm (iq hM n u c 0) ξ 1) r v = (∏ k, j (ξ k) ^ (ab M n u b k).val)⁻¹ • v := Iff.rfl

theorem mem_eigenspace_iff_projector_and_scaling (hs : Sys l n u (Lat l (geometricDworkFibre hM n u c 0) r) (FibreDiagonalOperators hM n u c 0 r) (FibrePermutationOperators hM n u c 0 r)) (b : ZMod (M + 1))
    (v : V l (geometricDworkFibre hM n u c 0) r) :
    v ∈ DiagonalEigenspace l j (iq hM n u c 0) (ab M n u b) r ↔ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators hM n u c 0 r) v = v ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) r v = (j z ^ b.val)⁻¹ • v := by
  rw [mem_eigenspace_iff_substitution]
  constructor
  · intro hv
    refine ⟨E_of j fun ξ hξ => ?_, fun z hz => ?_⟩
    · have := hv ξ hξ.1
      rw [prod_ab j hξ.1 b, hξ.2, map_one, one_pow, mul_one] at this
      exact this
    · have := hv (up z) (up_pow hz)
      rw [prod_ab j (up_pow hz) b, character_labelNat_up_eq_one, prod_up, one_mul] at this
      exact this
  · rintro ⟨e, hz⟩ ξ hξ
    rw [prod_ab j hξ b]
    have hm := hH_mem_diagonalGroup hξ
    obtain ⟨-, -, e3, -⟩ := eigenProjectorBasicFacts_holds l j hs
    have hd : pb l ((fA hM n u c 0).h (hH ξ)) r v = (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ))⁻¹ • v := by
      have := LinearMap.congr_fun (e3 _ hm) v
      rw [LinearMap.comp_apply, e, LinearMap.smul_apply, e] at this
      exact this
    have hc : diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ) = diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
      rw [DworkFibreLabels.diagonalCharacter_mul₂, character_labelNat_up_eq_one, mul_one]
    rw [substitution_eq_diagonal_comp_scaling hM hξ, (pullback_lattice_statement l).2.1, LinearMap.comp_apply, hz _ (w_pow hξ), map_smul, hd, hc, smul_smul, mul_inv, mul_comm]

theorem ht1 : (0 : Qb) ^ (M + 1) ≠ 1 := by
  rw [zero_pow (Nat.succ_ne_zero _)]
  exact zero_ne_one

theorem hyp1 : Hyp M (fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb))) (iq hM n u 1 0) := by
  have e : dwF M (1 : Qb) 0 = fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb)) := by
    simp [dwF, fermatDiagonalForm]
  rw [← e]
  exact iqH hM n u 1 0

theorem fermatFibre_eigenspace_rank_vanishing (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (b : ZMod (M + 1)) :
    ((∀ k, ab M n u b k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1)) = 1) ∧
    ((∃ k, ab M n u b k = 0) → DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1) = ⊥) ∧
    ∀ r, r ≠ M - 1 → DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) r = ⊥ :=
  hF (M + 1) M (Nat.succ_pos _) hl hM (iq hM n u 1 0) (hyp1 hM) (ab M n u b) (sum_ab hP b) (ab_ne hP b)

theorem finrank_symmetrised_fermat_fibre (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) :
    Module.finrank (Ql l) (SymmetrisedEigenspace l j n u (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1))) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)), v ≠ 0 ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v =
        (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP (M - 1)
  exact core j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1))
    (fun b v e hz => (mem_eigenspace_iff_projector_and_scaling hM j hs b v).2 ⟨e, hz⟩) (fun b v hv => (mem_eigenspace_iff_projector_and_scaling hM j hs b v).1 hv)
    (fun b hb => (fermatFibre_eigenspace_rank_vanishing hM j hP hl hF b).1 (ab_all hP hb)) (fun b hb => (fermatFibre_eigenspace_rank_vanishing hM j hP hl hF b).2.1 (ab_ex hb))

theorem vanish1 (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (hr : r ≠ M - 1) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 r) = 0 := by
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 r
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP r
  exact vanish j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) r)
    (fun b v e hz => (mem_eigenspace_iff_projector_and_scaling hM j hs b v).2 ⟨e, hz⟩) fun b => (fermatFibre_eigenspace_rank_vanishing hM j hP hl hF b).2.2 r hr

def pbE (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l e r) (pb l (inv e) r)
    (by rw [← (h.pl l).2.1, IsIso.hom_inv_id, (h.pl l).1])
    (by rw [← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1])

theorem pullbackEquiv_apply_fermat (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v = pb l e r v := rfl

theorem pullbackEquiv_mem_lattice_fermat (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun hv => ?_, fun hv => (h.pl l).2.2 e r v hv⟩
  have := (h.pl l).2.2 (inv e) r _ hv
  rwa [pullbackEquiv_apply_fermat, ← LinearMap.comp_apply, ← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1, LinearMap.id_apply] at this

theorem pullback_pullback_of_comm_square_fermat (h : Hy) {X Y Y' Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (e : a ≫ b = c ≫ d)
    (r : ℕ) (v : V l Z r) : pb l a r (pb l b r v) = pb l c r (pb l d r v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, ← (h.pl l).2.1, e]

theorem exists_fermat_fibre_iso_equivariant {γ : Qb} (hγ : γ ^ (M + 1) = c) (hP : DworkFamily.Par (M + 1) n u) (hc : c ≠ 0) :
    ∃ e : geometricDworkFibre hM n u c 0 ⟶ geometricDworkFibre hM n u 1 0, IsIso e ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u 1 0).h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u 1 0).p b = (fA hM n u c 0).p b ≫ e) ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u 1 0).d z = (fA hM n u c 0).d z ≫ e := by
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have e1 : (1 : Qb) = c * γ⁻¹ ^ (M + 1) := by rw [inv_pow, hγ, mul_inv_cancel₀ hc]
  have e2 : (0 : Qb) = 0 * γ⁻¹ := (zero_mul _).symm
  have key : ∀ c' τ' : Qb, c' = c * γ⁻¹ ^ (M + 1) → τ' = 0 * γ⁻¹ → ∃ e : geometricDworkFibre hM n u c 0 ⟶ geometricDworkFibre hM n u c' τ', IsIso e ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c 0).p b ≫ e) ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u c' τ').d z = (fA hM n u c 0).d z ≫ e := by
    rintro _ _ rfl rfl
    obtain ⟨e, a, b, p, -, d, -⟩ := dworkFibreScalingIso_holds hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
    exact ⟨e, a, b, p, d rfl⟩
  exact key 1 0 e1 e2

end FermatFibreRanks
open DworkFibreRepresentation FermatFibreRanks

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}

theorem fermat_fibre_rank_vanishing (h : DworkFibreRepresentation.Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) : T.FermatFibreRankVanishing l hM n u j :=
  ⟨(finrank_symmetrised_fermat_fibre hM j h hP hl hF).1, fun _ hr => vanish1 hM j h hP hl hF hr⟩

theorem eig (h : DworkFibreRepresentation.Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (hD : T.SmoothDworkFibreRank l hM n u j)
    (h8 : T.SymmetrisedLatticeEigenbasis) : T.ScalingEigenbasisExists l hM n u j := by
  intro c hc
  have ht : (0 : Qb) ^ (M + 1) ≠ c := by
    rw [zero_pow (Nat.succ_ne_zero _)]
    exact hc.symm
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos M)
  obtain ⟨e, hi, eh, ep, ed⟩ := exists_fermat_fibre_iso_equivariant hM hγ hP hc
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u c hP (M - 1)
  have hs := sys (l := l) (c := c) (τ := 0) hM h hP hl hc ht (M - 1)
  have tr := (symmetrySystemTransport_holds l (n := n) (u := u) (L := Lat l (geometricDworkFibre hM n u 1 0) (M - 1)) (L' := Lat l (geometricDworkFibre hM n u c 0) (M - 1))
    (D := FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (P := FibrePermutationOperators (l := l) hM n u 1 0 (M - 1))
    (D' := FibreDiagonalOperators (l := l) hM n u c 0 (M - 1)) (P' := FibrePermutationOperators (l := l) hM n u c 0 (M - 1)) j (pbE (l := l) h e (M - 1))
    (fun v => pullbackEquiv_mem_lattice_fermat h e _ v)
    (fun ξ hξ v => pullback_pullback_of_comm_square_fermat h (eh ξ hξ).symm _ v)
    (fun b hb v => pullback_pullback_of_comm_square_fermat h (ep b (DworkPullbackFunctoriality.isUnit_of_memPowersMod hP hb)).symm _ v)).1
  obtain ⟨b, hb⟩ := h8 l j (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) hs z1 z2 z3
    (fun z _ v hv => (h.pl l).2.2 _ _ v hv) (hD c 0 hc ht).1 (fun m hm => by
      obtain ⟨v, hv, h0, hz⟩ := (finrank_symmetrised_fermat_fibre hM j h hP hl hF).2 m hm
      refine ⟨pbE (l := l) h e (M - 1) v, (tr v).2 hv, fun e0 => h0 ((pbE (l := l) h e (M - 1)).map_eq_zero_iff.1 e0),
        fun z hz1 => ?_⟩
      rw [pullbackEquiv_apply_fermat, pullback_pullback_of_comm_square_fermat h (ed z hz1).symm, hz z hz1, map_smul])
  exact ⟨b, hb⟩

theorem zeroFibreRootsOfUnityDiagonal_of_rank (h : DworkFibreRepresentation.Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (_hD : T.SmoothDworkFibreRank l hM n u j)
    (hE : T.ScalingEigenbasisExists l hM n u j) : T.ZeroFibreRootsOfUnityDiagonal l hM n u j := by
  have hb := hE 1 one_ne_zero
  have hbE := hb.choose_spec
  have hfm : ∀ T, fm l hM n u j 1 0 T = mxB l hb.choose T := fun T => by
    unfold fm mat mxO bs
    rw [dif_pos hb]
    rfl
  set b := hb.choose
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP (M - 1)
  refine ⟨-1, isUnit_one.neg, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have hV : DworkFibreRepresentation.V0 l hM n u j 1 z = mxB l b (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1)) := by
    rw [DworkFibreRepresentation.V0, hfm, DworkSubstitutionScaling.gm_one hM n u, (h.pl l).1, LinearMap.comp_id]
  have e1 : pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) ∘ₗ pb l ((fA hM n u 1 0).d z) (M - 1) = LinearMap.id := by
    rw [← z3 _ _ hz' hz, inv_mul_cancel₀ hz0, z2]
  have e2 : pb l ((fA hM n u 1 0).d z) (M - 1) ∘ₗ pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) = LinearMap.id := by
    rw [← z3 _ _ hz hz', mul_inv_cancel₀ hz0, z2]
  have st := (h.l3 l j 1 1 _ _ hs ⟨0, hP.np.pos, by simp⟩ (one_mul 1) (z1 _ hz') (z1 z hz) e1 e2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).1
  have li := ((symmetrisedLatticeFree_holds l j hs).2 b).1
  have hjz : j z ^ (M + 1) = 1 := by rw [← map_pow, hz, map_one]
  ext k i
  show algebraMap (Ol l) (Ql l) ((DworkFibreRepresentation.V0 l hM n u j 1 z).val k i) = _
  rw [hV]
  have f1 := ((h.l4 l b b).2.2.1 _ st i).symm.trans (hbE _ hz' i)
  set y := j z⁻¹ ^ (((u : ZMod (M + 1)) ^ i.val).val) with hy
  have hy2 : y = j z ^ ((-1 : ZMod (M + 1)) * (u : ZMod (M + 1)) ^ i.val).val := by
    rw [hy, map_inv₀, inv_pow, neg_one_mul]
    exact inv_eq_of_mul_eq_one_left (pow_zmod_val_neg_mul hjz _)
  have f2 := Fintype.linearIndependent_iff.1 li
    (fun k => (((mxB l b (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1))).val k i : Ol l) : Ql l) - if k = i then y else 0)
    (by
      simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
      exact sub_eq_zero.2 f1) k
  rw [Matrix.diagonal_apply]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, ← hy2]
    simpa using sub_eq_zero.1 f2
  · rw [if_neg hki]
    simpa [hki] using f2
end DworkFamily.G
