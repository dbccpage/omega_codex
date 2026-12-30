import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.JacobiCount
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatFibreFormula
open DworkFibreRepresentation DworkSubstitutionScaling

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M)

def pbE {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l f r) (pb l (inv f) r)
    (by rw [← (pullback_lattice_statement l).2.1, IsIso.hom_inv_id, (pullback_lattice_statement l).1])
    (by rw [← (pullback_lattice_statement l).2.1, IsIso.inv_hom_id, (pullback_lattice_statement l).1])

theorem pullbackEquiv_apply_of_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) (v : V l Y r) :
    pbE (l := l) f r v = pb l f r v := rfl

theorem pullbackEquiv_mem_lattice_of_isIso {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) (v : V l Y r) :
    pbE (l := l) f r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun h => ?_, fun h => (pullback_lattice_statement l).2.2 _ _ _ h⟩
  have e : pb l (inv f) r (pb l f r v) = v := (pbE (l := l) f r).symm_apply_apply v
  have := (pullback_lattice_statement l).2.2 (inv f) r _ h
  rwa [pullbackEquiv_apply_of_isIso, e] at this

theorem zero_ne {c : Qb} (hc : c ≠ 0) : (0 : Qb) ^ (M + 1) ≠ c := by
  rw [zero_pow (Nat.succ_ne_zero _)]
  exact hc.symm

theorem dworkForm_one_zero_eq_diagonalForm : dwF M (1 : Qb) 0 = fermatDiagonalForm M (M + 1) (fun _ => 1) := by
  simp [dwF, fermatDiagonalForm]

theorem fiso' (n u : ℕ) {c γ : Qb} (hP : DworkFamily.Par (M + 1) n u) (hc : c ≠ 0) (hγ : γ ^ (M + 1) = c) :
    ∃ e : geometricDworkFibre hM n u c 0 ⟶ geometricDworkFibre hM n u 1 0, IsIso e ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u 1 0).h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u 1 0).p b = (fA hM n u c 0).p b ≫ e) ∧
      (∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u 1 0).d z = (fA hM n u c 0).d z ≫ e) ∧
      ∀ g ∈ Gal (k0 (M := M) n u c 0), g ∈ Gal (k0 (M := M) n u 1 0) →
        gm hM n u c 0 g ≫ e = e ≫ (fA hM n u 1 0).d (γ⁻¹ / g γ⁻¹) ≫ gm hM n u 1 0 g := by
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have h1 : c * γ⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hγ, mul_inv_cancel₀ hc]
  have h2 : (0 : Qb) * γ⁻¹ = 0 := zero_mul _
  have X := dworkFibreScalingIso_holds hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
  rw [h1, h2] at X
  obtain ⟨e, a1, a2, a3, -, a5, a6⟩ := X
  exact ⟨e, a1, a2, a3, a5 rfl, a6 rfl⟩

variable (n u)
theorem exists_substitution_eq_diagonal_comp_scaling {c : Qb} {ξ : Fin (M + 1) → Qb} (hx : ∀ k, ξ k ^ (M + 1) = 1) :
    ∃ ξH ∈ DiagonalProductOneGroup M, (∀ k, k ≠ 0 → ξH k = ξ k) ∧
      sm (iq hM n u c 0) ξ 1 = (fA hM n u c 0).h ξH ≫ (fA hM n u c 0).d (∏ k, ξ k) := by
  set w := ∏ k, ξ k with hw
  have hw1 : w ^ (M + 1) = 1 := by rw [hw, ← Finset.prod_pow]; simp [hx]
  have hw0 : w ≠ 0 := fun e => by
    rw [e, zero_pow (Nat.succ_ne_zero _)] at hw1
    exact zero_ne_one hw1
  have hξ : (fun k => ξ k * (up (M := M) w k)⁻¹) ∈ DiagonalProductOneGroup M := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [mul_pow, inv_pow, hx, up_pow hw1, inv_one, one_mul]
    · rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, prod_up, ← hw, mul_inv_cancel₀ hw0]
  refine ⟨_, hξ, fun k hk => by simp only [up_ne _ hk, inv_one, mul_one], ?_⟩
  refine ScalesAndPermutesCoordinates.uniq (effP_substitution hM n u ξ 1 rfl hx (zero_mul _))
    (cg (ScalesAndPermutesCoordinates.comp (h_e hM n u hξ) (d_e hM n u hw1 (zero_mul _))) (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp))
  have h0 : up (M := M) w k ≠ 0 := by
    by_cases e : k = 0
    · rw [e, up_zero]; exact hw0
    · rw [up_ne _ e]; exact one_ne_zero
  simp [h0]

variable {n u} (j : Qb →+* Ql l)

abbrev fermatEigenlineExponents (M n u : ℕ) : Fin (M + 1) → ZMod (M + 1) :=
  fun i => DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1)) + (-1)

theorem sum_fermatExponent_eq_zero (hP : DworkFamily.Par (M + 1) n u) : ∑ k, fermatEigenlineExponents M n u k = 0 := by
  have : ∑ k : Fin (M + 1), DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) = 0 := DworkFamily.M.TwistedCountIntegrality.sum_fin hP
  simp only [fermatEigenlineExponents, Finset.sum_add_distrib, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp

theorem fermatExponent_ne_zero (hP : DworkFamily.Par (M + 1) n u) (k : Fin (M + 1)) : fermatEigenlineExponents M n u k ≠ 0 := by
  have h3 := hP.three
  have : Fact (1 < M + 1) := ⟨by omega⟩
  intro e
  have e1 : DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) = 1 := by linear_combination e
  unfold DworkFamily.lab at e1
  split_ifs at e1 with h
  · exact zero_ne_one e1
  · exact h (Or.inr ⟨0, hP.np.pos, by rw [e1, pow_zero]⟩)

theorem character_labelNat_eq_prod_fermatExponent (h3 : 1 < M + 1) {ξ ξH : Fin (M + 1) → Qb} (hx : ∀ k, ξ k ^ (M + 1) = 1) (hH : ∀ k, k ≠ 0 → ξH k = ξ k) :
    diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξH = j (∏ k, ξ k) * ∏ k, j (ξ k) ^ (fermatEigenlineExponents M n u k).val := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  unfold diagonalCharacterValue
  refine Finset.prod_congr rfl fun k _ => ?_
  have hy : (j (ξ k)) ^ (M + 1) = 1 := by rw [← map_pow, hx, map_one]
  have : Fact (1 < M + 1) := ⟨h3⟩
  have e1 : j (ξ k) * j (ξ k) ^ (fermatEigenlineExponents M n u k).val = j (ξ k) ^ (DworkFamily.labelNat (M + 1) n u k) := by
    have := val_add_pow hy (1 : ZMod (M + 1)) (fermatEigenlineExponents M n u k)
    rw [ZMod.val_one, pow_one] at this
    rw [this]
    simp [fermatEigenlineExponents, DworkFamily.labelNat]
  rw [e1]
  by_cases e : k = 0
  · subst e
    rw [DworkFibreLabels.labelNat_zero, pow_zero, pow_zero]
  · rw [hH k e]

theorem mem_eigenspace_of_exponent_one (hs : Sys l n u (Lat l (geometricDworkFibre hM n u 1 0) (M - 1)) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)))
    {v : V l (geometricDworkFibre hM n u 1 0) (M - 1)} (hE : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v = v)
    (hZ : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v) :
    v ∈ DiagonalEigenspace l j (iq hM n u 1 0) (fermatEigenlineExponents M n u) (M - 1) := by
  intro ξ hx
  obtain ⟨ξH, hH, h1, h2⟩ := exists_substitution_eq_diagonal_comp_scaling n u hM (c := 1) hx
  have hw1 : (∏ k, ξ k) ^ (M + 1) = 1 := by rw [← Finset.prod_pow]; simp [hx]
  rw [h2, (pullback_lattice_statement l).2.1, LinearMap.comp_apply, hZ _ hw1, map_smul]
  have e1 := LinearMap.congr_fun ((eigenProjectorBasicFacts_holds l j hs).2.2.1 ξH hH) v
  simp only [LinearMap.comp_apply, hE, LinearMap.smul_apply] at e1
  have e2 : pb l ((fA hM n u 1 0).h ξH) (M - 1) v = _ := e1
  rw [e2, character_labelNat_eq_prod_fermatExponent j (by omega) hx h1, smul_smul]
  have hw0 : j (∏ k, ξ k) ≠ 0 := fun e => by
    have := congrArg j hw1
    rw [map_pow, e, zero_pow (Nat.succ_ne_zero _), map_one] at this
    exact zero_ne_one this
  congr 1
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]

theorem k0_le {k : Fld} (hk : DworkFamily.K0 (M + 1) n u ≤ k) {c τ : Qb} (hc : c ∈ k) (ht : τ ∈ k) : k0 (M := M) n u c τ ≤ k := by
  refine sup_le hk (IntermediateField.adjoin_le_iff.2 ?_)
  rintro x (rfl | rfl)
  · exact hc
  · exact ht

theorem z_E (hP : DworkFamily.Par (M + 1) n u) {z : Qb} (hz : z ^ (M + 1) = 1) (v : V l (geometricDworkFibre hM n u 1 0) (M - 1)) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (pb l ((fA hM n u 1 0).d z) (M - 1) v) =
      pb l ((fA hM n u 1 0).d z) (M - 1) (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v) := by
  have hq := zq l hM n u 1 hP (M - 1)
  have h3 : 1 < M + 1 := by omega
  have : Fact (1 < M + 1) := ⟨h3⟩
  have hz0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (Nat.succ_ne_zero _)] at hz
    exact zero_ne_one hz
  have hzi : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  let e : V l (geometricDworkFibre hM n u 1 0) (M - 1) ≃ₗ[Ql l] V l (geometricDworkFibre hM n u 1 0) (M - 1) :=
    LinearEquiv.ofLinearMap (pb l ((fA hM n u 1 0).d z) (M - 1)) (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1))
      (by rw [← hq.2.2.1 _ _ hz hzi, mul_inv_cancel₀ hz0, hq.2.1])
      (by rw [← hq.2.2.1 _ _ hzi hz, inv_mul_cancel₀ hz0, hq.2.1])
  have hc := DworkSystemOverField.conj_eigenProjector l j (DworkFamily.labelNat (M + 1) n u) (D := FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1))
    (D' := FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) e (fun ξ hξ v => by
      have := LinearMap.congr_fun ((hq.1 z hz).2 ξ hξ) v
      simp only [ZMod.val_one, pow_one, LinearMap.comp_apply] at this
      exact this.symm)
  exact DworkSystemOverField.conj_app l hc v

theorem galois_eigenline_jacobi_character (h : Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J)
    {k : Fld} (hk : DworkFamily.K0 (M + 1) n u ≤ k) {c γ : Qb} (hck : c ∈ k) (hc : c ≠ 0) (hγ : γ ^ (M + 1) = c)
    {b₀ : V l (geometricDworkFibre hM n u c 0) (M - 1)} (hb : b₀ ∈ LL hM j n u c 0)
    (hz : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) (M - 1) b₀ = j z • b₀)
    {g : G} (hg : g ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1))) :
    FibreGaloisOperator (l := l) hM n u c 0 (M - 1) g b₀ = (((J.th (M + 1) (M + 1) (fermatEigenlineExponents M n u) g : Ol l) : Ql l) * j (g γ / γ)) • b₀ := by
  have hgk : g ∈ Gal k := (mem_Gal_sup.1 hg).1
  have hgc : g ∈ Gal (AutomorphyLiftingStatement.cyc (M + 1)) := (mem_Gal_sup.1 hg).2
  have hgc' := mem_Gal_cyc.1 hgc
  have hg0 : g ∈ Gal (k0 (M := M) n u c 0) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (k0_le hk hck (zero_mem _) hx)
  have hg1 : g ∈ Gal (k0 (M := M) n u 1 0) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (k0_le hk (one_mem _) (zero_mem _) hx)
  have hs1 := sys (l := l) hM (n := n) (u := u) h hP hl (c := 1) (τ := 0) one_ne_zero (zero_ne one_ne_zero) (M - 1)
  obtain ⟨e, hi, eh, ep, ed, eg⟩ := fiso' hM n u hP hc hγ
  have hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, FibreDiagonalOperators (l := l) hM n u c 0 (M - 1) ξ (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1) ξ v) := fun ξ hξ v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (eh ξ hξ)) v).symm
  have hPp : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, FibrePermutationOperators (l := l) hM n u c 0 (M - 1) b (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1) b v) := fun b hb v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ep b (DworkPullbackFunctoriality.isUnit_of_memPowersMod hP hb))) v).symm
  have h9 := symmetrySystemTransport_holds l j (pbE (l := l) e (M - 1)) (fun v => pullbackEquiv_mem_lattice_of_isIso e (M - 1) v) hD hPp
  obtain ⟨v, rfl⟩ := (pbE (l := l) e (M - 1)).surjective b₀
  have hv := (h9.2 v).1 hb
  obtain ⟨w, hwL, hEw, hSw⟩ := ((eigenProjectorBasicFacts_holds l j hs1).2.2.2.2 v).1 hv
  have hEv : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v = w := by
    rw [← hSw]
    exact (eigenProjectorBasicFacts_holds l j hs1).2.2.2.1 w hEw
  have hZv : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v := fun z h1 => by
    apply (pbE (l := l) e (M - 1)).injective
    rw [map_smul, ← hz z h1]
    exact LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ed z h1)) v
  have hZw : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) w = j z • w := fun z h1 => by
    rw [← hEv, ← z_E hM j hP h1, hZv z h1, map_smul]
  have hlz := mem_eigenspace_of_exponent_one hM j hs1 hEw hZw
  have hH : Hyp M (fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb))) (iq hM n u 1 0) := dworkForm_one_zero_eq_diagonalForm (M := M) ▸ iqH hM n u 1 0
  have ht := hJ (M + 1) M (by omega) hl hM (iq hM n u 1 0) (fermatEigenlineExponents M n u) g (gm hM n u 1 0 g) hH (sum_fermatExponent_eq_zero hP) (fermatExponent_ne_zero hP) hgc
    ((fibre_galoisAction_statement l hM n u 1 0 hP).1 g hg1) w hlz
  have h3 : 1 < M + 1 := by omega
  have Nr := (fibre_galoisAction_statement l hM n u 1 0 hP).2.2.2 g hg1 1 (actsOnRootsOfUnityByPow_one h3 hgc') (M - 1)
  have hGS : ∀ x, pb l (gm hM n u 1 0 g) (M - 1) (SumOverPowers l n u (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)) x) =
      SumOverPowers l n u (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)) (pb l (gm hM n u 1 0 g) (M - 1) x) := fun x => by
    simp only [SumOverPowers, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact LinearMap.congr_fun (Nr.1 _ ⟨m, Finset.mem_range.1 hm, rfl⟩) x
  have hGv : pb l (gm hM n u 1 0 g) (M - 1) v = ((J.th (M + 1) (M + 1) (fermatEigenlineExponents M n u) g : Ol l) : Ql l) • v := by
    rw [← hSw, hGS, ht, map_smul]
  have e1 := LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (eg g hg0 hg1)) v
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have hgγ : g γ ≠ 0 := fun e => hγ0 (by simpa using e)
  have hy : γ⁻¹ / g γ⁻¹ = g γ / γ := by
    rw [map_inv₀]
    field_simp
  have hy1 : (g γ / γ) ^ (M + 1) = 1 := by
    rw [div_pow, ← map_pow, hγ, mem_Gal.1 hgk c hck, div_self hc]
  rw [hy, (pullback_lattice_statement l).2.1] at e1
  simp only [LinearMap.comp_apply] at e1
  rw [hGv, map_smul, hZv _ hy1, map_smul, map_smul, smul_smul] at e1
  exact e1
end FermatFibreFormula
end DworkFamily.G
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace DworkFamily.G
open DworkFibreRepresentation FermatFibreFormula

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}

theorem dwork_fermat_fibre_induced (h : DworkFibreRepresentation.Hy) (hP : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j)
    (hE : T.ScalingEigenbasisExists l hM n u j) (hr : T.DworkFibreIsRep l hM n u j) (hF : T.FermatEigenspaceRanks l j) (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) :
    T.DworkFibreFermat l hM n u j J := by
  intro k c hfd hk hck hc
  have ht : (0 : Qb) ^ (M + 1) ≠ c := zero_ne hc
  have h3 : 1 < M + 1 := by omega
  have : Fact (1 < M + 1) := ⟨h3⟩
  have hex : ∃ b, IsScalingEigenbasis l (fA hM n u c 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) b := hE c hc
  let b : Module.Basis (Fin n) (Ol l) (LL hM j n u c 0) := hex.choose
  have hb : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n, pb l ((fA hM n u c 0).d z) (M - 1) (b m : V l (geometricDworkFibre hM n u c 0) (M - 1)) =
      (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : V l (geometricDworkFibre hM n u c 0) (M - 1)) := hex.choose_spec
  have hfm : ∀ Op, fm l hM n u j c 0 Op = mxB l b Op := fun Op => by
    unfold fm mat mxO bs
    rw [dif_pos hex]
    rfl
  have hR : ∀ g, DworkFibreRepresentation.R l hM n u j c 0 g = mxB l b (FibreGaloisOperator (l := l) hM n u c 0 (M - 1) g) := fun g => by
    unfold DworkFibreRepresentation.R
    rw [if_pos ⟨hc, ht⟩, hfm]
  have hkk : ∀ {g}, g ∈ Gal k → g ∈ Gal (k0 (M := M) n u c 0) := fun hg =>
    mem_Gal.2 fun x hx => mem_Gal.1 hg x (k0_le hk hck (zero_mem _) hx)
  have hss := sys (l := l) hM (n := n) (u := u) h hP hl hc ht (M - 1)
  have A : Ab j (M + 1) n u k (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) b (fun g => FibreGaloisOperator (l := l) hM n u c 0 (M - 1) g)
      (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) :=
    { h4 := h.l4
      par := hP
      li := fun b' => ((symmetrisedLatticeFree_holds l j hss).2 b').1
      eig := hb
      mul := fun g hg g' hg' => by
        simp only [FibreGaloisOperator]
        rw [(fibre_galoisAction_statement l hM n u c 0 hP).2.1 g (hkk hg) g' (hkk hg'), (pullback_lattice_statement l).2.1]
      st := fun g hg => by
        obtain ⟨_, _, _, _, _, hs, _⟩ := gal_act (l := l) (n := n) (u := u) hM j h hP hl hc ht (hkk hg)
        exact hs
      tz := fun g hg z hz => (zq l hM n u c hP (M - 1)).2.2.2 g (hkk hg) z hz
      om := fun g hg => k0a _ _ _ hP g (mem_Gal.2 fun x hx => mem_Gal.1 hg x (hk hx))
      fix := fun g => by rw [mem_Gal_sup, mem_Gal_cyc] }
  let i0 : Fin n := ⟨0, hP.np.pos⟩
  obtain ⟨θ, hθ⟩ := A.char i0
  have hne : (b i0 : V l (geometricDworkFibre hM n u c 0) (M - 1)) ≠ 0 := (A.li b).ne_zero i0
  have hle : Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) ≤ Gal k := fun g hg => (mem_Gal_sup.1 hg).1
  refine ⟨θ, -1, 1, ⟨0, hP.np.pos, by simp⟩, isUnit_one, ⟨fun a ha a' ha' => ?_, ?_⟩, fun γ hγ g hg => ?_, fun σ hσ => ?_⟩
  · refine Units.ext ?_
    rw [Units.val_mul]
    simp only [PolarisedDeformation.c1, TensorProductLifting.dg, A.char_mul (fun g hg => (hθ g hg).2) ha ha', Matrix.diagonal_mul_diagonal, Units.val_mul]
  · have hc0 := (hr k c 0 hfd hk hck (zero_mem _) hc ht).2
    have h1 : ContinuousOn (fun g => ((gen (DworkFibreRepresentation.R l hM n u j c 0) g).val : Matrix (Fin n) (Fin n) (Ql l)) i0 i0)
        (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) : Set G) :=
      ((continuous_apply_apply i0 i0).comp_continuousOn hc0).mono hle
    have h2 : ContinuousOn (fun g => Matrix.diagonal (fun _ : Fin 1 =>
        ((gen (DworkFibreRepresentation.R l hM n u j c 0) g).val : Matrix (Fin n) (Fin n) (Ql l)) i0 i0))
        (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) : Set G) :=
      (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).comp_continuousOn h1
    refine h2.congr fun g hg => ?_
    have e1 := (hθ g hg).1
    ext a a'
    simp only [gen, hR, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply, ← e1]
    split_ifs <;> simp
  · have hz : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) (M - 1) (b i0 : V l (geometricDworkFibre hM n u c 0) (M - 1)) =
        j z • (b i0 : V l (geometricDworkFibre hM n u c 0) (M - 1)) := fun z hz => by
      rw [hb z hz i0]
      simp [i0, ZMod.val_one]
    have e1 := galois_eigenline_jacobi_character hM j h hP hl J hJ hk hck hc hγ (b i0).2 hz hg
    have e2 := (hθ g hg).2.symm.trans e1
    rw [ZMod.val_one, pow_one]
    exact smul_left_injective (Ql l) hne e2
  · obtain ⟨Wm, h1, X, hX⟩ := A.ind i0 rfl (fun g hg => (hθ g hg).2) σ hσ
    exact ⟨Wm, h1, X, fun g hg => by rw [hR]; exact hX g hg⟩
end DworkFamily.G

end
end
