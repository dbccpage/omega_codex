import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.RankTwoFibres
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SeparatingCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatFibre
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FermatEigenlines
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SpecialisationIsomorphisms
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibrePairingTrace
open DworkFibreRepresentation DworkSubstitutionScaling
section lin
variable {K A H : Type} [Field K] [Field A] [Algebra K A] [AddCommGroup H] [Module K H]
end lin
section geo
variable {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) {c τ : Qb}
theorem pairing₂ (l : ℕ) [Fact l.Prime] (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) :
    ∃ B : V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] V l (geometricDworkFibre hM n u c τ) (M - 1) →ₗ[Ql l] Ql l,
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (FibreDiagonalOperators hM n u c τ (M - 1) ξ x) (FibreDiagonalOperators hM n u c τ (M - 1) ξ y) = B x y) ∧
      (∀ b x y, B (FibrePermutationOperators hM n u c τ (M - 1) b x) (FibrePermutationOperators hM n u c τ (M - 1) b y) = B x y) ∧
      ∀ g ∈ Gal (k0 (M := M) n u c τ), ∀ x y,
        eps l g ^ (M - 1) * B (FibreGaloisOperator hM n u c τ (M - 1) g x) (FibreGaloisOperator hM n u c τ (M - 1) g y) = B x y := by
  have hS := sys₂ (l := l) hM h hP hl hc ht (M - 1)
  have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) := hS.fd
  have : FiniteDimensional ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) (M - 1)) := finiteDimensional_of_baseChange (A := Ql l)
  have sp := (h.sq l c τ (iq hM n u c τ) hM hP hl hc ht (iqH hM n u c τ)).1
  obtain ⟨b, b1, b2⟩ := EtaleCohomologyTheory.exists_pairing_pull_equivariant (l := l) sp (i := M - 1) (j := M - 1) (by omega)
  have one : ∀ {γ : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c τ} (_ : IsIso γ) {ξ : Fin (M + 1) → Qb}
      {p : Equiv.Perm (Fin (M + 1))} (_ : ScalesAndPermutesCoordinates (iq hM n u c τ) (iq hM n u c τ) (RingHom.id Qb) ξ p γ) (x y),
      LinearMap.BilinForm.baseChange (Ql l) b (pb l γ (M - 1) x) (pb l γ (M - 1) y) =
        LinearMap.BilinForm.baseChange (Ql l) b x y := by
    intro γ hi ξ p hγ x y
    have e := baseChange_bilinForm_invariant (A := Ql l) b ((EtaleCohomologyTheory.W l).pull γ (M - 1)) (eps l (1 : G) ^ (M - 1))
      (b2 1 γ (sq_of hM n u hi (cg hγ (RingHom.ext fun _ => rfl) (fun _ => rfl) rfl))) x y
    rw [eps_one, one_pow, one_mul] at e
    exact e
  refine ⟨LinearMap.BilinForm.baseChange (Ql l) b, baseChange_bilinForm_nondegenerate b b1, fun ξ hξ x y => ?_, fun β x y => ?_, fun g hg x y => ?_⟩
  · exact one (isSub_iff.1 (substitutionMap_isSubstitution_dwork (iqH hM n u c τ) ξ 1 rfl hξ.1 (by rw [hξ.2, mul_one]))).1 (h_e hM n u hξ) x y
  · exact one (isSub_iff.1 (substitutionMap_isSubstitution_dwork (iqH hM n u c τ) (fun _ => 1) (pm M β) (mulPerm_zero₂ β) (fun _ => one_pow _)
      (by simp))).1 (p_e hM n u β) x y
  · have hi : IsIso (gm hM n u c τ g) := ⟨gm hM n u c τ g⁻¹, by
      rw [← gm_mul hM n u hg (inv_mem hg), mul_inv_cancel, gm_one], by
      rw [← gm_mul hM n u (inv_mem hg) hg, inv_mul_cancel, gm_one]⟩
    exact baseChange_bilinForm_invariant (A := Ql l) b _ _ (b2 g _ (sq_of hM n u hi (gm_e hM n u hg))) x y
end geo
end DworkFibrePairingTrace
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFibrePairingTrace
open DworkFibreRepresentation DworkSubstitutionScaling
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) {c τ : Qb}
theorem tr_eq₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c)
    {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) {t t' : ZMod (M + 1)} (hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g t) (e : t * t' = 1)
    {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (LL hM j n u c τ)) :
    ((mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) _ (FibrePermutationOperators (l := l) hM n u c τ (M - 1) t' ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
        CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
  obtain ⟨s, s', -, e', hO', -, hT⟩ := gal_act₂ hM j h hP hl hc ht hg
  obtain rfl := actsOnRootsOfUnityByPow_unique (by omega) hO hO'
  obtain rfl : t' = s' := by linear_combination s' * e - t' * e'
  exact hT b
end DworkFibrePairingTrace
open DworkFibreRepresentation DworkSubstitutionScaling DworkFibrePairingTrace
theorem f_pol₂ {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) (h : DworkFibreRepresentation.Hy₂)
    (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (h6 : T.PolarisationPairingInclRankTwo) : T.DworkFibrePolarised l hM n u j := by
  intro k c τ _ hK hCM hcF htF hc ht hA s hs hn g hg
  have mono : ∀ {A B : Fld}, A ≤ B → Gal B ≤ Gal A := fun e g hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (e hx)
  have hle := hCM.le
  have hk0 : k0 (M := M) n u c τ ≤ k := sup_le hK (IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | rfl)
    · exact hle hcF
    · exact hle htF))
  have hgF : g ∈ Gal (PolarisedDeformation.kp k) := mono hle hg
  have hxk : s * g * s⁻¹ ∈ Gal k := by
    by_contra hx
    have hxF : s * g * s⁻¹ ∈ Gal (PolarisedDeformation.kp k) := mul_mem (mul_mem hs hgF) (inv_mem hs)
    have a1 := hCM.two s hs _ hxF hn hx
    have a2 := hCM.two s hs s hs hn hn
    apply hn
    have e : s = (s * (s * g * s⁻¹))⁻¹ * ((s * s) * g) := by group
    rw [e]
    exact mul_mem (inv_mem a1) (mul_mem a2 hg)
  have hg0 := mono hk0 hg
  have hx0 := mono hk0 hxk
  obtain ⟨a, ha, hOa⟩ := hA s hs hn
  obtain ⟨α, β, hα, hβ, e1, e2⟩ := exists_inverse_pair_semilinear_fibre_aut hM n u s (mem_Gal.1 hs c hcF) (mem_Gal.1 hs τ htF)
  obtain ⟨B, B1, B2, B3, B4⟩ := pairing₂ hM n u l h hP hl hc ht
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_mxB hM j h hP hl hc ht (hD c τ hc ht).1
  have hK0 : DworkFamily.K0 (M + 1) n u ≤ k0 (M := M) n u c τ := le_sup_left
  obtain ⟨t, htA, hO⟩ := base_field_acts_through_subgroup _ _ _ hP g (mono hK0 hg0)
  obtain ⟨t', -, et⟩ := exists_memPowersMod_mul_eq_one_rankTwo hP htA
  have hN : 1 < M + 1 := by omega
  have hO' := actsOnRootsOfUnityByPow_inv hO et hN
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg0
  have idl : ∀ {γ δ : geometricDworkFibre hM n u c τ ⟶ geometricDworkFibre hM n u c τ}, γ ≫ δ = 𝟙 _ →
      pb l γ (M - 1) ∘ₗ pb l δ (M - 1) = LinearMap.id := fun e => by
    rw [← (h.pl l).2.1, e, (h.pl l).1]
  have c1 := idl (γ := gm hM n u c τ g) (δ := gm hM n u c τ g⁻¹)
    (by rw [← gm_mul hM n u hg0 hi, mul_inv_cancel, gm_one])
  have c2 := idl (γ := gm hM n u c τ g⁻¹) (δ := gm hM n u c τ g)
    (by rw [← gm_mul hM n u hi hg0, inv_mul_cancel, gm_one])
  have nrm : Nrm l n u (FibreDiagonalOperators hM n u c τ (M - 1)) (FibrePermutationOperators hM n u c τ (M - 1)) (-a) (pb l α (M - 1)) :=
    ⟨fun b' _ => pullback_comp_of_comm_sq l _ (semilinear_aut_comm_perm hM n u hα b'),
      fun ξ hξ => pullback_comp_of_comm_sq l _ (semilinear_aut_comm_diagonal hM n u hα hξ (pow_mem_Hg hξ _) fun k => hOa _ (hξ.1 k))⟩
  have L := h6 l j B a t t' (pb l α (M - 1)) (pb l β (M - 1)) (FibreGaloisOperator hM n u c τ (M - 1) g)
    (FibreGaloisOperator hM n u c τ (M - 1) g⁻¹) (eps l g ^ (M - 1)) (sys₂ hM h hP hl hc ht (M - 1)) B1 B2 (fun b' _ => B3 b') ha htA et
    nrm (idl e1) (idl e2) (gm_nrm hM n u l hg0 hO _) c1 c2 (B4 g hg0)
  have eG : FibreGaloisOperator (l := l) hM n u c τ (M - 1) (s * g * s⁻¹) =
      pb l α (M - 1) ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ pb l β (M - 1) := by
    rw [FibreGaloisOperator, FibreGaloisOperator, semilinear_aut_conj_galois hM n u hα hβ hg0 hx0, (h.pl l).2.1, (h.pl l).2.1]
  rw [show M + 1 - 2 = M - 1 by omega, gen_tr hM j hc ht hb, gen_tr hM j hc ht hb,
    tr_eq₂ hM j h hP hl hc ht hx0 (actsOnRootsOfUnityByPow_conj hO) et, tr_eq₂ hM j h hP hl hc ht hi hO' (by rw [mul_comm, et]), eG]
  exact L
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFrobeniusTraces
open DworkFibreRepresentation DworkFibreLabels BaseFieldRootsOfUnity
section
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l) {c τ : Qb}
theorem tr_gen₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) {g : G} (hg : g ∈ Gal (k0 (M := M) n u c τ)) (hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g 1) :
    (gen (DworkFibreRepresentation.R l hM n u j c τ) g).val.trace = LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
  obtain ⟨b, hb⟩ := exists_basis_fm_eq_mxB hM j h hP hl hc ht (hD c τ hc ht).1
  have hG := h.gq l hM n u c τ hP
  have hN : 1 < M + 1 := by omega
  have hO' : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) g⁻¹ 1 := actsOnRootsOfUnityByPow_inv hO (mul_one 1) hN
  have hi : g⁻¹ ∈ Gal (k0 (M := M) n u c τ) := inv_mem hg
  have c1 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 g hg _ hi, mul_inv_cancel, hG.2.2.1, (h.pl l).1]
  have c2 : FibreGaloisOperator (l := l) hM n u c τ (M - 1) g⁻¹ ∘ₗ FibreGaloisOperator (l := l) hM n u c τ (M - 1) g = LinearMap.id := by
    rw [FibreGaloisOperator, FibreGaloisOperator, ← (h.pl l).2.1, ← hG.2.1 _ hi g hg, inv_mul_cancel, hG.2.2.1, (h.pl l).1]
  have hs : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hP.np.pos, by simp⟩
  have sy := sys₂ (l := l) hM h hP hl hc ht (M - 1)
  have key := (h.l3 l j 1 1 _ _ sy hs (mul_one 1) (hG.2.2.2 g hg 1 hO _) (hG.2.2.2 _ hi 1 hO' _) c1 c2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).2 b
  have e1 : (gen (DworkFibreRepresentation.R l hM n u j c τ) g).val.trace =
      ((mxB l b (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g)).val.map (algebraMap (Ol l) (Ql l))).trace := by
    unfold gen DworkFibreRepresentation.R
    rw [if_pos ⟨hc, ht⟩, hb]
    rfl
  rw [e1, key, sy.P1, LinearMap.id_comp]
theorem tr_mid₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) (g : G) :
    (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) =
    ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ * ∑ ξ ∈ DiagonalProductOneFinset M, diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ *
      ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ g i ξ) := by
  have hf : ∀ i, Module.Finite ℚ_[l] ((EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) i) := fun i => by
    have : FiniteDimensional (Ql l) (Ql l ⊗[ℚ_[l]] (EtaleCohomologyTheory.W l).H (geometricDworkFibre hM n u c τ) i) := (sys₂ (l := l) hM h hP hl hc ht i).fd
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (Ql l)
  have e : ∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i * LinearMap.trace (Ql l) _
      (FibreGaloisOperator (l := l) hM n u c τ i g ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ i)) =
      (-1 : Ql l) ^ (M - 1) * LinearMap.trace (Ql l) _ (FibreGaloisOperator (l := l) hM n u c τ (M - 1) g ∘ₗ
        CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ (M - 1))) := by
    refine Finset.sum_eq_single (M - 1) (fun i _ hi => ?_) (fun hn => ?_)
    · have e0 : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u c τ i) = 0 := (hD c τ hc ht).2 i hi
      rw [e0, LinearMap.comp_zero, map_zero, mul_zero]
    · exact absurd (Finset.mem_range.2 (by omega)) hn
  rw [← e, Finset.sum_congr rfl fun i _ => by rw [tr_i hM j (hf i)]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun i _ => ?_
  ring
end
end DworkFrobeniusTraces
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
open DworkFibreRepresentation DworkFibreLabels BaseFieldRootsOfUnity DworkFrobeniusTraces
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
theorem f_frob₂ (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j) (hq : T.DworkLefschetzNumber) :
    T.DworkFibreFrobenius l hM n u j := by
  intro k c τ P cb τb φ r hk hK hck hτk hPm hlP hNP hGd hF hr hQ
  have hc : c ≠ 0 ∧ τ ^ (M + 1) ≠ c := by
    obtain ⟨c', τ', e1, e2, h1, h2, -, -⟩ := hGd
    constructor
    · rintro rfl
      refine h1 ?_
      have : c' = 0 := NumberField.RingOfIntegers.ext e1
      rw [this]; exact P.zero_mem
    · intro e
      refine h2 ?_
      have : τ' ^ (M + 1) - c' = 0 := by
        rw [sub_eq_zero]
        refine NumberField.RingOfIntegers.ext ?_
        change algebraMap Zb Qb _ = algebraMap Zb Qb _
        rw [map_pow]
        change (τ' : Qb) ^ (M + 1) = (c' : Qb)
        rw [e1, e2, e]
      rw [this]; exact P.zero_mem
  obtain ⟨hc0, ht⟩ := hc
  obtain ⟨s, r', hs, hr', rfl, hF', hq'⟩ := frk (M + 1) k P φ r (Nat.succ_pos M) hk hPm hNP hF hr hQ
  have hfc := fd_cyc (Nat.succ_pos M)
  have hk' : FiniteDimensional ℚ (k ⊔ AutomorphyLiftingStatement.cyc (M + 1) : Fld) := inferInstance
  have e0 : φ⁻¹ ^ (s * r') = (φ ^ s)⁻¹ ^ r' := by rw [pow_mul, inv_pow]
  have hQ' : GaloisComparison.qq k P ^ (s * r') = GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := by rw [hq', pow_mul]
  have hgk : (φ ^ s)⁻¹ ^ r' ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) := pow_mem (inv_mem hF'.1) r'
  have hk0 : k0 (M := M) n u c τ ≤ k ⊔ AutomorphyLiftingStatement.cyc (M + 1) := by
    refine sup_le (hK.trans le_sup_left) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact (le_sup_left : k ≤ _) hck
    · exact (le_sup_left : k ≤ _) hτk
  have hg0 : (φ ^ s)⁻¹ ^ r' ∈ Gal (k0 (M := M) n u c τ) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (hk0 hx)
  have hO : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) ((φ ^ s)⁻¹ ^ r') 1 := by
    intro z hz
    have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
    rw [ZMod.val_one, pow_one]
    exact mem_Gal.1 hgk z ((le_sup_right : AutomorphyLiftingStatement.cyc (M + 1) ≤ _) (IntermediateField.subset_adjoin _ _ hz))
  have hQ2 : 1 < GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' := Nat.one_lt_pow hr'.ne' (one_lt_residueCard₈ _ P)
  have hQ0 : ((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hQ2.ne'
  have hS : ∀ ξ ∈ DiagonalProductOneFinset M, (∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : Ql l) ^ i *
      algebraMap ℚ_[l] (Ql l) (tau hM n u l c τ ((φ ^ s)⁻¹ ^ r') i ξ)) *
      (((GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r' : ℕ) : Ql l) - 1) =
      (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
        ∀ i, x i ^ (GaloisComparison.qq (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) P ^ r') = Ideal.Quotient.mk P (et M ξ i) * x i} : Ql l) := by
    intro ξ hξ
    have hm := mem_HF.1 hξ
    have := hq l hM n u (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) c τ P cb τb (φ ^ s) r' ξ (et M ξ) hk'
      (hK.trans le_sup_left) le_sup_right ((le_sup_left : k ≤ _) hck) ((le_sup_left : k ≤ _) hτk) hPm hlP hNP hGd hF' hr'
      (hQ' ▸ hQ) hm.1 (by rw [hm.2, mul_one]) (fun i => by rw [(et_spec hm i).1, inv_mul_cancel₀ (H_ne hm i)])
    have e := congrArg (algebraMap ℚ_[l] (Ql l)) this
    simpa only [map_mul, map_sum, map_pow, map_neg, map_one, map_sub, map_natCast] using e
  rw [e0, tr_gen₂ hM j h hP hl hD hc0 ht hg0 hO, hQ', cnt_eq l hNP j n u cb τb]
  have hm := tr_mid₂ hM j h hP hl hD hc0 ht ((φ ^ s)⁻¹ ^ r')
  have e2 : M + 1 - 2 = M - 1 := by omega
  have e3 : ((-1 : Ql l) ^ (M - 1)) * (-1 : Ql l) ^ (M - 1) = 1 := by
    rw [← mul_pow]; simp
  rw [e2]
  have hne : ((-1 : Ql l) ^ (M - 1)) ≠ 0 := pow_ne_zero _ (by simp)
  apply mul_left_cancel₀ hne
  rw [hm, ← mul_assoc, e3, one_mul, mul_inv, mul_assoc]
  congr 1
  rw [inv_mul_eq_div, eq_div_iff hQ0, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [mul_assoc, hS ξ hξ]
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace FermatFibreRanks
open DworkFibreRepresentation
section ar
variable {M n u : ℕ}
theorem pow_inj₂ (hP : DworkFamily.Par₂ (M + 1) n u) : Set.InjOn (fun i => (u : ZMod (M + 1)) ^ i) (Finset.range n : Set ℕ) := by
  intro a ha b hb e
  refine pow_injOn_Iio_orderOf (x := (u : ZMod (M + 1))) ?_ ?_ e
  · simpa [hP.ord] using ha
  · simpa [hP.ord] using hb
theorem sum_A₂ (hP : DworkFamily.Par₂ (M + 1) n u) :
    ∑ x : ZMod (M + 1), (if DworkFamily.MemPowersMod (M + 1) n u x then x else 0) = 0 := by
  have hf : (Finset.univ.filter fun x : ZMod (M + 1) => DworkFamily.MemPowersMod (M + 1) n u x) =
      (Finset.range n).image fun i => (u : ZMod (M + 1)) ^ i := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, i, h, rfl⟩
      exact ⟨i, Finset.mem_range.2 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨Finset.mem_univ _, i, Finset.mem_range.1 h, rfl⟩
  rw [← Finset.sum_filter, hf, Finset.sum_image (pow_inj₂ hP)]
  have hn : 1 < n := hP.np.one_lt
  have e1 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hP.ord]; exact pow_orderOf_eq_one _
  have g := geom_sum_mul (u : ZMod (M + 1)) n
  rw [e1, sub_self] at g
  have hu : IsUnit ((u : ZMod (M + 1)) - 1) := by
    have := (hP.unit 1 one_pos hn).neg
    rwa [neg_sub, pow_one] at this
  exact hu.mul_left_eq_zero.1 g
theorem sum_ab₂ (hP : DworkFamily.Par₂ (M + 1) n u) (b : ZMod (M + 1)) : ∑ k, ab M n u b k = 0 := by
  rw [Finset.sum_add_distrib, sum_fin (DworkFamily.lab (M + 1) n u)]
  simp only [label_eq_sub_ite₂, Finset.sum_sub_distrib, sum_self hP.odd, sum_A₂ hP]
  simp
theorem ne_zero_of_memPowersMod (hP : DworkFamily.Par₂ (M + 1) n u) {b : ZMod (M + 1)} (h : DworkFamily.MemPowersMod (M + 1) n u b) : b ≠ 0 := by
  have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
  obtain ⟨i, _, rfl⟩ := h
  exact ((DworkFibreLabels.u_unit₂ hP).pow i).ne_zero
theorem ab_ne₂ (hP : DworkFamily.Par₂ (M + 1) n u) (b : ZMod (M + 1)) : ∃ k, ab M n u b k ≠ 0 := by
  by_cases hb : b = 0
  · obtain ⟨κ, h0, h1⟩ := DworkFibreLabels.exists_k₂ hP
    refine ⟨fk κ, ?_⟩
    simp only [ab, fk_val_cast, hb, add_zero, DworkFamily.lab]
    rw [if_neg (by tauto)]
    exact h0
  · exact ⟨0, by rwa [ab_zero]⟩
theorem ab_all₂ (hP : DworkFamily.Par₂ (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u (-b)) (k : Fin (M + 1)) :
    ab M n u b k ≠ 0 := by
  have hb0 : b ≠ 0 := fun e => ne_zero_of_memPowersMod hP hb (by simp [e])
  simp only [ab, DworkFamily.lab]
  split_ifs with h
  · simpa using hb0
  · intro e
    rw [add_eq_zero_iff_eq_neg] at e
    exact h (Or.inr (e ▸ hb))
end ar
section proj
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W] (j : Qb →+* Ql l)
  (Z : Qb → (W →ₗ[Ql l] W))
end proj
section core
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys₂ l n u L D P) {Z : Qb → (W →ₗ[Ql l] W)}
  (hN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (h1 : Z 1 = LinearMap.id)
  (hm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
  {Lz : ZMod (M + 1) → Submodule (Ql l) W}
  (a2 : ∀ b v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v →
    (∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v) → v ∈ Lz b)
include hs in
theorem EZ₂ {G : W →ₗ[Ql l] W} (hG : Nrm l n u D P 1 G) (a : Fin (M + 1) → ℕ) :
    G ∘ₗ CharacterProjector l j a D = CharacterProjector l j a D ∘ₗ G := by
  have : Fact (1 < M + 1) := ⟨by have := hs.par.three; omega⟩
  rw [DworkFibreLabels.characterAverage_eq_smul_sum, LinearMap.comp_smul, LinearMap.smul_comp, DworkFibreLabels.comp_sum', DworkFibreLabels.sum_comp']
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hG.2 ξ (DworkFibreLabels.mem_HF.1 hξ)]
  simp [ZMod.val_one]
include hs hN a2 hm in
theorem pj_mem_Lz_of_EG_fixed {x : W} (hx : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D x = x) (b : ZMod (M + 1)) : pj j Z b x ∈ Lz b := by
  refine a2 b _ ?_ fun z hz => rootOfUnityProjector_eigenvector j Z hm b hz x
  have : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (Z z v) = Z z (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v) :=
    fun z hz v => (LinearMap.congr_fun (EZ₂ j hs (hN z hz) _) v).symm
  rw [rootOfUnityProjector_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_smul, this z (DworkFibreLabels.T_mem.1 hz), hx]
include hs hN h1 hm a2 in
theorem vanish₂ (a0 : ∀ b, Lz b = ⊥) : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D = 0 := by
  obtain ⟨e1, -⟩ := eigenProjectorBasicFacts_rankTwo l j hs
  refine LinearMap.ext fun y => ?_
  have hx : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y) = CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y :=
    LinearMap.congr_fun e1 y
  rw [LinearMap.zero_apply, ← sum_rootOfUnityProjector j Z h1 (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := pj_mem_Lz_of_EG_fixed j hs hN hm a2 hx b
  rwa [a0 b, Submodule.mem_bot] at this
include hs hN h1 hm a2 in
theorem core₂ (a1 : ∀ b, ∀ v ∈ Lz b, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v)
    (a3 : ∀ b, DworkFamily.MemPowersMod (M + 1) n u (-b) → Module.finrank (Ql l) (Lz b) = 1)
    (a4 : ∀ b, ¬ DworkFamily.MemPowersMod (M + 1) n u (-b) → Lz b = ⊥) :
    Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hP := hs.par
  obtain ⟨e1, -, -, e4, -⟩ := eigenProjectorBasicFacts_rankTwo l j hs
  set E := CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D with hE
  set S := SumOverPowers l n u P with hS
  have hv : ∀ m : Fin n, ∃ v ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), v ≠ 0 ∧
      ∀ w ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), ∃ c : Ql l, c • v = w := by
    intro m
    obtain ⟨v, h0, hv⟩ := finrank_eq_one_iff'.1 (a3 (-(u : ZMod (M + 1)) ^ m.val) ⟨m.val, m.2, by simp⟩)
    refine ⟨v, v.2, fun e => h0 (Subtype.ext e), fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose v vL v0 vs using hv
  obtain ⟨ζ, hζ⟩ := DworkFibreLabels.prim M
  have hζ1 : ζ ^ (M + 1) = 1 := hζ.pow_eq_one
  have hω : IsPrimitiveRoot (j ζ) (M + 1) := hζ.map_of_injective j.injective
  have li : LinearIndependent (Ql l) v := by
    refine Module.End.eigenvectors_linearIndependent' (Z ζ)
      (fun m : Fin n => (j ζ ^ (-(u : ZMod (M + 1)) ^ m.val).val)⁻¹) ?_ v fun m => ?_
    · intro m m' e
      have e2 := hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (inv_injective e)
      have e3 := neg_injective (ZMod.val_injective _ e2)
      exact Fin.ext (pow_inj₂ hP (Finset.mem_coe.2 (Finset.mem_range.2 m.2)) (Finset.mem_coe.2 (Finset.mem_range.2 m'.2)) e3)
    · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ((a1 _ _ (vL m)).2 ζ hζ1), v0 m⟩
  have fixv : ∀ m, E (v m) = v m := fun m => (a1 _ _ (vL m)).1
  have sp : ∀ x, E x = x → x ∈ Submodule.span (Ql l) (Set.range v) := by
    intro x hx
    rw [← sum_rootOfUnityProjector j Z h1 x]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hb := pj_mem_Lz_of_EG_fixed j hs hN hm a2 hx b
    by_cases hA : DworkFamily.MemPowersMod (M + 1) n u (-b)
    · obtain ⟨i, hi, e⟩ := hA
      have e' : b = -(u : ZMod (M + 1)) ^ (⟨i, hi⟩ : Fin n).val := by rw [← e, neg_neg]
      rw [e'] at hb ⊢
      obtain ⟨c, hc⟩ := vs _ _ hb
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [a4 b hA, Submodule.mem_bot] at hb
      rw [hb]
      exact Submodule.zero_mem _
  have liS : LinearIndependent (Ql l) (S ∘ v) := by
    refine LinearIndependent.of_comp E ?_
    have : (E ∘ S ∘ v) = v := funext fun m => e4 _ (fixv m)
    rw [show (⇑E ∘ ⇑S ∘ v) = v from this]
    exact li
  have eq : SymmetrisedEigenspace l j n u D P = Submodule.span (Ql l) (Set.range (S ∘ v)) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : E y ∈ Submodule.span (Ql l) (Set.range v) := sp _ (LinearMap.congr_fun e1 y)
      rw [Set.range_comp, ← Submodule.map_span]
      exact ⟨_, hy, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨v m, by show S (E (v m)) = S (v m); rw [fixv m]⟩
  refine ⟨by rw [eq, finrank_span_eq_card liS, Fintype.card_fin], fun m hmn => ?_⟩
  refine ⟨S (v ⟨m, hmn⟩), by rw [eq]; exact Submodule.subset_span ⟨_, rfl⟩, liS.ne_zero (⟨m, hmn⟩ : Fin n), fun z hz => ?_⟩
  have cs : ∀ w, Z z (S w) = S (Z z w) := by
    intro w
    simp only [hS, SumOverPowers, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact LinearMap.congr_fun ((hN z hz).1 _ ⟨i, Finset.mem_range.1 hi, rfl⟩) w
  have hjz : j z ^ (M + 1) = 1 := by rw [← map_pow, hz, map_one]
  rw [cs, (a1 _ _ (vL ⟨m, hmn⟩)).2 z hz, map_smul]
  congr 1
  exact inv_eq_of_mul_eq_one_right (pow_zmod_val_neg_mul hjz _)
end core
end FermatFibreRanks
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatFibreRanks
open DworkFibreRepresentation DworkSubstitutionScaling
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)
variable {c : Qb} {r : ℕ}
theorem mem_LZ_iff (hs : Sys₂ l n u (Lat l (geometricDworkFibre hM n u c 0) r) (FibreDiagonalOperators hM n u c 0 r) (FibrePermutationOperators hM n u c 0 r)) (b : ZMod (M + 1))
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
    obtain ⟨-, -, e3, -⟩ := eigenProjectorBasicFacts_rankTwo l j hs
    have hd : pb l ((fA hM n u c 0).h (hH ξ)) r v = (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ))⁻¹ • v := by
      have := LinearMap.congr_fun (e3 _ hm) v
      rw [LinearMap.comp_apply, e, LinearMap.smul_apply, e] at this
      exact this
    have hc : diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ) = diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
      rw [DworkFibreLabels.diagonalCharacter_mul₂, character_labelNat_up_eq_one, mul_one]
    rw [substitution_eq_diagonal_comp_scaling hM hξ, (pullback_lattice_statement l).2.1, LinearMap.comp_apply, hz _ (w_pow hξ), map_smul, hd, hc, smul_smul, mul_inv, mul_comm]
theorem fermat_eigenspace_vanishing_rank_two (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (b : ZMod (M + 1)) :
    ((∀ k, ab M n u b k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1)) = 1) ∧
    ((∃ k, ab M n u b k = 0) → DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1) = ⊥) ∧
    ∀ r, r ≠ M - 1 → DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) r = ⊥ :=
  hF (M + 1) M (Nat.succ_pos _) hl hM (iq hM n u 1 0) (hyp1 hM) (ab M n u b) (sum_ab₂ hP b) (ab_ne₂ hP b)
theorem finrank_fermat_eigenspace_rank_two (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) :
    Module.finrank (Ql l) (SymmetrisedEigenspace l j n u (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1))) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)), v ≠ 0 ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v =
        (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hs := sys₂ (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq₂ l hM n u 1 hP (M - 1)
  exact core₂ j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) (M - 1))
    (fun b v e hz => (mem_LZ_iff hM j hs b v).2 ⟨e, hz⟩) (fun b v hv => (mem_LZ_iff hM j hs b v).1 hv)
    (fun b hb => (fermat_eigenspace_vanishing_rank_two hM j hP hl hF b).1 (ab_all₂ hP hb)) (fun b hb => (fermat_eigenspace_vanishing_rank_two hM j hP hl hF b).2.1 (ab_ex hb))
theorem vanish1₂ (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (hr : r ≠ M - 1) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 r) = 0 := by
  have hs := sys₂ (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 r
  obtain ⟨z1, z2, z3, -⟩ := zq₂ l hM n u 1 hP r
  exact vanish₂ j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace l j (iq hM n u 1 0) (ab M n u b) r)
    (fun b v e hz => (mem_LZ_iff hM j hs b v).2 ⟨e, hz⟩) fun b => (fermat_eigenspace_vanishing_rank_two hM j hP hl hF b).2.2 r hr
def pullbackLinearEquiv (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l e r) (pb l (inv e) r)
    (by rw [← (h.pl l).2.1, IsIso.hom_inv_id, (h.pl l).1])
    (by rw [← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1])
theorem pbE_apply₂ (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pullbackLinearEquiv (l := l) h e r v = pb l e r v := rfl
theorem pbE_mem_lattice (h : Hy₂) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pullbackLinearEquiv (l := l) h e r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun hv => ?_, fun hv => (h.pl l).2.2 e r v hv⟩
  have := (h.pl l).2.2 (inv e) r _ hv
  rwa [pbE_apply₂, ← LinearMap.comp_apply, ← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1, LinearMap.id_apply] at this
theorem pb_pb_eq_of_comp_eq (h : Hy₂) {X Y Y' Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (e : a ≫ b = c ≫ d)
    (r : ℕ) (v : V l Z r) : pb l a r (pb l b r v) = pb l c r (pb l d r v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, ← (h.pl l).2.1, e]
theorem exists_fermat_fibre_iso_rank_two {γ : Qb} (hγ : γ ^ (M + 1) = c) (hP : DworkFamily.Par₂ (M + 1) n u) (hc : c ≠ 0) :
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
    obtain ⟨e, a, b, p, -, d, -⟩ := fibre_scaling_iso_incl_rank_two hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
    exact ⟨e, a, b, p, d rfl⟩
  exact key 1 0 e1 e2
end FermatFibreRanks
open DworkFibreRepresentation FermatFibreRanks
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}
theorem fermatFibreRankVanishing_of_not_dvd (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) : T.FermatFibreRankVanishing l hM n u j :=
  ⟨(finrank_fermat_eigenspace_rank_two hM j h hP hl hF).1, fun _ hr => vanish1₂ hM j h hP hl hF hr⟩
theorem eig₂ (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks l j) (hD : T.SmoothDworkFibreRank l hM n u j)
    (h8 : T.ScalingEigenbasisInclRankTwo) : T.ScalingEigenbasisExists l hM n u j := by
  intro c hc
  have ht : (0 : Qb) ^ (M + 1) ≠ c := by
    rw [zero_pow (Nat.succ_ne_zero _)]
    exact hc.symm
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos M)
  obtain ⟨e, hi, eh, ep, ed⟩ := exists_fermat_fibre_iso_rank_two hM hγ hP hc
  obtain ⟨z1, z2, z3, -⟩ := zq₂ l hM n u c hP (M - 1)
  have hs := sys₂ (l := l) (c := c) (τ := 0) hM h hP hl hc ht (M - 1)
  have tr := (symmetrySystemTransport_holds l (n := n) (u := u) (L := Lat l (geometricDworkFibre hM n u 1 0) (M - 1)) (L' := Lat l (geometricDworkFibre hM n u c 0) (M - 1))
    (D := FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (P := FibrePermutationOperators (l := l) hM n u 1 0 (M - 1))
    (D' := FibreDiagonalOperators (l := l) hM n u c 0 (M - 1)) (P' := FibrePermutationOperators (l := l) hM n u c 0 (M - 1)) j (pullbackLinearEquiv (l := l) h e (M - 1))
    (fun v => pbE_mem_lattice h e _ v)
    (fun ξ hξ v => pb_pb_eq_of_comp_eq h (eh ξ hξ).symm _ v)
    (fun b hb v => pb_pb_eq_of_comp_eq h (ep b (DworkPullbackFunctoriality.unit_of_inA₂ hP hb)).symm _ v)).1
  obtain ⟨b, hb⟩ := h8 l j (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) hs z1 z2 z3
    (fun z _ v hv => (h.pl l).2.2 _ _ v hv) (hD c 0 hc ht).1 (fun m hm => by
      obtain ⟨v, hv, h0, hz⟩ := (finrank_fermat_eigenspace_rank_two hM j h hP hl hF).2 m hm
      refine ⟨pullbackLinearEquiv (l := l) h e (M - 1) v, (tr v).2 hv, fun e0 => h0 ((pullbackLinearEquiv (l := l) h e (M - 1)).map_eq_zero_iff.1 e0),
        fun z hz1 => ?_⟩
      rw [pbE_apply₂, pb_pb_eq_of_comp_eq h (ed z hz1).symm, hz z hz1, map_smul])
  exact ⟨b, hb⟩
theorem fermatFibre_pairing_of_eigenbasis (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (_hD : T.SmoothDworkFibreRank l hM n u j)
    (hE : T.ScalingEigenbasisExists l hM n u j) : T.ZeroFibreRootsOfUnityDiagonal l hM n u j := by
  have hb := hE 1 one_ne_zero
  have hbE := hb.choose_spec
  have hfm : ∀ T, fm l hM n u j 1 0 T = mxB l hb.choose T := fun T => by
    unfold fm mat mxO bs
    rw [dif_pos hb]
    rfl
  set b := hb.choose
  have hs := sys₂ (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq₂ l hM n u 1 hP (M - 1)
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
  have li := ((symmetrisedLatticeFree_rankTwo l j hs).2 b).1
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
end
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace FermatFibreFormula
open DworkFibreRepresentation
theorem pow_inj'₂ {N n u : ℕ} (hP : DworkFamily.Par₂ N n u) {i i' : ℕ} (hi : i < n) (hi' : i' < n)
    (e : (u : ZMod N) ^ i = (u : ZMod N) ^ i') : i = i' := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [hP.ord]; exact hP.np.pos
  have hf : IsOfFinOrder (u : ZMod N) := orderOf_pos_iff.1 h0
  obtain ⟨U, hU⟩ := hf.isUnit
  have ho : orderOf U = n := by rw [← orderOf_units, hU, hP.ord]
  have e' : U ^ i = U ^ i' := Units.ext (by simpa [hU] using e)
  exact pow_injOn_Iio_orderOf (by simpa [ho] using hi) (by simpa [ho] using hi') e'
section ab
variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W}
structure Ab₂ (j : Qb →+* Ql l) (N n u : ℕ) (k k' : Fld) (b : Module.Basis (Fin n) (Ol l) L)
    (Op : G → (W →ₗ[Ql l] W)) (Z : Qb → (W →ₗ[Ql l] W)) : Prop where
  h4 : T.LatticeMatrixMultiplicativity
  par : DworkFamily.Par₂ N n u
  li : ∀ b' : Module.Basis (Fin n) (Ol l) L, LinearIndependent (Ql l) (fun i => (b' i : W))
  eig : ∀ z : Qb, z ^ N = 1 → ∀ m : Fin n, Z z (b m : W) = (j z ^ ((u : ZMod N) ^ m.val).val) • (b m : W)
  mul : ∀ g ∈ Gal k, ∀ g' ∈ Gal k, Op (g * g') = Op g ∘ₗ Op g'
  st : ∀ g ∈ Gal k, Stab l L (Op g)
  tz : ∀ g ∈ Gal k, ∀ z : Qb, z ^ N = 1 → Op g ∘ₗ Z z = Z (g z) ∘ₗ Op g
  om : ∀ g ∈ Gal k, ∃ s, DworkFamily.MemPowersMod N n u s ∧ DworkFamily.ActsOnRootsOfUnityByPow N g s
  fix : ∀ g, g ∈ Gal k' ↔ g ∈ Gal k ∧ ∀ z : Qb, z ^ N = 1 → g z = z
variable {j : Qb →+* Ql l} {N n u : ℕ} {k k' : Fld} {b : Module.Basis (Fin n) (Ol l) L}
  {Op : G → (W →ₗ[Ql l] W)} {Z : Qb → (W →ₗ[Ql l] W)}
theorem Ab₂.N1 (A : Ab₂ j N n u k k' b Op Z) : 1 < N := by have := A.par.three; omega
theorem Ab₂.col (A : Ab₂ j N n u k k' b Op Z) {g : G} (hg : g ∈ Gal k) {s : ZMod N} (hs : DworkFamily.ActsOnRootsOfUnityByPow N g s) (q i : Fin n)
    (h : s * (u : ZMod N) ^ i.val ≠ (u : ZMod N) ^ q.val) : (mxB l b (Op g)).val i q = 0 := by
  have hN := A.N1
  have : NeZero N := ⟨by omega⟩
  obtain ⟨z, hz⟩ := prim (N := N) (by omega)
  have hz1 : z ^ N = 1 := hz.pow_eq_one
  have hgz : (g z) ^ N = 1 := by rw [← map_pow, hz1, map_one]
  have ex := ((A.h4 l b b).2.2.1 (Op g) (A.st g hg) q)
  have e1 := LinearMap.congr_fun (A.tz g hg z hz1) (b q : W)
  simp only [LinearMap.comp_apply] at e1
  rw [A.eig z hz1 q, map_smul, ex, map_sum, Finset.smul_sum] at e1
  simp only [map_smul, A.eig _ hgz, smul_smul] at e1
  have e2 := coef_eq (A.li b) e1 i
  have hy : IsPrimitiveRoot (j z) N := hz.map_of_injective j.injective
  have hy1 := hy.pow_eq_one
  by_contra hne
  have hne' : (((mxB l b (Op g)).val i q : Ol l) : Ql l) ≠ 0 := fun e => hne (Subtype.ext e)
  rw [mul_comm (j z ^ _)] at e2
  have e3 := mul_left_cancel₀ hne' e2
  rw [hs z hz1, map_pow, ← pow_mul, val_mul_pow hy1] at e3
  exact h (val_inj hy e3).symm
theorem Ab₂.Op_basis_eq_unit_smul (A : Ab₂ j N n u k k' b Op Z) {g : G} (hg : g ∈ Gal k) {s : ZMod N} (hs : DworkFamily.ActsOnRootsOfUnityByPow N g s) (hu : IsUnit s)
    (q k₀ : Fin n) (h : s * (u : ZMod N) ^ k₀.val = (u : ZMod N) ^ q.val) :
    ∃ t : (Ol l)ˣ, (t : Ol l) = (mxB l b (Op g)).val k₀ q ∧ Op g (b q : W) = ((t : Ol l) : Ql l) • (b k₀ : W) := by
  have hz : ∀ i, i ≠ k₀ → (mxB l b (Op g)).val i q = 0 := fun i hi => A.col hg hs q i fun e => hi (Fin.ext
    (pow_inj'₂ A.par i.2 k₀.2 (hu.mul_left_cancel (e.trans h.symm))))
  obtain ⟨t, ht⟩ := unit_col _ k₀ q hz
  refine ⟨t, ht, ?_⟩
  rw [(A.h4 l b b).2.2.1 (Op g) (A.st g hg) q, Finset.sum_eq_single k₀ (fun i _ hi => by rw [hz i hi]; simp) (by simp), ht]
theorem Ab₂.char (A : Ab₂ j N n u k k' b Op Z) (i0 : Fin n) : ∃ θ : G → (Ol l)ˣ, ∀ g ∈ Gal k',
    (θ g : Ol l) = (mxB l b (Op g)).val i0 i0 ∧ Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W) := by
  have : ∀ g, ∃ t : (Ol l)ˣ, g ∈ Gal k' →
      (t : Ol l) = (mxB l b (Op g)).val i0 i0 ∧ Op g (b i0 : W) = ((t : Ol l) : Ql l) • (b i0 : W) := by
    intro g
    by_cases hg : g ∈ Gal k'
    · obtain ⟨h1, h2⟩ := (A.fix g).1 hg
      obtain ⟨t, ht⟩ := A.Op_basis_eq_unit_smul h1 (actsOnRootsOfUnityByPow_one A.N1 h2) isUnit_one i0 i0 (one_mul _)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose θ hθ using this
  exact ⟨θ, hθ⟩
theorem Ab₂.char_mul (A : Ab₂ j N n u k k' b Op Z) {i0 : Fin n} {θ : G → (Ol l)ˣ}
    (hθ : ∀ g ∈ Gal k', Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W)) {g g' : G} (hg : g ∈ Gal k')
    (hg' : g' ∈ Gal k') : θ (g * g') = θ g * θ g' := by
  have h1 := ((A.fix g).1 hg).1
  have h2 := ((A.fix g').1 hg').1
  have hne : (b i0 : W) ≠ 0 := (A.li b).ne_zero i0
  have e := hθ _ (mul_mem hg hg')
  rw [A.mul g h1 g' h2, LinearMap.comp_apply, hθ g' hg', map_smul, hθ g hg, smul_smul] at e
  refine Units.ext (Subtype.ext ?_)
  have := smul_left_injective (Ql l) hne e
  rw [Units.val_mul]
  simpa [mul_comm] using this.symm
theorem Ab₂.ind (A : Ab₂ j N n u k k' b Op Z) (i0 : Fin n) (h0 : i0.val = 0) {θ : G → (Ol l)ˣ}
    (hθ : ∀ g ∈ Gal k', Op g (b i0 : W) = ((θ g : Ol l) : Ql l) • (b i0 : W))
    (σ : Fin n → G) (hσ : ∀ i, σ i ∈ Gal k ∧ DworkFamily.ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∃ Wm : AutomorphyLiftingStatement.Rep n (Ol l), TensorProductLifting.IsInd k k' σ θ Wm ∧ Iso (Gal k) Wm (fun g => mxB l b (Op g)) := by
  have hN := A.N1
  have : NeZero N := ⟨by omega⟩
  have hP := A.par
  have hin : ∀ i : Fin n, DworkFamily.MemPowersMod N n u ((u : ZMod N) ^ i.val) := fun i => ⟨i.val, i.2, rfl⟩
  have hun : ∀ i : Fin n, IsUnit ((u : ZMod N) ^ i.val) := fun i => by
    obtain ⟨a, _, e⟩ := exists_memPowersMod_mul_eq_one_rankTwo hP (hin i)
    exact IsUnit.of_mul_eq_one _ e
  have hpi : ∀ i : Fin n, ∃ p : Fin n, (u : ZMod N) ^ i.val * (u : ZMod N) ^ p.val = 1 := fun i => by
    obtain ⟨a, ⟨m, hm, rfl⟩, e⟩ := exists_memPowersMod_mul_eq_one_rankTwo hP (hin i)
    exact ⟨⟨m, hm⟩, e⟩
  choose π hπ using hpi
  have hinj : Function.Injective π := fun a a' e => by
    have h1 := hπ a
    have h2 := hπ a'
    rw [← e] at h2
    have h3 : (u : ZMod N) ^ a.val = (u : ZMod N) ^ a'.val := by
      calc (u : ZMod N) ^ a.val = (u : ZMod N) ^ a.val * ((u : ZMod N) ^ a'.val * (u : ZMod N) ^ (π a).val) := by rw [h2, mul_one]
        _ = (u : ZMod N) ^ a'.val * ((u : ZMod N) ^ a.val * (u : ZMod N) ^ (π a).val) := by ring
        _ = _ := by rw [h1, mul_one]
    exact Fin.ext (pow_inj'₂ hP a.2 a'.2 h3)
  let πe : Fin n ≃ Fin n := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have hcol : ∀ i : Fin n, ∃ t : (Ol l)ˣ, Op (σ i) (b i0 : W) = ((t : Ol l) : Ql l) • (b (π i) : W) := fun i => by
    obtain ⟨t, -, ht⟩ := A.Op_basis_eq_unit_smul (hσ i).1 (hσ i).2 (hun i) i0 (π i) (by rw [hπ i, h0, pow_zero])
    exact ⟨t, ht⟩
  choose t ht using hcol
  let B : Module.Basis (Fin n) (Ol l) L := (b.reindex πe.symm).unitsSMul t
  have hB : ∀ i, (B i : W) = Op (σ i) (b i0 : W) := fun i => by
    rw [ht i]
    have : B i = t i • b (π i) := by
      simp only [B, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    rw [this]
    rfl
  refine ⟨fun g => mxB l B (Op g), fun g hg i i' => ?_, ?_⟩
  ·
    have hy : g * σ i' ∈ Gal k := mul_mem hg (hσ i').1
    obtain ⟨s, ⟨a, ha, rfl⟩, hs⟩ := A.om _ hy
    let i₀ : Fin n := ⟨a, ha⟩
    have hx : (σ i₀)⁻¹ * g * σ i' ∈ Gal k' := by
      refine (A.fix _).2 ⟨mul_mem (mul_mem (inv_mem (hσ i₀).1) hg) (hσ i').1, fun z hz => ?_⟩
      have e1 : (g * σ i') z = σ i₀ z := by rw [hs z hz, (hσ i₀).2 z hz]
      rw [mul_assoc, AlgEquiv.mul_apply, e1]
      simp
    have hxk := ((A.fix _).1 hx).1
    have e1 : Op g (B i' : W) = ((θ ((σ i₀)⁻¹ * g * σ i') : Ol l) : Ql l) • (B i₀ : W) := by
      have e2 : Op (g * σ i') = Op (σ i₀) ∘ₗ Op ((σ i₀)⁻¹ * g * σ i') := by
        rw [← A.mul _ (hσ i₀).1 _ hxk]
        congr 1
        group
      have e3 := LinearMap.congr_fun e2 (b i0 : W)
      rw [A.mul _ hg _ (hσ i').1] at e3
      simp only [LinearMap.comp_apply] at e3
      rw [hB, hB, e3, hθ _ hx, map_smul]
    have e4 := (A.h4 l B B).2.2.1 (Op g) (A.st g hg) i'
    have e5 : ∑ m, (((mxB l B (Op g)).val m i' : Ol l) : Ql l) • (B m : W) =
        ∑ m, (if m = i₀ then ((θ ((σ i₀)⁻¹ * g * σ i') : Ol l) : Ql l) else 0) • (B m : W) := by
      rw [← e4, e1]
      simp
    have e6 := coef_eq (A.li B) e5 i
    by_cases hi : i = i₀
    · subst hi
      rw [if_pos hx]
      simp only [if_true] at e6
      exact Subtype.ext e6
    · rw [if_neg hi] at e6
      rw [if_neg, show ((mxB l B (Op g)).val i i' : Ol l) = 0 from Subtype.ext e6]
      intro hc
      obtain ⟨z, hz⟩ := prim (N := N) (by omega)
      have hz1 := hz.pow_eq_one
      have e7 := ((A.fix _).1 hc).2 z hz1
      have e8 : (g * σ i') z = σ i z := by
        rw [mul_assoc, AlgEquiv.mul_apply] at e7
        have := congrArg (σ i) e7
        simpa using this
      rw [hs z hz1, (hσ i).2 z hz1] at e8
      exact hi (Fin.ext (pow_inj'₂ hP ha i.2 (val_inj hz e8)).symm)
  · obtain ⟨X, hX⟩ := (A.h4 l B b).2.2.2 (LinearEquiv.refl _ _) (fun v => Iff.rfl)
    exact ⟨X, fun g hg => hX (Op g) (Op g) (A.st g hg) fun v => rfl⟩
end ab
end FermatFibreFormula
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatFibreFormula
open DworkFibreRepresentation DworkSubstitutionScaling
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M)
theorem exists_equivariant_fibre_iso_incl_rank_two (n u : ℕ) {c γ : Qb} (hP : DworkFamily.Par₂ (M + 1) n u) (hc : c ≠ 0) (hγ : γ ^ (M + 1) = c) :
    ∃ e : geometricDworkFibre hM n u c 0 ⟶ geometricDworkFibre hM n u 1 0, IsIso e ∧
      (∀ ξ ∈ DiagonalProductOneGroup M, e ≫ (fA hM n u 1 0).h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u 1 0).p b = (fA hM n u c 0).p b ≫ e) ∧
      (∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u 1 0).d z = (fA hM n u c 0).d z ≫ e) ∧
      ∀ g ∈ Gal (k0 (M := M) n u c 0), g ∈ Gal (k0 (M := M) n u 1 0) →
        gm hM n u c 0 g ≫ e = e ≫ (fA hM n u 1 0).d (γ⁻¹ / g γ⁻¹) ≫ gm hM n u 1 0 g := by
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have h1 : c * γ⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hγ, mul_inv_cancel₀ hc]
  have h2 : (0 : Qb) * γ⁻¹ = 0 := zero_mul _
  have X := fibre_scaling_iso_incl_rank_two hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
  rw [h1, h2] at X
  obtain ⟨e, a1, a2, a3, -, a5, a6⟩ := X
  exact ⟨e, a1, a2, a3, a5 rfl, a6 rfl⟩
variable (n u)
variable {n u} (j : Qb →+* Ql l)
theorem sum_aF_eq_zero (hP : DworkFamily.Par₂ (M + 1) n u) : ∑ k, fermatEigenlineExponents M n u k = 0 := by
  have : ∑ k : Fin (M + 1), DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) = 0 := DworkFamily.M.TwistedCountIntegrality.sum_fin₂ hP
  simp only [fermatEigenlineExponents, Finset.sum_add_distrib, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp
theorem aF_ne_zero (hP : DworkFamily.Par₂ (M + 1) n u) (k : Fin (M + 1)) : fermatEigenlineExponents M n u k ≠ 0 := by
  have h3 := hP.three
  have : Fact (1 < M + 1) := ⟨by omega⟩
  intro e
  have e1 : DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) = 1 := by linear_combination e
  unfold DworkFamily.lab at e1
  split_ifs at e1 with h
  · exact zero_ne_one e1
  · exact h (Or.inr ⟨0, hP.np.pos, by rw [e1, pow_zero]⟩)
theorem mem_LZ_of_exponent_one (hs : Sys₂ l n u (Lat l (geometricDworkFibre hM n u 1 0) (M - 1)) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1)))
    {v : V l (geometricDworkFibre hM n u 1 0) (M - 1)} (hE : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v = v)
    (hZ : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v) :
    v ∈ DiagonalEigenspace l j (iq hM n u 1 0) (fermatEigenlineExponents M n u) (M - 1) := by
  intro ξ hx
  obtain ⟨ξH, hH, h1, h2⟩ := exists_substitution_eq_diagonal_comp_scaling n u hM (c := 1) hx
  have hw1 : (∏ k, ξ k) ^ (M + 1) = 1 := by rw [← Finset.prod_pow]; simp [hx]
  rw [h2, (pullback_lattice_statement l).2.1, LinearMap.comp_apply, hZ _ hw1, map_smul]
  have e1 := LinearMap.congr_fun ((eigenProjectorBasicFacts_rankTwo l j hs).2.2.1 ξH hH) v
  simp only [LinearMap.comp_apply, hE, LinearMap.smul_apply] at e1
  have e2 : pb l ((fA hM n u 1 0).h ξH) (M - 1) v = _ := e1
  rw [e2, character_labelNat_eq_prod_fermatExponent j (by omega) hx h1, smul_smul]
  have hw0 : j (∏ k, ξ k) ≠ 0 := fun e => by
    have := congrArg j hw1
    rw [map_pow, e, zero_pow (Nat.succ_ne_zero _), map_one] at this
    exact zero_ne_one this
  congr 1
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
theorem z_E₂ (hP : DworkFamily.Par₂ (M + 1) n u) {z : Qb} (hz : z ^ (M + 1) = 1) (v : V l (geometricDworkFibre hM n u 1 0) (M - 1)) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) (pb l ((fA hM n u 1 0).d z) (M - 1) v) =
      pb l ((fA hM n u 1 0).d z) (M - 1) (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v) := by
  have hq := zq₂ l hM n u 1 hP (M - 1)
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
theorem galois_action_eigenline_eq_jacobi_character (h : Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J)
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
  have hs1 := sys₂ (l := l) hM (n := n) (u := u) h hP hl (c := 1) (τ := 0) one_ne_zero (zero_ne one_ne_zero) (M - 1)
  obtain ⟨e, hi, eh, ep, ed, eg⟩ := exists_equivariant_fibre_iso_incl_rank_two hM n u hP hc hγ
  have hD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, FibreDiagonalOperators (l := l) hM n u c 0 (M - 1) ξ (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1) ξ v) := fun ξ hξ v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (eh ξ hξ)) v).symm
  have hPp : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, FibrePermutationOperators (l := l) hM n u c 0 (M - 1) b (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibrePermutationOperators (l := l) hM n u 1 0 (M - 1) b v) := fun b hb v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ep b (DworkPullbackFunctoriality.unit_of_inA₂ hP hb))) v).symm
  have h9 := symmetrySystemTransport_holds l j (pbE (l := l) e (M - 1)) (fun v => pullbackEquiv_mem_lattice_of_isIso e (M - 1) v) hD hPp
  obtain ⟨v, rfl⟩ := (pbE (l := l) e (M - 1)).surjective b₀
  have hv := (h9.2 v).1 hb
  obtain ⟨w, hwL, hEw, hSw⟩ := ((eigenProjectorBasicFacts_rankTwo l j hs1).2.2.2.2 v).1 hv
  have hEv : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperators (l := l) hM n u 1 0 (M - 1)) v = w := by
    rw [← hSw]
    exact (eigenProjectorBasicFacts_rankTwo l j hs1).2.2.2.1 w hEw
  have hZv : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v := fun z h1 => by
    apply (pbE (l := l) e (M - 1)).injective
    rw [map_smul, ← hz z h1]
    exact LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ed z h1)) v
  have hZw : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) w = j z • w := fun z h1 => by
    rw [← hEv, ← z_E₂ hM j hP h1, hZv z h1, map_smul]
  have hlz := mem_LZ_of_exponent_one hM j hs1 hEw hZw
  have hH : Hyp M (fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb))) (iq hM n u 1 0) := dworkForm_one_zero_eq_diagonalForm (M := M) ▸ iqH hM n u 1 0
  have ht := hJ (M + 1) M (by omega) hl hM (iq hM n u 1 0) (fermatEigenlineExponents M n u) g (gm hM n u 1 0 g) hH (sum_aF_eq_zero hP) (aF_ne_zero hP) hgc
    ((coefficient_action_incl_rank_two l hM n u 1 0 hP).1 g hg1) w hlz
  have h3 : 1 < M + 1 := by omega
  have Nr := (coefficient_action_incl_rank_two l hM n u 1 0 hP).2.2.2 g hg1 1 (actsOnRootsOfUnityByPow_one h3 hgc') (M - 1)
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
theorem fermat_fibre_jacobi_sum_rank_two (h : DworkFibreRepresentation.Hy₂) (hP : DworkFamily.Par₂ (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.SmoothDworkFibreRank l hM n u j)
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
  have hss := sys₂ (l := l) hM (n := n) (u := u) h hP hl hc ht (M - 1)
  have A : Ab₂ j (M + 1) n u k (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) b (fun g => FibreGaloisOperator (l := l) hM n u c 0 (M - 1) g)
      (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) :=
    { h4 := h.l4
      par := hP
      li := fun b' => ((symmetrisedLatticeFree_rankTwo l j hss).2 b').1
      eig := hb
      mul := fun g hg g' hg' => by
        simp only [FibreGaloisOperator]
        rw [(coefficient_action_incl_rank_two l hM n u c 0 hP).2.1 g (hkk hg) g' (hkk hg'), (pullback_lattice_statement l).2.1]
      st := fun g hg => by
        obtain ⟨_, _, _, _, _, hs, _⟩ := gal_act₂ (l := l) (n := n) (u := u) hM j h hP hl hc ht (hkk hg)
        exact hs
      tz := fun g hg z hz => (zq₂ l hM n u c hP (M - 1)).2.2.2 g (hkk hg) z hz
      om := fun g hg => base_field_acts_through_subgroup _ _ _ hP g (mem_Gal.2 fun x hx => mem_Gal.1 hg x (hk hx))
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
    have e1 := galois_action_eigenline_eq_jacobi_character hM j h hP hl J hJ hk hck hc hγ (b i0).2 hz hg
    have e2 := (hθ g hg).2.symm.trans e1
    rw [ZMod.val_one, pow_one]
    exact smul_left_injective (Ql l) hne e2
  · obtain ⟨Wm, h1, X, hX⟩ := A.ind i0 rfl (fun g hg => (hθ g hg).2) σ hσ
    exact ⟨Wm, h1, X, fun g hg => by rw [hR]; exact hX g hg⟩
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkEigenspaceBasics
open DworkFibreRepresentation
section grp
variable {M n u : ℕ}
theorem memPowersMod_pow (p : DworkFamily.Par₂ (M + 1) n u) (i : ℕ) : DworkFamily.MemPowersMod (M + 1) n u ((u : ZMod (M + 1)) ^ i) :=
  ⟨i % n, Nat.mod_lt _ p.np.pos, by rw [← p.ord, pow_mod_orderOf]⟩
theorem memPowersMod_mul_succ (p : DworkFamily.Par₂ (M + 1) n u) {b b' : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b)
    (hb' : DworkFamily.MemPowersMod (M + 1) n u b') : DworkFamily.MemPowersMod (M + 1) n u (b * b') := by
  obtain ⟨i, -, rfl⟩ := hb
  obtain ⟨i', -, rfl⟩ := hb'
  rw [← pow_add]
  exact memPowersMod_pow p _
theorem memPowersMod_of_mul_eq_one₃ (p : DworkFamily.Par₂ (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (h : s * s' = 1) :
    DworkFamily.MemPowersMod (M + 1) n u s' := by
  obtain ⟨i, hi, rfl⟩ := hs
  have h1 : (u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi.le, ← p.ord, pow_orderOf_eq_one]
  have h2 : s' = (u : ZMod (M + 1)) ^ (n - i) := by
    calc s' = ((u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i) * s' := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  rw [h2]
  exact memPowersMod_pow p _
theorem mul_lab_eq_lab_mul_of_mul_eq_one (p : DworkFamily.Par₂ (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) (k : ZMod (M + 1)) :
    s' * DworkFamily.lab (M + 1) n u k = DworkFamily.lab (M + 1) n u (s' * k) := by
  have hk1 : k = s * (s' * k) := by rw [← mul_assoc, h, one_mul]
  unfold DworkFamily.lab
  by_cases hk : k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u k
  · have hk' : s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k) :=
      hk.imp (fun h0 => by rw [h0, mul_zero]) (memPowersMod_mul_succ p hs')
    rw [if_pos hk, if_pos hk', mul_zero]
  · have hk' : ¬ (s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k)) := fun h' =>
      hk (h'.imp (fun h0 => by rw [hk1, h0, mul_zero]) (fun h0 => by rw [hk1]; exact memPowersMod_mul_succ p hs h0))
    rw [if_neg hk, if_neg hk']
end grp
section chi
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} (j : Qb →+* Ql l)
theorem chv_perm_pow_eq_chv (p : DworkFamily.Par₂ (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val) = diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have hu : IsUnit s' := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
  unfold diagonalCharacterValue
  rw [← Equiv.prod_comp (pm M s') (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, ← pow_mul]
  refine pow_congr' (N := M + 1) (by rw [← map_pow, hξ.1, map_one]) ?_
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, labelNat_cast_eq_label_zc, labelNat_cast_eq_label_zc, mul_lab_eq_lab_mul_of_mul_eq_one p hs hs' h, zc_mulPerm hu]
variable {W : Type} [AddCommGroup W] [Module (Ql l) W]
end chi
end DworkEigenspaceBasics
end DworkFamily.G
end
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkEigenspaceBasics
open DworkFibreRepresentation
section tr
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m : ℕ}
end tr
section main
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l)
theorem T_eig₂ (hS : Sys₂ l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) {w : W} (hw : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G w)) = P s' (G w) := by
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one₃ p hs hss
  refine E_fix l j _ D fun ξ hξ => ?_
  have hξ' : (fun k => ξ (pm M s' k)) ∈ DiagonalProductOneGroup M := hg_perm hξ (pm M s')
  have hζ : (fun k => ξ (pm M s' k) ^ s'.val) ∈ DiagonalProductOneGroup M := hg_pow hξ' _
  have h1 : D ξ (P s' (G w)) = P s' (D (fun k => ξ (pm M s' k)) (G w)) :=
    LinearMap.congr_fun (hS.PD s' hs' ξ hξ) (G w)
  have h2 : (fun k => (ξ (pm M s' k) ^ s'.val) ^ s.val) = fun k => ξ (pm M s' k) := by
    funext k
    rw [← pow_mul]
    conv_rhs => rw [← pow_one (ξ (pm M s' k))]
    refine pow_congr' (N := M + 1) (hξ.1 _) ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, hss, Nat.cast_one]
  have h3 : G (D (fun k => ξ (pm M s' k) ^ s'.val) w) = D (fun k => ξ (pm M s' k)) (G w) := by
    have := LinearMap.congr_fun (hN.2 _ hζ) w
    simp only [LinearMap.comp_apply] at this
    rw [h2] at this
    exact this
  have h4 : D (fun k => ξ (pm M s' k) ^ s'.val) w =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val))⁻¹ • w := by
    have := LinearMap.congr_fun (hE3 _ hζ) w
    rw [LinearMap.comp_apply, hw, LinearMap.smul_apply, hw] at this
    exact this
  rw [h1, ← h3, h4, map_smul, map_smul, chv_perm_pow_eq_chv l j p hs hs' hss hξ]
theorem S_P₂ (hS : Sys₂ l n u L D P) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) (x : W) :
    SumOverPowers l n u P (P b x) = SumOverPowers l n u P x := by
  obtain ⟨i, -, rfl⟩ := hb
  have p := hS.par
  unfold SumOverPowers
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : ∀ m, P ((u : ZMod (M + 1)) ^ m) (P ((u : ZMod (M + 1)) ^ i) x) = P ((u : ZMod (M + 1)) ^ (m + i)) x :=
    fun m => by
      rw [pow_add, hS.Pm _ _ (memPowersMod_pow p m) (memPowersMod_pow p i)]
      rfl
  simp only [h1]
  refine sum_shift (fun m => P ((u : ZMod (M + 1)) ^ m) x) (fun m => ?_) i
  have h2 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← p.ord, pow_orderOf_eq_one]
  simp only [pow_add, h2, mul_one]
theorem G_S₂ (hS : Sys₂ l n u L D P) {s : ZMod (M + 1)} {G : W →ₗ[Ql l] W} (hN : Nrm l n u D P s G) (x : W) :
    G (SumOverPowers l n u P x) = SumOverPowers l n u P (G x) := by
  unfold SumOverPowers
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => LinearMap.congr_fun (hN.1 _ (memPowersMod_pow hS.par m)) x
theorem map_mem_LSG (hS : Sys₂ l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
    (hE5 : ∀ v, v ∈ SymmetrisedEigenlattice l j n u L D P ↔ ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = v)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) (hGL : ∀ v ∈ L, G v ∈ L) {v : W} (hv : v ∈ SymmetrisedEigenlattice l j n u L D P) :
    G v ∈ SymmetrisedEigenlattice l j n u L D P := by
  obtain ⟨w, hwL, hw, rfl⟩ := (hE5 v).1 hv
  have hs' := memPowersMod_of_mul_eq_one₃ hS.par hs hss
  exact (hE5 _).2 ⟨P s' (G w), hS.PermMemRankTwo s' hs' _ (hGL w hwL), T_eig₂ l j hS hE3 hs hss hN hw,
    by rw [S_P₂ l hS hs', G_S₂ l hS hN]⟩
end main
end DworkEigenspaceBasics
open DworkFibreRepresentation DworkEigenspaceBasics in
theorem symmetrisedLatticeAutTrace_of_free (h1 : T.EigenProjectorBasicsInclRankTwo) (h2 : T.SymmetrisedLatticeFreeInclRankTwo) : T.SymmetrisedLatticeAutTraceInclRankTwo := by
  intro l _ M n u W _ _ L D P j s s' G G' hS hs hss hN hN' hGG' hG'G hGL hG'L
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1 l j hS
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one₃ p hs hss
  have hss' : s' * s = 1 := by rw [mul_comm]; exact hss
  have hc : ∀ v, G (G' v) = v := fun v => LinearMap.congr_fun hGG' v
  have hc' : ∀ v, G' (G v) = v := fun v => LinearMap.congr_fun hG'G v
  have hst : Stab l (SymmetrisedEigenlattice l j n u L D P) G :=
    ⟨⟨fun x y h => by rw [← hc' x, ← hc' y, h], fun y => ⟨G' y, hc y⟩⟩, fun v =>
      ⟨fun h => by
        have := map_mem_LSG l j hS i3 i5 hs' hss' hN' hG'L h
        rwa [hc'] at this, map_mem_LSG l j hS i3 i5 hs hss hN hGL⟩⟩
  refine ⟨hst, fun {m} b => ?_⟩
  obtain ⟨hli, hsp⟩ := (h2 l j hS).2 b
  have := hS.fd
  have hEE : ∀ v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v) =
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v := fun v => LinearMap.congr_fun i1 v
  have hw : ∀ i, ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = (b i : W) :=
    fun i => (i5 _).1 (b i).2
  have hEb : ∀ i, SumOverPowers l n u P (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)) = (b i : W) := fun i => by
    obtain ⟨w, -, hw1, hw2⟩ := hw i
    rw [← hw2, i4 w hw1]
  have hfix : ∀ i, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)))) =
      P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) :=
    fun i => T_eig₂ l j hS i3 hs hss hN (hEE _)
  refine trace_abs _ (SumOverPowers l n u P) (P s' ∘ₗ G) (fun i => (b i : W)) _ hEE i4 hli hsp (fun i => ?_) hEb
  have h3 : P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) =
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (G (b i : W)) := by
    conv_rhs => rw [← hEb i, G_S₂ l hS hN, ← S_P₂ l hS hs', i4 _ (hfix i)]
  rw [LinearMap.comp_apply, h3, apply_basis_eq_sum_latticeMatrix l b hst i, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rfl
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels
section arith
variable {M n u : ℕ}
theorem memPowersMod_mul₂ (h : DworkFamily.Par₂ (M + 1) n u) {a b : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hb : DworkFamily.MemPowersMod (M + 1) n u b) : DworkFamily.MemPowersMod (M + 1) n u (a * b) := by
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨k, _, rfl⟩ := hb
  refine ⟨(i + k) % n, Nat.mod_lt _ h.np.pos, ?_⟩
  rw [← pow_add, ← pow_mod_orderOf, h.ord]
theorem memPowersMod_exists_inv₂ (h : DworkFamily.Par₂ (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    ∃ b', DworkFamily.MemPowersMod (M + 1) n u b' ∧ b * b' = 1 := by
  obtain ⟨i, hi, rfl⟩ := hb
  refine ⟨(u : ZMod (M + 1)) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ h.np.pos, rfl⟩, ?_⟩
  have e : (u : ZMod (M + 1)) ^ ((n - i) % n) = (u : ZMod (M + 1)) ^ (n - i) := by
    rw [← h.ord, pow_mod_orderOf]
  rw [e, ← pow_add, Nat.add_sub_cancel' hi.le]
  have := pow_orderOf_eq_one (u : ZMod (M + 1))
  rwa [h.ord] at this
theorem lab_mul_of_memPowersMod (h : DworkFamily.Par₂ (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (k : ZMod (M + 1)) :
    DworkFamily.lab (M + 1) n u (a * k) = a * DworkFamily.lab (M + 1) n u k := by
  obtain ⟨a', ha', e⟩ := memPowersMod_exists_inv₂ h ha
  have h0 : a * k = 0 ↔ k = 0 := ⟨fun h1 => by
    have := congrArg (a' * ·) h1
    simpa [← mul_assoc, mul_comm a' a, e] using this, fun h1 => by simp [h1]⟩
  have hA : DworkFamily.MemPowersMod (M + 1) n u (a * k) ↔ DworkFamily.MemPowersMod (M + 1) n u k := ⟨fun h' => by
    have := memPowersMod_mul₂ h ha' h'
    rwa [← mul_assoc, mul_comm a' a, e, one_mul] at this, memPowersMod_mul₂ h ha⟩
  unfold DworkFamily.lab
  simp only [h0, hA]
  split_ifs <;> simp
end arith
section ops
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
variable {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
end ops
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
theorem cast_neg_mul_labF_add_labF_pm_eq_zero (hp : DworkFamily.Par₂ (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (hu : IsUnit a)
    (k : Fin (M + 1)) : (((-a).val * DworkFamily.labelNat (M + 1) n u k + DworkFamily.labelNat (M + 1) n u (pm M a k) : ℕ) : ZMod (M + 1)) = 0 := by
  rw [Nat.cast_add, Nat.cast_mul, labelNat_cast_eq_label, labelNat_cast_eq_label, DworkFibreLabels.mulPerm_val_cast hu, lab_mul_of_memPowersMod hp ha, ZMod.natCast_zmod_val]
  ring
theorem character_comp_substitutions_eq_rank_two (j : Qb →+* Ql l) (hp : DworkFamily.Par₂ (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hu : IsUnit a) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) =
      diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have key : ∀ k, j (((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) ^ DworkFamily.labelNat (M + 1) n u k =
      j (ξ (pm M a k)) ^ DworkFamily.labelNat (M + 1) n u (pm M a k) := fun k => by
    rw [← map_pow, ← map_pow, ← pow_mul]
    exact congrArg j (inv_pow_cong (hξ.1 _) (cast_neg_mul_labF_add_labF_pm_eq_zero hp ha hu k))
  unfold diagonalCharacterValue
  rw [← Equiv.prod_comp (pm M a) (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  exact Finset.prod_congr rfl fun k _ => key k
theorem lin6_core₂ {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l)
    (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l)
    (hs : Sys₂ l n u L D P) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hBD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ x) (D ξ y) = B x y)
    (hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y)
    (ha : DworkFamily.MemPowersMod (M + 1) n u a) (ht : DworkFamily.MemPowersMod (M + 1) n u t) (htt : t * t' = 1)
    (hNs : Nrm l n u D P (-a) Gs) (hs1 : Gs ∘ₗ Gs' = LinearMap.id) (hs2 : Gs' ∘ₗ Gs = LinearMap.id)
    (hN : Nrm l n u D P t G) (hG1 : G ∘ₗ G' = LinearMap.id) (hG2 : G' ∘ₗ G = LinearMap.id)
    (hBG : ∀ x y, e * B (G x) (G y) = B x y) :
    e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) := by
  have := hs.fd
  have hp := hs.par
  have tc : ∀ f g : W →ₗ[Ql l] W, LinearMap.trace (Ql l) W (f ∘ₗ g) = LinearMap.trace (Ql l) W (g ∘ₗ f) :=
    fun f g => LinearMap.trace_mul_comm _ f g
  obtain ⟨a', ha', haa⟩ := memPowersMod_exists_inv₂ hp ha
  obtain ⟨t'', ht'', e2⟩ := memPowersMod_exists_inv₂ hp ht
  have ett : t'' = t' := by
    calc t'' = t'' * (t * t') := by rw [htt, mul_one]
      _ = (t * t'') * t' := by ring
      _ = t' := by rw [e2, one_mul]
  subst ett
  have hu : IsUnit a := ⟨⟨a, a', haa, by rw [mul_comm]; exact haa⟩, rfl⟩
  have hPP : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → b * b' = 1 → P b ∘ₗ P b' = LinearMap.id :=
    fun b b' hb hb' h => by rw [← hs.Pm b b' hb hb', h, hs.P1]
  have hG'c : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → G' ∘ₗ P b = P b ∘ₗ G' := fun b hb => by
    calc G' ∘ₗ P b = G' ∘ₗ P b ∘ₗ (G ∘ₗ G') := by rw [hG1, LinearMap.comp_id]
      _ = G' ∘ₗ (P b ∘ₗ G) ∘ₗ G' := by simp only [LinearMap.comp_assoc]
      _ = (G' ∘ₗ G) ∘ₗ P b ∘ₗ G' := by rw [← hN.1 b hb]; simp only [LinearMap.comp_assoc]
      _ = P b ∘ₗ G' := by rw [hG2, LinearMap.id_comp]
  set f0 := diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) with hf0
  have hE : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D = WeightedGroupAverage D f0 := characterAverage_eq_smul_sum j _ D
  rw [hE]
  have hss : (((-a).val * (-a').val : ℕ) : ZMod (M + 1)) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_mul_neg, haa]
  have E1 : Gs' ∘ₗ WeightedGroupAverage D f0 ∘ₗ Gs = WeightedGroupAverage D (fun ξ => f0 (fun k => ξ k ^ (-a).val)) :=
    weightedGroupAverage_conj (fun ξ k => ξ k ^ (-a).val) (fun g => sum_pow hss g) Gs Gs' (fun ξ hξ => by
      rw [← hNs.2 ξ hξ, ← LinearMap.comp_assoc, hs2, LinearMap.id_comp]) f0
  set f1 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f0 (fun k => ξ k ^ (-a).val) with hf1
  have T1 : LinearMap.trace (Ql l) W (P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0) =
      LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage D f1) := by
    have hc : Gs ∘ₗ P t'' = P t'' ∘ₗ Gs := hNs.1 t'' ht''
    have e1 : P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0 = Gs ∘ₗ (P t'' ∘ₗ G ∘ₗ Gs' ∘ₗ WeightedGroupAverage D f0) := by
      calc P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0 = (P t'' ∘ₗ Gs) ∘ₗ (G ∘ₗ Gs' ∘ₗ WeightedGroupAverage D f0) := by
            simp only [LinearMap.comp_assoc]
        _ = _ := by rw [← hc]; simp only [LinearMap.comp_assoc]
    rw [e1, tc, ← E1]
    simp only [LinearMap.comp_assoc]
  have hDinv : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ⁻¹ x) y = B x (D ξ y) := fun ξ hξ x y => by
    have h1 : D ξ⁻¹ ∘ₗ D ξ = LinearMap.id := by
      rw [← hs.Dm _ (H_inv hξ) _ hξ]
      have : ξ⁻¹ * ξ = fun _ => 1 := by
        funext k
        simp [H_ne hξ k]
      rw [this, hs.D1]
    have h2 := hBD _ (H_inv hξ) x (D ξ y)
    rw [← h2, ← LinearMap.comp_apply (D ξ⁻¹) (D ξ), h1, LinearMap.id_apply]
  set f2 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f1 ξ⁻¹ with hf2
  have T2 : e * LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage D f1) =
      LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t) := by
    rw [← smul_eq_mul, ← map_smul]
    refine (trace_adj B hB _ _ fun x y => ?_).symm
    have g1 : ∀ w, G (G' w) = w := fun w => LinearMap.congr_fun hG1 w
    have p1 : ∀ w, P t'' (P t w) = w := fun w => LinearMap.congr_fun (hPP t'' t ht'' ht (by rw [mul_comm]; exact e2)) w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [weightedGroupAverage_adjoint B hDinv f1, ← hBG, g1, ← hBP t'' ht'', p1]
  have E3 : P a ∘ₗ WeightedGroupAverage D f2 ∘ₗ P a' = WeightedGroupAverage D (fun ξ => f2 (fun k => ξ (pm M a k))) :=
    weightedGroupAverage_conj (fun ξ k => ξ (pm M a k)) (fun g => sum_diagonalProductOneFinset_comp_perm (pm M a) g) (P a') (P a) (fun ξ hξ => by
      rw [← LinearMap.comp_assoc, ← hs.PD a ha ξ hξ, LinearMap.comp_assoc, hPP a a' ha ha' haa, LinearMap.comp_id]) f2
  have E4 : WeightedGroupAverage D (fun ξ => f2 (fun k => ξ (pm M a k))) = WeightedGroupAverage D f0 :=
    weightedGroupAverage_congr fun ξ hξ => character_comp_substitutions_eq_rank_two j hp ha hu hξ
  have hPt : P a' ∘ₗ P t ∘ₗ P a = P t := by
    rw [← hs.Pm t a ht ha, ← hs.Pm a' _ ha' (memPowersMod_mul₂ hp ht ha)]
    congr 1
    calc a' * (t * a) = (a * a') * t := by ring
      _ = t := by rw [haa, one_mul]
  have T3 : LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ WeightedGroupAverage D f0) := by
    rw [← E4, ← E3]
    calc LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t)
        = LinearMap.trace (Ql l) W ((G' ∘ₗ P t) ∘ₗ WeightedGroupAverage D f2) := tc _ _
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ G') ∘ₗ WeightedGroupAverage D f2) := by rw [hG'c t ht]
      _ = LinearMap.trace (Ql l) W (((P a' ∘ₗ P t ∘ₗ P a) ∘ₗ G') ∘ₗ WeightedGroupAverage D f2) := by rw [hPt]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (P a ∘ₗ G') ∘ₗ WeightedGroupAverage D f2)) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage D f2)) := by rw [hG'c a ha]
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage D f2) ∘ₗ P a') := tc _ _
      _ = _ := by simp only [LinearMap.comp_assoc]
  rw [T1, T2, T3]
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
end
