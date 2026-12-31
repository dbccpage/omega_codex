import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rescaling.LinearParameters

open MvPolynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.L
variable {F K σ τ : Type} [Field F] [Field K] [Algebra F K]

theorem exists_der [CharZero F] {s : τ → K} (h : AlgebraicIndependent F s) (w : τ → K) : ∃ D : Derivation F K K, ∀ i, D (s i) = w i := by
  obtain ⟨B, hB, tb⟩ := exists_isTranscendenceBasis_superset (R := F) (s := Set.range s) h.to_subtype_range
  let P := MvPolynomial B F
  letI : Algebra P K := (aeval (R := F) ((↑) : B → K)).toRingHom.toAlgebra
  haveI : IsScalarTower F P K := .of_algebraMap_eq fun c => ((aeval (R := F) ((↑) : B → K)).commutes c).symm
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective _ _).2 tb.1
  have eX : ∀ b : B, algebraMap P K (X b) = b := fun b => aeval_X (R := F) _ b
  haveI : Algebra.IsAlgebraic P K := tb.isAlgebraic_iff.2 fun b => eX b ▸ isAlgebraic_algebraMap _
  let L := FractionRing P
  letI : Algebra L K := FractionRing.liftAlgebra P K
  haveI : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective P L)
  haveI : Algebra.FormallyEtale P L := .of_isLocalization (nonZeroDivisors P)
  haveI : Algebra.FormallyEtale L K := .of_isSeparable L K
  haveI : Algebra.FormallyEtale P K := .comp P L K
  let δ : Derivation F P K := mkDerivation F fun b : B => Function.extend s w 0 b
  have bc := KaehlerDifferential.isBaseChange_of_formallyEtale F P K
  refine ⟨(bc.lift δ.liftKaehlerDifferential).compDer (KaehlerDifferential.D F K), fun i => ?_⟩
  have := bc.lift_eq δ.liftKaehlerDifferential (KaehlerDifferential.D F P (X ⟨s i, hB ⟨i, rfl⟩⟩))
  rw [KaehlerDifferential.map_D, eX, Derivation.liftKaehlerDifferential_comp_D, mkDerivation_X, h.injective.extend_apply] at this
  exact this

theorem der_aeval [Fintype σ] {M : Type} [AddCommGroup M] [Module K M] [Module F M] [IsScalarTower F K M] (D : Derivation F K M)
    (x : σ → K) (Q : MP σ F) : D (aeval x Q) = ∑ a, aeval x (pderiv a Q) • D (x a) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, add_smul, Finset.sum_add_distrib]
  | mul_X P i hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hP, smul_eq_mul, map_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      mul_smul, pderiv_X]
    congr 1
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne' hb]) (by simp)]
    simp

theorem jac_crit [CharZero F] [Fintype σ] [DecidableEq σ] {y : σ → K} (D : σ → Derivation F K K)
    (h : ∀ j i, D j (y i) = if i = j then 1 else 0) : AlgebraicIndependent F y := by
  have key : ∀ n (Q : MP σ F), aeval y Q = 0 → (∀ d : σ →₀ ℕ, n ≤ d.degree → Q.coeff d = 0) → Q = 0 := by
    intro n
    induction n with
    | zero => exact fun Q _ k => MvPolynomial.ext _ _ fun d => k d bot_le
    | succ n ih =>
      intro Q h0 k
      have h1 : ∀ i, pderiv i Q = 0 := fun i => ih _ (by simpa [h0, h] using (der_aeval (D i) y Q).symm) fun d hd => by
        rw [coeff_pderiv, k _ (by simpa using hd), zero_mul]
      have h2 : Q = C (Q.coeff 0) := MvPolynomial.ext _ _ fun d => by
        rw [coeff_C]
        split_ifs with u
        · rw [u]
        · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 u
          have : (pderiv i Q).coeff (d - Finsupp.single i 1) = 0 := by rw [h1 i]; rfl
          rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hi.symm] at this
          exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
      have h3 : Q.coeff 0 = 0 := (map_eq_zero (algebraMap F K)).1 ((aeval_C y _).symm.trans ((congrArg _ h2.symm).trans h0))
      exact h2.trans (by rw [h3, map_zero])
  exact algebraicIndependent_iff.2 fun Q h0 => key (Q.totalDegree + 1) Q h0 fun d hd => coeff_eq_zero_of_totalDegree_lt hd

theorem jac_rank [CharZero F] {r : ℕ} {x : σ → K} (D : Fin r → Derivation F K K)
    (h : Submodule.span K (Set.range fun a i => D i (x a)) = ⊤) : ∃ u : Fin r → σ, AlgebraicIndependent F (x ∘ u) := by
  classical
  obtain ⟨κ, a, -, h1, h2⟩ := exists_linearIndependent' K fun a i => D i (x a)
  let B := Module.Basis.mk h2 (h1.trans h).ge
  let e := B.indexEquiv (Pi.basisFun K (Fin r))
  refine ⟨a ∘ e.symm, jac_crit (fun j => ∑ i, B.coord (e.symm j) (Pi.single i 1) • D i) fun j i => ?_⟩
  have := LinearMap.pi_apply_eq_sum_univ (B.coord (e.symm j)) (B (e.symm i))
  rw [Module.Basis.coord_apply, B.repr_self, Finsupp.single_apply] at this
  rw [if_congr e.symm.injective.eq_iff.symm rfl rfl, this]
  refine (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := F) (A := K) (M := K)) _ _) _).trans ?_
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => (mul_comm _ _).trans ?_
  rw [Module.Basis.mk_apply]
  congr 2
  funext b
  simp [Pi.single_apply, eq_comm]

variable [Fintype σ]
def gd (x : σ → F) (f : MP σ F) : σ → F := fun i => eval x (pderiv i f)
def Ind {J : Type} [Fintype J] (W : Submodule F (σ → F)) (g : J → σ → F) : Prop := ∀ c : J → F, ∑ i, c i • g i ∈ W → c = 0

theorem ind_dual {J : Type} [Fintype J] [DecidableEq J] {W : Submodule F (σ → F)} {g : J → σ → F} (h : Ind W g) :
    ∃ w : J → σ → F, ∀ j, (∀ y ∈ W, y ⬝ᵥ w j = 0) ∧ ∀ i, g i ⬝ᵥ w j = (1 : Matrix J J F) i j := by
  classical
  obtain ⟨L, hL⟩ := (W.mkQ ∘ₗ Fintype.linearCombination F g).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun c k => h c ((Submodule.Quotient.mk_eq_zero W).1 k))
  have e : ∀ y j, (y ⬝ᵥ fun a => (L ∘ₗ W.mkQ) (fun b => if a = b then 1 else 0) j) = L (W.mkQ y) j := fun y j => by
    have := congrFun (LinearMap.pi_apply_eq_sum_univ (L ∘ₗ W.mkQ) y) j
    rw [Finset.sum_apply] at this
    exact this.symm
  refine ⟨fun j a => (L ∘ₗ W.mkQ) (fun b => if a = b then 1 else 0) j, fun j => ⟨fun y hy => ?_, fun i => ?_⟩⟩
  · rw [e, show W.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero W).2 hy, map_zero]; rfl
  · have := congrFun (LinearMap.congr_fun hL (Pi.single i 1)) j
    rw [e]
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using this

theorem ind_of_det {J : Type} [Fintype J] [DecidableEq J] {W : Submodule F (σ → F)} {g w : J → σ → F} (h : ∀ j, ∀ y ∈ W, y ⬝ᵥ w j = 0)
    (k : (of fun i j => g i ⬝ᵥ w j).det ≠ 0) : Ind W g := fun c hc =>
  eq_zero_of_vecMul_eq_zero k (_root_.funext fun j => by
    have := h j _ hc
    simp only [sum_dotProduct, smul_dotProduct] at this
    exact this)

theorem smoothAt_union_of_independent_gradients {S : Set (MP σ F)} {r x} {t : Fin r → MP σ F} (h : Smt S r x) (k : Ind (Submodule.span F (gd x '' S)) fun i => gd x (t i)) :
    Smt (S ∪ Set.range t) 0 x := by
  have li : LinearIndependent F fun i => gd x (t i) := Fintype.linearIndependent_iff.2 fun c e => congrFun (k c (e ▸ zero_mem _))
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (gd x '' S)) (Submodule.span F (Set.range fun i => gd x (t i)))
  rw [finrank_span_eq_card li, Fintype.card_fin, (Submodule.eq_bot_iff (_ ⊓ _)).2 fun y hy => ?_, finrank_bot] at this
  · show Module.finrank F (Submodule.span F (gd x '' _)) + 0 + 1 = _
    rw [Set.image_union, Submodule.span_union, ← Set.range_comp']
    exact (congrArg (· + 1) this).trans h
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hy.2
    simp [k c hy.1]

theorem exists_ind (W : Submodule F (σ → F)) (x : σ → F) {r} (h : Module.finrank F W + r + 1 = Fintype.card σ) :
    ∃ g : Fin r → σ → F, Ind W g ∧ ∀ i, x ⬝ᵥ g i = 0 := by
  let l : (σ → F) →ₗ[F] F := dotProductBilin F F x
  have h1 := l.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range l).finrank_le
  have h3 := (W.mkQ ∘ₗ (LinearMap.ker l).subtype).finrank_range_add_finrank_ker
  have h4 : Module.finrank F (LinearMap.ker (W.mkQ ∘ₗ (LinearMap.ker l).subtype)) ≤ Module.finrank F W := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero W).1 hy
  rw [Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_self] at h2
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := F) (M := LinearMap.range (W.mkQ ∘ₗ (LinearMap.ker l).subtype)) (n := r) (by omega)
  choose g hg using fun i => (f i).2
  refine ⟨fun i => g i, fun c hc => funext (Fintype.linearIndependent_iff.1 hf c (Subtype.ext ?_)), fun i => (g i).2⟩
  have : W.mkQ _ = 0 := (Submodule.Quotient.mk_eq_zero W).2 hc
  simpa [← hg] using this

end MumfordTateTateForms.LG.LevelRing.L
