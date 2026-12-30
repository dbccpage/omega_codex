import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.BorelWeil
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.RationalPolynomials
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.AlgebraicCoefficients
open Matrix NumberField _root_.ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.BorelWeil₃
open ArtinAllFieldsLemmas.RationalPolynomialFunctions (chi RatPol)
variable {N n : ℕ} {W F : Type} [AddCommGroup W] [Module ℂ W] [Field F] {τ : Fin n → F →+* ℂ} {c : Fin n → Fin N → ℤ}

structure High (c : Fin n → Fin N → ℤ) (R : Representation ℂ (ComplexGLProduct₃ N n) W) (y : W) : Prop where
  fin : FiniteDimensional ℂ W
  coef : ∀ (ℓ : Module.Dual ℂ W) w, (fun x => ℓ (R x w)) ∈ reg N n
  ne : y ≠ 0
  eig : ∀ b : ComplexGLProduct₃ N n, (∀ i, (b i).val.BlockTriangular id) → R b y = (∏ i, chi (c i) (b i).val) • y
  cyc : ∀ ℓ : Module.Dual ℂ W, (∀ x, ℓ (R x y) = 0) → ℓ = 0

theorem exists_tensor {d : Fin n → ℕ} {ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ} (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (c i) (ξ i)) :
    ∃ (R : Representation ℂ (ComplexGLProduct₃ N n) ((∀ i, Fin (d i)) → ℂ)) (y : _), High c R y ∧ ∀ x w a, R x w a = ∑ q : ∀ i, Fin (d i), (∏ i, ξ i (x i) (a i) (q i)) * w q := by
  obtain ⟨R, hR⟩ : ∃ R : Representation ℂ (ComplexGLProduct₃ N n) ((∀ i, Fin (d i)) → ℂ), ∀ x w a, R x w a = ∑ q : ∀ i, Fin (d i), (∏ i, ξ i (x i) (a i) (q i)) * w q := by
    refine ⟨MonoidHom.comp Matrix.toLinAlgEquiv'.toMonoidHom ⟨⟨fun x => of fun a q => ∏ i, ξ i (x i) (a i) (q i), ?_⟩, fun x y => ?_⟩, fun _ _ _ => rfl⟩
    · ext; simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
    · ext; simp only [of_apply, Pi.mul_apply, map_mul, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  obtain ⟨T, hT⟩ : ∃ T : MultilinearMap ℂ (fun i => Fin (d i) → ℂ) ((∀ i, Fin (d i)) → ℂ), ∀ v q, T v q = ∏ i, v i (q i) :=
    ⟨.pi fun q => (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun i => .proj (q i), fun _ _ => rfl⟩
  have act (x v) : R x (T v) = T fun i => ξ i (x i) *ᵥ v i := funext fun a => by
    simp only [hR, hT, mulVec, dotProduct, Fintype.prod_sum, Finset.prod_mul_distrib]
  choose v ne eig using fun i => (hw i).2.2
  refine ⟨R, T v, ⟨inferInstance, fun ℓ w => ?_, ?_, fun b t => ?_, fun ℓ z => ?_⟩, hR⟩
  · rw [show (fun x => ℓ (R x w)) = _ from funext fun x => LinearMap.pi_apply_eq_sum_univ ℓ _]
    simp only [hR, smul_eq_mul]
    refine reg_sum fun a => reg_mul (reg_sum fun q => reg_mul (reg_prod fun i => ?_) (reg_const _)) (reg_const _)
    obtain ⟨D, P, e⟩ := (hw i).1
    simpa [← e, GeneralLinearGroup.det_ne_zero] using reg_mul (reg_eval (fun z : Fin N × Fin N => reg_ent i z.1 z.2) (P (a i) (q i))) (pow_mem (reg_det i) D)
  · choose a ha using fun i => Function.ne_iff.1 (ne i)
    exact Function.ne_iff.2 ⟨a, (hT v a).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => ha i)⟩
  · rw [act, ← T.map_smul_univ]; exact congrArg T (funext fun i => eig i _ (t i))
  have top (i) : Submodule.span ℂ (Set.range (ξ i · *ᵥ v i)) = ⊤ := by
    refine ((hw i).2.1.2 (.span ℂ (Set.range (ξ i · *ᵥ v i))) fun g w m => ?_).resolve_left fun e => ne i (Submodule.span_eq_bot.1 e (v i) ⟨1, by simp⟩)
    exact (Submodule.span_le (p := (Submodule.span ℂ (Set.range (ξ i · *ᵥ v i))).comap (ξ i g).mulVecLin)).2
      (Set.range_subset_iff.2 fun a => Submodule.mem_comap.2 (Submodule.subset_span ⟨g * a, by simp⟩)) m
  have : ℓ.compMultilinearMap T = 0 := MultilinearMap.ext_of_span_eq_top (g := fun i x => ξ i x *ᵥ v i) top fun x => (congrArg ℓ (act x v).symm).trans (z x)
  refine (Pi.basisFun ℂ _).ext fun a => Eq.trans (congrArg ℓ (funext fun q => ?_)) (MultilinearMap.congr_fun this fun i => Pi.single (a i) 1)
  simp [hT, Pi.single_apply, Finset.prod_boole, funext_iff]

theorem exists_high [NeZero N] {K : CharactersWithLocalConditions.Fld} [NumberField K] [IsTotallyComplex K] {a : (K →+* ℂ) → Fin N → ℤ} (anti : ∀ τ, Antitone (a τ)) :
    ∃ (n : ℕ) (τ : Fin n → K →+* ℂ) (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (R : Representation ℂ (ComplexGLProduct₃ N n) W) (y : W),
      Function.Bijective τ ∧ High (fun i => a (τ i)) R y ∧ ArtinGalois.RCt.IsWt a (R.comp (up τ)) := by
  have ex (σ) : ∃ (d : ℕ) (ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep (a σ) ξ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    exact GaloisLifts.Classicality₂.ClassicalControl.exists_highestWeight_rep (anti σ)
  choose d ξ hw using ex
  let s : AutomorphicRepresentationsGL.CP K ⊕ AutomorphicRepresentationsGL.CP K → K →+* ℂ := Sum.elim (fun w => w.1.embedding) fun w => ComplexEmbedding.conjugate w.1.embedding
  have bij : Function.Bijective s := by
    refine ⟨?_, fun σ => ?_⟩
    · rintro (a | a) (b | b) e <;> obtain rfl : a = b := Subtype.ext (by simpa [s] using congrArg InfinitePlace.mk e)
      exacts [rfl, (IsTotallyComplex.complexEmbedding_not_isReal _ (ComplexEmbedding.isReal_iff.2 e.symm)).elim,
        (IsTotallyComplex.complexEmbedding_not_isReal _ (ComplexEmbedding.isReal_iff.2 e)).elim, rfl]
    · exact (InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (.mk σ))).elim (⟨.inl ⟨_, IsTotallyComplex.isComplex _⟩, ·⟩)
        (⟨.inr ⟨_, IsTotallyComplex.isComplex _⟩, ·⟩)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (AutomorphicRepresentationsGL.CP K ⊕ AutomorphicRepresentationsGL.CP K)
  obtain ⟨R, y, h, hR⟩ := exists_tensor fun i => hw (s (e.symm i))
  let l : ArtinGalois.RCt.WeightWithModels K N := ⟨a, anti, fun w => d (s (.inl w)), fun w => d (s (.inr w)), fun w => ξ _, fun w => ξ _, fun w => hw _, fun w => hw _⟩
  let κ : l.δ ≃ ∀ t, Fin (d (s t)) := (Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.sumPiEquivProdPi fun t => Fin (d (s t))).symm
  let π := κ.trans (Equiv.piCongrLeft' _ e)
  refine ⟨n, fun i => s (e.symm i), _, inferInstance, inferInstance, R, y, bij.comp e.symm.bijective, h, l, .funCongrLeft ℂ ℂ π, rfl, fun γ w b => (hR _ w (π b)).trans ?_⟩
  rw [← π.sum_comp]
  refine Finset.sum_congr rfl fun q _ => congrArg (· * w (π q)) ((e.symm.prod_comp fun t => ξ (s t) (GeneralLinearGroup.map (s t) γ) (κ b t) (κ q t)).trans ?_)
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]; rfl

theorem ratPol_eq {f : GL (Fin N) ℂ → ℂ} (h : RatPol f) :
    ∃ (D : ℕ) (P : MvPolynomial (Fin N × Fin N) ℚ), ∀ x, f x = (P.map (algebraMap ℚ ℂ)).eval (fun z => x.val z.1 z.2) * x.val.det⁻¹ ^ D := by
  obtain ⟨D, P, e⟩ := h
  exact ⟨D, P, fun x => by rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← e, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ x.det_ne_zero)]⟩

theorem reg_rat {f : GL (Fin N) ℂ → ℂ} (h : RatPol f) (i) : (fun x => f (x i)) ∈ reg N n := by
  obtain ⟨D, P, e⟩ := ratPol_eq h
  simp only [e]
  exact reg_mul (reg_eval (fun z : Fin N × Fin N => reg_ent i z.1 z.2) _) (pow_mem (reg_det i) D)

variable (inj : Function.Injective τ)
include inj

theorem zero_of_up {f} (r : f ∈ reg N n) (z : ∀ γ, f (up τ γ) = 0) (x) : f x = 0 :=
  dense inj (fun _ _ => False) (fun _ => id) 1 (by simp) r (reg_const 0) (fun γ _ _ => z γ) x (by simp)

theorem zero_of_line {f} (r : f ∈ reg N n) {t : ℕ → ℂ} (ht : Function.Injective t)
    (z : ∀ A : Matrix (Fin N) (Fin N) F, ∀ᶠ k in .atTop, ∃ x, f x = 0 ∧ ∀ i, (x i).val = 1 + t k • A.map (τ i)) (x) : f x = 0 := by
  refine zero_of_up inj r (fun γ => ?_) x
  obtain ⟨D, P, e⟩ := exists_pol r
  have ex (A B : Fin n → Matrix (Fin N) (Fin N) ℂ) : ∃ Q : Polynomial ℂ, ∀ s, Q.eval s = ev (fun i => A i + s • B i) P :=
    ⟨P.aeval fun z => .C (A z.1 z.2.1 z.2.2) + .X * .C (B z.1 z.2.1 z.2.2), fun s => by
      clear * -; induction P using MvPolynomial.induction_on <;> simp_all [ev, -Polynomial.X_mul_C]⟩
  obtain ⟨Q, q⟩ := ex (fun _ => 1) fun i => (γ.val - 1).map (τ i)
  obtain rfl : Q = 0 := by_contra fun ne => by
    have := ht.tendsto_cofinite.eventually (Polynomial.finite_setOf_isRoot ne).eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at this
    obtain ⟨k, ne, x, z, h⟩ := (this.and (z (γ.val - 1))).exists
    exact ne ((q _).trans (by simp only [← h, ← e, z, zero_mul]))
  refine (mul_eq_zero.1 ((e _).trans (Eq.trans (congrArg (ev · P) (funext fun i => ?_)) ((q 1).symm.trans Polynomial.eval_zero)))).resolve_right
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => GeneralLinearGroup.det_ne_zero _))
  rw [one_smul, ← RingHom.mapMatrix_apply, _root_.map_sub, _root_.map_one, add_sub_cancel]; rfl

variable {R : Representation ℂ (ComplexGLProduct₃ N n) W} {y : W} (h : High c R y)
include h

theorem High.exists_mem {f} (r : f ∈ reg N n) (e : ∀ b : ComplexGLProduct₃ N n, (∀ i, (b i).val.BlockTriangular id) → ∀ x, f (x * b) = (∏ i, chi (c i) (b i).val) * f x)
    {ℓ : Module.Dual ℂ W} (ne : ℓ y ≠ 0) {U : Submodule ℂ (Module.Dual ℂ W)} (m : ∀ g, ℓ ∘ₗ R g ∈ U) : ∃ l ∈ U, ∀ x, l (R x y) = f x := by
  obtain ⟨C, hC⟩ : ∃ C : Module.Dual ℂ W →ₗ[ℂ] ComplexGLProduct₃ N n → ℂ, ∀ ℓ x, C ℓ x = ℓ (R x y) := ⟨.pi fun x => Module.Dual.eval ℂ _ (R x y), fun _ _ => rfl⟩
  obtain ⟨l, k, rfl⟩ := translateSpan_le (U := U.map C) (f := fun x => ℓ (R x y)) (fun g => ⟨_, m g, funext fun x => by simp [hC]⟩)
    (mem_translateSpan_of_borel_equivariant inj r (h.coef ℓ y) (Function.ne_iff.2 ⟨1, by simpa using ne⟩) e fun b t x => by simp [h.eig b t])
  exact ⟨l, k, fun x => (hC l x).symm⟩

theorem High.eq_top {ℓ : Module.Dual ℂ W} (ne : ℓ y ≠ 0) {U : Submodule ℂ (Module.Dual ℂ W)} (m : ∀ γ, ℓ ∘ₗ R (up τ γ) ∈ U) : U = ⊤ := by
  have := h.fin
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨l, k, e⟩ := h.exists_mem inj (h.coef a y) (fun b t x => by simp [h.eig b t]) ne (U := U) fun g => by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U), Submodule.mem_dualAnnihilator]
    exact fun w z => zero_of_up inj (h.coef ℓ w) (fun γ => (Submodule.mem_dualCoannihilator w).1 z _ (m γ)) g
  rwa [← sub_eq_zero.1 (h.cyc (l - a) fun x => sub_eq_zero.2 (e x))]

theorem High.exists_prod {f : Fin n → GL (Fin N) ℂ → ℂ} (r : ∀ i, RatPol (f i))
    (e : ∀ i, ∀ x b : GL (Fin N) ℂ, b.val.BlockTriangular id → f i (x * b) = chi (c i) b.val * f i x) : ∃ ℓ : Module.Dual ℂ W, ∀ x, ℓ (R x y) = ∏ i, f i (x i) := by
  obtain ⟨ℓ, one⟩ := Module.Projective.exists_dual_eq_one ℂ h.ne
  refine (h.exists_mem inj (reg_prod fun i => reg_rat (r i) i) (fun b t x => ?_) (one.trans_ne one_ne_zero) (U := ⊤) fun _ => trivial).imp fun _ => And.right
  rw [← Finset.prod_mul_distrib]
  exact Fintype.prod_congr _ _ fun i => e i _ _ (t i)

end ArtinAllFields.EF.Sh.PatchedCuspForms.AlgebraicCoefficients
