import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasselmanStatements
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.AnalyticComparison
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanPairing
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} (σ : IsGK Q)
def kLin {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : Q →ₗ[ℂ] Q where
  toFun u := ⟨rt k u.1, (σ _ u.2).2.2.1 k hk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def lieDerivEndomorphism (X : Mx 𝕜 n) : Q →ₗ[ℂ] Q where
  toFun u := ⟨lD X u.1, (σ _ u.2).2.2.2 X⟩
  map_add' a b := Subtype.ext (funext fun x => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (σ _ a.2).1 X x).add (hasDerivAt_lD_of_smoothG (σ _ b.2).1 X x)))
  map_smul' c a := Subtype.ext (funext fun x => lD_eq_of_hasDerivAt ((hasDerivAt_lD_of_smoothG (σ _ a.2).1 X x).const_mul c))
def dLin : Mx 𝕜 n →ₗ[ℝ] Q →ₗ[ℂ] Q where
  toFun := lieDerivEndomorphism σ
  map_add' X Y := LinearMap.ext fun u => Subtype.ext (map_add (lX (σ _ u.2).1) X Y)
  map_smul' c X := LinearMap.ext fun u => Subtype.ext (map_smul (lX (σ _ u.2).1) c X)
theorem d_K {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (X) (u : Q) : kLin σ hk (dLin σ X u) = dLin σ (Ad k X) (kLin σ hk u) :=
  Subtype.ext (rt_lD_eq_lD_conj X k)
theorem lieDerivLinear_commutator (X Y) (u : Q) : dLin σ Y (dLin σ X u) = dLin σ (Y * X - X * Y) u + dLin σ X (dLin σ Y u) :=
  Subtype.ext (LocalHarmonicAnalysis.Lr.F.lD_lD_eq_commutator_add (σ _ u.2).1 X Y)
theorem k_mul {k l} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (hl : l ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (u : Q) :
    kLin σ hk (kLin σ hl u) = kLin σ (mul_mem hk hl) u := Subtype.ext (funext fun x => congrArg u.1 (mul_assoc _ _ _))
theorem k_one (u : Q) : kLin σ (one_mem _) u = u := Subtype.ext (funext fun x => congrArg u.1 (mul_one _))
theorem evals0 {V X : Type} [AddCommGroup V] [Module ℂ V] (ι : V →ₗ[ℂ] (X → ℂ)) (hι : Injective ι) (lam : V →ₗ[ℂ] ℂ)
    (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] : ∃ c : X →₀ ℂ, ∀ w, ι w ∈ W → lam w = ∑ g ∈ c.support, c g * ι w g := by
  have : FiniteDimensional ℂ (W.comap ι) := Module.Finite.of_injective
    (ι.restrict (p := W.comap ι) (q := W) fun _ h => h)
    fun a b e => Subtype.ext (hι (congrArg (Subtype.val : W → _) e))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (FiniteDimensional.mem_span_of_iInf_ker_le_ker
    (E := W.comap ι) (L := fun g : X => LinearMap.proj g ∘ₗ ι ∘ₗ (W.comap ι).subtype)
    (K := lam ∘ₗ (W.comap ι).subtype) fun x hx => by
      have : x = 0 := Subtype.ext (hι (funext fun g => ((Submodule.mem_iInf _).1 hx g).trans (by simp)))
      rw [this]; exact zero_mem _)
  refine ⟨c, fun w hw => ?_⟩
  have := DFunLike.congr_fun hc ⟨w, hw⟩
  simpa [Finsupp.sum] using this.symm
theorem evals (lam : Q →ₗ[ℂ] ℂ) (W : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) [FiniteDimensional ℂ W] :
    ∃ c : GL (Fin n) 𝕜 →₀ ℂ, ∀ w : Q, w.1 ∈ W → lam w = ∑ g ∈ c.support, c g * w.1 g :=
  evals0 Q.subtype Q.injective_subtype lam W
theorem fd_ann {V : Type} [AddCommGroup V] [Module ℂ V] (U0 nV : Submodule ℂ V) [FiniteDimensional ℂ U0] (h0 : U0 ⊔ nV = ⊤) :
    FiniteDimensional ℂ nV.dualAnnihilator := Module.Finite.of_injective (U0.dualRestrict ∘ₗ nV.dualAnnihilator.subtype)
    ((injective_iff_map_eq_zero _).2 fun φ e => Subtype.ext (LinearMap.ker_eq_top.1 (eq_top_iff.2 (h0.ge.trans
      (sup_le (fun x hx => by have := LinearMap.congr_fun e ⟨x, hx⟩; exact this) fun x hx => (Submodule.mem_dualAnnihilator _).1 φ.2 x hx)))))
theorem lam_d (lam : Q →ₗ[ℂ] ℂ) {Y : Mx 𝕜 n} (hY : Yᴴ = -Y) (u : Q) :
    HasDerivAt (fun t => lam (kLin σ (sk_K hY t) u)) (lam (dLin σ Y u)) 0 := by
  have : FiniteDimensional ℂ _ := (σ _ u.2).2.1
  obtain ⟨c, h⟩ := evals lam (Submodule.span ℂ ((fun k => rt k u.1) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _)) ⊔ ℂ ∙ lD Y u.1)
  rw [h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
    funext fun t => h (kLin σ (sk_K hY t) u) (Submodule.mem_sup_left (rightTranslate_mem_span_translates _ (sk_K hY t)))]
  exact HasDerivAt.fun_sum fun g _ => (hasDerivAt_lD_of_smoothG (σ _ u.2).1 Y g).const_mul _
structure Eigen (lam : Q →ₗ[ℂ] ℂ) (μ : Fin n → ℂ) (θ : (Fin n → unitary 𝕜) →* ℂ) : Prop where
  ne : lam ≠ 0
  nn : ∀ i j c y, i < j → lam (dLin σ (single i j c) y) = 0
  aa : ∀ a y, lam (dLin σ (DiagonalMatrixUnit 𝕜 a) y) = μ a * lam y
  mm : ∀ z y, lam (kLin σ (dK_mem_KU z) y) = θ z * lam y
theorem ex_lam (N : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (gN : IsGK N) (le : N ≤ Q)
    (h1 : N ⊔ Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} ≠ Q)
    (U : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) (lU : U ≤ Q) [FiniteDimensional ℂ U]
    (h2 : U ⊔ N ⊔ Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} = Q) :
    ∃ lam μ θ, Eigen σ lam μ θ ∧ ∀ y : Q, y.1 ∈ N → lam y = 0 := by
  let S : Set Q := {x | x.1 ∈ N ∨ ∃ i j c y, i < j ∧ x = dLin σ (single i j c) y}
  let nV := Submodule.span ℂ S
  have hm : nV.map Q.subtype = N ⊔ Submodule.span ℂ {f | ∃ (i j : Fin n) (c : 𝕜), ∃ g ∈ Q, i < j ∧ f = lieDerivativeAlong (.id _) (single i j c) g} := by
    rw [Submodule.map_span, ← N.span_eq, ← Submodule.span_union]
    congr 1; ext f; constructor
    · rintro ⟨x, h | ⟨i, j, c, y, ij, rfl⟩, rfl⟩
      exacts [.inl h, .inr ⟨i, j, c, y.1, y.2, ij, rfl⟩]
    · rintro (h | ⟨i, j, c, y, hy, ij, rfl⟩)
      exacts [⟨⟨f, le h⟩, .inl h, rfl⟩, ⟨_, .inr ⟨i, j, c, ⟨y, hy⟩, ij, rfl⟩, rfl⟩]
  have ne : nV ≠ ⊤ := fun e => h1 (by rw [← hm, e]; simp)
  let U0 := U.comap Q.subtype
  have fd : FiniteDimensional ℂ U0 := (Submodule.comapSubtypeEquivOfLe lU).symm.finiteDimensional
  have h0 : U0 ⊔ nV = ⊤ := Submodule.map_injective_of_injective Q.injective_subtype (by
    rw [Submodule.map_sup, hm, Submodule.map_comap_subtype, inf_eq_right.2 lU, ← sup_assoc, h2]; simp)
  let Λ := nV.dualAnnihilator
  have : FiniteDimensional ℂ Λ := fd_ann U0 nV h0
  let T : Fin n ⊕ (Fin n → unitary 𝕜) → Module.End ℂ Q := Sum.elim (fun a => dLin σ (DiagonalMatrixUnit 𝕜 a)) fun z => kLin σ (dK_mem_KU z)
  have kk : ∀ z z' y, kLin σ (dK_mem_KU z) (kLin σ (dK_mem_KU z') y) = kLin σ (dK_mem_KU (z * z')) y := fun z z' y =>
    (k_mul σ _ _ y).trans (by simp only [map_mul])
  have ak : ∀ a z y, kLin σ (dK_mem_KU z) (dLin σ (DiagonalMatrixUnit 𝕜 a) y) = dLin σ (DiagonalMatrixUnit 𝕜 a) (kLin σ (dK_mem_KU z) y) := fun a z y => by
    rw [d_K, C.DiagonalMatrixUnit, Ad_dK_single, mul_one, (z a).2.2]
  have cm : ∀ i j y, T i (T j y) = T j (T i y) := by
    rintro (a | z) (b | z') y
    · show dLin σ _ (dLin σ _ y) = dLin σ _ (dLin σ _ y)
      rw [lieDerivLinear_commutator, show DiagonalMatrixUnit 𝕜 a * DiagonalMatrixUnit 𝕜 b - DiagonalMatrixUnit 𝕜 b * DiagonalMatrixUnit 𝕜 a = 0 by simp [HH_eq_hD_single, hD, diagonal_mul_diagonal, mul_comm], map_zero,
        LinearMap.zero_apply, zero_add]
    · exact (ak a z' y).symm
    · exact ak b z y
    · exact (kk z z' y).trans (mul_comm z z' ▸ (kk z' z y).symm)
  have g : ∀ i j c y, i < j → dLin σ (single i j c) y ∈ nV := fun i j c y ij => Submodule.subset_span (.inr ⟨i, j, c, y, ij, rfl⟩)
  have st : ∀ i, nV ≤ nV.comap (T i) := fun l => Submodule.span_le.2 (by
    rintro x (hx | ⟨i, j, c, y, ij, rfl⟩)
    · rcases l with a | z
      · exact Submodule.subset_span (.inl ((gN _ hx).2.2.2 _))
      · exact Submodule.subset_span (.inl ((gN _ hx).2.2.1 _ (dK_mem_KU z)))
    rcases l with a | z
    · show dLin σ _ (dLin σ _ y) ∈ nV
      rw [lieDerivLinear_commutator, show DiagonalMatrixUnit 𝕜 a * single i j c - single i j c * DiagonalMatrixUnit 𝕜 a =
        single i j ((if a = i then c else 0) - if a = j then c else 0) from ?_]
      · exact add_mem (g _ _ _ _ ij) (g _ _ _ _ ij)
      · ext p q
        simp only [HH_eq_hD_single, hD, Matrix.sub_apply, diagonal_mul, mul_diagonal, single_apply, Pi.single_apply]
        by_cases e : i = p ∧ j = q
        · obtain ⟨rfl, rfl⟩ := e
          by_cases x : i = a <;> by_cases y : j = a <;> simp [x, y, eq_comm]
        · simp [e]
    · show kLin σ (dK_mem_KU z) (dLin σ _ y) ∈ nV
      rw [d_K, Ad_dK_single]; exact g _ _ _ _ ij)
  obtain ⟨f, f0, f1⟩ := nV.exists_le_ker_of_lt_top ne.lt_top
  obtain ⟨lam, l1, l0, l2⟩ := common_eig (fun i => (T i).dualMap) (fun i j => LinearMap.ext fun φ => LinearMap.ext fun y =>
    congrArg φ (cm j i y)) Λ ((Submodule.ne_bot_iff _).2 ⟨f, (Submodule.mem_dualAnnihilator _).2 f1, f0⟩)
    fun i φ h => (Submodule.mem_dualAnnihilator _).2 fun y hy => (Submodule.mem_dualAnnihilator _).1 h _ (st i hy)
  choose c hc using l2
  have hc' : ∀ i y, lam (T i y) = c i * lam y := fun i => DFunLike.congr_fun (hc i)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 l0
  refine ⟨lam, fun a => c (.inl a), ⟨⟨fun z => c (.inr z), mul_right_cancel₀ hy ?_⟩, fun z z' => mul_right_cancel₀ hy ?_⟩,
    ⟨l0, fun i j c y ij => (Submodule.mem_dualAnnihilator _).1 l1 _ (g _ _ _ _ ij), fun a => hc' (.inl a), fun z => hc' (.inr z)⟩,
    fun y h => (Submodule.mem_dualAnnihilator _).1 l1 _ (Submodule.subset_span (.inl h))⟩
  · rw [← hc', one_mul]; congr 1
    exact Subtype.ext (funext fun x => congrArg y.1 (by simp))
  · rw [← hc', mul_comm (c _) (c _), mul_assoc, ← hc', ← hc']
    exact congrArg lam ((kk z z' y).symm.trans (cm (.inr z) (.inr z') y))
theorem Eigen.diff {lam μ θ} (h : Eigen σ lam μ θ) (a) (w : 𝕜) (hw : star w = -w) (γ : ℝ → unitary 𝕜)
    (hγ : ∀ t, (γ t : 𝕜) = NormedSpace.exp ((t : 𝕜) * w)) : DifferentiableAt ℝ (fun t => θ (Pi.mulSingle a (γ t))) 0 := by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h.ne
  have hY : (diagonal (Pi.single a w) : Mx 𝕜 n)ᴴ = -diagonal (Pi.single a w) := by
    rw [diagonal_conjTranspose, diagonal_neg]; congr 1; funext b
    by_cases e : b = a <;> simp [e, hw, -RCLike.star_def]
  refine ((lam_d σ lam hY y).differentiableAt.mul_const (lam y)⁻¹).congr_of_eventuallyEq (.of_forall fun t => ?_)
  have e : matrixExpGL (diagonal (Pi.single a w) : Mx 𝕜 n) t = dK (Pi.mulSingle a (γ t)) := Units.ext (by
    rw [expG_diagonal_val]; refine congrArg diagonal (funext fun b => ?_)
    by_cases e : b = a <;> simp [e, hγ])
  refine (eq_mul_inv_iff_mul_eq₀ hy).2 ((h.mm _ y).symm.trans (congrArg lam (Subtype.ext ?_)))
  exact congrArg (rt · y.1) e.symm
end AutomorphicRepComparison.CasselmanPairing
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanPairing
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)} {σ : IsGK Q}
variable {lam : Q →ₗ[ℂ] ℂ} {μ : Fin n → ℂ} {θ : (Fin n → unitary 𝕜) →* ℂ} {χ : Fin n → 𝕜 → ℂ}
theorem smooth_left_translate {f : GL (Fin n) 𝕜 → ℂ} (h : SmoothG f) (k) : SmoothG fun g => f (k * g) := smoothG_comp h (θ := (k * ·)) fun a b =>
  ⟨fun x => ∑ c, k.val a c * x c b, by fun_prop, fun _ => rfl⟩
theorem fin_K {u : GL (Fin n) 𝕜 → ℂ} (h : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) u) (L : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (MaximalCompactGL 𝕜 n → ℂ))
    {F : GL (Fin n) 𝕜 → ℂ} (e : ∀ k x : MaximalCompactGL 𝕜 n, F (x * k) = L (rt k.1 u) x) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL 𝕜 n => fun x : MaximalCompactGL 𝕜 n => F (x * k))) := by
  have : FiniteDimensional ℂ _ := h
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k u) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _))).map L)
    (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rightTranslate_mem_span_translates u k.2, funext fun x => (e k x).symm⟩
theorem smooth_sum_left_translates {u : GL (Fin n) 𝕜 → ℂ} (h : SmoothG u) (c : GL (Fin n) 𝕜 →₀ ℂ) :
    SmoothG fun k => ∑ g ∈ c.support, c g * u (g * k) := by
  have := (SmS 𝕜 (Fin n)).sum_mem (t := c.support) (f := fun g => c g • fun k => u (g * k))
    fun g _ => smoothG_smul _ (smooth_left_translate h g)
  rw [show (fun k => ∑ g ∈ c.support, c g * u (g * k)) = ∑ g ∈ c.support, c g • fun k => u (g * k) by funext k; simp]
  exact this
theorem fin_ev {u : GL (Fin n) 𝕜 → ℂ} (h : IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n)) u) (c : GL (Fin n) 𝕜 →₀ ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : MaximalCompactGL 𝕜 n => fun x : MaximalCompactGL 𝕜 n =>
      (fun k => ∑ g ∈ c.support, c g * u (g * k)) (x.1 * k.1))) :=
  fin_K h (LinearMap.pi fun x => ∑ g ∈ c.support, c g • LinearMap.proj (g * x.1))
    (F := fun k => ∑ g ∈ c.support, c g * u (g * k)) fun k x => by simp [rt, mul_assoc]
theorem Eigen.ex_S (h : Eigen σ lam μ θ) (q : ∀ a, IsQuasiCharacter₂ (χ a)) (e : ∀ a z, χ a z.1 = θ (Pi.mulSingle a z)) (u : Q) :
    ∃ f ∈ PrincipalSeriesSubmodule₂ χ, ∀ k hk, f k = lam (kLin σ (k := k) hk u) := by
  have : FiniteDimensional ℂ _ := (σ _ u.2).2.1
  obtain ⟨c, ha⟩ := evals lam (Submodule.span ℂ ((fun k => rt k u.1) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _)))
  have F : ∀ k hk, ∑ g ∈ c.support, c g * u.1 (g * k) = lam (kLin σ (k := k) hk u) := fun k hk =>
    (ha (kLin σ hk u) (rightTranslate_mem_span_translates _ hk)).symm
  obtain ⟨f, -, f1, -, f2⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 χ (fun k => ∑ g ∈ c.support, c g * u.1 (g * k)) q fun t ht ht' k hk => by
    obtain ⟨z, rfl⟩ := exists_eq_dK_of_blockTriangular ht ht'
    have : ∏ a, χ a ((C.dK z).val a a) = θ z := by
      conv_rhs => rw [← Finset.univ_prod_mulSingle z, map_prod]
      exact Finset.prod_congr rfl fun a _ => (congrArg (χ a) (diagonal_apply_eq _ a)).trans (e a _)
    rw [F _ (mul_mem ht hk), F _ hk, this, ← h.mm, k_mul]
  exact ⟨f, f2 (smooth_sum_left_translates (σ _ u.2).1 c) (fin_ev (σ _ u.2).2.1 c), fun k hk => (f1 k hk).trans (F k hk)⟩
theorem Eigen.lie (h : Eigen σ lam μ θ) (q : ∀ a, χ a 1 = 1)
    (e : ∀ a (t : ℝ), χ a (Real.exp t : ℝ) = Complex.exp (t * (μ a - dk 𝕜 * rhoB n a))) {u : Q} {f} (hf : f ∈ PrincipalSeriesSubmodule₂ χ)
    (f1 : ∀ k hk, f k = lam (kLin σ (k := k) hk u)) (X k) (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : lD X f k = lam (kLin σ hk (dLin σ X u)) := by
  have key : ∀ Z z, HasDerivAt (fun t => f (matrixExpGL Z t * k)) z 0 → lD (Ad k⁻¹ Z) f k = z := fun Z z d => lD_eq_of_hasDerivAt (by
    convert d using 3 with t
    show k * matrixExpGL ((k⁻¹).val * Z * (k⁻¹⁻¹).val) t = _
    rw [expG_conj]; group)
  let P : Submodule ℝ (Mx 𝕜 n) := LinearMap.eqLocus (LinearMap.proj k ∘ₗ lX hf.1 ∘ₗ Ad k⁻¹)
    (lam.restrictScalars ℝ ∘ₗ (dLin σ).flip (kLin σ hk u))
  have mP : ∀ Z, Z ∈ P ↔ lD (Ad k⁻¹ Z) f k = lam (dLin σ Z (kLin σ hk u)) := fun Z => Iff.rfl
  have all : ∀ Z, Z ∈ P := fun Z => by
    rw [← sub_add_cancel Z (prA Z)]
    refine add_mem (sub_prA_mem_of_skew_of_single P (fun Y hY => (mP _).2 (key _ _ ?_)) (fun i j c ij => (mP _).2 (key _ _ ?_)) Z)
      (P.sum_mem fun a _ => P.smul_mem _ ((mP _).2 (key _ _ ?_)))
    · refine (lam_d σ lam hY (kLin σ hk u)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      exact (f1 _ (mul_mem (sk_K hY t) hk)).trans (congrArg lam (k_mul σ _ _ _).symm)
    · rw [h.nn _ _ _ _ ij]
      refine (hasDerivAt_const (0 : ℝ) (f k)).congr_of_eventuallyEq (.of_forall fun t => ?_)
      beta_reduce
      rw [hf.2.2 _ _ (by
        rw [exp_n ij.ne]; exact blockTriangular_one.add (blockTriangular_single (b := id) ij.le _)), exp_n ij.ne]
      have : ∀ a, (1 + single i j ((t : 𝕜) * c) : Mx 𝕜 n) a a = 1 := fun a => by
        rw [Matrix.add_apply, single_apply, if_neg (by omega)]; simp
      simp [this, q]
    · rw [h.aa, ← f1 k hk]
      have d : HasDerivAt (fun t : ℝ => Complex.exp (t * μ a) * f k) (μ a * f k) 0 := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (μ a)).cexp).mul_const (f k)
      refine d.congr_of_eventuallyEq (.of_forall fun t => ?_)
      beta_reduce
      rw [hf.2.2 _ _ (by rw [HH_eq_hD_single, expG_hD_val]; exact blockTriangular_diagonal _), HH_eq_hD_single, expG_hD_val]
      congr 1
      rw [Finset.prod_eq_single a (fun b _ x => by simp [C.hD, x, q]) (by simp)]
      simp only [C.hD, diagonal_apply_eq, Pi.single_eq_same, mul_one, e, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _),
        ofReal_cpow_eq_exp_log (Real.exp_pos _), Real.log_exp, ← Complex.exp_add]
      congr 1; simp only [dk]; ring
  have := (mP _).1 (all (Ad k X))
  rwa [show Ad k⁻¹ (Ad k X) = X by simp [Ad, mul_assoc], ← d_K] at this
variable {χ' : Fin n → 𝕜 → ℂ} {f f' g g' : GL (Fin n) 𝕜 → ℂ}
theorem intg (a : SmoothG f) (b : SmoothG g) : Integrable (fun k : MaximalCompactGL 𝕜 n => conj (f k) * g (k * 1)) (hm _) := by
  simp only [mul_one]
  exact integrable_maximalCompact_of_continuous ((continuous_of_smoothG₂ (smoothG_mul (smoothG_star a) b)).comp continuous_subtype_val)
theorem pairing_one_add_right (a : SmoothG f) (b : SmoothG g) (c : SmoothG g') : pr f (g + g') 1 = pr f g 1 + pr f g' 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr]; rw [← integral_add (intg a b) (intg a c)]; simp [mul_add]
theorem pairing_one_smul_right (z : ℂ) : pr f (z • g) 1 = z * pr f g 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr]; rw [← integral_const_mul]; simp [mul_left_comm]
theorem pairing_one_add_left (a : SmoothG f) (b : SmoothG f') (c : SmoothG g) : pr (f + f') g 1 = pr f g 1 + pr f' g 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr]; rw [← integral_add (intg a c) (intg b c)]; simp [add_mul]
theorem pairing_one_smul_left (z : ℂ) : pr (z • f) g 1 = conj z * pr f g 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr]; rw [← integral_const_mul]; simp [mul_assoc]
theorem pr_sub_left (a : SmoothG f) (b : SmoothG f') (c : SmoothG g) : pr (f - f') g 1 = pr f g 1 - pr f' g 1 := by
  simp only [LocalHarmonicAnalysis.Lr.pr]; rw [← integral_sub (intg a c) (intg b c)]; simp [sub_mul]
theorem pr_one_congr_on_KU (a : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), f k = f' k) (b : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), g k = g' k) : pr f g 1 = pr f' g' 1 :=
  integral_congr_ae (.of_forall fun k => by simp only [mul_one, a _ k.2, b _ k.2])
theorem pairing_one_rightTranslate {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : pr (rt k f) g 1 = pr f (rt k⁻¹ g) 1 := by
  rw [LocalHarmonicAnalysis.Lr.F.pr_rt_one_eq_pr_inv _ _ hk]; simp only [LocalHarmonicAnalysis.Lr.pr, rt, mul_one]
theorem pr_lie (e : ∀ a x, x ≠ 0 → conj (χ a x) * χ' a x = 1) (h : f ∈ PrincipalSeriesSubmodule₂ χ) (h' : g ∈ PrincipalSeriesSubmodule₂ χ') (X) :
    pr (lD X f) g 1 = -pr f (lD X g) 1 := by
  rw [eq_neg_iff_add_eq_zero]; simp only [LocalHarmonicAnalysis.Lr.pr]
  rw [← integral_add (intg (smoothG_lieDerivative h.1 X) h'.1) (intg h.1 (smoothG_lieDerivative h'.1 X)),
    ← inv_lie LocalHarmonicAnalysis.Lr.inv (smoothG_mul (smoothG_star h.1) h'.1) (eqD e h h') X]
  refine integral_congr_ae (.of_forall fun k => (lD_eq_of_hasDerivAt ?_).symm)
  simpa [expG_zero] using (hasDerivAt_lD_of_smoothG h.1 X k).star.fun_mul (hasDerivAt_lD_of_smoothG h'.1 X k)
theorem transf (q : ∀ a, IsQuasiCharacter₂ (χ a)) (q' : ∀ a, IsQuasiCharacter₂ (χ' a)) (e : ∀ a x, x ≠ 0 → conj (χ a x) * χ' a x = 1) (h : f ∈ PrincipalSeriesSubmodule₂ χ) :
    ∃ g ∈ PrincipalSeriesSubmodule₂ χ', ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), g k = f k := by
  obtain ⟨g, -, f1, -, f2⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 χ' f q' fun t ht ht' k hk => by
    obtain ⟨z, rfl⟩ := exists_eq_dK_of_blockTriangular ht ht'
    rw [h.2.2 _ _ ht']
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    have n1 : ‖(C.dK z).val a a‖ = 1 := by
      rw [show (C.dK z).val a a = (z a).1 from diagonal_apply_eq _ a]; exact CStarRing.norm_coe_unitary _
    generalize (C.dK z).val a a = x at n1
    have x0 : x ≠ 0 := by rintro rfl; simp at n1
    have u := Complex.mul_conj' (χ a x)
    rw [(q a).un x n1] at u
    rw [n1]; simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, one_pow] at u ⊢
    linear_combination χ' a x * u - χ a x * e a x x0
  exact ⟨g, f2 h.1 (fin_K h.2.1 (LinearMap.funLeft ℂ ℂ Subtype.val) fun _ _ => rfl), f1⟩
end AutomorphicRepComparison.CasselmanPairing
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.CasselmanPairing
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.C AutomorphicRepresentationsGL.BadulescuRenardClassification
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {χ χ' : Fin n → 𝕜 → ℂ} {A : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)}
def perp (χ' : Fin n → 𝕜 → ℂ) (A : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := {g | g ∈ PrincipalSeriesSubmodule₂ χ' ∧ ∀ f ∈ A, SmoothG f → pr f g 1 = 0}
  zero_mem' := ⟨zero_mem _, fun f _ _ => by simp [LocalHarmonicAnalysis.Lr.pr]⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun f h s => by rw [pairing_one_add_right s a.1.1 b.1.1, a.2 f h s, b.2 f h s, add_zero]⟩
  smul_mem' c g a := ⟨Submodule.smul_mem _ c a.1, fun f h s => by rw [pairing_one_smul_right, a.2 f h s, mul_zero]⟩
theorem perp_le : perp χ' A ≤ PrincipalSeriesSubmodule₂ χ' := fun _ h => h.1
theorem perp_anti {B} (h : A ≤ B) : perp χ' B ≤ perp χ' A := fun _ a => ⟨a.1, fun f m => a.2 f (h m)⟩
theorem pairing_one_eq_zero_symm {f g : GL (Fin n) 𝕜 → ℂ} (h : pr f g 1 = 0) : pr g f 1 = 0 := by rw [← LocalHarmonicAnalysis.Lr.F.conj_pr_one, h, map_zero]
def IsConjDualCharacterPair (χ χ' : Fin n → 𝕜 → ℂ) : Prop := ∀ a, IsQuasiCharacter₂ (χ' a) ∧ IsQuasiCharacter₂ (χ a) ∧ ∀ x, x ≠ 0 → conj (χ a x) * χ' a x = 1
theorem IsConjDualCharacterPair.symm (d : IsConjDualCharacterPair χ χ') : IsConjDualCharacterPair χ' χ := fun a => ⟨(d a).2.1, (d a).1, fun x h => by
  simpa [mul_comm] using congrArg conj ((d a).2.2 x h)⟩
theorem perp_isLieCompactModule (d : IsConjDualCharacterPair χ χ') (le : A ≤ PrincipalSeriesSubmodule₂ χ) (gk : IsGK A) : IsGK (perp χ' A) := fun g h =>
  ⟨h.1.1, h.1.2.1, fun k hk => ⟨rightTranslate_mem_principalSeriesKFinite h.1 hk, fun f m s => by
    have := h.2 _ ((gk f m).2.2.1 _ (inv_mem hk)) (smoothG_rightTranslate s _)
    rwa [pairing_one_rightTranslate (inv_mem hk), inv_inv] at this⟩, fun X => ⟨lie_lD_mem_prin h.1 X, fun f m s => by
    have := h.2 _ ((gk f m).2.2.2 X) (smoothG_lieDerivative s _)
    exact neg_eq_zero.1 ((pr_lie (fun a => (d a).2.2) (le m) h.1 X).symm.trans this)⟩⟩
theorem perp_perp (d : IsConjDualCharacterPair χ χ') (le : A ≤ PrincipalSeriesSubmodule₂ χ) (gk : IsGK A) : perp χ (perp χ' A) = A := by
  refine le_antisymm (fun f h => by_contra fun c => ?_) fun f h => ⟨le h, fun g m _ => pairing_one_eq_zero_symm (m.2 f h (le h).1)⟩
  obtain ⟨f₀, m, o, z⟩ := (InducedModule.sepa_holds 𝕜 n χ _ le_rfl fun k hk f hf => rightTranslate_mem_principalSeriesKFinite hf hk).1 A le
    (fun k hk f hf => (gk f hf).2.2.1 k hk) f h.1 c
  obtain ⟨g, hg, e⟩ := transf (fun a => (d a).2.1) (fun a => (d a).1) (fun a => (d a).2.2) m
  exact z ((pr_one_congr_on_KU e fun _ _ => rfl).symm.trans
    (h.2 g ⟨hg, fun a ha _ => pairing_one_eq_zero_symm ((pr_one_congr_on_KU e fun _ _ => rfl).trans (o a ha))⟩ hg.1))
theorem irr_perp (d : IsConjDualCharacterPair χ χ') {N Q} (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (h : IsIrreducibleArchimedeanSubquotient N Q) : IsIrreducibleArchimedeanSubquotient (perp χ' Q) (perp χ' N) := by
  obtain ⟨gN, gQ, lt, ir⟩ := h
  have lN := lt.le.trans le
  refine ⟨perp_isLieCompactModule d le gQ, perp_isLieCompactModule d lN gN, lt_of_le_of_ne (perp_anti lt.le) fun e => lt.ne ?_, fun U gU a b => ?_⟩
  · rw [← perp_perp d lN gN, ← e, perp_perp d le gQ]
  · have lU := b.trans perp_le
    rw [← perp_perp d.symm lU gU]
    rcases ir _ (perp_isLieCompactModule d.symm lU gU) ((perp_perp d lN gN).ge.trans (perp_anti b))
      ((perp_anti a).trans (perp_perp d le gQ).le) with e | e <;> simp [e]
set_option maxHeartbeats 800000 in
theorem casselman_exists_map_principal_series_quotient (cn : CasselmanJacquetNonvanishing) {I : Type} (ch : I → 𝕜 → ℂ)
    (hf : ∀ (θ : unitary 𝕜 →* ℂ) (s : ℂ), (∀ w : 𝕜, star w = -w → ∀ γ : ℝ → unitary 𝕜,
      (∀ t, (γ t : 𝕜) = NormedSpace.exp ((t : 𝕜) * w)) → DifferentiableAt ℝ (fun t => θ (γ t)) 0) →
      ∃ i i', IsQuasiCharacter₂ (ch i) ∧ IsQuasiCharacter₂ (ch i') ∧ (∀ z : unitary 𝕜, ch i z = θ z) ∧ (∀ z : unitary 𝕜, ch i' z = θ z) ∧
        (∀ t : ℝ, ch i' (Real.exp t : ℝ) = Complex.exp (t * s)) ∧ ∀ x, x ≠ 0 → conj (ch i x) * ch i' x = 1)
    (d : IsConjDualCharacterPair χ χ') {N Q} (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (ir : IsIrreducibleArchimedeanSubquotient N Q) : ∃ i : Fin n → I, InducedModule.HasNonzeroMapToQuotient N Q (PrincipalSeriesSubmodule₂ fun b => ch (i b)) := by
  have ir' := irr_perp d le ir
  obtain ⟨gN, gQ, lt, -⟩ := ir
  have lN := lt.le.trans le
  obtain ⟨h1, U, lU, fd, h2⟩ := cn 𝕜 n χ' χ d _ _ perp_le ir'
  obtain ⟨gN', σ, lt', -⟩ := ir'
  obtain ⟨lam, μ, θ, h, h0⟩ := ex_lam σ _ gN' lt'.le h1 U lU h2
  have pN := perp_perp d lN gN
  have pQ := perp_perp d le gQ
  have l' : perp χ' N ≤ PrincipalSeriesSubmodule₂ χ' := perp_le
  clear h1 h2
  generalize perp χ' N = Q' at *
  generalize perp χ' Q = N' at *
  choose i i' q q' e e' e2 e3 using fun b => hf (θ.comp (MonoidHom.mulSingle (fun _ => unitary 𝕜) b)) (μ b - dk 𝕜 * rhoB n b) (h.diff σ b)
  refine ⟨i, ?_⟩
  set P := PrincipalSeriesSubmodule₂ fun b => ch (i b)
  choose S S1 S2 using h.ex_S (χ := fun b => ch (i' b)) q' e'
  let B : P →ₛₗ[starRingEnd ℂ] Q' →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ _ (RingHom.id ℂ) (fun f u => pr f.1 (S u) 1)
    (fun f g u => pairing_one_add_left f.2.1 g.2.1 (S1 u).1) (fun z f u => pairing_one_smul_left z)
    (fun f u v => (pr_one_congr_on_KU (fun _ _ => rfl) fun k hk => by simp [S2 _ k hk]).trans (pairing_one_add_right f.2.1 (S1 u).1 (S1 v).1))
    (fun z f u => (pr_one_congr_on_KU (fun _ _ => rfl) fun k hk => by simp [S2 _ k hk]).trans (pairing_one_smul_right z))
  have Ba : ∀ f u, B f u = pr f.1 (S u) 1 := fun _ _ => rfl
  have BK : ∀ (f : P) k (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) u, B ⟨_, rightTranslate_mem_principalSeriesKFinite f.2 hk⟩ u = B f (kLin σ (inv_mem hk) u) := fun f k hk u =>
    (pairing_one_rightTranslate hk).trans (pr_one_congr_on_KU (fun _ _ => rfl) fun x hx => by
      rw [S2 _ x hx, k_mul]; exact S2 _ _ _)
  have BD : ∀ (f : P) X u, B ⟨_, lie_lD_mem_prin f.2 X⟩ u = -B f (dLin σ X u) := fun f X u =>
    (pr_lie e3 f.2 (S1 u) X).trans (congrArg Neg.neg (pr_one_congr_on_KU (fun _ _ => rfl) fun k hk => by
      rw [h.lie (fun b => (q' b).one) e2 (S1 u) (S2 u) X k hk, S2 _ k hk]))
  have ex : ∀ f : P, ∃ v ∈ Q, ∀ u : Q', pr v u.1 1 = B f u := fun f => by
    let W := Submodule.span ℂ ((fun k => rt k f.1) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set _))
    have : FiniteDimensional ℂ W := f.2.2.1
    have lW : W ≤ P := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact rightTranslate_mem_principalSeriesKFinite f.2 hk)
    obtain ⟨l, hl⟩ := LinearMap.exists_extend (B f)
    have la : ∀ u : Q', l u.1 = B f u := fun u => DFunLike.congr_fun hl u
    obtain ⟨f₀, m, o⟩ := (InducedModule.sepa_holds 𝕜 n χ' Q' l' fun k hk f hf => (σ f hf).2.2.1 k hk).2 l (by
      let b := Module.finBasis ℂ W
      have := FiniteDimensional.span_of_finite ℂ (finite_range fun j => fun u : Q' => B (Submodule.inclusion lW (b j)) u)
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (range fun j => fun u : Q' =>
        B (Submodule.inclusion lW (b j)) u)) (Submodule.span_le.2 ?_)
      rintro _ ⟨k, hk, rfl⟩
      let w : W := ⟨_, rightTranslate_mem_span_translates f.1 (inv_mem hk)⟩
      have : (fun u : Q' => l (rt k u.1)) = ∑ j, conj (b.repr w j) • fun u : Q' => B (Submodule.inclusion lW (b j)) u := by
        funext u
        have a : l (rt k u.1) = B (Submodule.inclusion lW w) u := by
          refine ((BK f _ (inv_mem hk) u).trans ((la _).symm.trans ?_)).symm
          exact congrArg (fun x => l (rt x u.1)) (inv_inv k)
        rw [a]
        conv_lhs => rw [← b.sum_repr w]
        simp [map_sum, -Module.Basis.sum_repr]
      rw [this]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨g, hg, eg⟩ := transf (fun a => (d a).1) (fun a => (d a).2.1) (fun a => (d.symm a).2.2) (l' m)
    have k : ∀ u : Q', pr g u.1 1 = B f u := fun u => (pr_one_congr_on_KU eg fun _ _ => rfl).trans ((o _ u.2).symm.trans (la u))
    refine ⟨g, pQ.le ⟨hg, fun u hu _ => pairing_one_eq_zero_symm ((k ⟨u, lt'.le hu⟩).trans ?_)⟩, k⟩
    refine (pr_one_congr_on_KU (g' := 0) (fun _ _ => rfl) fun x hx => ?_).trans (by simp [LocalHarmonicAnalysis.Lr.pr])
    rw [S2 _ x hx]; exact h0 _ ((gN' u hu).2.2.1 x hx)
  choose T0 TQ hT using ex
  have ext : ∀ {v v'}, v ∈ Q → v' ∈ Q → (∀ u : Q', pr v u.1 1 = pr v' u.1 1) → v - v' ∈ N := fun a b c =>
    pN.le ⟨le (sub_mem a b), fun u hu s => pairing_one_eq_zero_symm (by rw [pr_sub_left (le a).1 (le b).1 s, c ⟨u, hu⟩, sub_self])⟩
  let T1 : P →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ) ⧸ N :=
    { toFun := fun f => N.mkQ (T0 f)
      map_add' := fun f g => (Submodule.Quotient.eq N).2 (ext (TQ _) (add_mem (TQ f) (TQ g)) fun u => by
        rw [pairing_one_add_left (le (TQ f)).1 (le (TQ g)).1 (σ _ u.2).1]; simp [hT])
      map_smul' := fun z f => (Submodule.Quotient.eq N).2 (ext (TQ _) (Q.smul_mem z (TQ f)) fun u => by
        rw [pairing_one_smul_left]; simp [hT]) }
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  obtain ⟨T, hT'⟩ := LinearMap.exists_extend (s ∘ₗ T1)
  have Ta : ∀ f (hf : f ∈ P), T f - T0 ⟨f, hf⟩ ∈ N := fun f hf => (Submodule.Quotient.eq N).1 (by
    rw [show T f = s (T1 ⟨f, hf⟩) from DFunLike.congr_fun hT' ⟨f, hf⟩]
    exact DFunLike.congr_fun hs _)
  have Tq : ∀ f ∈ P, T f ∈ Q := fun f hf => by simpa using add_mem (lt.le (Ta f hf)) (TQ ⟨f, hf⟩)
  have Tp : ∀ f (hf : f ∈ P) (u : Q'), pr (T f) u.1 1 = B ⟨f, hf⟩ u := fun f hf u => by
    rw [← hT, ← sub_eq_zero, ← pr_sub_left (le (Tq f hf)).1 (le (TQ _)).1 (σ _ u.2).1]
    exact pairing_one_eq_zero_symm ((pN.ge (Ta f hf)).2 _ u.2 (σ _ u.2).1)
  refine ⟨T, ?_, fun f hf => ⟨Tq f hf, fun k hk => ext (Tq _ (rightTranslate_mem_principalSeriesKFinite hf hk)) ((gQ _ (Tq f hf)).2.2.1 k hk) fun u => ?_,
    fun X => ext (Tq _ (lie_lD_mem_prin hf X)) ((gQ _ (Tq f hf)).2.2.2 X) fun u => ?_⟩⟩
  · obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 h.ne
    obtain ⟨f, hf, f1⟩ := h.ex_S (χ := fun b => ch (i b)) q e y
    refine ⟨f, hf, fun z => ?_⟩
    have a : pr f f 1 = 0 := (pr_one_congr_on_KU (fun _ _ => rfl) fun k hk => (f1 k hk).trans (S2 _ k hk).symm).trans
      ((Tp f hf y).symm.trans (pairing_one_eq_zero_symm ((pN.ge z).2 _ y.2 (σ _ y.2).1)))
    have z0 : (⟨f, hf⟩ : LocalHarmonicAnalysis.Lr.F.PrincipalSubmoduleCarrier (InducedModule.CoefficientsDeterminedByJets₂.gdP fun b => ch (i b))) = 0 :=
      inner_self_eq_zero (𝕜 := ℂ).1 ((LocalHarmonicAnalysis.Lr.F.inner_eq_pr_vl (InducedModule.CoefficientsDeterminedByJets₂.gdP fun b => ch (i b)) ⟨f, hf⟩ ⟨f, hf⟩).trans a)
    have f0 : f = 0 := congrArg (LocalHarmonicAnalysis.Lr.F.vl (InducedModule.CoefficientsDeterminedByJets₂.gdP fun b => ch (i b))) z0
    have := f1 _ (one_mem _)
    rw [k_one, f0] at this
    exact hy this.symm
  · rw [Tp _ (rightTranslate_mem_principalSeriesKFinite hf hk), BK ⟨f, hf⟩ k hk, ← Tp]; exact (pairing_one_rightTranslate hk).symm
  · rw [Tp _ (lie_lD_mem_prin hf X), BD ⟨f, hf⟩, ← Tp]
    exact (pr_lie (fun a => (d a).2.2) (le (Tq f hf)) (l' u.2) X).symm
end AutomorphicRepComparison.CasselmanPairing
end
end
section
open scoped ComplexConjugate
noncomputable section
namespace AutomorphicRepComparison
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification Complex LocalHarmonicAnalysis.Lr
theorem casselmanSubquotientIsQuotient_holds : CasselmanSubquotientIsQuotient := fun cn => ⟨fun n e₀ u₀ N Q le ir => by
  obtain ⟨i, h⟩ := CasselmanPairing.casselman_exists_map_principal_series_quotient cn (fun p : ℕ × ℂ => chR p.1 p.2) (fun θ s _ => by
    have u : ∀ z : unitary ℝ, z = 1 ∨ z = -1 := fun z =>
      (mul_self_eq_one_iff.1 (show z.1 * z.1 = 1 from z.2.1)).imp Subtype.ext Subtype.ext
    obtain ⟨e, he⟩ : ∃ e : ℕ, θ (-1) = (-1) ^ e := by
      rcases mul_self_eq_one_iff.1 (show θ (-1) * θ (-1) = 1 by rw [← map_mul]; simp) with h | h
      exacts [⟨0, by simpa⟩, ⟨1, by simpa⟩]
    have k : ∀ v (z : unitary ℝ), chR e v z = θ z := fun v z => by 
      rcases u z with rfl | rfl
      · simp [chR]
      · rw [he]; show chR e v (-1) = _; simp [chR]
    refine ⟨(e, -conj s), (e, s), C.qcR _ _, C.qcR _ _, k _, k _, fun t => CM.realChar_exp e s t, fun x hx => ?_⟩
    simpa [realChar_eq_complexChar, neg_div, map_ofNat] using C.cjC e (s / 2) (ofReal_ne_zero.2 hx))
    (χ' := fun a => chR (e₀ a) (-conj (u₀ a))) (CasselmanPairing.IsConjDualCharacterPair.symm fun a => ⟨C.qcR _ _, C.qcR _ _, fun x hx => by
      simpa [realChar_eq_complexChar, neg_div, map_ofNat] using C.cjC (e₀ a) (u₀ a / 2) (ofReal_ne_zero.2 hx)⟩) le ir
  exact ⟨fun b => (i b).1, fun b => (i b).2, h⟩, fun n l₀ u₀ N Q le ir => by
  obtain ⟨i, h⟩ := CasselmanPairing.casselman_exists_map_principal_series_quotient cn (fun p : ℤ × ℂ => chC p.1 p.2) (fun θ s hd => by
    let γ : ℝ → unitary ℂ := fun t => ⟨exp (t * I), Unitary.mem_iff_star_mul_self.2 (by
      rw [star_def, ← exp_conj, ← exp_add]; simp)⟩
    have ga : ∀ s t, γ (s + t) = γ s * γ t := fun s t => Subtype.ext (by simp [γ, add_mul, exp_add])
    have g0 : γ 0 = 1 := Subtype.ext (by simp [γ])
    have d := (hd I (by simp) γ fun t => by simp [γ, exp_eq_exp_ℂ]).hasDerivAt
    generalize deriv (fun t => θ (γ t)) 0 = c at d
    have d' : ∀ s, HasDerivAt (fun t => θ (γ t) * exp (-(t * c))) 0 s := fun s => by
      rw [← sub_self s] at d
      have a : HasDerivAt (fun t => θ (γ t)) (θ (γ s) * c) s :=
        ((d.comp_sub_const s s).const_mul (θ (γ s))).congr_of_eventuallyEq (.of_forall fun t => by
          simp only [← map_mul, ← ga, add_sub_cancel])
      exact (a.fun_mul ((ofRealCLM.hasDerivAt (x := s)).mul_const c).neg.cexp).congr_deriv (by simp; ring)
    have e : ∀ t : ℝ, θ (γ t) = exp (t * c) := fun t => by
      have := is_const_of_deriv_eq_zero (fun s => (d' s).differentiableAt) (fun s => (d' s).deriv) t 0
      simp only [g0, map_one, exp_neg] at this
      simpa [mul_inv_eq_one₀ (exp_ne_zero _)] using this
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 ((e (2 * Real.pi)).symm.trans (by
      rw [show γ (2 * Real.pi) = 1 from Subtype.ext (by simp [γ]), map_one]))
    have hc : c = k * I := mul_left_cancel₀ (a := ((2 * Real.pi : ℝ) : ℂ)) (by simp) (by rw [hk]; push_cast; ring)
    have K : ∀ v (z : unitary ℂ), chC k v z = θ z := fun v z => by
      have n : ‖z.1‖ = 1 := CStarRing.norm_coe_unitary z
      have : z = γ (arg z) := Subtype.ext (by simpa [n, γ] using (norm_mul_exp_arg_mul_I z).symm)
      rw [chC, n]
      conv_rhs => rw [this, e, hc, mul_left_comm, exp_int_mul]
      rw [← show z.1 = exp (arg z * I) from congrArg Subtype.val this]; simp
    refine ⟨(k, -conj (s / 2)), (k, s / 2), C.qcC _ _, C.qcC _ _, K _, K _, fun t => ?_, fun x hx => C.cjC _ _ hx⟩
    have := CM.realChar_exp 0 s t
    rw [realChar_eq_complexChar] at this
    rw [← this]
    simp [chC, abs_of_pos (Real.exp_pos t), -ofReal_exp])
    (χ' := fun a => chC (l₀ a) (-conj (u₀ a))) (CasselmanPairing.IsConjDualCharacterPair.symm fun a => ⟨C.qcC _ _, C.qcC _ _, fun x hx => C.cjC _ _ hx⟩) le ir
  exact ⟨fun b => (i b).1, fun b => (i b).2, h⟩⟩
end AutomorphicRepComparison
end
end
