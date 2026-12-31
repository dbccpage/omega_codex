import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]

def tA : Ad k ⊗[k] B →ₗ[Ad k] Ad k := (LinearMap.trace (Ad k) _).comp (LinearMap.mul (Ad k) _)
theorem adelic_trace_tmul (a : Ad k) (b : B) : tA (a ⊗ₜ[k] b) = trL k B b • a := by
  have : LinearMap.mul (Ad k) (Ad k ⊗[k] B) (a ⊗ₜ b) = a • (LinearMap.mul k B b).baseChange (Ad k) := by
    ext y; simp [TensorProduct.smul_tmul']
  rw [tA, LinearMap.comp_apply, this, map_smul, LinearMap.trace_baseChange, Algebra.smul_def,
    Algebra.smul_def, mul_comm]
  rfl
theorem tA_mul_comm (x y : Ad k ⊗[k] B) : tA (x * y) = tA (y * x) := by
  have : ∀ x y : Ad k ⊗[k] B, LinearMap.mul (Ad k) _ (x * y) = LinearMap.mul (Ad k) _ x * LinearMap.mul (Ad k) _ y :=
    fun x y => LinearMap.ext fun z => mul_assoc _ _ _
  simp only [tA, LinearMap.comp_apply, this]
  exact LinearMap.trace_mul_comm _ _ _
theorem tA_apply_eq_trL_pr (x : Ad k ⊗[k] B) (w : Pl k) : tA x w = trL (Ew k w) _ (pr B w x) := by
  induction x with
  | zero => simp; rfl
  | add x y h h' => rw [map_add, map_add, map_add, ad_add, h, h']
  | tmul a b => rw [adelic_trace_tmul, localComponent_tmul, leftMulTrace_tmul]; exact map_smul (ev w) _ _
theorem tA_mul_tmul_eq_repr_baseChange {κ : Type} {e : Module.Basis κ k B} {e' : κ → B}
    (h : ∀ x i, trL k B (x * e' i) = e.repr x i) (x : Ad k ⊗[k] B) (i) :
    tA (x * (1 ⊗ₜ e' i)) = (e.baseChange (Ad k)).repr x i := by
  induction x with
  | zero => simp
  | add x y h h' => simp [add_mul, h, h']
  | tmul a b => simp [adelic_trace_tmul, h]
theorem trace_eq_neg_charpoly_nextCoeff₂ {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Free A M] [Module.Finite A M]
    (f : Module.End A M) : LinearMap.trace A M f = -f.charpoly.nextCoeff := by
  let b := Module.Free.chooseBasis A M
  rw [LinearMap.trace_eq_matrix_trace A b, Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
theorem tA_dag_eq_conj [Algebra.IsCentral k B] {N : ℕ} (hd : Module.finrank k B = N ^ 2) (C : AdConj k)
    (x : Ad k ⊗[k] B) : tA (dag B (adc C) x) = C.c (tA x) := by
  change LinearMap.trace _ _ (LinearMap.mulLeft _ _) = C.c (LinearMap.trace _ _ (LinearMap.mulLeft _ _))
  rw [trace_eq_neg_charpoly_nextCoeff₂, trace_eq_neg_charpoly_nextCoeff₂, charpoly_mulLeft_dagger, charpoly_mulRight_eq_charpoly_mulLeft hd, Polynomial.nextCoeff_map (adc C).c.injective, map_neg]; rfl
theorem trL_eq_card_mul_trace {K A ι : Type} [Field K] [Ring A] [Algebra K A] [Fintype ι] [DecidableEq ι]
    (ψ : A ≃ₐ[K] Matrix ι ι K) (x : A) : trL K A x = Fintype.card ι * (ψ x).trace := by
  let b := (Matrix.stdBasis K ι ι).map ψ.symm.toLinearEquiv
  rw [trL, LinearMap.comp_apply, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  have : ∀ q : ι × ι, (LinearMap.toMatrix b b (LinearMap.mul K A x)).diag q = ψ x q.1 q.1 := fun ⟨i, j⟩ => by
    have : (ψ x * Matrix.single i j (1 : K)) i j = ψ x i i := by simp
    rw [← this]
    have hr : ∀ y : A, b.repr y (i, j) = ψ y i j := fun _ => rfl
    have hb : b (i, j) = ψ.symm (Matrix.single i j 1) :=
      congrArg ψ.symm (Matrix.stdBasis_eq_single K i j)
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', hr, hb,
      _root_.map_mul, AlgEquiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun q _ => this q]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.trace,
    Matrix.diag, Finset.mul_sum]

variable (C : AdConj k) (ξ : k)
def TwistedAdelicTraceForm (y y' : Ad k ⊗[k] B) : Ad k := algebraMap k (Ad k) ξ * tA (dag B (adc C) y * y')
theorem twistedAdelicTraceForm_smul_right (a : Ad k) (y y' : Ad k ⊗[k] B) : TwistedAdelicTraceForm C ξ y (a • y') = a * TwistedAdelicTraceForm C ξ y y' := by
  simp only [TwistedAdelicTraceForm, mul_smul_comm, map_smul, smul_eq_mul]; ring
theorem twistedAdelicTraceForm_smul_left (a : Ad k) (y y' : Ad k ⊗[k] B) : TwistedAdelicTraceForm C ξ (a • y) y' = C.c a * TwistedAdelicTraceForm C ξ y y' := by
  simp only [TwistedAdelicTraceForm, dagger_smul, smul_mul_assoc, map_smul, smul_eq_mul, adc]; ring
theorem twistedAdelicTraceForm_mul_tmul_star (b : B) (y y' : Ad k ⊗[k] B) : TwistedAdelicTraceForm C ξ (y * 1 ⊗ₜ[k] b) y' = TwistedAdelicTraceForm C ξ y (y' * 1 ⊗ₜ[k] star b) := by
  rw [TwistedAdelicTraceForm, TwistedAdelicTraceForm, adjointInvolution_mul, dagger_one_tmul, mul_assoc, tA_mul_comm, mul_assoc]
theorem twistedAdelicTraceForm_mul_left (g y y' : Ad k ⊗[k] B) : TwistedAdelicTraceForm C ξ (g * y) y' = TwistedAdelicTraceForm C ξ y (dag B (adc C) g * y') := by
  rw [TwistedAdelicTraceForm, TwistedAdelicTraceForm, adjointInvolution_mul, mul_assoc]
theorem continuous_twistedAdelicTraceForm : Continuous fun p : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => TwistedAdelicTraceForm C ξ p.1 p.2 :=
  continuous_const.mul ((IsModuleTopology.continuous_of_linearMap tA).comp
    (((cont_groupAlgebraAdjoint C).comp continuous_fst).mul continuous_snd))
theorem twistedAdelicTraceForm_singleAdelicAlgebra {w u : Pl k} (h : conjPlace k w = u) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B u) : TwistedAdelicTraceForm C ξ x (singleAdelicAlgebra u y) =
    singleTerm₂ u (algebraMap k _ ξ * trL (Ew k u) _ (localDagger C h (pr B w x) * y)) := FiniteAdeleRing.ext _ fun v => by
  rw [TwistedAdelicTraceForm, ad_mul, tA_apply_eq_trL_pr, map_mul]
  by_cases e : v = u
  · subst e
    rw [singleAdele_apply_self, pr_singleAdelicAlgebra, pr_dagger_eq_localDagger C h]; rfl
  · rw [singleAdele_apply_of_ne e, pr_singleAdelicAlgebra_ne e, mul_zero, map_zero, mul_zero]
def CharacterTraceForm₂ (χ : Ad k →+ RatModInt) : Ad k ⊗[k] B →+ Ad k ⊗[k] B →+ RatModInt :=
  AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (fun y' => χ (TwistedAdelicTraceForm C ξ y y')) fun a b => by
    simp only [TwistedAdelicTraceForm, mul_add, map_add]) fun a b => AddMonoidHom.ext fun y' => by
    simp only [TwistedAdelicTraceForm, mul_add, map_add, add_mul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
theorem Ps_apply (χ : Ad k →+ RatModInt) (y y' : Ad k ⊗[k] B) : CharacterTraceForm₂ C ξ χ y y' = χ (TwistedAdelicTraceForm C ξ y y') := rfl
theorem Ps_smul (χ : Ad k →+ RatModInt) (a : Ad k) (y y' : Ad k ⊗[k] B) : CharacterTraceForm₂ C ξ χ (a • y) y' = CharacterTraceForm₂ C ξ χ y (C.c a • y') := by
  rw [Ps_apply, Ps_apply, twistedAdelicTraceForm_smul_left, twistedAdelicTraceForm_smul_right]

structure Set' (N : ℕ) (B : Type) [DivisionRing B] [Algebra k B] (ξ : k) (χ : Ad k →+ RatModInt) : Prop where
  cen : Algebra.IsCentral k B
  pos : 0 < N
  dim : Module.finrank k B = N ^ 2
  st : star ξ = -ξ
  ne : ξ ≠ 0
  chi : IsChi χ
variable {ξ} {N : ℕ} {χ : Ad k →+ RatModInt} (H : Set' N B ξ χ)
include H
theorem Ps_skew (y y' : Ad k ⊗[k] B) : CharacterTraceForm₂ C ξ χ y y' = -CharacterTraceForm₂ C ξ χ y' y := by
  have := H.cen
  rw [Ps_apply, Ps_apply, ← H.chi.conj C, ← map_neg, TwistedAdelicTraceForm, TwistedAdelicTraceForm, map_mul, ← tA_dag_eq_conj H.dim, adjointInvolution_mul, adjointInvolution_adjointInvolution,
    show C.c (algebraMap k _ ξ) = algebraMap k _ (star ξ) from (adc C).ext ξ, H.st, map_neg, neg_mul]
theorem Ps_alt (y : Ad k ⊗[k] B) : CharacterTraceForm₂ C ξ χ y y = 0 := by
  rw [← nsmul_inv two_pos y]
  set z := ((2 : ℕ) : k)⁻¹ • y
  have := Ps_skew C H z z
  rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, two_smul ℕ (CharacterTraceForm₂ C ξ χ z z), add_eq_zero_iff_eq_neg.2 this, smul_zero]
theorem Ps_bd {Y : AddSubgroup (Ad k ⊗[k] B)} (h : IsCompactOpenSubgroup₃ Y) : ∃ D : ℕ, 0 < D ∧
    (∀ x ∈ Y, ∀ y ∈ Y, CharacterTraceForm₂ C ξ χ x (D • y) = 0) ∧ ∀ y, (∀ x ∈ Y, CharacterTraceForm₂ C ξ χ x y = 0) → D • y ∈ Y := by
  obtain ⟨D₁, p₁, h₁⟩ := den_cpt (finiteIntegralAdeles k).toAddSubgroup isOpen_finiteIntegralAdeles den_ad ((h.cpt.prod h.cpt).image (continuous_twistedAdelicTraceForm C ξ))
  obtain ⟨D₂, p₂, h₂⟩ := H.chi.den
  let e := Module.finBasis k B
  obtain ⟨e', he⟩ := exists_dual e
  let x : _ → Ad k ⊗[k] B := fun i => 1 ⊗ₜ star (ξ⁻¹ • e' i)
  have hx : ∀ y i, TwistedAdelicTraceForm C ξ (x i) y = (e.baseChange (Ad k)).repr y i := fun y i => by
    rw [TwistedAdelicTraceForm, dagger_one_tmul, star_star, tA_mul_comm, TensorProduct.tmul_smul, mul_smul_comm, ← algebraMap_smul (Ad k), map_smul,
      tA_mul_tmul_eq_repr_baseChange he, smul_eq_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ H.ne, map_one, one_mul]
  obtain ⟨D₃, p₃, h₃⟩ := h.cpt_den (((hat_cpt (E := k)).prod (Set.finite_range x).isCompact).image continuous_smul)
  obtain ⟨D₄, p₄, h₄⟩ := h.cpt_den (isCompact_adelicBasisLattice e)
  refine ⟨D₁ * (D₄ * (D₂ * D₃)), by positivity, fun a ha b hb => ?_, fun y hy => ?_⟩
  · rw [mul_comm, mul_smul, map_nsmul, map_nsmul, Ps_apply, ← map_nsmul, H.chi.int _ (h₁ _ ⟨(a, b), ⟨ha, hb⟩, rfl⟩),
      smul_zero]
  · rw [mul_smul, mul_smul]
    refine nsmul_mem (h₄ _ fun i => ?_) _
    rw [mul_smul, map_nsmul, Finsupp.smul_apply]
    refine h₂ _ fun z hz => ?_
    have := hy _ (h₃ _ ⟨(C.c z, x i), ⟨c_fin H.chi C hz, i, rfl⟩, rfl⟩)
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, Ps_apply, twistedAdelicTraceForm_smul_left, C.invol, hx] at this
    exact this
omit H in
theorem ex_max {G Q : Type} [AddCommGroup G] [AddCommGroup Q] (ψ : G →+ G →+ Q) (ha : ∀ y, ψ y y = 0)
    (hs : ∀ y y', ψ y y' = -ψ y' y) (X : AddSubgroup G) (hX : ∀ y ∈ X, ∀ y' ∈ X, ψ y y' = 0) :
    ∃ Λ : AddSubgroup G, X ≤ Λ ∧ ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, ψ y y' = 0 := by
  obtain ⟨Λ, h1, h2⟩ := zorn_le_nonempty₀ {Λ : AddSubgroup G | ∀ y ∈ Λ, ∀ y' ∈ Λ, ψ y y' = 0}
    (fun c hc hch y hy => ⟨sSup c, fun a ha b hb => by
      obtain ⟨A, hA, ha⟩ := (AddSubgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 ha
      obtain ⟨A', hA', hb⟩ := (AddSubgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hb
      rcases hch.total hA hA' with e | e
      · exact hc hA' _ (e ha) _ hb
      · exact hc hA _ ha _ (e hb), fun z hz => le_sSup hz⟩) X hX
  refine ⟨Λ, h1, fun y => ⟨h2.prop y, fun hy => ?_⟩⟩
  refine h2.le_of_ge (y := Λ ⊔ AddSubgroup.zmultiples y) (fun a ha' b hb => ?_) le_sup_left
    (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples y))
  obtain ⟨a, h3, _, ⟨m, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 ha'
  obtain ⟨b, h4, _, ⟨n, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 hb
  simp [h2.prop a h3 b h4, hy b h4, ha, hs a y, hy a h3]
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
def PELDatumProperty : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (φ₀ : Qb →+* ℂ) (ξ : k)
  (χ : Ad k →+ RatModInt) (Λ : AddSubgroup (Ad k ⊗[k] B)) (a : 𝓞 k) (t n : ℤ), Set' N B ξ χ → IsCompactOpenSubgroup₃ Λ →
  (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0) → Odd t → ((a : k) : Qb) ∈ E₀ → (a : k) + star (a : k) = t →
  (a : k) * star (a : k) = n → a ≠ t - a → (∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → a - (t - a) ∉ w.asIdeal) →
  (∀ y ∈ Λ, (a : k) • y ∈ Λ) →
  (∀ φ : k →+* ℂ, φ (a : k) = φ₀ ((a : k) : Qb) → φ ≠ φ₀.comp (algebraMap k Qb) → (φ ξ).im * (φ₀ (ξ : Qb)).im < 0) →
  ∃ (D : Dat k) (b : Br (B := B) D C E₀ φ₀), D.N = N ∧ Sat b ∧ ∀ y, b.eV.symm y ∈ D.Λ ↔ y ∈ Λ
def PELLatticeProperty : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (ξ : k) (χ : Ad k →+ RatModInt),
  Set' N B ξ χ → ∃ Λ : AddSubgroup (Ad k ⊗[k] B), IsCompactOpenSubgroup₃ Λ ∧ (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0) ∧
    (∀ w, conjPlace k w ≠ w → ∀ z : Ew k w, Valued.v z ≤ 1 → ∀ y ∈ Λ, singleTerm₂ w z • y ∈ Λ) ∧
    (∀ w, conjPlace k w ≠ w → Nonempty (Spl B N w) → ∃ (ψ : Spl B N w) (c : Ew k w), c ≠ 0 ∧
      ∀ y : LocalAlgebraAt B w, singleAdelicAlgebra w y ∈ Λ ↔ IsIntegralMatrix₅ (c • ψ y)) ∧
    ∃ m : ℕ, 0 < m ∧ (∀ p : ℕ, p.Prime → p ∣ m → ∃ w, conjPlace k w = w ∧ (p : 𝓞 k) ∈ w.asIdeal) ∧
      ∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Λ, m • z • y ∈ Λ
def GFullP : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) (C : AdConj k) (ξ : k) (χ : Ad k →+ RatModInt)
  (Λ : AddSubgroup (Ad k ⊗[k] B)) (g : (Ad k ⊗[k] B)ˣ) (u : RatModInt ≃+ RatModInt), Set' N B ξ χ → IsCompactOpenSubgroup₃ Λ →
  (∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0) → (∀ y, g.val * y ∈ Λ ↔ y ∈ Λ) →
  (∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
    CharacterTraceForm₂ C ξ χ (m • (g.val * y)) (g.val * y') = u (CharacterTraceForm₂ C ξ χ (m • y) y')) → g ∈ UnitarySimilitudeShimura.GUs B C
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]

theorem mat_dual {χ : Ad k →+ RatModInt} {u : Pl k} {d : Ew k u} (hd : ∀ x : Ew k u,
    (∀ z, Valued.v z ≤ 1 → χ (singleTerm₂ u (z * x)) = 0) ↔ Valued.v (d * x) ≤ 1) (η : Ew k u) {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) (Ew k u)) :
    (∀ X, IsIntegralMatrix₅ X → χ (singleTerm₂ u (η * (X * Y).trace)) = 0) ↔ IsIntegralMatrix₅ ((d * η) • Y) := by
  refine ⟨fun h i j => ?_, fun h X hX => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← hd]
    intro z hz
    have := h (Matrix.single j i z) fun a b => by rw [Matrix.single_apply]; split_ifs <;> simp [hz]
    rwa [Matrix.trace_single_mul, smul_eq_mul, mul_left_comm] at this
  · have := (hd (η * (X * Y).trace)).2 (by
      rw [← mul_assoc, ← smul_eq_mul (d * η), ← Matrix.trace_smul, ← Matrix.mul_smul, Matrix.trace]
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul]; exact mul_le_one' (hX i j) (h j i)) 1 (by simp)
    rwa [one_mul] at this

theorem local_projection_adele_smul (w : Pl k) (a : Ad k) (y : Ad k ⊗[k] B) : pr B w (a • y) = a w • pr B w y :=
  tensorProduct_map_id_smul (ev w) a y

theorem ex_Y {N : ℕ} (hN : 0 < N) : ∃ (L : ∀ w, AddSubgroup (LocalAlgebraAt B w)) (Y : AddSubgroup (Ad k ⊗[k] B)), IsCompactOpenSubgroup₃ Y ∧
    (∀ y, y ∈ Y ↔ ∀ w, pr B w y ∈ L w) ∧ (∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Y, z • y ∈ Y) ∧
    ∀ w, Nonempty (Spl B N w) → ∃ ψ : Spl B N w, ∀ x, x ∈ L w ↔ IsIntegralMatrix₅ (ψ x) := by
  let e := Module.finBasis k B
  obtain ⟨T, hT, h⟩ := good_ae hN e
  have : ∀ w, ∃ (L : AddSubgroup (LocalAlgebraAt B w)) (M : ℕ), 0 < M ∧ (w ∉ T → M = 1) ∧ (∀ x ∈ L, M • x ∈ localBasisLattice e w) ∧
      (∀ x ∈ localBasisLattice e w, M • x ∈ L) ∧ (∀ z : Ew k w, Valued.v z ≤ 1 → ∀ x ∈ L, z • x ∈ L) ∧
      (Nonempty (Spl B N w) → ∃ ψ : Spl B N w, ∀ x, x ∈ L ↔ IsIntegralMatrix₅ (ψ x)) := fun w => by
    by_cases hs : Nonempty (Spl B N w)
    · by_cases hw : w ∈ T
      · obtain ⟨ψ⟩ := hs
        obtain ⟨M, hM, h1⟩ := exists_N (ord_top ψ).2 _ (lat_top e w).1
        obtain ⟨M', hM', h2⟩ := exists_N (lat_top e w).2 (matrixOrderSubring ψ).toAddSubgroup (ord_top ψ).1
        refine ⟨(matrixOrderSubring ψ).toAddSubgroup, M * M', by positivity, fun h => absurd hw h, fun x hx => ?_, fun x hx => ?_,
          fun z hz x hx i j => ?_, fun _ => ⟨ψ, fun x => Iff.rfl⟩⟩
        · rw [mul_comm, mul_smul]; exact nsmul_mem (h1 x hx) _
        · rw [mul_smul]; exact nsmul_mem (h2 x hx) _
        · rw [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hz (hx i j)
      · obtain ⟨ψ, hψ⟩ := (h w hw).2 hs.some
        exact ⟨localBasisLattice e w, 1, one_pos, fun _ => rfl, by simp, by simp, fun z hz x hx => lat_smul hz hx,
          fun _ => ⟨ψ, fun x => by rw [← SetLike.mem_coe, ← hψ]; rfl⟩⟩
    · exact ⟨localBasisLattice e w, 1, one_pos, fun _ => rfl, by simp, by simp, fun z hz x hx => lat_smul hz hx,
        fun h => absurd h hs⟩
  choose L M hM h1 h2 h3 h4 h5 using this
  have hd : ∀ w, M w ∣ ∏ w ∈ hT.toFinset, M w := fun w => by
    by_cases hw : w ∈ T
    · exact Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 hw)
    · rw [h1 w hw]; exact one_dvd _
  have hO : ∀ y, y ∈ Om e ↔ ∀ w, pr B w y ∈ localBasisLattice e w := fun y => by
    change (∀ i w, _) ↔ ∀ w i, _
    simp only [repr_localComponent]; exact forall_comm
  have hY : ∀ y, y ∈ (⨅ w, (L w).comap (pr B w).toRingHom.toAddMonoidHom) ↔ ∀ w, pr B w y ∈ L w := fun y => by
    simp [AddSubgroup.mem_iInf]
  refine ⟨L, _, (co_hodgeBundleFrames e).of_cmp (Finset.prod_pos fun w (_ : w ∈ hT.toFinset) => hM w) (fun y hy => (hY _).2 fun w => ?_)
    fun y hy => (hO _).2 fun w => ?_, hY, fun z hz y hy => (hY _).2 fun w => ?_, h5⟩
  · obtain ⟨c, hc⟩ := hd w
    rw [map_nsmul, hc, mul_comm, mul_smul]; exact nsmul_mem (h3 w _ ((hO _).1 hy w)) _
  · obtain ⟨c, hc⟩ := hd w
    rw [map_nsmul, hc, mul_comm, mul_smul]; exact nsmul_mem (h2 w _ ((hY _).1 hy w)) _
  · rw [local_projection_adele_smul]; exact h4 w _ (hz w) _ ((hY _).1 hy w)

def idm (S : Set (Pl k)) : Ad k := mkAd (fun u => if u ∈ S then 1 else 0)
  (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
theorem adeleIdempotent_apply (S : Set (Pl k)) (u) : idm S u = if u ∈ S then 1 else 0 := rfl
theorem idm_mem_finR (S : Set (Pl k)) : idm S ∈ finiteIntegralAdeles k := fun u => by rw [adeleIdempotent_apply]; split_ifs <;> simp
theorem adeleIdempotent_mul (S S' : Set (Pl k)) : idm S * idm S' = idm (S ∩ S') := FiniteAdeleRing.ext _ fun u => by
  rw [ad_mul, adeleIdempotent_apply, adeleIdempotent_apply, adeleIdempotent_apply]
  by_cases h : u ∈ S <;> by_cases h' : u ∈ S' <;> simp [h, h']
theorem indicatorElement_empty : idm (∅ : Set (Pl k)) = 0 := FiniteAdeleRing.ext _ fun u => by rw [adeleIdempotent_apply]; simp; rfl
theorem conj_adeleIdempotent (C : AdConj k) (S : Set (Pl k)) : C.c (idm S) = idm (conjPlace k ⁻¹' S) := FiniteAdeleRing.ext _ fun u => by
  rw [c_apply C (cPl_cPl u), adeleIdempotent_apply, adeleIdempotent_apply]
  by_cases h : conjPlace k u ∈ S <;> simp [h]
theorem idm_smul_singleAdelicAlgebra (S : Set (Pl k)) (w) (y : LocalAlgebraAt B w) : idm S • singleAdelicAlgebra w y = if w ∈ S then singleAdelicAlgebra w y else 0 :=
  ext_localComponent₂ fun u => by
    rw [local_projection_adele_smul, adeleIdempotent_apply]
    by_cases e : u = w
    · subst e; split_ifs <;> simp
    · rw [pr_singleAdelicAlgebra_ne e]; split_ifs <;> simp [pr_singleAdelicAlgebra_ne e]
theorem adeleSingle_mul_adeleIdempotent {S : Set (Pl k)} {w} (h : w ∈ S) (z : Ew k w) : singleTerm₂ w z * idm S = singleTerm₂ w z := by
  rw [single_adele_mul, adeleIdempotent_apply, if_pos h, mul_one]

theorem ex_P : ∃ P : Set (Pl k), P ∩ conjPlace k ⁻¹' P = ∅ ∧ ∀ w, conjPlace k w ≠ w ↔ w ∈ P ∨ conjPlace k w ∈ P := by
  refine ⟨{w | WellOrderingRel w (conjPlace k w)}, Set.eq_empty_of_forall_notMem fun w ⟨h1, h2⟩ => ?_, fun w => ?_⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, cPl_cPl] at h1 h2
    exact asymm h1 h2
  · simp only [Set.mem_ofPred_eq, cPl_cPl]
    refine ⟨fun h => ?_, fun h e => by rw [e, or_self] at h; exact irrefl _ h⟩
    rcases trichotomous_of WellOrderingRel w (conjPlace k w) with a | a | a
    exacts [Or.inl a, absurd a.symm h, Or.inr a]

theorem ex_m (F : Set (Pl k)) (D : ℕ) (hD : 0 < D) : ∃ m : ℕ, 0 < m ∧
    (∀ p : ℕ, p.Prime → p ∣ m → ∃ w ∈ F, (p : 𝓞 k) ∈ w.asIdeal) ∧
    ∀ w ∈ F, Valued.v (m : Ew k w) ≤ Valued.v (D : Ew k w) := by
  induction D using induction_on_primes with
  | zero => omega
  | one => exact ⟨1, one_pos, fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one, fun _ _ => le_rfl⟩
  | prime_mul p D hp ih =>
    obtain ⟨m, h0, h1, h2⟩ := ih (Nat.pos_of_mul_pos_left hD)
    by_cases h : ∃ w ∈ F, (p : 𝓞 k) ∈ w.asIdeal
    · refine ⟨p * m, Nat.mul_pos hp.pos h0, fun q hq hd => ?_, fun w hw => ?_⟩
      · rcases (Nat.Prime.dvd_mul hq).1 hd with e | e
        · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).1 e]
        · exact h1 q hq e
      · rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul]; exact mul_le_mul_right (h2 w hw) _
    · refine ⟨m, h0, h1, fun w hw => ?_⟩
      have : Valued.v (p : Ew k w) = 1 := by
        rw [← map_natCast (algebraMap k (Ew k w)), v_alg, ← map_natCast (algebraMap (𝓞 k) k),
          HeightOneSpectrum.valuation_of_algebraMap]
        exact le_antisymm (w.intValuation_le_one _)
          (not_lt.1 fun h' => h ⟨w, hw, (w.intValuation_lt_one_iff_mem _).1 h'⟩)
      rw [Nat.cast_mul, map_mul, this, one_mul]; exact h2 w hw
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]
variable (C : AdConj k) {ξ : k} {N : ℕ} {χ : Ad k →+ RatModInt} (H : Set' N B ξ χ)
include H
theorem loc_dual {w u : Pl k} (h : conjPlace k w = u) (ψ : Spl B N w) : ∃ (ψ' : Spl B N u) (c : Ew k u), c ≠ 0 ∧
    (∀ y, (∀ x, IsIntegralMatrix₅ (ψ x) → CharacterTraceForm₂ C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = 0) ↔ IsIntegralMatrix₅ (c • ψ' y)) ∧
    ∀ x, (∀ y, IsIntegralMatrix₅ (c • ψ' y) → CharacterTraceForm₂ C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = 0) → IsIntegralMatrix₅ (ψ x) := by
  have h' := cPl_symm h
  obtain ⟨ψ', hψ⟩ := transport C h' ψ
  obtain ⟨d, d0, hd⟩ := H.chi.loc u
  set η : Ew k u := algebraMap k _ ξ * N
  have η0 : η ≠ 0 := mul_ne_zero (by simpa using H.ne) (by exact_mod_cast H.pos.ne')
  have e : ∀ x y, CharacterTraceForm₂ C ξ χ (singleAdelicAlgebra w x) (singleAdelicAlgebra u y) = χ (singleTerm₂ u (η * (ψ' (localDagger C h x) * ψ' y).trace)) := fun x y => by
    rw [Ps_apply, twistedAdelicTraceForm_singleAdelicAlgebra C ξ h, pr_singleAdelicAlgebra, trL_eq_card_mul_trace ψ', map_mul ψ', Fintype.card_fin, mul_assoc]
  have i : ∀ x, IsIntegralMatrix₅ (ψ' (localDagger C h x)) ↔ IsIntegralMatrix₅ (ψ x) := fun x => by
    have := hψ (localDagger C h x)
    rwa [localDagger_localDagger] at this
  have c0 := mul_ne_zero d0 η0
  refine ⟨ψ', d * η, c0, fun y => ?_, fun x hx => ?_⟩
  · rw [← mat_dual hd]
    refine ⟨fun a X hX => ?_, fun a x hx => by rw [e]; exact a _ ((i x).2 hx)⟩
    have := a (localDagger C h' (ψ'.symm X)) ((i _).1 (by rwa [localDagger_localDagger, ψ'.apply_symm_apply]))
    rwa [e, localDagger_localDagger, ψ'.apply_symm_apply] at this
  · have := (mat_dual hd η ((d * η)⁻¹ • ψ' (localDagger C h x))).1 fun Z hZ => by
      have := hx (ψ'.symm ((d * η)⁻¹ • Z)) (by rwa [ψ'.apply_symm_apply, smul_inv_smul₀ c0])
      rwa [e, ψ'.apply_symm_apply, Matrix.trace_mul_comm, Matrix.smul_mul, ← Matrix.mul_smul] at this
    rwa [smul_inv_smul₀ c0, i] at this

omit H in
theorem characterTraceForm_singleAdelicAlgebra₂ {w u : Pl k} (h : conjPlace k w = u) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B u) :
    CharacterTraceForm₂ C ξ χ x (singleAdelicAlgebra u y) = CharacterTraceForm₂ C ξ χ (singleAdelicAlgebra w (pr B w x)) (singleAdelicAlgebra u y) := by
  rw [Ps_apply, Ps_apply, twistedAdelicTraceForm_singleAdelicAlgebra C ξ h, twistedAdelicTraceForm_singleAdelicAlgebra C ξ h, pr_singleAdelicAlgebra]

omit H in
theorem pelLatticeProperty_holds : PELLatticeProperty := by
  intro k _ _ _ B _ _ _ _ _ N C ξ χ H
  obtain ⟨L, Y, hY, mY, sY, ψY⟩ := ex_Y (k := k) (B := B) H.pos
  obtain ⟨P, P1, P2⟩ := ex_P (k := k)
  obtain ⟨D, D0, D1, D2⟩ := Ps_bd C H hY
  let Y' : AddSubgroup (Ad k ⊗[k] B) := ⨅ x ∈ Y, (CharacterTraceForm₂ C ξ χ x).ker
  have mY' : ∀ y, y ∈ Y' ↔ ∀ x ∈ Y, CharacterTraceForm₂ C ξ χ x y = 0 := fun y => by simp [Y', AddSubgroup.mem_iInf]
  have sY' : ∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Y', z • y ∈ Y' := fun z hz y hy => (mY' _).2 fun x hx => by
    rw [← C.invol z, ← Ps_smul]; exact (mY' _).1 hy _ (sY _ (c_fin H.chi C hz) _ hx)
  set Q := conjPlace k ⁻¹' P with hQ
  let F : Set (Pl k) := {w | conjPlace k w = w}
  have cQ : conjPlace k ⁻¹' Q = P := Set.ext fun w => by simp [Q, cPl_cPl]
  have cF : conjPlace k ⁻¹' F = F := Set.ext fun w => by simp only [F, Set.mem_preimage, Set.mem_ofPred_eq, cPl_cPl, eq_comm]
  have PF : P ∩ F = ∅ := Set.eq_empty_of_forall_notMem fun w ⟨a, b⟩ => (P2 w).2 (Or.inl a) b
  have QF : Q ∩ F = ∅ := Set.eq_empty_of_forall_notMem fun w ⟨a, b⟩ => (P2 w).2 (Or.inr a) b
  have nPQ : ∀ w ∈ P, w ∉ Q := fun w a b => Set.eq_empty_iff_forall_notMem.1 P1 w ⟨a, b⟩
  have sum : idm P + idm Q + idm F = 1 := FiniteAdeleRing.ext _ fun w => by
    rw [ad_add, ad_add, adeleIdempotent_apply, adeleIdempotent_apply, adeleIdempotent_apply, show (1 : Ad k) w = 1 from rfl]
    by_cases a : w ∈ P
    · simp [a, nPQ w a, show w ∉ F from (P2 w).2 (Or.inl a)]
    · by_cases b : w ∈ Q
      · simp [a, b, show w ∉ F from (P2 w).2 (Or.inr b)]
      · have : w ∈ F := by_contra fun c => ((P2 w).1 c).elim a b
        simp [a, b, this]
  have dec : ∀ v : Ad k ⊗[k] B, v = idm P • v + idm Q • v + idm F • v := fun v => by
    rw [← add_smul, ← add_smul, sum, one_smul]
  have sq : ∀ (S : Set (Pl k)) (v v' : Ad k ⊗[k] B), CharacterTraceForm₂ C ξ χ (idm S • v) v' =
      CharacterTraceForm₂ C ξ χ (idm S • v) (idm (conjPlace k ⁻¹' S) • v') := fun S v v' => by
    rw [← conj_adeleIdempotent C, ← Ps_smul, smul_smul, adeleIdempotent_mul, Set.inter_self]
  let ml : Ad k → Ad k ⊗[k] B →+ Ad k ⊗[k] B := fun a => DistribSMul.toAddMonoidHom _ a
  let X : AddSubgroup (Ad k ⊗[k] B) := Y.comap (ml (idm P)) ⊓ Y'.comap (ml (idm Q)) ⊓ (Y ⊓ Y').comap (ml (idm F))
  have mX : ∀ v, v ∈ X ↔ (idm P • v ∈ Y ∧ idm Q • v ∈ Y') ∧ idm F • v ∈ Y ∧ idm F • v ∈ Y' := fun v => Iff.rfl
  obtain ⟨Λ, hX, hΛ⟩ := ex_max (CharacterTraceForm₂ C ξ χ) (Ps_alt C H) (Ps_skew C H) X fun v hv v' hv' => by
    rw [mX] at hv hv'
    rw [dec v, map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply, sq P, sq Q, sq F, cQ, cF,
      (mY' _).1 hv'.1.2 _ hv.1.1, (mY' _).1 hv'.2.2 _ hv.2.1, Ps_skew C H, (mY' _).1 hv.1.2 _ hv'.1.1]
    simp
  have iP : ∀ v, idm P • v ∈ Y → idm P • v ∈ Λ := fun v hv => hX ((mX _).2 (by
    simp only [smul_smul, adeleIdempotent_mul, Set.inter_self, Set.inter_comm Q P, Set.inter_comm F P, P1, PF, indicatorElement_empty, zero_smul,
      zero_mem, hv, and_self]))
  have iQ : ∀ v, idm Q • v ∈ Y' → idm Q • v ∈ Λ := fun v hv => hX ((mX _).2 (by
    simp only [smul_smul, adeleIdempotent_mul, Set.inter_self, Set.inter_comm F Q, P1, QF, indicatorElement_empty, zero_smul,
      zero_mem, hv, and_self]))
  have i0 : ∀ v ∈ Y, v ∈ Y' → v ∈ Λ := fun v a b => hX ((mX _).2
    ⟨⟨sY _ (idm_mem_finR _) _ a, sY' _ (idm_mem_finR _) _ b⟩, sY _ (idm_mem_finR _) _ a, sY' _ (idm_mem_finR _) _ b⟩)
  have oQ : ∀ v ∈ Λ, idm Q • v ∈ Y' := fun v hv => (mY' _).2 fun x hx => by
    rw [← conj_adeleIdempotent C, ← Ps_smul]; exact (hΛ _).1 (iP x (sY _ (idm_mem_finR _) _ hx)) _ hv
  have sQ : ∀ z ∈ finiteIntegralAdeles k, ∀ v ∈ Λ, (z * idm Q) • v ∈ Λ := fun z hz v hv => by
    have := sY' z hz _ (oQ v hv)
    rw [smul_comm] at this
    rw [mul_comm, mul_smul]; exact iQ _ this
  have sP : ∀ z ∈ finiteIntegralAdeles k, ∀ v ∈ Λ, (z * idm P) • v ∈ Λ := fun z hz v hv => (hΛ _).2 fun v' hv' => by
    rw [Ps_smul, map_mul, conj_adeleIdempotent]; exact (hΛ _).1 hv _ (sQ _ (c_fin H.chi C hz) _ hv')
  have DY' : ∀ y ∈ Y, D • y ∈ Y' := fun y hy => (mY' _).2 fun x hx => D1 x hx y hy
  have DY : ∀ y ∈ Y, D • y ∈ Λ := fun y hy => i0 _ (nsmul_mem hy _) (DY' y hy)
  have DL : ∀ v ∈ Λ, D • D • v ∈ Y := fun v hv => D2 _ fun x hx => by
    rw [map_nsmul, ← AddMonoidHom.nsmul_apply, ← map_nsmul]; exact (hΛ _).1 (DY x hx) _ hv
  refine ⟨Λ, hY.of_cmp (Nat.mul_pos D0 D0) (fun y hy => ?_) fun y hy => ?_, hΛ, fun w hw z hz y hy => ?_,
    fun w hw hs => ?_, ?_⟩
  · rw [mul_smul]; exact nsmul_mem (DY y hy) _
  · rw [mul_smul]; exact DL y hy
  · rcases (P2 w).1 hw with a | a
    · rw [← adeleSingle_mul_adeleIdempotent a]; exact sP _ (sgl_mem_finR hz) _ hy
    · rw [← adeleSingle_mul_adeleIdempotent (S := Q) a]; exact sQ _ (sgl_mem_finR hz) _ hy
  · have key : ∀ w ∈ P, ∀ u, conjPlace k w = u → Nonempty (Spl B N w) → ∃ (ψ : Spl B N w) (ψ' : Spl B N u) (c : Ew k u),
        c ≠ 0 ∧ (∀ y, singleAdelicAlgebra w y ∈ Λ ↔ IsIntegralMatrix₅ (ψ y)) ∧ ∀ y, singleAdelicAlgebra u y ∈ Λ ↔ IsIntegralMatrix₅ (c • ψ' y) := fun w a u h hs => by
      obtain ⟨ψ, hψ⟩ := ψY w hs
      obtain ⟨ψ', c, c0, l1, l2⟩ := loc_dual C H h ψ
      have uQ : u ∈ Q := by change conjPlace k u ∈ P; rwa [cPl_symm h]
      have sw : ∀ x, IsIntegralMatrix₅ (ψ x) → singleAdelicAlgebra w x ∈ Y := fun x hx => (mY _).2 fun v => by
        by_cases e : v = w
        · subst e; rw [pr_singleAdelicAlgebra]; exact (hψ x).2 hx
        · rw [pr_singleAdelicAlgebra_ne e]; exact zero_mem _
      have k1 : ∀ x, IsIntegralMatrix₅ (ψ x) → singleAdelicAlgebra w x ∈ Λ := fun x hx => by
        have := iP (singleAdelicAlgebra w x)
        rw [idm_smul_singleAdelicAlgebra, if_pos a] at this
        exact this (sw x hx)
      have k2 : ∀ y, IsIntegralMatrix₅ (c • ψ' y) → singleAdelicAlgebra u y ∈ Λ := fun y hy => by
        have := iQ (singleAdelicAlgebra u y)
        rw [idm_smul_singleAdelicAlgebra, if_pos uQ] at this
        refine this ((mY' _).2 fun x hx => ?_)
        rw [characterTraceForm_singleAdelicAlgebra₂ C h]; exact (l1 y).2 hy _ ((hψ _).1 ((mY _).1 hx w))
      exact ⟨ψ, ψ', c, c0, fun x => ⟨fun hx => l2 x fun y hy => (hΛ _).1 hx _ (k2 y hy), k1 x⟩,
        fun y => ⟨fun hy => (l1 y).1 fun x hx => (hΛ _).1 (k1 x hx) _ hy, k2 y⟩⟩
    rcases (P2 w).1 hw with a | a
    · obtain ⟨ψ, -, -, -, h1, -⟩ := key w a _ rfl hs
      exact ⟨ψ, 1, one_ne_zero, by simpa using h1⟩
    · obtain ⟨-, ψ', c, c0, -, h1⟩ := key _ a w (cPl_cPl w) ⟨(transport C (cPl_cPl w) hs.some).choose⟩
      exact ⟨ψ', c, c0, h1⟩
  · have D3 : 0 < D * (D * D) := by positivity
    obtain ⟨m, m0, m1, m2⟩ := ex_m F _ D3
    refine ⟨m, m0, m1, fun z hz y hy => ?_⟩
    rw [dec y, smul_add, smul_add, smul_add, smul_add, smul_smul z, smul_smul z, smul_smul z]
    refine add_mem (nsmul_mem (add_mem (sP z hz y hy) (sQ z hz y hy)) m |> fun h => by rwa [smul_add] at h) ?_
    let z' : Ad k := (m : Ad k) * algebraMap k (Ad k) ((D * (D * D) : ℕ) : k)⁻¹ * idm F
    have hz' : z' ∈ finiteIntegralAdeles k := fun w => by
      simp only [z', ad_mul, adeleIdempotent_apply]
      split_ifs with a
      · have n0 : Valued.v ((D * (D * D) : ℕ) : Ew k w) ≠ 0 := by
          rw [Valuation.ne_zero_iff]; exact_mod_cast D3.ne'
        rw [mul_one, ← ev_apply, ← ev_apply, map_natCast, AlgHom.commutes, map_inv₀, map_natCast, map_mul, map_inv₀,
          mul_inv_le_iff₀ (zero_lt_iff.2 n0), one_mul]
        exact m2 w a
      · simp
    have : m • (z * idm F) • y = D • (z * z') • D • D • y := by
      simp only [← Nat.cast_smul_eq_nsmul (Ad k), smul_smul]
      congr 1
      have := nat_inv (k := k) D3
      push_cast at this
      simp only [z']; push_cast
      linear_combination (-(m : Ad k) * z * idm F) * this
    rw [this]
    exact DY _ (sY _ (mul_mem hz hz') _ (DL y hy))
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
theorem nat_mem {k : Type} [Field k] [NumberField k] (w : Pl k) (m : ℕ) (hm : 0 < m) (h : (m : 𝓞 k) ∈ w.asIdeal) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 k) ∈ w.asIdeal := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using h)) w.isPrime.ne_top
  | prime_mul p D hp ih =>
    rw [Nat.cast_mul] at h
    rcases w.isPrime.mem_or_mem h with a | a
    · exact ⟨p, hp, dvd_mul_right _ _, a⟩
    · obtain ⟨q, h1, h2, h3⟩ := ih (Nat.pos_of_mul_pos_left hm) a
      exact ⟨q, h1, h2.mul_left _, h3⟩
end UnitaryShimuraModels.PELDatumExistence
namespace UnitaryShimuraModels
open PELDatumExistence
theorem divisionAlgebraDatumExists_of_properties (hD : PELDatumProperty) (hV : DivisionPlaceProperty) (hL : LocalDatumProperty) : DivisionAlgebraDatumExists := by
  intro k E₀ _ _ B _ _ _ _ _ N C S φ₀ hb hN hd
  obtain ⟨two, ω, t, n, ot, mem, tr, nm, ne, dis⟩ := omP_holds k E₀ hb
  obtain ⟨χ, hχ⟩ := ex_chi (k := k)
  have ne' : star (ω : k) ≠ ω := fun e => ne (by
    rw [e] at tr
    apply RingOfIntegers.coe_injective
    change (ω : k) = algebraMap (𝓞 k) k (t - ω)
    rw [map_sub, map_intCast, ← tr]; exact (add_sub_cancel_right _ _).symm)
  obtain ⟨ξ, x1, x2, x3⟩ := xiP_holds k (φ₀.comp (algebraMap k Qb)) ω ne'
  have H : Set' N B ξ χ := ⟨hd.central, by omega, hd.dim, x1, x2, hχ⟩
  obtain ⟨Λ, co, sd, st, lc, m, m0, m1, m2⟩ := pelLatticeProperty_holds k B N C ξ χ H
  have ns : ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → (m : 𝓞 k) ∉ w.asIdeal := fun w hw h => by
    obtain ⟨p, hp, pm, pw⟩ := nat_mem w m m0 h
    obtain ⟨u, hu, pu⟩ := m1 p hp pm
    have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hb hw hp pw pu
    rw [hu] at this; tauto
  have om : Odd m := Nat.not_even_iff_odd.1 fun e => by
    obtain ⟨u, hu, pu⟩ := m1 2 Nat.prime_two e.two_dvd
    exact UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne (two u (by simpa using pu)) hu
  have mk : (m : k) ≠ 0 := by exact_mod_cast m0.ne'
  have cs : (((m : 𝓞 k) * ω : 𝓞 k) : k) = m * (ω : k) := by simp
  have fac : (m : 𝓞 k) * ω - (((m * t : ℤ) : 𝓞 k) - m * ω) = m * (ω - (t - ω)) := by push_cast; ring
  obtain ⟨D, b, e, sat, hΛ⟩ := hD k E₀ B N C φ₀ ξ χ Λ (m * ω) (m * t) (m * m * n) H co sd
    (om.natCast.mul ot) (by
      rw [cs]; push_cast; exact mul_mem (natCast_mem _ _) mem)
    (by rw [cs, star_mul', star_natCast, ← mul_add, tr]; simp)
    (by rw [cs, star_mul', star_natCast, mul_mul_mul_comm, nm]; simp)
    (fun h => by
      rw [← sub_eq_zero, fac, mul_eq_zero, sub_eq_zero] at h
      exact h.elim (by exact_mod_cast m0.ne') ne)
    (fun w hw h => by
      rw [fac] at h
      exact (w.isPrime.mem_or_mem h).elim (ns w hw) (dis w hw))
    (fun y hy => by
      have := m2 _ ((algebraMap_mem_finiteIntegralAdeles_iff (ω : k)).2 ω.2) y hy
      rwa [algebraMap_smul, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← cs] at this)
    (fun φ h h' => x3 φ (by
      replace h : φ (((m : 𝓞 k) * ω : 𝓞 k) : k) = (φ₀.comp (algebraMap k Qb)) (((m : 𝓞 k) * ω : 𝓞 k) : k) := h
      rw [cs, map_mul, map_mul, map_natCast, map_natCast] at h
      exact mul_left_cancel₀ (by exact_mod_cast m0.ne') h) h')
  subst e
  have stab : ∀ w, conjPlace k w ≠ w → Stab b w := fun w hw z hz y hy =>
    (hΛ _).2 (st w hw z hz _ ((hΛ _).1 (by simpa using hy)))
  refine ⟨D, b, rfl, fun w hw hs => ?_, fun s hs => hV k E₀ B C φ₀ D b s sat (stab s (hd.spl s hs).1) (hd.div s hs)⟩
  obtain ⟨ψ, c, c0, h⟩ := lc w (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hw) hs
  obtain ⟨l, hl⟩ := hL k E₀ B C φ₀ D b w ψ c hb sat (fun u hu => stab u (UnitarySimilitudeShimura.AdelicSimilitudeGroup.split_ne hu)) hw c0
    fun y => (hΛ _).trans (h y)
  exact ⟨l, ψ, hl⟩
end UnitaryShimuraModels
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitaryShimuraModels.PELDatumExistence
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumConstruction
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]

theorem rank_eq {A W : Type} [AddCommGroup A] [AddCommGroup W] [Module ℚ W] (f : A →+ W)
    (hf : Function.Injective f) (hs : ∀ w, ∃ (n : ℕ) (a : A), 0 < n ∧ n • w = f a) :
    Module.finrank ℤ A = Module.finrank ℚ W := by
  have : IsLocalizedModule (nonZeroDivisors ℤ) f.toIntLinearMap :=
    { map_units := fun s => by
        have hs : ((s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero s
        rw [Module.End.isUnit_iff]
        refine ⟨fun x y e => ?_, fun y => ⟨((s : ℤ) : ℚ)⁻¹ • y, ?_⟩⟩
        · apply smul_right_injective W hs
          simpa [Int.cast_smul_eq_zsmul] using e
        · simp [← Int.cast_smul_eq_zsmul ℚ, smul_smul, hs]
      surj := fun w => by
        obtain ⟨n, a, hn, e⟩ := hs w
        exact ⟨⟨a, ⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩⟩, by simpa using e⟩
      exists_of_eq := fun e => ⟨1, by rw [hf e]⟩ }
  rw [← IsLocalizedModule.finrank_eq (nonZeroDivisors ℤ) f.toIntLinearMap le_rfl, Module.finrank, Module.finrank,
    IsLocalization.rank_eq ℚ (nonZeroDivisors ℤ) le_rfl]

theorem rank_B {A : Type} [AddCommGroup A] (f : A →+ B)
    (hf : Function.Injective f) (hs : ∀ w, ∃ (n : ℕ) (a : A), 0 < n ∧ n • w = f a) :
    Module.finrank ℤ A = Module.finrank ℚ k * Module.finrank k B := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap k B).injective).1 inferInstance
  rw [rank_eq f hf hs, Module.finrank_mul_finrank]

theorem ff {A : Type} [AddCommGroup A] (f : A →+ B) (hf : Function.Injective f) {Λ : AddSubgroup (Ad k ⊗[k] B)}
    (h : IsCompactOpenSubgroup₃ Λ) {M : ℕ} (hM : 0 < M) (hb : ∀ a, M • (1 : Ad k) ⊗ₜ[k] f a ∈ Λ) :
    Module.Finite ℤ A ∧ Module.Free ℤ A := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap k B).injective).1 inferInstance
  obtain ⟨M', hM', h1⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact (Module.finBasis k B) h.cpt
  have := Module.Finite.iff_fg.2 (fg_of_nsmul_mem_adelicBasisLattice (Module.finBasis k B) (M' * M) (by positivity)
    (LinearMap.range f.toIntLinearMap) (by rintro _ ⟨a, rfl⟩; rw [mul_smul]; exact h1 _ (hb a)))
  let e := LinearEquiv.ofInjective f.toIntLinearMap hf
  exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

def LatticeRightStarOrder (Λ : AddSubgroup (Ad k ⊗[k] B)) : StarSubalgebra ℤ Bᵐᵒᵖ where
  carrier := {β | ∀ y ∈ Λ, y * 1 ⊗ₜ[k] β.unop ∈ Λ ∧ y * 1 ⊗ₜ[k] star β.unop ∈ Λ}
  mul_mem' {a b} ha hb y hy := by
    have e : ∀ c d : B, y * 1 ⊗ₜ[k] (c * d) = y * 1 ⊗ₜ[k] c * 1 ⊗ₜ[k] d := fun c d => by simp [mul_assoc]
    rw [MulOpposite.unop_mul, star_mul, e, e]
    exact ⟨(ha _ (hb y hy).1).1, (hb _ (ha y hy).2).2⟩
  add_mem' {a b} ha hb y hy := by
    rw [MulOpposite.unop_add, star_add, TensorProduct.tmul_add, TensorProduct.tmul_add, mul_add, mul_add]
    exact ⟨add_mem (ha y hy).1 (hb y hy).1, add_mem (ha y hy).2 (hb y hy).2⟩
  algebraMap_mem' n y hy := by
    have : y * 1 ⊗ₜ[k] (n : B) ∈ Λ := by
      have := map_intCast (Algebra.TensorProduct.includeRight (R := k) (A := Ad k) (B := B)) n
      rw [Algebra.TensorProduct.includeRight_apply] at this
      rw [this, ← zsmul_eq_mul']; exact zsmul_mem hy _
    simpa using this
  star_mem' {a} ha y hy := by simpa using (ha y hy).symm

variable (Λ : AddSubgroup (Ad k ⊗[k] B))
def orderToAlgebra : LatticeRightStarOrder Λ →+ B := AddMonoidHom.mk' (fun o => o.1.unop) fun _ _ => rfl
theorem fO_injective : Function.Injective (orderToAlgebra Λ) := fun _ _ e => Subtype.ext (MulOpposite.unop_injective e)
instance modO : Module (LatticeRightStarOrder Λ) (Ad k ⊗[k] B) := Module.compHom _
  ((RingHom.op (Algebra.TensorProduct.includeRight (R := k) (A := Ad k) (B := B)).toRingHom).comp
    (LatticeRightStarOrder Λ).subtype.toRingHom)
theorem O_smul (o : LatticeRightStarOrder Λ) (y : Ad k ⊗[k] B) : o • y = y * 1 ⊗ₜ[k] o.1.unop := rfl
def LatticeAsOrderModule : Submodule (LatticeRightStarOrder Λ) (Ad k ⊗[k] B) := { Λ with smul_mem' := fun o y hy => (o.2 y hy).1 }
theorem mem_Lm {y} : y ∈ LatticeAsOrderModule Λ ↔ y ∈ Λ := Iff.rfl

theorem mul_alg (a : k) (y : Ad k ⊗[k] B) : y * 1 ⊗ₜ[k] algebraMap k B a = a • y := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, mul_smul_comm, ← Algebra.TensorProduct.one_def, mul_one]
theorem alg_cen {a : k} (h : MulOpposite.op (algebraMap k B a) ∈ LatticeRightStarOrder Λ) :
    (⟨_, h⟩ : LatticeRightStarOrder Λ) ∈ Subring.center (LatticeRightStarOrder Λ) :=
  Subring.mem_center_iff.2 fun o => fO_injective Λ (Algebra.commutes a o.1.unop)

variable {Λ} (h : IsCompactOpenSubgroup₃ Λ)
include h
theorem O_span (b : B) : ∃ (n : ℕ) (o : LatticeRightStarOrder Λ), 0 < n ∧ n • b = orderToAlgebra Λ o := by
  obtain ⟨n, hn, h1⟩ := h.mulR (1 ⊗ₜ[k] b)
  obtain ⟨m, hm, h2⟩ := h.mulR (1 ⊗ₜ[k] star b)
  refine ⟨n * m, ⟨MulOpposite.op ((n * m) • b), fun y hy => ?_⟩, by positivity, rfl⟩
  rw [MulOpposite.unop_op, star_nsmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, mul_smul_comm, mul_smul_comm]
  refine ⟨?_, ?_⟩
  · rw [mul_comm, mul_smul]; exact nsmul_mem (h1 y hy) _
  · rw [mul_smul]; exact nsmul_mem (h2 y hy) _

theorem latticeRightStarOrder_finite_free : Module.Finite ℤ (LatticeRightStarOrder Λ) ∧ Module.Free ℤ (LatticeRightStarOrder Λ) := by
  obtain ⟨M, hM, h1⟩ := h.den 1
  exact ff (orderToAlgebra Λ) (fO_injective Λ) h hM fun o => by
    have := (o.2 _ h1).1
    rwa [smul_mul_assoc, one_mul] at this

theorem ex_tau [Algebra.IsCentral k B] : ∃ τ : Subring.center (LatticeRightStarOrder Λ) →+* 𝓞 k,
    (∀ z, z.1.1.unop = algebraMap k B (τ z : k)) ∧ Function.Injective τ ∧
      Module.finrank ℤ (Subring.center (LatticeRightStarOrder Λ)) = Module.finrank ℚ k := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap k B).injective).1 inferInstance
  have h1 : ∀ z : Subring.center (LatticeRightStarOrder Λ), ∃ a : k, algebraMap k B a = z.1.1.unop := fun z => by
    refine (Algebra.IsCentral.mem_center_iff k).1 (Subalgebra.mem_center_iff.2 fun b => ?_) |>.imp fun _ e => e.symm
    obtain ⟨n, o, hn, e⟩ := O_span h b
    have : z.1.1.unop * orderToAlgebra Λ o = orderToAlgebra Λ o * z.1.1.unop := congrArg (orderToAlgebra Λ) (Subring.mem_center_iff.1 z.2 o)
    rw [← e, mul_smul_comm, smul_mul_assoc] at this
    exact (nsmul_right_injective hn.ne' this).symm
  choose t ht using h1
  have i := (algebraMap k B).injective
  let τ : Subring.center (LatticeRightStarOrder Λ) →+* k :=
    { toFun := t
      map_one' := i (by rw [ht, map_one]; rfl)
      map_zero' := i (by rw [ht, map_zero]; rfl)
      map_add' := fun a b => i (by rw [map_add, ht, ht, ht]; rfl)
      map_mul' := fun a b => i (by rw [mul_comm (t a), map_mul, ht, ht, ht]; rfl) }
  have hi : Function.Injective τ := fun a b e =>
    Subtype.ext (fO_injective Λ (((ht a).symm.trans (congrArg _ e)).trans (ht b)))
  have := (latticeRightStarOrder_finite_free h).1
  have : Module.Finite ℤ (Subring.center (LatticeRightStarOrder Λ)) :=
    Module.Finite.of_injective (Subring.center (LatticeRightStarOrder Λ)).subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  refine ⟨τ.codRestrict (integralClosure ℤ k) fun z =>
    (Algebra.IsIntegral.isIntegral (R := ℤ) z).map τ.toIntAlgHom, fun z => (ht z).symm,
    fun a b e => hi (congrArg Subtype.val e), rank_eq τ.toAddMonoidHom hi fun x => ?_⟩
  obtain ⟨n, o, hn, e⟩ := O_span h (algebraMap k B x)
  have m : MulOpposite.op (algebraMap k B (n • x)) ∈ LatticeRightStarOrder Λ := by rw [map_nsmul, e]; exact o.2
  exact ⟨n, ⟨_, alg_cen Λ m⟩, hn, i (ht ⟨_, alg_cen Λ m⟩).symm⟩

theorem ex_e {m : ℕ} (hm : Module.finrank ℚ k * Module.finrank k B = m) : ∃ e : Fin m → Ad k ⊗[k] B,
    (∀ j, e j ∈ Λ) ∧
    (∀ (n : ℕ) (y), 0 < n → y ∈ Λ → ∃ (c : Fin m → ℤ) (z : _), z ∈ Λ ∧ y = ∑ j, c j • e j + n • z) ∧
    ∀ (n : ℕ) (c : Fin m → ℤ) (z), z ∈ Λ → ∑ j, c j • e j = n • z → ∀ j, (n : ℤ) ∣ c j := by
  let r := (Algebra.TensorProduct.includeRight (R := k) (A := Ad k) (B := B))
  have ri : Function.Injective r := by
    obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField k)
    have := (ev (E := k) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k (Ad k)).injective
  let L : AddSubgroup B := Λ.comap r.toRingHom.toAddMonoidHom
  obtain ⟨_, _⟩ := ff L.subtype Subtype.val_injective h one_pos fun a => by rw [one_smul]; exact a.2
  have hr : Module.finrank ℤ L = m := (rank_B L.subtype Subtype.val_injective fun w => by
    obtain ⟨n, hn, h1⟩ := h.den (r w)
    exact ⟨n, ⟨n • w, by rw [← map_nsmul] at h1; exact h1⟩, hn, rfl⟩).trans hm
  let b := Module.finBasisOfFinrankEq ℤ L hr
  let s : L →+ Ad k ⊗[k] B := r.toRingHom.toAddMonoidHom.comp L.subtype
  have si : Function.Injective s := ri.comp Subtype.val_injective
  have hs : ∀ c : Fin m → ℤ, ∑ j, c j • s (b j) = s (∑ j, c j • b j) := fun c => by simp only [map_sum, map_zsmul]
  refine ⟨fun j => s (b j), fun j => (b j).2, fun n y hn hy => ?_, fun n c z hz e j => ?_⟩
  · obtain ⟨β, z, hz, e⟩ := h.approx y hn
    have : β ∈ L := by
      have := sub_mem hy (nsmul_mem hz n)
      rwa [e, add_sub_cancel_right] at this
    exact ⟨b.repr ⟨β, this⟩, z, hz, by rw [hs, b.sum_repr]; exact e⟩
  · rw [hs] at e
    obtain ⟨β, hβ⟩ : ∃ β : L, ∑ j, c j • b j = n • β := by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact ⟨0, si (by simpa using e)⟩
      · have : r ((n : k)⁻¹ • ((∑ j, c j • b j : L) : B)) = z := by
          rw [map_smul, ← inv_nsmul hn z, ← e]; rfl
        refine ⟨⟨_, by change r _ ∈ Λ; rw [this]; exact hz⟩, si ?_⟩
        rw [e, map_nsmul]; exact congrArg _ this.symm
    have := congrArg (fun x => b.repr x j) hβ
    simp only [b.repr_sum_self, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at this
    exact ⟨_, this⟩
end UnitaryShimuraModels.PELDatumConstruction
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter UnitaryShimuraModels.PELDatumExistence
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumConstruction
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]
variable {C : AdConj k} {ξ : k} {χ : Ad k →+ RatModInt} {Λ : AddSubgroup (Ad k ⊗[k] B)}

theorem G_smul (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (y : Ad k ⊗[k] B) : δ • y = δ.1.val * y := rfl

theorem sat (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0) {β : B} (hβ : ∀ y ∈ Λ, y * 1 ⊗ₜ[k] β ∈ Λ) :
    MulOpposite.op β ∈ LatticeRightStarOrder Λ := fun y hy => ⟨hβ y hy, (hd _).2 fun y' hy' => by
  rw [Ps_apply, twistedAdelicTraceForm_mul_tmul_star, star_star, ← Ps_apply]
  exact (hd y).1 hy _ (hβ y' hy')⟩

theorem g_sim (hχ : IsChi χ) (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧
    ∀ y y' : Ad k ⊗[k] B, CharacterTraceForm₂ C ξ χ (δ • y) (δ • y') = u (CharacterTraceForm₂ C ξ χ ((algebraMap ℚ k c) • y) y') := by
  obtain ⟨ν, hν⟩ := δ.2
  obtain ⟨c, u, hc, h⟩ := hχ.sim ν
  refine ⟨c, u, hc, fun y y' => ?_⟩
  rw [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one] at hν
  have e : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) * y' = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) • y' := by
    rw [Algebra.smul_def]; rfl
  rw [G_smul, G_smul, Ps_apply, twistedAdelicTraceForm_mul_left, ← mul_assoc, hν, e, twistedAdelicTraceForm_smul_right, h, Ps_apply, ← algebraMap_smul (Ad k), twistedAdelicTraceForm_smul_left, C.ext]
  simp

theorem g_end (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0)
    (α : (_ ⧸ LatticeAsOrderModule Λ) →ₗ[LatticeRightStarOrder Λ] (_ ⧸ LatticeAsOrderModule Λ)) : ∃ g, ∀ y, α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ (g * y) :=
  h.exists_eq_mul_left_of_linear (LatticeAsOrderModule Λ).mkQ.toAddMonoidHom (α.comp (LatticeAsOrderModule Λ).mkQ).toAddMonoidHom (fun _ => Submodule.Quotient.mk_eq_zero _)
    (LatticeAsOrderModule Λ).mkQ_surjective
    (fun y hy => by
      change α ((LatticeAsOrderModule Λ).mkQ y) = 0
      rw [show (LatticeAsOrderModule Λ).mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).2 hy, map_zero])
    fun β hβ y z e => by
      change α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ z at e
      change α ((LatticeAsOrderModule Λ).mkQ ((⟨_, sat hd hβ⟩ : LatticeRightStarOrder Λ) • y)) = (LatticeAsOrderModule Λ).mkQ ((⟨_, sat hd hβ⟩ : LatticeRightStarOrder Λ) • z)
      rw [map_smul, map_smul, map_smul, e]

theorem g_full (hG : GFullP) {N : ℕ} (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ)
    (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0) (α : (_ ⧸ LatticeAsOrderModule Λ) ≃ₗ[LatticeRightStarOrder Λ] (_ ⧸ LatticeAsOrderModule Λ)) (u : RatModInt ≃+ RatModInt)
    (hu : ∀ (m : ℕ) (y y' z z' : Ad k ⊗[k] B), 0 < m → m • y ∈ LatticeAsOrderModule Λ → m • y' ∈ LatticeAsOrderModule Λ →
      α ((LatticeAsOrderModule Λ).mkQ y) = (LatticeAsOrderModule Λ).mkQ z → α ((LatticeAsOrderModule Λ).mkQ y') = (LatticeAsOrderModule Λ).mkQ z' →
      CharacterTraceForm₂ C ξ χ (m • z) z' = u (CharacterTraceForm₂ C ξ χ (m • y) y')) :
    ∃ δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C, (∀ y, δ • y ∈ LatticeAsOrderModule Λ ↔ y ∈ LatticeAsOrderModule Λ) ∧ ∀ y, (LatticeAsOrderModule Λ).mkQ (δ • y) = α ((LatticeAsOrderModule Λ).mkQ y) := by
  obtain ⟨g, hg⟩ := g_end h hd α.toLinearMap
  obtain ⟨g', hg'⟩ := g_end h hd α.symm.toLinearMap
  simp only [LinearEquiv.coe_coe] at hg hg'
  have one : ∀ a : Ad k ⊗[k] B, (∀ y, (LatticeAsOrderModule Λ).mkQ (a * y) = (LatticeAsOrderModule Λ).mkQ y) → a = 1 := fun a ha =>
    sub_eq_zero.1 (h.faith fun y => by
      rw [sub_mul, one_mul]; exact (Submodule.Quotient.eq (LatticeAsOrderModule Λ)).1 (ha y))
  let x : (Ad k ⊗[k] B)ˣ := ⟨g, g', one _ fun y => by rw [mul_assoc, ← hg, ← hg', α.apply_symm_apply],
    one _ fun y => by rw [mul_assoc, ← hg', ← hg, α.symm_apply_apply]⟩
  have hx : ∀ y, g * y ∈ LatticeAsOrderModule Λ ↔ y ∈ LatticeAsOrderModule Λ := fun y => by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      ← Submodule.mkQ_apply, ← hg, α.map_eq_zero_iff]
  exact ⟨⟨x, hG k B N C ξ χ Λ x u H h hd hx fun m y y' hm h1 h2 => hu m y y' _ _ hm h1 h2 (hg y) (hg y')⟩,
    hx, fun y => (hg y).symm⟩
end UnitaryShimuraModels.PELDatumConstruction
open UnitaryShimuraModels.PELDatumConstruction in
theorem UnitaryShimuraModels.pelDatumProperty_of_gFullP (hG : UnitaryShimuraModels.PELDatumExistence.GFullP) : UnitaryShimuraModels.PELDatumExistence.PELDatumProperty := by
  intro k E₀ _ _ B _ _ _ _ _ N C φ₀ ξ χ Λ a t n H h hd ht ha htr hnm hne hsp haΛ hsg
  have := H.cen
  obtain ⟨τ, hτ, τi, rz⟩ := ex_tau h
  obtain ⟨_, _⟩ := latticeRightStarOrder_finite_free h
  have hk : Module.finrank ℚ k * Module.finrank k B = 2 * (InfinitePlace.nrComplexPlaces k * N ^ 2) := by
    rw [H.dim, IsTotallyComplex.finrank k, mul_assoc]
  obtain ⟨e, e1, e2, e3⟩ := ex_e h hk
  have m := sat hd (β := algebraMap k B a) fun y hy => by rw [PELDatumConstruction.mul_alg]; exact haΛ y hy
  let a₀ : Subring.center (LatticeRightStarOrder Λ) := ⟨_, alg_cen Λ m⟩
  have ta : τ a₀ = a := Subtype.ext ((algebraMap k B).injective (hτ a₀).symm)
  have sa : star (algebraMap k B a) = algebraMap k B (star (a : k)) := (algebraMap_star_comm _).symm
  let D : UnitaryShimuraModels.Dat k :=
    { g := InfinitePlace.nrComplexPlaces k * N ^ 2
      N := N
      O := LatticeRightStarOrder Λ
      g_pos := by
        have := mul_pos (Module.finrank_pos (R := ℚ) (M := k)) (Module.finrank_pos (R := k) (M := B))
        omega
      rk := (rank_B (orderToAlgebra Λ) (fO_injective Λ) (O_span h)).trans hk
      rkZ := by rw [rz, ← hk, H.dim, mul_comm]
      a := a₀
      t₀ := t
      m₀ := n
      odd := ht
      a_tr := fO_injective Λ (by
        change algebraMap k B a + star (algebraMap k B a) = (t : B)
        rw [sa, ← map_add, htr, map_intCast])
      a_mul_star := fO_injective Λ (by
        change star (algebraMap k B a) * algebraMap k B a = (n : B)
        rw [sa, ← map_mul, mul_comm, hnm, map_intCast])
      τ := τ
      τ_inj := τi
      a_ne := by rw [map_sub, map_intCast, ta]; exact hne
      V := Ad k ⊗[k] B
      modQ := Module.compHom _ (algebraMap ℚ k)
      Λ := LatticeAsOrderModule Λ
      tors := h.den
      e := e
      e_mem := e1
      e_span := e2
      e_ind := e3
      ψ := CharacterTraceForm₂ C ξ χ
      perf := hd
      ψ_skew := Ps_skew C H
      ψ_adj := fun b y y' => congrArg χ (twistedAdelicTraceForm_mul_tmul_star C ξ b.1.unop y y')
      G := UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C
      G_lin := fun δ b y => (mul_assoc _ _ _).symm
      G_commensurable := fun δ => h.mulL δ.1.val
      G_sim := g_sim H.chi
      G_full := g_full hG H h hd
      G_faith := fun δ hδ => Subtype.ext (Units.ext (sub_eq_zero.1 (h.faith fun y => by
        rw [sub_mul]; exact (congrArg (fun x => _ - x ∈ Λ) (one_mul y)).mpr (hδ y)))) }
  have im : (AddEquiv.refl (Ad k ⊗[k] B)) '' (LatticeAsOrderModule Λ) = Λ := Set.image_id _
  refine ⟨D,
    { eO := (LatticeRightStarOrder Λ).subtype.toRingHom
      integersEquivInjective := Subtype.val_injective
      orderEquiv_star := fun _ => rfl
      orderEmbedding_span := O_span h
      orderEmbedding_center := hτ
      a_mem := by change ((τ a₀ : k) : Qb) ∈ E₀; rw [ta]; exact ha
      disNotMemOfSplit := fun w hw => by
        change τ a₀ - τ (t - a₀) ∉ _
        rw [map_sub, map_intCast, ta]; exact hsp w hw
      eV := AddEquiv.refl _
      eV_lin := fun _ _ => rfl
      eG := MulEquiv.refl _
      groupEquiv_smul := fun _ _ => rfl
      χ := χ
      χ_rat := H.chi.rat
      χ_int := H.chi.int
      ξ := ξ
      ξ_star := H.st
      ξ_ne := H.ne
      ξ_sign := by change ∀ φ : k →+* ℂ, φ (τ a₀ : k) = φ₀ ((τ a₀ : k) : Qb) → _; rw [ta]; exact hsg
      ψ_eq := fun _ _ => rfl
      Λ_open := (congrArg IsOpen im).mpr h.opn
      Λ_cpt := (congrArg IsCompact im).mpr h.cpt }, rfl, fun β hβ => ⟨⟨_, sat hd hβ⟩, rfl⟩, fun _ => Iff.rfl⟩
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
namespace PELFormScalarApproximation
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]

theorem ratModInt_exists_int_smul_on_torsion (u : RatModInt →+ RatModInt) {n : ℕ} (hn : 0 < n) : ∃ a : ℤ, ∀ q : RatModInt, n • q = 0 → u q = a • q := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  set e : RatModInt := (((n : ℚ)⁻¹ : ℚ) : RatModInt) with he
  have tor : ∀ q : RatModInt, n • q = 0 → ∃ b : ℤ, q = b • e := fun q hq => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
    change n • ((r : ℚ) : RatModInt) = 0 at hq
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hq
    obtain ⟨m, hm⟩ := hq
    refine ⟨m, ?_⟩
    change ((r : ℚ) : RatModInt) = _
    rw [he, ← AddCircle.coe_zsmul]
    congr 1
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hm ⊢
    rw [hm]; field_simp
  have en : n • e = 0 := by
    rw [he, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hn']
    exact (AddCircle.coe_eq_zero_iff _).2 ⟨1, by simp⟩
  obtain ⟨a, ha⟩ := tor (u e) (by rw [← map_nsmul, en, map_zero])
  refine ⟨a, fun q hq => ?_⟩
  obtain ⟨b, rfl⟩ := tor q hq
  rw [map_zsmul, ha, smul_comm]

variable {Λ : AddSubgroup (Ad k ⊗[k] B)}

theorem small (h : IsCompactOpenSubgroup₃ Λ) {U : Set (Ad k ⊗[k] B)} (hU : IsOpen U) (h0 : (0 : Ad k ⊗[k] B) ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∀ y ∈ Λ, n • y ∈ U := by
  by_contra hc
  push Not at hc
  let t : ℕ → Set (Ad k ⊗[k] B) := fun n =>
    ((fun y => ((n.factorial : ℕ) : k)⁻¹ • y) ⁻¹' (Λ : Set (Ad k ⊗[k] B))) \ U
  have down : ∀ (m n : ℕ) x, 0 < m → 0 < n → ((m * n : ℕ) : k)⁻¹ • x ∈ Λ → (n : k)⁻¹ • x ∈ Λ := fun m n x hm hn e => by
    have : (n : k)⁻¹ • x = m • ((m * n : ℕ) : k)⁻¹ • x := by
      rw [Nat.cast_mul, mul_inv, mul_smul, nsmul_inv hm]
    rw [this]; exact nsmul_mem e _
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n x hx => ⟨by
      have := down (n + 1) _ x n.succ_pos n.factorial_pos (by
        rw [← Nat.factorial_succ]; exact hx.1)
      exact this, hx.2⟩)
    (fun n => by
      obtain ⟨y, hy, hy'⟩ := hc _ n.factorial_pos
      exact ⟨_, by
        change ((n.factorial : ℕ) : k)⁻¹ • (n.factorial • y) ∈ Λ
        rw [inv_nsmul n.factorial_pos]; exact hy, hy'⟩)
    (by
      have : t 0 = (Λ : Set (Ad k ⊗[k] B)) \ U := by
        simp [t]
      rw [this]; exact h.cpt.diff hU)
    (fun n => (h.cpt.isClosed.preimage (cont_ksmul _)).sdiff hU)
  have hx' := Set.mem_iInter.1 hx
  have : x = 0 := h.inter fun n hn => down (n - 1).factorial n x (Nat.factorial_pos _) hn (by
    rw [mul_comm, Nat.mul_factorial_pred hn.ne']; exact (hx' n).1)
  exact (hx' 0).2 (this ▸ h0)

def AdelicLinearFormExtension₂ (l : B →ₗ[k] k) : Ad k ⊗[k] B →ₗ[Ad k] Ad k :=
  (TensorProduct.AlgebraTensorModule.rid k (Ad k) (Ad k)).toLinearMap ∘ₗ l.baseChange (Ad k)
theorem Lm_tmul (l : B →ₗ[k] k) (a : Ad k) (b : B) : AdelicLinearFormExtension₂ l (a ⊗ₜ[k] b) = l b • a := by
  simp [AdelicLinearFormExtension₂]
theorem ex_l : ∃ l : B →ₗ[k] k, l 1 = 1 := by
  by_contra hc
  have : (1 : B) = 0 := (Module.forall_dual_apply_eq_zero_iff k (1 : B)).1 fun f => by
    by_contra h1
    exact hc ⟨(f 1)⁻¹ • f, by simp [h1]⟩
  exact one_ne_zero this

variable {ξ : k} {N : ℕ} {χ : Ad k →+ RatModInt} {C : AdConj k}

theorem near (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0)
    (g : Ad k ⊗[k] B) (u : RatModInt →+ RatModInt)
    (hg : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm₂ C ξ χ (m • (g * y)) (g * y') = u (CharacterTraceForm₂ C ξ χ (m • y) y')) {n : ℕ} (hn : 0 < n) :
    ∃ a : ℤ, (n : k)⁻¹ • (dag B (adc C) g * g - (a : Ad k ⊗[k] B)) ∈ Λ := by
  obtain ⟨D, D0, hD⟩ := h.den 1
  have hm : 0 < n * D := by positivity
  obtain ⟨a, ha⟩ := ratModInt_exists_int_smul_on_torsion u hm
  refine ⟨a, ?_⟩
  set hh := dag B (adc C) g * g
  set y' : Ad k ⊗[k] B := (n : k)⁻¹ • 1 with hy
  have hy' : (n * D) • y' ∈ Λ := by
    have : n • y' = 1 := nsmul_inv hn 1
    rw [mul_comm, mul_smul, this]
    exact hD
  have key : ∀ z ∈ Λ, CharacterTraceForm₂ C ξ χ z ((hh - (a : Ad k ⊗[k] B)) * y') = 0 := fun z hz => by
    have my : (n * D) • (((n * D : ℕ) : k)⁻¹ • z) = z := nsmul_inv hm z
    have e := hg (n * D) (((n * D : ℕ) : k)⁻¹ • z) y' hm (my.symm ▸ hz) hy'
    rw [my, ← mul_smul_comm, my] at e
    have e1 : CharacterTraceForm₂ C ξ χ (g * z) (g * y') = CharacterTraceForm₂ C ξ χ z (hh * y') := by
      rw [Ps_apply, Ps_apply, twistedAdelicTraceForm_mul_left, mul_assoc]
    have tor : (n * D) • CharacterTraceForm₂ C ξ χ z y' = 0 := by
      rw [← map_nsmul]; exact (hd z).1 hz _ hy'
    rw [e1, ha _ tor] at e
    rw [sub_mul, map_sub, e, ← zsmul_eq_mul, map_zsmul, sub_self]
  have := (hd _).2 fun z hz => by rw [Ps_skew C H, key z hz, neg_zero]
  rwa [hy, mul_smul_comm, mul_one] at this

theorem scal (H : Set' N B ξ χ) (h : IsCompactOpenSubgroup₃ Λ) (hd : ∀ y, y ∈ Λ ↔ ∀ y' ∈ Λ, CharacterTraceForm₂ C ξ χ y y' = 0)
    (g : Ad k ⊗[k] B) (u : RatModInt →+ RatModInt)
    (hg : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm₂ C ξ χ (m • (g * y)) (g * y') = u (CharacterTraceForm₂ C ξ χ (m • y) y')) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k, dag B (adc C) g * g = ν ⊗ₜ[k] (1 : B) := by
  obtain ⟨l, hl⟩ := ex_l (k := k) (B := B)
  have cL : Continuous (AdelicLinearFormExtension₂ l) := IsModuleTopology.continuous_of_linearMap _
  set hh := dag B (adc C) g * g
  have L1 : ∀ a : ℤ, AdelicLinearFormExtension₂ l (a : Ad k ⊗[k] B) = a := fun a => by
    rw [← mul_one (a : Ad k ⊗[k] B), ← zsmul_eq_mul, map_zsmul, Algebra.TensorProduct.one_def, Lm_tmul, hl]
    simp
  refine ⟨AdelicLinearFormExtension₂ l hh, ?_, ?_⟩
  · refine mem_closure_iff.2 fun o ho hν => ?_
    obtain ⟨n, hn, h1⟩ := small h (U := (fun y => AdelicLinearFormExtension₂ l hh - AdelicLinearFormExtension₂ l y) ⁻¹' o)
      (ho.preimage (continuous_const.sub cL)) (by simpa using hν)
    obtain ⟨a, ha⟩ := near H h hd g u hg hn
    have := h1 _ ha
    rw [Set.mem_preimage, nsmul_inv hn, map_sub, L1, sub_sub_cancel] at this
    exact ⟨_, this, (a : ℚ), by simp⟩
  · let T : Ad k ⊗[k] B →+ Ad k ⊗[k] B := AddMonoidHom.mk' (fun y => AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B)) fun a b => by
      rw [map_add, TensorProduct.add_tmul]
    have cT : Continuous T := by
      have : (T : _ → _) = fun y => AdelicLinearFormExtension₂ l y • (1 : Ad k ⊗[k] B) := funext fun y => by
        change AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B) = _
        rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]
      exact cL.smul (continuous_const : Continuous fun _ : Ad k ⊗[k] B => (1 : Ad k ⊗[k] B))
    have Tk : ∀ (c : k) y, T (c • y) = c • T y := fun c y => by
      change AdelicLinearFormExtension₂ l (c • y) ⊗ₜ[k] (1 : B) = c • (AdelicLinearFormExtension₂ l y ⊗ₜ[k] (1 : B))
      rw [← algebraMap_smul (Ad k) c y, map_smul, smul_eq_mul, ← Algebra.smul_def, TensorProduct.smul_tmul']
    have T1 : ∀ a : ℤ, T (a : Ad k ⊗[k] B) = a := fun a => by
      change AdelicLinearFormExtension₂ l _ ⊗ₜ[k] (1 : B) = _
      rw [L1, ← mul_one (a : Ad k ⊗[k] B), ← zsmul_eq_mul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
      simp
    obtain ⟨M, hM, h1⟩ := h.cpt_den (h.cpt.image cT)
    have hz : M • (hh - T hh) = 0 := h.inter fun n hn => by
      obtain ⟨a, ha⟩ := near H h hd g u hg hn
      have h2 := h1 _ ⟨_, ha, rfl⟩
      have h3 := sub_mem (nsmul_mem ha M) h2
      rw [Tk, map_sub, T1, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_right, smul_comm] at h3
      exact h3
    have : (M : k) • (hh - T hh) = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact hz
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right (by exact_mod_cast hM.ne')).1 this)
end PELFormScalarApproximation

theorem gFullP_holds : GFullP := by
  intro k _ _ _ B _ _ _ _ _ N C ξ χ Λ g u H h hd hΛ hg
  obtain ⟨ν, hν, e⟩ := PELFormScalarApproximation.scal H h hd g.val u.toAddMonoidHom hg
  have hg' : ∀ (m : ℕ) y y', 0 < m → m • y ∈ Λ → m • y' ∈ Λ →
      CharacterTraceForm₂ C ξ χ (m • ((g⁻¹).val * y)) ((g⁻¹).val * y') = u.symm.toAddMonoidHom (CharacterTraceForm₂ C ξ χ (m • y) y') := by
    intro m y y' hm h1 h2
    have c : ∀ x : Ad k ⊗[k] B, g.val * ((g⁻¹).val * x) = x := fun x => by rw [← mul_assoc, g.mul_inv, one_mul]
    have mem : ∀ x : Ad k ⊗[k] B, m • x ∈ Λ → m • ((g⁻¹).val * x) ∈ Λ := fun x hx => by
      rw [← hΛ, mul_smul_comm, c]; exact hx
    have := hg m _ _ hm (mem _ h1) (mem _ h2)
    rw [c, c] at this
    change _ = u.symm _
    rw [this, u.symm_apply_apply]
  obtain ⟨ν', hν', e'⟩ := PELFormScalarApproximation.scal H h hd (g⁻¹).val u.symm.toAddMonoidHom hg'
  obtain ⟨l, hl⟩ := PELFormScalarApproximation.ex_l (k := k) (B := B)
  have d : dag B (adc C) g.val * dag B (adc C) (g⁻¹).val = 1 := by rw [← adjointInvolution_mul, g.inv_mul, dagger_one]
  have e2 : ((ν' ⊗ₜ[k] (1 : B)) : Ad k ⊗[k] B) * (ν ⊗ₜ[k] (1 : B)) = 1 := by
    rw [← e, ← mul_assoc, UnitarySimilitudeShimura.cen, ← e', ← mul_assoc, d, one_mul]
    exact g.inv_mul
  have e3 : ν' * ν = 1 := by
    have := congrArg (PELFormScalarApproximation.AdelicLinearFormExtension₂ l) e2
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, PELFormScalarApproximation.Lm_tmul, Algebra.TensorProduct.one_def,
      PELFormScalarApproximation.Lm_tmul, hl, one_smul, one_smul] at this
  let w : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext (by rw [Subring.coe_mul, mul_comm]; exact e3),
    Subtype.ext e3⟩
  refine (⟨w, ?_⟩ : ∃ w, UnitarySimilitudeShimura.Sim C 1 g w)
  rw [UnitarySimilitudeShimura.Sim, ← Algebra.TensorProduct.one_def, mul_one]
  exact e
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDivisionPlaceModule
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumLattice

section alg
variable {A W : Type} [CommRing A] [AddCommGroup W] [Module A W]

theorem pow_idem {e x y : A} (h : (1 - e) * x = (1 - e) * y) (n : ℕ) : (1 - e) * x ^ n = (1 - e) * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_right_comm, h, mul_right_comm, mul_assoc]

theorem kill (L : AddSubgroup W) (R : Subring A) (hR : ∀ r ∈ R, ∀ y ∈ L, r • y ∈ L) {e c S : A} {l : ℕ}
    (he : e ∈ R) (hS : S ∈ R) (hee : e * e = e) (hc : c = (1 - e) + l * S) (n : ℕ) (y : W)
    (h1 : l ^ n • y ∈ L) (h2 : c ^ n • y ∈ L) : (1 - e) • y ∈ L := by
  let S' : R := ⟨S, hS⟩
  have co : IsCoprime (1 + (l : R) * S') (l : R) := ⟨1, -S', by ring⟩
  obtain ⟨P, Q, hPQ⟩ := co.pow (m := n) (n := n)
  have hPQ' : (P : A) * (1 + (l : A) * S) ^ n + (Q : A) * (l : A) ^ n = 1 := by
    have := congrArg (Subtype.val) hPQ
    simpa [S'] using this
  have h3 : (1 - e) * c = (1 - e) * (1 + l * S) := by
    rw [hc]; linear_combination (1 : A) * hee
  have h4 := pow_idem h3 n
  have h5 : (1 - e) = (P * (1 - e)) * c ^ n + (Q * (1 - e)) * (l : A) ^ n := by
    linear_combination (-(1 - e)) * hPQ' - P * h4
  have he' : (1 - e) ∈ R := sub_mem (one_mem _) he
  have h6 : ((l : A) ^ n) • y = l ^ n • y := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  rw [h5, add_smul, mul_smul, mul_smul _ _ y, h6]
  exact add_mem (hR _ (mul_mem P.2 he') _ h2) (hR _ (mul_mem Q.2 he') _ h1)

theorem tors (L : AddSubgroup W) (R : Subring A) (hR : ∀ r ∈ R, ∀ y ∈ L, r • y ∈ L) {e c w : A} {l : ℕ}
    (hw : w ∈ R) (hee : e * e = e) (hce : c * e = l * w * e) (a : ℕ) (y : W)
    (h : l ^ a • (e • y) ∈ L) : c ^ a • (e • y) ∈ L := by
  have h1 : ∀ a : ℕ, c ^ a * e = w ^ a * (l : A) ^ a * e := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      linear_combination c * ih + w ^ a * (l : A) ^ a * hce
  have h6 : ((l : A) ^ a) • (e • y) = l ^ a • (e • y) := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have h7 : c ^ a • (e • y) = w ^ a • (l ^ a • (e • y)) := by
    rw [← h6, smul_smul, h1]
    simp only [mul_smul]
  rw [h7]
  exact hR _ (pow_mem hw a) _ h
end alg

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem ex_prime (s : Pl k) : ∃ l : ℕ, l.Prime ∧ (l : 𝓞 k) ∈ s.asIdeal := by
  have key : ∀ n : ℕ, 0 < n → (n : 𝓞 k) ∈ s.asIdeal → ∃ l : ℕ, l.Prime ∧ (l : 𝓞 k) ∈ s.asIdeal := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h0 hn
      have h1 : n ≠ 1 := fun e => s.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa [e] using hn))
      obtain ⟨m, hm⟩ := Nat.minFac_dvd n
      have hp := Nat.minFac_prime h1
      rw [hm, Nat.cast_mul] at hn
      rcases s.isPrime.mem_or_mem hn with h | h
      · exact ⟨_, hp, h⟩
      · have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hm; omega
        exact ih m (by nlinarith [hp.two_le]) hm0 h
  refine key (Ideal.absNorm s.asIdeal) (Nat.pos_of_ne_zero fun e => s.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)) ?_
  exact Ideal.absNorm_mem _

theorem ex_c (s : Pl k) {l M : ℕ} (hl : (l : 𝓞 k) ∈ s.asIdeal) (hl0 : 0 < l) (hM : 0 < M) :
    ∃ (a : 𝓞 k) (z : Ad k), z ∈ finiteIntegralAdeles k ∧ a ≠ 0 ∧ a ∈ s.asIdeal ∧
      algebraMap k (Ad k) (a : k) = (1 - singleTerm₂ s 1) + l * singleTerm₂ s 1 - (l * l * M : ℕ) • z := by
  obtain ⟨a, z, hz, e⟩ := approx ((1 - singleTerm₂ s 1) + l * singleTerm₂ s 1 : Ad k) (l * l * M) (by positivity)
  have hx : ((1 - singleTerm₂ s 1) + l * singleTerm₂ s 1 : Ad k) ∈ finiteIntegralAdeles k :=
    add_mem (sub_mem (one_mem _) (sgl_mem_finR (by simp))) (mul_mem (natCast_mem _ _) (sgl_mem_finR (by simp)))
  have ha : algebraMap k (Ad k) a = (1 - singleTerm₂ s 1) + l * singleTerm₂ s 1 - (l * l * M : ℕ) • z := by rw [e]; abel
  have hi : IsIntegral ℤ a := (algebraMap_mem_finiteIntegralAdeles_iff _).1 (by rw [ha]; exact sub_mem hx (nsmul_mem hz _))
  obtain ⟨a, rfl⟩ : ∃ a' : 𝓞 k, (a' : k) = a := ⟨⟨a, hi⟩, rfl⟩
  have hvl : Valued.v (l : Ew k s) < 1 := by
    have h2 : s.intValuation (l : 𝓞 k) < 1 := (s.intValuation_lt_one_iff_mem _).2 hl
    rw [← v_int] at h2
    simpa using h2
  have hzs : Valued.v (z s) ≤ 1 := hz s
  have hs : algebraMap k (Ew k s) (a : k) = l * (1 - l * (M * z s)) := by
    have h := congrArg (ev s) ha
    rw [AlgHom.commutes] at h
    simp only [map_sub, map_add, map_mul, map_one, map_natCast, map_nsmul, ev_apply, singleAdele_apply_self] at h
    rw [h]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  have hvM : Valued.v (M : Ew k s) ≤ 1 := by
    have := v_le s (M : 𝓞 k)
    simpa using this
  have hu : Valued.v (1 - l * (M * z s) : Ew k s) = 1 := by
    refine Valuation.map_one_sub_of_lt _ ?_
    rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvM hzs)) hvl
  refine ⟨a, z, hz, ?_, ?_, ha⟩
  · rintro rfl
    have h0 : (l : Ew k s) ≠ 0 := by
      have := (map_ne_zero (algebraMap k (Ew k s))).2 (Nat.cast_ne_zero.2 hl0.ne' : (l : k) ≠ 0)
      simpa using this
    have h1 : (1 - l * (M * z s) : Ew k s) ≠ 0 := fun e => by simp [e] at hu
    exact mul_ne_zero h0 h1 (by rw [← hs]; simp)
  · refine (s.intValuation_lt_one_iff_mem _).1 ?_
    rw [← v_int, hs, map_mul, hu, mul_one]
    exact hvl

end UnitaryShimuraModels.PELDivisionPlaceModule
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDivisionPlaceModule
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura UnitaryShimuraModels.PELDatumLattice
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

def piV (b : Br (B := B) D C E₀ φ₀) : Ad k ⊗[k] B →+ D.V ⧸ D.Λ :=
  AddMonoidHom.mk' (fun y => D.Λ.mkQ (b.eV.symm y)) fun x y => by simp

variable (b : Br (B := B) D C E₀ φ₀)

theorem piV_apply (y) : piV b y = D.Λ.mkQ (b.eV.symm y) := rfl
theorem piV_eq_zero_iff (y) : piV b y = 0 ↔ y ∈ DatumAdelicLattice b := by
  rw [piV_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
theorem piV_surjective : Function.Surjective (piV b) := fun x => by
  obtain ⟨v, rfl⟩ := D.Λ.mkQ_surjective x
  exact ⟨b.eV v, by simp [piV_apply]⟩
theorem smul_piV (o : D.O) (y) : o • piV b y = piV b (y * 1 ⊗ₜ[k] (b.eO o).unop) := by
  have := b.eV_lin o (b.eV.symm y)
  rw [AddEquiv.apply_symm_apply] at this
  rw [piV_apply, piV_apply, ← this, AddEquiv.symm_apply_apply, map_smul]

theorem mul_alg (c : k) (x : Ad k ⊗[k] B) : x * ((1 : Ad k) ⊗ₜ[k] algebraMap k B c) = algebraMap k (Ad k) c • x := by
  induction x with
  | zero => simp
  | add x y h h' => rw [add_mul, h, h', smul_add]
  | tmul a β =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.commutes, ← Algebra.smul_def,
      TensorProduct.tmul_smul]
    exact (algebraMap_smul (Ad k) c _).symm

theorem e_idem (s : Pl k) : singleTerm₂ s (1 : Ew k s) * singleTerm₂ s 1 = singleTerm₂ s 1 := by
  rw [single_adele_mul]; simp

theorem pr_sgl_one_smul (s : Pl k) (x : Ad k ⊗[k] B) : pr B s (singleTerm₂ s (1 : Ew k s) • x) = pr B s x := by
  induction x with
  | zero => simp
  | add x y h h' => rw [smul_add, map_add, map_add, h, h']
  | tmul a β => rw [TensorProduct.smul_tmul', localComponent_tmul, localComponent_tmul, smul_eq_mul, ad_mul]; simp

theorem pr_sgl_smul_of_ne {s u : Pl k} (h : u ≠ s) (x : Ad k ⊗[k] B) : pr B u (singleTerm₂ s (1 : Ew k s) • x) = 0 := by
  induction x with
  | zero => simp
  | add x y h h' => rw [smul_add, map_add, h, h', add_zero]
  | tmul a β => rw [TensorProduct.smul_tmul', localComponent_tmul, smul_eq_mul, ad_mul, singleAdele_apply_of_ne h]; simp

structure DivisionPlaceData (s : Pl k) (l : ℕ) (z : D.Z) (c S w : Ad k) : Prop where
  prime : l.Prime
  hl : (l : 𝓞 k) ∈ s.asIdeal
  act : ∀ y, (z : D.O) • piV b y = piV b (c • y)
  stab : Stab b s
  S_mem : S ∈ LatticeStabilisingAdeles b
  w_mem : w ∈ LatticeStabilisingAdeles b
  c_eq : c = (1 - singleTerm₂ s 1) + l * S
  ce : c * singleTerm₂ s 1 = l * w * singleTerm₂ s 1

variable {b} {s : Pl k} {l : ℕ} {z : D.Z} {c S w : Ad k}

theorem e_mem (H : DivisionPlaceData b s l z c S w) : singleTerm₂ s (1 : Ew k s) ∈ LatticeStabilisingAdeles b := stab_R b H.stab (by simp)

theorem pow_act (H : DivisionPlaceData b s l z c S w) (n : ℕ) (y) : (z : D.O) ^ n • piV b y = piV b (c ^ n • y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_smul, H.act, ih, pow_succ, mul_smul]

theorem not_mem {s : Pl k} {l m : ℕ} (hp : l.Prime) (hl : (l : 𝓞 k) ∈ s.asIdeal) (hm : ¬ l ∣ m) :
    (m : 𝓞 k) ∉ s.asIdeal := fun h => by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  apply s.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have := congrArg (Int.cast : ℤ → 𝓞 k) e
  push_cast at this
  rw [← this]
  exact add_mem (Ideal.mul_mem_left _ _ hl) (Ideal.mul_mem_left _ _ h)

theorem mem_T1 (H : DivisionPlaceData b s l z c S w) (y) : piV b (singleTerm₂ s (1 : Ew k s) • y) ∈ T1 D l z := by
  obtain ⟨N, hN, hy⟩ := torsion_exists_nsmul_mem_datumAdelicLattice b y
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' l H.prime.ne_one
  have hv : Valued.v ((m : Ew k s)⁻¹) ≤ 1 := by
    rw [map_inv₀, nat_ne (not_mem H.prime H.hl hm)]; simp
  have hm0 : (m : Ew k s) ≠ 0 := fun e0 => by
    have := nat_ne (k := k) (u := s) (not_mem H.prime H.hl hm)
    rw [e0] at this; simp at this
  have h1 : l ^ a • (singleTerm₂ s (1 : Ew k s) • y) ∈ DatumAdelicLattice b := by
    have h2 := stab_R b H.stab hv _ hy
    convert h2 using 1
    rw [← Nat.cast_smul_eq_nsmul (Ad k) N, smul_smul, single_adele_mul, ← Nat.cast_smul_eq_nsmul (Ad k) (l ^ a), smul_smul,
      mul_comm, single_adele_mul]
    congr 2
    have hc : ∀ n : ℕ, ((n : Ad k) s) = (n : Ew k s) := fun n => map_natCast (ev s) n
    rw [e, hc, hc]
    push_cast
    field_simp
  have h3 := tors (DatumAdelicLattice b) (LatticeStabilisingAdeles b) (fun r hr y hy => hr y hy) H.w_mem (e_idem s) H.ce a y h1
  refine ⟨a, ?_, ?_⟩
  · rw [← map_nsmul, piV_eq_zero_iff]; exact h1
  · rw [pow_act H, piV_eq_zero_iff]; exact h3

theorem T1_eq (H : DivisionPlaceData b s l z c S w) {x} (hx : x ∈ T1 D l z) : ∃ y, x = piV b (singleTerm₂ s (1 : Ew k s) • y) := by
  obtain ⟨y, rfl⟩ := piV_surjective b x
  obtain ⟨n, h1, h2⟩ := hx
  rw [← map_nsmul, piV_eq_zero_iff] at h1
  rw [pow_act H, piV_eq_zero_iff] at h2
  have h3 := kill (DatumAdelicLattice b) (LatticeStabilisingAdeles b) (fun r hr y hy => hr y hy) (e_mem H) H.S_mem (e_idem s) H.c_eq n y h1 h2
  refine ⟨y, ?_⟩
  have h4 : piV b y = piV b (singleTerm₂ s (1 : Ew k s) • y) + piV b ((1 - singleTerm₂ s 1) • y) := by
    rw [← map_add, ← add_smul]; simp
  rw [h4, (piV_eq_zero_iff b _).2 h3, add_zero]

theorem algebraDatum_adelicLattice_aux (b : Br (B := B) D C E₀ φ₀) : IsCompactOpenSubgroup₃ (DatumAdelicLattice b) := ⟨isOpen_datumAdelicLattice b, isCompact_datumAdelicLattice b⟩

def PlaceComponentMap₂ (H : DivisionPlaceData b s l z c S w) : Ad k ⊗[k] B →+ T1 D l z :=
  AddMonoidHom.mk' (fun y => ⟨piV b (singleTerm₂ s (1 : Ew k s) • y), mem_T1 H y⟩) fun x y =>
    Subtype.ext (by simp [smul_add])

theorem coe_placeComponentMap (H : DivisionPlaceData b s l z c S w) (y) : (PlaceComponentMap₂ H y : D.V ⧸ D.Λ) = piV b (singleTerm₂ s (1 : Ew k s) • y) := rfl

theorem placeComponentMap_sgl_one_smul (H : DivisionPlaceData b s l z c S w) (y) : PlaceComponentMap₂ H (singleTerm₂ s (1 : Ew k s) • y) = PlaceComponentMap₂ H y :=
  Subtype.ext (by rw [coe_placeComponentMap, coe_placeComponentMap, smul_smul, e_idem])

theorem T1_ne (H : DivisionPlaceData b s l z c S w) : T1 D l z ≠ ⊥ := fun hb => by
  have h1 : ∀ y, (singleTerm₂ s (1 : Ew k s) • (1 : Ad k ⊗[k] B)) * y ∈ DatumAdelicLattice b := fun y => by
    have := mem_T1 H y
    rw [hb, Submodule.mem_bot, piV_eq_zero_iff] at this
    rwa [smul_mul_assoc, one_mul]
  have h2 := (algebraDatum_adelicLattice_aux b).faith h1
  have h3 := congrArg (pr B s) h2
  rw [pr_sgl_one_smul, map_one, map_zero] at h3
  have : Nontrivial (LocalAlgebraAt B s) := inferInstance
  exact one_ne_zero h3

theorem nonil (hS : Sat b) (hd : ∀ x : LocalAlgebraAt B s, x ≠ 0 → IsUnit x) (H : DivisionPlaceData b s l z c S w)
    (u : Module.End D.O (T1 D l z)) (hu : IsNilpotent u) : u = 0 := by
  set e := singleTerm₂ s (1 : Ew k s) with he
  let f : Ad k ⊗[k] B →+ D.V ⧸ D.Λ := (T1 D l z).subtype.toAddMonoidHom.comp (u.toAddMonoidHom.comp (PlaceComponentMap₂ H))
  have hf : ∀ y, f y = (u (PlaceComponentMap₂ H y) : D.V ⧸ D.Λ) := fun _ => rfl
  have hP0 : ∀ y ∈ DatumAdelicLattice b, PlaceComponentMap₂ H y = 0 := fun y hy => Subtype.ext (by
    rw [coe_placeComponentMap]; exact (piV_eq_zero_iff b _).2 (e_mem H y hy))
  have hlin : ∀ (o : D.O) y, PlaceComponentMap₂ H (y * 1 ⊗ₜ[k] (b.eO o).unop) = o • PlaceComponentMap₂ H y := fun o y => Subtype.ext (by
    rw [Submodule.coe_smul, coe_placeComponentMap, coe_placeComponentMap, smul_piV, smul_mul_assoc])
  obtain ⟨g, hg⟩ := (algebraDatum_adelicLattice_aux b).exists_eq_mul_left_of_linear (piV b) f (piV_eq_zero_iff b) (piV_surjective b)
    (fun y hy => by rw [hf, hP0 y hy, map_zero]; rfl)
    (fun β hβ y x hyx => by
      obtain ⟨o, rfl⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS β hβ
      rw [hf, hlin, map_smul, Submodule.coe_smul, ← hf, hyx, smul_piV])
  set h := e • g with hh
  have hee : e • h = h := by rw [hh, smul_smul, he, e_idem]
  have hfh : ∀ y, f y = piV b (h * y) := fun y => by
    have h1 : f y = f (e • y) := by rw [hf, hf, placeComponentMap_sgl_one_smul]
    rw [h1, hg, mul_smul_comm, hh, smul_mul_assoc]
  have hpow : ∀ (j : ℕ) y, (u ^ j) (PlaceComponentMap₂ H y) = PlaceComponentMap₂ H (h ^ j * y) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih]
      refine Subtype.ext ?_
      rw [← hf, hfh, coe_placeComponentMap, pow_succ', mul_assoc, ← smul_mul_assoc e, hee]
  obtain ⟨j, hj⟩ := hu
  have h1 : ∀ y, (e • h ^ j) * y ∈ DatumAdelicLattice b := fun y => by
    have := hpow j y
    rw [hj, LinearMap.zero_apply] at this
    have h2 := congrArg Subtype.val this.symm
    rw [coe_placeComponentMap, ZeroMemClass.coe_zero, piV_eq_zero_iff] at h2
    rwa [smul_mul_assoc]
  have h2 := (algebraDatum_adelicLattice_aux b).faith h1
  have h3 := congrArg (pr B s) h2
  rw [pr_sgl_one_smul, map_pow, map_zero] at h3
  have h4 : pr B s h = 0 := by
    by_contra hne
    have h5 := (hd _ hne).pow j
    rw [h3, isUnit_zero_iff] at h5
    exact hne (by rw [← mul_one (pr B s h), ← h5, mul_zero])
  have h0 : h = 0 := ext_localComponent₂ fun v => by
    by_cases hv : v = s
    · subst hv; rw [h4, map_zero]
    · rw [hh, pr_sgl_smul_of_ne hv, map_zero]
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨y, hy⟩ := T1_eq H x.2
  have hx : x = PlaceComponentMap₂ H y := Subtype.ext hy
  rw [hx, ← hf, hfh, h0, zero_mul, map_zero]
  rfl

end UnitaryShimuraModels.PELDivisionPlaceModule

namespace UnitaryShimuraModels.PELDatumExistence
open UnitaryShimuraModels.PELDivisionPlaceModule UnitaryShimuraModels.PELDatumLattice UnitaryShimuraModels UnitarySimilitudeShimura

theorem divisionPlaceProperty_holds : DivisionPlaceProperty := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b s hSat hRestrictionMapsStabilizers hd
  obtain ⟨l, hp, hl⟩ := ex_prime s
  obtain ⟨M, hM, hR⟩ := R_open b
  obtain ⟨a, z, hz, ha0, has, ha⟩ := ex_c s hl hp.pos hM
  set e := singleTerm₂ s (1 : Ew k s) with he
  have heR : e ∈ LatticeStabilisingAdeles b := stab_R b hRestrictionMapsStabilizers (by simp)
  have htR : M • z ∈ LatticeStabilisingAdeles b := hR z hz
  set t := M • z with ht
  have hlR : (l : Ad k) ∈ LatticeStabilisingAdeles b := natCast_mem _ _
  have hc : algebraMap k (Ad k) (a : k) = (1 - e) + l * (e - l * t) := by
    rw [ha, ht, mul_nsmul' ]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    ring
  have hee : e * e = e := e_idem s
  have hce : algebraMap k (Ad k) (a : k) * e = l * (1 - l * t) * e := by
    rw [hc]; linear_combination (-(1 : Ad k) + l) * hee
  have hS : e - l * t ∈ LatticeStabilisingAdeles b := sub_mem heR (mul_mem hlR htR)
  have hw : 1 - l * t ∈ LatticeStabilisingAdeles b := sub_mem (one_mem _) (mul_mem hlR htR)
  have hcR : algebraMap k (Ad k) (a : k) ∈ LatticeStabilisingAdeles b := by
    rw [hc]; exact add_mem (sub_mem (one_mem _) heR) (mul_mem hlR hS)
  obtain ⟨o, ho⟩ := exists_eO_of_stabilises_datumAdelicLattice b hSat (algebraMap k B (a : k)) fun x hx => by
    rw [mul_alg]; exact hcR x hx
  have descentField1 : o ∈ Subring.center D.O := Subring.mem_center_iff.2 fun o' => b.integersEquivInjective (by
    apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ho, Algebra.commutes])
  have hne : (⟨o, descentField1⟩ : D.Z) ≠ 0 := fun e0 => by
    have h1 : o = 0 := congrArg Subtype.val e0
    rw [h1, map_zero, MulOpposite.unop_zero] at ho
    have h2 : (a : k) = 0 := (map_eq_zero_iff _ (algebraMap k B).injective).1 ho.symm
    exact ha0 (by exact_mod_cast h2)
  have H : DivisionPlaceData b s l ⟨o, descentField1⟩ (algebraMap k (Ad k) (a : k)) (e - l * t) (1 - l * t) :=
    { prime := hp, hl := hl, stab := hRestrictionMapsStabilizers, S_mem := hS, w_mem := hw, c_eq := hc, ce := hce
      act := fun y => by
        change o • piV b y = _
        rw [smul_piV, ho, mul_alg] }
  exact ⟨⟨l, hp, ⟨o, descentField1⟩, hne, T1_ne H, fun u hu => nonil hSat hd H u hu⟩, hl⟩

end UnitaryShimuraModels.PELDatumExistence
end
end
