import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.HomSubspaces
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.TermwiseIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CocycleInBasis
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Global
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.ZetaOperator.Existence
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings complexTwistedRep)
attribute [-simp] coe_units_inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {S : Set (Pl K)} {𝒱 : Weight N} (w : AllEmbeddings 𝒦 → ℤ) {Y : Set (Mat K N N)}
open ArtinSoluble.L.Op.ThetaComparison (EmbeddingMatrix₄ tp oo SymbolMatrix rho zof)
open ArtinSoluble.L.Op.Ker (Data)

def pos (l : SquareMatrix₁₃ N K) : Idx F N → ℂ := Q.emb 𝔰.s ∘ (𝔰.basis N).equivFun l

def rc (γ : GeneralLinearOver K N × GeneralLinearOver K N) : GL (Idx F N) ℂ := (𝔰.ρ N γ).map (Q.emb 𝔰.s)

theorem pos_inj : Injective (pos (N := N) 𝔰) := (Q.emb 𝔰.s).injective.comp_left.comp (𝔰.basis N).equivFun.injective

theorem rc_pos (γ : GeneralLinearOver K N × GeneralLinearOver K N) (l) : (rc 𝔰 γ).val *ᵥ pos 𝔰 l = pos 𝔰 (γ.2.val * l * γ.1⁻¹.val) := by
  rw [pos, pos, ← 𝔰.ρ_eq]; exact Tm.map_mulVec' _ _ _

def homSubspaceCoords (V : CoordSubspace K N) : Submodule k (Idx F N → k) := (hom k V).map (𝔰.basis N).equivFun.toLinearMap

abbrev van (V : CoordSubspace K N) : Ideal (MvPolynomial (Idx F N) ℂ) := MvPolynomial.vanishingIdeal ℂ (ann (Q.emb 𝔰.s) (homSubspaceCoords 𝔰 V) : Set (Idx F N → ℂ))

variable (𝒱) in
structure IsSymbol (d d' m : ℕ) (Sy : SquareMatrix₁₃ N K → (Idx F N → ℂ) → Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ) : Prop where
  lt : d' + 2 * Fintype.card (Idx F N) < m
  eqv : ∀ (γ : GeneralLinearOver K N × GeneralLinearOver K N) l u, Sy (γ.2.val * l * γ.1⁻¹.val) u * complexTwistedRep 𝔰.X.emb 𝒱 w γ.2 = (rc 𝔰 γ).val.det • (complexTwistedRep 𝔰.X.emb 𝒱 w γ.1 * Sy l (u ᵥ* (rc 𝔰 γ).val))
  poly : ∀ l a b, ∀ V ≠ (⊥ : CoordSubspace K N), ∃ f ∈ van 𝔰 V ^ m, ∀ u, f.eval u = Sy l u a b
  entry : ∀ Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ, (∀ v, IsCc (Φ v)) → ∀ a b : AllEmbeddings 𝒦 → 𝒱.d, ∃ (x : Data p (Idx F N) d d') (W : _), 𝔈.pull (𝔰.chart N) W = x.vec Q 𝔰.s ∧
    (∀ α, W α = ∏ v, (F v).tM 𝔰.s 𝒱 (algHom (w ⟨v, ·⟩)) (Q.ι ∘ Φ v) (a ⟨v, ·⟩) (b ⟨v, ·⟩) (poleAt v α)) ∧
    ∀ l u, x.fn (Q.e ∘ (𝔰.basis N).equivFun l) u (star (pos 𝔰 l)) = (∏ v, ext0 (Φ v) (l.map (Tm.lo 𝔰.X v))) * Sy l u a b

theorem det_zero {E : Type} [Fintype E] {e : E → K →+* ℂ} (inj : Injective e) {V : CoordSubspace K N} (ne : V ≠ ⊥) {u : E × Fin N × Fin N → ℂ}
    (h : ∀ l ∈ hom k V, ∑ i, u i * e i.1 (l i.2.1 i.2.2) = 0) (σ) : (of fun i j => u (σ, j, i)).det = 0 := by
  obtain ⟨f, m, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  refine exists_mulVec_eq_zero_iff.1 ⟨e σ ∘ f, fun h => f0 (funext fun j => by simpa using congrFun h j), funext fun i => ?_⟩
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom K ℂ).comp _ (RingHom.coe_monoidHom_injective.comp inj))
    (fun σ => ∑ j, u (σ, j, i) * e σ (f j)) (funext fun x => ?_) σ
  simpa [Fintype.sum_prod_type, vecMulVec_apply, Pi.single_apply, apply_ite (e _), Finset.sum_mul, mul_assoc] using h _ (col_mem m (Pi.single i x))

variable {𝔰 w}

theorem lopsided_degree_lt_or_side_eq {s} (lop : IsCriticalRigidDominant 𝒱 w s) {σ : AllEmbeddings 𝒦} (h : ArtinSoluble.L.side σ.2 = s) (σ') : -ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 (w σ') + 2 * (N * N) < (w σ + 𝒱.shift - N).toNat ∨
    ArtinSoluble.L.side σ'.2 = s := or_iff_not_imp_right.2 fun n => by
  obtain ⟨j, e⟩ := 𝒱.isLeast.1
  have a := lop.big σ σ' j j h
  rw [← lop.crit σ' j] at n
  rw [e] at a n
  refine lt_of_lt_of_le ?_ (Int.self_le_toNat _)
  have N1 : (1 : ℤ) ≤ N := mod_cast NeZero.one_le
  have b : 0 ≤ (10 * N ^ 2 - N : ℤ) * -(𝒱.low + w σ') := mul_nonneg (by nlinarith) (by omega)
  rw [ArtinSoluble.L.Op.ThetaComparison.deg, Weight.shift]
  nlinarith [Int.natCast_nonneg (∑ i, 𝒱.hw i)]

theorem exists_symbol (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ d d' m Sy, IsSymbol 𝔰 𝒱 w d d' m Sy := by
  obtain ⟨Z, hB, hρ, hC⟩ : ∃ Z : ArtinSoluble.L.Op.Zeta F N 𝔰.𝔭 𝔰.X, Z.basis = 𝔰.basis N ∧ (∀ γ, (Z.ρ (Prod.swap γ)).val.map (Q.emb 𝔰.s) = rc 𝔰 γ) ∧ Z.chart = 𝔰.chart N := by
    obtain ⟨Z⟩ := ArtinSoluble.L.Op.nonempty_zeta (F := F) (NeZero.pos N) 𝔰.𝔭 𝔰.X
    exact ⟨⟨Z.pos, 𝔰.basis N, (𝔰.ρ N).comp ((MonoidHom.snd _ _).prod (.fst _ _)), fun γ => 𝔰.ρ_eq N γ.swap,
      Z.U.comap ((𝔰.basis N).equivFun.symm ≪≫ₗ Z.basis.equivFun).toLinearMap,
      fun l => by rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, Z.mem_U],
      Z.κ, Z.isKernel, Z.fund, Z.isFund, Z.hasEigen⟩, rfl, fun _ => rfl, rfl⟩
  obtain ⟨a₀, -⟩ := ne_iff.1 𝒱.vec_ne
  obtain ⟨d, d', -, hd, hd', -⟩ := ArtinSoluble.L.Op.ThetaComparison.exists_entry Z lop.crit (Φ := 0) (fun _ => ⟨.const _, .zero⟩) (fun _ => a₀) fun _ => a₀
  have un := (isUnit_iff_isUnit_det _).1 (ArtinSoluble.L.Op.ThetaComparison.isUnit_Em Z 𝔰.s)
  refine ⟨d, d', ∑ σ ∈ tp 𝒦 𝔰.s, (w σ + 𝒱.shift - N).toNat,
    fun l u => (EmbeddingMatrix₄ Z 𝔰.s).det⁻¹ • SymbolMatrix 𝔰.X.emb (tp 𝒦 𝔰.s) 𝒱 w l ((u ᵥ* (EmbeddingMatrix₄ Z 𝔰.s)⁻¹) ∘ (oo F N 𝔰.s).symm), ?_, fun γ l u => ?_, fun l a b V ne => ?_, fun Φ cc a b => ?_⟩
  · obtain ⟨v, i, -⟩ := Tm.nonempty_idx F N 𝔰.X
    have := Finset.sum_lt_sum_of_nonempty ⟨⟨v, i⟩, Finset.mem_univ _⟩ fun (x : Σ v, Fin (F v).a) _ =>
      (lopsided_degree_lt_or_side_eq lop (σ := ⟨x.1, (F x.1).emb (𝔰.s, x.2)⟩) (by simp) ⟨x.1, (F x.1).emb (!𝔰.s, x.2)⟩).resolve_right (by simp)
    rw [← Nat.cast_lt (α := ℤ), Nat.cast_add, hd', Nat.cast_sum, ArtinSoluble.L.Op.ThetaComparison.sum_embeddingsOfSide F, ArtinSoluble.L.Op.ThetaComparison.sum_embeddingsOfSide F]
    simp only [Fintype.sum_sigma, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (2 : ℤ)] at this
    exact lt_of_eq_of_lt (congrArg _ (by simp)) this
  · have e := ArtinSoluble.L.Op.ThetaComparison.Em_rho Z 𝔰.s γ.swap
    rw [hρ] at e
    have dt := congrArg det e
    rw [det_mul, det_mul, det_submatrix_equiv_self, mul_comm, un.mul_left_inj] at dt
    have e' := congrArg ((EmbeddingMatrix₄ Z 𝔰.s)⁻¹ * · * (EmbeddingMatrix₄ Z 𝔰.s)⁻¹) e
    beta_reduce at e'
    rw [nonsing_inv_mul_cancel_left _ _ un, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ un] at e'
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm, dt, vecMul_vecMul, e', ← vecMul_vecMul, submatrix_vecMul_equiv, comp_assoc, Equiv.self_comp_symm]
    exact congrArg _ (ArtinSoluble.L.Op.ThetaComparison.operatorSummands_mul_complexTwistedRep γ.swap (fun σ m i => (lop.crit σ i).2 ((ArtinSoluble.L.Op.ThetaComparison.mem_embeddingsOfSide _).1 m)) l _)
  · have this (σ) : ∃ f ∈ van 𝔰 V ^ (if σ ∈ tp 𝒦 𝔰.s then (w σ + 𝒱.shift - N).toNat else 0), ∀ u, f.eval u =
        (if h : σ ∈ tp 𝒦 𝔰.s then ArtinSoluble.L.Op.ThetaComparison.fin 𝒱 (w σ) (.of fun i j => ((u ᵥ* (EmbeddingMatrix₄ Z 𝔰.s)⁻¹) ∘ (oo F N 𝔰.s).symm) (⟨σ, h⟩, j, i))
          else ArtinSoluble.L.Op.ThetaComparison.offTypeSymbol 𝒱 (w σ) (l.map (𝔰.X.emb σ))) (a σ) (b σ) := by
      split_ifs with h; swap
      · exact ⟨.C _, by simp, fun _ => MvPolynomial.eval_C _⟩
      obtain ⟨A, hA⟩ : ∃ A : SquareMatrix₁₃ N (MvPolynomial (Idx F N) ℂ), ∀ u, A.map (MvPolynomial.eval u) = .of fun i j => ((u ᵥ* (EmbeddingMatrix₄ Z 𝔰.s)⁻¹) ∘ (oo F N 𝔰.s).symm) (⟨σ, h⟩, j, i) :=
        ⟨.of fun i j => ∑ x, .X x * .C ((EmbeddingMatrix₄ Z 𝔰.s)⁻¹ x ((oo F N 𝔰.s).symm (⟨σ, h⟩, j, i))), fun u => by ext; simp [vecMul, dotProduct]⟩
      refine ⟨A.det ^ _ * 𝒱.ρ A (a σ) (b σ), Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (MvPolynomial.mem_vanishingIdeal_iff.2 fun u m => ?_) _), fun u => ?_⟩
      · change MvPolynomial.eval u A.det = 0
        rw [← ArtinSoluble.L.Op.ThetaComparison.det_map', hA]
        refine det_zero (k := k) (e := fun σ : tp 𝒦 𝔰.s => 𝔰.X.emb σ) (𝔰.X.emb.injective.comp Subtype.val_injective) ne (fun l hl => ?_) _
        change (u ᵥ* (EmbeddingMatrix₄ Z 𝔰.s)⁻¹) ∘ (oo F N 𝔰.s).symm ⬝ᵥ zof 𝔰.X.emb (tp 𝒦 𝔰.s) l = 0
        rw [comp_equiv_symm_dotProduct, ← ArtinSoluble.L.Op.ThetaComparison.Em_mulVec Z, dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ un, vecMul_one, hB, dotProduct_comm]
        exact m _ ⟨l, hl, rfl⟩
      · rw [← hA, ArtinSoluble.L.Op.ThetaComparison.fin, ← 𝒱.map_ρ, ArtinSoluble.L.Op.ThetaComparison.det_map', _root_.map_mul, _root_.map_pow]; rfl
    choose f mem e using this
    refine ⟨.C (EmbeddingMatrix₄ Z 𝔰.s).det⁻¹ * ∏ σ, f σ, Ideal.mul_mem_left _ _ ?_, fun u => ?_⟩
    · rw [← Fintype.sum_ite_mem, ← Finset.prod_pow_eq_pow_sum]; exact Ideal.prod_mem_prod fun σ _ => mem σ
    · simp only [_root_.map_mul, map_prod, MvPolynomial.eval_C, e]; rfl
  · obtain ⟨e, e', x, he, he', ⟨W, h1, h2⟩, h3⟩ := ArtinSoluble.L.Op.ThetaComparison.exists_entry Z lop.crit cc a b
    obtain rfl : e = d := Nat.cast_injective (he.trans hd.symm)
    obtain rfl : e' = d' := Nat.cast_injective (he'.trans hd'.symm)
    rw [hC] at h1; rw [hB] at h3
    exact ⟨x, W, h1, h2, fun l u => (h3 l u).trans (mul_left_comm _ _ _)⟩

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
