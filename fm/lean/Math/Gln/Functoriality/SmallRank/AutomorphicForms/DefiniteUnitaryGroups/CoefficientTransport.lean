import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LevelCondition
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.IntegralModel
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open WeilDeligneTheory (Mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l : ℕ} [Fact l.Prime]

theorem fd_adjoin {T : Set (Ql l)} (hT : T.Finite) :
    FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] T : Cf l) :=
  have : Finite T := hT
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem ext_mem {E : Type} [Field E] [NumberField E] {w : AdelicSymplecticBasics.Pl E} (L : Cf l) (fd : FiniteDimensional ℚ_[l] L)
    (f : w.adicCompletion E →+* Ql l) (hf : Continuous f) (h : ∀ x : E, f (algebraMap E _ x) ∈ L)
    (x : w.adicCompletion E) : f x ∈ L := by
  have hcl : IsClosed (L : Set (Ql l)) :=
    @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ L.toSubalgebra.toSubmodule fd
  exact (HeightOneSpectrum.denseRange_algebraMap E w).induction_on (p := fun x => f x ∈ L) x
    (hcl.preimage hf) h

theorem range_sub {E : Type} [Field E] [NumberField E] (τ : E →+* Ql l) (L : Cf l)
    (h : ∀ x ∈ Set.range (Module.finBasis ℚ E), τ x ∈ L) (x : E) : τ x ∈ L := by
  rw [← (Module.finBasis ℚ E).sum_repr x, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  refine mul_mem ?_ (h _ ⟨i, rfl⟩)
  have : τ (algebraMap ℚ E ((Module.finBasis ℚ E).repr x i)) =
      algebraMap ℚ (Ql l) ((Module.finBasis ℚ E).repr x i) := by
    simp
  rw [this, IsScalarTower.algebraMap_apply ℚ ℚ_[l] (Ql l)]
  exact L.algebraMap_mem _

theorem det_mem' {n : ℕ} (L : Cf l) (g : Matrix (Fin n) (Fin n) (Ql l)) (h : ∀ i j, g i j ∈ L) : g.det ∈ L := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem xi_eval (ι : Ql l ≃+* ℂ) {n d M : ℕ} {ξ : GL (Fin n) ℂ →* Mat d ℂ}
    {P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j))
    (g : GL (Fin n) (Ql l)) (i j) : ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j) =
      MvPolynomial.eval (fun q : Fin n × Fin n => g.val q.1 q.2)
        (MvPolynomial.map ι.symm.toRingHom (P i j)) / g.val.det ^ M := by
  rw [eq_div_iff (pow_ne_zero _ g.det_ne_zero)]
  apply ι.injective
  have h1 := hP (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j
  have h2 : ι g.val.det = (Matrix.GeneralLinearGroup.map ι.toRingHom g).val.det :=
    RingHom.map_det ι.toRingHom g.val
  rw [map_mul, map_pow, h2, RingEquiv.apply_symm_apply, h1, MvPolynomial.eval_map]
  refine ((MvPolynomial.eval₂_comp_left ι.toRingHom _ _ _).trans ?_).symm
  rw [show ι.toRingHom.comp ι.symm.toRingHom = RingHom.id ℂ from RingHom.ext ι.apply_symm_apply]
  rfl

theorem xi_mem (ι : Ql l ≃+* ℂ) {n d M : ℕ} {ξ : GL (Fin n) ℂ →* Mat d ℂ}
    {P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ}
    (hP : ∀ g i j, ξ g i j * g.val.det ^ M = MvPolynomial.eval (fun p => g.val p.1 p.2) (P i j))
    (L : Cf l) (g : GL (Fin n) (Ql l)) (i j) (hc : ∀ c ∈ (MvPolynomial.map ι.symm.toRingHom (P i j)).coeffs, c ∈ L)
    (hg : ∀ a b, g.val a b ∈ L) : ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) i j) ∈ L := by
  rw [xi_eval ι hP]
  refine div_mem ?_ (pow_mem (det_mem' L _ hg) _)
  exact MvPolynomial.eval_mem (s := L) (fun m hm => hc _ (MvPolynomial.coeff_mem_coeffs m (MvPolynomial.mem_support_iff.1 hm))) fun q => hg _ _

def cjH {d : ℕ} {R : Type} [Ring R] (X : GL (Fin d) R) : Matrix (Fin d) (Fin d) R →* Matrix (Fin d) (Fin d) R where
  toFun m := X.val * m * X⁻¹.val
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_assoc]
    rw [← mul_assoc X⁻¹.val, Units.inv_mul, one_mul]

theorem conjHom_apply₄ {d : ℕ} {R : Type} [Ring R] (X : GL (Fin d) R) (m) : cjH X m = X.val * m * X⁻¹.val := rfl

theorem ex_lat {Γ : Type} [Group Γ] [TopologicalSpace Γ] {K : Subgroup Γ} (hK : IsCompact (K : Set Γ)) {d : ℕ}
    (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (hc : ∀ a b, Continuous fun g => ξ g a b) (L : Cf l)
    (fd : FiniteDimensional ℚ_[l] L) (hm : ∀ g a b, ξ g a b ∈ L) :
    ∃ X : GL (Fin d) (Ql l), ∀ u ∈ K, ∀ i j, cjH X (ξ u) i j ∈ OE L := by
  let f : Γ → (Fin d × Fin d → Ql l) := fun g p => ξ g p.1 p.2
  have hf : Continuous f := continuous_pi fun p => hc _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨X, hX⟩ := (lat l d (ξ '' K) ⟨1, one_mem _, map_one _⟩ (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, mul_mem hx hy, map_mul _ _ _⟩)).2 L fd (by
    rintro _ ⟨x, -, rfl⟩ i j
    exact hm _ _ _) ⟨M, by
    rintro _ ⟨x, hx, rfl⟩ i j
    exact (norm_le_pi_norm (f x) (i, j)).trans (hM x hx)⟩
  exact ⟨X, fun u hu i j => hX _ ⟨u, hu, rfl⟩ i j⟩

theorem ex_near {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] {d : ℕ}
    (T : (∀ i, G i) →* Matrix (Fin d) (Fin d) (Ql l)) (hc : ∀ a b, Continuous fun h => T h a b)
    (X : GL (Fin d) (Ql l)) : ∃ t : ∀ i, Set (G i), (∀ i, t i ∈ 𝓝 (1 : G i)) ∧
      ∀ h : ∀ i, G i, (∀ i, h i ∈ t i) → ∀ a b, ‖(cjH X (T h) - 1) a b‖ < 1 := by
  have hT : Continuous fun h => T h := continuous_matrix hc
  have hW : ∀ᶠ h in 𝓝 (1 : ∀ i, G i), ∀ a b, ‖(cjH X (T h) - 1) a b‖ < 1 := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have c : Continuous fun h => ‖(cjH X (T h) - 1) a b‖ :=
      (((continuous_const.matrix_mul hT).matrix_mul continuous_const).sub continuous_const).matrix_elem a b |>.norm
    have e : ‖(cjH X (T 1) - 1) a b‖ = 0 := by
      rw [map_one, map_one, sub_self, Matrix.zero_apply, norm_zero]
    exact Filter.Tendsto.eventually_lt_const (v := 0) one_pos (c.tendsto' 1 0 e)
  rw [Filter.Eventually, nhds_pi] at hW
  obtain ⟨Is, -, t, ht, hsub⟩ := Filter.mem_pi.1 hW
  exact ⟨t, ht, fun h hh => hsub fun i _ => hh i⟩

theorem ex_deep {E : Fld} [NumberField E] {I : Type} [Fintype I] {N d : ℕ} (w : I → AdelicSymplecticBasics.Pl E)
    (T : (∀ i, GL (Fin N) ((w i).adicCompletion E)) →* Matrix (Fin d) (Fin d) (Ql l))
    (hc : ∀ a b, Continuous fun h => T h a b) (X : GL (Fin d) (Ql l)) :
    ∃ m, ∀ h : ∀ i, GL (Fin N) ((w i).adicCompletion E), (∀ i, h i ∈ PrincipalCongruenceSubgroup₅ (w i) N m) → ∀ a b, ‖(cjH X (T h) - 1) a b‖ < 1 := by
  obtain ⟨t, ht, hh⟩ := ex_near (G := fun i => GL (Fin N) ((w i).adicCompletion E)) T hc X
  have : ∀ i, ∃ m, ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (w i) (Fin N) m, k ∈ t i := fun i => SymplecticTransfer.exists_principalCongruenceSubgroupGL (ht i)
  choose m hm using this
  refine ⟨Finset.univ.sup m, fun h h' => hh h fun i => hm i (h i) ?_⟩
  have h1 : h i ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (w i) (Fin N) (Finset.univ.sup m) := UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _ (h' i)
  exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finset.le_sup (Finset.mem_univ i)) h1

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open WeilDeligneTheory (Mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (e : Fin d ≃ κ)

def trM : Matrix κ κ ℂ →* Matrix (Fin d) (Fin d) (Ql l) where
  toFun M := Matrix.of fun a b => ι.symm (M (e a) (e b))
  map_one' := by ext a b; simp [Matrix.one_apply, apply_ite ι.symm]
  map_mul' g g' := by ext a b; simp [Matrix.mul_apply, ← e.sum_comp]

def bkM : Matrix (Fin d) (Fin d) (Ql l) →* Matrix κ κ ℂ where
  toFun M := Matrix.reindex e e (M.map ι)
  map_one' := by simp
  map_mul' g g' := by
    simp only [Matrix.reindex_apply, Matrix.map_mul, Matrix.submatrix_mul_equiv]

theorem reindexMap_apply (M) : bkM ι e M = Matrix.reindex e e (M.map ι) := rfl
theorem reindexMap_transport (M : Matrix κ κ ℂ) : bkM ι e (trM ι e M) = M := by
  ext a b
  simp [bkM, trM]

variable {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] {dI : I → ℕ} {G : I → Type} [∀ i, Group (G i)]
  (ξ : ∀ i, GL (Fin N) ℂ →* Mat (dI i) ℂ) (α : ∀ i, G i →* GL (Fin N) (Ql l))

def phi : (∀ i, G i) →* Matrix (∀ i, Fin (dI i)) (∀ i, Fin (dI i)) ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (ξ i).comp ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp ((α i).comp (Pi.evalMonoidHom G i)))

theorem tr_phi (e : Fin d ≃ ∀ i, Fin (dI i)) (h a b) : trM ι e (phi ι ξ α h) a b =
    ∏ i, ι.symm (ξ i (Matrix.GeneralLinearGroup.map ι.toRingHom (α i (h i))) (e a i) (e b i)) := by
  change ι.symm (∏ i, _) = _
  rw [map_prod]
  rfl

theorem cont_T [∀ i, TopologicalSpace (G i)] (hα : ∀ i, Continuous fun x => (α i x).val)
    (hw : ∀ i, ∃ a, DefiniteUnitaryGroup.IsHighestWeightRep a (ξ i)) (e : Fin d ≃ ∀ i, Fin (dI i)) (a b) :
    Continuous fun h => trM ι e (phi ι ξ α h) a b := by
  simp only [tr_phi]
  refine continuous_finsetProd _ fun i _ => ?_
  obtain ⟨_, hh⟩ := hw i
  exact DefiniteUnitaryGroup.continuous_highestWeightRep_entry ι hh (X := ∀ i, G i) (fun h => α i (h i)) ((hα i).comp (continuous_apply i)) _ _

theorem ex_fin (hw : ∀ i, ∃ a, DefiniteUnitaryGroup.IsHighestWeightRep a (ξ i)) (e : Fin d ≃ ∀ i, Fin (dI i)) (Q : I → Set (Ql l))
    (hQ : ∀ i, (Q i).Finite)
    (hα : ∀ L : Cf l, FiniteDimensional ℚ_[l] L → (∀ i, ∀ x ∈ Q i, x ∈ L) → ∀ i x a b, (α i x).val a b ∈ L) :
    ∃ L : Cf l, FiniteDimensional ℚ_[l] L ∧ ∀ h a b, trM ι e (phi ι ξ α h) a b ∈ L := by
  have hw' : ∀ i, ∃ (M : ℕ) (P : Fin (dI i) → Fin (dI i) → MvPolynomial (Fin N × Fin N) ℂ), ∀ g a b,
      ξ i g a b * g.val.det ^ M = MvPolynomial.eval (fun p => g.val p.1 p.2) (P a b) := fun i => by
    obtain ⟨_, h, -⟩ := hw i
    exact h
  choose M P hP using hw'
  let R : Set (Ql l) := (⋃ i, Q i) ∪ ⋃ i, ⋃ a, ⋃ b, ↑(MvPolynomial.map ι.symm.toRingHom (P i a b)).coeffs
  have hR : R.Finite := (Set.finite_iUnion hQ).union (Set.finite_iUnion fun i => Set.finite_iUnion fun a =>
    Set.finite_iUnion fun b => Finset.finite_toSet _)
  have fd := fd_adjoin hR
  refine ⟨_, fd, fun h a b => ?_⟩
  rw [tr_phi]
  refine prod_mem fun i _ => xi_mem ι (hP i) _ _ _ _ (fun c hc => ?_) (hα _ fd (fun i x hx => ?_) _ _)
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨_, Set.mem_iUnion.2 ⟨_, hc⟩⟩⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (Set.mem_iUnion.2 ⟨i, hx⟩))

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsDedekindDomain
open scoped UnitaryBaseChange
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ prG act Datum)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems
noncomputable section
namespace UnitaryDatumConstruction₂
variable {l : ℕ} [Fact l.Prime]
variable {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AdelicSymplecticBasics.Pl E)} {A : UnitaryTraceComparison.Arch N (E := E) B}

def HasPadicCoefficientSystem (F : DefiniteUnitaryGroup.Frame N B C S) (ι : Ql l ≃+* ℂ) (lw : UnitaryBaseChange.HighestWeightDatum A) : Prop :=
  ∃ (d : ℕ) (ξ : FiniteAdelicUnitaryGroup₄ B C →* Matrix (Fin d) (Fin d) (Ql l)) (e : Fin d ≃ lw.κ) (Y : GL lw.κ ℂ),
    0 < d ∧ (lw.a = 0 → d = 1 ∧ ξ = 1) ∧
    (∀ g, (∀ w : AdelicSymplecticBasics.Pl E, (l : 𝓞 E) ∈ w.asIdeal → prG C w g = 1) → ξ g = 1) ∧
    (∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ u ∈ F.K, ∀ i j, ξ u i j ∈ OE E') ∧
    (∃ m, ∀ u ∈ F.K, (∀ w (hw : w ∉ S), (l : 𝓞 E) ∈ w.asIdeal → DefiniteUnitaryGroup.splitPlaceProjection C (F.ψ w hw) u ∈ PrincipalCongruenceSubgroup₅ w N m) →
      ∀ i j, ‖(ξ u - 1) i j‖ < 1) ∧
    ∀ γ : unitary B, Y.val * Matrix.reindex e e ((ξ (DefiniteUnitaryGroup.jG B C γ)).map ι) = lw.ρ γ * Y.val

theorem coef_zero (F : DefiniteUnitaryGroup.Frame N B C S) (ι : Ql l ≃+* ℂ) (lw : UnitaryBaseChange.HighestWeightDatum A) (h : lw.a = 0) : HasPadicCoefficientSystem F ι lw := by
  have hd : ∀ i, lw.d i = 1 ∧ ∀ g, lw.ξ i g = 1 := fun i =>
    UnitaryTraceComparison.Wt.trivial_of_highestWeight_zero N _ _ (by have := lw.hw i; rw [h] at this; exact this)
  have hu : ∀ a b : lw.κ, a = b := fun a b => funext fun i => Fin.ext (by
    have := (hd i).1; have := (a i).2; have := (b i).2; omega)
  have : Unique lw.κ := ⟨⟨fun i => ⟨0, by have := (hd i).1; omega⟩⟩, fun a => hu _ _⟩
  have hρ : ∀ γ, lw.ρ γ = 1 := fun γ => by
    ext a b
    rw [hu a b, Matrix.one_apply_eq]
    refine Finset.prod_eq_one fun i _ => ?_
    change lw.ξ i _ _ _ = 1
    rw [(hd i).2]
    exact Matrix.one_apply_eq _
  refine ⟨1, 1, Equiv.ofUnique _ _, 1, one_pos, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl,
    ⟨⊥, inferInstance, fun u _ i j => ?_⟩, ⟨0, fun _ _ _ i j => by simp⟩, fun γ => ?_⟩
  · rw [MonoidHom.one_apply, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · simp [hρ]

theorem coef_core (D : Datum B N C S) (hN : 1 < N) (F : DefiniteUnitaryGroup.Frame N B C S) (hF : DefiniteUnitaryGroup.FrameFacts F)
    (ι : Ql l ≃+* ℂ) (lw : UnitaryBaseChange.HighestWeightDatum A) (h0 : lw.a ≠ 0) (w : A.I → AdelicSymplecticBasics.Pl E) (wS : ∀ i, w i ∉ S)
    (wl : ∀ i, (l : 𝓞 E) ∈ (w i).asIdeal) (ext : ∀ i, (w i).adicCompletion E →+* Ql l)
    (c1 : ∀ i, Continuous (ext i)) (c2 : ∀ i x, ι (ext i (algebraMap E _ x)) = A.φ i x) :
    HasPadicCoefficientSystem F ι lw := by
  have nf := DefiniteUnitaryGroup.reducedNormStatement_holds N E B (by omega) D.central D.dim
  let ψ : ∀ i, DefiniteUnitaryGroup.Spl B N (w i) := fun i => F.ψ (w i) (wS i)
  let p : FiniteAdelicUnitaryGroup₄ B C →* (∀ i, GL (Fin N) ((w i).adicCompletion E)) := MonoidHom.pi fun i => DefiniteUnitaryGroup.splitPlaceProjection C (ψ i)
  let α : ∀ i, GL (Fin N) ((w i).adicCompletion E) →* GL (Fin N) (Ql l) :=
    fun i => Matrix.GeneralLinearGroup.map (ext i)
  let e := (Fintype.equivFin lw.κ).symm
  let T := (trM ι e).comp (phi ι lw.ξ α)
  have hw : ∀ i, ∃ a, DefiniteUnitaryGroup.IsHighestWeightRep a (lw.ξ i) := fun i => ⟨_, lw.hw i⟩
  have hT : ∀ a b, Continuous fun h => T h a b := cont_T ι lw.ξ α
    (fun i => (Units.continuous_val).matrix_map (c1 i)) hw e
  have hp : Continuous p := continuous_pi fun i => hF.continuous_splitMatrixComponent (ψ i)
  let τ : A.I → (E →+* Ql l) := fun i => ι.symm.toRingHom.comp (A.φ i)
  have cτ : ∀ i x, ext i (algebraMap E _ x) = τ i x := fun i x => ι.injective (by
    rw [c2]; exact (ι.apply_symm_apply _).symm)
  obtain ⟨L, fd, hL⟩ := ex_fin ι lw.ξ α hw e (fun i => τ i '' Set.range (Module.finBasis ℚ E))
    (fun i => (Set.finite_range _).image _) fun L fd hQ i x a b =>
      ext_mem L fd (ext i) (c1 i) (fun y => by
        rw [cτ]
        exact range_sub _ L (fun z hz => hQ i _ ⟨z, hz, rfl⟩) y) _
  obtain ⟨X, hX⟩ := ex_lat hF.K_cpt (T.comp p) (fun a b => (hT a b).comp hp) L fd fun g a b => hL _ a b
  obtain ⟨m, hm⟩ := ex_deep w T hT X
  choose Z hZ using fun i => DefiniteUnitaryGroup.sn nf (A.φ i) (DefiniteUnitaryGroup.complexMatrixEmbedding (ψ i) (ι.toRingHom.comp (ext i))) (A.ψ i)
    (fun a => by rw [DefiniteUnitaryGroup.complexMatrixEmbedding_algebraMap]; exact congrArg _ (c2 i a)) (A.scal i)
  let Ξ := DefiniteUnitaryGroup.piHom fun i => (lw.ξ i).comp (Pi.evalMonoidHom (fun _ : A.I => GL (Fin N) ℂ) i)
  have ne' : ∀ i, Nonempty (Fin (lw.d i)) := fun i => by
    obtain ⟨-, -, v, v0, -⟩ := lw.hw i
    by_contra hc
    exact v0 (funext fun j => (hc ⟨j⟩).elim)
  have ne : Nonempty lw.κ := ⟨fun i => (ne' i).some⟩
  refine ⟨_, (cjH X).comp (T.comp p), e, Ξ.toHomUnits Z * Units.map (bkM ι e) X⁻¹, Fintype.card_pos,
    fun h => (h0 h).elim, fun g hg => ?_, ⟨L, fd, hX⟩,
    ⟨m, fun u _ hu i j => hm (p u) (fun i => hu (w i) (wS i) (wl i)) i j⟩, fun γ => ?_⟩
  · have : p g = 1 := funext fun i => (DefiniteUnitaryGroup.iw_eq_one_iff_prG_eq_one _).2 (hg _ (wl i))
    simp only [MonoidHom.comp_apply, this, map_one]
  · have k : Ξ Z * phi ι lw.ξ α (p (DefiniteUnitaryGroup.jG B C γ)) = lw.ρ γ * Ξ Z := by
      have k2 : lw.ρ γ = Ξ fun i => Units.map (A.ψ i).toMonoidHom (Unitary.toUnits γ) := rfl
      have k1 : phi ι lw.ξ α (p (DefiniteUnitaryGroup.jG B C γ)) = Ξ fun i => Matrix.GeneralLinearGroup.map
        (ι.toRingHom.comp (ext i)) (DefiniteUnitaryGroup.splitPlaceProjection C (ψ i) (DefiniteUnitaryGroup.jG B C γ)) := rfl
      rw [k1, k2, ← map_mul, ← map_mul]
      congr 1
      funext i
      exact (Units.ext (hZ i γ.1)).symm
    have b1 : bkM ι e X⁻¹.val * bkM ι e X.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    change (Ξ Z * bkM ι e X⁻¹.val) * bkM ι e (X.val * trM ι e (phi ι lw.ξ α (p (DefiniteUnitaryGroup.jG B C γ))) * X⁻¹.val) =
      lw.ρ γ * (Ξ Z * bkM ι e X⁻¹.val)
    rw [map_mul, map_mul, reindexMap_transport, mul_assoc (Ξ Z), ← mul_assoc (bkM ι e X⁻¹.val), ← mul_assoc (bkM ι e X⁻¹.val),
      b1, one_mul, ← mul_assoc, k, mul_assoc]

theorem coef_main (D : Datum B N C S) (hN : 1 < N) (F : DefiniteUnitaryGroup.Frame N B C S) (hF : DefiniteUnitaryGroup.FrameFacts F)
    (ι : Ql l ≃+* ℂ) (lw : UnitaryBaseChange.HighestWeightDatum A)
    (h : lw.a = 0 ∨ ∀ w : AdelicSymplecticBasics.Pl E, (l : 𝓞 E) ∈ w.asIdeal → AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ w ∉ S) : HasPadicCoefficientSystem F ι lw := by
  by_cases h0 : lw.a = 0
  · exact coef_zero F ι lw h0
  have hS := h.resolve_left h0
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (DefiniteUnitaryGroup.tEmb E).1 l
  let τ : A.I → (E →+* Ql l) := fun i => ι.symm.toRingHom.comp (A.φ i)
  have wl : ∀ i, (l : 𝓞 E) ∈ (pl (τ i)).asIdeal := fun i => (c4 _).2 ⟨_, rfl⟩
  exact coef_core D hN F hF ι lw h0 (fun i => pl (τ i)) (fun i => (hS _ (wl i)).2) wl (fun i => ext (τ i))
    (fun i => c1 _) fun i x => by
      rw [c2]; exact ι.apply_symm_apply _

theorem coef : Coef := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN D F hF ι lw h => coef_main D hN F hF ι lw h

end UnitaryDatumConstruction₂
end
end TameTaylorWilesSystems
end
