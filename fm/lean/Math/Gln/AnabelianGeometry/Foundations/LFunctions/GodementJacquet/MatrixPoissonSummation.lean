import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.TriangularSystem
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.DegreeOfRationalElements
noncomputable section
open Classical Matrix Kronecker
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def PairVectorMatrixEquiv : PlaceIndexedVector ka K (Fin k × Fin k) ≃ AdelicMatrixFamily ka K k where
  toFun u := fun V => Matrix.of fun a b => u (a, b) V
  invFun y := fun p V => y V p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairVectorMatrixEquiv_apply (u : PlaceIndexedVector ka K (Fin k × Fin k)) (V a b) : PairVectorMatrixEquiv u V a b = u (a, b) V := rfl

theorem inAdelicMatrixLattice_pairVectorMatrixEquiv_iff {D : B.HDiv ka K} {u : PlaceIndexedVector ka K (Fin k × Fin k)} : InAdelicMatrixLattice D (PairVectorMatrixEquiv u) ↔ InV D u :=
  ⟨fun h p => h p.1 p.2, fun h a b => h (a, b)⟩

theorem trace_pairVectorMatrixEquiv_mul_transpose (u x : PlaceIndexedVector ka K (Fin k × Fin k)) :
    (fun V => (PairVectorMatrixEquiv u V * (PairVectorMatrixEquiv x V)ᵀ).trace) = fun V => ∑ i, u i V * x i V := by
  funext V
  simp [pairVectorMatrixEquiv_apply, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]

variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
variable (om ψ gen) in
def IsMatrixFourierTransform (Φ Φ' : AdelicMatrixFamily ka K k → Om) : Prop :=
  FT om ψ gen (fun u => Φ (PairVectorMatrixEquiv u)) fun x => Φ' fun V => (PairVectorMatrixEquiv x V)ᵀ

theorem isMatrixFourierTransform_of_isFT (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {Φ Φ' : AdelicMatrixFamily ka K k → Om} (h : IsMatrixFourierTransform₂ om ψ gen Φ Φ') : IsMatrixFourierTransform gen om ψ Φ Φ' := by
  obtain ⟨D₁, D₂, R, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨D₁, D₂, R.map PairVectorMatrixEquiv.symm.toEmbedding, h1, fun y hy => inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.1 (h2 _ hy),
    fun y u hu => h3 (PairVectorMatrixEquiv y) _ (inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.2 hu), fun y hy => inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.1 (h4 _ (Finset.mem_map_equiv.1 hy)), fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨r, ⟨a, b⟩, c⟩ := h5 _ (inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.2 hy)
    exact ⟨PairVectorMatrixEquiv.symm r, ⟨Finset.mem_map_equiv.2 a, inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.1 b⟩, fun s hs =>
      PairVectorMatrixEquiv.eq_symm_apply.2 (c _ ⟨Finset.mem_map_equiv.1 hs.1, inAdelicMatrixLattice_pairVectorMatrixEquiv_iff.2 hs.2⟩)⟩
  · choose D hD using fun p => exists_mem_repartitionSpace fr.2.2.2.2.1.2.2.2.1 _ (hx p)
    obtain ⟨E, hE⟩ := Finite.bddAbove_range D
    beta_reduce
    rw [h6 (fun V => (PairVectorMatrixEquiv x V)ᵀ) ⟨E, fun a b => boundedAdeles_mono (hE ⟨(b, a), rfl⟩) (hD (b, a))⟩, Finset.sum_map]
    refine if_congr ?_ ?_ rfl
    · rw [PairVectorMatrixEquiv.surjective.forall]
      simp only [inAdelicMatrixLattice_pairVectorMatrixEquiv_iff, trace_pairVectorMatrixEquiv_mul_transpose]
    · congr 1
      · simp [sq]
      · refine Finset.sum_congr rfl fun y _ => ?_
        obtain ⟨y, rfl⟩ := PairVectorMatrixEquiv.surjective y
        rw [trace_pairVectorMatrixEquiv_mul_transpose]
        rfl

theorem pairVectorMatrixEquiv_kronecker_mulVec (A C : AdelicMatrixFamily ka K k) (u : PlaceIndexedVector ka K (Fin k × Fin k)) :
    PairVectorMatrixEquiv (mv (fun V => A V ⊗ₖ (C V)ᵀ) u) = fun V => A V * PairVectorMatrixEquiv u V * C V := by
  funext V
  ext a b
  simp only [pairVectorMatrixEquiv_apply, mv, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_entry_mem_RrAA (hF : B.IsFunField ka K) {g : Fam ka K k} (hg : IsAdelicFamily g) (a b) : (fun V => (g V).val a b) ∈ PadicSections.K.RepartitionSpace ka K :=
  PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange.mem_rrAA_of_finite_nonintegral hF _ (hg.subset fun V hV ⟨u, e⟩ => hV (by rw [← e]; exact (u.val a b).2))

theorem fourier_transform_matrix_two_sided_mul (vc : AdelicVectorChangeOfVariables) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {Φ Φ' : AdelicMatrixFamily ka K k → Om} (h : IsMatrixFourierTransform gen om ψ Φ Φ') {g g' : Fam ka K k} {d d' : ℤ}
    (a : IsAdelicFamily g) (a' : IsAdelicFamily g') (b : IsDeg g d) (b' : IsDeg g' d') :
    IsMatrixFourierTransform gen om ψ (fun y => Φ fun V => (g V)⁻¹.val * y V * (g' V).val)
      fun x => (Nat.card ka : Om) ^ ((k : ℤ) * (d' - d)) * Φ' fun V => (g' V)⁻¹.val * x V * (g V).val := by
  obtain ⟨D, rfl, hD⟩ := b
  obtain ⟨D', rfl, hD'⟩ := b'
  have W := fr.2.2.2.2.1
  have e := fun {g : Fam ka K k} (h : IsAdelicFamily g) => matrix_entry_mem_RrAA fr.2.1 h
  have := vc ka K Om gen K0 om ψ 0 fr (Fin k × Fin k) _ _ (fun V => (g V)⁻¹.val ⊗ₖ (g' V).valᵀ) (fun V => (g V).val ⊗ₖ (g' V)⁻¹.valᵀ)
    ((k : ℤ) • (D' - D)) h (fun V => by
      rw [← mul_kronecker_mul, ← transpose_mul, Units.inv_mul, Units.inv_mul, transpose_one, one_kronecker_one]
      ext i j
      simp [one_apply])
    (fun i => ⟨fun j => adele_mul_mem W (e (PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange.isAdelicFamily_inv₂ a) _ _) (e a' _ _), fun j => adele_mul_mem W (e a _ _) (e (PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange.isAdelicFamily_inv₂ a') _ _)⟩)
    (fun V t ht => by
      have h0 := B.Voc_unif_ne_zero V ht
      have : ((g V)⁻¹.val ⊗ₖ (g' V).valᵀ).det = ((g' V).val.det / (g V).val.det) ^ k := by
        rw [det_kronecker, det_transpose, Fintype.card_fin, ← mul_pow, Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', div_eq_inv_mul]
      convert congrArg V.1.valuation this using 1
      · congr
      · rw [map_pow, map_div₀, hD V t ht, hD' V t ht, ← zpow_sub₀ h0, ← zpow_natCast, ← _root_.zpow_mul]
        simp [mul_comm])
  unfold IsMatrixFourierTransform
  convert this using 3 with y x x
  · exact (pairVectorMatrixEquiv_kronecker_mulVec _ _ _).symm
  · rw [FunctionFieldLFunctionRoots.divisor_deg_zsmul₄, FunctionFieldLFunctionRoots.divisor_deg_sub₇]
  · have := pairVectorMatrixEquiv_kronecker_mulVec (fun V => (g V).valᵀ) (fun V => (g' V)⁻¹.valᵀ) x
    congr 1
    funext V
    refine Eq.trans ?_ (congrArg transpose (congrFun this V)).symm
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem matrix_poisson_summation (po : AdelicPoissonSummation₂) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {Φ Φ' : AdelicMatrixFamily ka K k → Om} (h : IsMatrixFourierTransform gen om ψ Φ Φ') :
    (∀ Φ'', IsMatrixFourierTransform gen om ψ Φ Φ'' → ∀ y, Φ'' (fun _ => y) = Φ' fun _ => y) ∧ {y | Φ (fun _ => y) ≠ 0}.Finite ∧ {y | Φ' (fun _ => y) ≠ 0}.Finite ∧
      ∑ᶠ y, Φ (fun _ => y) = ∑ᶠ y, Φ' fun _ => y := by
  obtain ⟨h1, -, h2, h3⟩ := (po ka K Om gen K0 om ψ 0 fr (Fin k × Fin k) _).2 _ h
  let e : (Fin k × Fin k → K) ≃ Matrix (Fin k) (Fin k) K := ⟨fun u => of fun a b => u (a, b), fun y p => y p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  let e' : (Fin k × Fin k → K) ≃ Matrix (Fin k) (Fin k) K := ⟨fun u => of fun a b => u (b, a), fun y p => y p.2 p.1, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun Φ'' h' y => h1 _ h' (cV (e'.symm y)) (isAdelicVector_const _), (h2.image e).subset fun y hy => ⟨e.symm y, Or.inl hy, rfl⟩,
    (h2.image e').subset fun y hy => ⟨e'.symm y, Or.inr hy, rfl⟩, ?_⟩
  rw [← finsum_comp_equiv e, ← finsum_comp_equiv e']
  exact h3
end PadicSections.G.FunctionFieldLanglands.B2
