import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.DomainDimension
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.HolomorphicSections
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.Topology.EuclideanSpace.InvarianceOfDomain
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ComplexAnalysis
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.CorrespondenceFromRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationsInFamilies
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.IntegralAdelesLattice
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.PeriodFibres
import Gln.Functoriality.SmallRank.Analysis.SeveralComplexVariables.BoundedHolomorphicLimits
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.AdmissibleLocusClopen
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.PrincipalLevels
section
open NumberField Matrix Complex
open scoped ComplexConjugate ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.CMPointFrame
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def frm (t : ℂ) : Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ := fromRows 1 (t • 1)
theorem frame_conjTranspose (t : ℝ) : (frm t)ᴴ = fromCols 1 ((t : ℂ) • 1) := by
  ext i (j | j) <;> by_cases h : i = j <;> simp [frm, h, eq_comm]
theorem frm_S (t : ℝ) : (frm t)ᴴ * UniformisedCompactification.Sfm ℂ = fromCols ((t : ℂ) • 1) 1 := by
  rw [frame_conjTranspose, UniformisedCompactification.Sfm, fromCols_mul_fromBlocks]; simp
theorem frm_gram (t : ℝ) : (frm t)ᴴ * UniformisedCompactification.Sfm ℂ * frm t = ((2 * t : ℝ) : ℂ) • 1 := by
  rw [frm_S, frm, fromCols_mul_fromRows]; simp [two_mul, add_smul]
theorem frm_J (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) (t : ℝ) (ht : t ≠ 0) (hZ : Z w = frm t) :
    FrameComplexStructure₄ Z w = I • fromBlocks 0 (((t : ℂ)⁻¹) • 1) ((t : ℂ) • 1) 0 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hi : (((2 * t : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = (((2 * t : ℝ) : ℂ))⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by push_cast; simp [ht']), Matrix.one_mul, one_smul])
  have e : frm t * (((2 * t : ℝ) : ℂ))⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) * (frm t)ᴴ * UniformisedCompactification.Sfm ℂ =
      (((2 * t : ℝ) : ℂ))⁻¹ • (frm t * ((frm t)ᴴ * UniformisedCompactification.Sfm ℂ)) := by
    simp [Matrix.mul_assoc]
  unfold FrameComplexStructure₄
  rw [hZ, frm_gram, hi, e, frm_S, frm, fromRows_mul_fromCols]
  congr 1
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h] <;> field_simp <;> ring
theorem blk_map (φ : F →+* ℂ) (x p q : F) : (fromBlocks (x • 1) (p • 1) (q • 1) (x • 1) :
    Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F).map φ = fromBlocks (φ x • 1) (φ p • 1) (φ q • 1) (φ x • 1) := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h]
theorem key (c : UnitarySimilitudeSetting F) (t₀ m₀ : ℤ) (α : ℂ) (h1 : α + conj α = t₀) (h2 : α * conj α = m₀) (hy : 0 < α.im) :
    ∃ (Z : UniformisedCompactification.Frame₃ F) (B : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F), UniformisedCompactification.IsNeg Z ∧
      ∀ w : InfinitePlace F, B.map w.embedding = (α.re : ℂ) • 1 - (α.im : ℂ) • FrameComplexStructure₄ Z w := by
  have hre : (t₀ : ℂ) = 2 * α.re := by rw [← h1, Complex.add_conj]; push_cast; ring
  have hm : (m₀ : ℂ) = α.re ^ 2 + α.im ^ 2 := by
    rw [← h2, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
  have hb : ∀ w : InfinitePlace F, w.embedding c.ξ = I * ((w.embedding c.ξ).im : ℂ) := fun w => by
    have h := congrArg Complex.re (UniformisationExists₃.emb_star w.embedding c.ξ)
    rw [c.ξ_star, map_neg, Complex.neg_re, Complex.conj_re] at h
    apply Complex.ext <;> simp <;> linarith
  let t : InfinitePlace F → ℝ := fun w => -(2 * α.im * (w.embedding c.ξ).im)
  have ht : ∀ w, t w < 0 := fun w => neg_neg_of_pos (mul_pos (mul_pos two_pos hy) (c.ξ_im w))
  refine ⟨fun w => frm (t w), fromBlocks (((t₀ : F) / 2) • 1) ((-(2 * c.ξ)⁻¹) • 1)
    ((((4 * m₀ - t₀ ^ 2 : ℤ) : F) / 2 * c.ξ) • 1) (((t₀ : F) / 2) • 1), fun w => ?_, fun w => ?_⟩
  · have e : (-((frm (t w))ᴴ * UniformisedCompactification.Sfm ℂ * frm (t w))) = ((-(2 * t w) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [frm_gram]; push_cast; simp
    change (-((frm (t w))ᴴ * UniformisedCompactification.Sfm ℂ * frm (t w))).PosDef
    rw [e]
    exact Matrix.PosDef.one.smul (by exact_mod_cast (by linarith [ht w] : 0 < -(2 * t w)))
  · rw [frm_J _ w (t w) (ht w).ne rfl]
    have hbw := c.ξ_im w
    set b := (w.embedding c.ξ).im with hbd
    have hb' : w.embedding c.ξ = I * (b : ℂ) := hb w
    have b0 : (b : ℂ) ≠ 0 := by exact_mod_cast hbw.ne'
    have y0 : (α.im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have e0 : w.embedding ((t₀ : F) / 2) = α.re := by
      rw [map_div₀, map_intCast, hre, map_ofNat]; field_simp
    have e1 : w.embedding (-(2 * c.ξ)⁻¹) = I / (2 * b) := by
      rw [map_neg, map_inv₀, map_mul, hb', map_ofNat]
      field_simp
      simp
    have e2 : w.embedding (((4 * m₀ - t₀ ^ 2 : ℤ) : F) / 2 * c.ξ) = 2 * α.im ^ 2 * b * I := by
      rw [map_mul, map_div₀, map_intCast, hb', map_ofNat]
      push_cast
      rw [hm, hre]; ring
    have et : ((t w : ℝ) : ℂ) = -(2 * α.im * b) := by simp [t, hbd]
    rw [et, blk_map, e0, e1, e2]
    ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [h] <;> field_simp
end MiddleDegreeVanishing.CMPointFrame
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.CMPointFrame
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem scal {g : ℕ} {Z : UniformisedCompactification.Frame₃ F} {B : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {α : ℂ}
    (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin g → ℂ))
    (hJ : ∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v))
    (hB : ∀ w : InfinitePlace F, B.map w.embedding = (α.re : ℂ) • 1 - (α.im : ℂ) • FrameComplexStructure₄ Z w) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    jR (archimedeanEmbeddingVector₂ (B *ᵥ y)) = α • jR (archimedeanEmbeddingVector₂ y) := by
  have e : archimedeanEmbeddingVector₂ (B *ᵥ y) = α.re • archimedeanEmbeddingVector₂ y - α.im • (fun w => FrameComplexStructure₄ Z w *ᵥ archimedeanEmbeddingVector₂ y w) := by
    funext w
    have h : archimedeanEmbeddingVector₂ (B *ᵥ y) w = (B.map w.embedding) *ᵥ archimedeanEmbeddingVector₂ y w := by
      ext i; simp [archimedeanEmbeddingVector₂, mulVec, dotProduct]
    rw [h, hB, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec]
    ext i; simp
  rw [e, map_sub, map_smul, map_smul, hJ]
  ext i
  have hα := (Complex.re_add_im α).symm
  simp
  linear_combination (-jR (archimedeanEmbeddingVector₂ y) i) * hα
theorem lat_mul {g : ℕ} {Γ : Submodule ℤ (Fin g → ℂ)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {α : ℂ}
    (h : ∀ z ∈ Γ, ∃ n : ℕ, 0 < n ∧ n • (α • z) ∈ Γ) : ∃ m : ℕ, 0 < m ∧ ∀ z ∈ Γ, ((m : ℂ) * α) • z ∈ Γ := by
  obtain ⟨b, rfl⟩ := hΓ
  choose n n0 hn using fun i => h (b i) (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨∏ i, n i, Finset.prod_pos fun i _ => n0 i, fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e : (((∏ j, n j : ℕ) : ℂ) * α) • b i = (∏ j ∈ Finset.univ.erase i, n j) • n i • α • b i := by
      rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)]
      simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast; ring_nf
    rw [e]
    exact Submodule.smul_of_tower_mem _ _ (hn i)
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_comm]; exact Submodule.smul_mem _ a hx
theorem ind_rel {g : ℕ} {X : AbS ℂ g} {Γ : Submodule ℤ (Fin g → ℂ)} {e} (h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) {φ : End X} {μ : ℂ}
    (hφ : Un.Ind h h (μ • LinearMap.id) (End.h φ)) (A B : ℤ) (hq : μ * μ - A * μ + B = 0) :
    φ * φ - (A : End X) * φ + (B : End X) = 0 := by
  refine HeckeRelationCalculus.ptDet rigid_holds₂ (X := X) (Y := X) _ 0 fun x _ _ _ => ?_
  obtain ⟨z, rfl⟩ := Un.pt_surj h x
  let ev : End X →+ X.P ℂ := AddMonoidHom.mk' (fun u => Hom.app (End.h u) _ (Un.pt h z)) fun a b => Hom.add_app a b _ _
  have e1 : ev φ = Un.pt h (μ • z) := hφ z
  have e2 : ev (φ * φ) = Un.pt h (μ • μ • z) := (Hom.comp_app φ φ _ _).trans (by
    rw [show Hom.app (End.h φ) _ (Un.pt h z) = _ from hφ z]; exact hφ _)
  have e3 : ev 1 = Un.pt h z := Subtype.ext (Category.comp_id _)
  change ev _ = ev 0
  have e4 : μ • μ • z - A • μ • z + B • z = 0 := by
    ext i
    simp
    linear_combination z i * hq
  rw [← zsmul_eq_mul, ← zsmul_one B, map_add, map_sub, map_zsmul, map_zsmul, e1, e2, e3, ← map_zsmul, ← map_zsmul,
    ← map_sub, ← map_add, e4, map_zero, map_zero]
theorem conj_tau (c : UnitarySimilitudeSetting F) (j : c.D.I) (b : c.D.O) :
    conj (c.sC (c.D.τ j b)) = c.sC (c.D.τ j (star b)) := by
  rw [c.emb_eq, c.emb_eq, c.orderEquiv_star, UniformisationExists₃.emb_star]
theorem tau_tr (c : UnitarySimilitudeSetting F) (j : c.D.I) : c.sC (c.D.τ j (c.D.a : c.D.O)) + conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.D.t₀ := by
  rw [conj_tau, ← map_add, ← map_add, c.D.a_tr]; simp
theorem embedding_mul_conj_eq_norm₂ (c : UnitarySimilitudeSetting F) (j : c.D.I) : c.sC (c.D.τ j (c.D.a : c.D.O)) * conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.D.m₀ := by
  rw [conj_tau, ← map_mul, ← map_mul, c.D.a_mul_star]; simp
theorem tau_im (c : UnitarySimilitudeSetting F) (j : c.D.I) : (c.sC (c.D.τ j (c.D.a : c.D.O))).im ≠ 0 := by
  intro h
  have hc : conj (c.sC (c.D.τ j (c.D.a : c.D.O))) = c.sC (c.D.τ j (c.D.a : c.D.O)) := Complex.conj_eq_iff_im.2 h
  have h1 := tau_tr c j
  have h2 := embedding_mul_conj_eq_norm₂ c j
  rw [hc] at h1 h2
  have h3 : ((c.D.t₀ ^ 2 : ℤ) : ℂ) = ((4 * c.D.m₀ : ℤ) : ℂ) := by
    push_cast; rw [← h1, ← h2]; ring
  have h4 : c.D.t₀ ^ 2 = 4 * c.D.m₀ := by exact_mod_cast h3
  have h5 : Even (c.D.t₀ ^ 2) := ⟨2 * c.D.m₀, by rw [h4]; ring⟩
  exact (Int.not_even_iff_odd.2 c.D.odd) (Int.even_pow'  two_ne_zero |>.1 h5)
theorem ex_j (c : UnitarySimilitudeSetting F) : ∃ j, 0 < (c.sC (c.D.τ j (c.D.a : c.D.O))).im := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  obtain ⟨j, -⟩ : ∃ j, c.emb j = φ := c.emb.surjective φ
  rcases lt_or_gt_of_ne (tau_im c j) with h | h
  · refine ⟨c.D.cI j, ?_⟩
    rw [c.D.τ_c, ← conj_tau, Complex.conj_im]; linarith
  · exact ⟨j, h⟩
end MiddleDegreeVanishing.CMPointFrame
open NumberField Matrix in
theorem MiddleDegreeVanishing.cmPt (hs : MiddleDegreeVanishing.UniformisationSurjective₄) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : MiddleDegreeVanishing.ExistsCMPoint := by
  intro F _ _ _ c _ _
  obtain ⟨j, hj⟩ := MiddleDegreeVanishing.CMPointFrame.ex_j c
  have h1 := MiddleDegreeVanishing.CMPointFrame.tau_tr c j
  have h2 := MiddleDegreeVanishing.CMPointFrame.embedding_mul_conj_eq_norm₂ c j
  set α := c.sC (c.D.τ j (c.D.a : c.D.O)) with hα
  obtain ⟨Z, B, hZ, hB⟩ := MiddleDegreeVanishing.CMPointFrame.key c c.D.t₀ c.D.m₀ α h1 h2 hj
  obtain ⟨p, Γ, e, jR, hU, hJ, hmem, hsur, -⟩ := hs F c Z 1 hZ
  have hn : ∀ z ∈ Γ, ∃ n : ℕ, 0 < n ∧ n • (α • z) ∈ Γ := fun z hz => by
    obtain ⟨y, rfl⟩ := hsur z hz
    rw [← MiddleDegreeVanishing.CMPointFrame.scal jR hJ hB y]
    obtain ⟨n, hn, h⟩ := c.D.tors (c.eV.symm (((1 : MiddleDegreeVanishing.GUa F)⁻¹ : MiddleDegreeVanishing.GUa F).1.val *ᵥ MiddleDegreeVanishing.rationalToAdelicVector₂ (B *ᵥ y)))
    refine ⟨n, hn, ?_⟩
    have e1 : MiddleDegreeVanishing.archimedeanEmbeddingVector₂ (n • (B *ᵥ y)) = n • MiddleDegreeVanishing.archimedeanEmbeddingVector₂ (B *ᵥ y) := by
      ext w i; simp [MiddleDegreeVanishing.archimedeanEmbeddingVector₂]
    have e2 : MiddleDegreeVanishing.rationalToAdelicVector₂ (n • (B *ᵥ y)) = n • MiddleDegreeVanishing.rationalToAdelicVector₂ (B *ᵥ y) := by
      ext i : 1; simp [MiddleDegreeVanishing.rationalToAdelicVector₂]
    rw [← map_nsmul, ← e1, hmem, e2, mulVec_smul, map_nsmul]
    exact h
  obtain ⟨m, hm, hT⟩ := MiddleDegreeVanishing.CMPointFrame.lat_mul hU.lat hn
  obtain ⟨φ, hφ⟩ := _root_.UnitaryShimuraModels.Un.ex_hom hU hU (((m : ℂ) * α) • LinearMap.id) hT
  refine ⟨p, φ, j, m, hm, ?_, ?_⟩
  · refine MiddleDegreeVanishing.CMPointFrame.ind_rel hU hφ _ _ ?_
    have : α * α - c.D.t₀ * α + c.D.m₀ = 0 := by rw [← h1, ← h2]; ring
    push_cast
    linear_combination (m : ℂ) ^ 2 * this
  · obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ p.X
    obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e hU
    obtain ⟨D, hD, -⟩ := _root_.UnitaryShimuraModels.lieD_holds ℂ _ _ p.X p.X d d φ
    have e1 := _root_.UnitaryShimuraModels.Un.Ind.uniq (_root_.UnitaryShimuraModels.Un.ind_of hU hU un0 l l hD) hφ
    refine ⟨d, D, hD, LinearMap.ext fun v => ℓ.injective ?_⟩
    simpa using LinearMap.congr_fun e1 (ℓ v)
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace ModularityOverCMFields
namespace DomainPointsClopen
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem dom_pre : PreconnectedSpace (MiddleDegreeVanishing.HermitianSymmetricDomain F) := by
  obtain ⟨h⟩ := MiddleDegreeVanishing.NegativeRealPartHermitian.dom_cell F
  refine ⟨?_⟩
  have e := (isPreconnected_univ (α := Fin (2 * (2 * Module.finrank ℚ F)) → ℝ)).image h.symm h.symm.continuous.continuousOn
  rwa [Set.image_univ, h.symm.surjective.range_eq] at e

theorem pts_open {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ Sp ℂ} {U : Set X} (hU : IsOpen U) :
    IsOpen {x : UniformisedCohomology.Pts f | x.pt ∈ U} := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨U, hU⟩, 1, Set.univ, isOpen_univ, ?_⟩
  ext x
  constructor
  · intro hx
    have h : ⊤ ≤ x.1 ⁻¹ᵁ (⟨U, hU⟩ : X.Opens) := by
      intro a _
      have : a = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      subst this
      exact hx
    exact ⟨_, trivial, h, rfl⟩
  · rintro ⟨c, -, h, -⟩
    exact h (show IsLocalRing.closedPoint ℂ ∈ (⊤ : (Sp ℂ).Opens) from trivial)

theorem exists_pt {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ Sp ℂ) [LocallyOfFiniteType f] {U : Set X} (hU : IsOpen U)
    (hn : U.Nonempty) : ∃ y : UniformisedCohomology.Pts f, y.pt ∈ U := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨c, hc1, hc2⟩ := nonempty_inter_closedPoints hn hU.isLocallyClosed
  let y : UniformisedCohomology.Pts f := ⟨pointOfClosedPoint f c hc2, pointOfClosedPoint_comp f c hc2⟩
  have hy : y.1 (IsLocalRing.closedPoint ℂ) = c := pointOfClosedPoint_apply f c hc2 _
  refine ⟨y, ?_⟩
  show y.1 (IsLocalRing.closedPoint ℂ) ∈ U
  rw [hy]; exact hc1

theorem pts_clopen {X : EtaleCohomologyTheory.SmallScheme₂} {f : X ⟶ Sp ℂ} {U : Set X} (hU : IsClopen U) :
    IsClopen {x : UniformisedCohomology.Pts f | x.pt ∈ U} :=
  ⟨by
    have e := pts_open (f := f) hU.isClosed.isOpen_compl
    rw [← isOpen_compl_iff]; exact e, pts_open hU.isOpen⟩

theorem frame_one {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : ∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧
    UniformisedCompactification.standardFrame₂ (UniformisedCompactification.HolomorphicFrames.stdCoord Z) = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (1 : Matrix UniformisedCompactification.RankFourIndex UniformisedCompactification.RankFourIndex F) Z) h := by
  obtain ⟨e, -, hd⟩ := UniformisedCompactification.HolomorphicFrames.splitFrame hZ
  have hw : ∀ w, IsUnit (UniformisedCompactification.HolomorphicFrames.lowBlock Z w).det := fun w =>
    isUnit_iff_ne_zero.2 ((Finset.prod_ne_zero_iff.1 hd) w (Finset.mem_univ _))
  refine ⟨fun w => (UniformisedCompactification.HolomorphicFrames.lowBlock Z w)⁻¹, Finset.prod_ne_zero_iff.2 fun w _ => ?_, funext fun w => ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact ((hw w).ringInverse).ne_zero
  · have e' : Z w = UniformisedCompactification.standardFrame₂ (UniformisedCompactification.HolomorphicFrames.stdCoord Z) w * UniformisedCompactification.HolomorphicFrames.lowBlock Z w := congrFun e w
    simp only [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    conv_rhs => rw [e']
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hw w), Matrix.mul_one]
end DomainPointsClopen
end ModularityOverCMFields
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
open ModularityOverCMFields.DomainPointsClopen in
theorem orb (vbu : HermitianDomainQuotientInputs) (uiff : UnIff) (uex : UniformisationExists₃) : Orb := by
  intro F _ _ _ c i S p U hunr hU hne
  obtain ⟨_, _, u, hu, -, -, -, hpt⟩ := vbu F c i S hunr
  obtain ⟨Z₀, x₀, hZ₀, hun⟩ := uex F c p hunr
  haveI := S.cl
  haveI := UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj S.π S.qp
  haveI : LocallyOfFiniteType S.f := by show LocallyOfFiniteType (S.c ≫ S.π); infer_instance
  obtain ⟨y, hy⟩ := exists_pt S.f hU.isOpen hne
  obtain ⟨ζ₁, s, rfl⟩ := hu.srj y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
  have hc : Continuous fun ζ => u ζ (x : GUa F ⧸ Kof c i) := (hu.loc _).continuous
  have hA : IsClopen ((fun ζ => u ζ (x : GUa F ⧸ Kof c i)) ⁻¹' {y : UniformisedCohomology.Pts S.f | y.pt ∈ U}) :=
    (pts_clopen hU).preimage hc
  haveI := dom_pre (F := F)
  have huniv := hA.eq_univ ⟨ζ₁, hy⟩
  obtain ⟨-, hD, -⟩ := UniformisedCompactification.HolomorphicFrames.splitFrame hZ₀
  obtain ⟨h, hh, hf⟩ := frame_one hZ₀
  let ζ₀ : HermitianSymmetricDomain F := ⟨UniformisedCompactification.HolomorphicFrames.stdCoord Z₀, hD⟩
  obtain ⟨hs, p', o, hlv, hun', hc'⟩ := hpt ζ₀ x
  refine ⟨c.eG.symm (x₀⁻¹ * x), p', o, (u ζ₀ x).1, ?_, hlv, hs, hc', ?_⟩
  · refine (uiff F c p p' Z₀ (UniformisedCompactification.standardFrame₂ ζ₀.1) x₀ x _ hZ₀ (NegativeFrameRationalAction.neg_std ζ₀) hun hun').2
      ⟨1, one_mem _, ⟨h, hh, hf⟩, ?_⟩
    simp [rationalToAdelicGL₆]
  · have e : ζ₀ ∈ (fun ζ => u ζ (x : GUa F ⧸ Kof c i)) ⁻¹' {y : UniformisedCohomology.Pts S.f | y.pt ∈ U} := huniv ▸ Set.mem_univ _
    exact e
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry PerfectRingCohomology PerfectRingCohomology.T UniformisedCohomology.EvaluationPointContinuity UniformisedCohomology.ComplexPointsHausdorff
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing.ComplexFramePoints
set_option backward.isDefEq.respectTransparency false
variable {C : EtaleCohomologyTheory.SmallScheme₂} {f₀ : C ⟶ Sp ℂ} {W : C.Opens}
def fS (f₀ : C ⟶ Sp ℂ) (hW : IsAffineOpen W) : Sp (Sec f₀ W) ⟶ C := hW.fromSpec
instance (hW : IsAffineOpen W) : IsOpenImmersion (fS f₀ hW) := inferInstanceAs (IsOpenImmersion hW.fromSpec)
theorem fS_over (hW : IsAffineOpen W) : fS f₀ hW ≫ f₀ = specMapOfRingHom₂ (algebraMap ℂ (Sec f₀ W)) := from_alg hW
theorem specMap_algHom_comp_algebraMap₃ {T : Type} [CommRing T] [Algebra ℂ T] (σ : T →ₐ[ℂ] ℂ) :
    specMapOfRingHom₂ σ.toRingHom ≫ specMapOfRingHom₂ (algebraMap ℂ T) = 𝟙 _ := by
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact σ.commutes a
def ptOf (hW : IsAffineOpen W) (σ : Sec f₀ W →ₐ[ℂ] ℂ) : UniformisedCohomology.Pts f₀ :=
  ⟨specMapOfRingHom₂ σ.toRingHom ≫ fS f₀ hW, by rw [Category.assoc, fS_over, specMap_algHom_comp_algebraMap₃]⟩
def evA (y : UniformisedCohomology.Pts f₀) (h : ⊤ ≤ y.1 ⁻¹ᵁ W) : Sec f₀ W →ₐ[ℂ] ℂ :=
  { evalAt y.1 W h with commutes' := fun c => evalAt_constR y W h c }
theorem pointOf_evalAlgHom (hW : IsAffineOpen W) (y : UniformisedCohomology.Pts f₀) (h : ⊤ ≤ y.1 ⁻¹ᵁ W) : ptOf hW (evA y h) = y :=
  Subtype.ext (factor y.1 hW h)
theorem ptOf_inj (hW : IsAffineOpen W) {σ σ' : Sec f₀ W →ₐ[ℂ] ℂ} (h : ptOf hW σ = ptOf hW σ') : σ = σ' := by
  have h1 : specMapOfRingHom₂ σ.toRingHom ≫ fS f₀ hW = specMapOfRingHom₂ σ'.toRingHom ≫ fS f₀ hW := congrArg Subtype.val h
  rw [cancel_mono] at h1
  have h2 := Spec.map_injective h1
  ext a
  exact congr($h2 a)
theorem ptOf_top (hW : IsAffineOpen W) (σ : Sec f₀ W →ₐ[ℂ] ℂ) : ⊤ ≤ (ptOf hW σ).1 ⁻¹ᵁ W := by
  refine top_le_of_mem _ _ ?_
  show (fS f₀ hW) _ ∈ W
  rw [← SetLike.mem_coe, ← hW.range_fromSpec]
  exact ⟨_, rfl⟩
theorem evalAlgHom_pointOf (hW : IsAffineOpen W) (σ : Sec f₀ W →ₐ[ℂ] ℂ) (h : ⊤ ≤ (ptOf hW σ).1 ⁻¹ᵁ W) :
    evA (ptOf hW σ) h = σ :=
  ptOf_inj hW (pointOf_evalAlgHom hW _ h)
theorem cont_ptOf (hW : IsAffineOpen W) {Y : Type} [TopologicalSpace Y] (y : Y → Sec f₀ W →ₐ[ℂ] ℂ)
    (hy : ∀ a, Continuous fun t => y t a) : Continuous fun t => ptOf hW (y t) := by
  let ψ : Sec f₀ W →+* C(Y, ℂ) :=
    { toFun := fun a => ⟨fun t => y t a, hy a⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have ho : (specMapOfRingHom₂ ψ ≫ fS f₀ hW) ≫ f₀ = UniformisedCohomology.specStructureMap Y := by
    rw [Category.assoc, fS_over]
    unfold specMapOfRingHom₂ UniformisedCohomology.specStructureMap specMapOfRingHom₂
    rw [← Spec.map_comp]
    congr 1
    ext c t
    exact (y t).commutes c
  have he : (fun t => ptOf hW (y t)) = UniformisedCohomology.Pts.map (specMapOfRingHom₂ ψ ≫ fS f₀ hW) ho ∘ evalComplexPoint := by
    funext t
    refine Subtype.ext ?_
    show specMapOfRingHom₂ (y t).toRingHom ≫ fS f₀ hW = UniformisedCohomology.evalPoint t ≫ specMapOfRingHom₂ ψ ≫ fS f₀ hW
    rw [← Category.assoc]
    congr 1
    unfold UniformisedCohomology.evalPoint specMapOfRingHom₂
    rw [← Spec.map_comp]
    rfl
  rw [he]
  exact (UniformisedCohomology.ComplexPointValues.cont_map _ ho).comp cont_evalComplexPoint
variable {e : ℕ} {D : Type} [TopologicalSpace D]
theorem ptOf_chart_cont (hW : IsAffineOpen W) {σ₀ : Sec f₀ W →ₐ[ℂ] ℂ} (ch : _root_.UnitaryShimuraModels.Chart (Sec f₀ W) e σ₀) :
    ContinuousOn (fun z => ptOf hW (ch.σ z)) (Metric.ball 0 ch.r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact cont_ptOf hW (fun z : Metric.ball (0 : Fin e → ℂ) ch.r => ch.σ z) fun a =>
    continuousOn_iff_continuous_domRestrict.1 (ch.hol a).continuousOn
def reC (e : ℕ) : (Fin e → ℂ) ≃ₜ (Fin (2 * e) → ℝ) :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm])).toHomeomorph
theorem open_image (hm : D ≃ₜ (Fin (2 * e) → ℝ)) {ρ₀ : (Fin e → ℂ) → D} {B : Set (Fin e → ℂ)} (hB : IsOpen B)
    (hc : ContinuousOn ρ₀ B) (hi : Set.InjOn ρ₀ B) : IsOpen (ρ₀ '' B) := by
  have h := UniformisedCohomology.invDom (2 * e) (reC e '' B) (fun v => hm (ρ₀ ((reC e).symm v))) ((reC e).isOpenMap _ hB)
    (hm.continuous.comp_continuousOn (hc.comp (reC e).symm.continuous.continuousOn (by
      rintro _ ⟨z, hz, rfl⟩
      simpa using hz))) (by
      rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
      have h' : ρ₀ z = ρ₀ z' := hm.injective (by simpa using h)
      rw [hi hz hz' h'])
  have e2 : (fun v => hm (ρ₀ ((reC e).symm v))) '' (reC e '' B) = hm '' (ρ₀ '' B) := by
    ext q
    simp [Set.mem_image]
  rw [e2] at h
  exact (hm.isOpen_image).1 h
theorem chart_inv (hW : IsAffineOpen W) {σ₀ : Sec f₀ W →ₐ[ℂ] ℂ} (ch : _root_.UnitaryShimuraModels.Chart (Sec f₀ W) e σ₀)
    (hm : D ≃ₜ (Fin (2 * e) → ℝ)) {ρ₀ : (Fin e → ℂ) → D} (hc : ContinuousOn ρ₀ (Metric.ball 0 ch.r))
    (hi : Set.InjOn ρ₀ (Metric.ball 0 ch.r)) :
    ∃ (N : Set (UniformisedCohomology.Pts f₀)) (ρ : UniformisedCohomology.Pts f₀ → D), IsOpen N ∧ ptOf hW σ₀ ∈ N ∧ ρ (ptOf hW σ₀) = ρ₀ 0 ∧ ContinuousOn ρ N ∧
      (∀ y ∈ N, ∃ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, y = ptOf hW (ch.σ z) ∧ ρ y = ρ₀ z) ∧
      ∀ O, IsOpen O → O ⊆ N → IsOpen (ρ '' O) := by
  classical
  obtain ⟨Sf, ε, hε, hS⟩ := ch.nhd ch.r ch.pos
  obtain ⟨t, ht⟩ := ch.crd
  have h0 : (0 : Fin e → ℂ) ∈ Metric.ball (0 : Fin e → ℂ) ch.r := Metric.mem_ball_self ch.pos
  let N₀ : Set (PtsOn f₀ W) := {y | ∀ a ∈ Sf, ‖evalAt y.1.1 W y.2 a - σ₀ a‖ < ε}
  have hN₀ : IsOpen N₀ := by
    have : N₀ = ⋂ a ∈ Sf, {y : PtsOn f₀ W | ‖evalAt y.1.1 W y.2 a - σ₀ a‖ < ε} := by
      ext y
      simp [N₀]
    rw [this]
    refine isOpen_biInter_finset fun a _ => ?_
    exact isOpen_lt (((continuous_evalAt₂ f₀ W a).sub continuous_const).norm) continuous_const
  let N : Set (UniformisedCohomology.Pts f₀) := Subtype.val '' N₀
  have hN : IsOpen N := (open_dom f₀ W).isOpenMap_subtype_val _ hN₀
  let κ : UniformisedCohomology.Pts f₀ → Fin e → ℂ := fun y => if h : ⊤ ≤ y.1 ⁻¹ᵁ W then fun i => evalAt y.1 W h (t i) - σ₀ (t i) else 0
  have hκ : ∀ y ∈ N, ∃ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, y = ptOf hW (ch.σ z) ∧ κ y = z := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, e1⟩ := hS (evA y.1 y.2) fun a ha => hy a ha
    have hz' : z ∈ Metric.ball (0 : Fin e → ℂ) ch.r := by simpa using hz
    refine ⟨z, hz', by rw [e1, pointOf_evalAlgHom], ?_⟩
    funext i
    simp only [κ, dif_pos y.2]
    have := ht z hz' i
    rw [e1] at this
    show evA y.1 y.2 (t i) - σ₀ (t i) = z i
    rw [this]
    ring
  have hκc : ContinuousOn κ N := by
    have hc' : Continuous (κ ∘ (Subtype.val : PtsOn f₀ W → UniformisedCohomology.Pts f₀)) := by
      have : κ ∘ (Subtype.val : PtsOn f₀ W → UniformisedCohomology.Pts f₀) = fun y i => evalAt y.1.1 W y.2 (t i) - σ₀ (t i) := by
        funext y
        simp only [κ, Function.comp, dif_pos y.2]
      rw [this]
      exact continuous_pi fun i => (continuous_evalAt₂ f₀ W (t i)).sub continuous_const
    rintro _ ⟨y, -, rfl⟩
    exact (((open_dom f₀ W).isOpenEmbedding_subtypeVal.continuousAt_iff).1 hc'.continuousAt).continuousWithinAt
  have h0N : ptOf hW σ₀ ∈ N := ⟨⟨_, ptOf_top hW σ₀⟩, fun a _ => by
    have := evalAlgHom_pointOf hW σ₀ (ptOf_top hW σ₀)
    show ‖evA (ptOf hW σ₀) (ptOf_top hW σ₀) a - σ₀ a‖ < ε
    rw [this]
    simpa using hε, rfl⟩
  have hmaps : Set.MapsTo κ N (Metric.ball 0 ch.r) := fun y hy => by
    obtain ⟨z, hz, -, e1⟩ := hκ y hy
    rwa [e1]
  refine ⟨N, fun y => ρ₀ (κ y), hN, h0N, ?_, hc.comp hκc hmaps, fun y hy => ?_, fun O hO hON => ?_⟩
  · obtain ⟨z, hz, e1, e2⟩ := hκ _ h0N
    have h1 : σ₀ = ch.σ z := ptOf_inj hW e1
    have h2 : z = 0 := ch.inj hz h0 (by rw [← h1, ch.ctr])
    show ρ₀ (κ _) = _
    rw [e2, h2]
  · obtain ⟨z, hz, e1, e2⟩ := hκ y hy
    exact ⟨z, hz, e1, by simp only [e2]⟩
  · let B : Set (Fin e → ℂ) := Metric.ball 0 ch.r ∩ (fun z => ptOf hW (ch.σ z)) ⁻¹' O
    have hB : IsOpen B := (ptOf_chart_cont hW ch).isOpen_inter_preimage Metric.isOpen_ball hO
    have : (fun y => ρ₀ (κ y)) '' O = ρ₀ '' B := by
      ext d
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, e1, e2⟩ := hκ y (hON hy)
        exact ⟨z, ⟨hz, by rw [Set.mem_preimage, ← e1]; exact hy⟩, by simp only [e2]⟩
      · rintro ⟨z, ⟨hz, hy⟩, rfl⟩
        obtain ⟨z', hz', e1, e2⟩ := hκ _ (hON hy)
        have : z = z' := ch.inj hz hz' (ptOf_inj hW e1)
        exact ⟨_, hy, by
          show ρ₀ (κ ((fun z => ptOf hW (ch.σ z)) z)) = ρ₀ z
          rw [e2, this]⟩
    rw [this]
    exact open_image hm hB (hc.mono Set.inter_subset_left) (hi.mono Set.inter_subset_left)
theorem smooth_chart (d : ℕ) [SmoothOfRelativeDimension d f₀] (x : C) :
    ∃ W : C.Opens, IsAffineOpen W ∧ x ∈ W ∧ Algebra.IsStandardSmoothOfRelativeDimension d ℂ (Sec f₀ W) := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := C) (x := x) (U := ⊤) trivial
  have h := locally_isStandardSmoothOfRelativeDimension_sections (f := f₀) (d := d) hU
  rw [RingHom.locally_iff_isLocalization RingHom.isStandardSmoothOfRelativeDimension_respectsIso] at h
  obtain ⟨s, hs, h⟩ := h
  have := (hU.iSup_basicOpen_eq_self_iff (s := (s : Set (Sec f₀ U)))).2 hs
  obtain ⟨c, hc⟩ := TopologicalSpace.Opens.mem_iSup.1 (this.ge hx)
  refine ⟨_, hU.basicOpen c.1, hc, ?_⟩
  let := (Sec.res f₀ (C.basicOpen_le (U := U) c.1)).toRingHom.toAlgebra
  have := loc_res (f := f₀) hU c.1 (C.basicOpen_le (U := U) c.1) rfl
  have h1 := h c.1 c.2 (Sec f₀ (C.basicOpen (U := U) c.1))
  have e1 : (algebraMap (Sec f₀ U) (Sec f₀ (C.basicOpen (U := U) c.1))).comp (algebraMap ℂ (Sec f₀ U)) =
      algebraMap ℂ (Sec f₀ (C.basicOpen (U := U) c.1)) := by
    ext a
    exact (Sec.res f₀ (C.basicOpen_le (U := U) c.1)).commutes a
  rw [e1] at h1
  unfold RingHom.IsStandardSmoothOfRelativeDimension at h1
  convert h1
end MiddleDegreeVanishing.ComplexFramePoints
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex PerfectRingCohomology MiddleDegreeVanishing.MatrixMoebiusCocycle
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open MiddleDegreeVanishing.HeckeCorrespondence
open MiddleDegreeVanishing.SG (Dat InfiniteLevelPoint₃ Rel IsImageAtLevel₃ Lev NaiveModuliObject₃ OvL Sh LevelStructureCalculus)
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace MiddleDegreeVanishing.ComplexFramePoints
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def zf (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.PlacewiseMatrixTwo F := fun pl => (Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹
theorem det_ne_zero_and_posDef_of_isNeg₂ {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (pl) : (Z pl).toRows₂.det ≠ 0 ∧
    (-((Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹ + ((Z pl).toRows₁ * ((Z pl).toRows₂)⁻¹)ᴴ)).PosDef :=
  neg_rows _ _ (by
    rw [← form_rows]
    have : Z pl = stackedBlocks (Z pl).toRows₁ (Z pl).toRows₂ := (fromRows_toRows _).symm
    rw [← this]
    exact hZ pl)
theorem inDom_frameCoordinate {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : UniformisedCompactification.InDom (zf Z) := fun pl => (det_ne_zero_and_posDef_of_isNeg₂ hZ pl).2
theorem exists_stdFrame_frameCoordinate_eq₂ {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) : ∃ h : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd h ≠ 0 ∧
    UniformisedCompactification.standardFrame₂ (zf Z) = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z) h := by
  have hZw : ∀ w, Z w = stackedBlocks (Z w).toRows₁ (Z w).toRows₂ := fun w => (fromRows_toRows _).symm
  refine ⟨fun w => ((Z w).toRows₂)⁻¹,
    Finset.prod_ne_zero_iff.2 fun w _ => (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (det_ne_zero_and_posDef_of_isNeg₂ hZ w).1)).ne_zero, ?_⟩
  funext w
  show stackedBlocks _ 1 = (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val.map w.embedding * Z w * _
  rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hZw w, rows_mul]
  show stackedBlocks ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) 1 = stackedBlocks ((Z w).toRows₁ * ((Z w).toRows₂)⁻¹) ((Z w).toRows₂ * ((Z w).toRows₂)⁻¹)
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero_and_posDef_of_isNeg₂ hZ w).1)]
theorem frameCoordinate_changeFrame_stdFrame₂ (ζ : UniformisedCompactification.PlacewiseMatrixTwo F) {h : UniformisedCompactification.PlacewiseMatrixTwo F} (hd : UniformisedCompactification.detProd h ≠ 0) : zf (UniformisedCompactification.changeFrame₃ (UniformisedCompactification.standardFrame₂ ζ) h) = ζ := by
  funext w
  have hw : (h w).det ≠ 0 := (Finset.prod_ne_zero_iff.1 hd) w (Finset.mem_univ _)
  show ((stackedBlocks (ζ w) 1) * h w).toRows₁ * (((stackedBlocks (ζ w) 1) * h w).toRows₂)⁻¹ = _
  rw [rows_mul, Matrix.one_mul]
  show (ζ w * h w) * (h w)⁻¹ = _
  rw [Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw), Matrix.mul_one]
theorem continuous_frameCoordinate₂ {Y : Type} [TopologicalSpace Y] {w : Y → UniformisedCompactification.Frame₃ F} (hw : Continuous w)
    (hd : ∀ y pl, (w y pl).toRows₂.det ≠ 0) : Continuous fun y => zf (w y) := by
  refine continuous_pi fun pl => ?_
  have h0 : Continuous fun y => w y pl := (continuous_apply pl).comp hw
  have h1 : Continuous fun y => (w y pl).toRows₁ := continuous_matrix fun i j => h0.matrix_elem _ _
  have h2 : Continuous fun y => (w y pl).toRows₂ := continuous_matrix fun i j => h0.matrix_elem _ _
  have h3 : Continuous fun y => ((w y pl).toRows₂)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (h2.matrix_det.inv₀ fun y => hd y pl).smul h2.matrix_adjugate
  exact h1.matrix_mul h3
theorem rho_ex {Y D : Type} [TopologicalSpace Y] [TopologicalSpace D] {B : Set Y} (eD : D ≃ₜ HermitianSymmetricDomain F) (ζ₀ : D)
    {w : Y → UniformisedCompactification.Frame₃ F} (wc : ContinuousOn w B) (nw : ∀ z ∈ B, UniformisedCompactification.IsNeg (w z)) :
    ∃ ρ₀ : Y → D, ContinuousOn ρ₀ B ∧ ∀ z (hz : z ∈ B), eD (ρ₀ z) = ⟨zf (w z), inDom_frameCoordinate (nw z hz)⟩ := by
  classical
  let ρ₀ : Y → D := fun z => if h : UniformisedCompactification.InDom (zf (w z)) then eD.symm ⟨_, h⟩ else ζ₀
  refine ⟨ρ₀, continuousOn_iff_continuous_domRestrict.2 ?_, fun z hz => ?_⟩
  · have e1 : (fun z : B => ρ₀ z.1) = fun z : B => eD.symm (Subtype.mk (zf (w z.1)) (inDom_frameCoordinate (nw z.1 z.2))) := by
      funext z
      simp only [ρ₀, dif_pos (inDom_frameCoordinate (nw z.1 z.2))]
    refine (congrArg Continuous e1).mpr ?_
    have hwr : Continuous fun z : B => w z.1 := continuousOn_iff_continuous_domRestrict.1 wc
    exact eD.symm.continuous.comp (Continuous.subtype_mk (continuous_frameCoordinate₂ hwr fun y pl => (det_ne_zero_and_posDef_of_isNeg₂ (nw y.1 y.2) pl).1) _)
  · simp only [ρ₀, dif_pos (inDom_frameCoordinate (nw z hz)), Homeomorph.apply_symm_apply]
variable {b : ValuationRingModel F} {w : b.c.D.I} {j : ℕ} {J : HeckeCorrespondenceScheme₂ b.cx w j} {Δ : b.c.D.G} {Θ : Set b.c.D.G}
theorem U_chg (G : ComplexBaseChange b J) (ui : UnIff) (us : UniformisationSurjective₄) (P : DoubleCosetPointProperties J Δ Θ) {Z x z} (nZ : UniformisedCompactification.IsNeg Z) (h : IsCorrespondencePointOfPair₂ G Δ Z x z) :
    IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (zf Z)) x z := by
  obtain ⟨p, p', hp, -, hz⟩ := h
  obtain ⟨hh, hd, e⟩ := exists_stdFrame_frameCoordinate_eq₂ nZ
  refine ComplexBaseChange.U_of ui us P hz hp nZ (NegativeFrameRationalAction.neg_std ⟨_, inDom_frameCoordinate nZ⟩) (a := 1) ⟨1, (GUq F).one_mem, ⟨hh, hd, e⟩, ?_⟩ b.i.K.one_mem
    (by simp [b.i.K.one_mem])
  simp [rationalToAdelicGL₆]
section fam
variable (G : ComplexBaseChange b J) (ob : ObjAt) {W : G.C.Opens} (hW : IsAffineOpen W)
abbrev sT (b : ValuationRingModel F) (T : Type) [CommRing T] [Algebra ℂ T] : b.O₀ →+* T := (algebraMap ℂ T).comp b.s
theorem sT_comp {T : Type} [CommRing T] [Algebra ℂ T] (σ : T →ₐ[ℂ] ℂ) : σ.toRingHom.comp (sT b T) = b.s := by
  ext a
  exact σ.commutes _
abbrev zT : Sp (Sec (G.c₁ ≫ G.fe) W) ⟶ J.C := fS _ hW ≫ G.bC
theorem over_zT₂ : zT G hW ≫ J.c₂ ≫ b.S.f = specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) := by
  have e1 : fS (G.c₁ ≫ G.fe) hW ≫ G.c₁ ≫ G.fe = specMapOfRingHom₂ (algebraMap ℂ (Sec (G.c₁ ≫ G.fe) W)) := fS_over hW
  have e2 : specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) = specMapOfRingHom₂ (algebraMap ℂ (Sec (G.c₁ ≫ G.fe) W)) ≫ specMapOfRingHom₂ b.s := by
    unfold specMapOfRingHom₂
    rw [← Spec.map_comp]
    rfl
  have e3 : G.bC ≫ J.c₂ ≫ b.S.f = G.c₂ ≫ G.fe ≫ specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, G.pbC.w, Category.assoc, G.pb.w]
  have e4 : G.c₂ ≫ G.fe ≫ specMapOfRingHom₂ b.s = G.c₁ ≫ G.fe ≫ specMapOfRingHom₂ b.s := by
    rw [← Category.assoc, G.hov, Category.assoc]
  rw [Category.assoc, e3, e4, e2, ← e1]
  simp only [Category.assoc]
theorem over_zT₁ : zT G hW ≫ J.c₁ ≫ b.S.f = specMapOfRingHom₂ (sT b (Sec (G.c₁ ≫ G.fe) W)) := by
  rw [J.ov]
  exact over_zT₂ G hW
variable {G ob hW}
include ob
theorem fib {u u' : NaiveModuliObject₃ b.i (Sec (G.c₁ ≫ G.fe) W)} {φ : _root_.UnitaryShimuraModels.AbS.Hom u.X u'.X}
    (hu : b.cx.At (sT b _) (zT G hW ≫ J.c₂) u) (hu' : b.cx.At (sT b _) (zT G hW ≫ J.c₁) u')
    (R : J.Rep (sT b _) (zT G hW) u u' φ) [IsNoetherianRing (Sec (G.c₁ ≫ G.fe) W)] (σ : Sec (G.c₁ ≫ G.fe) W →ₐ[ℂ] ℂ)
    {v v' : NaiveModuliObject₃ b.i ℂ} (hv : b.cx.At b.s ((specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) ≫ J.c₂) v)
    (hv' : b.cx.At b.s ((specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) ≫ J.c₁) v') :
    ∃ (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φ' : _root_.UnitaryShimuraModels.AbS.Hom v.X v'.X), IsBaseChangeUpToBundles σ.toRingHom u v g ∧
      IsBaseChangeUpToBundles σ.toRingHom u' v' g' ∧ _root_.UnitaryShimuraModels.AbS.Hom.m φ' ≫ g' = g ≫ _root_.UnitaryShimuraModels.AbS.Hom.m φ ∧
      J.Rep b.s (specMapOfRingHom₂ σ.toRingHom ≫ zT G hW) v v' φ' := by
  have hc := sT_comp (b := b) σ
  obtain ⟨g, h1⟩ := ((ob b.cx).2.2.1 _ ℂ (sT b _) σ.toRingHom _ u v hu).1 (by
    rw [hc, ← Category.assoc]
    exact hv)
  obtain ⟨g', h2⟩ := ((ob b.cx).2.2.1 _ ℂ (sT b _) σ.toRingHom _ u' v' hu').1 (by
    rw [hc, ← Category.assoc]
    exact hv')
  obtain ⟨B, hB⟩ := _root_.UnitaryShimuraModels.bcHom_holds _ ℂ σ.toRingHom _ _ u.X v.X g u'.X v'.X g' h1.1 h2.1
  have R' := J.bc σ.toRingHom v v' (B φ) g g' R h1 h2 (hB φ).1
  rw [hc] at R'
  exact ⟨g, g', B φ, h1, h2, (hB φ).1, R'⟩
omit ob
theorem specMap_algHom_comp_structureMap {T : Type} [CommRing T] [Algebra ℂ T] (σ : T →ₐ[ℂ] ℂ) : specMapOfRingHom₂ σ.toRingHom ≫ specMapOfRingHom₂ (sT b T) = specMapOfRingHom₂ b.s := by
  rw [← sT_comp (b := b) σ]
  unfold specMapOfRingHom₂
  rw [← Spec.map_comp]
  rfl
variable (G ob)
include ob
set_option maxHeartbeats 1600000 in
theorem loc_Q (ui : UnIff) (us : UniformisationSurjective₄) (uh : UniformisedHolomorphicIsogeny) (hU : UnitaryLift.Unr F) (P : DoubleCosetPointProperties J Δ Θ) {e : ℕ}
    [SmoothOfRelativeDimension e (G.c₁ ≫ G.fe)] {D : Type} [TopologicalSpace D] (hm : D ≃ₜ (Fin (2 * e) → ℝ))
    (eD : D ≃ₜ HermitianSymmetricDomain F) (ζ₀ : D) (x : GUa F) (z₀ : UniformisedCohomology.Pts (G.c₁ ≫ G.fe)) (h : IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD ζ₀).1) x z₀) :
    ∃ (N : Set (UniformisedCohomology.Pts (G.c₁ ≫ G.fe))) (ρ : UniformisedCohomology.Pts (G.c₁ ≫ G.fe) → D), IsOpen N ∧ z₀ ∈ N ∧ ρ z₀ = ζ₀ ∧ ContinuousOn ρ N ∧
      (∀ z ∈ N, IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD (ρ z)).1) x z) ∧ ∀ O, IsOpen O → O ⊆ N → IsOpen (ρ '' O) := by
  classical
  obtain ⟨W, hW, hx, hsm⟩ := smooth_chart (f₀ := G.c₁ ≫ G.fe) e z₀.pt
  have := hsm
  have hss : Algebra.IsStandardSmooth ℂ (Sec (G.c₁ ≫ G.fe) W) := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e
  have : Algebra.FinitePresentation ℂ (Sec (G.c₁ ≫ G.fe) W) := inferInstance
  have : Algebra.FiniteType ℂ (Sec (G.c₁ ≫ G.fe) W) := inferInstance
  have : IsNoetherianRing (Sec (G.c₁ ≫ G.fe) W) := Algebra.FiniteType.isNoetherianRing ℂ _
  have h0 : ⊤ ≤ z₀.1 ⁻¹ᵁ W := UniformisedCohomology.EvaluationPointContinuity.top_le_of_mem _ _ hx
  have hz₀ : ptOf hW (evA z₀ h0) = z₀ := pointOf_evalAlgHom hW z₀ h0
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ = evA z₀ h0 := ⟨_, rfl⟩
  rw [← hσ₀] at hz₀
  have e0 : z₀.1 = specMapOfRingHom₂ σ₀.toRingHom ≫ fS _ hW := (congrArg Subtype.val hz₀).symm
  obtain ⟨u, hu⟩ := (ob b.cx).1 _ (sT b _) (zT G hW ≫ J.c₂) (by rw [Category.assoc]; exact over_zT₂ G hW)
  obtain ⟨u', hu'⟩ := (ob b.cx).1 _ (sT b _) (zT G hW ≫ J.c₁) (by rw [Category.assoc]; exact over_zT₁ G hW)
  obtain ⟨φ, R⟩ := J.ex (sT b _) (zT G hW) u u' hu hu'
  obtain ⟨p, p', hp, hp', -, u₁, u₁', φ₁, att, R₁⟩ := h
  have ez₀ : z₀.1 ≫ G.bC = specMapOfRingHom₂ σ₀.toRingHom ≫ zT G hW := by rw [e0, Category.assoc]
  rw [ez₀] at R₁
  obtain ⟨g, g', ψ, h1, h2, sq, R₂⟩ := fib (ob := ob) hu hu' R σ₀ (J.at₂ R₁) (J.at₁ R₁)
  have eψ : φ₁ = ψ := (J.eq_iff R₁ R₂).1 rfl
  subst eψ
  obtain ⟨ch, w, wc, ⟨h₀, hd₀, hw0⟩, hw⟩ := uh F b.c b.i _ e σ₀ u u' φ b.L.l Δ _ x p p' u₁ u₁' g g' φ₁ hU b.L.prime.pos
    (NegativeFrameRationalAction.neg_std (eD ζ₀)) hp hp' h1 h2 sq ((markingAttached_cast_iff _ _ _ _ _ _ _ _).1 att)
  have key : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) ch.r, IsCorrespondencePointOfPair₂ G Δ (w z) x (ptOf hW (ch.σ z)) := by
    intro z hz
    have ez : (ptOf hW (ch.σ z)).1 ≫ G.bC = specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW := Category.assoc _ _ _
    obtain ⟨v, hv⟩ := (ob b.cx).1 ℂ b.s ((specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW) ≫ J.c₂) (by
      rw [Category.assoc, Category.assoc, over_zT₂, specMap_algHom_comp_structureMap])
    obtain ⟨v', hv'⟩ := (ob b.cx).1 ℂ b.s ((specMapOfRingHom₂ (ch.σ z).toRingHom ≫ zT G hW) ≫ J.c₁) (by
      rw [Category.assoc, Category.assoc, over_zT₁, specMap_algHom_comp_structureMap])
    obtain ⟨g₁, g₁', φ', k1, k2, sq', R'⟩ := fib (ob := ob) hu hu' R (ch.σ z) hv hv'
    obtain ⟨nw, hh⟩ := hw z hz
    obtain ⟨q, q', hq, hq', at'⟩ := hh v v' g₁ g₁' φ' k1 k2 sq'
    exact ⟨q, q', hq, hq', (markingRel_cast_iff _ _ _ _).2 ((ComplexBaseChange.rel_iff_pairRelation ui Δ nw nw hq hq').2 (ComplexBaseChange.pairRelation_mul x _ Δ)), v, v', φ',
      (markingAttached_cast_iff _ _ _ _ _ _ _ _).2 at', by rw [ez]; exact R'⟩
  have nw := fun z hz => (hw z hz).1
  obtain ⟨ρ₀, hc, hρ⟩ := rho_ex eD ζ₀ wc nw
  have hi : Set.InjOn ρ₀ (Metric.ball 0 ch.r) := by
    intro z hz z' hz' e1
    have e2 : zf (w z) = zf (w z') := by
      have := congrArg eD e1
      rw [hρ z hz, hρ z' hz'] at this
      exact congrArg Subtype.val this
    have U1 := U_chg G ui us P (nw z hz) (key z hz)
    have U2 := U_chg G ui us P (nw z' hz') (key z' hz')
    rw [e2] at U1
    have nS := NegativeFrameRationalAction.neg_std ⟨_, inDom_frameCoordinate (nw z' hz')⟩
    have := (ComplexBaseChange.eq_U ui P nS nS U1 U2).2 ⟨1, b.i.K.one_mem, ComplexBaseChange.pairRelation_self_one x _, by simp [b.i.K.one_mem]⟩
    exact ch.inj hz hz' (ptOf_inj hW this)
  obtain ⟨N, ρ, hN, hin, h00, hcont, hy, hop⟩ := chart_inv hW ch hm hc hi
  refine ⟨N, ρ, hN, hz₀ ▸ hin, ?_, hcont, fun y hyN => ?_, hop⟩
  · rw [← hz₀, h00]
    apply eD.injective
    rw [hρ 0 (Metric.mem_ball_self ch.pos)]
    refine Subtype.ext ?_
    show zf (w 0) = _
    rw [hw0]
    exact frameCoordinate_changeFrame_stdFrame₂ _ hd₀
  · obtain ⟨z, hz, e1, e2⟩ := hy y hyN
    rw [e2, hρ z hz]
    subst e1
    exact U_chg G ui us P (nw z hz) (key z hz)
end fam
end MiddleDegreeVanishing.ComplexFramePoints
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open CategoryTheory.Limits
noncomputable section
namespace MiddleDegreeVanishing.ComplexFramePoints
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {b : ValuationRingModel F} {w : b.c.D.I} {j : ℕ} {J : MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrespondenceScheme₂ b.cx w j}
theorem ComplexBaseChange.pb₁ (G : ComplexBaseChange b J) : IsPullback G.bC G.c₁ J.c₁ G.gX := by
  have w1 : ∀ s : PullbackCone J.c₁ G.gX, (s.fst ≫ J.c₂) ≫ b.S.f = (s.snd ≫ G.fe) ≫ specMapOfRingHom₂ b.s := fun s => by
    rw [Category.assoc, ← J.ov, ← Category.assoc, s.condition, Category.assoc, Category.assoc]
    have := G.pb.w
    rw [this]
  let y₂ : ∀ s : PullbackCone J.c₁ G.gX, s.pt ⟶ G.X := fun s => G.pb.lift _ _ (w1 s)
  have y1 : ∀ s, y₂ s ≫ G.gX = s.fst ≫ J.c₂ := fun s => G.pb.lift_fst _ _ _
  have y2 : ∀ s, y₂ s ≫ G.fe = s.snd ≫ G.fe := fun s => G.pb.lift_snd _ _ _
  let l : ∀ s : PullbackCone J.c₁ G.gX, s.pt ⟶ G.C := fun s => G.pbC.lift s.fst (y₂ s) (y1 s).symm
  have l1 : ∀ s, l s ≫ G.bC = s.fst := fun s => G.pbC.lift_fst _ _ _
  have l2 : ∀ s, l s ≫ G.c₂ = y₂ s := fun s => G.pbC.lift_snd _ _ _
  refine ⟨⟨G.q₁.symm⟩, ⟨PullbackCone.IsLimit.mk _ l l1 (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · refine G.pb.hom_ext ?_ ?_
    · rw [Category.assoc, G.q₁, ← Category.assoc, l1, s.condition]
    · rw [Category.assoc, ← G.hov, ← Category.assoc, l2, y2]
  · refine G.pbC.hom_ext (h1.trans (l1 s).symm) (G.pb.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← G.pbC.w, ← Category.assoc, h1, ← Category.assoc, l1]
    · rw [Category.assoc, G.hov, ← Category.assoc, h2, l2, y2]
end MiddleDegreeVanishing.ComplexFramePoints
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace MiddleDegreeVanishing
namespace ComplexFramePoints
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem mem_K {A B Gp : Type} [Group A] [Group B] [Group Gp] (e₁ : A ≃* Gp) (e₂ : B ≃* Gp) {K : Subgroup A} {L : Subgroup B}
    (h : K.map e₁.toMonoidHom = L.map e₂.toMonoidHom) {k : A} {a : B} (e : e₁ k = e₂ a) : k ∈ K ↔ a ∈ L := by
  constructor
  · intro hk
    have : e₁ k ∈ L.map e₂.toMonoidHom := h ▸ Subgroup.mem_map_of_mem _ hk
    obtain ⟨a', ha', e'⟩ := this
    rwa [← e₂.injective (e'.trans e)]
  · intro ha
    have : e₂ a ∈ K.map e₁.toMonoidHom := h ▸ Subgroup.mem_map_of_mem _ ha
    obtain ⟨k', hk', e'⟩ := this
    rwa [← e₁.injective (e'.trans e.symm)]
end ComplexFramePoints
open ComplexFramePoints in
theorem isCorrU (uh : UniformisedHolomorphicIsogeny) (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (ob : MiddleDegreeVanishing.HeckeCorrespondence.ObjAt) : IsHeckeCorrespondenceComplex := by
  intro F _ _ _ c g e𝒢 eΓ n t hn h3 ht V SX e eD L O₀ _ _ _ _ s₀ inj ok ov hn' ht' hm' S _ Xb fb proj jX _ jf s a w u lw j J
    δ C' bC c₁ c₂ hU hK hef hε hsinj hs ha hobj hV hmoeb hι hinc hj1 hj4 hδ hov pbC q₁ cp ce
  let b : ValuationRingModel F := ⟨c, principalLevelOfType₂ c.D n t h3 ht, L, O₀, s₀, inj, ok, ov, hn', ht', hm', S, Xb, fb, proj, jX, jf, s, hs, hsinj⟩
  let J' : MiddleDegreeVanishing.HeckeCorrespondence.HeckeCorrespondenceScheme₂ b.cx w j := J
  have pb : IsPullback (e.hom ≫ a) (V.j ≫ V.f) S.f (specMapOfRingHom₂ s) :=
    IsPullback.of_iso ha e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← hef]) (by simp) (by simp)
  let G : ComplexBaseChange b J' := ⟨V.X, C', V.j ≫ V.f, e.hom ≫ a, bC, c₁, c₂, pb, pbC, q₁, hov⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := cp b.cx w j J' F u lw ℂ b.s hj1 hj4 hsinj δ hδ
  have P : DoubleCosetPointProperties J' (lw.inc δ) (lw.inc '' UnitarySimilitudeShimura.HeckeDoubleCoset₂ u 4 j) :=
    ⟨⟨δ, hδ, rfl⟩, fun p p' hr => (k1 p p' hr).exists, k2, k3, fun z p h => by
      obtain ⟨δ', h1, p', h2⟩ := k4 z p h
      exact ⟨_, ⟨δ', h1, rfl⟩, p', h2⟩, by
      rintro _ ⟨δ', h1, rfl⟩
      exact k5 δ' h1⟩
  obtain ⟨f₂, e₂⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₂ hj1 hj4 hsinj pb (Or.inl pbC)
  obtain ⟨f₁, e₁⟩ := ce b.cx w j J' F u lw ℂ s V.X C' (e.hom ≫ a) (V.j ≫ V.f) bC c₁ hj1 hj4 hsinj pb (Or.inr G.pb₁)
  have lc := MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃
  have nS : ∀ ζ, UniformisedCompactification.IsNeg (UniformisedCompactification.standardFrame₂ (eD ζ).1) := fun ζ => NegativeFrameRationalAction.neg_std (eD ζ)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = lw.inc δ := ⟨_, rfl⟩
  rw [← hΔ] at P ⊢
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = e𝒢.symm (c.eG Δ) := ⟨_, rfl⟩
  rw [← hδ']
  have hδe : e𝒢 δ' = c.eG Δ := by rw [hδ', e𝒢.apply_symm_apply]
  have hKm : ∀ (k : g.𝒢) (a₀ : c.D.G), e𝒢 k = c.eG a₀ → (k ∈ g.K n ↔ a₀ ∈ (principalLevelOfType₂ c.D n t h3 ht).K) :=
    fun k a₀ h => mem_K e𝒢 c.eG hK h
  have hPt : ∀ ζ (x : g.𝒢), IsPointOfPair G (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) (V.u ζ (x : g.𝒢 ⧸ g.K n)).1 := fun ζ x => by
    obtain ⟨-, p, o, l, hu, hy⟩ := hV ζ x
    refine ⟨(V.u ζ x).2, p, o, l, hu, ?_⟩
    show (V.u ζ x).1 ≫ (e.hom ≫ a) ≫ S.c = _
    rw [Category.assoc e.hom, ← Category.assoc]
    exact hobj o _ hy
  have sm : SmoothOfRelativeDimension (2 * Module.finrank ℚ F) (c₁ ≫ V.j ≫ V.f) := by
    have : SmoothOfRelativeDimension (0 + 2 * Module.finrank ℚ F) (c₁ ≫ V.j ≫ V.f) := inferInstance
    rwa [zero_add] at this
  have heq : ∀ (ζ : V.D) (x : g.𝒢) (z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)) (ζ' : V.D) (x' : g.𝒢) (z' : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f)),
      IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) z → IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD ζ').1) (e𝒢 x') z' →
      (z = z' ↔ ∃ γ : g.Γ, γ • ζ = ζ' ∧ (g.ι γ * x)⁻¹ * x' ∈ g.K n ∧ δ'⁻¹ * ((g.ι γ * x)⁻¹ * x') * δ' ∈ g.K n) := by
    intro ζ x z ζ' x' z' q q'
    rw [ComplexBaseChange.eq_U ui P (nS ζ) (nS ζ') q q']
    constructor
    · rintro ⟨a₀, ha₀, ⟨γ₀, hγ, hf, hx⟩, hb⟩
      obtain ⟨γ, eγ⟩ : ∃ γ, eΓ γ = ⟨γ₀, hγ⟩ := ⟨eΓ.symm _, eΓ.apply_symm_apply _⟩
      obtain ⟨hh, hι'⟩ := hι γ
      have he : e𝒢 ((g.ι γ * x)⁻¹ * x') = c.eG a₀ := by
        have : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * c.eG a₀ := Subtype.ext (by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hι', hx]
          show rationalToAdelicGL₆ γ₀ * _ * _ = rationalToAdelicGL₆ (eΓ γ).1 * _ * _
          rw [show (eΓ γ).1 = γ₀ from congrArg Subtype.val eγ])
        rw [map_mul, map_inv, map_mul, this]
        group
      refine ⟨γ, ?_, (hKm _ _ he).2 ha₀, (hKm _ (Δ⁻¹ * a₀ * Δ) ?_).2 hb⟩
      · apply eD.injective
        apply Subtype.ext
        rw [hmoeb, eγ]
        exact ((NegativeFrameRationalAction.frame_iff ⟨γ₀, hγ⟩ (eD ζ) (eD ζ')).1 hf).symm
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
    · rintro ⟨γ, hγ, hk, hk'⟩
      obtain ⟨k, hkd⟩ : ∃ k, k = (g.ι γ * x)⁻¹ * x' := ⟨_, rfl⟩
      rw [← hkd] at hk hk'
      obtain ⟨hh, hι'⟩ := hι γ
      obtain ⟨a₀, he⟩ : ∃ a₀, e𝒢 k = c.eG a₀ := ⟨c.eG.symm _, (c.eG.apply_symm_apply _).symm⟩
      have e2 : e𝒢 x' = e𝒢 (g.ι γ) * e𝒢 x * e𝒢 k := by
        rw [← map_mul, ← map_mul, hkd]
        group
      refine ⟨a₀, (hKm _ _ he).1 hk, ⟨(eΓ γ).1, (eΓ γ).2, (NegativeFrameRationalAction.frame_iff (eΓ γ) (eD ζ) (eD ζ')).2 ?_, ?_⟩,
        (hKm _ _ ?_).1 hk'⟩
      · rw [← hγ]
        exact hmoeb γ ζ
      · rw [e2, he, hι']
        rfl
      · rw [map_mul, map_mul, he, map_inv, hδe, map_mul, map_mul, map_inv]
  have hsrj : ∀ z : UniformisedCohomology.Pts (c₁ ≫ V.j ≫ V.f), ∃ (ζ : V.D) (x : g.𝒢), IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) z := by
    intro z
    obtain ⟨ζ, s', hs'⟩ := V.unif.srj (z.map c₂ hov)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s'
    have h1 := hPt ζ x
    rw [show (V.u ζ (x : g.𝒢 ⧸ g.K n)) = _ from hs'] at h1
    obtain ⟨a₀, -, hq⟩ := ComplexBaseChange.of_leg (G := G) ui us ue hU P (nS ζ) (z := z) h1
    refine ⟨ζ, x * e𝒢.symm (c.eG a₀), ?_⟩
    rw [map_mul, e𝒢.apply_symm_apply]
    exact hq
  refine ⟨f₁, e₁, f₂, e₂, hov, ?_⟩
  exact assemble (K := g.K n) g.ι δ' (fun _ _ => rfl) (V.j ≫ V.f) c₁ c₂ hov V.u V.unif
    (fun ζ x z => IsCorrespondencePointOfPair₂ G Δ (UniformisedCompactification.standardFrame₂ (eD ζ).1) (e𝒢 x) z) (fun ζ x => ComplexBaseChange.ex_U (G := G) ui us P _ (e𝒢 x) (nS ζ))
    (fun ζ x z q => Subtype.ext (ComplexBaseChange.eq_X ui lc (nS ζ) (ComplexBaseChange.legs P q).1 (hPt ζ x)))
    (fun ζ x z q => Subtype.ext (ComplexBaseChange.eq_X ui lc (nS ζ) (ComplexBaseChange.legs P q).2 (by
      have := hPt ζ (x * δ')
      rwa [map_mul, hδe] at this))) heq hsrj
    (fun ζ₀ x z₀ q => loc_Q G ob ui us uh hU P V.cell.some eD ζ₀ _ z₀ q)
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (embVNsmul embXNsmul)
open _root_.UnitaryShimuraModels.Un (pt pt_zero pt_eq_iff pt_surj add_zero lat_span Ind ex_ind)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev InfinitePlaceProductSpace (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ
def archimedeanEmbeddingHom : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ InfinitePlaceProductSpace F where
  toFun := archimedeanEmbeddingVector₂
  map_zero' := by ext w j; simp [archimedeanEmbeddingVector₂]
  map_add' a b := by ext w j; simp [archimedeanEmbeddingVector₂]
def rationalToAdelicVectorHom : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) where
  toFun := rationalToAdelicVector₂
  map_zero' := by ext j; simp [rationalToAdelicVector₂]
  map_add' a b := by ext j; simp [rationalToAdelicVector₂]
variable (c : UnitarySimilitudeSetting F)
def twistedRationalEmbeddingHom (x : GUa F) : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ c.D.V where
  toFun := twistedRationalEmbedding c x
  map_zero' := by
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVectorHom 0) = 0
    simp
  map_add' a b := by
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVectorHom (a + b)) = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVectorHom a) +
      c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVectorHom b)
    rw [map_add, mulVec_add, map_add]
variable {c}
theorem twistedRationalEmbedding_smul (x : GUa F) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    twistedRationalEmbedding c x (fun j => (c.eO b : F) * y j) = b • twistedRationalEmbedding c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [twistedRationalEmbedding, AddEquiv.apply_symm_apply]
  rw [← mulVec_smul]
  congr 1
  ext j
  simp [rationalToAdelicVector₂]
structure MarkingRealPresentation (c : UnitarySimilitudeSetting F) (x : GUa F) {X : AbS ℂ c.D.g} (η : c.D.V →+ X.P ℂ) {Γ : Submodule ℤ (Fin c.D.g → ℂ)} {e}
    (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e) (jR : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)) : Prop where
  mem : ∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ twistedRationalEmbedding c x y ∈ c.D.Λ
  onto : ∀ w ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector₂ y) = w
  eta : ∀ y, η (twistedRationalEmbedding c x y) = pt h (jR (archimedeanEmbeddingVector₂ y))
variable {x x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem nsmul_inv_natCast_smul₄ (n : ℕ) (hn : 0 < n) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : n • ((n : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem MarkingRealPresentation.dens (r : MarkingRealPresentation c x η h jR) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ) (v : c.D.V) : ∃ y, twistedRationalEmbedding c x y - v ∈ c.D.Λ := by
  obtain ⟨w, hw⟩ := pt_surj h (η v)
  obtain ⟨n, hn, hv⟩ := c.D.tors v
  have h1 : n • w ∈ Γ := by
    rw [← pt_zero h, map_nsmul, hw, ← map_nsmul, (hk _).2 hv]
  obtain ⟨y, hy⟩ := r.onto _ h1
  refine ⟨(n : ℚ)⁻¹ • y, ?_⟩
  have h2 : jR (archimedeanEmbeddingVector₂ ((n : ℚ)⁻¹ • y)) = w := by
    have : n • jR (archimedeanEmbeddingVector₂ ((n : ℚ)⁻¹ • y)) = n • w := by
      rw [← hy, ← map_nsmul, ← embVNsmul, nsmul_inv_natCast_smul₄ n hn]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hn.ne' : (n : ℂ) ≠ 0) (by
      simpa [Nat.cast_smul_eq_nsmul] using this)
  rw [← hk, map_sub, r.eta, h2, hw, sub_self]
theorem MarkingRealPresentation.span (r : MarkingRealPresentation c x η h jR) (u : InfinitePlaceProductSpace F) : u ∈ Submodule.span ℝ (Set.range (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → InfinitePlaceProductSpace F)) := by
  have := lat_span h.lat (S := (Submodule.span ℝ (Set.range (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → InfinitePlaceProductSpace F))).map jR.toLinearMap)
    (fun z hz => by
      obtain ⟨y, rfl⟩ := r.onto z hz
      exact ⟨_, Submodule.subset_span ⟨y, rfl⟩, rfl⟩) (jR u)
  obtain ⟨u', h1, h2⟩ := this
  rwa [jR.injective h2] at h1
theorem ext_real {G : Type} [AddCommGroup G] [Module ℝ G] (r : MarkingRealPresentation c x η h jR) {f f' : InfinitePlaceProductSpace F →ₗ[ℝ] G}
    (hf : ∀ y, f (archimedeanEmbeddingVector₂ y) = f' (archimedeanEmbeddingVector₂ y)) (u : InfinitePlaceProductSpace F) : f u = f' u := by
  have : f = f' := LinearMap.ext_on_range (v := (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → InfinitePlaceProductSpace F)) (by
    refine top_unique fun u _ => r.span u) hf
  rw [this]
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (embVNsmul embXNsmul)
open _root_.UnitaryShimuraModels.Un (pt pt_zero pt_eq_iff pt_surj add_zero lat_span Ind ex_ind)
open IntegralAdeleLattice
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem int_div_zero {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ∀ n : ℕ, 0 < n → ∃ b ∈ intAd F, n • b = a) : a = 0 := by
  have key : ∀ p, AutomorphicRepresentationsGL.ev p a = 0 := fun p => by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn, hs⟩ := exists_small (F := F) {p} (fun _ => ε) fun _ => hε
    obtain ⟨b, hb, rfl⟩ := h n hn
    rw [zero_add, nsmul_eq_mul, map_mul, ev_nat, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_intAd.1 hb p)).trans (hs p (by simp))
  exact Subtype.ext (funext key)
variable {c : UnitarySimilitudeSetting F}
theorem lam_add_zero {M : Type} [AddCommGroup M] [Module ℚ M] (f : M →+ c.D.V) (h : ∀ y, f y ∈ c.D.Λ) (y : M) :
    f y = 0 := by
  obtain ⟨a, ha, h1, -⟩ := lattice_cmp c
  apply c.eV.injective
  rw [map_zero]
  funext j
  refine int_div_zero fun n hn => ?_
  have hn' : ((n * a : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hn ha).ne'
  have e : (n * a) • f ((((n * a : ℕ) : ℚ)⁻¹) • y) = f y := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have h2 : inStd (a • c.eV (f ((((n * a : ℕ) : ℚ)⁻¹) • y))) := h1 _ (by
    rw [inLat, c.eV.symm_apply_apply]; exact h _)
  refine ⟨_, h2 j, ?_⟩
  rw [← e, map_nsmul, mul_smul]; rfl
theorem infinitePlaceEmbedding_injective : Function.Injective (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → InfinitePlaceProductSpace F) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext j
  exact w.embedding.injective (congrFun (congrFun h w) j)
def rationalMatrixAction (γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : InfinitePlaceProductSpace F →ₗ[ℝ] InfinitePlaceProductSpace F where
  toFun u := fun w => γ.map w.embedding *ᵥ u w
  map_add' a b := by funext w; simp [mulVec_add]
  map_smul' r a := by funext w; simp [mulVec_smul]
theorem rationalMatrixAction_archimedeanEmbedding (γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalMatrixAction γ (archimedeanEmbeddingVector₂ y) = archimedeanEmbeddingVector₂ (γ *ᵥ y) := by
  funext w j
  exact (RingHom.map_mulVec w.embedding γ y j).symm
variable {x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
theorem exists_matching_rational_vector₂ (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ)
    {C : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} (hC : ∀ z, pt h₁ z = pt h (C z)) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    ∃ y', jR (archimedeanEmbeddingVector₂ y') = C (jR₁ (archimedeanEmbeddingVector₂ y)) ∧ twistedRationalEmbedding c x₀ y' - twistedRationalEmbedding c x₁ y ∈ c.D.Λ := by
  obtain ⟨a, ha⟩ := r.dens hk (twistedRationalEmbedding c x₁ y)
  have h1 : jR (archimedeanEmbeddingVector₂ a) - C (jR₁ (archimedeanEmbeddingVector₂ y)) ∈ Γ := by
    rw [← pt_eq_iff h, ← r.eta, ← hC, ← r₁.eta, ← sub_eq_zero, ← map_sub, hk]; exact ha
  obtain ⟨b, hb⟩ := r.onto _ h1
  have hb' := (r.mem b).1 (hb ▸ h1)
  refine ⟨a - b, ?_, ?_⟩
  · have : archimedeanEmbeddingVector₂ (a - b) = archimedeanEmbeddingVector₂ a - archimedeanEmbeddingVector₂ b := map_sub archimedeanEmbeddingHom a b
    rw [this, map_sub, hb, sub_sub_cancel]
  · have : twistedRationalEmbedding c x₀ (a - b) = twistedRationalEmbedding c x₀ a - twistedRationalEmbedding c x₀ b := map_sub (twistedRationalEmbeddingHom c x₀) a b
    rw [this, sub_right_comm]
    exact c.D.Λ.sub_mem ha hb'
theorem cmpMaps (un0 : DifferentialInducesHom) (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ) :
    ∃ (γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (C : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)),
      (x₀ * x₁⁻¹ : GUa F).1.val = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) ∧ ∀ u, jR (rationalMatrixAction γ u) = C (jR₁ u) := by
  obtain ⟨C, hC⟩ := ex_ind h₁ h un0 (Hom.id X)
  have hC' : ∀ z, pt h₁ z = pt h (C z) := fun z => (Subtype.ext (by
    rw [Hom.app_val]; exact (Category.comp_id _).symm)).trans (hC z)
  choose G hG hG' using exists_matching_rational_vector₂ r r₁ hk hC'
  have inj : ∀ {a b : UnitaryLift.EvenUnitaryIndex 2 → F}, jR (archimedeanEmbeddingVector₂ a) = jR (archimedeanEmbeddingVector₂ b) → a = b := fun e => infinitePlaceEmbedding_injective (jR.injective e)
  have eA : ∀ a b : UnitaryLift.EvenUnitaryIndex 2 → F, archimedeanEmbeddingVector₂ (a + b) = archimedeanEmbeddingVector₂ a + archimedeanEmbeddingVector₂ b := map_add archimedeanEmbeddingHom
  have gadd : ∀ a b, G (a + b) = G a + G b := fun a b => inj (by
    rw [hG, eA, eA, map_add, map_add, map_add, hG, hG])
  let Gh : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) := AddMonoidHom.mk' G gadd
  have hO : ∀ (b : c.D.O) y, G (fun j => (c.eO b : F) * y j) = fun j => (c.eO b : F) * G y j := fun b y => by
    let B : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) := AddMonoidHom.mulLeft ((c.eO b : F) : F) |>.compLeft _
    let D : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (UnitaryLift.EvenUnitaryIndex 2 → F) := Gh.comp B - B.comp Gh
    let f : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) := (jR.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingHom).comp D
    have hf : ∀ y, f y ∈ Γ := fun y => (r.mem _).2 (by
      have e1 : twistedRationalEmbedding c x₀ (D y) = twistedRationalEmbedding c x₀ (G (B y)) - twistedRationalEmbedding c x₀ (B (G y)) := map_sub (twistedRationalEmbeddingHom c x₀) _ _
      have e2 : twistedRationalEmbedding c x₀ (B (G y)) = b • twistedRationalEmbedding c x₀ (G y) := twistedRationalEmbedding_smul _ _ _
      have e3 : twistedRationalEmbedding c x₁ (B y) = b • twistedRationalEmbedding c x₁ y := twistedRationalEmbedding_smul _ _ _
      rw [e1, e2]
      have := c.D.Λ.sub_mem (hG' (B y)) (c.D.Λ.smul_mem b (hG' y))
      rwa [e3, smul_sub, sub_sub_sub_cancel_right] at this)
    have h0 := add_zero h.lat f hf y
    have : D y = 0 := infinitePlaceEmbedding_injective (jR.injective (by
      have e0 : archimedeanEmbeddingVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = 0 := map_zero archimedeanEmbeddingHom
      rw [e0, map_zero]; exact h0))
    exact sub_eq_zero.1 this
  have hF : ∀ (a : F) y, G (fun j => a * y j) = fun j => a * G y j := fun a y => by
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have hq' : ((q : 𝓞 F) : F) ≠ 0 := by
      simpa using nonZeroDivisors.ne_zero hq
    have e1 := hO (c.eO.symm q) (fun j => (algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * y j)
    have e2 := hO (c.eO.symm p) y
    simp only [RingEquiv.apply_symm_apply] at e1 e2
    have e3 : (fun j => (q : F) * ((algebraMap (𝓞 F) F p / algebraMap (𝓞 F) F q) * y j)) = fun j => (p : F) * y j := by
      funext j
      show (q : F) * (((p : F) / (q : F)) * y j) = _
      field_simp
    rw [e3, e2] at e1
    funext j
    show G (fun j => ((p : F) / (q : F)) * y j) j = ((p : F) / (q : F)) * G y j
    have h5 : (q : F) * G (fun j => ((p : F) / (q : F)) * y j) j = (p : F) * G y j := (congrFun e1 j).symm
    rw [div_mul_eq_mul_div, eq_div_iff hq', mul_comm]
    exact h5
  let GF : (UnitaryLift.EvenUnitaryIndex 2 → F) →ₗ[F] (UnitaryLift.EvenUnitaryIndex 2 → F) := { toFun := G, map_add' := gadd, map_smul' := fun a y => hF a y }
  have hγ : ∀ y, LinearMap.toMatrix' GF *ᵥ y = G y := fun y => LinearMap.toMatrix'_mulVec GF y
  refine ⟨LinearMap.toMatrix' GF, C, ?_, fun u => ?_⟩
  · set γ := LinearMap.toMatrix' GF
    let P := (x₀⁻¹ : GUa F).1.val * γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) - (x₁⁻¹ : GUa F).1.val
    have rv : ∀ y, rationalToAdelicVector₂ (γ *ᵥ y) = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ rationalToAdelicVector₂ y := fun y => by
      funext j; exact RingHom.map_mulVec (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ y j
    have hz : ∀ y, P *ᵥ rationalToAdelicVector₂ y = 0 := fun y => by
      let f : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ c.D.V := (twistedRationalEmbeddingHom c x₀).comp Gh - twistedRationalEmbeddingHom c x₁
      have h0 := lam_add_zero f (fun y => hG' y) y
      have e : f y = c.eV.symm (P *ᵥ rationalToAdelicVector₂ y) := by
        show twistedRationalEmbedding c x₀ (G y) - twistedRationalEmbedding c x₁ y = _
        simp only [twistedRationalEmbedding]
        rw [← hγ, rv, ← map_sub]
        simp only [P, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      rw [e] at h0
      simpa using h0
    have hP : P = 0 := by
      refine Matrix.ext fun a b => ?_
      have := congrFun (hz (Pi.single b 1)) a
      have e : rationalToAdelicVector₂ (Pi.single b 1 : UnitaryLift.EvenUnitaryIndex 2 → F) = Pi.single b 1 := by
        funext j; by_cases hj : j = b
        · subst hj; simp [rationalToAdelicVector₂]
        · simp [rationalToAdelicVector₂, hj]
      rw [e, mulVec_single_one] at this
      exact this
    have h1 : (x₀⁻¹ : GUa F).1.val * γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (x₁⁻¹ : GUa F).1.val := sub_eq_zero.1 hP
    have h2 : x₀.1.val * (x₀⁻¹ : GUa F).1.val = 1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    show x₀.1.val * (x₁⁻¹ : GUa F).1.val = _
    rw [← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  · refine ext_real r₁ (f := jR.toLinearMap ∘ₗ rationalMatrixAction _) (f' := (C.restrictScalars ℝ) ∘ₗ jR₁.toLinearMap) (fun y => ?_) u
    show jR (rationalMatrixAction _ (archimedeanEmbeddingVector₂ y)) = C (jR₁ (archimedeanEmbeddingVector₂ y))
    rw [rationalMatrixAction_archimedeanEmbedding, hγ, hG]
end
end MarkingRealMap
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open scoped ComplexOrder Classical
open _root_.UnitaryShimuraModels (AbS Sp spm DifferentialInducesHom)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» (mapConjTranspose formMatrix_map frameComplexStructure_changeFrame₂)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
instance finiteAdeleRingNontrivial : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal (𝓞 F)
  exact (AutomorphicRepresentationsGL.ev (⟨𝔭, h𝔭.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField h𝔭 (RingOfIntegers.not_isField F)⟩ :
    AdelicSymplecticBasics.Pl F)).domain_nontrivial
theorem sim_of {x : GUa F} {γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} (h : x.1.val = γ.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) :
    ∃ a : F, a ≠ 0 ∧ γᴴ * UnitaryLift.EvenFormMatrix 2 F * γ = a • UnitaryLift.EvenFormMatrix 2 F ∧ γ.det ≠ 0 := by
  obtain ⟨ν, hν⟩ := x.2
  have inj := (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective
  have s : (UnitaryLift.EvenFormMatrix 2 F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
  rw [h, ← conjTranspose_map _ (ArithmeticGroupCohomology.alg_star F), ← s, ← Matrix.map_mul, ← Matrix.map_mul] at hν
  let i₀ : UnitaryLift.EvenUnitaryIndex 2 := Sum.inl 0
  let j₀ : UnitaryLift.EvenUnitaryIndex 2 := Sum.inr 0
  have h1 : UnitaryLift.EvenFormMatrix 2 F i₀ j₀ = 1 := by simp [UnitaryLift.EvenFormMatrix, i₀, j₀]
  set M := γᴴ * UnitaryLift.EvenFormMatrix 2 F * γ
  have e0 : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (M i₀ j₀) = ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    have := congrFun (congrFun hν i₀) j₀
    simpa [h1] using this
  refine ⟨M i₀ j₀, fun h0 => ?_, Matrix.ext fun a b => inj ?_, fun h0 => ?_⟩
  · rw [h0, map_zero] at e0
    have := congrArg (fun t : UnitarySimilitudeShimura.RationalFiniteAdeles F => (t : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) ν.inv_mul
    simp only [Subring.coe_mul, ← e0, mul_zero, Subring.coe_one] at this
    exact zero_ne_one this
  · have := congrFun (congrFun hν a) b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← e0, ← map_mul] at this
    simpa using this
  · have hu := Matrix.isUnits_det_units x.1
    rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero] at hu
    exact not_isUnit_zero hu
theorem form_map (φ : F →+* ℂ) {g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {a : F} (ha : gᴴ * UnitaryLift.EvenFormMatrix 2 F * g = a • UnitaryLift.EvenFormMatrix 2 F) :
    (g.map φ)ᴴ * UniformisedCompactification.Sfm ℂ * g.map φ = φ a • UniformisedCompactification.Sfm ℂ := by
  rw [mapConjTranspose, ← formMatrix_map φ, ← Matrix.map_mul, ← Matrix.map_mul]
  change (gᴴ * UnitaryLift.EvenFormMatrix 2 F * g).map φ = _
  rw [ha]; ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]; rfl
theorem frameComplexStructure_act_eq_conj (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) {g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F} {a : F} (ha0 : a ≠ 0)
    (ha : gᴴ * UnitaryLift.EvenFormMatrix 2 F * g = a • UnitaryLift.EvenFormMatrix 2 F) (hg : IsUnit (g.map w.embedding).det)
    (hM : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) :
    FrameComplexStructure₄ (UniformisedCompactification.actF g Z) w = g.map w.embedding * FrameComplexStructure₄ Z w * (g.map w.embedding)⁻¹ := by
  simp only [FrameComplexStructure₄, UniformisedCompactification.actF]
  set G := g.map w.embedding
  set A := Z w
  set S := UniformisedCompactification.Sfm ℂ
  set M := Aᴴ * S * A
  set c : ℂ := w.embedding a with hcd
  have hc' : c ≠ 0 := (map_ne_zero _).2 ha0
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hg
  have e1 : (G * A)ᴴ * S * (G * A) = c • M := by
    rw [conjTranspose_mul, show Aᴴ * Gᴴ * S * (G * A) = Aᴴ * (Gᴴ * S * G) * A by simp only [Matrix.mul_assoc],
      form_map _ ha, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : Gᴴ * S = c • (S * G⁻¹) := by
    calc Gᴴ * S = (Gᴴ * S * G) * G⁻¹ := by rw [Matrix.mul_assoc _ G, hGG, Matrix.mul_one]
      _ = _ := by rw [form_map _ ha, Matrix.smul_mul]
  have e3 : (c • M)⁻¹ = c⁻¹ • M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul, Matrix.nonsing_inv_mul _ hM])
  have key : G * A * (c • M)⁻¹ * (G * A)ᴴ * S = G * (A * M⁻¹ * Aᴴ * S) * G⁻¹ := by
    rw [e3, conjTranspose_mul]
    calc _ = c⁻¹ • (G * A * M⁻¹ * Aᴴ * (Gᴴ * S)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc', one_smul]; simp only [Matrix.mul_assoc]
  rw [e1, key]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hGG]
variable {c : UnitarySimilitudeSetting F} {x₀ x₁ : GUa F} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {Γ Γ₁ : Submodule ℤ (Fin c.D.g → ℂ)} {e e₁}
  {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ e} {h₁ : UnitarySimilitudeShimura.Unif X.f X.L c.D.g Γ₁ e₁} {jR jR₁ : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)}
def frameComplexStructureAction (Z : UniformisedCompactification.Frame₃ F) (v : InfinitePlaceProductSpace F) : InfinitePlaceProductSpace F := fun w => FrameComplexStructure₄ Z w *ᵥ v w
theorem jform (un0 : DifferentialInducesHom) (r : MarkingRealPresentation c x₀ η h jR) (r₁ : MarkingRealPresentation c x₁ η h₁ jR₁) (hk : ∀ y, η y = 0 ↔ y ∈ c.D.Λ)
    {Z₁ : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z₁) (hJ : ∀ v, jR₁ (frameComplexStructureAction Z₁ v) = -(I • jR₁ v)) :
    ∃ Z : UniformisedCompactification.Frame₃ F, (∀ w, IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) ∧ ∀ v, jR (frameComplexStructureAction Z v) = -(I • jR v) := by
  obtain ⟨γ, C, h1, h2⟩ := cmpMaps un0 r r₁ hk
  obtain ⟨a, ha0, ha, hd⟩ := sim_of (x := x₀ * x₁⁻¹) h1
  have hu : ∀ w : InfinitePlace F, IsUnit (γ.map w.embedding).det := fun w => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((map_ne_zero _).2 hd).isUnit
  have hM := fun w => «un-hol».isUnitForm hZ w
  refine ⟨UniformisedCompactification.actF γ Z₁, fun w => ?_, fun v => ?_⟩
  · have e : ((UniformisedCompactification.actF γ Z₁) w)ᴴ * UniformisedCompactification.Sfm ℂ * (UniformisedCompactification.actF γ Z₁) w =
        w.embedding a • ((Z₁ w)ᴴ * UniformisedCompactification.Sfm ℂ * Z₁ w) := by
      simp only [UniformisedCompactification.actF]
      rw [conjTranspose_mul, show (Z₁ w)ᴴ * (γ.map w.embedding)ᴴ * UniformisedCompactification.Sfm ℂ * (γ.map w.embedding * Z₁ w) =
        (Z₁ w)ᴴ * ((γ.map w.embedding)ᴴ * UniformisedCompactification.Sfm ℂ * γ.map w.embedding) * Z₁ w by simp only [Matrix.mul_assoc],
        form_map _ ha, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, det_smul]
    exact (IsUnit.pow _ ((map_ne_zero _).2 ha0).isUnit).mul (hM w)
  · let u : InfinitePlaceProductSpace F := fun w => (γ.map w.embedding)⁻¹ *ᵥ v w
    have hv : rationalMatrixAction γ u = v := by
      funext w
      show γ.map w.embedding *ᵥ ((γ.map w.embedding)⁻¹ *ᵥ v w) = v w
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (hu w), one_mulVec]
    have hj : frameComplexStructureAction (UniformisedCompactification.actF γ Z₁) v = rationalMatrixAction γ (frameComplexStructureAction Z₁ u) := by
      funext w
      show FrameComplexStructure₄ (UniformisedCompactification.actF γ Z₁) w *ᵥ v w = γ.map w.embedding *ᵥ (FrameComplexStructure₄ Z₁ w *ᵥ ((γ.map w.embedding)⁻¹ *ᵥ v w))
      rw [frameComplexStructure_act_eq_conj Z₁ w ha0 ha (hu w) (hM w)]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [hj, h2, hJ, map_neg, map_smul, ← h2, hv]
def frProj (Q : InfinitePlaceProductSpace F → InfinitePlaceProductSpace F) (Z₀ : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.Frame₃ F := fun w => Matrix.of fun a b =>
  (1 / 2 : ℂ) * (Z₀ w a b - I * Q (Pi.single w fun a' => Z₀ w a' b) w a)
theorem frameComplexStructureAction_single (Z : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) (u : UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    frameComplexStructureAction Z (Pi.single w u) w = FrameComplexStructure₄ Z w *ᵥ u := by simp [frameComplexStructureAction]
theorem frameProjection_frameComplexStructureAction (Z Z₀ : UniformisedCompactification.Frame₃ F) (w : InfinitePlace F) :
    frProj (frameComplexStructureAction Z) Z₀ w = Z w * (((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z₀ w)) := by
  refine Matrix.ext fun a b => ?_
  have e : FrameComplexStructure₄ Z w *ᵥ (fun a' => Z₀ w a' b) = fun a' => (FrameComplexStructure₄ Z w * Z₀ w) a' b := by
    funext a'; rfl
  simp only [frProj, Matrix.of_apply]
  rw [frameComplexStructureAction_single, e]
  set P := Z w * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ with hP
  have e2 : FrameComplexStructure₄ Z w * Z₀ w = I • ((2 : ℂ) • (P * Z₀ w) - Z₀ w) := by
    simp only [FrameComplexStructure₄]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have e3 : Z w * (((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z₀ w)) = P * Z₀ w := by
    simp only [hP, Matrix.mul_assoc]
  rw [e2, e3]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (-(P * Z₀ w) a b + (1 / 2 : ℂ) * Z₀ w a b) * I_sq
theorem fr_self (Z₀ : UniformisedCompactification.Frame₃ F) (hM : ∀ w, IsUnit ((Z₀ w)ᴴ * UniformisedCompactification.Sfm ℂ * Z₀ w).det) : frProj (frameComplexStructureAction Z₀) Z₀ = Z₀ := by
  funext w
  rw [frameProjection_frameComplexStructureAction, Matrix.nonsing_inv_mul _ (hM w), Matrix.mul_one]
theorem frameComplexStructureAction_frameProjection {Z Z₀ : UniformisedCompactification.Frame₃ F} (hM : ∀ w, IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) (hn : UniformisedCompactification.IsNeg (frProj (frameComplexStructureAction Z) Z₀)) :
    frameComplexStructureAction (frProj (frameComplexStructureAction Z) Z₀) = frameComplexStructureAction Z := by
  let k : UniformisedCompactification.PlacewiseMatrixTwo F := fun w => ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w)⁻¹ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z₀ w)
  have e : frProj (frameComplexStructureAction Z) Z₀ = UniformisedCompactification.changeFrame₃ Z k := funext fun w => frameProjection_frameComplexStructureAction Z Z₀ w
  have hk : ∀ w, IsUnit (k w).det := fun w => by
    have h1 := «un-hol».isUnitForm hn w
    rw [e] at h1
    simp only [UniformisedCompactification.changeFrame₃] at h1
    rw [conjTranspose_mul, show (k w)ᴴ * (Z w)ᴴ * UniformisedCompactification.Sfm ℂ * (Z w * k w) =
      (k w)ᴴ * ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) * k w by simp only [Matrix.mul_assoc], det_mul] at h1
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at h1
  funext v w
  simp only [frameComplexStructureAction]
  rw [e, frameComplexStructure_changeFrame₂ Z k w (hk w)]
end
section
open NumberField Matrix Complex Topology Filter
open scoped Classical ComplexOrder
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {n g : ℕ}
theorem hermitian_formMatrix_conjTranspose : (UniformisedCompactification.Sfm ℂ)ᴴ = UniformisedCompactification.Sfm ℂ := by simp [UniformisedCompactification.Sfm, fromBlocks_conjTranspose]
theorem frame_ex {lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hc : ∀ j, ContinuousOn (lam j) (Metric.ball 0 R₀)) (cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * g) → ℝ)) {Z₀ : UniformisedCompactification.Frame₃ F}
    (hZ₀ : UniformisedCompactification.IsNeg Z₀) (hind : ∀ z ∈ Metric.ball 0 R₀, LinearIndependent ℝ fun j => lam j z)
    (hJ : ∀ z ∈ Metric.ball 0 R₀, ∃ Z : UniformisedCompactification.Frame₃ F, (∀ w, IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) ∧
      ∀ v, LL (fun j => lam j z) (cr (frameComplexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v)))
    (h0 : ∀ v, LL (fun j => lam j 0) (cr (frameComplexStructureAction Z₀ v)) = -(I • LL (fun j => lam j 0) (cr v))) :
    ∃ (r : ℝ) (w : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F), 0 < r ∧ r ≤ R₀ ∧ ContinuousOn w (Metric.ball 0 r) ∧ w 0 = Z₀ ∧
      ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (w z) ∧
        ∀ v, LL (fun j => lam j z) (cr (frameComplexStructureAction (w z) v)) = -(I • LL (fun j => lam j z) (cr v)) := by
  have b0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) hR
  let K₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (hind 0 b0))
  let M : (Fin n → ℂ) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ := fun z => Matrix.of fun a j => K₀.symm (lam j z) a
  have hMv : ∀ z t, K₀ (M z *ᵥ t) = LL (fun j => lam j z) t := fun z t => by
    have : M z *ᵥ t = K₀.symm (LL (fun j => lam j z) t) := by
      funext a
      simp [M, mulVec, dotProduct, LL, Fintype.linearCombination_apply, map_sum, mul_comm]
    rw [this, K₀.apply_symm_apply]
  let Dl : (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
    K₀.symm.toLinearMap ∘ₗ ((-I : ℂ) • (LinearMap.id : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ))) ∘ₗ K₀.toLinearMap
  have hD : ∀ t, K₀ (LinearMap.toMatrix' Dl *ᵥ t) = -(I • K₀ t) := fun t => by
    rw [LinearMap.toMatrix'_mulVec]
    show K₀ (K₀.symm ((-I : ℂ) • K₀ t)) = _
    rw [K₀.apply_symm_apply, neg_smul]
  set Dm := LinearMap.toMatrix' Dl
  let Qf : (Fin n → ℂ) → InfinitePlaceProductSpace F → InfinitePlaceProductSpace F := fun z v => cr.symm (((M z)⁻¹ * Dm * M z) *ᵥ cr v)
  have hu : ∀ z ∈ Metric.ball 0 R₀, IsUnit (M z).det := fun z hz => by
    refine (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 fun a b e => ?_)
    apply (LL_bijective_of_linearIndependent (hind z hz)).1
    rw [← hMv, ← hMv, e]
  have hQ : ∀ z ∈ Metric.ball 0 R₀, ∀ v, LL (fun j => lam j z) (cr (Qf z v)) = -(I • LL (fun j => lam j z) (cr v)) :=
    fun z hz v => by
      simp only [Qf, LinearEquiv.apply_symm_apply]
      rw [← hMv, ← hMv, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hu z hz),
        Matrix.one_mul, ← mulVec_mulVec, hD]
  have hQe : ∀ z ∈ Metric.ball 0 R₀, ∀ Z : UniformisedCompactification.Frame₃ F,
      (∀ v, LL (fun j => lam j z) (cr (frameComplexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v))) → Qf z = frameComplexStructureAction Z := fun z hz Z h =>
    funext fun v => cr.injective ((LL_bijective_of_linearIndependent (hind z hz)).1 ((hQ z hz v).trans (h v).symm))
  let W : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F := fun z => frProj (Qf z) Z₀
  let B := Metric.ball (0 : Fin n → ℂ) R₀
  have cM : Continuous fun z : B => M z.1 := continuous_matrix fun a j =>
    (continuous_apply a).comp ((LinearMap.continuous_of_finiteDimensional K₀.symm.toLinearMap).comp
      ((hc j).comp_continuous continuous_subtype_val fun z => z.2))
  have cI : Continuous fun z : B => (M z.1)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact ((cM.matrix_det).inv₀ fun z => (hu z.1 z.2).ne_zero).smul cM.matrix_adjugate
  have cN : Continuous fun z : B => (M z.1)⁻¹ * Dm * M z.1 := (cI.matrix_mul continuous_const).matrix_mul cM
  have cQ : ∀ v, Continuous fun z : B => Qf z.1 v := fun v =>
    (LinearMap.continuous_of_finiteDimensional cr.symm.toLinearMap).comp (cN.matrix_mulVec continuous_const)
  have cW : Continuous fun z : B => W z.1 := continuous_pi fun w' => continuous_matrix fun a b => by
    simp only [W, frProj, Matrix.of_apply]
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      ((continuous_apply a).comp ((continuous_apply w').comp (cQ _)))))
  have e0 : W 0 = Z₀ := by
    have h1 := hQe 0 b0 Z₀ h0
    simp only [W, h1]
    exact fr_self Z₀ fun w => «un-hol».isUnitForm hZ₀ w
  have ev : ∀ w', ∀ᶠ z in 𝓝 (⟨0, b0⟩ : B), (-((W z.1 w')ᴴ * UniformisedCompactification.Sfm ℂ * W z.1 w')).PosDef := fun w' => by
    refine UniformisedCompactification.EisensteinHermitianForm.posDef_ev (fun z : B => -((W z.1 w')ᴴ * UniformisedCompactification.Sfm ℂ * W z.1 w')) ?_ (fun z => ?_) _ (by
      show (-((W 0 w')ᴴ * UniformisedCompactification.Sfm ℂ * W 0 w')).PosDef
      rw [e0]; exact hZ₀ w')
    · have c1 : Continuous fun z : B => W z.1 w' := (continuous_apply w').comp cW
      exact ((c1.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul c1).neg
    · exact Matrix.IsHermitian.neg (by
        show _ = _
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hermitian_formMatrix_conjTranspose, Matrix.mul_assoc])
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (Filter.eventually_all.2 ev)
  refine ⟨min ε R₀, W, lt_min hε hR, min_le_right _ _, ?_, e0, fun z hz => ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.2 cW).mono (Metric.ball_subset_ball (min_le_right _ _))
  · have hz' : z ∈ Metric.ball 0 R₀ := Metric.ball_subset_ball (min_le_right _ _) hz
    have hn : UniformisedCompactification.IsNeg (W z) := hb ⟨z, hz'⟩ (by
      have : dist z 0 < ε := (Metric.mem_ball.1 hz).trans_le (min_le_left _ _)
      exact this)
    obtain ⟨Z, hM, hZ⟩ := hJ z hz'
    have e1 : W z = frProj (frameComplexStructureAction Z) Z₀ := by simp only [W, hQe z hz' Z hZ]
    refine ⟨hn, fun v => ?_⟩
    rw [e1] at hn ⊢
    rw [frameComplexStructureAction_frameProjection hM hn]
    exact hZ v
end
end MarkingRealMap
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff)
open _root_.UnitaryShimuraModels.Lvc (exists_inv app_inj app_orderActionOnPoints isOrderLinearHom_iff)
open MiddleDegreeVanishing.SG.Lvc (eta_eq)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff pt_surj add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
structure PeriodCoordinateData (x : GUa F) {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A))
    (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ) (cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ))
    (p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (v₀ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (θ₀ : Hom p₀.X v₀.X) (g₀ : v₀.X.A ⟶ u.X.A) : Prop where
  mem : ∀ y, (∃ a : Fin (2 * c.D.g) → ℤ, cr (archimedeanEmbeddingVector₂ y) = fun r => (a r : ℝ)) ↔ twistedRationalEmbedding c x y ∈ c.D.Λ
  onto : ∀ a : Fin (2 * c.D.g) → ℤ, ∃ y, cr (archimedeanEmbeddingVector₂ y) = fun r => (a r : ℝ)
  val : ∀ y, secAt exz lam (cr (archimedeanEmbeddingVector₂ y)) 0 = (Hom.app θ₀ _ (p₀.μ.η (twistedRationalEmbedding c x y))).1 ≫ g₀
  dens : ∀ v, ∃ y, twistedRationalEmbedding c x y - v ∈ c.D.Λ
variable {x : GUa F} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {v₀ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem cen_ex (un0 : DifferentialInducesHom) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) (hn : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀)
    (hθ : HeckeCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {Z₀ : UniformisedCompactification.Frame₃ F} (hu : IsUniformisedBy₄ c p₀ Z₀ x) : ∃ cr, PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀ ∧
      ∃ A : (Fin c.D.g → ℂ) ≃ₗ[ℂ] (Fin c.D.g → ℂ), ∃ jR : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ),
        (∀ v, LL (fun j => lam j 0) (cr v) = A (jR v)) ∧ ∀ v, jR (frameComplexStructureAction Z₀ v) = -(I • jR v) := by
  obtain ⟨Γ₀, e₀, jR₀, U₀, hJ, hm, ho, he⟩ := hu
  have r₀ : MarkingRealPresentation c x p₀.μ.η U₀ jR₀ := ⟨hm, ho, fun y => Subtype.ext ((he y).trans (pt_val U₀ _).symm)⟩
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have bc : IsBC (ch.σ 0).toRingHom u.X v₀.X g₀ := by rw [ch.ctr]; exact hn.1
  obtain ⟨e₁, h₁, hl, hv⟩ := hF.fib 0 h0 v₀.X g₀ bc
  have := hθ.1
  obtain ⟨A, hA⟩ := ex_ind U₀ h₁ un0 θ₀
  obtain ⟨ψ, hψ⟩ := exists_inv θ₀
  have : IsIso (Hom.m ψ) := by rw [hψ]; infer_instance
  obtain ⟨B, hB⟩ := ex_ind h₁ U₀ un0 ψ
  have hψθ : ∀ a : p₀.X.P ℂ, Hom.app ψ _ (Hom.app θ₀ _ a) = a := fun a => Subtype.ext (by simp [Hom.app_val, hψ])
  have hθψ : ∀ a : v₀.X.P ℂ, Hom.app θ₀ _ (Hom.app ψ _ a) = a := fun a => Subtype.ext (by simp [Hom.app_val, hψ])
  have hBA : B ∘ₗ A = LinearMap.id := by
    rw [← sub_eq_zero]
    refine LinearMap.ext (add_zero U₀.lat (B ∘ₗ A - LinearMap.id).toAddMonoidHom fun a => ?_)
    show B (A a) - a ∈ Γ₀
    rw [← pt_eq_iff U₀, ← hB, ← hA, hψθ]
  have hAB : A ∘ₗ B = LinearMap.id := by
    rw [← sub_eq_zero]
    refine LinearMap.ext (add_zero h₁.lat (A ∘ₗ B - LinearMap.id).toAddMonoidHom fun a => ?_)
    show A (B a) - a ∈ _
    rw [← pt_eq_iff h₁, ← hA, ← hB, hθψ]
  let Ae : (Fin c.D.g → ℂ) ≃ₗ[ℂ] (Fin c.D.g → ℂ) := LinearEquiv.ofLinearMap A B hAB hBA
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent hl)
  let cr := (jR₀.trans (Ae.restrictScalars ℝ)).trans L₀.symm
  have hc : ∀ v, LL (fun j => lam j 0) (cr v) = A (jR₀ v) := fun v => L₀.apply_symm_apply _
  have hiff : ∀ v, LL (fun j => lam j 0) (cr v) ∈ Submodule.span ℤ (Set.range fun j => lam j 0) ↔ jR₀ v ∈ Γ₀ := fun v => by
    rw [hc, ← pt_zero h₁, ← hA, ← pt_zero U₀]
    exact map_eq_zero_iff _ (app_inj θ₀ _)
  refine ⟨cr, ⟨fun y => ?_, fun a => ?_, fun y => ?_, r₀.dens p₀.μ.ker⟩, Ae, jR₀, hc, hJ⟩
  · rw [← linearCombination_mem_span_iff hl, hiff, hm]
    rfl
  · have h1 := (linearCombination_mem_span_iff hl fun r => (a r : ℝ)).2 ⟨a, rfl⟩
    obtain ⟨t, ht⟩ : ∃ v, cr v = fun r => (a r : ℝ) := ⟨cr.symm _, cr.apply_symm_apply _⟩
    rw [← ht, hiff] at h1
    obtain ⟨y, hy⟩ := ho _ h1
    exact ⟨y, by rw [jR₀.injective hy, ht]⟩
  · show exz 0 (LL (fun j => lam j 0) (cr (archimedeanEmbeddingVector₂ y))) = _
    rw [hc, ← hv, ← hA, ← r₀.eta, Hom.app_val]
theorem PeriodCoordinateData.isRat (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : ∃ N, 0 < N ∧ IsRat N (cr (archimedeanEmbeddingVector₂ y)) ∧ N • twistedRationalEmbedding c x y ∈ c.D.Λ := by
  obtain ⟨N, hN, hy⟩ := c.D.tors (twistedRationalEmbedding c x y)
  refine ⟨N, hN, ?_, hy⟩
  rw [← embXNsmul] at hy
  obtain ⟨a, ha⟩ := (cn.mem _).2 hy
  exact ⟨a, by rw [← ha, embVNsmul, map_nsmul]⟩
theorem PeriodCoordinateData.linAct (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) (hn : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀)
    (hθ : HeckeCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    secAt exz lam (cr (archimedeanEmbeddingVector₂ y)) z ≫ Hom.m (End.h (u.ι b)) = secAt exz lam (cr (archimedeanEmbeddingVector₂ fun j => (c.eO b : F) * y j)) z := by
  obtain ⟨N, hN, h1, -⟩ := cn.isRat y
  obtain ⟨N', hN', h2, -⟩ := cn.isRat fun j => (c.eO b : F) * y j
  refine sc_hom hF hF _ hN hN' h1 h2 ?_ hz
  rw [cn.val, cn.val, twistedRationalEmbedding_smul, p₀.μ.lin, app_orderActionOnPoints hθ.2.1, Category.assoc, ← hn.2.1 b, Hom.app_val (End.h (v₀.ι b)),
    Category.assoc]
theorem PeriodCoordinateData.pt_const (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam) {y : UnitaryLift.EvenUnitaryIndex 2 → F} {v : c.D.V}
    (he : twistedRationalEmbedding c x y - v ∈ c.D.Λ) {N' : ℕ} (hN' : 0 < N') (P : u.X.Pt (𝟙 _)) (hP : N' • P = 0) (P' : Sp ℂ ⟶ v₀.X.A)
    (h1 : (p₀.μ.η v).1 ≫ Hom.m θ₀ = spm (algebraMap ℂ ℂ) ≫ P') (h2 : P' ≫ g₀ = spm σ₀.toRingHom ≫ P.1) {z}
    (hz : z ∈ Metric.ball 0 ch.r) : secAt exz lam (cr (archimedeanEmbeddingVector₂ y)) z = spm (ch.σ z).toRingHom ≫ P.1 := by
  obtain ⟨N, hN, ht, -⟩ := cn.isRat y
  refine sc_const hF hN hN' ht P hP ?_ hz
  rw [cn.val, eta_eq p₀.μ he, Hom.app_val, h1, _root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp, h2]
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open MiddleDegreeVanishing.SG.Lvc (eta_eq)
open MiddleDegreeVanishing.SG.Lvc.PolarizationRootMarking (exists_mark_of_isLevelImageBy)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_surj)
open «un-hol» (embVNsmul embXNsmul)
theorem desc {M V P : Type} [AddCommGroup M] [AddCommGroup V] [AddCommGroup P] (f : M →+ V) (E : M →+ P)
    (Λ : AddSubgroup V) (hd : ∀ v, ∃ a, f a - v ∈ Λ) (hk : ∀ a, E a = 0 ↔ f a ∈ Λ) :
    ∃ η : V →+ P, (∀ a, η (f a) = E a) ∧ ∀ v, η v = 0 ↔ v ∈ Λ := by
  choose s hs using hd
  have h0 : ∀ a b, f a - f b ∈ Λ → E a = E b := fun a b h => sub_eq_zero.1 (by rw [← map_sub, hk, map_sub]; exact h)
  refine ⟨AddMonoidHom.mk' (fun v => E (s v)) fun v v' => ?_, fun a => h0 _ _ (hs _), fun v => ?_⟩
  · rw [← map_add]
    refine h0 _ _ ?_
    have e : f (s (v + v')) - f (s v + s v') = (f (s (v + v')) - (v + v')) - (f (s v) - v) - (f (s v') - v') := by
      rw [map_add]; abel
    rw [e]
    exact Λ.sub_mem (Λ.sub_mem (hs _) (hs _)) (hs _)
  · show E (s v) = 0 ↔ v ∈ Λ
    rw [hk]
    have e : v = f (s v) - (f (s v) - v) := by abel
    constructor
    · intro h; rw [e]; exact Λ.sub_mem h (hs v)
    · intro h
      have := Λ.add_mem (hs v) h
      rwa [sub_add_cancel] at this
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
  {x : GUa F} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {v₀ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem mark_ex [IsNoetherianRing T] (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀) (hθ : HeckeCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ}
    {g : v.X.A ⟶ u.X.A} (hn : HeckeCorrespondence.IsBaseChangeUpToBundles (ch.σ z).toRingHom u v g) :
    ∃ (e : _) (h : UnitarySimilitudeShimura.Unif v.X.f v.X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e)
      (μ : MiddleDegreeVanishing.SG.Mark c.D v.X v.ι v.u.pol i.t), LinearIndependent ℝ (fun j => lam j z) ∧ (∀ w, (pt h w).1 ≫ g = exz z w) ∧
      (∀ y, μ.η (twistedRationalEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector₂ y)))) ∧
      (∀ j, (μ.η ((i.n : ℚ)⁻¹ • c.D.e j)).1 = spm (algebraMap ℂ ℂ) ≫ (v.u.P j).1) ∧
      ∀ r, (μ.η (i.x r)).1 = spm (algebraMap ℂ ℂ) ≫ (v.Q r).1 := by
  obtain ⟨e, h, hl, hv⟩ := hF.fib z hz v.X g hn.1
  obtain ⟨μ₀, hμ₀⟩ := exists_mark_of_isLevelImageBy hθ
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  let jz : InfinitePlaceProductSpace F →ₗ[ℝ] (Fin c.D.g → ℂ) := LL (fun j => lam j z) ∘ₗ cr.toLinearMap
  let E : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ v.X.P ℂ := (pt h).comp (jz.toAddMonoidHom.comp archimedeanEmbeddingHom)
  have hE : ∀ a, E a = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector₂ a))) := fun _ => rfl
  have hk : ∀ a, E a = 0 ↔ twistedRationalEmbeddingHom c x a ∈ c.D.Λ.toAddSubgroup := fun a => by
    rw [hE, pt_zero, linearCombination_mem_span_iff hl]; exact cn.mem a
  obtain ⟨η, h1, h2⟩ := desc (twistedRationalEmbeddingHom c x) E c.D.Λ.toAddSubgroup cn.dens hk
  have hv' : ∀ a, (E a).1 ≫ g = secAt exz lam (cr (archimedeanEmbeddingVector₂ a)) z := fun a => hv _
  have hη : ∀ {a v'}, twistedRationalEmbedding c x a - v' ∈ c.D.Λ → η v' = E a := fun {a v'} ha => by
    rw [← h1 a]
    exact sub_eq_zero.1 (by rw [← map_sub, h2, ← neg_sub]; exact c.D.Λ.neg_mem ha)
  have fe : ∀ {P Q : v.X.P ℂ}, P.1 ≫ g = Q.1 ≫ g → P = Q := fun e =>
    Subtype.ext (fib_ext hn.1 (P_over _) (P_over _) e)
  have hm' : ∀ {m : ℕ} {y : c.D.V} {a}, m • y ∈ c.D.Λ → twistedRationalEmbedding c x a - y ∈ c.D.Λ → IsRat m (cr (archimedeanEmbeddingVector₂ a)) := fun {m y a} hy ha => by
    have h3 : twistedRationalEmbedding c x (m • a) ∈ c.D.Λ := by
      rw [embXNsmul]
      have := c.D.Λ.add_mem (c.D.Λ.smul_of_tower_mem m ha) hy
      rwa [smul_sub, sub_add_cancel] at this
    obtain ⟨b, hb⟩ := (cn.mem _).2 h3
    exact ⟨b, by rw [← hb, embVNsmul, map_nsmul]⟩
  refine ⟨e, h, ⟨η, fun b y => ?_, h2, fun P N hN hP => ?_, ?_⟩, hl, hv, fun y => h1 y, fun j => ?_, fun r => ?_⟩
  · obtain ⟨a, ha⟩ := cn.dens y
    have hb : twistedRationalEmbedding c x (fun j => (c.eO b : F) * a j) - b • y ∈ c.D.Λ := by
      rw [twistedRationalEmbedding_smul, ← smul_sub]; exact c.D.Λ.smul_mem b ha
    rw [hη ha, hη hb]
    apply fe
    rw [hv', orderActionOnPoints, Hom.app_val, Category.assoc, hn.2.1 b, ← Category.assoc, hv', cn.linAct hF hn₀ hθ b a hz]
  · obtain ⟨w, hw⟩ := pt_surj h P
    obtain ⟨t, rfl⟩ := (LL_bijective_of_linearIndependent hl).2 w
    have h3 : N • LL (fun j => lam j z) t ∈ Submodule.span ℤ (Set.range fun j => lam j z) := by
      rw [← pt_zero h, map_nsmul, hw, hP]
    rw [← map_nsmul, linearCombination_mem_span_iff hl] at h3
    obtain ⟨a, ha⟩ := h3
    obtain ⟨y, hy⟩ := cn.onto a
    have h4 : cr (archimedeanEmbeddingVector₂ ((N : ℚ)⁻¹ • y)) = t := by
      have : N • cr (archimedeanEmbeddingVector₂ ((N : ℚ)⁻¹ • y)) = N • t := by
        rw [ha, ← hy, ← map_nsmul, ← embVNsmul, nsmul_inv_natCast_smul₄ N hN]
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hN.ne' : (N : ℝ) ≠ 0) (by
        simpa [Nat.cast_smul_eq_nsmul] using this)
    exact ⟨twistedRationalEmbedding c x ((N : ℚ)⁻¹ • y), (h1 _).trans (by rw [hE, h4, hw])⟩
  · obtain ⟨ζ, hζ, hw⟩ := μ₀.weil
    refine ⟨ζ, hζ, fun m y y' hm hy hy' => ?_⟩
    obtain ⟨a, ha⟩ := cn.dens y
    obtain ⟨a', ha'⟩ := cn.dens y'
    have bc₀ : IsBC (ch.σ 0).toRingHom u.X v₀.X g₀ := by rw [ch.ctr]; exact hn₀.1
    have iso₀ : Nonempty (pb g₀ u.u.pol ≅ v₀.u.pol) :=
      (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn₀.2.2.1
    have iso₁ : Nonempty (pb g u.u.pol ≅ v.u.pol) :=
      (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn.2.2.1
    have e₀ : ∀ {a y}, twistedRationalEmbedding c x a - y ∈ c.D.Λ → (μ₀.η y).1 ≫ g₀ = secAt exz lam (cr (archimedeanEmbeddingVector₂ a)) 0 := fun {a y} ha => by
      rw [hμ₀, cn.val, eta_eq p₀.μ ha]
    exact weil_mv hF u.u.pol u.u.pol_isInvertible hm (hm' hy ha) (hm' hy' ha') h0 hz
      ⟨v₀.X, g₀, _, bc₀, iso₀, μ₀.η y, μ₀.η y', e₀ ha, e₀ ha'⟩
      ⟨v.X, g, _, hn.1, iso₁, η y, η y', by rw [hη ha]; exact hv' a, by rw [hη ha']; exact hv' a'⟩ (hw m y y' hm hy hy')
  · obtain ⟨a, ha⟩ := cn.dens ((i.n : ℚ)⁻¹ • c.D.e j)
    have hn' : 0 < i.n := by have := i.hn; omega
    have h3 := cn.pt_const hF ha hn' (u.u.P j) (u.u.P_torsion j) (v₀.u.P j).1 (hθ.2.2.2.1 j) (hn₀.2.2.2.1 j) hz
    have e1 : spm (algebraMap ℂ ℂ) ≫ (v.u.P j).1 = (v.u.P j).1 := by rw [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp]
    rw [hη ha, e1]
    exact fib_ext hn.1 (P_over _) (v.u.P j).2 ((hv' a).trans (h3.trans (hn.2.2.2.1 j).symm))
  · obtain ⟨a, ha⟩ := cn.dens (i.x r)
    have h3 := cn.pt_const hF ha i.hm (u.Q r) (u.Q_tors r) (v₀.Q r).1 (hθ.2.2.2.2 r) (hn₀.2.2.2.2 r) hz
    have e1 : spm (algebraMap ℂ ℂ) ≫ (v.Q r).1 = (v.Q r).1 := by rw [_root_.UnitaryShimuraModels.RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp]
    rw [hη ha, e1]
    exact fib_ext hn.1 (P_over _) (v.Q r).2 ((hv' a).trans (h3.trans (hn.2.2.2.2 r).symm))
end
end MarkingRealMap
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex Topology
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open MiddleDegreeVanishing.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum nonempty_polarizationRootDatum₂ PolarizationRootDatum.toInfiniteLevelPoint PolarizationRootDatum.isLevelImageBy_toInfiniteLevelPoint)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_surj)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
  {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} {ch : Chart T n σ₀}
  {x : GUa F} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)}
  {lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ} {cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC}
  {v₀ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {θ₀ : Hom p₀.X v₀.X} {g₀ : v₀.X.A ⟶ u.X.A}
theorem isUnit_discriminant_complex₃ (c : UnitarySimilitudeSetting F) : IsUnit (c.sC c.D.dis) := by
  refine Ne.isUnit fun h0 => ?_
  have h1 : c.D.dis = 0 := c.sC_inj (by rw [h0, map_zero])
  rw [MiddleDegreeVanishing.SG.Dat.dis, mul_eq_zero, Finset.prod_eq_zero_iff] at h1
  rcases h1 with h1 | ⟨j, -, h1⟩
  · exact c.D.dZ_ne_zero (by exact_mod_cast h1)
  · rw [Finset.prod_eq_zero_iff] at h1
    obtain ⟨j', hj, h1⟩ := h1
    exact (Finset.mem_erase.1 hj).1 (c.D.sep (sub_eq_zero.1 h1)).symm
theorem baseChange_of_objectBaseChange {σ : T →+* ℂ} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : v.X.A ⟶ u.X.A} (hn : HeckeCorrespondence.IsBaseChangeUpToBundles σ u v g) : u.IsNaiveObjectBaseChange₃ σ v g :=
  ⟨hn.1, hn.2.1, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2⟩
theorem kottwitz_condition_on_chart [IsNoetherianRing T] (h0 : v₀.Adm c.sC) (hn₀ : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀) {z} (hz : z ∈ Metric.ball 0 ch.r)
    {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : v.X.A ⟶ u.X.A} (hn : HeckeCorrespondence.IsBaseChangeUpToBundles (ch.σ z).toRingHom u v g) : MiddleDegreeVanishing.SG.KottwitzCondition₃ c.D c.sC v.X v.ι := by
  let _ : Algebra ℚ T := ((algebraMap ℂ T).comp (algebraMap ℚ ℂ)).toAlgebra
  let s : 𝓞 c.k →+* T := (algebraMap ℂ T).comp c.sC
  obtain ⟨C, hC, hA⟩ := MiddleDegreeVanishing.SG.admissible_locus_clopen c.k c.D i T s u ((isUnit_discriminant_complex₃ c).map (algebraMap ℂ T))
  have hs : ∀ σ : T →ₐ[ℂ] ℂ, σ.toRingHom.comp s = c.sC := fun σ => RingHom.ext fun a => σ.commutes _
  let f : Metric.ball (0 : Fin n → ℂ) ch.r → PrimeSpectrum T := fun z =>
    PrimeSpectrum.comap (ch.σ z.1).toRingHom (IsLocalRing.closedPoint ℂ)
  have hf : Continuous f := PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 (by
    rintro _ ⟨t, rfl⟩
    have : f ⁻¹' (PrimeSpectrum.basicOpen t : Set _) = (fun z => ch.σ z.1 t) ⁻¹' {0}ᶜ := by
      ext z
      simp [f, IsLocalRing.closedPoint]
    rw [this]
    exact isOpen_compl_singleton.preimage (continuous_chart_eval ch t))
  have hb := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have e0 : f ⟨0, hb⟩ ∈ C := by
    have := (hA ℂ σ₀.toRingHom v₀ g₀ (baseChange_of_objectBaseChange hn₀)).1 (by rw [hs]; exact h0)
    simpa only [f, ch.ctr] using this
  have e1 := (hC.preimage hf).eq_univ ⟨_, e0⟩
  have e2 : f ⟨z, hz⟩ ∈ C := by
    have : (⟨z, hz⟩ : Metric.ball (0 : Fin n → ℂ) ch.r) ∈ f ⁻¹' C := e1 ▸ Set.mem_univ _
    exact this
  have h3 : MiddleDegreeVanishing.SG.NaiveModuliObject₃.Adm ((ch.σ z).toRingHom.comp s) v := (hA ℂ (ch.σ z).toRingHom v g (baseChange_of_objectBaseChange hn)).2 e2
  rw [hs] at h3
  exact h3.1
theorem fib_pt [IsNoetherianRing T] (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀) (hθ : HeckeCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ}
    {g : v.X.A ⟶ u.X.A} (hn : HeckeCorrespondence.IsBaseChangeUpToBundles (ch.σ z).toRingHom u v g) :
    ∃ (e : _) (h : UnitarySimilitudeShimura.Unif v.X.f v.X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e)
      (μ : MiddleDegreeVanishing.SG.Mark c.D v.X v.ι v.u.pol i.t) (r : PolarizationRootDatum v μ) (hk : MiddleDegreeVanishing.SG.KottwitzCondition₃ c.D c.sC v.X v.ι),
      LinearIndependent ℝ (fun j => lam j z) ∧ (∀ w, (pt h w).1 ≫ g = exz z w) ∧
      (∀ y, μ.η (twistedRationalEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector₂ y)))) ∧ HeckeCorrespondence.IsLevelImageBy i (r.toInfiniteLevelPoint hk) v (Hom.id v.X) := by
  obtain ⟨e, h, μ, hl, hv, hη, h1, h2⟩ := mark_ex cn hF hn₀ hθ hz hn
  have hA : v₀.Adm c.sC := ((MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ c.k c.D ℂ c.sC i (isUnit_discriminant_complex₃ c)).1 v₀).2 ⟨p₀, θ₀, hθ⟩
  have hk := kottwitz_condition_on_chart hA hn₀ hz hn
  obtain ⟨r⟩ := nonempty_polarizationRootDatum₂ (s := c.sC) _root_.UnitaryShimuraModels.bcEx_holds v hk μ h1 h2
  exact ⟨e, h, μ, r, hk, hl, hv, hη, r.isLevelImageBy_toInfiniteLevelPoint hk h1 h2⟩
def fibreRealEquiv (cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)) {lam' : Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : LinearIndependent ℝ lam') :
    InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ) := cr.trans (LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent hl))
theorem fibreRealEquiv_apply₂ {lam' : Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : LinearIndependent ℝ lam') (v : InfinitePlaceProductSpace F) :
    fibreRealEquiv cr hl v = LL lam' (cr v) := rfl
theorem markingRealPresentation_fibreRealEquiv₂ (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) {z} {X : AbS ℂ c.D.g} {η : c.D.V →+ X.P ℂ} {e}
    {h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g (Submodule.span ℤ (Set.range fun j => lam j z)) e} (hl : LinearIndependent ℝ (fun j => lam j z))
    (hη : ∀ y, η (twistedRationalEmbedding c x y) = pt h (LL (fun j => lam j z) (cr (archimedeanEmbeddingVector₂ y)))) : MarkingRealPresentation c x η h (fibreRealEquiv cr hl) := by
  refine ⟨fun y => ?_, fun w hw => ?_, hη⟩
  · rw [fibreRealEquiv_apply₂, linearCombination_mem_span_iff hl]; exact cn.mem y
  · obtain ⟨t, rfl⟩ := (LL_bijective_of_linearIndependent hl).2 w
    obtain ⟨a, rfl⟩ := (linearCombination_mem_span_iff hl t).1 hw
    obtain ⟨y, hy⟩ := cn.onto a
    exact ⟨y, by rw [fibreRealEquiv_apply₂, hy]⟩
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open MiddleDegreeVanishing.SG.Lvc (eta_eq)
open MiddleDegreeVanishing.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum PolarizationRootDatum.toInfiniteLevelPoint)
open _root_.UnitaryShimuraModels.Lvc (app_inj)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F}
theorem smul_twistedRationalEmbedding_mul (x : GUa F) (δ : c.D.G) (a : UnitaryLift.EvenUnitaryIndex 2 → F) : δ • twistedRationalEmbedding c (x * c.eG δ) a = twistedRationalEmbedding c x a := by
  apply c.eV.injective
  rw [c.groupEquiv_smul]
  simp only [twistedRationalEmbedding, AddEquiv.apply_symm_apply]
  rw [mulVec_mulVec, _root_.mul_inv_rev]
  have e : (c.eG δ).1.val * ((c.eG δ)⁻¹ * x⁻¹ : GUa F).1.val = (x⁻¹ : GUa F).1.val := by
    show (c.eG δ).1.val * (((c.eG δ)⁻¹ : GUa F).1.val * (x⁻¹ : GUa F).1.val) = _
    rw [← Matrix.mul_assoc, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact Matrix.one_mul _
  rw [e]
theorem uniformised_of_markingRealPresentation {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)} {e}
    {h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e} {jR : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin c.D.g → ℂ)} (r : MarkingRealPresentation c x p.μ.η h jR)
    (hJ : ∀ v, jR (frameComplexStructureAction Z v) = -(I • jR v)) : IsUniformisedBy₄ c p Z x :=
  ⟨Γ, e, jR, h, hJ, r.mem, r.onto, fun y => (congrArg Subtype.val (r.eta y)).trans (pt_val h _)⟩
theorem app_id {X : AbS ℂ c.D.g} (x : X.P ℂ) : Hom.app (Hom.id X) _ x = x :=
  Subtype.ext (by rw [Hom.app_val]; exact Category.comp_id _)
theorem exists_complex_baseChange {i : MiddleDegreeVanishing.SG.Lev c.D} {T : Type} [CommRing T] (σ : T →+* ℂ) (u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) :
    ∃ (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : v.X.A ⟶ u.X.A), HeckeCorrespondence.IsBaseChangeUpToBundles σ u v g := by
  obtain ⟨v, g, bc⟩ := (MiddleDegreeVanishing.SG.Done.object_baseChange_holds₂ c.k c.D T ℂ σ).1 i u
  exact ⟨v, g, bc.1, bc.2.1, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).2 bc.2.2.1, bc.2.2.2.1, bc.2.2.2.2⟩
theorem smul_cancel {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (hm : 0 < m) {a b : V} (h : m • a = m • b) : a = b :=
  smul_right_injective _ (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0) (by simpa [Nat.cast_smul_eq_nsmul] using h)
variable {i : MiddleDegreeVanishing.SG.Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T] {e : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} 
theorem period_complexStructure_eq_frame (ue : UniformisationExists₃) (hU : UnitaryLift.Unr F) {ch : Chart T e σ₀} {x : GUa F} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} [IsNoetherianRing T]
    {exz : (Fin e → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ u.X.A)} {lam : Fin (2 * c.D.g) → (Fin e → ℂ) → Fin c.D.g → ℂ}
    {cr : InfinitePlaceProductSpace F ≃ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)} {p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {v₀ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {θ₀ : Hom p₀.X v₀.X}
    {g₀ : v₀.X.A ⟶ u.X.A} (cn : PeriodCoordinateData x exz lam cr p₀ v₀ θ₀ g₀) (hF : FamilyPeriodData u.X ch.r ch.σ exz lam)
    (hn₀ : HeckeCorrespondence.IsBaseChangeUpToBundles σ₀.toRingHom u v₀ g₀) (hθ : HeckeCorrespondence.IsLevelImageBy i p₀ v₀ θ₀) {z} (hz : z ∈ Metric.ball 0 ch.r) :
    ∃ Z : UniformisedCompactification.Frame₃ F, (∀ w, IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det) ∧
      ∀ v, LL (fun j => lam j z) (cr (frameComplexStructureAction Z v)) = -(I • LL (fun j => lam j z) (cr v)) := by
  obtain ⟨v, g, nb⟩ := exists_complex_baseChange (ch.σ z).toRingHom u
  obtain ⟨e₁, h, μ, r, hk, hl, hv, hη, hlv⟩ := fib_pt cn hF hn₀ hθ hz nb
  have rp := markingRealPresentation_fibreRealEquiv₂ cn (η := r.ν.η) (h := h) hl fun y => (r.hν _).trans (hη y)
  obtain ⟨Z₁, x₁, hZ₁, Γ₁, e₂, jR₁, U₁, hJ₁, hm₁, ho₁, he₁⟩ := ue F c (r.toInfiniteLevelPoint hk) hU
  have r₁ : MarkingRealPresentation c x₁ r.ν.η (X := v.X) U₁ jR₁ := ⟨hm₁, ho₁, fun y => Subtype.ext ((he₁ y).trans (pt_val U₁ _).symm)⟩
  exact jform UnitarySimilitudeShimura.un0 rp r₁ r.ν.ker hZ₁ hJ₁
end
end MarkingRealMap
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open _root_.UnitaryShimuraModels (AbS Sp spm Chart DifferentialInducesHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL LL_bijective_of_linearIndependent linearCombination_mem_span_iff fib_ext P_over)
open MiddleDegreeVanishing.SG.Lvc (eta_eq)
open MiddleDegreeVanishing.SG.Lvc.PolarizationRootMarking (PolarizationRootDatum PolarizationRootDatum.toInfiniteLevelPoint)
open _root_.UnitaryShimuraModels.Lvc (app_inj)
open _root_.UnitaryShimuraModels.Un (pt pt_val pt_zero pt_eq_iff add_zero ex_ind)
open «un-hol» (embVNsmul embXNsmul)
open MarkingRealMap
theorem uniformisedHolomorphicIsogeny_of_exists (ue : UniformisationExists₃) : UniformisedHolomorphicIsogeny := by
  intro F _ _ _ c i T _ _ _ e _ σ₀ u u' φ m δ Z₀ x₀ p₀ p₀' v₀ v₀' g₀ g₀' φ₀ hU hm hZ hu hu' hb hb' hc hA
  have un0 := UnitarySimilitudeShimura.un0
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch₁, exz, lam, exz', lam', hF, hF'⟩ := pair (n := e) _root_.UnitaryShimuraModels.Done.per u.X u'.X σ₀
  obtain ⟨θ₀, θ₀', hL, hL', hA'⟩ := hA
  obtain ⟨cr, cn, A, jR₀, hc₁, hJ⟩ := cen_ex un0 hF hb hL hu
  obtain ⟨cr', cn', -, -, -, -⟩ := cen_ex un0 hF' hb' hL' hu'
  have hT : ∀ a, ∀ z ∈ Metric.ball 0 ch₁.r, secAt exz lam (cr (archimedeanEmbeddingVector₂ a)) z ≫ Hom.m φ = secAt exz' lam' (cr' (archimedeanEmbeddingVector₂ (m • a))) z :=
    fun a z hz => by
      obtain ⟨N, hN, h1, -⟩ := cn.isRat a
      obtain ⟨N', hN', h2, -⟩ := cn'.isRat (m • a)
      refine sc_hom hF hF' φ hN hN' h1 h2 ?_ hz
      have e1 := hA' (twistedRationalEmbedding c (x₀ * c.eG δ) a)
      rw [smul_twistedRationalEmbedding_mul] at e1
      rw [cn.val, cn'.val, embXNsmul, ← e1, Hom.app_val φ₀, Category.assoc, Category.assoc, hc]
  have hLam : ∀ l ∈ c.D.Λ, m • δ⁻¹ • l ∈ c.D.Λ := fun l hl => by
    have h1 := hA' (δ⁻¹ • l)
    have := hL'.1
    rw [smul_inv_smul, (p₀.μ.ker _).2 hl, map_zero, map_zero] at h1
    exact (p₀'.μ.ker _).1 ((map_eq_zero_iff _ (app_inj θ₀' _)).1 h1.symm)
  have hind : ∀ z ∈ Metric.ball 0 ch₁.r, LinearIndependent ℝ fun j => lam j z := fun z hz => by
    obtain ⟨Y, gA, hY⟩ := _root_.UnitaryShimuraModels.bcEx_holds T ℂ (ch₁.σ z).toRingHom c.D.g u.X
    obtain ⟨-, -, hl, -⟩ := hF.fib z hz Y gA hY
    exact hl
  obtain ⟨r, w, hr, hrR, hwc, hw0, hw⟩ := frame_ex ch₁.pos hF.cont cr hZ hind
    (fun z hz => period_complexStructure_eq_frame ue hU cn hF hb hL hz) (fun v => by rw [hc₁, hc₁, hJ, map_neg, map_smul])
  obtain ⟨ch, e1, e2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T e σ₀ ch₁ r hr hrR
  refine ⟨ch, w, by rwa [e1], ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], ?_⟩, fun z hz => ?_⟩
  · rw [hw0]; funext w'; simp [UniformisedCompactification.changeFrame₃]
  rw [e1] at hz
  have hz₁ : z ∈ Metric.ball 0 ch₁.r := Metric.ball_subset_ball hrR hz
  obtain ⟨hneg, hJz⟩ := hw z hz
  refine ⟨hneg, fun v v' g g' φ' hn hn' hcm => ?_⟩
  rw [e2] at hn hn'
  obtain ⟨eh, h, μ, rt, hk, hl, hv, hη, hlv⟩ := fib_pt cn hF hb hL hz₁ hn
  obtain ⟨eh', h', μ', rt', hk', hl', hv', hη', hlv'⟩ := fib_pt cn' hF' hb' hL' hz₁ hn'
  have rp := markingRealPresentation_fibreRealEquiv₂ cn (η := rt.ν.η) (h := h) hl fun y => (rt.hν _).trans (hη y)
  have rp' := markingRealPresentation_fibreRealEquiv₂ cn' (η := rt'.ν.η) (h := h') hl' fun y => (rt'.hν _).trans (hη' y)
  obtain ⟨Tm, hTm⟩ := ex_ind h h' un0 φ'
  have hTa : ∀ a, Tm (fibreRealEquiv cr hl (archimedeanEmbeddingVector₂ a)) - m • fibreRealEquiv cr' hl' (archimedeanEmbeddingVector₂ a) = 0 := fun a => by
    let f : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) := (Tm.toAddMonoidHom.comp ((fibreRealEquiv cr hl).toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingHom)) -
      m • ((fibreRealEquiv cr' hl').toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingHom)
    refine add_zero h'.lat f (fun a => ?_) a
    show Tm (fibreRealEquiv cr hl (archimedeanEmbeddingVector₂ a)) - m • fibreRealEquiv cr' hl' (archimedeanEmbeddingVector₂ a) ∈ _
    rw [← pt_eq_iff h', ← hTm, ← map_nsmul, ← embVNsmul]
    refine Subtype.ext (fib_ext hn'.1 (P_over _) (P_over _) ?_)
    rw [Hom.app_val, Category.assoc, hcm, ← Category.assoc, hv, hv']
    exact hT a z hz₁
  have hTu : ∀ t, Tm (fibreRealEquiv cr hl t) = m • fibreRealEquiv cr' hl' t := fun t =>
    ext_real rp (f := (Tm.restrictScalars ℝ) ∘ₗ (fibreRealEquiv cr hl).toLinearMap) (f' := m • (fibreRealEquiv cr' hl').toLinearMap)
      (fun a => sub_eq_zero.1 (hTa a)) t
  have hJ' : ∀ t, fibreRealEquiv cr' hl' (frameComplexStructureAction (w z) t) = -(I • fibreRealEquiv cr' hl' t) := fun t => smul_cancel hm (by
    rw [← hTu]
    show Tm (LL _ (cr (frameComplexStructureAction (w z) t))) = _
    rw [hJz, map_neg, map_smul]
    show -(I • Tm (fibreRealEquiv cr hl t)) = _
    rw [hTu, smul_neg, smul_comm])
  refine ⟨rt.toInfiniteLevelPoint hk, rt'.toInfiniteLevelPoint hk', uniformised_of_markingRealPresentation (p := rt.toInfiniteLevelPoint hk) rp hJz, uniformised_of_markingRealPresentation (p := rt'.toInfiniteLevelPoint hk') rp' hJ', Hom.id _, Hom.id _, hlv, hlv',
    fun y => ?_⟩
  obtain ⟨a, ha⟩ := cn.dens (δ • y)
  have h1 : twistedRationalEmbedding c (x₀ * c.eG δ) (m • a) - m • y ∈ c.D.Λ := by
    have h2 := hLam _ ha
    rw [← smul_twistedRationalEmbedding_mul x₀ δ a, ← smul_sub, inv_smul_smul, smul_sub] at h2
    rwa [embXNsmul]
  have e3 : rt.ν.η (δ • y) = rt.ν.η (twistedRationalEmbedding c x₀ a) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, rt.ν.ker, ← neg_sub]
    exact c.D.Λ.neg_mem ha
  have e4 : rt'.ν.η (m • y) = rt'.ν.η (twistedRationalEmbedding c (x₀ * c.eG δ) (m • a)) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, rt'.ν.ker, ← neg_sub]
    exact c.D.Λ.neg_mem h1
  show Hom.app φ' _ (Hom.app (Hom.id v.X) _ (rt.ν.η (δ • y))) = Hom.app (Hom.id v'.X) _ (rt'.ν.η (m • y))
  rw [app_id, app_id, e3, e4, rp.eta, rp'.eta, hTm, embVNsmul, map_nsmul, ← sub_eq_zero.1 (hTa a)]
end
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
open MiddleDegreeVanishing.SG.Done
theorem uniformisationExists_holds₄ : UniformisationExists₃ := uniformisationExists_of_landherr landherr_rank_four UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un entry
theorem uniformisationSurjective_holds₄ : UniformisationSurjective₄ := unSurj UnitarySimilitudeShimura.un
theorem uniformisationRelationIff_holds₂ : UnIff := unIff' UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un
theorem existsCMPoint_holds : ExistsCMPoint := cmPt uniformisationSurjective_holds₄ UnitarySimilitudeShimura.un0
theorem locEnd_holds : LocEnd := locEnd
theorem isCorrU_of (ob : MiddleDegreeVanishing.HeckeCorrespondence.ObjAt) : IsHeckeCorrespondenceComplex := isCorrU (uniformisedHolomorphicIsogeny_of_exists uniformisationExists_holds₄) uniformisationRelationIff_holds₂ uniformisationSurjective_holds₄ uniformisationExists_holds₄ ob
theorem uniformisationHolomorphicLifts_holds : UniformisationHolomorphicLifts := unHol _root_.UnitaryShimuraModels.Done.per object_baseChange_holds₂ uniformisationExists_holds₄ uniformisationSurjective_holds₄ uniformisationRelationIff_holds₂ entry levelStructureCalculus_holds₃ presOf presCmp
theorem shimura_smooth_holds : SmU := shimura_smooth_of_orbitDense_of_invarianceOfDomain ⟨shEx, heckeMapEtale_of MiddleDegreeVanishing.SG.main_heckeMapsOverField, levelStructureCalculus_holds₃, entry, relCalc, uniformisationExists_holds₄, uniformisationSurjective_holds₄, uniformisationRelationIff_holds₂,
  uniformisationHolomorphicLifts_holds⟩ orbDense UniformisedCohomology.invDom
theorem hermitianDomainQuotientInputs_holds : HermitianDomainQuotientInputs := vbU uniformisationRelationIff_holds₂ uniformisationSurjective_holds₄ uniformisationExists_holds₄ entry levelStructureCalculus_holds₃ relCalc (localUniformisation_of_lifts_of_relation_of_smooth uniformisationHolomorphicLifts_holds uniformisationRelationIff_holds₂ shimura_smooth_holds)
theorem orb_holds₃ : Orb := orb hermitianDomainQuotientInputs_holds uniformisationRelationIff_holds₂ uniformisationExists_holds₄
end MiddleDegreeVanishing
end
end
