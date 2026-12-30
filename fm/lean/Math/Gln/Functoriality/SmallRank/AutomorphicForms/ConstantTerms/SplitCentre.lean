import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SphericalEigenvector
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AnnihilatingPolynomials
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.B
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (Blocks IntegralGLSubgroup dg zBlk qv unif)
open SymplecticTransfer.HeckeIntegralRelation (levi_scalar borel_exists_leviComponent_unitriangular_mul_diag zB)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct jG jG_tG_eq_self eR eC eV adeleRingProduct_ext adele_ext_of_components)
open LocalHarmonicAnalysis.NumberFieldFlath (cA cA_jF_eq_self cA_jF_eq_one_of_ne isLocalProductRight_finitePlace)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL scA aI pj tG dK)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {l : Lev n}
section alg
variable (l) (A : Type) [CommRing A]
def sL (i : Fin l.β.r) : GL (l.β.B i) A →* GL (Fin (l.m i)) A :=
  Units.map (Matrix.reindexAlgEquiv A A (l.e i).toEquiv).toMulEquiv.toMonoidHom
variable {l A}
theorem r_val (i) (g : GL (Fin (l.m i)) A) (a b) : (l.r A i g).val a b = g.val (l.e i a) (l.e i b) := rfl
theorem r_s (i) (g : GL (l.β.B i) A) : l.r A i (sL l A i g) = g := by
  ext a b; rw [r_val]; simp [sL]
theorem det_s (i) (g : GL (l.β.B i) A) : (sL l A i g).val.det = g.val.det := det_submatrix_equiv_self (l.e i).toEquiv.symm _
theorem r_scalar (i) (z : Aˣ) : l.r A i (GeneralLinearGroup.scalar _ z) = GeneralLinearGroup.scalar _ z := by
  ext a b; rw [r_val]; simp [diagonal_apply]
theorem r_cont [TopologicalSpace A] (i) : Continuous (l.r A i) :=
  Continuous.units_map _ (continuous_id.matrix_reindex _ _)
instance (i) : Nonempty (Fin (l.m i)) := let ⟨a, h⟩ := l.β.surj i; ⟨l.e i ⟨a, h⟩⟩
end alg
theorem glAdelesToGL_injective {ι : Type} [Fintype ι] [DecidableEq ι] : Function.Injective (jG : AutomorphicRepresentationsGL.GA K ι → _) :=
  Function.LeftInverse.injective LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self
def InParabolicWithLeviPart (l : Lev n) (y : ∀ i, GLAdeles K (l.m i)) (p : GLAdeles K n) : Prop := l.β.HasLeviComponent (fun i => l.r _ i (jG (y i))) (jG p)
theorem InParabolicWithLeviPart.mul {y y' : ∀ i, GLAdeles K (l.m i)} {p p'} (h : InParabolicWithLeviPart l y p) (h' : InParabolicWithLeviPart l y' p') : InParabolicWithLeviPart l (y * y') (p * p') := by
  have := Blocks.HasLeviComponent.mul h h'
  rw [← map_mul] at this
  unfold InParabolicWithLeviPart
  simp only [Pi.mul_apply, map_mul] at this ⊢
  exact this
theorem InParabolicWithLeviPart.inv {y : ∀ i, GLAdeles K (l.m i)} {p} (h : InParabolicWithLeviPart l y p) : InParabolicWithLeviPart l y⁻¹ p⁻¹ := by
  have := Blocks.HasLeviComponent.inv h
  unfold InParabolicWithLeviPart
  simp only [Pi.inv_apply, map_inv]
  exact this
def eU (t : ℝ) : (AdeleRingProduct K)ˣ := LocalHarmonicAnalysis.FlathNumberField.eU t
theorem glAdelesToGL_splitCentre_eq_scalar {m : ℕ} (t : ℝ) : jG (scA (aI t) : GLAdeles K m) = GeneralLinearGroup.scalar _ (eU t) := by
  refine Units.ext (Matrix.ext fun a b => adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_)
  · show (GeneralLinearGroup.scalar _ _).val a b = _
    by_cases h : a = b <;> simp [h, aI, eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, eR]
  · show (GeneralLinearGroup.scalar _ _).val a b = _
    by_cases h : a = b <;> simp [h, aI, eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, eC]
  · show (GeneralLinearGroup.scalar _ _).val a b = _
    by_cases h : a = b <;> simp [h, aI, eU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA]
theorem expIdele_add (s t : ℝ) : (eU (s + t) : (AdeleRingProduct K)ˣ) = eU s * eU t := Units.ext (LocalHarmonicAnalysis.FlathNumberField.e_add s t)
variable (K l) in
def SplitCentreHom : Multiplicative (Fin l.β.r → ℝ) →* GLAdeles K n := MonoidHom.mk'
  (fun t => LocalHarmonicAnalysis.FlathNumberField.tG (dg fun a => eU (t.toAdd (l.β.blk a)))) fun s t => glAdelesToGL_injective (by
    rw [map_mul jG, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self, ← SymplecticTransfer.diagonalGL_mul₂]
    exact congrArg dg (funext fun a => expIdele_add _ _))
theorem jG_splitCentre_eq_dg (t) : jG (SplitCentreHom K l t) = dg fun a => eU (t.toAdd (l.β.blk a)) := jG_tG_eq_self _
theorem continuous_leviSplitCentre : Continuous fun z => SplitCentreHom K l (.ofAdd z) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isInducing.continuous_iff]
  simp only [Function.comp_def, jG_splitCentre_eq_dg]
  exact SymplecticTransfer.continuous_diagonalGL₂.comp (continuous_pi fun a => (Units.continuous_iff (f := eU).2
    ⟨LocalHarmonicAnalysis.FlathNumberField.e_cont, LocalHarmonicAnalysis.FlathNumberField.e_cont.comp continuous_neg⟩).comp (continuous_apply _))
theorem cA_splitCentre_eq_one (v : Pl K) (t) : cA v (SplitCentreHom K l t) = 1 := by
  have : (SplitCentreHom K l t).2 = 1 := (SymplecticTransfer.map_diagonalGL₂ _ _).trans ((congrArg dg (funext fun a => Units.ext rfl)).trans SymplecticTransfer.diagonalGL_one₃)
  exact (congrArg (AutomorphicRepresentationsGL.Loc.cp v) this).trans (map_one _)
theorem inParabolicWithLeviPart_splitCentre (t) : InParabolicWithLeviPart l (fun i => scA (aI (t.toAdd i))) (SplitCentreHom K l t) := by
  unfold InParabolicWithLeviPart
  simp only [glAdelesToGL_splitCentre_eq_scalar, r_scalar, jG_splitCentre_eq_dg]
  rw [← levi_scalar (β := l.β) fun i => eU (t.toAdd i)]
  exact Blocks.hasLeviComponent_levi _
theorem hasLeviComponent_conj_splitCentre (t) (y : L1 K l) (p) (h : HasLeviComponent₂ l y p) : HasLeviComponent₂ l y (SplitCentreHom K l t * p * (SplitCentreHom K l t)⁻¹) := by
  have := ((inParabolicWithLeviPart_splitCentre t).mul (y' := fun i => (y i).1) h).mul (inParabolicWithLeviPart_splitCentre t).inv
  have e : ((fun i => scA (aI (t.toAdd i))) * (fun i => (y i).1) * (fun i => scA (aI (t.toAdd i)))⁻¹ :
      ∀ i, GLAdeles K (l.m i)) = fun i => (y i).1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [AutomorphicRepresentationsGL.adelicScalar_comm, mul_inv_cancel_right]
  rw [e] at this
  exact this
theorem keyQ {y : ∀ i, GLAdeles K (l.m i)} {p} (h : InParabolicWithLeviPart l y p) :
    ∃ p', HasLeviComponent₂ l (fun i => pj (y i)) p' ∧ p = p' * SplitCentreHom K l (.ofAdd fun i => tG (y i)) := by
  refine ⟨p * (SplitCentreHom K l (.ofAdd fun i => tG (y i)))⁻¹, ?_, by simp⟩
  have := h.mul (inParabolicWithLeviPart_splitCentre (.ofAdd fun i => tG (y i))).inv
  have e : (y * (fun i => scA (aI (tG (y i))))⁻¹ : ∀ i, GLAdeles K (l.m i)) = fun i => (pj (y i)).1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [mul_inv_eq_iff_eq_mul, ← AutomorphicRepresentationsGL.adelicScalar_comm, AutomorphicRepresentationsGL.adelicScalar_mul_normOneProj]
  simp only [toAdd_ofAdd] at this
  rw [e] at this
  exact this
theorem glAdelesToGL_localEmbedding_val {m : ℕ} (v : Pl K) (g : GL (Fin m) (Fv K v)) (a b) : (jG (finitePlaceEmbeddingGL v g)).val a b =
    (if a = b then 1 else 0, AutomorphicRepresentationsGL.upd v (if a = b then 1 else 0) (g.val a b)) := by
  refine adeleRingProduct_ext (fun w => ?_) (fun w => ?_) rfl
  · show (1 : Matrix _ _ ℝ) a b = _
    by_cases h : a = b <;> simp [h, eR, one_apply]
  · show (1 : Matrix _ _ ℂ) a b = _
    by_cases h : a = b <;> simp [h, eC, one_apply]
theorem inParabolicWithLeviPart_localEmbedding {v : Pl K} {g : ∀ i, GL (Fin (l.m i)) (Fv K v)} {p} (h : l.β.HasLeviComponent (fun i => l.r _ i (g i)) p) :
    InParabolicWithLeviPart l (fun i => finitePlaceEmbeddingGL v (g i)) (finitePlaceEmbeddingGL v p) := by
  refine ⟨fun a b hab => ?_, fun i a b => ?_⟩
  · have : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
    rw [glAdelesToGL_localEmbedding_val, h.1 a b hab, if_neg this, if_neg this]
    refine Prod.ext rfl (AutomorphicRepresentationsGL.ext_ev fun w => ?_)
    by_cases e : w = v
    · subst e; simp [AutomorphicRepresentationsGL.ev_update_self]
    · simp [AutomorphicRepresentationsGL.ev_update_ne e]
  · rw [r_val, glAdelesToGL_localEmbedding_val, glAdelesToGL_localEmbedding_val, h.2, r_val]
    simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff]
theorem inParabolicWithLeviPart_localEmbedding_block {v : Pl K} {g : ∀ i, GL (l.β.B i) (Fv K v)} {p} (h : l.β.HasLeviComponent g p) :
    InParabolicWithLeviPart l (fun i => finitePlaceEmbeddingGL v (sL l _ i (g i))) (finitePlaceEmbeddingGL v p) := inParabolicWithLeviPart_localEmbedding (by simpa only [r_s] using h)
theorem mul_localEmbedding_comm_of_component_eq_one {v : Pl K} {w : GLAdeles K n} (h : cA v w = 1) (g) : w * finitePlaceEmbeddingGL v g = finitePlaceEmbeddingGL v g * w := (isLocalProductRight_finitePlace v).comm ⟨w, h⟩ g
theorem logDet_localEmbedding₂ {m : ℕ} (v : Pl K) (g : GL (Fin m) (Fv K v)) :
    tG (finitePlaceEmbeddingGL v g) = Real.log ‖g.val.det‖ / (Fintype.card (Fin m) * dK K) := by
  rw [tG, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]; rfl
theorem z_act (B : SymplecticTransfer.URep (L1 K l))
    (schur : ∀ y ∈ Subgroup.center (L1 K l), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) (v : Pl K) (i) (k : ℕ) :
    ∃ (c : ℂ) (y : L1 K l) (p : GLAdeles K n), c ≠ 0 ∧ (∀ x, B.ρ y x = c • x) ∧ HasLeviComponent₂ l y p ∧
      finitePlaceEmbeddingGL v (zBlk l.β v i ^ k) = p * SplitCentreHom K l (.ofAdd (Pi.single i (-(k * (Real.log (qv v) / dK K))))) := by
  let g : ∀ j, GL (Fin (l.m j)) (Fv K v) := fun j => GeneralLinearGroup.scalar _ ((if j = i then unif v else 1) ^ k)
  have h1 : l.β.HasLeviComponent (fun j => l.r _ j (g j)) (zBlk l.β v i ^ k) := by
    rw [← levi_centralBlock, ← map_pow]
    convert Blocks.hasLeviComponent_levi (zB l.β v i ^ k) using 1
    funext j
    rw [r_scalar, map_pow]; rfl
  obtain ⟨p, hp, e⟩ := keyQ (inParabolicWithLeviPart_localEmbedding h1)
  obtain ⟨c, hc⟩ := schur (fun j => pj (finitePlaceEmbeddingGL v (g j))) (Subgroup.mem_center_iff.2 fun y => funext fun j => by
    show y j * pj _ = pj _ * y j
    rw [← AutomorphicRepresentationsGL.normOneProj_coe (y j), ← AutomorphicRepresentationsGL.normOneProj_mul, ← AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.Loc.jF_scalar_eq_scA_jI, AutomorphicRepresentationsGL.adelicScalar_comm])
  refine ⟨c, _, p, fun h0 => ?_, hc, hp, e.trans ?_⟩
  · have := B.nontriv
    obtain ⟨x, hx⟩ := exists_ne (0 : B.E)
    exact hx ((B.ρ _).injective (by rw [hc, h0, zero_smul, map_zero]))
  · congr 3
    funext j
    rw [logDet_localEmbedding₂]
    by_cases h : j = i
    · subst h
      have h2 : (l.m j : ℝ) ≠ 0 := by simpa using Fintype.card_ne_zero (α := Fin (l.m j))
      have h3 : (dK K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 AutomorphicRepresentationsGL.dK_pos.ne'
      simp [g, SymplecticTransfer.norm_unif]
      field_simp
    · simp [g, h]
theorem iwasawa_decomposition_two_places (l : Lev n) {v v' : Pl K} (hv : v ≠ v') (g : GLAdeles K n) :
    ∃ y p t g₀, (cA v g₀ = 1 ∧ cA v' g₀ = 1) ∧ ∃ k ∈ IntegralGLSubgroup v (Fin n), ∃ k' ∈ IntegralGLSubgroup v' (Fin n), HasLeviComponent₂ l y p ∧
        g = p * SplitCentreHom K l t * g₀ * (finitePlaceEmbeddingGL v k * finitePlaceEmbeddingGL v' k') := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL (cA v g)
  obtain ⟨u', μ', k', hk', hu', e'⟩ := SymplecticTransfer.iwasawa_GL (cA v' g)
  obtain ⟨m, hl⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := l.β) hu fun i => unif v ^ μ i
  obtain ⟨m', hl'⟩ := borel_exists_leviComponent_unitriangular_mul_diag (β := l.β) hu' fun i => unif v' ^ μ' i
  obtain ⟨p, hp, e2⟩ := keyQ ((inParabolicWithLeviPart_localEmbedding_block hl).mul (inParabolicWithLeviPart_localEmbedding_block hl'))
  generalize Multiplicative.ofAdd _ = t at e2
  refine ⟨_, p, t, (p * SplitCentreHom K l t)⁻¹ * g * (finitePlaceEmbeddingGL v k * finitePlaceEmbeddingGL v' k')⁻¹, ?_, k, hk, k', hk', hp,
    by rw [mul_assoc (p * _), inv_mul_cancel_right, mul_inv_cancel_left]⟩
  rw [← e2]
  simp only [map_mul (cA _), map_inv, e, e', cA_jF_eq_self, cA_jF_eq_one_of_ne hv, cA_jF_eq_one_of_ne hv.symm]
  simp [SymplecticTransfer.tμ, mul_assoc]
end UnitaryConverseTheorem.B
