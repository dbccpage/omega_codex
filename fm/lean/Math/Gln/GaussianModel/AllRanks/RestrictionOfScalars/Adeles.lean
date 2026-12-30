import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.AdelicExtension
import Gln.GaussianModel.Ramanujan.Automorphic.AdelicGroups

noncomputable section
namespace Grand
open Module Matrix NumberField NumberField.mixedEmbedding 𝔸 Topology MeasureTheory
open GaussianFoundations.Ideles (Adele Idele arch)
open RamanujanBound.Cusp (GA global compArch)

variable (n : ℕ) [HasField n]

def adeleInclusion : 𝔸 →+* Adele (Fld n) := (Restrict.adeleMap₂ (algebraMap ℚ (Fld n))).comp toAdele.toRingHom
theorem adeleInclusion_eq (x) : adeleInclusion n x = Restrict.adeleMap₂ (algebraMap ℚ (Fld n)) (toAdele x) := rfl
@[fun_prop] theorem continuous_adeleInclusion : Continuous (adeleInclusion n) := (Restrict.continuous_adeleMap₂ _).comp continuous_toAdele
@[simp] theorem arch_adeleInclusion (x) : arch (adeleInclusion n x) = algebraMap ℝ _ x.1 := Restrict.arch_adeleMap₂ _ (arch_toAdele x)

attribute [irreducible] adeleInclusion

theorem exists_adeleCoordEquiv : ∃ e : Adele (Fld n) ≃ₜ+ (Fin (fdeg n) → 𝔸), ∀ u, e.symm u = ∑ a, adeleInclusion n (u a) * algebraMap (Fld n) _ (fieldBasis n a) := by
  obtain ⟨e, h, -⟩ := Restrict.exists_adeleCoords (fieldBasis n)
  refine ⟨e.trans ⟨.piCongrRight fun _ => toAdele.symm.toAddEquiv, continuous_pi fun a => continuous_toAdele_symm.comp (continuous_apply a),
    continuous_pi fun a => continuous_toAdele.comp (continuous_apply a)⟩, fun u => ?_⟩
  simp only [adeleInclusion_eq]; exact h _

@[irreducible] def adeleCoordEquiv : Adele (Fld n) ≃ₜ+ (Fin (fdeg n) → 𝔸) := (exists_adeleCoordEquiv n).choose
theorem adeleCoordEquiv_symm (u) : (adeleCoordEquiv n).symm u = ∑ a, adeleInclusion n (u a) * algebraMap (Fld n) _ (fieldBasis n a) := by unfold adeleCoordEquiv; exact (exists_adeleCoordEquiv n).choose_spec u

def Restriction.adele : Restriction n 𝔸 (Adele (Fld n)) := ⟨adeleInclusion n, algebraMap _ _, (adeleCoordEquiv n).toAddEquiv, adeleCoordEquiv_symm n⟩

open Restriction (adele)

theorem sum_adeleCoordEquiv (x) : ∑ a, adeleInclusion n (adeleCoordEquiv n x a) * algebraMap (Fld n) _ (fieldBasis n a) = x := (adele n).sum_repr x
theorem adeleCoordEquiv_adeleInclusion_mul (r x) : adeleCoordEquiv n (adeleInclusion n r * x) = r • adeleCoordEquiv n x := (adele n).repr_lift_mul r x
theorem adeleCoordEquiv_algebraMap (c) : adeleCoordEquiv n (algebraMap (Fld n) _ c) = rat ((fieldBasis n).repr c) := (adele n).repr_emb c
theorem adeleInclusion_rat (q : ℚ) : adeleInclusion n (algebraMap ℚ 𝔸 q) = algebraMap (Fld n) _ q := (adele n).lift_rat q

def adelicLinearForm₂ : Adele (Fld n) →+ 𝔸 := (adele n).form
theorem adelicLinearForm₂_apply (x) : adelicLinearForm₂ n x = adeleCoordEquiv n x 0 := rfl
@[fun_prop] theorem continuous_adelicLinearForm₂ : Continuous (adelicLinearForm₂ n) := (continuous_apply 0).comp (adeleCoordEquiv n).continuous
theorem adelicLinearForm₂_adeleInclusion_mul (r x) : adelicLinearForm₂ n (adeleInclusion n r * x) = r * adelicLinearForm₂ n x := (adele n).form_lift_mul r x
theorem adelicLinearForm₂_algebraMap (c) : adelicLinearForm₂ n (algebraMap (Fld n) _ c) = algebraMap ℚ 𝔸 (fieldLinearForm n c) := (adele n).form_emb c

def adelicCoordinates : (Fin (frank n) → Adele (Fld n)) ≃ₜ+ (Fin n → 𝔸) :=
  ⟨(adele n).vec, (adele n).continuous_vec (adeleCoordEquiv n).continuous, (adele n).continuous_vec_symm (adeleCoordEquiv n).symm.continuous⟩

theorem adelicCoordinates_eq (x) : adelicCoordinates n x = (adele n).vec x := rfl
theorem adelicCoordinates_apply (x i) : adelicCoordinates n x i = adeleCoordEquiv n (x ((restrictionIndexEquiv n).symm i).1) ((restrictionIndexEquiv n).symm i).2 := rfl
@[simp] theorem adelicCoordinates_restrictionIndexEquiv (x p) : adelicCoordinates n x (restrictionIndexEquiv n p) = adeleCoordEquiv n (x p.1) p.2 := (adele n).vec_restrictionIndexEquiv x p
theorem adelicCoordinates_symm_apply (u i) : (adelicCoordinates n).symm u i = ∑ a, adeleInclusion n (u (restrictionIndexEquiv n (i, a))) * algebraMap (Fld n) _ (fieldBasis n a) := adeleCoordEquiv_symm n _
@[fun_prop] theorem continuous_adelicCoordinates₃ : Continuous (adelicCoordinates n) := (adelicCoordinates n).continuous
@[fun_prop] theorem continuous_adelicCoordinates_symm : Continuous (adelicCoordinates n).symm := (adelicCoordinates n).symm.continuous
theorem adelicCoordinates_smul (r x) : adelicCoordinates n (adeleInclusion n r • x) = r • adelicCoordinates n x := (adele n).vec_smul r x
theorem adelicCoordinates_symm_smul (r : 𝔸) (u) : (adelicCoordinates n).symm (r • u) = adeleInclusion n r • (adelicCoordinates n).symm u := (adele n).vec_symm_smul r u
theorem adelicCoordinates_rat (t : Fin (frank n) → Fld n) : adelicCoordinates n (fun i => algebraMap (Fld n) _ (t i)) = rat (restrictionCoordinates n t) := (adele n).vec_emb t
theorem adelicCoordinates_symm_rat (t) : (adelicCoordinates n).symm (rat t) = fun i => algebraMap (Fld n) _ ((restrictionCoordinates n).symm t i) :=
  (adelicCoordinates n).injective (by simp [adelicCoordinates_rat])
theorem adelicLinearForm₂_dot (x y) : adelicLinearForm₂ n (x ⬝ᵥ y) = adelicCoordinates n x ⬝ᵥ (twist n).1 *ᵥ adelicCoordinates n y := (adele n).form_dot x y

def resMat : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n)) →+* Matrix (Fin n) (Fin n) 𝔸 := (adele n).mat
def resGL : GA (frank n) (Fld n) →* GL (Fin n) 𝔸 := (adele n).gl

theorem resMat_eq : resMat n = (adele n).mat := rfl
theorem restrictScalarsGL_eq : resGL n = (adele n).gl := rfl
theorem val_restrictScalarsGL (g) : (resGL n g).1 = resMat n g.1 := rfl
theorem resMat_adelicCoordinates (A x) : resMat n A *ᵥ adelicCoordinates n x = adelicCoordinates n (A *ᵥ x) := (adele n).mat_vec A x
theorem restrictScalarsGL_adelicCoordinates (g x) : (resGL n g).1 *ᵥ adelicCoordinates n x = adelicCoordinates n (g.1 *ᵥ x) := resMat_adelicCoordinates n g.1 x
theorem resMat_restrictionIndexEquiv (A p q) : resMat n A (restrictionIndexEquiv n p) (restrictionIndexEquiv n q) = adeleCoordEquiv n (A p.1 q.1 * algebraMap (Fld n) _ (fieldBasis n q.2)) p.2 := (adele n).mat_restrictionIndexEquiv A p q
theorem resMat_injective : Function.Injective (resMat n) := (adele n).mat_injective
theorem restrictScalarsGL_injective : Function.Injective (resGL n) := (adele n).gl_injective
theorem resMat_comm (A c) : resMat n A * multIn n 𝔸 c = multIn n 𝔸 c * resMat n A := (adele n).mat_comm A c
theorem restrictScalarsGL_mem (g) : resGL n g ∈ linearGL n := (adele n).gl_mem g
variable {n} in
theorem exists_resMat {M} (h : ∀ c, M * multIn n 𝔸 c = multIn n 𝔸 c * M) : ∃ A, resMat n A = M := ⟨_, (adele n).mat_restrictScalarsLeftInverse h⟩
variable {n} in
theorem exists_restrictScalarsGL_eq {g} (h : g ∈ linearGL n) : ∃ A, resGL n A = g := (adele n).exists_gl h
theorem range_restrictScalarsGL : (resGL n).range = linearGL n := le_antisymm (by rintro _ ⟨g, rfl⟩; exact restrictScalarsGL_mem n g) fun _ => exists_restrictScalarsGL_eq
@[fun_prop] theorem continuous_resMat : Continuous (resMat n) := (adele n).continuous_mat (adeleCoordEquiv n).continuous
@[fun_prop] theorem continuous_restrictScalarsGL : Continuous (resGL n) := Units.continuous_map (continuous_resMat n)

def resEquiv : GA (frank n) (Fld n) ≃ₜ* linearGL n := ⟨(adele n).equiv, (continuous_restrictScalarsGL n).subtype_mk _,
  have c := (adele n).continuous_restrictScalarsLeftInverse (adeleCoordEquiv n).symm.continuous
  Units.continuous_iff.2 ⟨c.comp (Units.continuous_val.comp continuous_subtype_val), c.comp (Units.continuous_coe_inv.comp continuous_subtype_val)⟩⟩
@[simp] theorem val_resEquiv (g) : (resEquiv n g).1 = resGL n g := rfl
@[simp] theorem restrictScalarsGL_symm (g) : resGL n ((resEquiv n).symm g) = g.1 := congrArg Subtype.val ((resEquiv n).apply_symm_apply g)

theorem isClosed_linearGL : IsClosed (linearGL n : Set (GL (Fin n) 𝔸)) := by
  rw [show (linearGL n : Set (GL (Fin n) 𝔸)) = ⋂ c, {g | g * multGL n c = multGL n c * g} by ext; simp [mem_linearGL]]
  exact isClosed_iInter fun c => isClosed_eq (by fun_prop) (by fun_prop)
theorem isClosedEmbedding_restrictScalarsGL : IsClosedEmbedding (resGL n) :=
  (isClosed_linearGL n).isClosedEmbedding_subtypeVal.comp (resEquiv n).toHomeomorph.isClosedEmbedding

theorem resMat_rat (A : Matrix _ _ (Fld n)) : resMat n (A.map (algebraMap (Fld n) _)) = (resMatQ n A).map (algebraMap ℚ 𝔸) := (adele n).hom_rat.mat A
theorem restrictScalarsGL_global (γ) : resGL n (global γ) = ratGL (restrictScalarsRat₂ n γ) := (adele n).hom_rat.gl γ
theorem resMat_transpose (A : Matrix _ _ (Adele (Fld n))) : resMat n Aᵀ = (twist n).1 * (resMat n A)ᵀ * (twist n).1 := (adele n).mat_transpose A
variable {n} in
theorem restrictScalarsGL_dual {g h : GA (frank n) (Fld n)} (e : h.1 = g⁻¹.1ᵀ) : resGL n h = inverseTransposeOverField (resGL n g) := Units.ext <| by
  rw [val_restrictScalarsGL, e, resMat_transpose, inverseTransposeOverField_eq, Units.val_mul, Units.val_mul, val_dualGL, ← map_inv, val_restrictScalarsGL]

def adeleMulMatrix : Adele (Fld n) →+* Matrix (Fin n) (Fin n) 𝔸 := (resMat n).comp (scalar _)
def ideleGL : Idele (Fld n) →* GL (Fin n) 𝔸 := (resGL n).comp (GeneralLinearGroup.scalar _)

theorem adeleMulMatrix_eq (z) : adeleMulMatrix n z = resMat n (scalar _ z) := rfl
theorem ideleGL_eq (z) : ideleGL n z = resGL n (GeneralLinearGroup.scalar _ z) := rfl
theorem val_ideleGL (z) : (ideleGL n z).1 = adeleMulMatrix n z.1 := rfl
theorem adeleMulMatrix_adelicCoordinates (z x) : adeleMulMatrix n z *ᵥ adelicCoordinates n x = adelicCoordinates n (z • x) := by rw [adeleMulMatrix_eq, resMat_adelicCoordinates]; simp
@[simp] theorem adeleMulMatrix_algebraMap (c) : adeleMulMatrix n (algebraMap (Fld n) _ c) = multIn n 𝔸 c := (adele n).mat_emb c
@[simp] theorem adeleMulMatrix_adeleInclusion (r) : adeleMulMatrix n (adeleInclusion n r) = scalar _ r := (adele n).mat_lift r
theorem multIn_adelicCoordinates (c x) : multIn n 𝔸 c *ᵥ adelicCoordinates n x = adelicCoordinates n (algebraMap (Fld n) (Adele (Fld n)) c • x) := by rw [← adeleMulMatrix_adelicCoordinates, adeleMulMatrix_algebraMap]
theorem ideleGL_diag (c) : ideleGL n (GaussianFoundations.Ideles.diag c) = multGL n c := Units.ext ((adeleMulMatrix_algebraMap n c).trans (val_multGL ..).symm)
theorem ideleGL_adeleInclusion (a : 𝔸ˣ) : ideleGL n (Units.map (adeleInclusion n).toMonoidHom a) = GeneralLinearGroup.scalar _ a := Units.ext (adeleMulMatrix_adeleInclusion n a)
theorem ideleGL_mem (z) : ideleGL n z ∈ linearGL n := restrictScalarsGL_mem ..
variable {n} in
theorem ideleGL_comm (z) {g} (h : g ∈ linearGL n) : ideleGL n z * g = g * ideleGL n z := by
  obtain ⟨A, rfl⟩ := exists_restrictScalarsGL_eq h
  rw [ideleGL_eq, ← map_mul, ← map_mul]; exact congrArg _ (Units.ext (scalar_commute z.1 (Commute.all _) _).eq)
@[fun_prop] theorem continuous_adeleMulMatrix : Continuous (adeleMulMatrix n) := (continuous_resMat n).comp (continuous_pi fun _ => continuous_id).matrix_diagonal
@[fun_prop] theorem continuous_ideleGL : Continuous (ideleGL n) := Units.continuous_map (f := (adeleMulMatrix n).toMonoidHom) (continuous_adeleMulMatrix n)
@[simp] theorem inverseTransposeOverField_ideleGL (z) : inverseTransposeOverField (ideleGL n z) = (ideleGL n z)⁻¹ := by
  rw [← map_inv]; exact (restrictScalarsGL_dual (diagonal_transpose _).symm).symm

open scoped Pointwise in
@[simp] theorem absDet_restrictScalarsGL (g) : absDet (resGL n g) = GaussianFoundations.Ideles.inorm g.det := by
  let ρ : Idele (Fld n) →* GL (Fin (fdeg n)) 𝔸 := Units.map (adele n).reg.toMonoidHom
  refine (congrArg inorm (Units.ext ((adele n).det_mat g.1)) : _ = absDet (ρ g.det)).trans ?_
  generalize g.det = x
  let μ := (volume : Measure (Adele (Fld n))).map (adeleCoordEquiv n)
  have m (s) : μ s = volume (adeleCoordEquiv n ⁻¹' s) := (adeleCoordEquiv n).toHomeomorph.measurableEmbedding.map_apply _ s
  have h (s) : μ (((ρ x⁻¹).1 *ᵥ ·) ⁻¹' s) = .ofReal (absDet (ρ x)) * μ s := by
    rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.smul_apply, Measure.smul_apply, ← (measurableEmbedding_mulVec _).map_apply, map_mulVec_volume,
      map_inv, map_inv, inv_inv, Measure.smul_apply, smul_eq_mul, mul_smul_comm]
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts (Fin (fdeg n) → 𝔸)) := inferInstance
  have e : adeleCoordEquiv n ⁻¹' (((ρ x⁻¹).1 *ᵥ ·) ⁻¹' K) = x • (adeleCoordEquiv n ⁻¹' K) := Set.ext fun z => by
    rw [GaussianFoundations.Ideles.mem_smul]; exact (congrArg (· ∈ (K : Set _)) ((adele n).reg_repr x⁻¹.1 z)).to_iff
  have := h K
  rw [m, e, GaussianFoundations.Ideles.volume_smul, ← m, ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior μ K.interior_nonempty).ne' K.isCompact.measure_lt_top.ne,
    ENNReal.ofReal_eq_ofReal_iff (GaussianFoundations.Ideles.inorm_pos x).le (absDet_pos _).le] at this
  exact this.symm

@[simp] theorem absDet_ideleGL (z) : absDet (ideleGL n z) = GaussianFoundations.Ideles.inorm z ^ frank n := by
  rw [ideleGL_eq, absDet_restrictScalarsGL, GeneralLinearGroup.det_scalar, map_pow, Fintype.card_fin]

open Classical in
theorem exists_mixedSpace_repr : ∃ e : mixedSpace (Fld n) ≃ₗ[ℝ] (Fin (fdeg n) → ℝ), ∀ u, e.symm u = ∑ a, algebraMap ℝ _ (u a) * mixedEmbedding (Fld n) (fieldBasis n a) := by
  let l := Fintype.linearCombination ℝ fun a => mixedEmbedding (Fld n) (fieldBasis n a)
  have L (u) : l u = ∑ a, algebraMap ℝ _ (u a) * mixedEmbedding (Fld n) (fieldBasis n a) := by simp only [l, Fintype.linearCombination_apply, Algebra.smul_def]
  have s : Function.Surjective l := fun y => ⟨fun a => (adeleCoordEquiv n (GaussianFoundations.Ideles.withArch y 0) a).1, by
    simpa only [L, map_sum, map_mul, arch_adeleInclusion, GaussianFoundations.Ideles.arch_algebraMap, GaussianFoundations.Ideles.arch_withArch] using congrArg arch (sum_adeleCoordEquiv n (GaussianFoundations.Ideles.withArch y 0))⟩
  exact ⟨.symm (.ofBijective l ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [mixedEmbedding.finrank]; simp)).2 s, s⟩), L⟩

def Restriction.arch : Restriction n ℝ (mixedSpace (Fld n)) := ⟨algebraMap _ _, mixedEmbedding _, (exists_mixedSpace_repr n).choose.toAddEquiv, (exists_mixedSpace_repr n).choose_spec⟩
theorem Restriction.hom_arch : (adele n).Hom (.arch n) (.fst ℝ 𝔸f) GaussianFoundations.Ideles.arch := ⟨arch_adeleInclusion n, GaussianFoundations.Ideles.arch_algebraMap⟩

open Classical in
def realVectorCoords : (Fin (frank n) → mixedSpace (Fld n)) ≃L[ℝ] (Fin n → ℝ) :=
  ((Restriction.arch n).vec.toLinearEquiv (R := ℝ) fun r x =>
    (congrArg _ (funext fun i => Algebra.smul_def r (x i))).trans ((Restriction.arch n).vec_smul r x)).toContinuousLinearEquiv
def resMatR : Matrix (Fin (frank n)) (Fin (frank n)) (mixedSpace (Fld n)) →+* Matrix (Fin n) (Fin n) ℝ := (Restriction.arch n).mat
def restrictScalarsReal : GL (Fin (frank n)) (mixedSpace (Fld n)) →* GL (Fin n) ℝ := (Restriction.arch n).gl

theorem realVectorCoords_eq (x) : realVectorCoords n x = (Restriction.arch n).vec x := rfl
theorem val_restrictScalarsReal (g) : (restrictScalarsReal n g).1 = resMatR n g.1 := rfl
theorem real_adelicCoordinates (x) : real (adelicCoordinates n x) = WithLp.toLp 2 (realVectorCoords n fun i => arch (x i)) := congrArg (WithLp.toLp 2) ((Restriction.hom_arch n).vec x).symm
theorem realVectorCoords_rat (t : Fin (frank n) → Fld n) : realVectorCoords n (fun i => mixedEmbedding _ (t i)) = fun i => (restrictionCoordinates n t i : ℝ) := (Restriction.arch n).vec_emb t
theorem resMatR_realVectorCoords (A x) : resMatR n A *ᵥ realVectorCoords n x = realVectorCoords n (A *ᵥ x) := (Restriction.arch n).mat_vec A x
theorem multIn_realVectorCoords (c x) : multIn n ℝ c *ᵥ realVectorCoords n x = realVectorCoords n fun i => mixedEmbedding _ c * x i := by
  rw [← (Restriction.arch n).mat_emb]; exact (resMatR_realVectorCoords n _ x).trans (congrArg _ (funext (mulVec_diagonal _ _)))
theorem resMat_real (A) : (resMat n A).map Prod.fst = resMatR n (A.map arch) := ((Restriction.hom_arch n).mat A).symm
theorem realGL_restrictScalarsGL (g) : realGL (resGL n g) = restrictScalarsReal n (compArch g) := ((Restriction.hom_arch n).gl g).symm
theorem restrictScalarsReal_injective : Function.Injective (restrictScalarsReal n) := (Restriction.arch n).gl_injective
theorem restrictScalarsReal_mem (g) : restrictScalarsReal n g ∈ linearIn n ℝ := (Restriction.arch n).gl_mem g
variable {n} in
theorem exists_restrictScalarsReal_eq {g} (h : g ∈ linearIn n ℝ) : ∃ A, restrictScalarsReal n A = g := (Restriction.arch n).exists_gl h

attribute [irreducible] adelicLinearForm₂ adelicCoordinates resMat resGL resEquiv adeleMulMatrix ideleGL realVectorCoords

variable {n}
theorem realGL_restrictScalarsGL_eq_one {g} : realGL (resGL n g) = 1 ↔ compArch g = 1 := by rw [realGL_restrictScalarsGL, map_eq_one_iff _ (restrictScalarsReal_injective n)]

theorem mem_linearGL_parts {g} : g ∈ linearGL n ↔ realGL g ∈ linearIn n ℝ ∧ finiteGL g ∈ linearIn n 𝔸f := by
  refine ⟨fun h => ⟨map_mem_linearIn _ h, map_mem_linearIn _ h⟩, fun ⟨a, b⟩ => mem_linearIn.2 fun c => ?_⟩
  have p : (g.1 * multIn n 𝔸 c).map (RingHom.fst ℝ 𝔸f) = (multIn n 𝔸 c * g.1).map (RingHom.fst ℝ 𝔸f) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_multIn]; exact mem_linearIn.1 a c
  have q : (g.1 * multIn n 𝔸 c).map (RingHom.snd ℝ 𝔸f) = (multIn n 𝔸 c * g.1).map (RingHom.snd ℝ 𝔸f) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_multIn]; exact mem_linearIn.1 b c
  exact Matrix.ext fun i j => Prod.ext (congrFun₂ p i j) (congrFun₂ q i j)

theorem joinGL_mem_linearGL {g k} : joinGL g k ∈ linearGL n ↔ g ∈ linearIn n ℝ ∧ k ∈ linearIn n 𝔸f := by simp [mem_linearGL_parts]

theorem rationalGL_mem_linearGL {γ} : ratGL γ ∈ linearGL n ↔ γ ∈ linearIn n ℚ := by
  refine ⟨fun h => mem_linearIn.2 fun c => Matrix.map_injective (algebraMap ℚ 𝔸).injective ?_, map_mem_linearIn _⟩
  simp only [Matrix.map_mul, map_multIn]; exact mem_linearIn.1 h c

end Grand
