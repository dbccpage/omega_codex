import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.FactorizableVectors
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArchimedeanWhittaker.Main
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Tens
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient pW AeS χb ψb)
open AutomorphicRepresentationsGL.Loc (cp)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} {v : RamanujanSelberg.Pl K}

theorem sph_line {ψ} (un : SymplecticTransfer.Unram v ψ) {L : (π.loc v).Y →ₗ[ℂ] ℂ} (hL : LocalHarmonicAnalysis.MirabolicRankinSelberg.IsWhittakerFunctionalGL (π.loc v).π ψ L) {y} (fix : ∀ k ∈ IntegralGLSubgroup v (Fin n), (π.loc v).π k y = y)
    (z : L y = 0) (g) : L ((π.loc v).π g y) = 0 := by
  by_contra ne
  obtain ⟨good, -, s, -⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, h⟩ := s.1 ⟨y, fun e => ne (by simp [e]), fix⟩
  have c : Continuous ψ := continuous_iff_continuousAt.2 fun x => EventuallyEq.continuousAt (y := ψ x) <|
    eventually_of_mem (Metric.closedBall_mem_nhds x one_pos) fun y m => by
      rw [← sub_add_cancel y x, ψ.map_add_eq_mul, un.1 _ (mem_closedBall_iff_norm.1 m), one_mul]
  have m : (fun g => L ((π.loc v).π g y)) ∈ Wh (π.loc v) ψ := ⟨L, hL, y, rfl⟩
  have gen : Generic (π.loc v) ψ := ⟨_, m, fun e => ne (congrFun e g)⟩
  have S := RankinSelbergTheory.isIrreducibleGeneric_of_generic good c (RankinSelbergTheory.unr_ne un) gen
  obtain ⟨W, a, b⟩ := RankinSelbergTheory.sph_cs good h c un gen
  exact ne (add_eq_left.1 (congrFun (Norm.isCasselmanShalika_unique (RankinSelbergTheory.cs_of_fix S h un (S.add a m) (by simp [RankinSelbergTheory.cs_one b, z])
    fun k m g => by simp [RankinSelbergTheory.cs_K b m, fix k m]) b) g))

variable (π) (ψ : ∀ v : RamanujanSelberg.Pl K, AddChar (AdelicSymplecticBasics.Fv K v) Circle) (R : Set (ArchimedeanGL₃ K n → ℂ))

def pureTensorSpan (T : Finset (RamanujanSelberg.Pl K)) : Submodule ℂ (G K n → ℂ) := .span ℂ {F | ∃ w ∈ R, ∃ W : ∀ v : RamanujanSelberg.Pl K, GLv (Fin n) v → ℂ, (∀ v, W v ∈ Wh (π.loc v) (ψ v)) ∧
  (∀ v ∉ T, W v 1 = 1 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W v (g * k) = W v g) ∧ F = pW w W}

theorem pureTensorSpan_mono : Monotone (pureTensorSpan π ψ R) := fun _ _ le => Submodule.span_mono fun _ ⟨w, r, W, a, b, c⟩ => ⟨w, r, W, a, fun v o => b v (mt (le ·) o), c⟩

variable {π ψ R}

theorem sum_fixed {H Y : Type} [Group H] [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ H Y) {C : Subgroup H} {U : Subgroup C} [Fintype (C ⧸ U)] {y}
    (h : ∀ u ∈ U, ρ u y = y) (k : C) : ρ k (∑ q : C ⧸ U, ρ q.out y) = ∑ q : C ⧸ U, ρ q.out y := by
  refine (map_sum ..).trans (Fintype.sum_equiv (MulAction.toPerm k) _ _ fun q => ?_)
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (k • q.out)
  rw [MulAction.Quotient.mk_smul_out] at e
  simp [e, h u u.2]

theorem pureTensorSpan_step {T F} (h : F ∈ pureTensorSpan π ψ R (insert v T)) (un : SymplecticTransfer.Unram v (ψ v)) (fix : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, F (g * finitePlaceEmbeddingGL v k) = F g) :
    F ∈ pureTensorSpan π ψ R T := by
  let U (r : ℕ) := (PrincipalCongruenceSubgroupGL v (Fin n) r).subgroupOf (IntegralGLSubgroup v (Fin n))
  have : CompactSpace (IntegralGLSubgroup v (Fin n)) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
  have fin (r : ℕ) : Fintype (IntegralGLSubgroup v (Fin n) ⧸ U r) := @Fintype.ofFinite _ ((U r).quotient_finite_of_isOpen ((SymplecticTransfer.principalCongruenceSubgroupGL_open r).preimage continuous_subtype_val))
  suffices k : ∀ᶠ r in atTop, (fun g => ∑ q : IntegralGLSubgroup v (Fin n) ⧸ U r, F (g * finitePlaceEmbeddingGL v q.out.1)) ∈ pureTensorSpan π ψ R T by
    obtain ⟨r, k⟩ := k.exists
    simp only [fun k : IntegralGLSubgroup v (Fin n) => fix k k.2, Finset.sum_const, nsmul_eq_mul] at k
    exact (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℂ)).2 (Fintype.card_ne_zero (α := IntegralGLSubgroup v (Fin n) ⧸ U r)))).1 k
  clear fix
  induction h using Submodule.span_induction with
  | zero => exact .of_forall fun _ => by simp only [Pi.zero_apply, Finset.sum_const_zero]; exact zero_mem _
  | add _ _ _ _ a b => filter_upwards [a, b] with r a b; simp only [Pi.add_apply, Finset.sum_add_distrib]; exact add_mem a b
  | smul c _ _ a => filter_upwards [a] with r a; simp only [Pi.smul_apply, ← Finset.smul_sum]; exact Submodule.smul_mem _ c a
  | mem F h =>
  obtain ⟨w, hw, W, wh, sp, rfl⟩ := h
  have ae : AeS W := (Finset.eventually_cofinite_notMem _).mono sp
  obtain ⟨L, hL, y, e⟩ := wh v
  obtain ⟨r₀, sm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (((RamanujanSelberg.satakeLocalComponentProperties_holds K n π v).1.1 y).mem_nhds (by simp))
  filter_upwards [eventually_ge_atTop r₀] with r le
  obtain ⟨z, fix, ez⟩ : ∃ z, (∀ k ∈ IntegralGLSubgroup v (Fin n), (π.loc v).π k z = z) ∧
      ∀ g, ∑ q : IntegralGLSubgroup v (Fin n) ⧸ U r, pW w W (g * finitePlaceEmbeddingGL v q.out.1) = Norm.rest v w W g * L ((π.loc v).π (cp v g.2) z) := by
    refine ⟨_, fun k m => sum_fixed (π.loc v).π (U := U r) (y := y) (fun u m => sm _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti le m)) ⟨k, m⟩, fun g => ?_⟩
    have := Norm.productWhittaker_jF_mul (w := w) ae v 1 g
    rw [map_one, one_mul, one_mul] at this
    simp only [this, e, map_sum, Finset.mul_sum, map_mul, Module.End.mul_apply]
  simp only [ez]
  by_cases z0 : L z = 0
  · simp only [sph_line un hL fix z0, mul_zero]; exact zero_mem _
  refine (Submodule.smul_mem_iff _ (inv_ne_zero z0)).1 (Submodule.subset_span
    ⟨w, hw, Function.update W v fun g => L ((π.loc v).π g ((L z)⁻¹ • z)), fun u => ?_, fun u o => ?_, funext fun g => ?_⟩)
  · obtain rfl | ne := eq_or_ne u v
    · exact ⟨L, hL, _, Function.update_self ..⟩
    · rw [Function.update_of_ne ne]; exact wh u
  · obtain rfl | ne := eq_or_ne u v
    · rw [Function.update_self]; exact ⟨by simp [z0], fun k m g => by simp [fix k m]⟩
    · rw [Function.update_of_ne ne]; exact sp u (by simp [ne, o])
  · rw [Norm.productWhittaker_update ae, map_smul, map_smul]; exact mul_left_comm (L z)⁻¹ _ _

theorem pureTensorSpan_down {S : Finset (RamanujanSelberg.Pl K)} {F} (h : F ∈ ⨆ T, pureTensorSpan π ψ R T) (un : ∀ v ∉ S, SymplecticTransfer.Unram v (ψ v))
    (fix : ∀ v ∉ S, ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, F (g * finitePlaceEmbeddingGL v k) = F g) : F ∈ pureTensorSpan π ψ R S := by
  obtain ⟨T, h⟩ := (Submodule.mem_iSup_of_directed _ (pureTensorSpan_mono π ψ R).directed_le).1 h
  replace h := pureTensorSpan_mono π ψ R (Finset.subset_union_left (s₂ := S)) h
  induction T using Finset.induction with
  | empty => rwa [Finset.empty_union] at h
  | insert v T _ ih =>
    rw [Finset.insert_union] at h
    exact ih ((em (v ∈ S)).elim (fun m => by rwa [Finset.insert_eq_of_mem (Finset.mem_union_right T m)] at h) fun o => pureTensorSpan_step h (un v o) (fix v o))

theorem leftTranslate_mem_whittakerModel {ρ : AutomorphicComparison.Rp (GLv (Fin n) v)} {ψ ψ' : AddChar (AdelicSymplecticBasics.Fv K v) Circle} (a : GLv (Fin n) v)
    (h : ∀ u, UniT u → UniT (a * u * a⁻¹) ∧ (ψ' (supA (a * u * a⁻¹).val) : ℂ) = ψ (supA u.val)) {W} (m : W ∈ Wh ρ ψ') : (fun g => W (a * g)) ∈ Wh ρ ψ := by
  obtain ⟨L, hL, y, rfl⟩ := m
  refine ⟨L ∘ₗ ρ.π a, fun u m y => ?_, y, by simp⟩
  rw [← (h u m).2, L.comp_apply, L.comp_apply, ← hL _ (h u m).1]; simp

@[irreducible] def diag (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n) : G K n := rationalToAdelicGL₄ K _ (CMBaseChange.diagonalPowerMatrix₂ (Arch.exists_shift Z).choose n)

theorem diag_spec (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n) (n0 : 0 < n) {φ} (m : φ ∈ π.1) (cu : RankinSelbergTheory.Cu φ) (ne : φ ≠ 0) :
    (∀ φ ∈ π.1, ∀ x, Z.WhittakerCoefficientAt (fun y => φ (RamanujanSelberg.AdelicModelIsomorphism.e y)) x = PartialWhittakerCoefficient (χb K true) 1 φ (diag Z * RamanujanSelberg.AdelicModelIsomorphism.e x)) ∧
    ∀ (v : RamanujanSelberg.Pl K) W, (W ∈ Wh (π.loc v) (ψb true v) → (fun g => W (cp v (diag Z).2 * g)) ∈ Wh (π.loc v) (Z.ψl v)) ∧
      (W ∈ Wh (π.loc v) (Z.ψl v) → (fun g => W ((cp v (diag Z).2)⁻¹ * g)) ∈ Wh (π.loc v) (ψb true v)) := by
  obtain ⟨a, ea, ed⟩ : ∃ a, Norm.chi Z = CMBaseChange.χa a ∧ diag Z = rationalToAdelicGL₄ K _ (CMBaseChange.diagonalPowerMatrix₂ a n) := ⟨_, (Arch.exists_shift Z).choose_spec.1, by rw [diag]⟩
  generalize diag Z = d at ed
  obtain ⟨sh, dg⟩ : (∀ φ ∈ π.1, ∀ x, PartialWhittakerCoefficient (Norm.chi Z) 1 φ x = PartialWhittakerCoefficient (χb K true) 1 φ (d * x)) ∧ ∀ v : RamanujanSelberg.Pl K, ∃ t, cp v d.2 = SymplecticTransfer.dg t := by
    subst ed
    refine ⟨fun φ m x => ea ▸ RankinSelbergTheory.AsC.cl2 _ n φ (π.cont m) (by rintro _ ⟨_, -, rfl⟩; exact π.rat m _) _,
      fun v => ⟨fun i => Units.map (algebraMap K (AdelicSymplecticBasics.Fv K v)).toMonoidHom (a ^ (n - 1 - i.val)), Units.ext ?_⟩⟩
    exact Matrix.diagonal_map (d := fun i : Fin n => (a ^ (n - 1 - i.val)).1) (map_zero (algebraMap K (AdelicSymplecticBasics.Fv K v)))
  refine ⟨fun φ m x => (Norm.whittakerCoefficient_eq Z (π.rat m) x).trans (sh φ m _), fun v W => ?_⟩
  obtain ⟨t, et⟩ := dg v
  obtain ⟨x, hx⟩ := not_forall.1 (mt (RankinSelbergTheory.WhittakerModels.eq_zero_of_WK_eq_zero n0 (Norm.ps_chi Z) m) ne)
  have key (u : GLv (Fin n) v) (h : UniT u) : (ψb true v (supA (SymplecticTransfer.dg t * u * (SymplecticTransfer.dg t)⁻¹).val) : ℂ) = Z.ψl v (supA u.val) := mul_right_cancel₀ hx <| by
    have j := SimpleTraceFormula.Soft.conj_localInclusion v u d⁻¹
    rw [inv_inv, Prod.snd_inv, map_inv, inv_inv, show SimpleTraceFormula.cp v d.2 = _ from et, mul_inv_eq_iff_eq_mul] at j
    have r (y z : G K n) : PartialWhittakerCoefficient (χb K true) 1 (SymplecticTransfer.rt y φ) z = PartialWhittakerCoefficient (χb K true) 1 φ (z * y) := by simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
    rw [← Norm.character_superdiagonalSum_local, ← Norm.whittaker_unipotent_mul (Norm.ps_chi Z) cu (u := finitePlaceEmbeddingGL v u) ⟨(RankinSelbergTheory.ArchUnipotent K n).one_mem, (RankinSelbergTheory.WhittakerModels.unitriangular_localEmbedding h).1⟩, sh φ m, sh φ m, ← mul_assoc d, j,
      mul_assoc _ d, ← r (d * x), RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_localUnipotent true (π.rinv _ _ m) (h.conj_diagonalGL t), r, one_mul]
  rw [et]
  refine ⟨leftTranslate_mem_whittakerModel _ fun u h => ⟨h.conj_diagonalGL t, key u h⟩, leftTranslate_mem_whittakerModel _ fun u h => ?_⟩
  have h' : UniT ((SymplecticTransfer.dg t)⁻¹ * u * (SymplecticTransfer.dg t)⁻¹⁻¹) := h.conj_diagonalGL t⁻¹
  exact ⟨h', (key _ h').symm.trans (by congr 4; group)⟩

end ArtinSoluble.X.A12.Tens
