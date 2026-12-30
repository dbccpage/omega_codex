import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceApproximation.BoundedFiniteAdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
noncomputable section
namespace ArtinGaloisProofs.SlicePoincareMembership
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ}

theorem fst_jFin (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (i j : Fin r) :
    ((RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r).val i j).1 = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 := by
  have : ((RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r).val i j).1 = ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 + 0 := rfl
  rw [this, add_zero]

theorem complexComponent_localEmbedding (w : InfinitePlace k) (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) :
    cI w (RamanujanSelberg.finitePlaceEmbedding v x : RamanujanSelberg.G k r) = 1 := by
  ext i j
  simp only [cI, Matrix.map_apply]
  rw [fst_jFin, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · show InfinitePlace.Completion.extensionEmbedding w 1 = 1
    exact map_one _
  · show InfinitePlace.Completion.ringEquivComplexOfIsComplex _ 0 = 0
    exact map_zero _

theorem complexComponent_mul_eq (w : InfinitePlace k) (a b : RamanujanSelberg.G k r) : cI w (a * b) = cI w a * cI w b := by
  let F : RamanujanSelberg.Ad k →+* ℂ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex w)).toRingHom.comp ((Pi.evalRingHom _ w).comp (RingHom.fst _ _))
  show (a.val * b.val).map F = a.val.map F * b.val.map F
  exact Matrix.map_mul

def ArchimedeanMatrixSize (a : RamanujanSelberg.G k r) : ℝ := ∑ w : InfinitePlace k, (ArtinGalois.KA.entrywiseNorm (cI w a) + ArtinGalois.KA.entrywiseNorm (cI w a⁻¹))

theorem Dn_right (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (a : RamanujanSelberg.G k r) : ArchimedeanMatrixSize (a * RamanujanSelberg.finitePlaceEmbedding v x) = ArchimedeanMatrixSize a := by
  unfold ArchimedeanMatrixSize
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_inv_rev, complexComponent_mul_eq, complexComponent_mul_eq, complexComponent_localEmbedding, ← map_inv, complexComponent_localEmbedding, mul_one, one_mul]

theorem Dn_left (v : RamanujanSelberg.Pl k) (x : GL (Fin r) (v.adicCompletion k)) (a : RamanujanSelberg.G k r) : ArchimedeanMatrixSize (RamanujanSelberg.finitePlaceEmbedding v x * a) = ArchimedeanMatrixSize a := by
  unfold ArchimedeanMatrixSize
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_inv_rev, complexComponent_mul_eq, complexComponent_mul_eq, complexComponent_localEmbedding, ← map_inv, complexComponent_localEmbedding, mul_one, one_mul]

def BoundedInfiniteAdeles (m : ℝ) : Set (InfiniteAdeleRing k) := Set.univ.pi fun w => {x : w.Completion | ‖x‖ ≤ m}

def Bd (m : ℝ) (R : ℕ) : Set (RamanujanSelberg.Ad k) := {z | z.1 ∈ BoundedInfiniteAdeles (k := k) m ∧ z.2 ∈ BoundedDenominatorFiniteAdeles (k := k) R}

theorem bd_cpt (m : ℝ) (R : ℕ) : IsCompact (Bd (k := k) m R) :=
  (isCompact_univ_pi fun w => isCompact_setOf_norm_le_completion w m).prod (isCompact_Bfin R)

def Big (m : ℝ) (R : ℕ) : Set (RamanujanSelberg.G k r) :=
  {a | (∀ i j, a.val i j ∈ Bd (k := k) m R) ∧ ∀ i j, (a⁻¹).val i j ∈ Bd (k := k) m R}

theorem big_cpt (m : ℝ) (R : ℕ) : IsCompact (Big (k := k) (r := r) m R) := by
  set Ms : Set (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) := Set.univ.pi fun i => Set.univ.pi fun j => Bd (k := k) m R
  have hM : IsCompact Ms := isCompact_univ_pi fun i => isCompact_univ_pi fun j => bd_cpt m R
  have e : Big (k := k) (r := r) m R = Units.embedProduct (Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⁻¹'
      (Ms ×ˢ (MulOpposite.unop ⁻¹' Ms)) := by
    ext a
    change _ ↔ (a.val ∈ Ms ∧ (a⁻¹).val ∈ Ms)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i _ j _ => h1 i j, fun i _ j _ => h2 i j⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j => h1 i (Set.mem_univ _) j (Set.mem_univ _), fun i j => h2 i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [e]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hM.prod ((MulOpposite.opHomeomorph.symm.isCompact_preimage).2 hM))


theorem entry_le (w : InfinitePlace k) (a : RamanujanSelberg.G k r) (i j : Fin r) : ‖(a.val i j).1 w‖ ≤ ArtinGalois.KA.entrywiseNorm (cI w a) := by
  have h1 : ‖cI w a i j‖ = ‖(a.val i j).1 w‖ := by
    simp only [cI, Matrix.map_apply, InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) _
  rw [← h1]
  unfold ArtinGalois.KA.entrywiseNorm
  calc ‖cI w a i j‖ ≤ ∑ j', ‖cI w a i j'‖ :=
        Finset.single_le_sum (f := fun j' => ‖cI w a i j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', ‖cI w a i' j'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ j', ‖cI w a i' j'‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)

theorem matrixNorm_complexComponent_le (w : InfinitePlace k) (a : RamanujanSelberg.G k r) :
    ArtinGalois.KA.entrywiseNorm (cI w a) ≤ ArchimedeanMatrixSize a ∧ ArtinGalois.KA.entrywiseNorm (cI w a⁻¹) ≤ ArchimedeanMatrixSize a := by
  have h0 : ∀ b : RamanujanSelberg.G k r, 0 ≤ ArtinGalois.KA.entrywiseNorm (cI w b) := fun b => by unfold ArtinGalois.KA.entrywiseNorm; positivity
  have hs : ArtinGalois.KA.entrywiseNorm (cI w a) + ArtinGalois.KA.entrywiseNorm (cI w a⁻¹) ≤ ArchimedeanMatrixSize a :=
    Finset.single_le_sum (f := fun w => ArtinGalois.KA.entrywiseNorm (cI w a) + ArtinGalois.KA.entrywiseNorm (cI w a⁻¹))
      (fun w _ => add_nonneg (by unfold ArtinGalois.KA.entrywiseNorm; positivity) (by unfold ArtinGalois.KA.entrywiseNorm; positivity)) (Finset.mem_univ w)
  exact ⟨(le_add_of_nonneg_right (h0 a⁻¹)).trans hs, (le_add_of_nonneg_left (h0 a)).trans hs⟩

theorem sliceBoundedDenominatorSet_subset (m : ℝ) (R : ℕ) (hR : 0 < R) :
    ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R ∩ {a | ArchimedeanMatrixSize a ≤ m} ⊆ Big m R := by
  rintro a ⟨hE, hD⟩
  refine ⟨fun i j => ⟨fun w _ => ?_, mem_Bfin_of_valued_mul_le_one R hR _ fun v => (hE v i j).1⟩,
    fun i j => ⟨fun w _ => ?_, mem_Bfin_of_valued_mul_le_one R hR _ fun v => (hE v i j).2⟩⟩
  · exact (entry_le w a i j).trans ((matrixNorm_complexComponent_le w a).1.trans hD)
  · exact (entry_le w a⁻¹ i j).trans ((matrixNorm_complexComponent_le w a).2.trans hD)

theorem isCompact_sliceBoundedDenominatorSet (m : ℝ) (R : ℕ) (hR : 0 < R) :
    IsCompact (ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R ∩ {a | ArchimedeanMatrixSize a ≤ m}) :=
  (big_cpt m R).of_isClosed_subset ((sliceBoundedDenominatorSet_closed R).inter (isClosed_le base_cont continuous_const)) (sliceBoundedDenominatorSet_subset m R hR)

theorem cut (r : ℕ) : ∃ ψ : ℕ → RamanujanSelberg.G k r → ℝ,
    (∀ m, Continuous (ψ m)) ∧ (∀ m x, 0 ≤ ψ m x ∧ ψ m x ≤ 1) ∧ (∀ x, Tendsto (fun m => ψ m x) atTop (𝓝 1)) ∧
    (∀ m (v : RamanujanSelberg.Pl k), ∀ x ∈ RamanujanSelberg.KO v r, ∀ a, ψ m (a * RamanujanSelberg.finitePlaceEmbedding v x) = ψ m a ∧ ψ m (RamanujanSelberg.finitePlaceEmbedding v x * a) = ψ m a) ∧
    ∀ m (R : ℕ), 0 < R → ∃ Kc : Set (RamanujanSelberg.G k r), IsCompact Kc ∧
      ∀ a ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sv.SliceBoundedDenominatorSet (k := k) (r := r) R, ψ m a ≠ 0 → a ∈ Kc := by
  refine ⟨fun m a => max 0 (min 1 ((m : ℝ) - ArchimedeanMatrixSize a)), fun m => ?_, fun m x => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩, fun x => ?_, fun m v x hx a => ?_, fun m R hR => ?_⟩
  · exact continuous_const.max (continuous_const.min (continuous_const.sub base_cont))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil (ArchimedeanMatrixSize x + 1))] with m hm
    have h1 : ArchimedeanMatrixSize x + 1 ≤ (m : ℝ) := (Nat.ceil_le.1 hm)
    have h2 : min 1 ((m : ℝ) - ArchimedeanMatrixSize x) = 1 := min_eq_left (by linarith)
    rw [h2, max_eq_right zero_le_one]
  · simp only [Dn_right, Dn_left, and_self]
  · refine ⟨_, isCompact_sliceBoundedDenominatorSet m R hR, fun a ha hne => ⟨ha, ?_⟩⟩
    show ArchimedeanMatrixSize a ≤ (m : ℝ)
    by_contra hlt
    rw [not_le] at hlt
    apply hne
    have : min 1 ((m : ℝ) - ArchimedeanMatrixSize a) ≤ (m : ℝ) - ArchimedeanMatrixSize a := min_le_right _ _
    exact max_eq_left (by linarith)

end ArtinGaloisProofs.SlicePoincareMembership
