import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.BorelCalculus
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.SatakeBounds
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}

open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph in
theorem countable_quot (v : RamanujanSelberg.Pl k) : Countable (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r) := by
  refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun μ : Fin r → ℤ =>
    (Set.finite_of_ncard_ne_zero (deg_ne v (tμ r v μ))).countable).mono fun q _ => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha, μ, b, hb, rfl⟩ := cartan_dom (v := v) g
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at ha hb
  rw [QuotientGroup.mk_mul_of_mem _ hb]
  exact Set.mem_iUnion.2 ⟨μ, ⟨a, ha⟩, rfl⟩

theorem eigenvalueAt_out (x : Dat k) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    evX x v (g : _ ⧸ RamanujanSelberg.KO v r).out = evX x v g := by
  simp only [evX, sphericalHeckeEigenvalue₂, QuotientGroup.out_eq']
theorem deg_out (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) : deg v (g : _ ⧸ RamanujanSelberg.KO v r).out = deg v g := by
  simp only [deg, QuotientGroup.out_eq']

def Ann (v : RamanujanSelberg.Pl k) (r : ℕ) : Set ℂ := {z | RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}
instance (v : RamanujanSelberg.Pl k) : CompactSpace (Ann v r) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) (RamanujanSelberg.q v ^ (r : ℝ))).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun _ h => mem_closedBall_zero_iff.2 h.2
theorem ann_ne {v : RamanujanSelberg.Pl k} {z : ℂ} (h : z ∈ Ann v r) : z ≠ 0 :=
  norm_pos_iff.1 ((Real.rpow_pos_of_pos (two_pos.trans_le (two_le_q v)) _).trans_le h.1)

variable (Sg r) in
def toBox (p : ∀ v : {v // v ∉ Sg}, Fin r → Ann v.1 r) : Box Sg r :=
  ⟨fun v m => if h : v ∈ Sg then 0 else ∑ i, (p ⟨v, h⟩ i).1 ^ m, fun _ h => funext fun _ => dif_pos h,
    fun v h => ⟨fun i => p ⟨v, h⟩ i, fun i => (p ⟨v, h⟩ i).2, fun _ => dif_neg h⟩⟩

theorem toBox_surj : Function.Surjective (toBox r Sg) := fun x => by
  choose t a b using x.2.2
  refine ⟨fun v i => ⟨t v.1 v.2 i, a v.1 v.2 i⟩, Subtype.ext (funext₂ fun v m => ?_)⟩
  by_cases h : v ∈ Sg
  exacts [(dif_pos h).trans (congrFun (x.2.1 v h) m).symm, (dif_neg h).trans (b v h m).symm]

theorem toBox_cont : Continuous (toBox r Sg) := by
  refine Continuous.subtype_mk (continuous_pi fun v => continuous_pi fun m => ?_) _
  split_ifs with h
  · exact continuous_const
  · exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp (continuous_apply _)).subtype_val.pow m

theorem eigenvalueAt_toBox (p : ∀ v : {v // v ∉ Sg}, Fin r → Ann v.1 r) {v : RamanujanSelberg.Pl k} (h : v ∉ Sg)
    (g : GL (Fin r) (v.adicCompletion k)) : evX (toBox r Sg p).1 v g = sphericalHeckeEigenvalue₂ v (fun i => (p ⟨v, h⟩ i).1) g :=
  eigenvalueAt_eq_heckeEigenvalue v (fun i => ann_ne (p ⟨v, h⟩ i).2) (fun _ => dif_neg h) g

instance : CompactSpace (Box Sg r) := toBox_surj.compactSpace toBox_cont
theorem box_compact : IsCompact (Box Sg r) := isCompact_iff_compactSpace.2 inferInstance

theorem continuousOn_eigenvalueAt {v : RamanujanSelberg.Pl k} (h : v ∉ Sg) (g : GL (Fin r) (v.adicCompletion k)) :
    ContinuousOn (fun x => evX x v g) (Box Sg r) := by
  rw [continuousOn_iff_continuous_restrict, (toBox_cont.isClosedMap.isQuotientMap toBox_cont toBox_surj).continuous_iff]
  refine Continuous.congr ?_ fun p => (eigenvalueAt_toBox p h g).symm
  simp only [sphericalHeckeEigenvalue₂, finsum_mem_eq_finite_toFinset_sum _ (Set.finite_of_ncard_ne_zero (deg_ne v g))]
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetProd _ fun i _ =>
    ((continuous_apply i).comp (continuous_apply _)).subtype_val.zpow₀ _ fun p => .inl (ann_ne (Subtype.prop _)))

theorem continuousOn_eigenvalueWord {l : LocalElementWord k r} (h : ∀ p ∈ l, p.1 ∉ Sg) : ContinuousOn (evW l) (Box Sg r) :=
  continuousOn_list_prod l fun p hp => continuousOn_eigenvalueAt (h p hp) _

theorem boundedMeasurable_box_indicator {f : Dat k → ℂ} (h : ContinuousOn f (Box Sg r)) : IsBoundedMeasurable₃ ((Box Sg r).indicator f) := by
  obtain ⟨B, hB⟩ := box_compact.exists_bound_of_continuousOn h
  refine ⟨?_, max B 0, fun x => ?_⟩
  · rw [← Set.piecewise_eq_indicator]
    exact h.measurable_piecewise continuousOn_const box_compact.isClosed.measurableSet
  · by_cases hx : x ∈ Box Sg r <;> simp [hx, hB]

def Words (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Submonoid (Dat k → ℂ) where
  carrier := {f | ∃ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) ∧ f = fun x => evW l x * star (evW l' x)}
  one_mem' := ⟨[], [], by simp, by funext x; simp [evW]⟩
  mul_mem' := by
    rintro _ _ ⟨a, a', ha, rfl⟩ ⟨b, b', hb, rfl⟩
    refine ⟨a ++ b, a' ++ b', ?_, funext fun x => ?_⟩
    · simp only [List.forall_mem_append] at ha hb ⊢
      exact ⟨⟨ha.1, hb.1⟩, ha.2, hb.2⟩
    · simp only [evW, List.map_append, List.prod_append, star_mul, Pi.mul_apply]; ring

theorem isMixedSpectralMeasure_symm {w w' : RamanujanSelberg.G k r → ℂ} {ν d} (h : Z.IsMixedSpectralMeasure Sg w' w ν d) : Z.IsMixedSpectralMeasure Sg w w' ν fun x => star (d x) := by
  refine ⟨h.1, continuous_star.measurable.comp h.2.1, fun x => (norm_star _).trans_le (h.2.2.1 x), h.2.2.2.1,
    fun l l' hl => ?_⟩
  have := congrArg (starRingEnd ℂ) (h.2.2.2.2 l' l (List.forall_mem_append.2 (List.forall_mem_append.1 hl).symm))
  simpa only [← integral_conj, map_mul, RCLike.star_def, Complex.conj_conj, mul_comm _ (evW l _),
    mul_comm _ (hkW l w _)] using this

variable [NeZero r]

theorem box_ext {x y : Dat k} (hx : x ∈ Box Sg r) (hy : y ∈ Box Sg r)
    (h : ∀ v ∉ Sg, ∀ g : GL (Fin r) (v.adicCompletion k), evX x v g = evX y v g) : x = y := by
  funext v m
  by_cases hv : v ∈ Sg
  · rw [hx.1 v hv, hy.1 v hv]
  obtain ⟨t, a, b⟩ := hx.2 v hv
  obtain ⟨t', a', b'⟩ := hy.2 v hv
  have n := fun i => ann_ne (a i)
  have n' := fun i => ann_ne (a' i)
  rw [b, b']
  exact powerSum_eq_of_heckeEigenvalue_eq v n n' (fun g => by rw [← eigenvalueAt_eq_heckeEigenvalue v n b, ← eigenvalueAt_eq_heckeEigenvalue v n' b', h v hv]) m

theorem sep_words : Sep (Box Sg r) (Words Sg r) where
  cpt := box_compact
  cont := by
    rintro _ ⟨l, l', h, rfl⟩
    exact (continuousOn_eigenvalueWord (List.forall_mem_append.1 h).1).mul (continuousOn_eigenvalueWord (List.forall_mem_append.1 h).2).star
  star_mem := by
    rintro _ ⟨l, l', h, rfl⟩
    exact ⟨l', l, List.forall_mem_append.2 (List.forall_mem_append.1 h).symm, funext fun x => star_mul_star _ _⟩
  sep x hx y hy h := box_ext hx hy fun v hv g => by
    simpa [evW] using h _ ⟨[⟨v, g⁻¹⟩], [], by simpa using hv, rfl⟩

theorem isMixedSpectralMeasure_uniq {w w' : RamanujanSelberg.G k r → ℂ} {ν ν' d d'} (h : Z.IsMixedSpectralMeasure Sg w w' ν d) (h' : Z.IsMixedSpectralMeasure Sg w w' ν' d')
    {F : Dat k → ℂ} (hF : IsBoundedMeasurable₃ F) : ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν' := by
  have e : ∀ F : Dat k → ℂ, ∑ i, ∫ x, F x * ![d, -d'] i x ∂![ν, ν'] i = 0 ↔ ∫ x, F x * d x ∂ν = ∫ x, F x * d' x ∂ν' :=
    fun F => by simp [integral_neg, add_neg_eq_zero]
  refine (e F).1 ((sep_words (Sg := Sg) (r := r)).moments ![ν, ν'] ![d, -d']
    (Fin.forall_fin_two.2 ⟨⟨h.1, ⟨h.2.1, 1, h.2.2.1⟩, h.2.2.2.1⟩,
    h'.1, (bm _).neg_mem ⟨h'.2.1, 1, h'.2.2.1⟩, h'.2.2.2.1⟩) ?_ hF)
  rintro _ ⟨l, l', hl, rfl⟩
  exact (e _).2 ((h.2.2.2.2 l l' hl).trans (h'.2.2.2.2 l l' hl).symm)

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
