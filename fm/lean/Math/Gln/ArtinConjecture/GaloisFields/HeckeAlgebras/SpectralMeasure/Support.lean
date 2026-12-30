import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.RightInvariance
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Symmetry
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section carrier
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem q_gt (v : RamanujanSelberg.Pl k) : (1 : ℝ) < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

def ps (t : Fin r → ℂ) : ℕ → ℂ := fun m => ∑ i, t i ^ m

def Ann (v : RamanujanSelberg.Pl k) (r : ℕ) : Set (Fin r → ℂ) :=
  {t | ∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}

def SpectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Set (Dat k) := {x | (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
  (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m}

def LocalSpectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (v : RamanujanSelberg.Pl k) : Set (ℕ → ℂ) :=
  if v ∈ Sg then {0} else ps '' Ann v r

theorem ann_ne {v : RamanujanSelberg.Pl k} {t : Fin r → ℂ} (h : t ∈ Ann v r) (i : Fin r) : t i ≠ 0 := by
  have h1 : 0 < RamanujanSelberg.q v ^ (-(r : ℝ)) := Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _
  exact norm_pos_iff.1 (h1.trans_le (h i).1)

theorem ann_compact (v : RamanujanSelberg.Pl k) : IsCompact (Ann v r) := by
  have : Ann v r = Set.pi Set.univ (fun _ => {z : ℂ | RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}) := by
    ext t; simp [Ann]
  rw [this]
  refine isCompact_univ_pi fun _ => (isCompact_closedBall (0 : ℂ) (RamanujanSelberg.q v ^ (r : ℝ))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun z hz => by simpa using hz.2

theorem ps_cont : Continuous (ps (r := r)) :=
  continuous_pi fun m => continuous_finsetSum _ fun i _ => (continuous_apply i).pow m

theorem spectralCarrier_eq_pi (Sg : Finset (RamanujanSelberg.Pl k)) : SpectralCarrier Sg r = Set.pi Set.univ (LocalSpectralCarrier Sg r) := by
  ext x
  simp only [SpectralCarrier, LocalSpectralCarrier, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ Sg
    · rw [if_pos hv]; exact h1 v hv
    · rw [if_neg hv]
      obtain ⟨t, ht, e⟩ := h2 v hv
      exact ⟨t, ht, funext fun m => (e m).symm⟩
  · intro h
    refine ⟨fun v hv => by simpa [hv] using h v, fun v hv => ?_⟩
    have := h v
    rw [if_neg hv] at this
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, fun m => (congrFun e m).symm⟩

theorem isCompact_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) : IsCompact (SpectralCarrier Sg r) := by
  rw [spectralCarrier_eq_pi]
  refine isCompact_univ_pi fun v => ?_
  unfold LocalSpectralCarrier
  split_ifs
  · exact isCompact_singleton
  · exact (ann_compact v).image ps_cont

theorem perm_of_map {t s : Fin r → ℂ} (h : Finset.univ.val.map t = Finset.univ.val.map s) :
    ∃ σ : Equiv.Perm (Fin r), s = t ∘ σ := by
  have hc : ∀ z, Fintype.card {i // s i = z} = Fintype.card {i // t i = z} := fun z => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at this
    have e : ∀ u : Fin r → ℂ, (Finset.univ.filter fun x => u x = z).card =
        (Multiset.filter (fun a => z = u a) Finset.univ.val).card := fun u => by
      rw [Finset.card_def, Finset.filter_val]; congr 1; exact Multiset.filter_congr fun x _ => eq_comm
    rw [e, e]; exact this.symm
  let e : ∀ z, {i // s i = z} ≃ {i // t i = z} := fun z => Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem esymm_of_ps {t s : Fin r → ℂ} (h : ps t = ps s) :
    ∀ j, (Finset.univ.val.map t).esymm j = (Finset.univ.val.map s).esymm j := by
  have key : ∀ (u : Fin r → ℂ) (j : ℕ), (j : ℂ) * (Finset.univ.val.map u).esymm j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map u).esymm a.1 * ps u a.2 := by
    intro u j
    have := congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℂ j)
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      MvPolynomial.psum, MvPolynomial.aeval_X] at this
    unfold ps
    exact this
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Multiset.esymm]
    have e1 := key t j
    have e2 := key s j
    have e3 : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map t).esymm a.1 * ps t a.2 =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map s).esymm a.1 * ps s a.2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [ih a.1 (Finset.mem_filter.1 ha).2, h]
    rw [e3, ← e2] at e1
    exact mul_left_cancel₀ (by exact_mod_cast hj.ne') e1

theorem ps_eq_of_map {t s : Fin r → ℂ} (h : Finset.univ.val.map t = Finset.univ.val.map s) : ps t = ps s := by
  obtain ⟨σ, rfl⟩ := perm_of_map h
  funext m
  show ∑ i, t i ^ m = ∑ i, (t ∘ σ) i ^ m
  exact (Equiv.sum_comp σ (fun i => t i ^ m)).symm

theorem map_of_ps {t s : Fin r → ℂ} (h : ps t = ps s) : Finset.univ.val.map t = Finset.univ.val.map s :=
  RamanujanSelberg.HeckeCosetSatake.vieta (by simp) fun i _ => esymm_of_ps h i

end carrier

section lam
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem exists_finset_heckeEigenvalue_eq_sum (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ∃ S : Finset (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r), ∀ t : Fin r → ℂ,
      sphericalHeckeEigenvalue₂ v t g = ∑ c ∈ S, dl v (1 / 2) (iwasawaExponents v c.out) * ∏ i, t i ^ iwasawaExponents v c.out i := by
  obtain ⟨S, hSo, -⟩ := exists_finset_hecke_eq_sum (k := k) v g
  exact ⟨S, fun t => by unfold sphericalHeckeEigenvalue₂; rw [← hSo, finsum_mem_coe_finset]⟩

theorem continuousOn_heckeEigenvalue (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ContinuousOn (fun t : Fin r → ℂ => sphericalHeckeEigenvalue₂ v t g) {t | ∀ i, t i ≠ 0} := by
  obtain ⟨S, hS⟩ := exists_finset_heckeEigenvalue_eq_sum v g
  simp_rw [hS]
  refine continuousOn_finsetSum _ fun c _ => continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
  exact (continuous_apply i).continuousOn.zpow₀ _ fun t ht => Or.inl (ht i)

def Fv' (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (y : ℕ → ℂ) : ℂ :=
  if h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, y m = ∑ i, t i ^ m then sphericalHeckeEigenvalue₂ v h.choose g else 0

theorem evalDatum_eq_localEigenvalue (x : Dat k) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) : evX x v g = Fv' v g (x v) := rfl

theorem localEigenvalue_powerSum_eq_heckeEigenvalue (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) :
    Fv' v g (ps t) = sphericalHeckeEigenvalue₂ v t g := by
  have hex : ∃ t' : Fin r → ℂ, (∀ i, t' i ≠ 0) ∧ ∀ m, ps t m = ∑ i, t' i ^ m := ⟨t, ht, fun m => rfl⟩
  unfold Fv'
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have e : ps hex.choose = ps t := funext fun m => (h2 m).symm
  obtain ⟨σ, hσ⟩ := perm_of_map (map_of_ps e)
  exact (ArtinGaloisProofs.a12_satake.lamG_comp_perm v h1 σ g).symm.trans (congrArg (fun u => sphericalHeckeEigenvalue₂ v u g) hσ.symm)

theorem evalDatum_eq_heckeEigenvalue {x : Dat k} {v : RamanujanSelberg.Pl k} {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) (hx : ∀ m, x v m = ∑ i, t i ^ m)
    (g : GL (Fin r) (v.adicCompletion k)) : evX x v g = sphericalHeckeEigenvalue₂ v t g := by
  rw [evalDatum_eq_localEigenvalue, show x v = ps t from funext hx, localEigenvalue_powerSum_eq_heckeEigenvalue v g ht]

theorem heckeEigenvalue_minuscule₂ [NeZero r] (v : RamanujanSelberg.Pl k) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) {i : ℕ} (hi : i ≤ r) :
    sphericalHeckeEigenvalue₂ v t (tμ r v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i))) = ArtinGaloisProofs.a12_satake.cc v t i := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) (tμ r v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)))
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t _ hJ]
  have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := v) ht).2 i hi J hJ 1
  simp only [one_mul] at this
  rw [this, iwasawaSphericalFunction_of_integral (one_mem _), mul_one]

theorem sep [NeZero r] {Sg : Finset (RamanujanSelberg.Pl k)} {x y : Dat k} (hx : x ∈ SpectralCarrier Sg r) (hy : y ∈ SpectralCarrier Sg r)
    (hne : x ≠ y) : ∃ v ∉ Sg, ∃ g : GL (Fin r) (v.adicCompletion k), evX x v g ≠ evX y v g := by
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ y v := by
    by_contra h; push Not at h; exact hne (funext h)
  have hvS : v ∉ Sg := fun h => hv ((hx.1 v h).trans (hy.1 v h).symm)
  obtain ⟨t, tA, ex⟩ := hx.2 v hvS
  obtain ⟨s, sA, ey⟩ := hy.2 v hvS
  have tn : ∀ i, t i ≠ 0 := ann_ne (v := v) tA
  have sn : ∀ i, s i ≠ 0 := ann_ne (v := v) sA
  by_contra hall
  push Not at hall
  apply hv
  have hes : ∀ i ≤ r, (Finset.univ.val.map t).esymm i = (Finset.univ.val.map s).esymm i := by
    intro i hi
    have := hall v hvS (tμ r v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)))
    rw [evalDatum_eq_heckeEigenvalue tn ex, evalDatum_eq_heckeEigenvalue sn ey, heckeEigenvalue_minuscule₂ v tn hi, heckeEigenvalue_minuscule₂ v sn hi] at this
    unfold ArtinGaloisProofs.a12_satake.cc at this
    rw [Finset.esymm_map_val, Finset.esymm_map_val]
    exact mul_left_cancel₀ (by exact_mod_cast (δnh_pos _).ne') this
  have hm : Finset.univ.val.map t = Finset.univ.val.map s :=
    RamanujanSelberg.HeckeCosetSatake.vieta (by simp) fun i hi => hes i (by simpa using hi)
  have := ps_eq_of_map hm
  funext m
  rw [ex, ey]; exact congrFun this m

end lam

theorem cont_of_quot {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {p : X → Y} (hp : Continuous p) {f : Y → Z} (hf : ContinuousOn (f ∘ p) K) :
    ContinuousOn f (p '' K) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  obtain ⟨u, hu, hue⟩ := (continuousOn_iff_isClosed.1 hf) T hT
  refine ⟨p '' (u ∩ K), ((hK.inter_left hu).image hp).isClosed, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have : x ∈ (f ∘ p) ⁻¹' T ∩ K := ⟨hy, hx⟩
    rw [hue] at this
    exact ⟨⟨x, ⟨this.1, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxu, hxK⟩, rfl⟩, -⟩
    have : x ∈ u ∩ K := ⟨hxu, hxK⟩
    rw [← hue] at this
    exact ⟨this.1, x, hxK, rfl⟩

section evc
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem continuousOn_evalDatum_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ContinuousOn (fun x : Dat k => evX x v g) (SpectralCarrier Sg r) := by
  by_cases hv : v ∈ Sg
  · refine (continuousOn_const (c := evX (0 : Dat k) v g)).congr fun x hx => ?_
    simp only [evalDatum_eq_localEigenvalue, hx.1 v hv]; rfl
  · have hF : ContinuousOn (Fv' v g) (ps '' Ann v r) := by
      refine cont_of_quot (ann_compact v) ps_cont ?_
      refine ((continuousOn_heckeEigenvalue v g).mono fun t ht => ann_ne ht).congr fun t ht => ?_
      exact localEigenvalue_powerSum_eq_heckeEigenvalue v g (ann_ne ht)
    refine hF.comp (continuous_apply v).continuousOn fun x hx => ?_
    obtain ⟨t, ht, e⟩ := hx.2 v hv
    exact ⟨t, ht, funext fun m => (e m).symm⟩

theorem continuousOn_evalHeckeWord_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (l : LocalElementWord k r) : ContinuousOn (fun x : Dat k => evW l x) (SpectralCarrier Sg r) := by
  induction l with
  | nil => exact continuousOn_const
  | cons p l ih =>
    have e : (fun x : Dat k => evW (p :: l) x) = fun x => evX x p.1 p.2⁻¹ * evW l x := funext fun x => by
      simp [evW]
    rw [e]; exact (continuousOn_evalDatum_spectralCarrier Sg p.1 _).mul ih

end evc

section det
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance cPl : Countable (RamanujanSelberg.Pl k) := SymplecticTransfer.countPl

example : BorelSpace (Dat k) := inferInstance
example : TopologicalSpace.PseudoMetrizableSpace (Dat k) := inferInstance

def LL {n : ℕ} (c : Fin n → ℂ) (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ) (G : Dat k → ℂ) : ℂ :=
  ∑ j, c j * ∫ x, G x * d j x ∂ν j

def Hyp (r : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (ν : Fin n → Measure (Dat k)) (d : Fin n → Dat k → ℂ) : Prop :=
  ∀ j, IsFiniteMeasure (ν j) ∧ Measurable (d j) ∧ (∀ x, ‖d j x‖ ≤ 1) ∧ ∀ᵐ x ∂ν j, x ∈ SpectralCarrier Sg r

variable {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} {c : Fin n → ℂ} {ν : Fin n → Measure (Dat k)} {d : Fin n → Dat k → ℂ}

theorem measurableSet_spectralCarrier : MeasurableSet (SpectralCarrier Sg r) := (isCompact_spectralCarrier Sg).isClosed.measurableSet

theorem int_of_bdd (hy : Hyp r Sg ν d) {G : Dat k → ℂ} (j : Fin n) (hm : AEStronglyMeasurable G (ν j)) {B : ℝ}
    (hB : ∀ x ∈ SpectralCarrier Sg r, ‖G x‖ ≤ B) : Integrable (fun x => G x * d j x) (ν j) := by
  have := (hy j).1
  refine ⟨hm.mul (hy j).2.1.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := B) ?_⟩
  filter_upwards [(hy j).2.2.2] with x hx
  rw [norm_mul]
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  calc ‖G x‖ * ‖d j x‖ ≤ B * 1 := mul_le_mul (hB x hx) ((hy j).2.2.1 x) (norm_nonneg _) h0
    _ = B := mul_one B

theorem aestronglyMeasurable_of_continuousOn_spectralCarrier (hy : Hyp r Sg ν d) {G : Dat k → ℂ} (hG : ContinuousOn G (SpectralCarrier Sg r)) (j : Fin n) :
    AEStronglyMeasurable G (ν j) := by
  have e := Measure.restrict_eq_self_of_ae_mem (hy j).2.2.2
  rw [← e]; exact hG.aestronglyMeasurable measurableSet_spectralCarrier

theorem int_of_cont (hy : Hyp r Sg ν d) {G : Dat k → ℂ} (hG : ContinuousOn G (SpectralCarrier Sg r)) (j : Fin n) :
    Integrable (fun x => G x * d j x) (ν j) := by
  obtain ⟨B, hB⟩ := (isCompact_spectralCarrier Sg).exists_bound_of_continuousOn hG
  exact int_of_bdd hy j (aestronglyMeasurable_of_continuousOn_spectralCarrier hy hG j) hB

theorem LL_add_of_integrable {G₁ G₂ : Dat k → ℂ} (h1 : ∀ j, Integrable (fun x => G₁ x * d j x) (ν j))
    (h2 : ∀ j, Integrable (fun x => G₂ x * d j x) (ν j)) :
    LL c ν d (fun x => G₁ x + G₂ x) = LL c ν d G₁ + LL c ν d G₂ := by
  unfold LL
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← integral_add (h1 j) (h2 j)]
  congr 1; congr 1; funext x; ring

theorem LL_const_mul (a : ℂ) (G : Dat k → ℂ) : LL c ν d (fun x => a * G x) = a * LL c ν d G := by
  unfold LL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm a, ← integral_const_mul a]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

theorem integralFunctional_sub {G₁ G₂ : Dat k → ℂ} (h1 : ∀ j, Integrable (fun x => G₁ x * d j x) (ν j))
    (h2 : ∀ j, Integrable (fun x => G₂ x * d j x) (ν j)) :
    LL c ν d (fun x => G₁ x - G₂ x) = LL c ν d G₁ - LL c ν d G₂ := by
  have h2' : ∀ j, Integrable (fun x => ((-1 : ℂ) * G₂ x) * d j x) (ν j) := fun j => by
    simpa [neg_mul] using (h2 j).neg
  have := LL_add_of_integrable (c := c) h1 h2'
  rw [LL_const_mul] at this
  rw [show (fun x => G₁ x - G₂ x) = fun x => G₁ x + (-1) * G₂ x from funext fun x => by ring, this]; ring

theorem norm_LL_le (hy : Hyp r Sg ν d) {G : Dat k → ℂ} {B : ℝ} (hB : ∀ x ∈ SpectralCarrier Sg r, ‖G x‖ ≤ B) :
    ‖LL c ν d G‖ ≤ (∑ j, ‖c j‖ * (ν j).real Set.univ) * B := by
  unfold LL
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have := (hy j).1
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [mul_comm]
  refine norm_integral_le_of_norm_le_const ?_
  filter_upwards [(hy j).2.2.2] with x hx
  rw [norm_mul]
  have h0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  calc ‖G x‖ * ‖d j x‖ ≤ B * 1 := mul_le_mul (hB x hx) ((hy j).2.2.1 x) (norm_nonneg _) h0
    _ = B := mul_one B

end det
end ArtinGaloisProofs.HeckeSpectralMeasurePair
