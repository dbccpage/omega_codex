import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.WeakOfBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open DworkFamily.St (Fld Qb Gal)
open ArtinGalois.Fam (PlaceLiesAbove LiesOverWithResidueDegree SatAt IsAlmostSphericalCuspForm IsCuspidalBaseChange₃ CyclicBaseChangeHypothesis BaseChangeIsobaricSum)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement

variable {A M K : Fld} [NumberField A] [NumberField M] [NumberField K] {n : ℕ}

theorem satAt_of_sat {φ : RamanujanSelberg.G A n → ℂ} (h : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl A} {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) :
    SatAt w φ a :=
  ⟨φ, Submodule.subset_span ⟨h.2, h.1, Filter.Eventually.of_forall fun _ _ h => h⟩, h.1.ne, ha⟩

theorem satAt_uniq (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hC : LocalCorrespondence.LLC) (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} (h : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl A}
    {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨ar, ε, r, hL⟩ := hC.2.2.1
  obtain ⟨⟨V, hV⟩, -, hu⟩ := (hs A n φ hn h).1 ar ε r hL w
  obtain ⟨Φ, hΦ⟩ := (hC.2.1.1 (LocalCorrespondence.lf w)).2.2
  exact (((hu V a hV).1 ha).2 Φ hΦ).symm.trans (((hu V b hV).1 hb).2 Φ hΦ)

theorem sat_uniq (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hC : LocalCorrespondence.LLC) (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} (h : IsAlmostSphericalCuspForm φ) {w : RamanujanSelberg.Pl A}
    {a b : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) (hb : RamanujanSelberg.Sat w φ b) : a = b :=
  satAt_uniq hs hC hn h (satAt_of_sat h ha) (satAt_of_sat h hb)

theorem sat_unit {S : RamanujanSelberg.RealIsobaricSum A} (hu : S.Unitary) {v : RamanujanSelberg.Pl A} {a : Multiset ℂ} :
    S.HasIsobaricSatakeParameters v a ↔ ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  unfold RamanujanSelberg.RealIsobaricSum.HasIsobaricSatakeParameters
  simp [hu _]

def IsIsobaricBaseChange (φ : RamanujanSelberg.G A n → ℂ) (S : RamanujanSelberg.RealIsobaricSum K) : Prop :=
  S.Unitary ∧ S.rank = n ∧ (∀ i, ArtinGalois.Aut.Sph (S.f i).φ) ∧
    ∀ᶠ w' in cofinite, ∀ w f a, LiesOverWithResidueDegree w' w f → RamanujanSelberg.Sat w φ a → S.HasIsobaricSatakeParameters w' (a.map (· ^ f))

theorem map_pow_sum {ι : Type} [Fintype ι] (b : ι → Multiset ℂ) (f : ℕ) :
    (∑ i, b i).map (· ^ f) = ∑ i, (b i).map (· ^ f) :=
  map_sum (Multiset.mapAddMonoidHom (· ^ f)) b Finset.univ

theorem isIsobaricBaseChange_trans (h1 : A ≤ M) (h2 : M ≤ K) {φ : RamanujanSelberg.G A n → ℂ} {S : RamanujanSelberg.RealIsobaricSum M} (hS : IsIsobaricBaseChange φ S)
    (T : Fin S.r → RamanujanSelberg.RealIsobaricSum K) (hT : ∀ i, IsIsobaricBaseChange (S.f i).φ (T i)) :
    ∃ U : RamanujanSelberg.RealIsobaricSum K, IsIsobaricBaseChange φ U ∧ U.r = ∑ i, (T i).r := by
  let e := finSigmaFinEquiv (n := fun i => (T i).r)
  refine ⟨⟨∑ i, (T i).r, fun k => (T (e.symm k).1).f (e.symm k).2, fun k => (T (e.symm k).1).x (e.symm k).2⟩,
    ⟨fun k => (hT (e.symm k).1).1 (e.symm k).2, ?_, fun k => (hT (e.symm k).1).2.2.1 (e.symm k).2, ?_⟩, rfl⟩
  · show ∑ k, ((T (e.symm k).1).f (e.symm k).2).n = n
    rw [e.symm.sum_comp fun x : (i : Fin S.r) × Fin (T i).r => ((T x.1).f x.2).n, Fintype.sum_sigma]
    exact (Finset.sum_congr rfl fun i _ => (hT i).2.1).trans hS.2.1
  filter_upwards [ae_below h2 hS.2.2.2, eventually_all.2 fun i => (hT i).2.2.2] with w hw hT' v f a ho ha
  obtain ⟨u, f1, f2, ho1, ho2, rfl⟩ := liesOverWithResidueDegree_factor h1 h2 ho
  obtain ⟨b, hb, eb⟩ := (sat_unit hS.1).1 (hw u ho2.1 v f1 a ho1 ha)
  choose c hc ec using fun i => (sat_unit (hT i).1).1 (hT' i u f2 (b i) ho2 (hb i))
  refine (sat_unit fun k => (hT (e.symm k).1).1 (e.symm k).2).2
    ⟨fun k => c (e.symm k).1 (e.symm k).2, fun k => hc (e.symm k).1 (e.symm k).2, ?_⟩
  show a.map (· ^ (f1 * f2)) = _
  rw [e.symm.sum_comp fun x : (i : Fin S.r) × Fin (T i).r => c x.1 x.2, Fintype.sum_sigma]
  have : a.map (· ^ (f1 * f2)) = (a.map (· ^ f1)).map (· ^ f2) := by
    rw [Multiset.map_map]; simp [Function.comp_def, pow_mul]
  rw [this, eb, map_pow_sum]
  exact Finset.sum_congr rfl fun i _ => ec i

theorem one_le_r_of_isIsobaricBaseChange {φ : RamanujanSelberg.G A n → ℂ} (hn : 0 < n) {S : RamanujanSelberg.RealIsobaricSum K} (hS : IsIsobaricBaseChange φ S) : 1 ≤ S.r := by
  by_contra h
  have : S.rank = 0 := by
    unfold RamanujanSelberg.RealIsobaricSum.rank
    have e : S.r = 0 := by omega
    have : IsEmpty (Fin S.r) := by rw [e]; exact Fin.isEmpty
    simp
  have := hS.2.1
  omega

theorem exists_isIsobaricBaseChange (hI : BaseChangeIsobaricSum) {K' : Fld} [NumberField K'] {A : Fld} (hT : IsPrimeDegreeGaloisTower A K') :
    ∀ [NumberField A] [IsTotallyComplex A] (n : ℕ) (φ : RamanujanSelberg.G A n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ →
      ∃ S : RamanujanSelberg.RealIsobaricSum K', IsIsobaricBaseChange φ S := by
  induction hT using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _ n φ hn hc
    refine ⟨⟨1, fun _ => ArtinGalois.Fam.mkF hn φ hc.1, fun _ => 0⟩, fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, ArtinGalois.Fam.mkF],
      fun _ => hc.2, Filter.Eventually.of_forall fun w v f a ho ha => ?_⟩
    obtain ⟨v', f', hv'⟩ := exists_liesOverWithResidueDegree le_rfl w
    obtain ⟨P, hP, e1, e2⟩ := ho.1
    have : v = w := HeightOneSpectrum.ext (e2.symm.trans e1)
    subst this
    obtain rfl : f = 1 := deg_uniq ho ⟨ho.1, (pow_one _).symm⟩
    exact (sat_unit fun _ => rfl).2 ⟨fun _ => a, fun _ => ha, by simp⟩
  | @head A M hs hMK ih =>
    intro _ _ n φ hn hc
    obtain ⟨h, hd⟩ := hs
    have hMK' := le_of_isPrimeDegreeGaloisTower hMK
    have : FiniteDimensional ℚ M := FiniteDimensional.of_injective
      (IntermediateField.inclusion hMK').toLinearMap (IntermediateField.inclusion_injective hMK')
    have : NumberField M := ⟨⟩
    have : IsTotallyComplex M := by
      let _ : Algebra A M := (IntermediateField.inclusion h).toRingHom.toAlgebra
      exact isTotallyComplex_of_algebra A M
    obtain ⟨l, σ, hl, hC, hσ, hσ'⟩ := cycExt_of_step h hd
    obtain ⟨η, hη⟩ := eta_of_step h hd
    obtain ⟨S, hS⟩ := hI A M h l σ η hl hC hσ hσ' hη n hn φ hc
    choose T hT using fun i => ih _ (S.f i).φ (S.f i).pos ⟨(S.f i).cusp, hS.2.2.1 i⟩
    obtain ⟨U, hU, -⟩ := isIsobaricBaseChange_trans h hMK' hS T hT
    exact ⟨U, hU⟩

theorem r_eq_of_isIsobaricBaseChange (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC) (h : A ≤ K) {φ : RamanujanSelberg.G A n → ℂ}
    (hc : IsAlmostSphericalCuspForm φ) {S S' : RamanujanSelberg.RealIsobaricSum K} (hS : IsIsobaricBaseChange φ S) (hS' : IsIsobaricBaseChange φ S') : S.r = S'.r := by
  have key : ∀ {S : RamanujanSelberg.RealIsobaricSum K}, IsIsobaricBaseChange φ S → ∀ᶠ w in cofinite, ∀ v f a, LiesOverWithResidueDegree w v f → RamanujanSelberg.Sat v φ a →
      ∀ c, ArtinGalois.Aut.IsobaricHasSatakeParameter S w c ↔ c = a.map (· ^ f) := by
    intro S hS
    filter_upwards [hS.2.2.2] with w hw v f a ho ha c
    obtain ⟨b, hb, eb⟩ := (sat_unit hS.1).1 (hw v f a ho ha)
    constructor
    · rintro ⟨b', hb', rfl⟩
      rw [eb]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := satAt_uniq hs hC (S.f i).pos ⟨(S.f i).cusp, hS.2.2.1 i⟩ (hb' i)
        (satAt_of_sat ⟨(S.f i).cusp, hS.2.2.1 i⟩ (hb i))
      simp [hS.1 i, this]
    · rintro rfl
      exact ⟨b, fun i => satAt_of_sat ⟨(S.f i).cusp, hS.2.2.1 i⟩ (hb i), by simp [hS.1 _, eb]⟩
  obtain ⟨e, -⟩ := hB K S S' hS.1 hS'.1 hS.2.2.1 hS'.2.2.1 (by
    filter_upwards [key hS, key hS', ae_below h hc.2] with w h1 h2 h3 c
    obtain ⟨v, f, ho⟩ := exists_liesOverWithResidueDegree h w
    obtain ⟨a, ha⟩ := h3 v ho.1
    rw [h1 v f a ho ha c, h2 v f a ho ha c])
  simpa using Fintype.card_congr e

theorem isIsobaricBaseChange_of_baseChange {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) (hb : IsCuspidalBaseChange₃ φ φ') :
    IsIsobaricBaseChange φ (⟨1, fun _ => ArtinGalois.Fam.mkF hn φ' hb.2.1, fun _ => 0⟩ : RamanujanSelberg.RealIsobaricSum K) := by
  refine ⟨fun _ => rfl, by simp [RamanujanSelberg.RealIsobaricSum.rank, ArtinGalois.Fam.mkF], fun _ => hb.2.2.2.1, ?_⟩
  filter_upwards [hb.2.2.2.2] with w hw v f a ho ha
  exact (sat_unit fun _ => rfl).2 ⟨fun _ => a.map (· ^ f), fun _ => hw v f a ho ha, by simp⟩

theorem cuspidal_baseChange_of_cuspidal_composite (hI : BaseChangeIsobaricSum) (hs : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (hB : ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂) (hC : LocalCorrespondence.LLC) [IsTotallyComplex A]
    (h : A ≤ M) (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional A M ∧ IsGalois A M ∧ (Module.finrank A M).Prime)
    (hMK : IsPrimeDegreeGaloisTower M K) (hn : 0 < n) {φ : RamanujanSelberg.G A n → ℂ} {φ' : RamanujanSelberg.G K n → ℂ} (hb : IsCuspidalBaseChange₃ φ φ') :
    ∃ ψ : RamanujanSelberg.G M n → ℂ, IsCuspidalBaseChange₃ φ ψ ∧ IsCuspidalBaseChange₃ ψ φ' := by
  have hMK' := le_of_isPrimeDegreeGaloisTower hMK
  have : IsTotallyComplex M := by
    let _ : Algebra A M := (IntermediateField.inclusion h).toRingHom.toAlgebra
    exact isTotallyComplex_of_algebra A M
  have hc : IsAlmostSphericalCuspForm φ := ⟨hb.1, hb.2.2.1⟩
  obtain ⟨l, σ, hl, hCy, hσ, hσ'⟩ := cycExt_of_step h hd
  obtain ⟨η, hη⟩ := eta_of_step h hd
  obtain ⟨S, hS⟩ := hI A M h l σ η hl hCy hσ hσ' hη n hn φ hc
  choose T hT using fun i => exists_isIsobaricBaseChange hI hMK _ (S.f i).φ (S.f i).pos ⟨(S.f i).cusp, hS.2.2.1 i⟩
  obtain ⟨U, hU, hUr⟩ := isIsobaricBaseChange_trans h hMK' hS T hT
  have h1 : U.r = 1 := r_eq_of_isIsobaricBaseChange hs hB hC (h.trans hMK') hc hU (isIsobaricBaseChange_of_baseChange hn hb)
  have hr : S.r = 1 := by
    have hle : ∑ _i : Fin S.r, 1 ≤ ∑ i, (T i).r := Finset.sum_le_sum fun i _ => one_le_r_of_isIsobaricBaseChange (S.f i).pos (hT i)
    have := one_le_r_of_isIsobaricBaseChange hn hS
    simp at hle
    omega
  obtain ⟨r, g, x⟩ := S
  subst hr
  obtain ⟨hu, hrk, hsp, hae⟩ := hS
  obtain ⟨m, hm, ψ, hψ⟩ : ∃ (m : ℕ) (hm : m = (g 0).n) (ψ : RamanujanSelberg.G M m → ℂ), HEq ψ (g 0).φ := ⟨_, rfl, _, HEq.rfl⟩
  obtain rfl : m = n := by simpa [RamanujanSelberg.RealIsobaricSum.rank, hm] using hrk
  subst hm
  obtain rfl := eq_of_heq hψ
  have hcψ : IsAlmostSphericalCuspForm (g 0).φ := ⟨(g 0).cusp, hsp 0⟩
  have hst : ∀ᶠ u in cofinite, ∀ v f a, LiesOverWithResidueDegree u v f → RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat u (g 0).φ (a.map (· ^ f)) := by
    filter_upwards [hae] with u hu' v f a ho ha
    obtain ⟨b, hb', eb⟩ := (sat_unit hu).1 (hu' v f a ho ha)
    simp at eb
    rw [eb]; exact hb' 0
  refine ⟨(g 0).φ, ⟨hc.1, hcψ.1, hc.2, hcψ.2, hst⟩, hcψ.1, hb.2.1, hcψ.2, hb.2.2.2.1, ?_⟩
  filter_upwards [hb.2.2.2.2, ae_below hMK' hst, ae_below (h.trans hMK') hc.2] with w hw hu' ha' u f2 b ho hub
  obtain ⟨v, f1, hv⟩ := exists_liesOverWithResidueDegree h u
  obtain ⟨f, hwv⟩ : ∃ f, LiesOverWithResidueDegree w v f := by
    obtain ⟨v', f, hv'⟩ := exists_liesOverWithResidueDegree (h.trans hMK') w
    obtain ⟨u', g1, g2, o1, o2, -⟩ := liesOverWithResidueDegree_factor h hMK' hv'
    obtain rfl := place_below_unique₂ hMK' o2.1 ho.1
    obtain rfl := place_below_unique₂ h o1.1 hv.1
    exact ⟨f, hv'⟩
  obtain ⟨u', g1, g2, o1, o2, ef⟩ := liesOverWithResidueDegree_factor h hMK' hwv
  obtain rfl := place_below_unique₂ hMK' o2.1 ho.1
  obtain rfl := deg_uniq o2 ho
  obtain rfl := deg_uniq o1 hv
  obtain ⟨a, ha⟩ := ha' v hwv.1
  obtain rfl := sat_uniq hs hC hn hcψ hub (hu' u' o2.1 v g1 a o1 ha)
  rw [Multiset.map_map]
  have := hw v f a hwv ha
  simpa [Function.comp_def, ← pow_mul, ← ef] using this

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
