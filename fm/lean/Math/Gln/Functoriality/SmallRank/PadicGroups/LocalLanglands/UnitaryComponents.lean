import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnramifiedTower
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.SymmetricPowers
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass)
namespace exp
variable {x : Pt} {n : ℕ}
theorem core (S : SupercuspidalCorrespondenceExists) {c : Cl x} (h : Cu c) : ∃ a, rec' x _ c.out.2 = {((a, 0), nx c)} := by
  have R := continuous_galois_character_reciprocity.rr (x := x) S
  have P := recs.locP S
  have sc := continuous_galois_character_reciprocity.sc_out h
  have ne : Nonempty (Fin c.out.1) := ⟨⟨0, sc.1⟩⟩
  obtain ⟨a, t, e⟩ := (R.sc _ c.out.2 ne sc.2.1).1 sc.2.2
  have e1 : rec' x _ (c.out.2.tw ((-t : ℝ) : ℂ)) = {((a, 0), 0)} := by
    rw [Red.rec_tw LocalCoefficients.wlf P.ht sc.2.1, e, AutomorphicRepresentationsGL.Ex.twistParam_ofReal]; simp [SymmetricPowerDeduction.Loc.shift]
  obtain ⟨δ, i⟩ := (P.z93 x _ _ ne (AutomorphicRepresentationsGL.Lc.good_tw sc.2.1 _)).2 ⟨_, e1⟩
  have d : AutomorphicRepresentationsGL.InD c.out.2 t := ⟨δ, AutomorphicRepresentationsGL.ZelevinskyClassification.tr (by simpa using LocalHarmonicAnalysis.DescendingProductExponents.iso_twist_neg_twist c.out.2 (t : ℂ)) (AutomorphicRepresentationsGL.ZelevinskyClassification.iso_tw (t : ℂ) i)⟩
  have := (LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ d).2
  rw [LocalHarmonicAnalysis.LinkedSegments.cl_out] at this
  exact ⟨a, by rw [e, this]⟩
theorem wc_tw_nu_eq_chP (S : SupercuspidalCorrespondenceExists) {c : Cl x} (h : Cu c) {a} (e : rec' x _ c.out.2 = {((a, 0), nx c)}) (t : ℝ) :
    wc x (tw (nu x t) c) = chP x {((a, 0), nx c + t)} := by
  have sc := continuous_galois_character_reciprocity.sc_out h
  have g := AutomorphicRepresentationsGL.Lc.good_tw sc.2.1 (t : ℂ)
  rw [tw_re, unramifiedTwistClass, recs.rec_out S g, Red.rec_tw LocalCoefficients.wlf (recs.locP S).ht sc.2.1, e, AutomorphicRepresentationsGL.Ex.twistParam_ofReal]
  simp [SymmetricPowerDeduction.Loc.shift]
theorem str_sum (S : SupercuspidalCorrespondenceExists) {c : Cl x} (h : Cu c) {a} (e : rec' x _ c.out.2 = {((a, 0), nx c)}) (k : ℕ) :
    ((str (c, k)).map (wc x)).sum = chP x {((a, k), nx c)} := by
  have step : ∀ i : ℕ, wc x (tw (nu x ((i : ℂ) - (k : ℂ) / 2)) c) =
      a.1 * nrm x.k x.P ((nx c : ℂ) + ((i : ℂ) - (k : ℂ) / 2)) := fun i => by
    have := wc_tw_nu_eq_chP S h e ((i : ℝ) - (k : ℝ) / 2)
    push_cast at this
    rw [this]
    simp [chP, seg]
  have l : ((str (c, k)).map (wc x)).sum = ∑ i ∈ Finset.range (k + 1), wc x (tw (nu x ((i : ℂ) - (k : ℂ) / 2)) c) := by
    simp [str, Multiset.map_map, Finset.sum]
  rw [l, Finset.sum_congr rfl fun i _ => step i]
  have r : chP x {((a, k), nx c)} = a.1 * ∑ i ∈ Finset.range (k + 1), nrm x.k x.P ((nx c : ℂ) + (k : ℂ) / 2 - i) := by
    simp [chP, seg]
  rw [r, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have e2 : k + 1 - 1 - i = k - i := by omega
  rw [e2, Nat.cast_sub this]
  congr 2
  ring
theorem chP_map_eq_sum {ι : Type*} (M : Multiset ι) (f : ι → (locOf x).Irr × ℝ) :
    chP x (M.map f) = (M.map fun p => chP x {f p}).sum := by
  simp [chP, Multiset.map_map]
theorem par_of (S : SupercuspidalCorrespondenceExists) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {M : Multiset (Cl x × ℕ)}
    (hs : supp (cl ρ) = M.bind str) (sm : Sm M) (sp : SmP (rec' x _ ρ)) :
    ∃ A : Cl x → BoundedIrreducibleWeilCharacter x.k x.P, rec' x _ ρ = M.map fun p => ((A p.1, p.2), nx p.1) := by
  have : ∀ c : Cl x, ∃ a, Cu c → rec' x _ c.out.2 = {((a, 0), nx c)} := fun c => by
    by_cases h : Cu c
    · obtain ⟨a, e⟩ := core S h
      exact ⟨a, fun _ => e⟩
    · exact ⟨trivialIrreducibleWeilCharacter _ _, fun h' => absurd h' h⟩
  choose A hA using this
  have sm' := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm
  refine ⟨A, exP x _ _ sp (fun a m => ?_) ((recs.paramChar_eq_iff_support_eq _ _).1 ?_)⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 m
    exact (sm' p hp).2
  · rw [recs.paramChar_rec_eq_sum_support S g, hs, Multiset.map_bind, Multiset.sum_bind, chP_map_eq_sum]
    refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
    exact str_sum S (sm' p hp).1 (hA _ (sm' p hp).1) p.2
theorem cu_and_nx_tw_nu {c : Cl x} (h : Cu c) (i k : ℕ) :
    Cu (tw (nu x ((i : ℂ) - (k : ℂ) / 2)) c) ∧ nx (tw (nu x ((i : ℂ) - (k : ℂ) / 2)) c) = nx c + ((i : ℝ) - (k : ℝ) / 2) := by
  have e : ((i : ℂ) - (k : ℂ) / 2) = (((i : ℝ) - (k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨h.tw (nu_cont _), ?_⟩
  rw [e, tw_re, LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add h.pos]
theorem mem_str {c : Cl x} {p : Cl x × ℕ} : c ∈ str p ↔ ∃ i : ℕ, i ≤ p.2 ∧ c = tw (nu x ((i : ℂ) - (p.2 : ℂ) / 2)) p.1 := by
  show c ∈ (Finset.range (p.2 + 1)).val.map _ ↔ _
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.2 (Nat.lt_succ_iff.2 hi), rfl⟩
theorem ex_iff {c : Cl x} (h : Cu c) : Ex c 0 ↔ nx c = 0 :=
  ⟨fun q => q.nx h.pos, fun q => q ▸ hasCentralExponent_of_cuspidal h⟩
end exp
theorem uniP_of_in (I : AutomorphicTensorProduct.In) : UnitaryCuspidalParameters := fun S k _ π v u => by
  obtain ⟨g, w, G, d, gp, -, -, -, -, hsat, -, -, -⟩ := I.glob k _ π.f v π.2
  obtain ⟨M, s, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_inputs I k π v u
  have sp : SmP (π.f.par (ptV k v)) := LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (recs.locP S) LocalHarmonicAnalysis.locAll.1 (ptV k v) _ π.f π.2 u
  obtain ⟨A, e⟩ := exp.par_of (x := ptV k v) S g s.supp sm sp
  have e' : π.f.par (ptV k v) = M.map fun p => ((A p.1, p.2), nx p.1) := e
  have sm' := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm
  have f1 : (∀ a ∈ π.f.par (ptV k v), a.2 = 0) ↔ ∀ p ∈ M, nx p.1 = 0 := by
    rw [e']; exact Multiset.forall_mem_map_iff
  have f3 : (∀ a ∈ sup (π.f.par (ptV k v)), a.2 = 0) ↔ ∀ p ∈ M, p.2 = 0 ∧ nx p.1 = 0 := by
    constructor
    · intro h p hp
      have am : ((A p.1, p.2), nx p.1) ∈ π.f.par (ptV k v) := e' ▸ Multiset.mem_map_of_mem _ hp
      have h1 := h _ (exp.mem_sup.2 ⟨_, am, 0, Nat.zero_le _, rfl⟩)
      have h2 := h _ (exp.mem_sup.2 ⟨_, am, p.2, le_rfl, rfl⟩)
      simp only [Nat.cast_zero] at h1 h2
      have z : (p.2 : ℝ) = 0 := by linarith
      exact ⟨by exact_mod_cast z, by linarith⟩
    · intro h a ha
      obtain ⟨b, hb, j, hj, rfl⟩ := exp.mem_sup.1 ha
      rw [e'] at hb
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hb
      obtain ⟨z, z'⟩ := h p hp
      have : j = 0 := by simpa [z] using hj
      subst this
      simp [z, z']
  have f2 : (∀ c ∈ supp (localComponentClass π.f v), Ex c 0) ↔ ∀ p ∈ M, p.2 = 0 ∧ nx p.1 = 0 := by
    rw [show supp (localComponentClass π.f v) = M.bind str from s.supp]
    constructor
    · intro h p hp
      have q : ∀ i : ℕ, i ≤ p.2 → nx p.1 + ((i : ℝ) - (p.2 : ℝ) / 2) = 0 := fun i hi => by
        have c := exp.cu_and_nx_tw_nu (sm' p hp).1 i p.2
        rw [← c.2, ← exp.ex_iff c.1]
        exact h _ (Multiset.mem_bind.2 ⟨p, hp, exp.mem_str.2 ⟨i, hi, rfl⟩⟩)
      have h1 := q 0 (Nat.zero_le _)
      have h2 := q p.2 le_rfl
      simp only [Nat.cast_zero] at h1
      have z : (p.2 : ℝ) = 0 := by linarith
      exact ⟨by exact_mod_cast z, by linarith⟩
    · intro h c hc
      obtain ⟨p, hp, hc⟩ := Multiset.mem_bind.1 hc
      obtain ⟨i, hi, rfl⟩ := exp.mem_str.1 hc
      obtain ⟨z, z'⟩ := h p hp
      have : i = 0 := by simpa [z] using hi
      subst this
      have c := exp.cu_and_nx_tw_nu (sm' p hp).1 0 p.2
      rw [exp.ex_iff c.1, c.2, z', z]
      simp
  refine ⟨sp, ⟨fun ⟨M', s', h⟩ => f1.2 fun p hp => (exp.ex_iff (sm' p hp).1).1 (h p (by rw [s.uniq s']; exact hp)),
    fun h => ⟨M, s, fun p hp => (exp.ex_iff (sm' p hp).1).2 (f1.1 h p hp)⟩⟩, f2.trans f3.symm, fun hS => ?_⟩
  obtain ⟨M', s', z⟩ := spherical_segments_are_points G π.2 g w hS
  have z' : ∀ p ∈ M, p.2 = 0 := fun p hp => z p (by rw [s.uniq s']; exact hp)
  obtain ⟨-, Z, hZ, hp⟩ := hsat hS
  have f4 : TensorProductLocalParameters.TpS π v ↔ ∀ c ∈ supp (localComponentClass π.f v), Ex c 0 := by
    constructor
    · rintro ⟨-, h⟩ c hc
      have h' : ∀ α ∈ sat (π.f.loc v), ‖α‖ = 1 := fun α m => h α (by simpa [satI] using m)
      obtain ⟨χ, k1, n1, rfl⟩ := unitarySupport_of_satake_norm_one I.glob π.2 hS h' c hc
      exact ex_one_iff.2 fun a => by rw [centralChar_charClass k1]; exact n1 a
    · intro h
      refine ⟨by simpa [SphI] using hS, fun α m => ?_⟩
      have m' : α ∈ sat (π.f.loc v) := by simpa [satI] using m
      rw [hZ] at m'
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m'
      have re := TensorLocalData.re_eq_of_hasCentralExponent_character (h _ (hp ▸ Multiset.mem_map_of_mem (fun y => ch (nu _ y)) hy))
      rw [norm_q]
      simp [re]
  rw [f4, f2, f1]
  exact ⟨fun h p hp => (h p hp).2, fun h p hp => ⟨z' p hp, h p hp⟩⟩
end LocalLanglandsCorrespondence
