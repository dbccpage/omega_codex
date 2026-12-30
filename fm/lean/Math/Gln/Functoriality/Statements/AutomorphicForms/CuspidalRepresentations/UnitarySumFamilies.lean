import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace IsModerateCuspFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (Pl satR)
open CharactersWithLocalConditions (Fld)
open SymmetricPowerDeduction.Loc (Unr sat)
section
variable {k : Fld} [NumberField k] {n : ℕ}
theorem par_sph (S : SupercuspidalCorrespondenceExists) (π : Cusp k (Fin n)) (v : Pl k) :
    ((π.loc v).Sph ↔ Unr ((famC π).fin v)) ∧ ((π.loc v).Sph → sat ((famC π).fin v) = satR π v) := by
  have P : AutomorphicRepresentationsGL.LocalGLRepresentationTheorems := LocalLanglandsCorrespondence.recs.locP S
  have g : (π.loc v).Good := (LocalHarmonicAnalysis.locAll.1 _ _ π v).1.1
  refine ⟨P.cas (WeilDeligneTheory.ptV k v) _ _ g, fun s => ?_⟩
  obtain ⟨z, h, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g s
  obtain ⟨α, a, e⟩ := Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.loc v) α ∧ t = ms α) ⟨_, _, h, rfl⟩
  exact (Lt.hecke_sat LocalCoefficients.wlf P (x := WeilDeligneTheory.ptV k v) g a).2.trans e.symm
theorem sat_sum {l : SymmetricPowerDeduction.Loc} {r : ℕ} (φ : Fin r → l.Par) : sat (∑ i, φ i) = ∑ i, sat (φ i) :=
  map_sum (Multiset.mapAddMonoidHom _) φ Finset.univ
theorem fam_ext {φ ψ : TotallyRealAndCMFunctoriality.Fam k} (h1 : ∀ v, φ.fin v = ψ.fin v) (h2 : ∀ v, φ.re v = ψ.re v) (h3 : ∀ v, φ.co v = ψ.co v) :
    φ = ψ := by
  cases φ; cases ψ; congr
  exacts [funext h1, funext h2, funext h3]
end
section
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
theorem forms (FL : FormLink) {m : Fin r → ℕ} (σ : ∀ i, Rep F (m i)) (hc : ∀ i, (σ i).Cuspidal) (hu : ∀ i, (σ i).Unitary) :
    ∃ f : Fin r → RamanujanSelberg.Form F, ∀ i v a, (σ i).HasSatakeParameters v a → RamanujanSelberg.Sat v (f i).φ a := by
  have h : ∀ i, ∃ g : RamanujanSelberg.Form F, ∀ v a, (σ i).HasSatakeParameters v a → RamanujanSelberg.Sat v g.φ a := fun i => by
    obtain ⟨h1, -, f, hf, f0, h3⟩ := (FL F).1 _ (σ i) (hc i) (hu i)
    exact ⟨⟨m i, (hc i).1, f, h1 f hf f0⟩, h3⟩
  choose f hf using h
  exact ⟨f, hf⟩
def unitaryIsobaricSum (f : Fin r → RamanujanSelberg.Form F) : RamanujanSelberg.RealIsobaricSum F := ⟨r, f, 0⟩
theorem isob_unitary (f : Fin r → RamanujanSelberg.Form F) : (unitaryIsobaricSum f).Unitary := fun _ => rfl
theorem unitaryIsobaricSum_satake (f : Fin r → RamanujanSelberg.Form F) (v : Pl F) (c : Fin r → Multiset ℂ) (h : ∀ i, RamanujanSelberg.Sat v (f i).φ (c i)) :
    (unitaryIsobaricSum f).HasIsobaricSatakeParameters v (∑ i, c i) :=
  ⟨c, h, by simp [unitaryIsobaricSum]; rfl⟩
end
theorem famLink (FL : FormLink) : FamLink := by
  intro F _ _ b
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨π, h1, h2, h3⟩ := (FL F).2 f
    exact ⟨f.n, π, h1, h2, hf.mono fun v hv => h3 v _ hv⟩
  · rintro ⟨n, π, h1, h2, h3⟩
    obtain ⟨g1, -, f, hf, f0, g3⟩ := (FL F).1 n π h1 h2
    exact ⟨⟨n, h1.1, f, g1 f hf f0⟩, h3.mono fun v hv => g3 v _ hv⟩
theorem pole (FL : FormLink) (JS : TransferCuspidality.JacquetShalikaCuspidalityCriterion) : PoleCriterion := by
  intro F _ _ r m σ a h
  obtain ⟨f, hf⟩ := forms FL σ (fun i => (h i).1) fun i => (h i).2.1
  have ev : ∀ᶠ v in cofinite, (unitaryIsobaricSum f).HasIsobaricSatakeParameters v ((∑ i, a i) v) := by
    have e : ∀ᶠ v in cofinite, ∀ i, (σ i).HasSatakeParameters v (a i v) := eventually_all.2 fun i => (h i).2.2
    filter_upwards [e] with v hv
    rw [Finset.sum_apply]
    exact unitaryIsobaricSum_satake f v _ fun i => hf i v _ (hv i)
  obtain ⟨h1, h2, -⟩ := JS F (unitaryIsobaricSum f) (∑ i, a i) ev (.inl (isob_unitary f))
  exact h1.symm.trans h2
theorem unitary_sum_cuspidal_iff_family (kit : AutomorphicHypotheses) (L : CuspidalModelLifting) (FL : FormLink) (JS : TransferCuspidality.JacquetShalikaCuspidalityCriterion) : UnitarySumCuspidalIffFamily := by
  intro a ε rec hL k _ K _ _ σ
  have S := kit.sch
  refine ⟨fun n ρ π' b hk _ => ?_, fun ψ N b hS hF => ?_⟩
  · have key : ∀ v, ρ.HasSatakeParameters v (b v) ↔ Unr ((famC π').fin (plE σ v)) ∧ sat ((famC π').fin (plE σ v)) = b v := fun v => by
      rw [hk.sat]
      have t := par_sph S π' (plE σ v)
      constructor
      · rintro ⟨s, e⟩
        exact ⟨t.1.1 s, (t.2 s).trans e⟩
      · rintro ⟨u, e⟩
        have s := t.1.2 u
        exact ⟨s, (t.2 s).symm.trans e⟩
    exact ⟨fun h => h.mono fun v hv => (key v).1 hv, fun h => h.mono fun v hv => (key v).2 hv⟩
  · obtain ⟨r, m, π, y, hN, hi, rfl⟩ := hS
    have hU : ∀ i, (π i).Unitary := fun i => by
      obtain ⟨-, h, h0⟩ := hi i
      rw [Set.mem_singleton_iff.1 h0] at h
      simpa [HasDeterminantExponent, ArthurClozelStrongLifting.tw_zero] using h
    have hl := fun i => (L a ε rec hL k K σ (m i)).2 (hi i).1 (π i)
    choose R hR using hl
    have hu : ∀ i, (R i).Unitary := fun i => (hR i).uni.2 (hU i)
    obtain ⟨f, hf⟩ := forms FL R (fun i => (hR i).cusp) hu
    have hsat : ∀ᶠ v in cofinite, ∀ i, ∃ c, (R i).HasSatakeParameters v c :=
      eventually_all.2 fun i => ((FL K).1 _ (R i) (hR i).cusp (hu i) |>.2.1)
    have ev : ∀ᶠ v in cofinite, (unitaryIsobaricSum f).HasIsobaricSatakeParameters v (b v) := by
      filter_upwards [hsat, hF] with v hv hb
      choose c hc using hv
      have e : b v = ∑ i, c i := by
        rw [← hb.2]
        refine (sat_sum _).trans (Finset.sum_congr rfl fun i _ => ?_)
        obtain ⟨s, e⟩ := ((hR i).sat v _).1 (hc i)
        exact ((par_sph S (π i) _).2 s).trans e
      rw [e]
      exact unitaryIsobaricSum_satake f v c fun i => hf i v _ (hc i)
    refine ⟨⟨unitaryIsobaricSum f, isob_unitary f, ev⟩, fun hb => ?_⟩
    have r1 : r = 1 := (JS K (unitaryIsobaricSum f) b ev (.inl (isob_unitary f))).1.1 hb
    subst r1
    have hN' : N = m 0 := by simpa using hN
    subst hN'
    exact ⟨π 0, (hi 0).1, hU 0, fam_ext (fun v => by simp [sumParameterFamily, famC]) (fun v => by simp [sumParameterFamily, famC])
      fun v => by simp [sumParameterFamily, famC]⟩
end IsModerateCuspFunction
theorem tCm : TCm := fun kit L FL JS => ⟨IsModerateCuspFunction.unitary_sum_cuspidal_iff_family kit L FL JS, IsModerateCuspFunction.famLink FL, IsModerateCuspFunction.pole FL JS⟩
end AutomorphicRepComparison
