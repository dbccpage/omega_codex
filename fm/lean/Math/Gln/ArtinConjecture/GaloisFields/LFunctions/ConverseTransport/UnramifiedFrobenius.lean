import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CentralCharacterArchimedeanData
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SatakeCardinality
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.WeilDeligneSatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SupportCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
set_option maxHeartbeats 800000
namespace ArtinGaloisProofs.ConverseIsobaricTransport

theorem multiset_exists_eq_map {α β : Type*} {f : α → β} {D : Multiset β} (h : ∀ a ∈ D, ∃ z, a = f z) :
    ∃ Y : Multiset α, D = Y.map f := by
  refine ⟨D.attach.map fun a => (h a.1 a.2).choose, ?_⟩
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.attach_map_val D]
  exact Multiset.map_congr rfl fun a _ => (h a.1 a.2).choose_spec

theorem sum_sing {α β : Type} (s : Multiset α) (f : α → β) :
    (s.map fun a => ({f a} : Multiset β)).sum = s.map f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Multiset.singleton_add]

theorem ps_sum {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (m : ℕ) :
    ArtinGalois.Pair.ps (∑ i ∈ s, f i) m = ∑ i ∈ s, ArtinGalois.Pair.ps (f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ArtinGalois.Pair.ps]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [ArtinGalois.Pair.ps, Multiset.map_add]

theorem ps_mul (b : Multiset ℂ) (c : ℂ) (m : ℕ) :
    ArtinGalois.Pair.ps (b.map fun z => z * c) m = c ^ m * ArtinGalois.Pair.ps b m := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_right, mul_comm]

theorem sumDatum_eq_powerSum_of_satake {F : Type} [Field F] [NumberField F] {T : RamanujanSelberg.RealIsobaricSum F} {w : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (h : T.HasIsobaricSatakeParameters w a) (m : ℕ) : ArtinGalois.Pair.isobaricSumDatum T w m = ArtinGalois.Pair.ps a m := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [ps_sum]
  unfold ArtinGalois.Pair.isobaricSumDatum ArtinGalois.Pair.cuspFormDatum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ (hb i), ps_mul]
  congr 1
  have q0 : (0 : ℝ) ≤ RamanujanSelberg.q w := by unfold RamanujanSelberg.q; positivity
  rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast q0, neg_mul]

theorem cast_par {x y : WeilDeligneTheory.Pt} (h : x = y) (p : WeilDeligneTheory.Par x) :
    (SymmetricPowerDeduction.Loc.Unr (h ▸ p) ↔ SymmetricPowerDeduction.Loc.Unr p) ∧ SymmetricPowerDeduction.Loc.sat (h ▸ p) = SymmetricPowerDeduction.Loc.sat p := by
  subst h
  exact ⟨Iff.rfl, rfl⟩

theorem wd_unr {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) (w : RamanujanSelberg.Pl K) {n : ℕ}
    (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) n) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ w)) (h : WeilDeligneDictionary.FinPar σ w V φ) (hu : SymmetricPowerDeduction.Loc.Unr φ) :
    V.Unr ∧ ∀ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = SymmetricPowerDeduction.Loc.sat φ := by
  obtain ⟨M, hM, hE⟩ := ArtinGaloisProofs.InducedSatakeParameters.gMod_holds k K σ w
  have e := h M hM hE
  obtain ⟨c1, c2⟩ := cast_par hM (M.par V)
  rw [e] at c1 c2
  have P := WeilDeligneDictionary.Fin1.pUnr (LocalCorrespondence.lf w) M n V
  have hV : V.Unr := P.1.2 (c1.1 hu)
  exact ⟨hV, fun Φ hΦ => (P.2 hV Φ hΦ).trans c2.symm⟩

theorem deg_pow {x : LocalCorrespondence.LF} (Φ : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (Φ ^ m) = m * LocalCorrespondence.LF.deg Φ := by
  simp [LocalCorrespondence.LF.deg]

theorem q_eq (x : WeilDeligneTheory.Pt) : (SymplecticTransfer.qv x.v : ℂ) = (x.q : ℂ) := by
  have : x.q = Ideal.absNorm x.v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, WeilDeligneTheory.Pt.q, GaloisComparison.qq, x.ov]
  rw [this]; simp [SymplecticTransfer.qv]

theorem R_nu (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (x : WeilDeligneTheory.Pt) (z : ℂ) : SolubleTowers.SmallParameters.R (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) = {AutomorphicRepresentationsGL.Lc.un x z} := by
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.cl_triv_tw (ι := Fin 1) (by simp) z, SolubleTowers.SmallParameters.rec_cl S (AutomorphicRepresentationsGL.Lc.good_tw AutomorphicRepresentationsGL.Lc.good_triv z),
    AutomorphicRepresentationsGL.Lc.rec_nu LocalCoefficients.wlf (LocalLanglandsCorrespondence.recs.locP S) (by simp) z]

theorem satake_unramified_singleton (x : WeilDeligneTheory.Pt) (z : ℂ) : SymmetricPowerDeduction.Loc.sat ({AutomorphicRepresentationsGL.Lc.un x z} : WeilDeligneTheory.Par x) = {(x.q : ℂ) ^ (-z)} := by
  have := AutomorphicRepresentationsGL.Lc.sat_sum (x := x) (fun _ : Fin 1 => z)
  simpa using this

end ArtinGaloisProofs.ConverseIsobaricTransport
