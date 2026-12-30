import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.BoundedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeSupport.SphericalAlmostEverywhere
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.stepBd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

theorem bdd_cast {x : LocalCorrespondence.LF} {n m : ℕ} (e : n = m) (V : LocalCorrespondence.WD x n) :
    ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (e ▸ V : LocalCorrespondence.WD x m) ↔ ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage V := by
  subst e; rfl

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V :=
  ⟨1, by simp, fun w => by simp⟩

theorem cast_cast {x : LocalCorrespondence.LF} {n m : ℕ} (e : n = m) (V : LocalCorrespondence.WD x m) :
    (e ▸ (e.symm ▸ V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD x m) = V := by
  subst e; rfl

theorem bdd_sum {x : LocalCorrespondence.LF} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {V : ∀ i, LocalCorrespondence.WD x (d i)}
    {s : ι → ℂ} {U : LocalCorrespondence.WD x n} (h : LocalCorrespondence.WD.IsSum V s U) (hs : ∀ i, s i = 0) :
    ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage U ↔ ∀ i, ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (V i) := by
  have e : ∀ i (w : x.W), LocalCorrespondence.LF.nrm (s i) w = 1 := fun i w => by simp [LocalCorrespondence.LF.nrm, hs i]
  constructor
  · intro hb i
    obtain ⟨C, hC⟩ := ArtinGaloisProofs.WeilDeligneUnramifiedTwist.bdd_piece_of_isSum h hb i
    exact ⟨C, fun w a b => by simpa [e i w] using hC w a b⟩
  · intro hb
    exact ArtinGaloisProofs.WeilDeligneUnramifiedTwist.bdd_of_isSum h fun i => by
      obtain ⟨C, hC⟩ := hb i
      exact ⟨C, fun w a b => by simpa [e i w] using hC w a b⟩

theorem mem_bdd (ha : ArtinGalois.StepBoundSupport.BdSupp) (hc : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : Fld} [NumberField k] (f : RamanujanSelberg.Form k) (hf : Sph f.φ) (θ : Fam k) (hθ : OfForm r f θ)
    (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)) (u : π.Unitary) (hl : RamanujanSelberg.Link f.φ π) (v : RamanujanSelberg.Pl k) :
    ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (θ.fin v) ↔ ∀ c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v), LocalHarmonicAnalysis.GeometricLemma.nx c = 0 := by
  obtain ⟨e, he⟩ := (hc a ε r hL k f hf).2.2 θ hθ
  have hP : HasFiniteLocalParameter r v f.φ (e.symm ▸ θ.fin v) := (he v _).2 (by rw [cast_cast]; exact iso_refl _)
  rw [← ha k f.n f.φ π f.pos u hl v a ε r hL _ hP, bdd_cast]

section isob
variable {k : Fld} [NumberField k]

def cuspCondition₂ (A : RamanujanSelberg.RealIsobaricSum k) (i : Fin A.r) : AutomorphicRepresentationsGL.Cusp k (Fin (A.f i).n) := (RamanujanSelberg.down k (A.f i)).choose

theorem unitary_cus (A : RamanujanSelberg.RealIsobaricSum k) (i : Fin A.r) : (cuspCondition₂ A i).Unitary := (RamanujanSelberg.down k (A.f i)).choose_spec.1

theorem link_cus (A : RamanujanSelberg.RealIsobaricSum k) (i : Fin A.r) : RamanujanSelberg.Link (A.f i).φ (cuspCondition₂ A i) := (RamanujanSelberg.down k (A.f i)).choose_spec.2

def isoE (A : RamanujanSelberg.RealIsobaricSum k) : AutomorphicTensorProduct.Isob k :=
  (Finset.univ : Finset (Fin A.r)).val.map fun i => AutomorphicTensorProduct.cf (cuspCondition₂ A i) (A.f i).pos

theorem unit_isoE (A : RamanujanSelberg.RealIsobaricSum k) : AutomorphicTensorProduct.Unit (isoE A) := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
  exact unitary_cus A i

theorem mem_isobaricSupport_iff_exists (A : RamanujanSelberg.RealIsobaricSum k) (v : AutomorphicTensorProduct.Pl k) (c : LocalHarmonicAnalysis.LinkedSegments.Cl (WeilDeligneTheory.ptV k v)) :
    c ∈ AutomorphicTensorProduct.isobaricSupport (isoE A) v ↔ ∃ i, c ∈ LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass (cuspCondition₂ A i) v) := by
  have e : ∀ i, AutomorphicTensorProduct.isobaricSupport {AutomorphicTensorProduct.cf (cuspCondition₂ A i) (A.f i).pos} v = LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass (cuspCondition₂ A i) v) :=
    fun i => ArtinGaloisProofs.SphericalBaseChange.isobaricSupport_singleton₆ _ _ _
  simp only [AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind] at e
  simp only [AutomorphicTensorProduct.isobaricSupport, isoE, Multiset.bind_map, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and]

theorem isobaricSatake_eq_total (A : RamanujanSelberg.RealIsobaricSum k) (v : RamanujanSelberg.Pl k) (h : ∀ i, ∃ b, RamanujanSelberg.Sat v (A.f i).φ b) :
    AutomorphicTensorProduct.satI (isoE A) v = ArtinGaloisProofs.WeakTransferDataEquality.tot A v := by
  have e : ∀ i, AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (cuspCondition₂ A i) (A.f i).pos} v = sat (A.f i).φ v := fun i =>
    ArtinGaloisProofs.l3b.isobaricSatake_singleton₇ _ _ _ (link_cus A i) v _ (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (h i))
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind] at e
  simp only [AutomorphicTensorProduct.satI, isoE, ArtinGaloisProofs.WeakTransferDataEquality.tot, Multiset.bind, Multiset.join, Finset.sum_eq_multiset_sum]
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => e i)

end isob

theorem weakBaseChange_isobaricSum {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) (A : RamanujanSelberg.RealIsobaricSum F) (A' : RamanujanSelberg.RealIsobaricSum K)
    (hA : IsSum A) (hA' : IsSum A') (hae : letI := ArtinGalois.alg h; EqAtAlmostAllPlaces (isobaricSumDatum A') (res K (isobaricSumDatum A))) :
    AutomorphicTensorProduct.WBC h (isoE A) (isoE A') := by
  let _ := ArtinGalois.alg h
  have hu : ∀ w : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.und h w = w.under (𝓞 F) := fun w => by rw [AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
  filter_upwards [hae, ArtinGaloisProofs.WeakTransferDataEquality.sph_all hA'.2, ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) (ArtinGaloisProofs.WeakTransferDataEquality.sph_all hA.2)]
    with w hw hs' hs
  rw [hu, isobaricSatake_eq_total A' w hs', isobaricSatake_eq_total A _ hs, BaseChangeAndInduction.Q.fd_eq h w]
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.zero_tot hs') ?_ fun m hm => ?_
  · intro h0
    obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
    exact ArtinGaloisProofs.WeakTransferDataEquality.zero_tot hs (by rwa [(pow_eq_zero_iff (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) w).ne').1 hz0] at hz)
  · have := hw m hm
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hA'.1] at this
    simp only [ArtinGalois.Pair.res] at this
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hA.1] at this
    rw [this]
    simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, ← pow_mul]
    rfl

theorem bdd_ofSum (ha : ArtinGalois.StepBoundSupport.BdSupp) (hc : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : Fld} [NumberField k] (A : RamanujanSelberg.RealIsobaricSum k) (hA : IsSum A) (φ : Fam k) (hφ : OfSum r A φ)
    (v : RamanujanSelberg.Pl k) : ArtinGalois.BoundedStepLemmas.HasBoundedWeilImage (φ.fin v) ↔ ∀ c ∈ AutomorphicTensorProduct.isobaricSupport (isoE A) v, LocalHarmonicAnalysis.GeometricLemma.nx c = 0 := by
  obtain ⟨θ, hθ, hs, -, -⟩ := hφ
  rw [bdd_sum (hs v) fun i => by simp [hA.1 i]]
  constructor
  · intro H c hc'
    obtain ⟨i, hi⟩ := (mem_isobaricSupport_iff_exists A v c).1 hc'
    exact (mem_bdd ha hc hL (A.f i) (hA.2 i) (θ i) (hθ i) (cuspCondition₂ A i) (unitary_cus A i) (link_cus A i) v).1 (H i) c hi
  · intro H i
    exact (mem_bdd ha hc hL (A.f i) (hA.2 i) (θ i) (hθ i) (cuspCondition₂ A i) (unitary_cus A i) (link_cus A i) v).2
      fun c hi => H c ((mem_isobaricSupport_iff_exists A v c).2 ⟨i, hi⟩)

end ArtinGaloisProofs.stepBd2
