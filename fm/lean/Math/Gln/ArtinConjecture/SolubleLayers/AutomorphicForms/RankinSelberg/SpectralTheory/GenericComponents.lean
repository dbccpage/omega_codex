import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BorelFrames.UnitaryTwists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BorelFrames.TwistFamilies
set_option backward.isDefEq.respectTransparency false
namespace ArtinSoluble.X.A12
open ArtinGalois.Aut ArtinGalois.Pair Tr
open ArtinGalois.AdelicMeasuresSpectralDensities (IsDatumOfIsobaricSum)
open LocalCorrespondence (lf)

theorem NTrMeas_holds : ArtinGalois.AdelicMeasuresSpectralDensities.NTrMeas := by
  intro I T a ε rec L k _ _ r _ _ Sg v _
  have P := LocalCoefficients.Det.locP I.loc.llc
  have ex (f : RamanujanSelberg.Form k) (s : Sph f.φ) : ∃ σ, Loc v f.φ σ := ((T.compF a ε rec L k f s).1 v).1.imp fun _ => And.left
  have sm (i : XMeas.Idx Sg) : LocalLanglandsCorrespondence.SmP (R v (i.2.1.1.loc v)) :=
    (I.rs.uniP I.loc.llc k (AutomorphicTensorProduct.cf i.2.1.1 i.1.2) v (ArtinGaloisProofs.sm2_count.unitary_of k _ one_pos i.2.1.2)).1
  let J := {i : Σ n, Fin n → XMeas.Idx Sg // ∑ j, (i.2 j).1.1 = r}
  choose ρ good par closed using fun i : J => exists_family (x := WeilDeligneTheory.ptV k v) P (fun j => (i.1.2 j).1.2) i.2
    (fun j => (i.1.2 j).2.1.1.loc v) (fun j => (RamanujanSelberg.satakeLocalComponentProperties_holds k _ _ v).1) fun j => sm _
  have dn {S x} (h : IsDatumOfIsobaricSum Sg r S x) : ∃ (i : J) (t : _), datum i.1.2 t = x :=
    let ⟨i, t, e⟩ := exists_index h; ⟨⟨⟨_, i⟩, e.1⟩, t, e.2⟩
  have key {S} {i : J} {t} (h : IsDatumOfIsobaricSum Sg r S (datum i.1.2 t)) (σ : LocalCorrespondence.Irr (lf v) r) : IsobaricHasFiniteParameter rec v S (rec _ r σ) ↔ AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (ρ i t) :=
    (satakeParams_iff I.loc.llc T.smo L ex h σ).trans ⟨fun e => (AutomorphicRepresentationsGL.Lc.isRec P.ht (WeilDeligneTheory.ptV k v)).inj _ _ _ (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) (good i t) (e.trans (par i t).symm),
      fun e => (AutomorphicRepresentationsGL.Lc.rec_iso (x := WeilDeligneTheory.ptV k v) P (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) e).trans (par i t)⟩
  have gen {i : J} {t} {σ : LocalCorrespondence.Irr (lf v) r} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (ρ i t)) {ψ} (h : WeilDeligneTheory.GoodPsi (WeilDeligneTheory.ptV k v) ψ) : AutomorphicRepresentationsGL.Generic σ.rp ψ :=
    (P.z97 (WeilDeligneTheory.ptV k v) r _ ψ (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) h).2
      ((AutomorphicRepresentationsGL.Lc.rec_iso (x := WeilDeligneTheory.ptV k v) P (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) e).trans (par i t) ▸ unlinked (fun j => sm _) t)
  refine ⟨fun S x h => ?_, fun U s op cpt => ?_⟩
  · obtain ⟨i, t, rfl⟩ := dn h
    obtain ⟨σ, e⟩ := LocalCorrespondence.generic_induced_data_holds.ex (lf v) r _ (good i t)
    have e' : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (ρ i t) := e ▸ AutomorphicRepresentationsGL.Lc.RIso.refl
    exact ⟨σ, (key h σ).2 e', fun ψ c n => LocalCorrespondence.generic_induced_data_holds.wh _ _ σ ψ ▸ gen e' ⟨c, n⟩, ((LocalCorrespondence.dualOf LocalCorrespondence.generic_induced_data_holds _).1 r σ).imp fun _ => And.left,
      fun S' τ h' m => (LocalCorrespondence.generic_induced_data_holds.iso ..).2 (e ▸ AutomorphicRepresentationsGL.Lc.RIso.symm ((key h' τ).1 m))⟩
  let A (ρ : AutomorphicComparison.Rp ((lf v).G r)) := ann (U.map SymplecticTransfer.starGLHom) (SymplecticTransfer.starGL ∘ fun g : s => g.1) ρ
  let Γ := ⋃ i : J, Prod.map (datum i.1.2) id '' {z : _ × (s → ℂ) | z.2 ∈ A (ρ i z.1)}
  have fib (i : J) (t c) : (datum i.1.2 t, c) ∈ Γ ↔ c ∈ A (ρ i t) := by
    refine Set.mem_iUnion.trans ⟨fun ⟨j, ⟨u, _⟩, m, eq⟩ => ?_, fun m => ⟨i, (t, c), m, rfl⟩⟩
    obtain ⟨e, rfl⟩ := Prod.mk.inj eq
    obtain ⟨f, -, h⟩ := exists_sum j.1.2 u
    rw [j.2] at h
    obtain ⟨σ, eσ⟩ := LocalCorrespondence.generic_induced_data_holds.ex (lf v) r _ (good j u)
    exact (ann_iso (eσ ▸ (key (i := i) (t := t) (e ▸ h) σ).1 ((key h σ).2 (eσ ▸ AutomorphicRepresentationsGL.Lc.RIso.refl)))).le m
  have : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.sm2_L3.countable_finitePlaces₄
  obtain ⟨n, m, bm, span⟩ := frames (Γ := Γ) (isSigmaCompact_iUnion _ fun i => .image ((continuous_datum _).prodMap continuous_id)
    (isSigmaCompact_univ.of_isClosed_subset (closed i s (U.map SymplecticTransfer.starGLHom) _
      (IsOpenMap.of_inverse SymplecticTransfer.continuous_starGL SymplecticTransfer.starGL_starGL SymplecticTransfer.starGL_starGL _ op) (cpt.image SymplecticTransfer.continuous_starGL)) (Set.subset_univ _)))
    fun z h => by obtain ⟨i, z, -, rfl⟩ := Set.mem_iUnion.1 h; exact ⟨_, fib i z.1⟩
  refine ⟨n, m, bm, fun S x σ σ' h hσ du => ?_⟩
  obtain ⟨i, t, rfl⟩ := dn h
  have e := (key h σ).1 hσ
  have ψ := (WeilDeligneTheory.psi'.std (WeilDeligneTheory.ptV k v)).2
  exact (span _ _ (fib i t)).trans ((ann_iso e).symm.trans ((ann_th (x := WeilDeligneTheory.ptV k v) _ σ.rp).symm.trans
    (ann_iso (LocalCorrespondence.GelfandKazhdanDual.dual_iso_transposeInverse_of_generic (LocalCorrespondence.generic_induced_data_holds.good _ _ σ) (LocalCorrespondence.generic_induced_data_holds.good _ _ σ') ((LocalCorrespondence.generic_induced_data_holds.dual ..).1 du) ψ.1 ψ.2 (gen e ψ)))))

end ArtinSoluble.X.A12
