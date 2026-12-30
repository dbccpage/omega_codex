import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.CentralCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
namespace ArtinGaloisProofs.F8h_triv
variable {K : Type} [Field K] [NumberField K]

theorem det_scalar_rank_one {A : Type} [CommRing A] (z : Aˣ) :
    GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext
  show Matrix.det (RamanujanSelberg.blockScalarDiagonal 1 z : GL (Fin 1) A).val = z
  rw [ArtinGaloisProofs.F8B_cen.val_scalarGL, Matrix.det_diagonal]
  simp

theorem uF_eq_loc_apply (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) :
    ArtinGalois.Fam.F8B_hk2.uF v x = ArtinGaloisProofs.F8B_cen.loc v x := by
  unfold ArtinGalois.Fam.F8B_hk2.uF
  rw [ArtinGaloisProofs.F8B_cen.localEmbedding_scalarGL, det_scalar_rank_one]

theorem main (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (hc : Continuous c)
    (hp : ∀ y : Kˣ, c (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) = 1)
    (hl : ∀ᶠ v in cofinite, ∀ x, c (ArtinGalois.Fam.F8B_hk2.uF v x) = 1) : c = 1 := by
  refine MonoidHom.ext fun z => ?_
  have hk : IsClosed (c.ker : Set (RamanujanSelberg.Ad K)ˣ) := by
    have e : (c.ker : Set (RamanujanSelberg.Ad K)ˣ) = c ⁻¹' {1} := by
      ext y
      simp
    rw [e]
    exact isClosed_singleton.preimage hc
  have hf := Filter.eventually_cofinite.1 hl
  have hm := ArtinGaloisProofs.F8B_cen.rigid c.ker hk (fun y => MonoidHom.mem_ker.2 (hp y)) hf.toFinset
    (fun v hv x => by
      rw [Set.Finite.mem_toFinset] at hv
      rw [MonoidHom.mem_ker, ← uF_eq_loc_apply]
      exact not_not.1 hv x) z
  exact MonoidHom.mem_ker.1 hm

end ArtinGaloisProofs.F8h_triv

theorem ArtinGalois.Fam.F8B_hk2.heckeCharTrivialOfAlmostAll_holds : ArtinGalois.Fam.F8B_hk2.HeckeCharTrivialOfAlmostAll := by
  unfold ArtinGalois.Fam.F8B_hk2.HeckeCharTrivialOfAlmostAll
  intro K _ _ c hc hl
  exact ArtinGaloisProofs.F8h_triv.main c hc.1 hc.2 hl
