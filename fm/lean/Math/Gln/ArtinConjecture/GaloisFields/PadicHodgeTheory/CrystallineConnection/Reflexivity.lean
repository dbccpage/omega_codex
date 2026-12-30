import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.LinkedLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3approx
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isRepL_pull {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {j : Qb →+* Ql p} (hj : PadicHodge.Ind j P)
    {U : Rep n (Ql p)} (hU : ArtinGalois.Loc.RepAt k P U) :
    PadicHodge.IsRepL (PadicHodge.localGaloisComap j k P) (fun γ => U (PadicHodge.res j γ)) := by
  refine ⟨((PadicHodge.trans p).op P j k hj t.1).1, fun a ha b hb => ?_, ?_⟩
  · simp only [map_mul]; exact hU.1 _ ha _ hb
  · exact hU.2.comp ((PadicHodge.trans p).inj j).2.1.continuousOn fun γ h => h

theorem exists_lat {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U : Rep n (Ql p)}
    (hU : ArtinGalois.Loc.RepAt k P U) : ∃ ρ : Rep n (Ol p), ArtinGalois.Loc.Lat k P U ρ := by
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P t.2.1 t.2.2
  have r := isRepL_pull t hj hU
  obtain ⟨X, hX⟩ := (PadicHodge.trans p).lat n _ _ r
  have r' : PadicHodge.IsRepL (PadicHodge.localGaloisComap j k P) fun γ => X * U (PadicHodge.res j γ) * X⁻¹ :=
    ⟨r.1, fun a ha b hb => by simp only [r.2.1 a ha b hb]; group,
      ((continuousOn_const.mul r.2.2).mul continuousOn_const).congr fun g _ => rfl⟩
  obtain ⟨σ, hσ⟩ := (PadicHodge.trans p).push n P j _ _ hj r' hX
  refine ⟨σ, X, fun h hh => ?_⟩
  obtain ⟨γ, rfl⟩ : h ∈ (PadicHodge.res j).range := by
    rw [(PadicHodge.trans p).range P j hj]; exact hh.1
  exact hσ γ hh

theorem cris_of_lat {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U : Rep n (Ql p)}
    {ρ : Rep n (Ol p)} (hU : ArtinGalois.Loc.RepAt k P U) (l : ArtinGalois.Loc.Lat k P U ρ) (c : ArtinGalois.Loc.CrysAt k P U) :
    PadicHodge.D.cris n p k P ρ := by
  obtain ⟨X, e⟩ := l
  refine ⟨⟨t.1, t.2.1, t.2.2, isRep_of_lat hU ⟨X, e⟩⟩, fun j hj => ?_⟩
  exact ((PadicHodge.local_admissibility_laws p).res n _ _ _ _ X 1 ((PadicHodge.trans p).op P j k hj t.1).1 (fun g hg => by simp only [inv_one, one_mul, mul_one]; exact hg)
    fun g hg => by simp only [inv_one, one_mul, mul_one]; exact e _ hg).1 (c j hj)

open ArtinGalois.Loc in
theorem approx_refl {k : Fld} {P : Ideal Zb} (t : ArtinGalois.Loc.IsPadicPlace p k P) {U : Rep n (Ql p)}
    (h : IsPotentiallyCrystallineAt k P U) : Approx k P U U := by
  obtain ⟨hU, k', le, f', c⟩ := h
  have t' : ArtinGalois.Loc.IsPadicPlace p k' P := ⟨f', t.2⟩
  have hU' : RepAt k' P U := ⟨fun a ha b hb => hU.1 a (loc_mono le ha) b (loc_mono le hb),
    hU.2.mono (loc_mono le)⟩
  obtain ⟨ρ, l⟩ := exists_lat t' hU'
  exact approx_of_simB t le f' l l (padicHodge_properties.refl t' (isRep_of_lat hU' l) (cris_of_lat t' hU' l c))

end ArtinGaloisProofs.B3approx
