import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
set_option autoImplicit false
open scoped Classical NumberField Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.JG ArtinSoluble

def indexedPlaceOver (U : At) (q : U.Δ.d11.gs) (n : ℕ) : QPlace := ⟨(U.Q n).P q, ((U.auxDataAdmissible n).max q).1⟩

theorem ideal_qv_eq (U : At) (q : U.Δ.d11.gs) (n : ℕ) : (indexedPlaceOver U q n).ideal = U.Δ.d11.q q n := U.hQP n q

theorem eq_qv_of_ideal_eq (U : At) (q : U.Δ.d11.gs) (v : ℕ → QPlace) (h : ∀ n, (v n).ideal = (U.Q n).P q) : v = indexedPlaceOver U q :=
  funext fun n => QPlace.ext (h n)

theorem under_smul {A : CharactersWithLocalConditions.Fld} {σ : GQ} (hσ : σ ∈ Gal A) (P : Ideal CharactersWithLocalConditions.Zb) :
    (σ • P).under (𝓞 A) = P.under (𝓞 A) := by
  ext x
  have e : σ⁻¹ • algebraMap (𝓞 A) CharactersWithLocalConditions.Zb x = algebraMap (𝓞 A) CharactersWithLocalConditions.Zb x :=
    Subtype.ext (((Gal A).inv_mem hσ) x.1)
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, e]

theorem gal_F (U : At) : Gal U.Gr.D.F = Gal U.Δ.d9.F := by rw [U.hGr]

theorem exists_idx (U : At) : ∃ idx : U.Δ.d11.gs → Fin U.Gr.D.r, Function.Bijective idx ∧
    ∀ q, ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q (idx q) n) := by
  obtain ⟨-, -, -, -, -, -, -, -, g, hg, e⟩ := U.Gr.datumOf
  have h1 : ∀ q : U.Δ.d11.gs, ∃ i, g i = q.1 ∧ ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n) := by
    intro q
    have : ∀ᶠ n in NatHyperfilter, ∃ i, g i = q.1 ∧ ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n) := by
      filter_upwards [e] with n he
      obtain ⟨i, hi, hl⟩ := he.2 q.1 q.2 1 (Subgroup.one_mem _)
      rw [one_smul, ← ideal_qv_eq U q n] at hl
      exact ⟨i, hi, hl⟩
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 this
    obtain ⟨n, hn⟩ := hi.exists
    exact ⟨i, hn.1, hi.mono fun n h => h.2⟩
  choose idx hidx hL using h1
  refine ⟨idx, ⟨fun a b h => Subtype.ext ((hidx a).symm.trans ((congrArg g h).trans (hidx b))), fun i => ?_⟩, hL⟩
  refine ⟨⟨g i, hg i⟩, ?_⟩
  obtain ⟨n, h1, h2⟩ := ((hL ⟨g i, hg i⟩).and e).exists
  obtain ⟨P, hP, hlies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := CharactersWithLocalConditions.Zb) (U.Gr.D.q i n).asIdeal
  obtain ⟨σ, hσ, hPσ⟩ := h2.1 i P ⟨hP, hlies.over.symm⟩
  have hu : (U.Gr.D.q (idx ⟨g i, hg i⟩) n).asIdeal = (U.Gr.D.q i n).asIdeal := by
    rw [← h1.2, ideal_qv_eq, hlies.over, hPσ, under_smul ((gal_F U).symm ▸ hσ)]
  exact (Prod.ext_iff.1 (U.Gr.D.hq (a₁ := (idx ⟨g i, hg i⟩, n)) (a₂ := (i, n))
    (IsDedekindDomain.HeightOneSpectrum.ext hu))).1

end ArtinGaloisProofs.GermDataExistence
