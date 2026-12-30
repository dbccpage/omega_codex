import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Twists
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T : Set (Place p)} {Λ B B' ν : Type} [CommRing Λ] [CommRing B]
  [Algebra Λ B] [CommRing B'] [Algebra Λ B'] [Fintype ν] [DecidableEq ν] {ρ : MatRep D.GK ν Λ} {E : ImagQuad p}

noncomputable def spec (ρ : MatRep D.GK ν Λ) (f : Iwasawa Λ (Cl D.K.toSubgroup S) →ₐ[Λ] B) : MatRep D.GK ν B :=
  (ρ.twistBy (toCl _ S)).map f.toRingHom

theorem spec_apply (f : Iwasawa Λ (Cl D.K.toSubgroup S) →ₐ[Λ] B) (g : D.GK) :
    spec ρ f g = f (of Λ (toCl _ S g)) • (ρ g).map (algebraMap Λ B) := by
  ext i j; simp [spec, MatRep.twistBy_apply]

theorem lower_toCl (h : S ⊆ T) (g : D.GK) : lower D.K.toSubgroup Λ h (of Λ (toCl _ T g)) = of Λ (toCl _ S g) := by
  rw [← cl_coe, lower_of, cl_coe]

noncomputable def xi (ρ : MatRep D.GK ν Λ) (E : ImagQuad p) (S : Set (Place p)) : Iwasawa Λ (Cl D.K.toSubgroup S) :=
  (ρ.twistBy (toCl _ S)).SelmerDeterminant (Iwasawa Λ (Cl D.K.toSubgroup S)) E S

theorem deform {G σ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p Λ] [Finite σ] {g : σ → G}
    (hg : IsFreeFamily p g) (f : Iwasawa Λ G →ₐ[Λ] B) (b : σ → PowerSeries B) (hb : ∀ i, PowerSeries.constantCoeff (b i) = 1) :
    ∃ F : Iwasawa Λ G →ₐ[Λ] PowerSeries B, (∀ r, PowerSeries.constantCoeff (F r) = f r) ∧
      ∀ i, F (of Λ (g i)) = PowerSeries.C (f (of Λ (g i))) * b i := by
  obtain ⟨F, h1, h2, h3⟩ := Expansion.exists_deformation (σ' := Unit) hg f.toRingHom (fun i => b i - 1)
    fun i => by rw [map_sub, map_one, sub_eq_zero]; exact hb i
  exact ⟨⟨F, fun a => (h2 a).trans (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, f.commutes, PowerSeries.algebraMap_apply]; rfl)⟩,
    h1, fun i => (h3 i).trans (by rw [add_sub_cancel]; rfl)⟩

theorem charpolyRev_coeff_zero (M : Matrix ν ν Λ) : M.charpolyRev.coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]

theorem isRep_twistBy (h : ρ.IsRep Λ S) (hS : IsLevel D.K S) :
    (ρ.twistBy (toCl _ S)).IsRep (Iwasawa Λ (Cl D.K.toSubgroup S)) S := by
  have := System.zpFinite hS
  exact (h.localHom (algebraMap Λ (Iwasawa Λ (Cl D.K.toSubgroup S)))).twist_cl (Main.isCont_univChar (p := p))

theorem lower_xi (hE : D.K ≤ E.E) (h : ρ.IsRep Λ S) (hS : IsLevel D.K S) {w : Place p} (hw : w ∉ S) {φ : D.GK}
    (hφ : w.IsFrob D.K φ) : Associated (lower D.K.toSubgroup Λ Set.subset_union_left (xi ρ E (S ∪ w.prime D.K)))
      (aeval (of Λ (toCl _ S φ)) (ρ φ).charpolyRev * xi ρ E S) := by
  have hT := hS.union (w.isPrimeSet_prime _)
  have := System.zpFinite hS
  have := System.zpFinite hT
  have : CA.IsCNL (Iwasawa Λ (Cl D.K.toSubgroup S)) := {}
  have k : S ⊆ S ∪ w.prime D.K := Set.subset_union_left
  have : IsLocalHom (lower D.K.toSubgroup Λ k).toRingHom := ⟨(isLocalHom_push (p := p) _).1⟩
  refine ((isRep_twistBy (h.mono k) hT).selmerDetGenerator_localHom (.xi hE hT) (lower D.K.toSubgroup Λ k).toRingHom).symm.trans ?_
  have e : spec ρ (lower D.K.toSubgroup Λ k) = ρ.twistBy (toCl _ S) :=
    MonoidHom.ext fun g => by rw [spec_apply, lower_toCl]; rfl
  rw [← spec, e, aeval_def, Amitsur.eval₂_charpolyRev]
  exact Fitting.associated_of_span_eq (Selmer.span_Xi_insert (odd D) hE hS (isRep_twistBy h hS) hw hφ)

end ArtinSoluble.R.Nine
