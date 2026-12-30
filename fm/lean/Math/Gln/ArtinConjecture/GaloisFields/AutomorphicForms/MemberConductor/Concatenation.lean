import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.ConductorOfSums
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonIndependence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section one
variable {F : Type} [Field F] [NumberField F]

def big {m : ℕ} (A : Fin m → RamanujanSelberg.RealIsobaricSum F) : RamanujanSelberg.RealIsobaricSum F where
  r := ∑ j, (A j).r
  f := fun p => (A (finSigmaFinEquiv.symm p).1).f (finSigmaFinEquiv.symm p).2
  x := fun p => (A (finSigmaFinEquiv.symm p).1).x (finSigmaFinEquiv.symm p).2

theorem big_f {m : ℕ} (A : Fin m → RamanujanSelberg.RealIsobaricSum F) (j : Fin m) (l : Fin (A j).r) :
    (big A).f (finSigmaFinEquiv ⟨j, l⟩) = (A j).f l := by
  unfold big; dsimp only; rw [Equiv.symm_apply_apply]

theorem isobaricDatum_concat {m : ℕ} (A : Fin m → RamanujanSelberg.RealIsobaricSum F) (v : RamanujanSelberg.Pl F) (k : ℕ) :
    isobaricSumDatum (big A) v k = ∑ j, isobaricSumDatum (A j) v k := by
  simp only [isobaricSumDatum, big]
  have e := Equiv.sum_comp (finSigmaFinEquiv (n := fun j => (A j).r)).symm
    (fun s : (Σ j, Fin (A j).r) => ((RamanujanSelberg.q v ^ (-((A s.1).x s.2 * k)) : ℝ) : ℂ) * cuspFormDatum ((A s.1).f s.2) v k)
  convert e.trans (Fintype.sum_sigma _) using 1
  rfl

theorem isSum_big {m : ℕ} (A : Fin m → RamanujanSelberg.RealIsobaricSum F) (h : ∀ j, IsSum (A j)) : IsSum (big A) :=
  ⟨fun _ => (h _).1 _, fun _ => (h _).2 _⟩

theorem isobaricDatum_single₂ (f : RamanujanSelberg.Form F) (v : RamanujanSelberg.Pl F) (k : ℕ) : isobaricSumDatum (single f) v k = cuspFormDatum f v k := by
  show ∑ i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * k)) : ℝ) : ℂ) * cuspFormDatum f v k = cuspFormDatum f v k
  simp

theorem isobaricDatum_eq_sum_single_of_unitary {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) (v : RamanujanSelberg.Pl F) (k : ℕ) :
    isobaricSumDatum S v k = ∑ j, isobaricSumDatum (single (S.f j)) v k := by
  simp only [isobaricDatum_single₂]
  simp [isobaricSumDatum, hU _]

theorem ae_trans {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h1, h2] with v h1 h2 k hk
  rw [h1 k hk, h2 k hk]

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := by
  filter_upwards [h] with v h k hk
  rw [h k hk]

theorem ae_sum {m : ℕ} (a b : Fin m → Dat F) (h : ∀ j, EqAtAlmostAllPlaces (a j) (b j)) :
    EqAtAlmostAllPlaces (fun v k => ∑ j, a j v k) (fun v k => ∑ j, b j v k) := by
  filter_upwards [eventually_all.2 h] with v hv k hk
  exact Finset.sum_congr rfl fun j _ => hv j k hk

theorem iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : V.Iso V :=
  ⟨1, by simp, fun w => by simp⟩

theorem iso_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (W : WD x m) :
    (h ▸ (h.symm ▸ W : WD x n) : WD x m).Iso W := by
  subst h; exact iso_refl W

theorem nrm_zero {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.nrm 0 w = 1 := by
  simp [LocalCorrespondence.LF.nrm]

theorem isSum_one {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) :
    WD.IsSum (ι := Fin 1) (d := fun _ => n) (fun _ => V) (fun _ => ((0 : ℝ) : ℂ)) V := by
  refine ⟨by simp, fun _ => 1, ?_, fun _ => ⟨by simp, fun w => by simp [nrm_zero]⟩⟩
  simp

theorem ofSum_single {r : LocalCorrespondence.Rec} {f : RamanujanSelberg.Form F} {θ : Fam F} (h : OfForm r f θ) : OfSum r (single f) θ := by
  refine ⟨fun _ => θ, fun _ => h, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact isSum_one (θ.fin v)
  · show θ.re w hw = ∑ i : Fin 1, (θ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    simp
  · show θ.co w hw = ∑ i : Fin 1, (θ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp

end one
end ArtinGaloisProofs.memCondJ
