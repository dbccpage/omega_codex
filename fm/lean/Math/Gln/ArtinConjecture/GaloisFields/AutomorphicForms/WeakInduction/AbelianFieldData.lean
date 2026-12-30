import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.UnramifiedSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (trAt)

structure AuxiliaryAbelianFieldData (r : LocalCorrespondence.Rec) (Φ₀ : Dat ℚ) (φ₀ : Fam ℚ) (Z0 : Set (RamanujanSelberg.Pl ℚ)) where
  sp : RamanujanSelberg.Pl ℚ → Prop
  spZ : ∀ l ∈ Z0, sp l
  d : ℕ
  α : Fin d → RamanujanSelberg.Form ℚ
  n1 : ∀ j, (α j).n = 1
  sph : ∀ j, Sph (α j).φ
  dist : ∀ i j, ArtinGalois.Pair.Near (α i) (α j) → i = j
  j₀ : Fin d
  triv : EqAtAlmostAllPlaces (cuspFormDatum (α j₀)) 1
  trivAt : ∀ l, sp l → ∀ j, InertiaActsTriviallyAt r (α j) l ∧ ∀ w, trAt r (α j) l w = 1
  ram : ∀ j, j ≠ j₀ → ∀ T : Set (RamanujanSelberg.Pl ℚ), (∀ l ∈ T, sp l) → ∃ l ∉ T, ¬ InertiaActsTriviallyAt r (α j) l
  bad : Set (RamanujanSelberg.Pl ℚ)
  bad_finite₂ : bad.Finite
  hbad : ∀ j, ∀ l ∉ bad, InertiaActsTriviallyAt r (α j) l
  bad_not_split : ∀ l ∈ bad, ¬ sp l
  A : RamanujanSelberg.RealIsobaricSum ℚ
  hA : IsSum A
  dat : EqAtAlmostAllPlaces (isobaricSumDatum A) (Φ₀ * fun v m => ∑ j, cuspFormDatum (α j) v m)
  mem : ∀ i l, l ∉ Z0 → l ∉ bad → InertiaActsTriviallyAt r (A.f i) l
  exact : ∀ l ∉ Z0, ∀ w, ∑ i, trAt r (A.f i) l w = (φ₀.fin l).tr w * ∑ j, trAt r (α j) l w

def UnramifiedOutside₂ (r : LocalCorrespondence.Rec) (Y : Set (RamanujanSelberg.Pl ℚ)) (f : RamanujanSelberg.Form ℚ) : Prop := ∀ l ∉ Y, InertiaActsTriviallyAt r f l

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
variable {Φ₀ : Dat ℚ} {φ₀ : Fam ℚ} {Z0 : Set (RamanujanSelberg.Pl ℚ)}
include H

theorem unramifiedOutside_iff_of_near (Y : Set (RamanujanSelberg.Pl ℚ)) {f g : RamanujanSelberg.Form ℚ} (hf : Sph f.φ) (hg : Sph g.φ) (hn : ArtinGalois.Pair.Near f g) :
    UnramifiedOutside₂ r Y f ↔ UnramifiedOutside₂ r Y g :=
  forall₂_congr fun l _ => inertiaActsTriviallyAt_iff_of_near H hf hg hn l

theorem twists (G G' : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0) : ∃ t : Fin G.A.r → Fin G'.d → RamanujanSelberg.Form ℚ,
    ∀ i k, Sph (t i k).φ ∧ EqAtAlmostAllPlaces (cuspFormDatum (t i k)) (cuspFormDatum (G.A.f i) * cuspFormDatum (G'.α k)) := by
  have := fun i k => (H.base.tw ℚ).1 (G.A.f i) (G'.α k) (G.hA.2 i) (G'.sph k) (G'.n1 k)
  choose t ht using this
  exact ⟨t, fun i k => ⟨(ht i k).1, (ht i k).2.2⟩⟩

theorem near_triv {f g χ : RamanujanSelberg.Form ℚ} (h : EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f * cuspFormDatum χ)) (hχ : EqAtAlmostAllPlaces (cuspFormDatum χ) 1) : ArtinGalois.Pair.Near g f := by
  filter_upwards [h, hχ] with v hv hv' m hm
  rw [hv m hm]
  simp only [Pi.mul_apply]
  rw [hv' m hm]
  simp

theorem sum_sum_eq_of_near_invariant (G G' : AuxiliaryAbelianFieldData r Φ₀ φ₀ Z0) (t : Fin G.A.r → Fin G'.d → RamanujanSelberg.Form ℚ)
    (ht : ∀ i k, Sph (t i k).φ ∧ EqAtAlmostAllPlaces (cuspFormDatum (t i k)) (cuspFormDatum (G.A.f i) * cuspFormDatum (G'.α k)))
    (s : Fin G'.A.r → Fin G.d → RamanujanSelberg.Form ℚ)
    (hs : ∀ m l, Sph (s m l).φ ∧ EqAtAlmostAllPlaces (cuspFormDatum (s m l)) (cuspFormDatum (G'.A.f m) * cuspFormDatum (G.α l)))
    (Q : RamanujanSelberg.Form ℚ → ℂ) (hQ : ∀ a b, Sph a.φ → Sph b.φ → ArtinGalois.Pair.Near a b → Q a = Q b) :
    ∑ i, ∑ k, Q (t i k) = ∑ m, ∑ l, Q (s m l) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.sum_eq_of_ae_eq_of_near_invariant H.base.smo (fun x : Fin G.A.r × Fin G'.d => t x.1 x.2)
    (fun x : Fin G'.A.r × Fin G.d => s x.1 x.2) (fun x => (ht _ _).1) (fun x => (hs _ _).1) ?_ Q hQ
  have h1 := eventually_all.2 fun i => eventually_all.2 fun k => (ht i k).2
  have h2 := eventually_all.2 fun m => eventually_all.2 fun l => (hs m l).2
  filter_upwards [h1, h2, G.dat, G'.dat] with v e1 e2 e3 e4 n hn
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => e1 i k n hn,
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => e2 m l n hn]
  have d1 := e3 n hn
  have d2 := e4 n hn
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary G.hA.1] at d1
  rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.isobaricDatum_apply_eq_sum_of_unitary G'.hA.1] at d2
  simp only [Pi.mul_apply] at d1 d2 ⊢
  simp only [← Finset.mul_sum, ← Finset.sum_mul, d1, d2]
  ring

end ArtinGaloisProofs.WeakInductionTransitivity
