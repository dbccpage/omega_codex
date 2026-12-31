import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.MonomialEpsilon
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CompanionIsometry.GlobalComparison
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.BrauerInduction.IdentityOfFamilies
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.brauerCore
open LocalCorrespondence (lf WD)
open ArtinGalois.Par

theorem mult_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) (ν : x.W →* ℂˣ) :
    mult (h ▸ V : WD x m) ν = mult V ν := by
  subst h; rfl

theorem hom_sum_eq (hW : ArtinGalois.EL.WDa) {x : LocalCorrespondence.LF} {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {d' : κ → ℕ}
    (V : ∀ i, WD x (d i)) (V' : ∀ j, WD x (d' j)) {m : ℕ} (U : WD x m)
    (h : ∑ i, (V i).tr = ∑ j, (V' j).tr) : ∑ i, ArtinGalois.EL.hom (V i) U = ∑ j, ArtinGalois.EL.hom (V' j) U := by
  let e := Fintype.equivFin ι
  let e' := Fintype.equivFin κ
  have key := (hW x).2.2.2.1 (Fintype.card ι) (Fintype.card κ) m (fun i => d (e.symm i)) (fun j => d' (e'.symm j))
    (fun i => V (e.symm i)) (fun j => V' (e'.symm j)) U (by
      rw [e.symm.sum_comp (fun i => (V i).tr), e'.symm.sum_comp (fun j => (V' j).tr)]; exact h)
  rw [e.symm.sum_comp (fun i => ArtinGalois.EL.hom (V i) U), e'.symm.sum_comp (fun j => ArtinGalois.EL.hom (V' j) U)] at key
  exact key

theorem sum_mult_eq_of_trace_eq (hW : ArtinGalois.EL.WDa) (hB : ArtinGalois.EL.WDb) {x : LocalCorrespondence.LF} {k m : ℕ} (c : Fin k → ℤ) {l : Fin k → ℕ}
    (Y : ∀ i, WD x (l i)) (X : WD x m) (h1 : ∀ w, ∑ i, (c i : ℂ) * (Y i).tr w = X.tr w)
    (μ : x.W →* ℂˣ) (hμ : IsOpen {w | μ w = 1}) :
    ∑ i, c i * (mult (Y i) μ : ℤ) = mult X μ := by
  obtain ⟨C, -, hC⟩ := (hB x).1 μ (ArtinGaloisProofs.TensorDualHomDimension.open_deg μ hμ)
  have hm : ∀ {n : ℕ} (V : WD x n), mult V μ = ArtinGalois.EL.hom V C := fun V => (hB x).2.1 _ V C μ hC
  let P : (Σ i : Fin k, Fin (c i).toNat) → ℕ := fun p => l p.1
  let Q : Option (Σ i : Fin k, Fin (-c i).toNat) → ℕ := fun o => Option.elim o m fun p => l p.1
  let V' : ∀ o, WD x (Q o) := fun o => Option.rec (motive := fun o => WD x (Q o)) X (fun p => Y p.1) o
  have hc : ∀ i, (((c i).toNat : ℕ) : ℂ) = (c i : ℂ) + (((-c i).toNat : ℕ) : ℂ) := fun i => by
    have := Int.toNat_sub_toNat_neg (c i)
    have h2 : ((((c i).toNat : ℤ) - ((-c i).toNat : ℤ) : ℤ) : ℂ) = (c i : ℂ) := by rw [this]
    push_cast at h2; linear_combination h2
  have key := hom_sum_eq hW (d := P) (d' := Q) (fun p => Y p.1) V' C (by
      rw [Fintype.sum_option]
      change ∑ p : (Σ i : Fin k, Fin (c i).toNat), (Y p.1).tr = X.tr + ∑ p : (Σ i : Fin k, Fin (-c i).toNat), (Y p.1).tr
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      funext w
      simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Pi.mul_apply, Pi.add_apply, Pi.natCast_apply]
      have s1 : ∑ i, (((c i).toNat : ℕ) : ℂ) * (Y i).tr w = ∑ i, (c i : ℂ) * (Y i).tr w +
          ∑ i, (((-c i).toNat : ℕ) : ℂ) * (Y i).tr w := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hc i]; ring
      rw [s1, h1 w])
  rw [Fintype.sum_option] at key
  change ∑ p : (Σ i : Fin k, Fin (c i).toNat), ArtinGalois.EL.hom (Y p.1) C =
    ArtinGalois.EL.hom X C + ∑ p : (Σ i : Fin k, Fin (-c i).toNat), ArtinGalois.EL.hom (Y p.1) C at key
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at key
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at key
  have key' : (∑ i, ((c i).toNat : ℤ) * (ArtinGalois.EL.hom (Y i) C : ℤ)) =
      (ArtinGalois.EL.hom X C : ℤ) + ∑ i, ((-c i).toNat : ℤ) * (ArtinGalois.EL.hom (Y i) C : ℤ) := by exact_mod_cast key
  rw [hm X]
  simp only [hm]
  have : ∀ i, c i * (ArtinGalois.EL.hom (Y i) C : ℤ) =
      ((c i).toNat : ℤ) * ArtinGalois.EL.hom (Y i) C - ((-c i).toNat : ℤ) * ArtinGalois.EL.hom (Y i) C :=
    fun i => by rw [← sub_mul, Int.toNat_sub_toNat_neg]
  simp only [this, Finset.sum_sub_distrib, key']
  ring

end ArtinGaloisProofs.brauerCore
