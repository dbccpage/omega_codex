import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnPlaces02
set_option autoImplicit false
open IsDedekindDomain NumberField DworkFamily.St ArtinGalois.Fam
open scoped Pointwise Classical
noncomputable section
namespace ArtinGaloisProofs.rk_cyc

theorem ev_const {α : Type} [Finite α] (f : ℕ → α) : ∃ c, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, f n = c := by
  by_contra h
  have h2 : ∀ c, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, f n ≠ c := fun c =>
    (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 (fun hc => h ⟨c, hc⟩)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 h2).exists
  exact hn (f n) rfl

def coordinatePushforward (r p : ℕ) [Fact p.Prime] (π : Fin r → Fin r) : (Fin r → ℤ_[p]) →+ (Fin r → ℤ_[p]) :=
  ∑ i, (AddMonoidHom.single (fun _ => ℤ_[p]) (π i)).comp (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i)

theorem dadd_pi_single (r p : ℕ) [Fact p.Prime] (π : Fin r → Fin r) (i : Fin r) (z : ℤ_[p]) :
    coordinatePushforward r p π (Pi.single i z) = Pi.single (π i) z := by
  simp only [coordinatePushforward, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    Pi.evalAddMonoidHom_apply, AddMonoidHom.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem continuous_dadd (r p : ℕ) [Fact p.Prime] (π : Fin r → Fin r) : Continuous (coordinatePushforward r p π) := by
  have e : ⇑(coordinatePushforward r p π) = fun z => ∑ i, Pi.single (π i) (z i) := by
    funext z; simp [coordinatePushforward, AddMonoidHom.finsetSum_apply]
  rw [e]
  exact continuous_finsetSum _ fun i _ => (continuous_single (π i)).comp (continuous_apply i)

def dmap (r p : ℕ) [Fact p.Prime] (π : Fin r → Fin r) :
    Multiplicative (Fin r → ℤ_[p]) →* Multiplicative (Fin r → ℤ_[p]) :=
  AddMonoidHom.toMultiplicative (coordinatePushforward r p π)

theorem continuous_dmap (r p : ℕ) [Fact p.Prime] (π : Fin r → Fin r) : Continuous (dmap r p π) :=
  continuous_ofAdd.comp ((continuous_dadd r p π).comp continuous_toAdd)

end ArtinGaloisProofs.rk_cyc
