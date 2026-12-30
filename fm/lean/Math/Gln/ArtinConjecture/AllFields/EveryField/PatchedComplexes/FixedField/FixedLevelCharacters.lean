import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.FixedFieldPlaces
open _root_.ArtinAllFields.Cx Function Filter
open ArtinSoluble hiding eps
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} (fx : ∀ v ∈ S.primes, ∃ P, v = F.prime (.ofQ p P))
include fx

theorem lev_fixed (m) : D.lev S m = D.lev S 0 := Set.image_congr fun v h => by obtain ⟨P, rfl⟩ := fx v h; simp only [Num.pl, D.gen_const]

theorem chr_fixed (Λ : Type) [CommRing Λ] (j : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ a (δ : S.H →* Λˣ), (∀ h, δ h ^ p ^ j = 1) → D.chr δ m a = δ (D.lim S fun _ => a) := Fld.eventually_forall fun a => by
  let U := (powMonoidHom (p ^ j) : S.H →* S.H).range
  have := U.quotient_finite_of_isOpen (IsFiniteZpModule.isOpen_range_pow S.H j)
  have k (a b : ℕ → (Af D.K)ˣ) : (D.lim S a : S.H ⧸ U) = D.lim S b ↔ ∀ᶠ m in NatHyperfilter, ∃ y, y ^ p ^ j = part (D.lev S 0) (a m / b m) := by
    rw [QuotientGroup.eq_iff_div_mem, ← MonoidHom.map_div]
    exact (lim_pow D S j _).trans (eventually_congr (.of_forall fun m => by rw [lev_fixed D fx m, Pi.div_apply]))
  obtain ⟨c, e⟩ := (Ultrafilter.eventually_exists_iff (f := NatHyperfilter) (P := fun c m => (D.lim S fun _ => a m : S.H ⧸ U) = c)).1 (.of_forall fun _ => ⟨_, rfl⟩)
  obtain ⟨n, rfl⟩ := e.exists
  have := (k a fun _ => a n).2 (e.mono fun m e => eventually_const.1 ((k _ _).1 e))
  filter_upwards [e, chr_spec (Λ := Λ) D S j a] with m e s δ o
  obtain ⟨h, e⟩ := QuotientGroup.eq_iff_div_mem.1 (this.trans e.symm)
  rw [(s δ o).2, ← div_eq_one, ← δ.map_div, ← e]; exact (δ.map_pow _ _).trans (o h)

end ArtinAllFields.EF.Sh.FixedFieldPlaces
