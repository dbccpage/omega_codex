import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem dirichletCharacterStep_holds : DirichletCharacterStep := by
  intro c N z hc hN hz
  have h1 : 1 < c ^ N := Nat.one_lt_pow hN.ne' hc
  have : NeZero (c ^ N - 1) := ⟨by omega⟩
  have p : (c : ZMod (c ^ N - 1)) ^ N = 1 := by
    have := ZMod.natCast_self (c ^ N - 1)
    rw [Nat.cast_sub h1.le, Nat.cast_pow, Nat.cast_one] at this
    exact sub_eq_zero.1 this
  have o : orderOf (c : ZMod (c ^ N - 1)) = N := (orderOf_eq_iff hN).2 ⟨p, fun i hi h0 e => by
    have h2 : 1 < c ^ i := Nat.one_lt_pow h0.ne' hc
    have h3 : c ^ i < c ^ N := Nat.pow_lt_pow_right hc hi
    have : ((c ^ i - 1 : ℕ) : ZMod (c ^ N - 1)) = 0 := by rw [Nat.cast_sub h2.le, Nat.cast_pow, e, Nat.cast_one, sub_self]
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 this)
    omega⟩
  let u := Units.ofPowEqOne _ N p hN.ne'
  let w := Units.ofPowEqOne z N hz hN.ne'
  let g : Subgroup.zpowers u := ⟨u, Subgroup.mem_zpowers u⟩
  have hg : ∀ x, x ∈ Subgroup.zpowers g := fun ⟨x, n, e⟩ => ⟨n, Subtype.ext e⟩
  have hd : orderOf w ∣ orderOf g := by
    rw [← Subgroup.orderOf_coe, ← orderOf_units (y := u), show (u : ZMod (c ^ N - 1)) = c from rfl, o]
    exact orderOf_dvd_of_pow_eq_one (Units.ext hz)
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ (Subgroup.zpowers u) (monoidHomOfForallMemZpowers hg hd)
  have e : ψ u = w := (DFunLike.congr_fun hψ g).trans (monoidHomOfForallMemZpowers_apply_gen hg hd)
  exact ⟨MulChar.ofUnitHom ψ, (MulChar.ofUnitHom_coe ψ u).trans (congrArg Units.val e)⟩

end GeneralLinearForms.LanglandsGroupStatements
