import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Restatements
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃
variable {p : ℕ} [hp : Fact p.Prime] {M M' A ι : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {U : Subgroup GQ}
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A}

theorem part_eq_fixed {a : M →+ M} (h : ∀ x, a (a x) = x) (o : Odd (Nat.card M)) : part a = Nat.card {x // a x = x} := by
  obtain ⟨k, e⟩ := o
  refine Nat.card_congr (.subtypeEquivRight fun x => ⟨by rintro ⟨y, rfl⟩; simp [h, add_comm], fun f => ⟨(k + 1) • x, ?_⟩⟩)
  have : (2 * k + 1) • x = 0 := e ▸ card_nsmul_eq_zero'
  rw [map_nsmul, AddMonoidHom.add_apply, f, AddMonoidHom.id_apply]; linear_combination (norm := module) this

theorem archimedeanFactor_totallyReal [Fintype (GQ ⧸ U)] (odd : p ≠ 2) (real : ∀ g : GQ, g * Qb.conj * g⁻¹ ∈ U) (d : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) :
    ar U (res U ρ') = ∏ x : GQ ⧸ U, Nat.card {m // ρ ((sec x)⁻¹ * Qb.conj * sec x) m = m} := by
  have := d.left.finite; have := d.cyclic; have := d.finiteA
  have D := dual_res (J := ∅) d nofun nofun
  have o : Odd (Nat.card M) := d.left.tors.elim fun _ => odd_card (hp.1.odd_of_ne_two odd).pow
  have e : Nat.card (GQ ⧸ U → M) = Nat.card M ^ U.index := Nat.card_fun
  have h := (archimedeanFactor_dual (.inr odd) d.tors D d.card_eq).1
  rw [← e, ← part_mul D.1.invol (e ▸ o.pow), show ar U (res U ρ) = _ from if_neg fun h => h 1 (real 1)] at h
  rw [Nat.eq_of_mul_eq_mul_right part_pos h, part_eq_fixed D.1.invol (e ▸ o.pow), ← Nat.card_pi]
  have fix : ∀ x : GQ ⧸ U, Qb.conj⁻¹ • x = x := QuotientGroup.mk_surjective.forall.2 fun g => QuotientGroup.eq.2 (by simpa using real g⁻¹)
  refine Nat.card_congr (.trans (.subtypeEquivRight fun f => ?_) .subtypePiEquivPi)
  simp [funext_iff, ind, sectionCocycle₂, fix, res, mul_assoc]

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃
