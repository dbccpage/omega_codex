import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

theorem c5_holds : C5 := by
  intro p hp G _ A _ _ _ n U hA _ _ _ m hm
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  generalize p ^ n = q at *
  set D := closure {d | ∃ (g : G) (m m' : rootsOfUnity q (Qb p) →* A), (∀ ζ ζ', ζ'.1 = g • ζ.1 → m' ζ' = g • m ζ) ∧ d = m' / m}
  by_contra hD
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := rootsOfUnity q (Qb p))
  have ho : orderOf z = q := (orderOf_eq_card_of_forall_mem_zpowers hz).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _)
  let ev : (rootsOfUnity q (Qb p) →* A) →* A := MonoidHom.eval z
  have hb : Function.Bijective ev := ⟨fun a b h => MonoidHom.ext fun x => by
      obtain ⟨k, rfl⟩ := hz x
      have h' : a z = b z := h
      simp only [map_zpow, h'],
    fun a => ⟨monoidHomOfForallMemZpowers hz ((orderOf_dvd_of_pow_eq_one (hA a)).trans ho.symm.dvd), monoidHomOfForallMemZpowers_apply_gen hz ((orderOf_dvd_of_pow_eq_one (hA a)).trans ho.symm.dvd)⟩⟩
  let e := MulEquiv.ofBijective ev hb
  have he : ∀ u, e.symm (u z) = u := e.symm_apply_apply
  have : Finite (rootsOfUnity q (Qb p) →* A) := Finite.of_injective _ hb.1
  have : NeZero (Monoid.exponent ((rootsOfUnity q (Qb p) →* A) ⧸ D)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ (Qb p) (mt (QuotientGroup.eq_one_iff (N := D) m).1 hD)
  let f : A →* (Qb p)ˣ := χ.comp ((QuotientGroup.mk' D).comp e.symm.toMonoidHom)
  have hf : ∀ u : rootsOfUnity q (Qb p) →* A, f (u z) = χ u := fun u => congrArg (fun v : rootsOfUnity q (Qb p) →* A => χ v) (he u)
  refine hχ ((hf m).symm.trans (DFunLike.congr_fun (hm f fun g a => ?_) z))
  obtain ⟨u, rfl⟩ := hb.2 a
  let r : G → rootsOfUnity q (Qb p) →* rootsOfUnity q (Qb p) := fun g => restrictRootsOfUnity g.1 q
  have hr : ∀ (g : G) x, (r g x).1 = g • x.1 := fun g x => Units.ext rfl
  let v : rootsOfUnity q (Qb p) →* A := (MulDistribMulAction.toMonoidHom A g).comp (u.comp (r g⁻¹))
  have hv : ∀ ζ ζ' : rootsOfUnity q (Qb p), ζ'.1 = g • ζ.1 → v ζ' = g • u ζ := fun x y h =>
    congrArg (fun w => g • u w) (Subtype.ext (by rw [hr, h, inv_smul_smul]) : r g⁻¹ y = x)
  have hq : (v : _ ⧸ D) = u := QuotientGroup.eq_iff_div_mem.2 (subset_closure ⟨g, u, v, hv, rfl⟩)
  obtain ⟨k, hk : z ^ k = _⟩ := hz (r g z)
  obtain ⟨j, hj⟩ := hz ⟨f (u z), by rw [mem_rootsOfUnity, ← map_pow, hA, map_one]⟩
  have hj' : f (u z) = (z ^ j).1 := (congrArg Subtype.val hj).symm
  change f (g • u z) = g • f (u z)
  rw [← hv z _ (hr g z), ← hk, map_zpow, map_zpow, hf, hq, ← hf, hj', ← hr, map_zpow, ← hk, ← zpow_mul, mul_comm, zpow_mul]
  rfl

end ProPGrothendieck.ForallProSigmaSurfaceQuotients
