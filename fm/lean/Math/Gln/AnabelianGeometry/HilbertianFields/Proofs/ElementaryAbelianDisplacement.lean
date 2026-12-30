import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.TorsionFiltrationIndex
theorem exists_card_eq_pow_and_nat_generators (K I : Type) [Field K] [AddCommGroup I] [Finite I] (_ : Module K I) (h : ∀ c : K, ∃ n : ℕ, n = c) :
    ∃ d, Nat.card I = Nat.card K ^ d ∧ ∃ b : Fin d → I, ∀ x, ∃ c : Fin d → ℕ, x = ∑ j, c j • b j := by
  refine ⟨Module.finrank K I, Module.natCard_eq_pow_finrank, Module.finBasis K I, fun x => ?_⟩
  choose c hc using fun j => h ((Module.finBasis K I).repr x j)
  refine ⟨c, ((Module.finBasis K I).sum_repr x).symm.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [← Nat.cast_smul_eq_nsmul K, hc]
theorem elementary_abelian_card_eq_pow_and_generators (I : Type) [AddCommGroup I] [Finite I] {p : ℕ} (hp : p.Prime) (h : ∀ x : I, p • x = 0) :
    ∃ d, Nat.card I = p ^ d ∧ ∃ b : Fin d → I, ∀ x, ∃ c : Fin d → ℕ, x = ∑ j, c j • b j := by
  have := Fact.mk hp
  have := exists_card_eq_pow_and_nat_generators (ZMod p) I (AddCommGroup.zmodModule h) fun c => ⟨c.val, ZMod.natCast_zmod_val c⟩
  rwa [Nat.card_zmod] at this
theorem exists_relIndex_torsion_fixing_eq_pow {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A] {p n m : ℕ} (H K : Subgroup G) (hp : p.Prime)
    (hn : {P : A | p • P = 0}.encard ≤ p ^ n) (hm : p ∣ m) (hH : ∀ h ∈ H, ∀ P : A, m • P = 0 → h • P = P)
    (hK : ∀ g, g ∈ K ↔ ∀ P : A, (m * p) • P = 0 → g • P = P) : ∃ j ≤ n * n, K.relIndex H = p ^ j := by
  obtain ⟨fin, le⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (Nat.cast_pow (α := ℕ∞) p n ▸ hn)
  let T : AddSubgroup A := (nsmulAddMonoidHom p).ker
  let I : AddSubgroup A := (nsmulAddMonoidHom (m * p)).ker.map (nsmulAddMonoidHom m)
  have IT : I ≤ T := by
    rintro _ ⟨P, hP, rfl⟩
    show p • m • P = 0
    rw [smul_smul, mul_comm]
    exact hP
  have : Finite T := fin
  have : Finite I := Finite.of_injective _ (AddSubgroup.inclusion_injective IT)
  obtain ⟨d, hd, -⟩ := elementary_abelian_card_eq_pow_and_generators T hp fun x => Subtype.ext x.2
  obtain ⟨e, he, b, hb⟩ := elementary_abelian_card_eq_pow_and_generators I hp fun x => Subtype.ext (IT x.2)
  have dn : d ≤ n := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hd ▸ le)
  have ed : e ≤ d := (Nat.pow_le_pow_iff_right hp.one_lt).1 (hd ▸ he ▸ AddSubgroup.card_le_of_le IT)
  choose P hP eP using fun j => (b j).2
  have mem : ∀ (h : H) j, (h : G) • P j - P j ∈ T := fun h j => by
    show p • ((h : G) • P j - P j) = 0
    rw [smul_sub, smul_comm, hH h h.2 _ (by rw [smul_smul]; exact hP j), sub_self]
  let ψ : H →* Multiplicative (Fin e → T) := MonoidHom.mk' (fun h => Multiplicative.ofAdd fun j => ⟨_, mem h j⟩) fun h h' => by
    refine congrArg Multiplicative.ofAdd (funext fun j => Subtype.ext ?_)
    obtain ⟨t, rfl⟩ := hm
    have := hH h h.2 _ (show (p * t) • ((h' : G) • P j - P j) = 0 by rw [mul_comm, mul_smul, show p • ((h' : G) • P j - P j) = 0 from mem h' j, smul_zero])
    show ((h : G) * h') • P j - P j = ((h : G) • P j - P j) + ((h' : G) • P j - P j)
    rw [← this, smul_sub, mul_smul]
    abel
  have ker : K.subgroupOf H = ψ.ker := by
    ext h
    rw [Subgroup.mem_subgroupOf, hK, MonoidHom.mem_ker]
    refine ⟨fun w => congrArg Multiplicative.ofAdd (funext fun j => Subtype.ext (sub_eq_zero.2 (w _ (hP j)))), fun w Q hQ => ?_⟩
    have fx : ∀ j, (h : G) • P j = P j := fun j => sub_eq_zero.1 (congrArg Subtype.val (congrFun (congrArg Multiplicative.toAdd w) j))
    obtain ⟨c, hc⟩ := hb ⟨m • Q, Q, hQ, rfl⟩
    have e1 : m • Q = ∑ j, c j • m • P j := by
      simpa only [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, ← eP, nsmulAddMonoidHom_apply] using congrArg Subtype.val hc
    have := hH h h.2 (Q - ∑ j, c j • P j) (by rw [smul_sub, e1, Finset.smul_sum, sub_eq_zero]; exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _)
    rw [smul_sub, Finset.smul_sum, Finset.sum_congr rfl fun j _ => show (h : G) • c j • P j = c j • P j by rw [smul_comm, fx]] at this
    exact sub_left_injective this
  have dv := Subgroup.card_subgroup_dvd_card ψ.range
  rw [← Subgroup.index_ker, ← ker, show Nat.card (Multiplicative (Fin e → T)) = Nat.card (Fin e → T) from rfl, Nat.card_fun, hd, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← pow_mul] at dv
  obtain ⟨j, hj, ej⟩ := (Nat.dvd_prime_pow hp).1 dv
  exact ⟨j, hj.trans (Nat.mul_le_mul dn (ed.trans dn)), ej⟩
end HilbertianFields.HilbertianProofs.TorsionFiltrationIndex
