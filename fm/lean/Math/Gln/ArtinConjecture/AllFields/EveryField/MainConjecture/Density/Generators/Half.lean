import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Defs
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
open ArtinSoluble ArtinSoluble.CA Filter Topology

theorem two_mul_half {p : ℕ} (hp : Odd p) (n : ℕ) : 2 * ((p ^ n + 1) / 2) = p ^ n + 1 := by
  obtain ⟨k, hk⟩ := hp.pow (n := n)
  omega

theorem eventually_ge (a : ℕ) : ∀ᶠ n in (NatHyperfilter : Filter ℕ), a ≤ n :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop a)

theorem exists_half {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (h c₀ : GQ) (hc : c₀ * h * c₀⁻¹ = h⁻¹) :
    ∃ y : GQ, c₀ * y * c₀⁻¹ = y⁻¹ ∧ y * h = h * y ∧
      ∀ U : Subgroup GQ, U.Normal → IsOpen (U : Set GQ) →
        (∃ e : ℕ, y⁻¹ * h ^ e ∈ U) ∧ ∃ j : ℕ, Nat.Coprime j p ∧ (h * (y * y)⁻¹) ^ j ∈ U := by
  have hodd : Odd p := hp.out.odd_of_ne_two odd
  set x : ℕ → GQ := fun n => h ^ ((p ^ n + 1) / 2) with hx
  have t := tendsto_ultralimit x
  refine ⟨ulim x, ?_, ?_, ?_⟩
  · have e1 : c₀ * ulim x * c₀⁻¹ = ulim (fun n => c₀ * x n * c₀⁻¹) :=
      (ulim_eq_of_tendsto (((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto.comp t)).symm
    have e2 : (fun n => c₀ * x n * c₀⁻¹) = fun n => (x n)⁻¹ := funext fun n => by
      simp only [hx]; rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply, hc, inv_pow]
    rw [e1, e2]; exact ulim_eq_of_tendsto (continuous_inv.continuousAt.tendsto.comp t)
  · have e1 : ulim x * h = ulim (fun n => x n * h) :=
      (ulim_eq_of_tendsto ((continuous_id.mul continuous_const).continuousAt.tendsto.comp t)).symm
    have e2 : h * ulim x = ulim (fun n => h * x n) :=
      (ulim_eq_of_tendsto ((continuous_const.mul continuous_id).continuousAt.tendsto.comp t)).symm
    rw [e1, e2]; congr 1; funext n; exact (pow_mul_comm' h _)
  · intro U hU hUo
    have hfin : Finite (GQ ⧸ U) := U.quotient_finite_of_isOpen hUo
    set I := Nat.card (GQ ⧸ U) with hI
    have I0 : I ≠ 0 := Nat.card_pos.ne'
    have hnb : ∀ᶠ n in (NatHyperfilter : Filter ℕ), (ulim x)⁻¹ * x n ∈ U :=
      t ((hUo.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp [U.one_mem]))
    obtain ⟨n, hn1, hn2⟩ := (hnb.and (eventually_ge (I.factorization p))).exists
    refine ⟨⟨(p ^ n + 1) / 2, hn1⟩, I / p ^ I.factorization p, (Nat.coprime_ordCompl hp.out I0).symm, ?_⟩
    rw [← QuotientGroup.eq_one_iff]
    have hy : ((ulim x : GQ) : GQ ⧸ U) = ((h : GQ) : GQ ⧸ U) ^ ((p ^ n + 1) / 2) := by
      have := (QuotientGroup.eq_one_iff _).2 hn1
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, inv_mul_eq_one] at this
      exact this
    set g : GQ ⧸ U := ((h : GQ) : GQ ⧸ U)
    have e2 : g ^ ((p ^ n + 1) / 2) * g ^ ((p ^ n + 1) / 2) = g ^ p ^ n * g := by
      rw [← pow_add, ← two_mul, two_mul_half hodd, pow_succ]
    have e3 : g ^ (p ^ n * (I / p ^ I.factorization p)) = 1 := by
      have : p ^ n * (I / p ^ I.factorization p) = p ^ (n - I.factorization p) * I := by
        have hI' := Nat.ordProj_mul_ordCompl_eq_self I p
        generalize I.factorization p = a at hI' hn2 ⊢
        generalize I / p ^ a = c at hI' ⊢
        rw [← hI', ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn2]
      rw [this, pow_mul', hI, pow_card_eq_one', one_pow]
    rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, hy, e2, mul_inv_rev,
      mul_inv_cancel_left, inv_pow, ← pow_mul, e3, inv_one]

theorem pow_mem_of_coprime {p : ℕ} [hp : Fact p.Prime] {U : Subgroup GQ} (hU : U.Normal) (hUo : IsOpen (U : Set GQ))
    {B : ℕ} (hB : U.index ≤ B) {z : GQ} (hz : ∃ j, Nat.Coprime j p ∧ z ^ j ∈ U) :
    z ^ (B.factorial / p ^ B.factorial.factorization p) ∈ U := by
  obtain ⟨j, hj, hzj⟩ := hz
  have hfin : Finite (GQ ⧸ U) := U.quotient_finite_of_isOpen hUo
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  apply orderOf_dvd_iff_pow_eq_one.1
  have h1 : orderOf (z : GQ ⧸ U) ∣ j :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hzj)
  have h2 : orderOf (z : GQ ⧸ U) ∣ Nat.card (GQ ⧸ U) := orderOf_dvd_natCard _
  have h3 : Nat.card (GQ ⧸ U) ∣ B.factorial := Nat.dvd_factorial Nat.card_pos hB
  refine Nat.dvd_ordCompl_of_dvd_not_dvd (h2.trans h3) fun hpd => ?_
  exact hp.out.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hj.symm (hpd.trans h1))

theorem quo_map_one {p : ℕ} {H : Subgroup (𝔾 p)} {G : Type} [Group G] {T : Set (Place p)} {f : 𝔾 p → G}
    (hf : IsQuo H T f) : f 1 = 1 := by
  have := hf.mul 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem quo_map_pow {p : ℕ} {H : Subgroup (𝔾 p)} {G : Type} [Group G] {T : Set (Place p)} {f : 𝔾 p → G}
    (hf : IsQuo H T f) {x : 𝔾 p} (hx : x ∈ H) (n : ℕ) : f (x ^ n) = f x ^ n := by
  induction n with
  | zero => simp [quo_map_one hf]
  | succ n ih => rw [pow_succ, hf.mul _ (H.pow_mem hx n) _ hx, ih, pow_succ]

theorem quo_eq_one {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (𝔾 p)} (hH : IsOpen (H : Set (𝔾 p))) {G : Type} [Group G]
    (pG : IsPGroup p G) {T : Set (Place p)} {f : 𝔾 p → G} (hf : IsQuo H T f) {z : ℕ → GQ}
    (hz : ∀ m (U : Subgroup GQ), U.Normal → IsOpen (U : Set GQ) → ∃ j, Nat.Coprime j p ∧ z m ^ j ∈ U)
    (mem : ofSeq p z ∈ H) : f (ofSeq p z) = 1 := by
  have hV : IsOpen (Subtype.val '' {a : H | f a = 1}) := hH.isOpenMap_subtype_val _ (hf.lc.isOpen_fiber 1)
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset (hV.mem_nhds ⟨⟨1, H.one_mem⟩, quo_map_one hf, rfl⟩)
  obtain ⟨B, hB⟩ := M.bdd_index
  set L := B.factorial / p ^ B.factorial.factorization p with hL
  have hm : ofSeq p z ^ L ∈ M.field := by
    rw [← map_pow]
    exact (M.ofSeq_mem_field _).2 (Eventually.of_forall fun m =>
      pow_mem_of_coprime (M.normal m) (M.isOpen m) (hB m) (hz m _ (M.normal m) (M.isOpen m)))
  obtain ⟨a, ha, e⟩ := hM hm
  have h1 : f (ofSeq p z) ^ L = 1 := by rw [← quo_map_pow hf mem, ← e]; exact ha
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.1 pG) (f (ofSeq p z))
  have hd : p ^ k ∣ L := hk ▸ orderOf_dvd_of_pow_eq_one h1
  have hc : Nat.Coprime p L := Nat.coprime_ordCompl hp.out (Nat.factorial_ne_zero B)
  rcases k with _ | k
  · rw [pow_zero, orderOf_eq_one_iff] at hk; exact hk
  · exact absurd (Nat.Coprime.eq_one_of_dvd hc ((dvd_pow_self p k.succ_ne_zero).trans hd)) hp.out.one_lt.ne'

end ArtinAllFields.EF.MC.ParallelDensity.PlusMinusDualBases
