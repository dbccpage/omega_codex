import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.KernelElement
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.RootsGaloisElements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrimeDegreeWeilDeligne.WeilDeligneOperator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimeDegreeInertia
open PadicHodge

variable {p : ℕ} [hp : Fact p.Prime]

theorem apply_eq_self_of_deg_zero_of_tame {g : PadicHodge.Γ p} (hg : Deg g 0 0) {z : PadicHodge.Qp p} (t : TotallyRealModularity.FontaineLaffaille.h.Tm z) : g z = z :=
  TotallyRealModularity.FontaineLaffaille.h.sep (t.g g) t (by simpa using hg z t.n.le)

theorem unit_root {u : PadicHodge.Qp p} (hu : ‖u‖ ≤ 1) (h : ‖u ^ p - 1‖ < 1) : ‖u - 1‖ < 1 := by
  have hx : ‖u - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hu])
  obtain ⟨r, rn, hr⟩ : ∃ r : PadicHodge.Qp p, ‖r‖ ≤ 1 ∧ u ^ p = (u - 1) ^ p + 1 + (p : PadicHodge.Qp p) * (u - 1) * r := by
    refine ⟨_, ?_, by simpa using add_pow_prime_eq hp.out (u - 1) 1⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have small : ‖(p : PadicHodge.Qp p) * (u - 1) * r‖ < 1 := by
    rw [norm_mul, norm_mul]
    exact ((mul_le_of_le_one_right (by positivity) rn).trans (mul_le_of_le_one_right (norm_nonneg _) hx)).trans_lt
      TotallyRealModularity.FontaineLaffaille.h.np1
  have : ‖(u - 1) ^ p‖ < 1 := by
    rw [show (u - 1) ^ p = (u ^ p - 1) + -((p : PadicHodge.Qp p) * (u - 1) * r) by linear_combination -hr]
    exact TotallyRealModularity.FontaineLaffaille.h.norm_add_lt_of_lt₃ h (by rwa [norm_neg])
  rw [norm_pow] at this
  exact lt_of_not_ge fun c => this.not_ge (one_le_pow₀ c)

theorem unit_root_pow {u : PadicHodge.Qp p} (k : ℕ) (hu : ‖u‖ ≤ 1) (h : ‖u ^ p ^ k - 1‖ < 1) : ‖u - 1‖ < 1 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    refine ih (unit_root (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu) ?_)
    rwa [← pow_mul, ← pow_succ]

def wild (H : Subgroup (PadicHodge.Γ p)) (L : IntermediateField ℚ_[p] (PadicHodge.Qp p)) [Normal ℚ_[p] L] :
    Subgroup (weil H) where
  carrier := {g | Deg g.1 0 0 ∧ ∀ x ∈ L, x ≠ 0 → ‖g.1 x - x‖ < ‖x‖}
  one_mem' := ⟨deg_one, fun x _ x0 => by simpa using norm_pos_iff.2 x0⟩
  mul_mem' := fun {g h} ⟨dg, a⟩ ⟨dh, b⟩ => ⟨deg0_mul dg dh, fun x hx x0 => by
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, show g.1 (h.1 x) - x = g.1 (h.1 x - x) + (g.1 x - x) by
      rw [map_sub]; ring]
    exact TotallyRealModularity.FontaineLaffaille.h.norm_add_lt_of_lt₃ (by rw [norm_gal]; exact b x hx x0) (a x hx x0)⟩
  inv_mem' := fun {g} ⟨dg, a⟩ => ⟨deg0_inv dg, fun x hx x0 => by
    rw [Subgroup.coe_inv, show (g.1⁻¹) x - x = g.1⁻¹ (-(g.1 x - x)) by
      rw [map_neg, map_sub]
      rw [show (g.1⁻¹) (g.1 x) = x from g.1.symm_apply_apply x]; ring, norm_gal, norm_neg]
    exact a x hx x0⟩

theorem wild_normal (H : Subgroup (PadicHodge.Γ p)) (L : IntermediateField ℚ_[p] (PadicHodge.Qp p)) [Normal ℚ_[p] L] :
    (wild H L).Normal := ⟨fun g ⟨dg, a⟩ f => by
  refine ⟨?_, fun x hx x0 => ?_⟩
  · have := TotallyRealModularity.FontaineLaffaille.w.deg_conj (f := f.1⁻¹) dg
    rwa [inv_inv] at this
  · have hy : f.1⁻¹ x ∈ L := by
      have := AlgEquiv.restrictNormal_commutes (f.1⁻¹) L ⟨x, hx⟩
      exact (show f.1⁻¹ x = _ from this.symm) ▸ ((f.1⁻¹).restrictNormal L ⟨x, hx⟩).2
    have fx : f.1 (f.1⁻¹ x) = x := f.1.apply_symm_apply x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    conv_lhs => arg 1; arg 2; rw [← fx]
    rw [← map_sub, norm_gal, ← norm_gal f.1⁻¹ x]
    exact a _ hy ((map_ne_zero _).2 x0)⟩

theorem restrict_fix {L : IntermediateField ℚ_[p] (PadicHodge.Qp p)} [Normal ℚ_[p] L] {g : PadicHodge.Γ p}
    (h : AlgEquiv.restrictNormalHom L g = 1) : g ∈ L.fixingSubgroup := by
  rw [← IntermediateField.restrictNormalHom_ker]; exact h

theorem wild_pow {H : Subgroup (PadicHodge.Γ p)} {L : IntermediateField ℚ_[p] (PadicHodge.Qp p)} [Normal ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] {g : weil H} (hg : g ∈ wild H L) : ∃ k, (g.1 ^ p ^ k) ∈ L.fixingSubgroup := by
  have M0 : orderOf (AlgEquiv.restrictNormalHom L g.1) ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd M0 p hp.out.ne_one
  refine ⟨k, fun x => ?_⟩
  set τ := g ^ p ^ k with hτ
  have τw : ∀ i, τ ^ i ∈ wild H L := fun i => pow_mem (pow_mem hg _) _
  change (g.1 ^ p ^ k) x.1 = x.1
  rw [← Subgroup.coe_pow, ← hτ]
  by_contra hc
  set z := τ.1 x.1 - x.1 with hzdef
  have z0 : z ≠ 0 := sub_ne_zero.2 hc
  have hz : z ∈ L := by
    refine sub_mem ?_ x.2
    rw [show τ.1 x.1 = (τ.1.restrictNormal L x : L) from (AlgEquiv.restrictNormal_commutes τ.1 L x).symm]
    exact Subtype.coe_prop _
  have fixm : (τ ^ m).1 x.1 = x.1 := by
    have : (τ ^ m).1 ∈ L.fixingSubgroup := restrict_fix (by
      rw [hτ, ← pow_mul, ← e, Subgroup.coe_pow, map_pow, pow_orderOf_eq_one])
    exact this x
  have sum : ∑ i ∈ Finset.range m, (τ ^ i).1 z = 0 := by
    have : ∀ i, (τ ^ i).1 z = (τ ^ (i + 1)).1 x.1 - (τ ^ i).1 x.1 := fun i => by
      rw [hzdef, map_sub, pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_range_sub (fun i => (τ ^ i).1 x.1), fixm, pow_zero,
      Subgroup.coe_one, AlgEquiv.one_apply, sub_self]
  have mz : (∑ i ∈ Finset.range m, ((τ ^ i).1 z - z)) = -((m : PadicHodge.Qp p) * z) := by
    rw [Finset.sum_sub_distrib, sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_sub]
  have lt : ‖∑ i ∈ Finset.range m, ((τ ^ i).1 z - z)‖ < ‖z‖ := by
    rcases (Finset.range m).eq_empty_or_nonempty with r | r
    · rw [r, Finset.sum_empty, norm_zero]; exact norm_pos_iff.2 z0
    · obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty r fun i => (τ ^ i).1 z - z
      exact hi.trans_lt ((τw i).2 z hz z0)
  rw [mz, norm_neg, norm_mul, TotallyRealModularity.FontaineLaffaille.h.norm_natCast_eq_one_of_coprime₄ ((hp.out.coprime_iff_not_dvd.2 hm).symm), one_mul] at lt
  exact lt_irrefl _ lt

theorem inertia_wild {H : Subgroup (PadicHodge.Γ p)} {L : IntermediateField ℚ_[p] (PadicHodge.Qp p)} [Normal ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] (g : weil H) (hd : Deg g.1 0 0) : ∃ m, ¬ p ∣ m ∧ g ^ m ∈ wild H L := by
  have M0 : orderOf (AlgEquiv.restrictNormalHom L g.1) ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd M0 p hp.out.ne_one
  set τ := (g ^ m).1 with hτ
  have dpow : ∀ i, Deg (g.1 ^ i) 0 0 := fun i => by
    induction i with
    | zero => exact deg_one
    | succ i ih => rw [pow_succ]; exact deg0_mul ih hd
  have dτ : Deg τ 0 0 := by rw [hτ, Subgroup.coe_pow]; exact dpow m
  refine ⟨m, hm, dτ, fun x hx x0 => ?_⟩
  set u := τ x / x with hu
  have u1 : ‖u‖ = 1 := by rw [hu, norm_div, norm_gal, div_self (norm_ne_zero_iff.2 x0)]
  have step : ∀ i, ‖(τ ^ i) x / x - u ^ i‖ < 1 := fun i => by
    induction i with
    | zero => simp [div_self x0]
    | succ i ih =>
      set w := (τ ^ i) x / x with hw
      have w1 : ‖w‖ ≤ 1 := by rw [hw, norm_div, norm_gal, div_self (norm_ne_zero_iff.2 x0)]
      have e1 : (τ ^ (i + 1)) x / x = τ w * u := by
        rw [pow_succ', AlgEquiv.mul_apply, hw, hu, map_div₀, div_mul_div_cancel₀ ((map_ne_zero τ).2 x0)]
      rw [e1, pow_succ, ← sub_mul, norm_mul, u1, mul_one,
        show τ w - u ^ i = (τ w - w) + (w - u ^ i) by ring]
      exact TotallyRealModularity.FontaineLaffaille.h.norm_add_lt_of_lt₃ (by simpa using dτ w w1) ih
  have fixq : (τ ^ p ^ k) x = x := by
    have : τ ^ p ^ k ∈ L.fixingSubgroup := restrict_fix (by
      rw [hτ, Subgroup.coe_pow, ← pow_mul, mul_comm, ← e, map_pow, pow_orderOf_eq_one])
    exact this ⟨x, hx⟩
  have := step (p ^ k)
  rw [fixq, div_self x0, ← norm_neg, neg_sub] at this
  have := unit_root_pow k u1.le this
  change ‖τ x - x‖ < ‖x‖
  rwa [hu, div_sub_one x0, norm_div, div_lt_one (norm_pos_iff.2 x0)] at this

theorem wd_element {N : ℕ} (hN : N.Prime) (h2 : 2 < p) (hpN : p < N) {H : Subgroup (PadicHodge.Γ p)} {V : PadicHodge.LRep p N}
    {r : PadicHodge.Γ p → Matrix (Fin N) (Fin N) (PadicHodge.Qp p)} (hwd : IsWeilDeligneRepOf H V r 0)
    (hirr : Submodule.span (PadicHodge.Qp p) {M | ∃ γ ∈ H, ∃ a b, Deg γ a b ∧ r γ = M} = ⊤)
    (hdet : ∀ γ ∈ H, Deg γ 0 0 → (r γ).det = 1)
    (hH : ∀ δ : PadicHodge.Γ p, Deg δ 0 0 → (∀ z : PadicHodge.Qp p, z ^ p = 1 → δ z = z) → δ ∈ H)
    (α : ℕ → PadicHodge.Qp p) (h0 : α 0 = p) (hα : ∀ n, α (n + 1) ^ p = α n) (n : ℕ) :
    ∃ s ∈ H, Deg s 0 0 ∧ r s = 1 ∧ s (α n) = α n ∧ ∃ u : PadicHodge.Qp p, u ^ p ^ 2 = 1 ∧ s u ≠ u := by
  classical
  obtain ⟨ρ, hρ, U, hU, hr1⟩ := wd_hom hwd
  obtain ⟨L, hL, hLn, hLU⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ_[p] (PadicHodge.Qp p) (U : Set (PadicHodge.Γ p))).1
    (hU.mem_nhds (one_mem U))
  have hρ1 : ∀ g : weil H, g.1 ∈ L.fixingSubgroup → Deg g.1 0 0 → ρ g = 1 := fun g h d =>
    Units.ext ((hρ g).trans (hr1 g.1 (hLU h) d))
  have hfin : Finite ((wild H L).map ρ) := by
    have key : ∀ g ∈ wild H L, ∀ k ∈ wild H L,
        AlgEquiv.restrictNormalHom L g.1 = AlgEquiv.restrictNormalHom L k.1 → ρ g = ρ k := fun g hg k hk e => by
      have := hρ1 (g⁻¹ * k) (restrict_fix (by rw [Subgroup.coe_mul, map_mul, Subgroup.coe_inv, map_inv, e,
        inv_mul_cancel])) ((mul_mem (inv_mem hg) hk : g⁻¹ * k ∈ wild H L).1)
      rwa [map_mul, map_inv, inv_mul_eq_one] at this
    choose c hc hc' using fun M : (wild H L).map ρ => M.2
    refine Finite.of_injective (fun M => AlgEquiv.restrictNormalHom L (c M).1) fun a b e => Subtype.ext ?_
    rw [← hc' a, ← hc' b, key _ (hc a) _ (hc b) e]
  have hspan : Submodule.span (PadicHodge.Qp p) (Set.range fun g => (ρ g : Matrix (Fin N) (Fin N) (PadicHodge.Qp p))) = ⊤ := by
    refine top_unique (hirr ▸ Submodule.span_mono ?_)
    rintro M ⟨γ, hγ, a, b, d, rfl⟩
    exact ⟨⟨γ, hγ, a, b, d⟩, hρ _⟩
  have hpg : ∀ x ∈ wild H L, ∃ k, ρ x ^ p ^ k = 1 := fun x hx => by
    obtain ⟨k, hk⟩ := wild_pow hx
    refine ⟨k, ?_⟩
    rw [← map_pow]
    exact hρ1 _ (by rw [Subgroup.coe_pow]; exact hk) ((pow_mem hx _ : x ^ p ^ k ∈ wild H L).1)
  obtain ⟨δ, dd, dz, da, u, hu, du⟩ := exists_delta h2 α h0 hα n
  have dH : δ ∈ weil H := ⟨hH δ dd dz, 0, 0, dd⟩
  obtain ⟨m, hm, hmw⟩ := inertia_wild (L := L) (⟨δ, dH⟩ : weil H) dd
  let ε : weil H →* (ZMod (p ^ 2))ˣ :=
    (Units.map (PadicInt.toZModPow (p := p) 2).toMonoidHom).comp (ArtinAllFields.EF.EveryFieldAutomorphy.epsL.comp (weil H).subtype)
  have εone : ∀ g : weil H, ε g = 1 ↔ ∀ v : PadicHodge.Qp p, v ^ p ^ 2 = 1 → g.1 v = v := fun g => by
    rw [← eps_iff g.1 2, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one,
      sub_eq_zero, Units.ext_iff]
    rfl
  have εp : ε ⟨δ, dH⟩ ^ p = 1 := by
    rw [← map_pow, εone]
    intro v hv
    change (⟨δ, dH⟩ ^ p : weil H).1 v = v
    rw [Subgroup.coe_pow]
    have v0 : v ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hv; exact zero_ne_one hv
    have zp : (δ v / v) ^ p = 1 := by
      have : (v ^ p) ^ p = 1 := by rw [← pow_mul, ← sq, hv]
      rw [div_pow, ← map_pow, dz _ this, div_self (pow_ne_zero _ v0)]
    have step : ∀ i, (δ ^ i) v = (δ v / v) ^ i * v := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, dz _ zp, pow_succ, mul_assoc,
          div_mul_cancel₀ _ v0]
    exact (step p).trans (by rw [zp, one_mul])
  have εne : ε ⟨δ, dH⟩ ≠ 1 := fun e => du ((εone _).1 e u hu)
  have εo : orderOf (ε ⟨δ, dH⟩) = p := orderOf_eq_prime εp εne
  have hy : ((⟨δ, dH⟩ : weil H) ^ m) • α n = α n :=
    (MulAction.mem_stabilizer_iff).1 (pow_mem (show (⟨δ, dH⟩ : weil H) ∈ MulAction.stabilizer (weil H) (α n) from da) m)
  obtain ⟨s, sw, sα, sρ, sε⟩ := kernel_element hN hp.out hpN ρ hspan (wild H L) (wild_normal H L) hfin hpg
    (fun x hx => by rw [hρ]; exact hdet x.1 x.2.1 hx.1) α (fun g => (congrArg g.1 h0).trans (by rw [map_natCast, h0]))
    (fun k => ⟨(Polynomial.nthRoots p (α k)).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _),
      fun g hg => by
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.out.pos]
        change g.1 (α (k + 1)) ^ p = α k
        rw [← map_pow, hα]; exact hg⟩)
    ε n hmw hy
  refine ⟨s.1, s.2.1, sw.1, by rw [← hρ, sρ, Units.val_one], sα, ?_⟩
  by_contra hc
  push Not at hc
  have s1 := (εone s).2 hc
  have nd : ∀ j, ¬ p ∣ j → ε ⟨δ, dH⟩ ^ j ≠ 1 := fun j hj e => hj (εo ▸ orderOf_dvd_iff_pow_eq_one.2 e)
  rcases sε with e | e <;> rw [s1, map_pow] at e
  · exact nd m hm e.symm
  · rw [← pow_mul] at e
    exact nd (m * N) (fun h => (hp.out.dvd_mul.1 h).elim hm fun h' =>
      hpN.ne ((Nat.prime_dvd_prime_iff_eq hp.out hN).1 h')) e.symm

end ArtinAllFieldsProofs.PrimeDegreeInertia
