import Mathlib

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable (Q : Type) [Group Q]

def pfR : Subgroup Q := ⨅ χ : Q →* Multiplicative (ZMod (p ^ 1)), χ.ker

variable {Q}

theorem mem_commonKernel_zmod_iff {x : Q} : x ∈ pfR p Q ↔ ∀ χ : Q →* Multiplicative (ZMod (p ^ 1)), χ x = 1 := by
  simp [pfR, Subgroup.mem_iInf, MonoidHom.mem_ker]

theorem card_quotient_eq_of_isCoatom [Finite Q] (hQ : IsPGroup p Q) (K : Subgroup Q) [K.Normal]
    (hK : IsCoatom K) : Nat.card (Q ⧸ K) = p := by
  have hQK : IsPGroup p (Q ⧸ K) := hQ.to_quotient K
  have hnt : Nontrivial (Q ⧸ K) := by
    rw [QuotientGroup.nontrivial_iff]; exact hK.1
  obtain ⟨n, hn0, hn⟩ := hQK.nontrivial_iff_card.1 hnt
  have hdvd : p ∣ Nat.card (Q ⧸ K) := by rw [hn]; exact dvd_pow_self p hn0.ne'
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have htop : Subgroup.zpowers g = ⊤ := by
    let H := (Subgroup.zpowers g).comap (QuotientGroup.mk' K)
    have hKH : K ≤ H := fun x hx => by
      show (QuotientGroup.mk' K x) ∈ Subgroup.zpowers g
      rw [show QuotientGroup.mk' K x = 1 from (QuotientGroup.eq_one_iff x).2 hx]
      exact one_mem _
    rcases hK.le_iff.1 hKH with h | h
    · rw [eq_top_iff]
      intro y _
      induction y using QuotientGroup.induction_on with
      | H x =>
        have hx : x ∈ H := h ▸ Subgroup.mem_top x
        exact hx
    · exfalso
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      have hx : x ∈ H := Subgroup.mem_zpowers _
      rw [h] at hx
      rw [(QuotientGroup.eq_one_iff x).2 hx, orderOf_one] at hg
      exact (Fact.out : p.Prime).ne_one hg.symm
  rw [← Subgroup.card_top (G := Q ⧸ K), ← htop, Nat.card_zpowers, hg]

theorem commonKernel_le_of_isCoatom [Finite Q] (hQ : IsPGroup p Q) (K : Subgroup Q) (hK : IsCoatom K) :
    pfR p Q ≤ K := by
  have := hQ.isNilpotent
  have hN : K.Normal := Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have hc := card_quotient_eq_of_isCoatom p hQ K hK
  have hc' : Nat.card (Multiplicative (ZMod (p ^ 1))) = p := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod (p ^ 1))), Nat.card_zmod, pow_one]
  let e := mulEquivOfPrimeCardEq hc hc'
  intro x hx
  have h1 := (mem_commonKernel_zmod_iff p).1 hx (e.toMonoidHom.comp (QuotientGroup.mk' K))
  have h2 : (QuotientGroup.mk' K x) = 1 := by
    have : e (QuotientGroup.mk' K x) = 1 := h1
    simpa using this
  exact (QuotientGroup.eq_one_iff x).1 h2

theorem commonKernel_le_frattini [Finite Q] (hQ : IsPGroup p Q) : pfR p Q ≤ frattini Q := by
  show pfR p Q ≤ Order.radical (Subgroup Q)
  simp only [Order.radical, le_iInf_iff]
  intro K hK
  exact commonKernel_le_of_isCoatom p hQ K hK

theorem closure_eq_top_of_generates_mod_commonKernel [Finite Q] (hQ : IsPGroup p Q) (S : Set Q)
    (hS : ∀ x, ∃ s ∈ Subgroup.closure S, s⁻¹ * x ∈ pfR p Q) : Subgroup.closure S = ⊤ := by
  have : Finite (Subgroup Q) :=
    Finite.of_injective (fun H : Subgroup Q => (H : Set Q)) SetLike.coe_injective
  apply frattini_nongenerating
  rw [eq_top_iff]
  intro x _
  obtain ⟨s, hs, hsx⟩ := hS x
  have := Subgroup.mul_mem_sup hs (commonKernel_le_frattini p hQ hsx)
  simpa using this

theorem zmodHom_pow_apply_of_invariant (β : MulAut Q) (hβ : ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x, χ (β x) = χ x)
    (n : ℕ) : ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x, χ ((β ^ n) x) = χ x := by
  induction n with
  | zero => intro χ x; rfl
  | succ n ih =>
    intro χ x
    rw [pow_succ β n, MulAut.mul_apply, ih, hβ]

theorem no_prime_ne_p_order_aut_fixing_characters [Finite Q] (hQ : IsPGroup p Q) (q : ℕ) [hq : Fact q.Prime] (hqp : q ≠ p)
    (β : MulAut Q) (hβ : ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x, χ (β x) = χ x)
    (hord : orderOf β = q) : False := by
  classical
  have hp := (Fact.out : p.Prime)
  let G := Subgroup.zpowers β
  haveI : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hGq : IsPGroup q G := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, hord, pow_one]
  have hGχ : ∀ g : G, ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x,
      χ ((g : MulAut Q) x) = χ x := by
    rintro ⟨g, hg⟩ χ x
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hg)
    exact zmodHom_pow_apply_of_invariant p β hβ n χ x
  let S : SubMulAction G (Q → Q) :=
    { carrier := {y | ∀ x, x⁻¹ * y x ∈ pfR p Q}
      smul_mem' := by
        intro g y hy x
        have hy' := (mem_commonKernel_zmod_iff p).1 (hy x)
        rw [mem_commonKernel_zmod_iff]
        intro χ
        show χ (x⁻¹ * (g : MulAut Q) (y x)) = 1
        rw [map_mul, hGχ g χ, ← map_mul]
        exact hy' χ }
  have hS : ∀ y : S, ∀ x, x⁻¹ * (y : Q → Q) x ∈ pfR p Q := fun y => y.2
  let e : S ≃ (Q → pfR p Q) :=
    { toFun := fun y x => ⟨x⁻¹ * (y : Q → Q) x, hS y x⟩
      invFun := fun z => ⟨fun x => x * (z x : Q), fun x => by simp⟩
      left_inv := fun y => Subtype.ext (funext fun x => by simp)
      right_inv := fun z => funext fun x => Subtype.ext (by simp) }
  obtain ⟨n, hn⟩ := hQ.exists_card_eq
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ Subgroup.card_subgroup_dvd_card (pfR p Q))
  have hcard : ¬ q ∣ Nat.card S := by
    rw [Nat.card_congr e, Nat.card_fun, hm, ← pow_mul]
    intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp).1 (hq.out.dvd_of_dvd_pow h))
  obtain ⟨y, hy⟩ := hGq.nonempty_fixed_point_of_prime_not_dvd_card S hcard
  have hb : ∀ x, β ((y : Q → Q) x) = (y : Q → Q) x := by
    intro x
    have := congrFun (congrArg Subtype.val (hy ⟨β, Subgroup.mem_zpowers β⟩)) x
    exact this
  have hgen : Subgroup.closure (Set.range (y : Q → Q)) = ⊤ := by
    apply closure_eq_top_of_generates_mod_commonKernel p hQ
    intro x
    refine ⟨(y : Q → Q) x, Subgroup.subset_closure ⟨x, rfl⟩, ?_⟩
    have := inv_mem (hS y x)
    simpa [mul_inv_rev] using this
  have hβ1 : β = 1 := by
    have hle : Subgroup.closure (Set.range (y : Q → Q)) ≤
        (β.toMonoidHom).eqLocus (MonoidHom.id Q) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact hb x
    ext z
    have := hle (hgen ▸ Subgroup.mem_top z)
    exact this
  rw [hβ1, orderOf_one] at hord
  exact hq.out.ne_one hord.symm

theorem burnside_exists_pow_prime_pow_eq_one₂ [Finite Q] (hQ : IsPGroup p Q) (α : MulAut Q)
    (hα : ∀ (χ : Q →* Multiplicative (ZMod (p ^ 1))) x, χ (α x) = χ x) :
    ∃ e : ℕ, α ^ p ^ e = 1 := by
  have : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have h0 : orderOf α ≠ 0 := (orderOf_pos α).ne'
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ orderOf α → d = p := by
    intro q hq hqd
    have := Fact.mk hq
    by_contra hne
    exact no_prime_ne_p_order_aut_fixing_characters p hQ q hne (α ^ (orderOf α / q)) (zmodHom_pow_apply_of_invariant p α hα _)
      (orderOf_pow_orderOf_div h0 hqd)
  have he := Nat.eq_prime_pow_of_unique_prime_dvd h0 huniq
  exact ⟨_, by rw [← he, pow_orderOf_eq_one]⟩

end
end
end AbsoluteGrothendieck.SenOperatorClosedSurface.FrattiniAutomorphisms
