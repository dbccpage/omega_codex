import Gln.AnabelianGeometry.Foundations.Valuations.RamificationBound.WildInertia
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TraceOneElement
open HE HR LocalFrobenius ComapCoprimePartFixed FieldOfCover IntegralDerivations Different₂ WildInertia
variable {K : Type} [Field K] {p : ℕ} {H J U : Subgroup (GK K)} {s : ClosureValuationSubring K}
  (L : GaloisDiscreteIntegralDerivations K) (D : DK p K) (E : LocalFrobeniusFacts p K) [Fact p.Prime] [CharP (Cl K) p] (hU : IsOpenGaloisSubgroup₂ U) (hs : s ≠ ⊤) (hl : U ≤ J) (hl' : J ≤ H)
  [hN : (U.subgroupOf H).Normal] (hw : J.carrier ∩ WildInertiaOver p {below s} ⊆ U) [Fintype (H ⧸ U.subgroupOf H)]
include L D E hU hs hl hl' hN hw
theorem tame : ∃ b, ProductFormulaTraceTheory.IsSeparableFixedBy U b ∧ (∀ g ∈ H, g b ∈ s) ∧ 1 ≤ s.valuation (∑ q : H ⧸ U.subgroupOf H with q.out.1 ∈ J, ap q b) := by
  by_contra hc
  push Not at hc
  have hn : ∀ g ∈ H, ∀ u ∈ U, g⁻¹ * u * g ∈ U := fun g hg u hu => hN.conj_mem' ⟨u, hl' (hl hu)⟩ hu ⟨g, hg⟩
  let B : Submonoid (Cl K) :=
    { carrier := {b | ProductFormulaTraceTheory.IsSeparableFixedBy U b ∧ ∀ g ∈ H, g b ∈ s}
      one_mem' := ⟨(fx _).2 (one_mem _), fun g _ => by rw [map_one]; exact one_mem _⟩
      mul_mem' := fun a b => ⟨(fx _).2 (mul_mem ((fx _).1 a.1) ((fx _).1 b.1)), fun g hg => by rw [map_mul]; exact mul_mem (a.2 g hg) (b.2 g hg)⟩ }
  have hB : ∀ (g : H), ∀ b ∈ B, g.1 b ∈ B := fun g b hb => ⟨fixedBy_apply_of_normalizes (hn _ g.2) hb.1, fun h hh => hb.2 (h * g) (H.mul_mem hh g.2)⟩
  let ψ : (H ⧸ U.subgroupOf H) → B →* s := fun q =>
    { toFun := fun b => ⟨ap q b, b.2.2 _ q.out.2⟩
      map_one' := Subtype.ext (map_one q.out.1)
      map_mul' := fun a b => Subtype.ext (map_mul q.out.1 a.1 b.1) }
  have hr : ∀ x : s, IsLocalRing.residue s x = 0 ↔ s.valuation x < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have o1 : (1 : H ⧸ U.subgroupOf H).out.1 ∈ U := (QuotientGroup.eq_one_iff (N := U.subgroupOf H) _).1 (QuotientGroup.out_eq' (1 : H ⧸ U.subgroupOf H))
  have hd := card_filter_character_eq_zero_of_sum_eq_zero (Finset.univ.filter fun q : H ⧸ U.subgroupOf H => q.out.1 ∈ J) (fun q => (IsLocalRing.residue s).toMonoidHom.comp (ψ q))
    (fun b => by
      refine (map_sum (IsLocalRing.residue s) (fun q => ψ q b) _).symm.trans ((hr _).2 ?_)
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hc b.1 b.2.1 b.2.2) 1 (by simpa using hl o1)
  have : CharP s p := s.subtype.charP Subtype.val_injective p
  have : CharP (IsLocalRing.ResidueField s) p := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue s) p (Fact.out : p.Prime).ne_zero
  rw [CharP.cast_eq_zero_iff _ p] at hd
  let A : Subgroup H :=
    { carrier := {g | g.1 ∈ J ∧ ∀ b ∈ B, s.valuation (g.1 b - b) < 1}
      one_mem' := ⟨one_mem _, fun b _ => by simp⟩
      mul_mem' := fun {g h} a b => ⟨mul_mem a.1 b.1, fun x hx => by
        have := s.valuation.map_add_lt (a.2 _ (hB h x hx)) (b.2 x hx)
        rwa [sub_add_sub_cancel] at this⟩
      inv_mem' := fun {g} a => ⟨inv_mem a.1, fun x hx => by
        rw [Valuation.map_sub_swap]; simpa using a.2 _ (hB g⁻¹ x hx)⟩ }
  have hA : U.subgroupOf H ≤ A := fun u hu => ⟨hl hu, fun b hb => by rw [hb.1.2 u.1 hu]; simp⟩
  have hc : p ∣ Nat.card (A.map (QuotientGroup.mk' (U.subgroupOf H))) := by
    rw [Nat.subtype_card _ (fun q => ?_)]
    · exact hd
    have : q ∈ A.map (QuotientGroup.mk' (U.subgroupOf H)) ↔ q.out ∈ A := ⟨by
      rintro ⟨g, hg, rfl⟩
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf H) g
      exact hu.symm ▸ A.mul_mem hg (hA u.2), fun h => ⟨_, h, QuotientGroup.out_eq' q⟩⟩
    rw [this, Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ _), MonoidHom.ext_iff]
    refine and_congr Iff.rfl (Subtype.forall.trans (forall₂_congr fun b hb => ?_))
    refine sub_eq_zero.symm.trans ?_
    refine (Eq.congr_left (map_sub (IsLocalRing.residue s) (ψ q ⟨b, hb⟩) (ψ 1 ⟨b, hb⟩)).symm).trans ((hr _).trans ?_)
    show s.valuation (q.out.1 b - (1 : H ⧸ U.subgroupOf H).out.1 b) < 1 ↔ _
    rw [hb.1.2 _ o1]
  obtain ⟨⟨_, hq⟩, ho⟩ := exists_prime_orderOf_dvd_card' p hc
  rw [Subgroup.orderOf_mk] at ho
  obtain ⟨σ, hσ, rfl⟩ := hq
  have h1 : QuotientGroup.mk' (U.subgroupOf H) (σ ^ p) = 1 := by rw [map_pow, ← ho, pow_orderOf_eq_one]
  have h2 := nop L D E hU hs hl hl' hw σ hσ.1 ((QuotientGroup.eq_one_iff (N := U.subgroupOf H) _).1 h1) fun b a c => hσ.2 b ⟨a, c⟩
  rw [show QuotientGroup.mk' (U.subgroupOf H) σ = 1 from (QuotientGroup.eq_one_iff (N := U.subgroupOf H) _).2 h2, orderOf_one] at ho
  exact (Fact.out : p.Prime).one_lt.ne ho
theorem theta {n : ℕ} (x y : Fin n → Cl K) (hy : ∀ i, ProductFormulaTraceTheory.IsSeparableFixedBy U (y i)) (h : ∀ g ∈ H, ∑ i, x i * g (y i) = if g ∈ J then 1 else 0)
    (r : s.ValueGroup) (hx : ∀ i, s.valuation (x i) ≤ r) (hy' : ∀ i, ∀ g ∈ H, s.valuation (g (y i)) ≤ r) :
    ∃ θ, ProductFormulaTraceTheory.IsSeparableFixedBy U θ ∧ ∑ q : H ⧸ U.subgroupOf H, ap q θ = 1 ∧ ∀ g ∈ H, s.valuation (g θ) ≤ r * r := by
  obtain ⟨b, hb, hb', h1⟩ := tame L D E hU hs hl hl' hw
  have e : ∑ q : H ⧸ U.subgroupOf H with q.out.1 ∈ J, ap q b = ∑ i, x i * ∑ q : H ⧸ U.subgroupOf H, ap q (y i * b) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [ap, map_mul, ← mul_assoc]
    rw [← Finset.sum_mul, h _ q.out.2, boole_mul]
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ s.valuation (x i * ∑ q : H ⧸ U.subgroupOf H, ap q (y i * b)) := by
    by_contra hc
    push Not at hc
    exact (s.valuation.map_sum_lt one_ne_zero fun i _ => hc i).not_ge (e ▸ h1)
  have f1 := (fx _).2 (mul_mem ((fx _).1 (hy i)) ((fx _).1 hb))
  have f2 := fixedBy_sum_cosets (H := H) f1
  generalize hT : ∑ q : H ⧸ U.subgroupOf H, ap q (y i * b) = T at hi f2
  have T0 : T ≠ 0 := by rintro rfl; simp at hi
  refine ⟨y i * b / T, (fx _).2 (div_mem ((fx _).1 f1) ((fx _).1 (fixedBy_of_le (hl.trans hl') f2))), ?_, fun g hg => ?_⟩
  · rw [← div_self T0]
    conv_rhs => enter [1]; rw [← hT]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by rw [ap, ap, map_div₀, f2.2 _ q.out.2]
  · rw [map_div₀, f2.2 g hg, map_mul, map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 (by simpa using T0)), mul_assoc]
    rw [map_mul] at hi
    exact mul_le_mul' (hy' i g hg) (((s.valuation_le_one_iff _).2 (hb' g hg)).trans (hi.trans (mul_le_mul' (hx i) le_rfl)))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TraceOneElement
