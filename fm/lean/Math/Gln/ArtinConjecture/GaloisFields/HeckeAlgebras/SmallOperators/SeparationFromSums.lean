import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.SeparationFromFamily

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.sm2_L3
open ArtinGalois.SmallHeckeOperators ArtinGalois.SmallOperatorLemmas ArtinGalois.SatakeMultiplicativity ArtinGalois.SatakeNonzeroParameters NumberField Filter
open scoped Classical

theorem multiset_map_finset_sum₁₆ {α β ι : Type*} (φ : α → β) (s : Finset ι) (P : ι → Multiset α) :
    Multiset.map φ (∑ i ∈ s, P i) = ∑ i ∈ s, (P i).map φ :=
  map_sum (Multiset.mapAddMonoidHom φ) P s

theorem mulIndep_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) : MulIndep p q := by
  intro k l hkl
  have hr : (p : ℚ) ^ k = (q : ℚ) ^ l := by
    apply (Rat.cast_injective (α := ℝ))
    push_cast; exact hkl
  have e1 : ∀ (a b : ℕ) (m : ℤ), [Fact a.Prime] → padicValRat a ((b : ℚ) ^ m) = m * (padicValNat a b : ℤ) := by
    intro a b m _
    rw [padicValRat.zpow, padicValRat.of_nat]
  haveI := Fact.mk hp
  haveI := Fact.mk hq
  have a := congrArg (padicValRat p) hr
  rw [e1, e1, padicValNat.self hp.one_lt, padicValNat_primes h] at a
  have b := congrArg (padicValRat q) hr
  rw [e1, e1, padicValNat.self hq.one_lt, padicValNat_primes h.symm] at b
  simp at a b
  exact ⟨a, b.symm⟩

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem countable_finitePlaces₄ : Countable (RamanujanSelberg.Pl K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.countable_iff.2 inferInstance
  haveI : Countable (𝓞 K) := (RingOfIntegers.coe_injective).countable
  haveI : Countable (Ideal (𝓞 K)) :=
    Function.Surjective.countable (f := fun s : Finset (𝓞 K) => Ideal.span (s : Set (𝓞 K)))
      fun I => (IsNoetherian.noetherian I)
  exact Function.Injective.countable (f := fun w : RamanujanSelberg.Pl K => w.asIdeal)
    fun a b h => IsDedekindDomain.HeightOneSpectrum.ext h

theorem finite_norm (p : ℕ) : {w : RamanujanSelberg.Pl K | qn w = p}.Finite :=
  Set.Finite.preimage (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
    (Ideal.finite_setOf_absNorm_eq (S := 𝓞 K) p)

theorem large_empty {S : Set (RamanujanSelberg.Pl K)} (h : Large S) (hf : S.Finite) : Large (∅ : Set (RamanujanSelberg.Pl K)) := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨Φ, h1, ?_⟩
  filter_upwards [h2, hf.compl_mem_cofinite] with w a b c d
  exact b (a c d)

theorem large_inter {S V : Set (RamanujanSelberg.Pl K)} (hS : Large S) (hV : Large V) {P : RamanujanSelberg.Pl K → Prop}
    (hP : ∀ᶠ w in cofinite, P w) : Large {w | w ∈ S ∧ w ∈ V ∧ DegOne w ∧ P w} := by
  obtain ⟨Φ, h1, h2⟩ := hS
  obtain ⟨Ψ, g1, g2⟩ := hV
  refine ⟨Φ ∪ Ψ, fun χ hχ => (Finset.mem_union.1 hχ).elim (h1 χ) (g1 χ), ?_⟩
  filter_upwards [h2, g2, hP] with w a b p c d
  exact ⟨a c fun χ hχ => d χ (Finset.mem_union_left _ hχ), b c fun χ hχ => d χ (Finset.mem_union_right _ hχ), c, p⟩

def ChosenSatakeParameter (ρ : RamanujanSelberg.Form K) (w : RamanujanSelberg.Pl K) : Multiset ℂ :=
  if h : ∃ b, RamanujanSelberg.Sat w ρ.φ b then h.choose else 0

theorem chosenSatakeParameter_spec₂ {ρ : RamanujanSelberg.Form K} {w : RamanujanSelberg.Pl K} (h : ∃ b, RamanujanSelberg.Sat w ρ.φ b) : RamanujanSelberg.Sat w ρ.φ (ChosenSatakeParameter ρ w) := by
  rw [ChosenSatakeParameter, dif_pos h]; exact h.choose_spec

def Sum' {r : ℕ} (ρ : Fin r → RamanujanSelberg.Form K) (s : Fin r → ℂ) (w : RamanujanSelberg.Pl K) : Multiset ℂ :=
  ∑ i, (ChosenSatakeParameter (ρ i) w).map (· * (qn w : ℂ) ^ (-s i))

theorem cpow_two_inj {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (h : MulIndep p q) {s t : ℂ}
    (h1 : (p : ℂ) ^ (-s) = (p : ℂ) ^ (-t)) (h2 : (q : ℂ) ^ (-s) = (q : ℂ) ^ (-t)) : s = t := by
  have key : ∀ n : ℕ, 1 < n → (n : ℂ) ^ (-s) = (n : ℂ) ^ (-t) →
      ∃ m : ℤ, (t - s) * (Real.log n : ℂ) = m * (2 * Real.pi * Complex.I) := by
    intro n hn he
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, Complex.exp_eq_exp_iff_exists_int] at he
    obtain ⟨m, hm⟩ := he
    refine ⟨m, ?_⟩
    rw [← Complex.natCast_log]  at hm
    linear_combination hm
  obtain ⟨a, ha⟩ := key p hp h1
  obtain ⟨b, hb⟩ := key q hq h2
  by_contra hst
  have hz : (b : ℂ) * (Real.log p : ℂ) = (a : ℂ) * (Real.log q : ℂ) := by
    apply mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hst))
    linear_combination (b : ℂ) * ha - (a : ℂ) * hb
  have hr : (b : ℝ) * Real.log p = (a : ℝ) * Real.log q := by exact_mod_cast hz
  rw [← Real.log_zpow, ← Real.log_zpow] at hr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨-, a0⟩ := h b a (Real.log_injOn_pos (zpow_pos hp0 _) (zpow_pos hq0 _) hr)
  subst a0
  have hl : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast hp)).ne'
  simp only [Int.cast_zero, zero_mul, mul_eq_zero, hl, or_false] at ha
  exact hst (sub_eq_zero.1 ha).symm

theorem places {V : Set (RamanujanSelberg.Pl K)} {x : Pt K} (hx : ¬ Eis x)
    {r : ℕ} (hr : 2 ≤ r) (ρ : Fin r → RamanujanSelberg.Form K) {S : Set (RamanujanSelberg.Pl K)} (hS : Large S) (hSV : ∀ w ∈ S, w ∈ V)
    (hdeg : ∀ w ∈ S, DegOne w) (hB : ∀ w ∈ S, ∀ i, RamanujanSelberg.Sat w (ρ i).φ (ChosenSatakeParameter (ρ i) w))
    (hB0 : ∀ w ∈ S, ∀ i, ∀ b ∈ ChosenSatakeParameter (ρ i) w, b ≠ 0) :
    ∃ T : Finset (RamanujanSelberg.Pl K), (∀ w ∈ T, w ∈ S ∧ w ∈ V) ∧ (∃ w1 ∈ T, ∃ w2 ∈ T, MulIndep (qn w1) (qn w2)) ∧
      ∀ s : Fin r → ℂ, ∃ w ∈ T, x w ≠ Sum' ρ s w := by
  have hfail : ∀ s, ∃ w ∈ S, x w ≠ Sum' ρ s w := by
    intro s
    by_contra hne
    push Not at hne
    refine hx ⟨r, hr, ρ, s, S, hS, fun w hw => ⟨fun i => ChosenSatakeParameter (ρ i) w, hB w hw, ?_⟩⟩
    rw [hne w hw]; simp only [Sum', q_cast]
  have hnf : ¬ S.Finite := fun hf =>
    hx ⟨r, hr, ρ, 0, ∅, large_empty hS hf, fun w hw => hw.elim⟩
  obtain ⟨w1, h1⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hnf (h ▸ Set.finite_empty)
  obtain ⟨w2, h2, h12⟩ : ∃ w2 ∈ S, qn w1 ≠ qn w2 := by
    by_contra hne
    push Not at hne
    exact hnf ((finite_norm (qn w1)).subset fun w hw => (hne w hw).symm)
  have hind : MulIndep (qn w1) (qn w2) := mulIndep_prime (hdeg w1 h1) (hdeg w2 h2) h12
  have hb : ∀ w ∈ S, ∀ i, ∃ b, b ∈ ChosenSatakeParameter (ρ i) w := fun w hw i =>
    Multiset.card_pos_iff_exists_mem.1 ((hB w hw i).1 ▸ (ρ i).pos)
  choose b1 hb1 using hb w1 h1
  choose b2 hb2 using hb w2 h2
  let Φ : (Fin r → ℂ) → Fin r → ℂ × ℂ := fun s i => (b1 i * (qn w1 : ℂ) ^ (-s i), b2 i * (qn w2 : ℂ) ^ (-s i))
  have hinj : Function.Injective Φ := fun s t h => funext fun i => by
    have := congrFun h i
    simp only [Φ, Prod.mk.injEq] at this
    exact cpow_two_inj (one_lt_residueCard₃ w1) (one_lt_residueCard₃ w2) hind
      (mul_left_cancel₀ (hB0 w1 h1 i _ (hb1 i)) this.1) (mul_left_cancel₀ (hB0 w2 h2 i _ (hb2 i)) this.2)
  have hfin : {s | x w1 = Sum' ρ s w1 ∧ x w2 = Sum' ρ s w2}.Finite := by
    refine ((Set.Finite.pi fun _ => (x w1).toFinset.finite_toSet.prod (x w2).toFinset.finite_toSet).preimage
      hinj.injOn).subset ?_
    rintro s ⟨e1, e2⟩ i -
    refine ⟨Multiset.mem_toFinset.2 ?_, Multiset.mem_toFinset.2 ?_⟩
    · rw [e1]; exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_map.2 ⟨_, hb1 i, rfl⟩⟩
    · rw [e2]; exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_map.2 ⟨_, hb2 i, rfl⟩⟩
  choose wf hwf hne using hfail
  refine ⟨insert w1 (insert w2 (hfin.toFinset.image wf)), fun w hw => ?_,
    ⟨w1, by simp, w2, by simp, hind⟩, fun s => ?_⟩
  · have hwS : w ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_image] at hw
      rcases hw with rfl | rfl | ⟨s, -, rfl⟩
      exacts [h1, h2, hwf s]
    exact ⟨hwS, hSV w hwS⟩
  · by_cases hs : x w1 = Sum' ρ s w1 ∧ x w2 = Sum' ρ s w2
    · exact ⟨wf s, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hs))), hne s⟩
    · rcases not_and_or.1 hs with h | h
      · exact ⟨w1, by simp, h⟩
      · exact ⟨w2, by simp, h⟩

def CoverFamily (V : Set (RamanujanSelberg.Pl K)) (Z : Set (Pt K)) (x : Pt K) {r : ℕ} (ρ : Fin r → RamanujanSelberg.Form K) (T : Finset (RamanujanSelberg.Pl K)) (R : ℕ) :
    Set (Pt K) :=
  {z | z ∈ Z ∧ (∀ w ∈ T, w ∈ V) ∧ (∃ w1 ∈ T, ∃ w2 ∈ T, MulIndep (qn w1) (qn w2)) ∧
    (∀ w ∈ T, ∀ i, RamanujanSelberg.Sat w (ρ i).φ (ChosenSatakeParameter (ρ i) w)) ∧ (∀ s, ∃ w ∈ T, x w ≠ Sum' ρ s w) ∧
    ∃ s : Fin r → ℂ, (∀ i, ‖s i‖ ≤ R) ∧ ∀ w ∈ T, z w = Sum' ρ s w}

theorem far_coverFamily (hL2 : L2) (hU : FarUnionLaurentTorus) (hCC : HeckeLaurentNormComparisonCostNonzero) {V : Set (RamanujanSelberg.Pl K)} {Z : Set (Pt K)} {x : Pt K}
    (hZ : ∀ z ∈ Z, IsHeckePointAt N V z) (hx : IsHeckePointAt N V x) {r : ℕ} (ρ : Fin r → RamanujanSelberg.Form K) (T : Finset (RamanujanSelberg.Pl K)) (R : ℕ) :
    Far (fun h : HeckeAlgebraAt K N V => h.1.cost) (fun h y => h.1.ev y) (CoverFamily V Z x ρ T R) x := by
  rcases Set.eq_empty_or_nonempty (CoverFamily V Z x ρ T R) with he | ⟨z0, hz0, hTV, ⟨w1, h1, w2, h2, hind⟩, hB, hxs, s0, -, hs0⟩
  · rw [he]; exact far_empty hCC V x
  let P : T → Multiset (Fin r × ℂ) := fun w => ∑ i, (ChosenSatakeParameter (ρ i) w.1).map (fun b => (i, b))
  have hP : ∀ w : T, (P w).card = N := fun w => by
    have := congrArg Multiset.card (hs0 w.1 w.2)
    rw [(hZ z0 hz0 w.1 (hTV _ w.2)).1] at this
    rw [this]; simp [P, Sum', Multiset.card_sum]
  choose f hf using fun w : T => enum (P w) (hP w)
  have hmem : ∀ w : T, ∀ a, a ∈ P w ↔ ∃ k, f w k = a := fun w a => by
    rw [← hf w]; simp
  have hev : ∀ (s : Fin r → ℂ) (w : T),
      (Finset.univ.val.map fun k => (f w k).2 * (qn w.1 : ℂ) ^ (-s (f w k).1)) = Sum' ρ s w.1 := fun s w => by
    have := congrArg (Multiset.map fun a : Fin r × ℂ => a.2 * (qn w.1 : ℂ) ^ (-s a.1)) (hf w)
    rw [Multiset.map_map] at this
    refine this.trans ?_
    simp only [P, multiset_map_finset_sum₁₆, Multiset.map_map]
    rfl
  have hne : ∀ (w : T) k, (f w k).2 ≠ 0 := fun w k h0 => by
    apply (hZ z0 hz0 w.1 (hTV _ w.2)).2
    rw [hs0 w.1 w.2, ← hev s0 w]
    exact Multiset.mem_map.2 ⟨k, by simp, by rw [h0, zero_mul]⟩
  have hk : ∀ (w : T) i, ∃ k, (f w k).1 = i := fun w i => by
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 ((hB w.1 w.2 i).1 ▸ (ρ i).pos)
    obtain ⟨k, hk⟩ := (hmem w (i, b)).1
      (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, Multiset.mem_map.2 ⟨b, hb, rfl⟩⟩)
    exact ⟨k, by rw [hk]⟩
  have := far_fam hL2 hU hCC hTV (fun w k => (f w k).1) (fun w k => (f w k).2) (R : ℝ) hne
    (fun i => ⟨⟨w1, h1⟩, ⟨w2, h2⟩, hind, hk _ i, hk _ i⟩) (fun w hw => hx w (hTV w hw)) (x := x)
    (fun s => by
      obtain ⟨w, hw, hne⟩ := hxs s
      exact ⟨⟨w, hw⟩, by rw [hev]; exact hne⟩)
  intro A
  obtain ⟨h, a, b⟩ := this A
  refine ⟨h, a, fun z hz => b z ?_⟩
  obtain ⟨hzZ, -, -, -, -, s, hsR, hzs⟩ := hz
  exact ⟨fun w hw => hZ z hzZ w (hTV w hw), s, hsR, fun w => (hzs w.1 w.2).trans (hev s w).symm⟩

end ArtinGaloisProofs.sm2_L3
