import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CharacterKernels.OpenKernels

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section

abbrev cyclicPrimePowerGroup (l j : ℕ) : Type := Multiplicative (ZMod (l ^ j))

instance instFiniteCyclicPrimePowerGroup (l j : ℕ) [Fact l.Prime] : Finite (cyclicPrimePowerGroup l j) := by
  have : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  exact Finite.of_equiv _ Multiplicative.ofAdd

theorem pow_dvd_of_pow_eq_one_of_map_eq_generator {l : ℕ} (hl : l.Prime) {j : ℕ} {C Q : Type} [Group C] [Finite C] [Group Q] {g : C}
    (hg : ∀ x : C, x ∈ Subgroup.zpowers g) (ho : orderOf g = l ^ j) (π : C →* Q) {c : C} (hc : π c = π g)
    (h1 : π g ≠ 1) (i : ℕ) (hi : c ^ i = 1) : l ^ j ∣ i := by
  obtain ⟨m, rfl⟩ : c ∈ Submonoid.powers g := mem_powers_iff_mem_zpowers.2 (hg c)
  simp only at hi hc
  rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at hi
  refine Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 fun hm => ?_)) hi
  obtain ⟨a, ha⟩ := gr_pow_of_dvd hl (ho ▸ orderOf_map_dvd π g)
  have ha0 : a ≠ 0 := fun e => h1 (orderOf_eq_one_iff.1 (by rw [ha, e, pow_zero]))
  have h2 : (π g) ^ m = (π g) ^ 1 := by rw [pow_one, ← map_pow, hc]
  rw [pow_eq_pow_iff_modEq, ha] at h2
  have h3 : m ≡ 1 [MOD l] := h2.of_dvd (dvd_pow_self l ha0)
  have h4 : 0 ≡ 1 [MOD l] := ((Nat.modEq_zero_iff_dvd.2 hm).symm).trans h3
  exact hl.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h4.symm))

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F]

theorem exists_character_full_order_on_coset {l : ℕ} [Fact l.Prime] {r : ℕ} {e : Fin (r + 1) → F} (he : FreeAll e) {U : Subgroup F}
    (hU : IsOpen (U : Set F)) {t : F} (hn : t ∈ Subgroup.normalizer (U : Set F)) (ht : t ∉ U) {j : ℕ}
    (hj : t ^ l ^ j ∈ U) : ∃ (V : Subgroup F) (hV : U ≤ V) (htV : t ∈ V) (ψ : V →* cyclicPrimePowerGroup l j),
      IsLocallyConstant ψ ∧ ∀ (u : F) (hu : u ∈ U) (i : ℕ),
        ψ ⟨u * t, V.mul_mem (hV hu) htV⟩ ^ i = 1 → l ^ j ∣ i := by
  have hl : l.Prime := Fact.out
  let V : Subgroup F := Subgroup.zpowers t ⊔ U
  have hV : U ≤ V := le_sup_right
  have htV : t ∈ V := (le_sup_left : Subgroup.zpowers t ≤ V) (Subgroup.mem_zpowers t)
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hV hU
  have hN : (U.subgroupOf V).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hV).2
    (sup_le ((Subgroup.zpowers_le).2 hn) Subgroup.le_normalizer)
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (V ⧸ U.subgroupOf V) := Subgroup.finite_quotient_of_finiteIndex
  let mk := QuotientGroup.mk' (U.subgroupOf V)
  have hk : ∀ v : V, mk v = 1 ↔ (v : F) ∈ U := fun v => QuotientGroup.eq_one_iff v
  have hmk : IsLocallyConstant mk := gr_lc_inv _ (U.subgroupOf V) (hU.preimage continuous_subtype_val)
    fun f n hn => by rw [map_mul, (hk n).2 hn, mul_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := cyclicPrimePowerGroup l j)
  have ho : orderOf g = l ^ j := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, gr_card_A]
  have hd : orderOf (mk ⟨t, htV⟩) ∣ orderOf g := by
    rw [ho, orderOf_dvd_iff_pow_eq_one, ← map_pow, hk]
    exact hj
  let π := monoidHomOfForallMemZpowers hg hd
  have hπ : π g = mk ⟨t, htV⟩ := monoidHomOfForallMemZpowers_apply_gen hg hd
  have hs : Function.Surjective π := by
    intro z
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ z
    have : V ≤ (π.range.comap mk).map V.subtype := sup_le
      ((Subgroup.zpowers_le).2 ⟨⟨t, htV⟩, ⟨g, hπ⟩, rfl⟩)
      fun u hu => ⟨⟨u, hV hu⟩, ⟨1, by rw [map_one, (hk _).2 hu]⟩, rfl⟩
    obtain ⟨w, hw, hwv⟩ := this v.2
    have hwv : w = v := Subtype.ext hwv
    subst hwv
    exact hw
  obtain ⟨ψ, h1, h2⟩ := gr_proj V e he hVo (cyclicPrimePowerGroup l j) _ π hs mk hmk
  refine ⟨V, hV, htV, ψ, h1, fun u hu i hi => pow_dvd_of_pow_eq_one_of_map_eq_generator hl hg ho π ?_ ?_ i hi⟩
  · rw [h2, hπ]
    have : (⟨u * t, V.mul_mem (hV hu) htV⟩ : V) = ⟨u, hV hu⟩ * ⟨t, htV⟩ := rfl
    rw [this, map_mul, (hk _).2 hu, one_mul]
  · rw [hπ, Ne, hk]
    exact ht

theorem primePowerCharacters_exist : Chr_Cut := by
  intro l _ F _ _ _ _ _ _ r e N0 N A s i he hN hA hs hs0 hsl hi
  have hl : l.Prime := Fact.out
  have hj : s ^ l ^ i ∈ (N0 : Subgroup F) := by
    obtain ⟨c, hc⟩ := dvd_pow_self l hi.ne'
    rw [hc, pow_mul]
    exact Subgroup.pow_mem _ hsl c
  obtain ⟨V, hV, hsV, ψ, h1, h2⟩ := exists_character_full_order_on_coset he N0.isOpen hs hs0 hj
  have hVo : IsOpen (V : Set F) := Subgroup.isOpen_mono hV N0.isOpen
  have hNV : (N : Subgroup F) ≤ V := fun f hf => hV (hN hf)
  refine ⟨⟨QuotientKernel ψ ⊓ A, (isOpen_characterKernel hVo ψ h1).inter A.isOpen⟩, ⟨⟨inf_le_right.trans hA.1, le_normalizer_of_forall_conj_mem fun g hg m hm =>
    ⟨conj_mem_characterKernel ψ g (hNV hg) m hm.1, conj_mem_of_mem_normalizer (hA.2 hg) hm.2⟩⟩, fun f hf => hf.2, ?_⟩, fun u hu hm => ?_⟩
  · show ∃ a : ℕ, (QuotientKernel ψ ⊓ (A : Subgroup F)).relIndex A = l ^ a
    rw [Subgroup.inf_relIndex_right]
    have := relIndex_characterKernel_dvd_card ψ (hA.1.trans hNV)
    rw [gr_card_A] at this
    exact gr_pow_of_dvd hl this
  · obtain ⟨h, h3⟩ := (mem_characterKernel_iff ψ _).1 hm.1
    have h4 := h2 u hu i (by rw [← map_pow]; exact h3)
    exact absurd (Nat.le_of_dvd hi h4) (not_le.2 (Nat.lt_pow_self hl.one_lt))

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterKernels
