import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.ProPAutomorphisms.FrattiniAutomorphisms

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions

theorem ge_char (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) (H : Subgroup Q)
    (hH : H ≠ ⊤) : ∃ χ : Q →* Multiplicative (ZMod p), χ ≠ 1 ∧ ∀ x ∈ H, χ x = 1 := by
  obtain ⟨K, hK, hHK⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have := hQ.isNilpotent
  have hN : K.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom K Group.normalizerCondition_of_isNilpotent hK
  have hc := AbsoluteGrothendieck.SenOperatorFreeProP.ProPAutomorphisms.card_quotient_eq_prime_of_isCoatom p hQ K hK
  have hc' : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod]
  let e := mulEquivOfPrimeCardEq hc hc'
  refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' K), fun h => hK.1 ?_, fun x hx => ?_⟩
  · rw [eq_top_iff]
    intro x _
    have h1 : e (QuotientGroup.mk' K x) = 1 := DFunLike.congr_fun h x
    have h2 : QuotientGroup.mk' K x = 1 := by simpa using h1
    exact (QuotientGroup.eq_one_iff x).1 h2
  · have h2 : QuotientGroup.mk' K x = 1 := (QuotientGroup.eq_one_iff x).2 (hHK hx)
    show e (QuotientGroup.mk' K x) = 1
    rw [h2, map_one]

theorem ge_open {G F P : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F] [Group P]
    (π : G →* F) (hπ : Continuous π) (t : (⊤ : Subgroup F) →* P) (ht : IsLocallyConstant t) :
    IsOpen (((t.comp (Subgroup.topEquiv.symm.toMonoidHom)).comp π).ker : Set G) := by
  have h1 : IsOpen (t ⁻¹' {1}) := ht _
  have h2 : Continuous fun x : G => (⟨π x, Subgroup.mem_top _⟩ : (⊤ : Subgroup F)) := hπ.subtype_mk _
  exact h1.preimage h2

theorem ge_abs (p : ℕ) [Fact p.Prime] {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group F] [TopologicalSpace F] (I : Set G) {n : ℕ} (b : Fin n → (⊤ : Subgroup F)) (π : G →* F)
    (hb : FreeSys p ⊤ n b) (hπ : Continuous π) (hs : Function.Surjective π) (hI : ∀ δ ∈ I, π δ = 1)
    (hk : ∀ S : Finset (G →* Multiplicative (ZMod p)),
      (∀ χ ∈ S, IsOpen (χ.ker : Set G) ∧ ∀ δ ∈ I, χ δ = 1) → S.card ≤ p ^ n)
    (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) (m : ℕ) (hm : N.index = p ^ m) (hIN : ∀ δ ∈ I, δ ∈ N)
    (γ : G) (hγ : π γ = 1) : γ ∈ N := by
  classical
  have hp : p.Prime := Fact.out
  choose g hg using fun i : Fin n => hs (b i : F)
  let L : ∀ {P : Type} [Group P], ((⊤ : Subgroup F) →* P) → G →* P := fun t =>
    (t.comp (Subgroup.topEquiv.symm.toMonoidHom)).comp π
  have hLg : ∀ {P : Type} [Group P] (t : (⊤ : Subgroup F) →* P) (i : Fin n), L t (g i) = t (b i) := by
    intro P _ t i
    show t (Subgroup.topEquiv.symm (π (g i))) = t (b i)
    rw [hg i]
    rfl
  have hL1 : ∀ {P : Type} [Group P] (t : (⊤ : Subgroup F) →* P) (x : G), π x = 1 → L t x = 1 := by
    intro P _ t x hx
    show t (Subgroup.topEquiv.symm (π x)) = 1
    rw [hx, map_one, map_one]
  have hM : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
    rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])
  have step : ∀ χ : G →* Multiplicative (ZMod p), IsOpen (χ.ker : Set G) → (∀ δ ∈ I, χ δ = 1) →
      (∀ i, χ (g i) = 1) → χ = 1 := by
    intro χ ho hχI hχg
    choose t ht using fun α : Fin n → Multiplicative (ZMod p) => (hb _ hM α).exists
    have hinj : Function.Injective fun α => L (t α) := by
      intro α β h
      funext i
      rw [← (ht α).2 i, ← (ht β).2 i, ← hLg, ← hLg]
      exact DFunLike.congr_fun h (g i)
    have hmem : χ ∈ Finset.univ.image fun α => L (t α) := by
      by_contra hn
      have h1 := hk (insert χ (Finset.univ.image fun α => L (t α))) (by
        intro ψ hψ
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact ⟨ho, hχI⟩
        · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hψ
          exact ⟨ge_open π hπ _ (ht α).1, fun δ hδ => hL1 _ _ (hI δ hδ)⟩)
      rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hinj] at h1
      simp at h1
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hmem
    have hα : t α = 1 := (hb _ hM (fun _ => 1)).unique ⟨(ht α).1, fun i => by rw [← hLg]; exact hχg i⟩
      ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    rw [hα]
    rfl
  have hidx : N.index ≠ 0 := by rw [hm]; exact pow_ne_zero _ hp.ne_zero
  have : N.FiniteIndex := ⟨hidx⟩
  have hQ : IsPGroup p (G ⧸ N) := IsPGroup.of_card (n := m) (by rw [← hm]; rfl)
  obtain ⟨t, ht1, ht2⟩ := (hb _ hQ fun i => QuotientGroup.mk' N (g i)).exists
  let u : G →* G ⧸ N := QuotientGroup.mk' N
  let w : G →* (G ⧸ N) × (G ⧸ N) := u.prod (L t)
  have hQ2 : IsPGroup p ((G ⧸ N) × (G ⧸ N)) := IsPGroup.of_card (n := m + m) (by
    rw [Nat.card_prod, pow_add, ← hm]; rfl)
  have hE : (u.eqLocus (L t)).map w.rangeRestrict = ⊤ := by
    by_contra hne
    obtain ⟨χ, hχ1, hχ⟩ := ge_char p w.range (hQ2.to_subgroup _) _ hne
    apply hχ1
    have hsub : ∀ x : G, x ∈ N → L t x = 1 → (χ.comp w.rangeRestrict) x = 1 := by
      intro x h1 h2
      have : w.rangeRestrict x = 1 := Subtype.ext (Prod.ext ((QuotientGroup.eq_one_iff x).2 h1) h2)
      rw [MonoidHom.comp_apply, this, map_one]
    have h0 := step (χ.comp w.rangeRestrict)
      (Subgroup.isOpen_mono (H₁ := N ⊓ (L t).ker) (fun x hx => hsub x hx.1 hx.2)
        (hN.inter (ge_open π hπ t ht1)))
      (fun δ hδ => hsub δ (hIN δ hδ) (hL1 t δ (hI δ hδ)))
      (fun i => hχ _ ⟨g i, (show u (g i) = L t (g i) by rw [hLg, ht2]), rfl⟩)
    ext y
    obtain ⟨x, rfl⟩ := w.rangeRestrict_surjective y
    exact congrArg _ (DFunLike.congr_fun h0 x)
  have hγE : w.rangeRestrict γ ∈ (u.eqLocus (L t)).map w.rangeRestrict := hE ▸ Subgroup.mem_top _
  obtain ⟨e, he, hew⟩ := hγE
  have h1 : w e = w γ := congrArg Subtype.val hew
  have h2 : u e = u γ := congrArg Prod.fst h1
  have h3 : L t e = L t γ := congrArg Prod.snd h1
  have h4 : u e = L t e := he
  exact (QuotientGroup.eq_one_iff γ).1 (show u γ = 1 by rw [← h2, h4, h3, hL1 t γ hγ])

theorem gens (p : ℕ) [Fact p.Prime] : KummerGeneratorsStatement p := by
  intro n d F _ _ _ _ _ _ b π hd _ hb hπ hs hM γ hγ N hN hNo hk hI
  obtain ⟨m, hm⟩ := hk
  refine ge_abs p {δ | ∃ a ∉ Set.range d, ∃ O, IsPlaceOverPoint₃ p O a ∧ Ine p O δ} b π hb hπ hs ?_ ?_ N hNo m hm ?_ γ hγ
  · rintro δ ⟨a, ha, O, hO, hδ⟩
    exact hM δ fun N' _ _ _ h => h a ha O hO δ hδ
  · intro S hS
    exact card_unramified_characters_le_pow₃ p n d hd S fun χ hχ => ⟨(hS χ hχ).1, fun a ha O hO δ hδ => (hS χ hχ).2 δ ⟨a, ha, O, hO, hδ⟩⟩
  · rintro δ ⟨a, ha, O, hO, hδ⟩
    exact hI a ha O hO δ hδ
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
