import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactorProduct.AssemblyStatement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical

namespace ArtinAllFieldsLemmas.GammaFactorProductFormula
open ArtinAllFieldsProofs.Z ArtinAllFieldsProofs.Z.B

theorem prod_alpha {A T : Type*} [Fintype A] [Fintype T] (φ : A → T) (g : ℕ)
    (hg : ∀ b, Nat.card {a // φ a = b} = g) (F : T → ℂ) :
    ∏ a, F (φ a) = (∏ b, F b) ^ g := by
  rw [← Fintype.prod_fiberwise' φ F, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.prod_const, Finset.card_univ, ← hg b, Nat.card_eq_fintype_card]

theorem exists_over (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (w : FinitePlaceType K) : ∃ Q : FinitePlaceType K₁, Over K K₁ Q w := by
  haveI := w.isMaximal
  obtain ⟨M, hM, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K₁) w.asIdeal
    (by simp [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 K₁))])
  have hne : M ≠ ⊥ := by
    rintro rfl
    apply w.ne_bot
    rw [← hc, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 K₁))]
  exact ⟨⟨M, hM.isPrime, hne⟩, hc⟩

theorem over_unique {K K₁ : Type} [Field K] [NumberField K] [Field K₁] [NumberField K₁] [Algebra K K₁]
    {Q : FinitePlaceType K₁} {w w' : FinitePlaceType K} (h : Over K K₁ Q w) (h' : Over K K₁ Q w') : w = w' :=
  HeightOneSpectrum.ext (h.symm.trans h')

def betaCond (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (Q : FinitePlaceType K₁) (w : FinitePlaceType K) (β : w.adicCompletion K → ℂ) : Prop :=
  IsLocalQuasiCharacter w β ∧ β 0 = 0 ∧ ∀ x, x ≠ 0 → β (locNorm K K₁ Q w x) = 1

theorem finite_order {G M : Type*} [Group G] [CommGroup M] (R : G → Prop)
    [Finite {α : G →* M // ∀ g, R g → α g = 1}] (α : G →* M) (h : ∀ g, R g → α g = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ g, α g ^ n = 1 := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (⟨α ^ i, fun g hg => by simp [h g hg]⟩ : {α : G →* M // ∀ g, R g → α g = 1}))
  have he' : ∀ g, α g ^ i = α g ^ j := fun g => by
    have := DFunLike.congr_fun (congrArg Subtype.val he) g
    simpa using this
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, fun g => ?_⟩
    rw [pow_sub _ hlt.le, he' g, mul_inv_cancel]
  · refine ⟨i - j, Nat.sub_pos_of_lt hlt, fun g => ?_⟩
    rw [pow_sub _ hlt.le, he' g, mul_inv_cancel]

theorem main : ArtinAllFieldsProofs.Z.B.HeadGammaProdJoin := by
  unfold ArtinAllFieldsProofs.Z.B.HeadGammaProdJoin
  intro hLI _ _ _ hOff hSmN hSmM hQC _ hBC hRC hPA _ _ hRec hT p _ ι E _ _ ιE hStd K _ _ _ K₁ _ _ _ _ _ hAb
  have hP := (hPA p ι E ιE hStd K K₁).1
  have hP₁ : (P ι E ιE K₁).Finite := (hPA p ι E ιE hStd K₁ K₁).1
  have hPiff := (hPA p ι E ιE hStd K K₁).2
  choose lam hlam4 hlam using fun (Q : FinitePlaceType K₁) (w : FinitePlaceType K) (h : Over K K₁ Q w) => hT K K₁ hAb Q w h
  let und : FinitePlaceType K₁ → FinitePlaceType K := fun Q => Q.under (𝓞 K)
  have hund : ∀ {Q w}, Over K K₁ Q w → und Q = w := fun {Q w} h =>
    over_unique (Q := Q) rfl h
  let l : FinitePlaceType K₁ → ℂ := fun Q => if h : Over K K₁ Q (und Q) then lam Q (und Q) h else 1
  have hl4 : ∀ Q, l Q ^ 4 = 1 := fun Q => by
    simp only [l]; split
    · exact hlam4 _ _ _
    · exact one_pow 4
  refine ⟨∏ Q ∈ hP₁.toFinset, l Q, ?_, ?_⟩
  · rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun Q _ => hl4 Q
  intro S hS hU N hN χ k hχ hk
  let A := {α : Gal K S →* ℂ_[p]ˣ // ∀ g, α (N g) = 1}
  let c : (w : FinitePlaceType K) → w.adicCompletion K → ℂ := fun w => smoothCharacterAt ι S χ k w
  have hres := fun Q w h => hRC hRec hLI p ι E ιE hStd K K₁ hAb S hS hU N hN Q w h
  have hpos : ∀ Q w, Over K K₁ Q w →
      0 < Nat.card {β // betaCond K K₁ Q w β} ∧ 0 < Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} := fun Q w h => by
    have h1 := hBC hLI K K₁ hAb Q w h
    have h2 : 0 < Module.finrank K K₁ := Module.finrank_pos
    rw [← h1] at h2
    exact ⟨Nat.pos_of_mul_pos_right h2, Nat.pos_of_mul_pos_left h2⟩
  have hsame : ∀ w Q Q', Over K K₁ Q w → Over K K₁ Q' w → ∀ β, betaCond K K₁ Q w β → betaCond K K₁ Q' w β := by
    intro w Q Q' h h' β hβ
    have hc := (hres Q w h).2 β hβ.1 hβ.2.1 hβ.2.2
    have hn : Nonempty {α : A // ∀ x, x ≠ 0 → smoothCharacterAt ι S α.1 (fun _ => 0) w x = β x} :=
      (Nat.card_pos_iff.mp (hc ▸ (hpos Q w h).2)).1
    obtain ⟨α, hα⟩ := hn
    obtain ⟨β', hb1, hb2, hb3, hb4⟩ := (hres Q' w h').1 α
    have : β' = β := funext fun x => by
      by_cases hx : x = 0
      · rw [hx, hb2, hβ.2.1]
      · rw [← hb4 x hx, hα x hx]
    exact this ▸ ⟨hb1, hb2, hb3⟩
  have hevQ : ∀ Q ∈ P ι E ιE K₁, ∀ᶠ s in far, ∀ (h : Over K K₁ Q (und Q)),
      ∏ᶠ β : {β // betaCond K K₁ Q (und Q) β}, gamma (und Q) (fun x => c (und Q) x * β.1 x) s =
        lam Q (und Q) h * gamma Q (fun x => c (und Q) (locNorm K K₁ Q (und Q) x)) s := by
    intro Q _
    by_cases h : Over K K₁ Q (und Q)
    · exact (hlam Q (und Q) h (c (und Q)) (hQC p ι E ιE hStd K S hS χ k hχ hk _)).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' h
  filter_upwards [hP₁.eventually_all.mpr hevQ] with s hs
  rw [finprod_mem_eq_finite_toFinset_prod _ hP₁]
  rcases (P ι E ιE K).eq_empty_or_nonempty with hE | ⟨w₀, hw₀⟩
  · have : P ι E ιE K₁ = ∅ := Set.eq_empty_of_forall_notMem fun Q hQ => by
      obtain ⟨w, hw, -⟩ := (hPiff Q).mp hQ
      rw [hE] at hw; exact hw
    have h0 : hP₁.toFinset = ∅ := by simpa using this
    simp [h0, hE]
  haveI hA : Finite A := by
    obtain ⟨Q, hQ⟩ := exists_over K K₁ w₀
    choose φ hφ using (hres Q w₀ hQ).1
    let φ' : A → {β // betaCond K K₁ Q w₀ β} := fun a => ⟨φ a, (hφ a).1, (hφ a).2.1, (hφ a).2.2.1⟩
    haveI := (Nat.card_pos_iff.mp (hpos Q w₀ hQ).1).2
    haveI : ∀ b, Finite {a // φ' a = b} := fun b => by
      have hc := (hres Q w₀ hQ).2 b.1 b.2.1 b.2.2.1 b.2.2.2
      haveI := (Nat.card_pos_iff.mp (hc ▸ (hpos Q w₀ hQ).2)).2
      refine Finite.of_injective (β := {α : A // ∀ x, x ≠ 0 → smoothCharacterAt ι S α.1 (fun _ => 0) w₀ x = b.1 x})
        (fun a => ⟨a.1, fun x hx => ?_⟩) fun a a' h => Subtype.ext (by simpa using congrArg Subtype.val h)
      rw [(hφ a.1).2.2.2 x hx]; exact congrFun (congrArg Subtype.val a.2) x
    exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv φ')
  haveI : Fintype A := Fintype.ofFinite A
  have hord : ∀ a : A, ∃ n : ℕ, 0 < n ∧ ∀ g, a.1 g ^ n = 1 := fun a => by
    haveI : Finite {α : Gal K S →* ℂ_[p]ˣ // ∀ g, g ∈ Set.range N → α g = 1} :=
      Finite.of_injective (β := A) (fun α => ⟨α.1, fun g => α.2 _ ⟨g, rfl⟩⟩)
        fun x y h => Subtype.ext (congrArg Subtype.val h :)
    exact finite_order (fun g => g ∈ Set.range N) a.1 (by rintro _ ⟨g, rfl⟩; exact a.2 g)
  rw [finprod_eq_prod_of_fintype]
  simp only [finprod_mem_eq_finite_toFinset_prod _ hP]
  rw [Finset.prod_comm]
  have hmap : ∀ Q ∈ hP₁.toFinset, und Q ∈ hP.toFinset := fun Q hQ => by
    obtain ⟨w, hw, hov⟩ := (hPiff Q).mp (hP₁.mem_toFinset.mp hQ)
    rw [hund hov]; exact hP.mem_toFinset.mpr hw
  rw [← Finset.prod_fiberwise_of_maps_to hmap, ← Finset.prod_fiberwise_of_maps_to hmap,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hw' := hP.mem_toFinset.mp hw
  obtain ⟨Q, hQ⟩ := exists_over K K₁ w
  have hmem : ∀ Q', Q' ∈ hP₁.toFinset.filter (fun Q' => und Q' = w) ↔ Over K K₁ Q' w := fun Q' => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => ⟨(hPiff Q').mpr ⟨w, hw', h⟩, hund h⟩⟩
    obtain ⟨v, -, hv⟩ := (hPiff Q').mp h1
    rw [hund hv] at h2; exact h2 ▸ hv
  set F := hP₁.toFinset.filter (fun Q' => und Q' = w) with hF
  have hcard : Nat.card {Q' : FinitePlaceType K₁ // Over K K₁ Q' w} = F.card := Nat.subtype_card F hmem
  haveI : Finite {β // betaCond K K₁ Q w β} := (Nat.card_pos_iff.mp (hpos Q w hQ).1).2
  haveI : Fintype {β // betaCond K K₁ Q w β} := Fintype.ofFinite _
  let G : {β // betaCond K K₁ Q w β} → ℂ := fun β => gamma w (fun x => c w x * β.1 x) s
  choose φ hφ using (hres Q w hQ).1
  let φ' : A → {β // betaCond K K₁ Q w β} := fun a => ⟨φ a, (hφ a).1, (hφ a).2.1, (hφ a).2.2.1⟩
  have exists_place_above₆ : ∀ b, Nat.card {a // φ' a = b} = F.card := fun b => by
    rw [← hcard, ← (hres Q w hQ).2 b.1 b.2.1 b.2.2.1 b.2.2.2]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ⟨fun h x hx => ?_, fun h => Subtype.ext (funext fun x => ?_)⟩)
    · rw [(hφ a).2.2.2 x hx]; exact congrFun (congrArg Subtype.val h) x
    · by_cases hx : x = 0
      · subst hx; exact (hφ a).2.1.trans b.2.2.1.symm
      · exact ((hφ a).2.2.2 x hx).symm.trans (h x hx)
  have hα : ∀ a : A, gamma w (smoothCharacterAt ι S (χ * a.1) k w) s = G (φ' a) := fun a => congrFun
    (hOff K w _ _ fun x hx => by
      rw [hSmM p ι E ιE hStd K S hS χ k hχ hk a.1 (hord a) w x hx, (hφ a).2.2.2 x hx]) s
  have hQ' : ∀ Q' ∈ F, l Q' * gamma Q' (smoothCharacterAt ι (above K K₁ S) (χ.comp N.toMonoidHom)
      (fun τ => k (τ.comp (algebraMap K K₁))) Q') s = ∏ b, G b := fun Q' hF' => by
    have hov := (hmem Q').mp hF'
    have hu : und Q' = w := hund hov
    subst hu
    have h1 := hs Q' ((hPiff Q').mpr ⟨_, hw', hov⟩) hov
    have h2 : gamma Q' (smoothCharacterAt ι (above K K₁ S) (χ.comp N.toMonoidHom)
        (fun τ => k (τ.comp (algebraMap K K₁))) Q') = gamma Q' (fun x => c (und Q') (locNorm K K₁ Q' (und Q') x)) :=
      hOff K₁ Q' _ _ fun x hx => hSmN p ι K K₁ S N hN χ k Q' (und Q') hov x hx
    have hl : l Q' = lam Q' (und Q') hov := dif_pos hov
    rw [hl, h2, ← h1, ← finprod_eq_prod_of_fintype]
    exact finprod_eq_of_bijective
      (fun β => ⟨β.1, hsame _ Q' Q hov hQ β.1 β.2⟩)
      ⟨fun x y h => Subtype.ext (congrArg Subtype.val h :),
        fun b => ⟨⟨b.1, hsame _ Q Q' hQ hov b.1 b.2⟩, rfl⟩⟩ fun β => rfl
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, Finset.prod_congr rfl fun a _ => hα a,
    prod_alpha φ' F.card exists_place_above₆ G, ← Finset.prod_const, ← Finset.prod_congr rfl hQ', Finset.prod_mul_distrib,
    mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  refine Finset.prod_ne_zero_iff.mpr fun Q' _ h0 => ?_
  have := hl4 Q'
  rw [h0] at this
  norm_num at this

end ArtinAllFieldsLemmas.GammaFactorProductFormula

namespace ArtinAllFieldsProofs.Z.B

theorem headGammaProdJoin_holds : ArtinAllFieldsProofs.Z.B.HeadGammaProdJoin :=
  ArtinAllFieldsLemmas.GammaFactorProductFormula.main

end ArtinAllFieldsProofs.Z.B
