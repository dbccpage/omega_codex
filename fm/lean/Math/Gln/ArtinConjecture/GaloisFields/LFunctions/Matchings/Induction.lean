import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.Statement
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KeptTermsContourShift
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def Ext (M : Set B.Form) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m)) (mt mt' : Fin m → Option (Fin m)) : Prop :=
  Matching W c i M π mt' ∧ ∀ b ∈ S, mt' b = mt b

def MatchableIndices {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (bb : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun a => mt a = none ∧ (∀ b', mt b' ≠ some a) ∧ ∃ z, Couple W c i (π a) (π bb) z)

variable {W c i}

theorem matching_insert {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
    (h : IsReachedMatchingState W c i M π S mt) (bb : Fin m) (hb : π bb ∈ M) : IsReachedMatchingState W c i M π (insert bb S) mt := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩
  · intro b hbS
    rcases Finset.mem_insert.1 hbS with rfl | hbS
    · exact hb
    · exact h2 b hbS
  · intro a b hab
    exact Finset.mem_insert_of_mem (h3 a b hab)

theorem matching_insert_update {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
    (h : IsReachedMatchingState W c i M π S mt) (bb : Fin m) (hb : π bb ∈ M) (a : Fin m) (ha : a ∈ MatchableIndices W c i π mt bb) :
    IsReachedMatchingState W c i M π (insert bb S) (Function.update mt bb (some a)) := by
  obtain ⟨⟨hm1, hm2⟩, h2, h3⟩ := h
  simp only [MatchableIndices, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  obtain ⟨_, ha2, z, hz⟩ := ha
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a' b hb'
    by_cases hbb : b = bb
    · subst hbb
      rw [Function.update_self, Option.some.injEq] at hb'
      subst hb'
      exact ⟨hb, z, hz⟩
    · rw [Function.update_of_ne hbb] at hb'
      exact hm1 a' b hb'
  · intro a' b b' h1 h2'
    by_cases hb1 : b = bb <;> by_cases hb2 : b' = bb
    · rw [hb1, hb2]
    · exfalso
      rw [hb1, Function.update_self, Option.some.injEq] at h1
      rw [Function.update_of_ne hb2] at h2'
      subst h1
      exact ha2 b' h2'
    · exfalso
      rw [hb2, Function.update_self, Option.some.injEq] at h2'
      rw [Function.update_of_ne hb1] at h1
      subst h2'
      exact ha2 b h1
    · rw [Function.update_of_ne hb1] at h1
      rw [Function.update_of_ne hb2] at h2'
      exact hm2 a' b b' h1 h2'
  · intro b hbS
    rcases Finset.mem_insert.1 hbS with rfl | hbS
    · exact hb
    · exact h2 b hbS
  · intro a' b hab
    by_cases hbb : b = bb
    · rw [hbb]
      exact Finset.mem_insert_self _ _
    · rw [Function.update_of_ne hbb] at hab
      exact Finset.mem_insert_of_mem (h3 _ _ hab)

theorem ext_split {M : Set B.Form} (hCh : Choice W c i M) {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
    {mt : Fin m → Option (Fin m)} (h : IsReachedMatchingState W c i M π S mt) (bb : Fin m) (hbS : bb ∉ S) (hb : π bb ∈ M)
    (f : (Fin m → Option (Fin m)) → ℂ) :
    (∑ mt', if Ext W c i M π S mt mt' then f mt' else 0) =
      (∑ mt', if Ext W c i M π (insert bb S) mt mt' then f mt' else 0) +
      ∑ a ∈ MatchableIndices W c i π mt bb, ∑ mt', if Ext W c i M π (insert bb S) (Function.update mt bb (some a)) mt' then f mt' else 0 := by
  obtain ⟨⟨hm1, hm2⟩, h2, h3⟩ := h
  have hmb : mt bb = none := by
    cases hh : mt bb with
    | none => rfl
    | some a => exact absurd (h3 a bb hh) hbS
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun mt' _ => ?_
  have key1 : Ext W c i M π (insert bb S) mt mt' ↔ Ext W c i M π S mt mt' ∧ mt' bb = none := by
    constructor
    · rintro ⟨hM, hS⟩
      exact ⟨⟨hM, fun b hb' => hS b (Finset.mem_insert_of_mem hb')⟩, (hS bb (Finset.mem_insert_self _ _)).trans hmb⟩
    · rintro ⟨⟨hM, hS⟩, hn⟩
      refine ⟨hM, fun b hb' => ?_⟩
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · rw [hn, hmb]
      · exact hS b hb'
  have key2 : ∀ a, Ext W c i M π (insert bb S) (Function.update mt bb (some a)) mt' ↔
      Ext W c i M π S mt mt' ∧ mt' bb = some a := by
    intro a
    constructor
    · rintro ⟨hM, hS⟩
      refine ⟨⟨hM, fun b hb' => ?_⟩, ?_⟩
      · have hne : b ≠ bb := fun e => hbS (e ▸ hb')
        rw [hS b (Finset.mem_insert_of_mem hb'), Function.update_of_ne hne]
      · rw [hS bb (Finset.mem_insert_self _ _), Function.update_self]
    · rintro ⟨⟨hM, hS⟩, hn⟩
      refine ⟨hM, fun b hb' => ?_⟩
      rcases Finset.mem_insert.1 hb' with rfl | hb'
      · rw [hn, Function.update_self]
      · have hne : b ≠ bb := fun e => hbS (e ▸ hb')
        rw [Function.update_of_ne hne]
        exact hS b hb'
  simp only [key1, key2]
  by_cases hE : Ext W c i M π S mt mt'
  · cases hmb' : mt' bb with
    | none => simp [hE]
    | some a₀ =>
      have ha₀ : a₀ ∈ MatchableIndices W c i π mt bb := by
        obtain ⟨⟨hM1, hM2⟩, hS⟩ := hE
        obtain ⟨_, z, hz⟩ := hM1 a₀ bb hmb'
        simp only [MatchableIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        have hna : π a₀ ∉ M := fun hin => ((hCh.1 _ _ _ hz).1 hin) hb
        refine ⟨?_, ?_, z, hz⟩
        · cases hh : mt a₀ with
          | none => rfl
          | some a' => exact absurd (h2 a₀ (h3 a' a₀ hh)) hna
        · intro b' hb'
          have hb'S := h3 a₀ b' hb'
          have := hM2 a₀ b' bb ((hS b' hb'S).trans hb') hmb'
          exact hbS (this ▸ hb'S)
      simp [hE, ha₀]
  · simp [hE]

theorem ext_fin {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {mt : Fin m → Option (Fin m)}
    (h : IsReachedMatchingState W c i M π (Finset.univ.filter (π · ∈ M)) mt) (f : (Fin m → Option (Fin m)) → ℂ) :
    (∑ mt', if Ext W c i M π (Finset.univ.filter (π · ∈ M)) mt mt' then f mt' else 0) = f mt := by
  have key : ∀ mt', Ext W c i M π (Finset.univ.filter (π · ∈ M)) mt mt' ↔ mt' = mt := by
    intro mt'
    constructor
    · rintro ⟨⟨hM1, _⟩, hS⟩
      funext b
      by_cases hb : π b ∈ M
      · exact hS b (by simp [hb])
      · have e1 : mt' b = none := by
          cases hh : mt' b with
          | none => rfl
          | some a => exact absurd (hM1 a b hh).1 hb
        have e2 : mt b = none := by
          cases hh : mt b with
          | none => rfl
          | some a => exact absurd (h.2.2 a b hh) (by simp [hb])
        rw [e1, e2]
    · rintro rfl
      exact ⟨h.1, fun _ _ => rfl⟩
  simp only [key]
  simp

theorem ext_empty {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} (mt : Fin m → Option (Fin m))
    (f : (Fin m → Option (Fin m)) → ℂ) :
    (∑ mt', if Ext W c i M π ∅ mt mt' then f mt' else 0) = ∑ mt', if Matching W c i M π mt' then f mt' else 0 := by
  simp [Ext]

theorem step_alg {ι : Type} (s : Finset ι) (x y e : ℂ) (u v : ι → ℂ) (ε P : ℝ) (h0 : ‖x - y - ∑ a ∈ s, u a‖ ≤ ε)
    (h1 : ‖y - e‖ ≤ P) (h2 : ∀ a ∈ s, ‖u a - v a‖ ≤ P) : ‖x - (e + ∑ a ∈ s, v a)‖ ≤ ε + P + s.card * P := by
  have hx : x - (e + ∑ a ∈ s, v a) = (x - y - ∑ a ∈ s, u a) + (y - e) + ∑ a ∈ s, (u a - v a) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hx]
  refine (norm_add₃_le).trans (add_le_add (add_le_add h0 h1) ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]

theorem induct {M : Set B.Form} (hCh : Choice W c i M) {m : ℕ} (π : Fin m → B.Form) (I : Finset (Fin m) → (Fin m → Option (Fin m)) → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hst : ∀ S mt bb, IsReachedMatchingState W c i M π S mt → bb ∉ S → π bb ∈ M → mt bb = none →
      ‖I S mt - I (insert bb S) mt - ∑ a ∈ MatchableIndices W c i π mt bb, I (insert bb S) (Function.update mt bb (some a))‖ ≤ ε) :
    ∀ (r : ℕ) S mt, IsReachedMatchingState W c i M π S mt → ((Finset.univ.filter (π · ∈ M)) \ S).card = r →
      ‖I S mt - ∑ mt', if Ext W c i M π S mt mt' then I (Finset.univ.filter (π · ∈ M)) mt' else 0‖ ≤ ((m : ℝ) + 2) ^ r * ε := by
  intro r
  induction r with
  | zero =>
    intro S mt h hc
    have hS : S = Finset.univ.filter (π · ∈ M) := by
      apply Finset.Subset.antisymm
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact h.2.1 b hb
      · intro b hb
        by_contra hbS
        have hm : b ∈ (Finset.univ.filter (π · ∈ M)) \ S := Finset.mem_sdiff.2 ⟨hb, hbS⟩
        rw [Finset.card_eq_zero.1 hc] at hm
        simp at hm
    subst hS
    rw [ext_fin h]
    simp [hε]
  | succ r ih =>
    intro S mt h hc
    obtain ⟨bb, hbb⟩ : ((Finset.univ.filter (π · ∈ M)) \ S).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    rw [Finset.mem_sdiff, Finset.mem_filter] at hbb
    obtain ⟨⟨-, hbM⟩, hbS⟩ := hbb
    have hmb : mt bb = none := by
      cases hh : mt bb with
      | none => rfl
      | some a => exact absurd (h.2.2 a bb hh) hbS
    have hc' : ((Finset.univ.filter (π · ∈ M)) \ insert bb S).card = r := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simp [hbM, hbS]), hc]; rfl
    have h1 := ih (insert bb S) mt (matching_insert h bb hbM) hc'
    have h2 : ∀ a ∈ MatchableIndices W c i π mt bb, ‖I (insert bb S) (Function.update mt bb (some a)) -
        ∑ mt', if Ext W c i M π (insert bb S) (Function.update mt bb (some a)) mt' then
          I (Finset.univ.filter (π · ∈ M)) mt' else 0‖ ≤ ((m : ℝ) + 2) ^ r * ε :=
      fun a ha => ih _ _ (matching_insert_update h bb hbM a ha) hc'
    have h0 := hst S mt bb h hbS hbM hmb
    rw [ext_split hCh h bb hbS hbM]
    refine (step_alg _ _ _ _ _ _ _ _ h0 h1 h2).trans ?_
    have hcard : ((MatchableIndices W c i π mt bb).card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    have hp : (1 : ℝ) ≤ ((m : ℝ) + 2) ^ r := one_le_pow₀ (by linarith)
    have e1 := mul_nonneg (sub_nonneg.2 hp) hε
    have e2 := mul_le_mul_of_nonneg_right hcard (mul_nonneg (by linarith : (0:ℝ) ≤ ((m : ℝ) + 2) ^ r) hε)
    rw [pow_succ]
    nlinarith

end ArtinGaloisProofs.KeptTermsContourShift
