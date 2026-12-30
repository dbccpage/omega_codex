import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TorsionDualityStatement
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.CharacterSum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaIndependence.TorsionPairingCharacters
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.SimilarTranslates
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.TorsionLifts

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem torsionPairingDoubleOrthogonal_of_s2_dv (hS2 : S2) (hDv : Dv) : TorsionPairingDoubleOrthogonal := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT n hn H hHn h0 hadd t ht hperp
  obtain ⟨hbil, -, -, hdiag, -, -, hnd, -⟩ := hS2 p K k Ω hp hU h T hT n hn
  have : Finite (T.TorsionQuotient n) := (hDv p K k Ω hp hU h T hT n hn).2.1
  let _ : Fintype (T.TorsionQuotient n) := Fintype.ofFinite _
  by_contra hne
  push Not at hne
  let mk : T.TorsionPreimageSubgroup n → T.TorsionQuotient n := QuotientAddGroup.mk
  have hmk : ∀ (A B : T.M) (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n), mk ⟨A, hA⟩ = mk ⟨B, hB⟩ → B - A ∈ T.Λ :=
    fun A B hA hB e => TorsionLifts.mk_eq_sub hA hB e
  have hmk' : ∀ (A B : T.M) (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n), B - A ∈ T.Λ → mk ⟨A, hA⟩ = mk ⟨B, hB⟩ := by
    intro A B hA hB e
    apply QuotientAddGroup.eq.2
    rw [AddSubgroup.mem_addSubgroupOf]
    simpa [neg_add_eq_sub] using e
  let bs : T.TorsionQuotient n → T.M := fun x => ((Quotient.out x : T.TorsionPreimageSubgroup n) : T.M)
  have hbs : ∀ x, bs x ∈ T.TorsionPreimageSubgroup n := fun x => (Quotient.out x).2
  have hbsmk : ∀ x, mk ⟨bs x, hbs x⟩ = x := fun x => QuotientAddGroup.out_eq' x
  have hlam : ∀ (c A : T.M) (hc : c ∈ T.TorsionPreimageSubgroup n) (hA : A ∈ T.TorsionPreimageSubgroup n), T.ee n c (bs (mk ⟨A, hA⟩)) = T.ee n c A := by
    intro c A hc hA
    have hd : bs (mk ⟨A, hA⟩) - A ∈ T.Λ := hmk _ _ hA (hbs _) (hbsmk _).symm
    have e : bs (mk ⟨A, hA⟩) = A + (bs (mk ⟨A, hA⟩) - A) := by abel
    rw [e, TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT hn hc hA hd]
  set s : Finset (T.TorsionQuotient n) := Finset.univ.filter (fun x => ∃ b, ∃ hb : b ∈ H, x = mk ⟨b, hHn hb⟩) with hsd
  have hmem : ∀ x, x ∈ s ↔ ∃ b, ∃ hb : b ∈ H, x = mk ⟨b, hHn hb⟩ := fun x => by simp [hsd]
  have hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s := by
    intro a ha b hb
    obtain ⟨a', ha', rfl⟩ := (hmem a).1 ha
    obtain ⟨b', hb', rfl⟩ := (hmem b).1 hb
    obtain ⟨c, hc, hcd⟩ := hadd a' ha' b' hb'
    refine (hmem _).2 ⟨c, hc, ?_⟩
    rw [← QuotientAddGroup.mk_add]
    exact hmk' _ _ _ _ hcd
  have hs0 : (0 : T.TorsionQuotient n) ∈ s := (hmem 0).2 ⟨0, h0, rfl⟩
  set tb : T.TorsionQuotient n := mk ⟨t, ht⟩ with htb
  have htb_not : tb ∉ s := by
    intro htb'
    obtain ⟨b, hb, e⟩ := (hmem tb).1 htb'
    have := hmk _ _ _ _ e
    exact hne b hb (by simpa [neg_sub] using T.Λ.neg_mem this)
  let w : T.TorsionQuotient n → Ω := fun x => (if x ∈ s then 1 else 0) - (if x - tb ∈ s then 1 else 0)
  have hw0 : w 0 = 1 := by
    have : ¬ (0 - tb ∈ s) := fun h' => htb_not (by
      have := TorsionCharacterSum.neg_mem s hs hs0 h'; simpa using this)
    simp only [w, if_pos hs0, if_neg this, sub_zero]
  have hcs := PairingCharacterSum.char_sum T n bs (fun x => ⟨hbs x, hbsmk x⟩)
    (fun A A' B hA hA' hB => (hbil A A' B hA hA' hB).1)
    (fun A B B' hA hB hB' => (hbil B B' A hB hB' hA).2) hdiag hnd w ?_
  · have := hcs 0
    rw [hw0] at this
    exact one_ne_zero this
  intro c hc
  let χ : T.TorsionQuotient n → Ω := fun x => T.ee n c (bs x)
  have hχ : ∀ x y, χ (x + y) = χ x * χ y := by
    intro x y
    have hxy : (bs x + bs y) ∈ T.TorsionPreimageSubgroup n := (T.TorsionPreimageSubgroup n).add_mem (hbs x) (hbs y)
    have e1 : mk ⟨bs x + bs y, hxy⟩ = mk ⟨bs (x + y), hbs _⟩ := by
      rw [hbsmk, show (⟨bs x + bs y, hxy⟩ : T.TorsionPreimageSubgroup n) = ⟨bs x, hbs x⟩ + ⟨bs y, hbs y⟩ from rfl]
      show (QuotientAddGroup.mk (⟨bs x, hbs x⟩ + ⟨bs y, hbs y⟩ : T.TorsionPreimageSubgroup n) : T.TorsionQuotient n) = x + y
      rw [QuotientAddGroup.mk_add]
      exact congrArg₂ (· + ·) (hbsmk x) (hbsmk y)
    have hd := hmk _ _ hxy (hbs _) e1
    have e : bs (x + y) = (bs x + bs y) + (bs (x + y) - (bs x + bs y)) := by abel
    show T.ee n c (bs (x + y)) = T.ee n c (bs x) * T.ee n c (bs y)
    rw [e, TorsionLifts.weilPairing_add_mem_Lambda_right hS2 hp hU hT hn hc hxy hd]
    exact (hbil (bs x) (bs y) c (hbs x) (hbs y) hc).2
  have hf1 : Finset.univ.filter (fun x => x ∈ s) = s := by ext x; simp
  have hf2 : Finset.univ.filter (fun x => x - tb ∈ s) = s.image (· + tb) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx; exact ⟨x - tb, hx, by abel⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have e2 : ∑ x, w x * χ x = (∑ y ∈ s, χ y) - χ tb * ∑ y ∈ s, χ y := by
    simp only [w, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_filter, hf1, hf2]
    have hsh := TorsionCharacterSum.sum_shift χ hχ s tb
    simp only [χ] at hsh ⊢
    convert (congrArg (fun z => (∑ x ∈ s, T.ee n c (bs x)) - z) hsh) using 3
    ext y; simp
  show ∑ x, w x * χ x = 0
  by_cases hall : ∀ y ∈ s, χ y = 1
  · have hperpc : ∀ b ∈ H, T.ee n b c = 1 := by
      intro b hb
      have h1 := hall _ ((hmem _).2 ⟨b, hb, rfl⟩)
      have h2 : T.ee n c b = 1 := by
        have := hlam c b hc (hHn hb)
        simp only [χ] at h1
        rw [this] at h1
        exact h1
      exact SimilarTranslates.weilPairing_eq_one_swap hS2 hp hU hT hn (hHn hb) hc h2
    have h3 := SimilarTranslates.weilPairing_eq_one_swap hS2 hp hU hT hn hc ht (hperp c hc hperpc)
    have hct : χ tb = 1 := by
      show T.ee n c (bs (mk ⟨t, ht⟩)) = 1
      rw [hlam c t hc ht]; exact h3
    rw [e2, hct]; ring
  · push Not at hall
    obtain ⟨h₀, h₀s, hne'⟩ := hall
    rw [e2, TorsionCharacterSum.sum_zero χ hχ s hs h₀s hne']
    ring

end PadicSections.G
