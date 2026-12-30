import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.TranscendenceDegree

noncomputable section

open Classical

namespace PadicSections.G.GenericEigenpointProof

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians PadicSections.G.TranscendenceDegreeOfSums

theorem genericEigenpoint_of_no (hNo : JacobianGaloisConjunction) : PadicSections.G.ClassesOverSubfield.GenericEigenpoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l hl hlp S hSc
  obtain ⟨t₀, ht₀⟩ := hNo.1 p K k Ω hp hU h T hT _ hSc
  have hcover : ∀ z : T.M, cl T z ∈ S → ∃ x ∈ t₀, cl T z ∈ Lc k T x := by
    intro z hz
    have : cl T z ∈ ⋃ x ∈ t₀, Lc k T x := by rw [← ht₀]; exact hz
    simpa only [Set.mem_iUnion, exists_prop] using this
  have hLcS : ∀ x ∈ t₀, Lc k T x ⊆ S := by
    intro x hx y hy
    have : y ∈ ⋃ x ∈ t₀, Lc k T x := Set.mem_biUnion hx hy
    rw [← ht₀] at this; exact this
  have hne : t₀.Nonempty := by
    obtain ⟨x, hx, -⟩ := hcover 0 (by simpa using S.zero_mem)
    exact ⟨x, hx⟩
  obtain ⟨xs, hxs, hmax⟩ := t₀.exists_max_image (td k T) hne
  set d := td k T xs with hd
  have hY : ∀ z : T.M, cl T z ∈ S → d ≤ td k T z → Lc k T z ∈ t₀.image (Lc k T) := by
    intro z hz hdz
    obtain ⟨x, hx, hzx⟩ := hcover z hz
    obtain ⟨-, hor⟩ := hNo.2.2.1 p K k Ω hp hU h T hT x z hzx
    rcases hor with heq | hlt
    · exact Finset.mem_image.mpr ⟨x, hx, heq.symm⟩
    · exact absurd (lt_of_le_of_lt (hdz.trans (le_refl _)) hlt) (not_lt.mpr (hmax x hx))
  have hxsS : cl T xs ∈ S := hLcS xs hxs (self_mem hT xs)
  have hlp' : ¬ p ∣ l := fun hdv => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).mp hdv).symm
  have hlpow : ∀ j, ¬ p ∣ l ^ j := fun j hdv => hlp' (hp.dvd_of_dvd_pow hdv)
  have hcln : ∀ (m : ℕ) (X : T.M), cl T (m • X) = m • cl T X :=
    fun m X => map_nsmul (QuotientAddGroup.mk' T.Λ) m X
  have hmul : ∀ j : ℕ, cl T (l ^ j • xs) ∈ S ∧ d ≤ td k T (l ^ j • xs) := by
    intro j
    refine ⟨?_, td_le_td_nsmul_of_not_dvd hT (hlpow j) xs⟩
    rw [hcln]
    exact S.nsmul_mem hxsS _
  obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((t₀.image (Lc k T)).card + 1)) (t := t₀.image (Lc k T))
    (f := fun j => Lc k T (l ^ j • xs)) (by simp) (fun j _ => hY _ (hmul j).1 (hmul j).2)
  obtain ⟨a, b, hab', heq'⟩ : ∃ a b : ℕ, a < b ∧ Lc k T (l ^ a • xs) = Lc k T (l ^ b • xs) := by
    rcases lt_or_gt_of_ne hab with h1 | h1
    · exact ⟨a, b, h1, heq⟩
    · exact ⟨b, a, h1, heq.symm⟩
  set y := l ^ a • xs with hydef
  have hyN : Lc k T (l ^ (b - a) • y) = Lc k T y := by
    rw [hydef, smul_smul, ← pow_add, show b - a + a = b by omega]
    exact heq'.symm
  obtain ⟨σ₀, hσ₀, hσ₀y⟩ := hNo.2.2.2.1 p K k Ω hp hU h T hT y (l ^ (b - a) • y) hyN
  refine ⟨y, (hmul a).1, ⟨b - a, by omega, σ₀, hσ₀, hσ₀y⟩, (t₀.image (Lc k T)).card.factorial,
    Nat.factorial_ne_zero _, ?_⟩
  intro t htS htF
  have hyY : cl T y ∈ S ∧ d ≤ td k T y := hmul a
  have hjF : ∀ j : ℕ, T.IsFixedOverSubfield (k0 K k Ω) (j • t) := by
    intro j σ hσ
    have e : σ • (j • t) = j • (σ • t) := map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) j t
    rw [e, htF σ hσ]
  have htr : ∀ j : ℕ, cl T (y + j • t) ∈ S ∧ d ≤ td k T (y + j • t) := by
    intro j
    refine ⟨?_, hyY.2.trans (td_le_td_add_of_fx hp hU hT (hjF j) y)⟩
    rw [show cl T (y + j • t) = cl T y + cl T (j • t) from rfl, hcln]
    exact S.add_mem hyY.1 (S.nsmul_mem htS _)
  obtain ⟨a', ha', b', hb', hab2, heq2⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((t₀.image (Lc k T)).card + 1)) (t := t₀.image (Lc k T))
    (f := fun j => Lc k T (y + j • t)) (by simp) (fun j _ => hY _ (htr j).1 (htr j).2)
  obtain ⟨a', b', hab3, hb3, heq3⟩ : ∃ a' b' : ℕ, a' < b' ∧ b' ≤ (t₀.image (Lc k T)).card ∧
      Lc k T (y + a' • t) = Lc k T (y + b' • t) := by
    have ha'' := Finset.mem_range.mp ha'
    have hb'' := Finset.mem_range.mp hb'
    rcases lt_or_gt_of_ne hab2 with h1 | h1
    · exact ⟨a', b', h1, by omega, heq2⟩
    · exact ⟨b', a', h1, by omega, heq2.symm⟩
  have hFneg : T.IsFixedOverSubfield (k0 K k Ω) (-(a' • t)) := by
    intro σ hσ; rw [smul_neg, hjF a' σ hσ]
  have hc : Lc k T (y + (b' - a') • t) = Lc k T y := by
    have hb'eq : b' • t = (b' - a') • t + a' • t := by rw [← add_nsmul, Nat.sub_add_cancel hab3.le]
    have e1 : y + (b' - a') • t = (y + b' • t) + -(a' • t) := by rw [hb'eq]; abel
    have e2 : y = (y + a' • t) + -(a' • t) := by abel
    calc Lc k T (y + (b' - a') • t) = Lc k T ((y + b' • t) + -(a' • t)) := by rw [e1]
      _ = (fun w => w + cl T (-(a' • t))) '' Lc k T (y + b' • t) := Lc_add hU hT hFneg _
      _ = (fun w => w + cl T (-(a' • t))) '' Lc k T (y + a' • t) := by rw [heq3]
      _ = Lc k T ((y + a' • t) + -(a' • t)) := (Lc_add hU hT hFneg _).symm
      _ = Lc k T y := by rw [← e2]
  have hit : ∀ q : ℕ, Lc k T (y + (q * (b' - a')) • t) = Lc k T y := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e : y + ((q + 1) * (b' - a')) • t = (y + (q * (b' - a')) • t) + (b' - a') • t := by
        rw [add_mul, one_mul, add_nsmul, add_assoc]
      rw [e, Lc_add hU hT (hjF _), ih, ← Lc_add hU hT (hjF _), hc]
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (show 0 < b' - a' by omega) (show b' - a' ≤ (t₀.image (Lc k T)).card by omega)
  have hN : Lc k T (y + (t₀.image (Lc k T)).card.factorial • t) = Lc k T y := by
    rw [hq, mul_comm]; exact hit q
  obtain ⟨σ, hσ, hσy⟩ := hNo.2.2.2.1 p K k Ω hp hU h T hT y (y + (t₀.image (Lc k T)).card.factorial • t) hN
  exact ⟨σ, hσ, hσy⟩

end PadicSections.G.GenericEigenpointProof
