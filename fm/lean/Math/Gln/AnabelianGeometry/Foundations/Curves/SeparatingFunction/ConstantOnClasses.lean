import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Classical

namespace GrdNineDOne

variable {L F : Type} [Field L] [Field F]

theorem res_inv {W : ValuationSubring L} (r : W →+* F)
    (hz : ∀ a, r a = 0 ↔ W.valuation (a : L) < 1) (a : W) (ha : r a ≠ 0) :
    ∃ h : (a : L)⁻¹ ∈ W, r ⟨_, h⟩ = (r a)⁻¹ := by
  have h1 : W.valuation (a : L) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 a.2) (not_lt.1 (fun h => ha ((hz a).2 h)))
  have h0 : (a : L) ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
  have hm : (a : L)⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
  refine ⟨hm, ?_⟩
  have : (⟨_, hm⟩ : W) * a = 1 := Subtype.ext (by simp [h0])
  have h2 : r ⟨_, hm⟩ * r a = 1 := by rw [← map_mul, this, map_one]
  exact eq_inv_of_mul_eq_one_left h2

theorem val_add_one {X : ValuationSubring F} {u : F} (h : X.valuation (u - 1) < 1) :
    X.valuation u = 1 := by
  have := Valuation.map_add_eq_of_lt_right X.valuation (x := u - 1) (y := 1) (by rwa [map_one])
  rwa [sub_add_cancel, map_one] at this


variable {k₁ : Type} [Field k₁] [Algebra k₁ L] {O : ValuationSubring k₁}

theorem pt {ι : Type} {Wv : ι → ValuationSubring L} {Fb : ι → Type} [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] {res : ∀ i, Wv i →+* Fb i} {z : L}
    (hD : GrdData O z Wv Fb res) (i : ι) (x : HPlace (IsLocalRing.ResidueField O) (Fb i))
    {y : L} {β : k₁} (hβ : β ∈ O) (hy : y ≠ algebraMap k₁ L β) (c : O)
    (hc : GrdAt O Wv Fb res i x (y - algebraMap k₁ L β)⁻¹ c) :
    (IsLocalRing.residue O c ≠ 0 → ∀ U : Oˣ, (U : O) = c →
        GrdAt O Wv Fb res i x y (⟨β, hβ⟩ + ((U⁻¹ : Oˣ) : O))) ∧
      (IsLocalRing.residue O c = 0 → GrdAt O Wv Fb res i x y⁻¹ 0) := by
  obtain ⟨hb, hx⟩ := hc
  obtain ⟨-, hz, hconst, -⟩ := hD.2.2.2 i
  have hβW : algebraMap k₁ L β ∈ Wv i := by
    show β ∈ (Wv i).comap (algebraMap k₁ L)
    rw [(hD.2.1 i).1]; exact hβ
  have hrβ := hconst β hβ hβW
  have hne : y - algebraMap k₁ L β ≠ 0 := sub_ne_zero.2 hy
  have hb0 : (y - algebraMap k₁ L β)⁻¹ ≠ 0 := inv_ne_zero hne
  set b := (y - algebraMap k₁ L β)⁻¹ with hbdef
  set r := res i
  have hxc : ∀ e, algebraMap (IsLocalRing.ResidueField O) (Fb i) e ∈ x.1 := x.2.1
  refine ⟨fun hc0 U hU => ?_, fun hc0 => ?_⟩
  · set ch := algebraMap (IsLocalRing.ResidueField O) (Fb i) (IsLocalRing.residue O c) with hch
    have hch0 : ch ≠ 0 := (map_ne_zero _).2 hc0
    have hchv : x.1.valuation ch = 1 := by
      refine GrdNineDGlue.val_one (hxc _) ?_ hch0
      rw [hch, ← map_inv₀]; exact hxc _
    have hrb : r ⟨b, hb⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg, hchv] at hx
      exact lt_irrefl _ hx
    obtain ⟨hbi, hrbi⟩ := res_inv r hz ⟨b, hb⟩ hrb
    have hbi' : (b : L)⁻¹ = y - algebraMap k₁ L β := by rw [hbdef, inv_inv]
    have hyW : y ∈ Wv i := by
      have := add_mem hbi hβW
      simpa [hbi'] using this
    refine ⟨hyW, ?_⟩
    have e1 : (⟨y, hyW⟩ : Wv i) = ⟨(b : L)⁻¹, hbi⟩ + ⟨_, hβW⟩ :=
      Subtype.ext (by simp [hbi'])
    have hUr : IsLocalRing.residue O ((U⁻¹ : Oˣ) : O) = (IsLocalRing.residue O c)⁻¹ := by
      rw [← hU]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.inv_mul, map_one]
    rw [e1, map_add, hrbi, hrβ, map_add, map_add, hUr, map_inv₀, ← hch]
    have hrbv : x.1.valuation (r ⟨b, hb⟩) = 1 := by
      have := Valuation.map_add_eq_of_lt_right x.1.valuation
        (x := r ⟨b, hb⟩ - ch) (y := ch) (by rwa [hchv])
      rwa [sub_add_cancel, hchv] at this
    have hid : (r ⟨b, hb⟩)⁻¹ + algebraMap (IsLocalRing.ResidueField O) (Fb i)
        (IsLocalRing.residue O ⟨β, hβ⟩) - (algebraMap (IsLocalRing.ResidueField O) (Fb i)
        (IsLocalRing.residue O ⟨β, hβ⟩) + ch⁻¹) = (ch - r ⟨b, hb⟩) * ((r ⟨b, hb⟩)⁻¹ * ch⁻¹) := by
      field_simp
      ring
    rw [hid, map_mul, map_mul, map_inv₀, map_inv₀, hrbv, hchv, inv_one, mul_one, mul_one,
      Valuation.map_sub_swap]
    exact hx
  · rw [hc0, map_zero, sub_zero] at hx
    set e := 1 + algebraMap k₁ L β * b with hedef
    have heW : e ∈ Wv i := add_mem (one_mem _) (mul_mem hβW hb)
    have e2 : (⟨e, heW⟩ : Wv i) = 1 + ⟨_, hβW⟩ * ⟨b, hb⟩ := Subtype.ext (by simp [hedef])
    have hre : r ⟨e, heW⟩ = 1 + algebraMap (IsLocalRing.ResidueField O) (Fb i)
        (IsLocalRing.residue O ⟨β, hβ⟩) * r ⟨b, hb⟩ := by
      rw [e2, map_add, map_one, map_mul, hrβ]
    have hrev : x.1.valuation (r ⟨e, heW⟩) = 1 := by
      refine val_add_one ?_
      rw [hre, add_sub_cancel_left, map_mul]
      calc x.1.valuation (algebraMap (IsLocalRing.ResidueField O) (Fb i)
            (IsLocalRing.residue O ⟨β, hβ⟩)) * x.1.valuation (r ⟨b, hb⟩)
          ≤ 1 * x.1.valuation (r ⟨b, hb⟩) :=
            mul_le_mul' ((x.1.valuation_le_one_iff _).2 (hxc _)) le_rfl
        _ = x.1.valuation (r ⟨b, hb⟩) := one_mul _
        _ < 1 := hx
    have hre0 : r ⟨e, heW⟩ ≠ 0 := by
      intro h0; rw [h0, map_zero] at hrev; exact zero_ne_one hrev
    obtain ⟨hei, hrei⟩ := res_inv r hz ⟨e, heW⟩ hre0
    have heq : e = y * b := by
      rw [hedef, hbdef]; field_simp; ring
    have hid : y⁻¹ = b * e⁻¹ := by
      rw [heq, mul_inv, ← mul_assoc, mul_comm b, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    have hyi : y⁻¹ ∈ Wv i := by rw [hid]; exact mul_mem hb hei
    refine ⟨hyi, ?_⟩
    have e3 : (⟨y⁻¹, hyi⟩ : Wv i) = ⟨b, hb⟩ * ⟨e⁻¹, hei⟩ := Subtype.ext (by simp [hid])
    rw [e3, map_mul, hrei, map_zero, map_zero, sub_zero, map_mul, map_inv₀, hrev, inv_one,
      mul_one]
    exact hx

end GrdNineDOne

open GrdNineDOne in
theorem grdNineDOne_holds : ValueConstantOnClass := by
  intro k₁ L _ _ _ O z ι Wv Fb _ _ res hD P Q hPQ y β β' hβ hβ' hyβ hyβ' hB hB'
  have fin : ∀ {β₀ : k₁} (hβ₀ : β₀ ∈ O), y ≠ algebraMap k₁ L β₀ → ∀ c : O,
      GrdAt O Wv Fb res P.1 P.2 (y - algebraMap k₁ L β₀)⁻¹ c →
      GrdAt O Wv Fb res Q.1 Q.2 (y - algebraMap k₁ L β₀)⁻¹ c → GrdOneVal O Wv Fb res P Q y := by
    intro β₀ hβ₀ hy₀ c h1 h2
    have p1 := pt hD P.1 P.2 hβ₀ hy₀ c h1
    have p2 := pt hD Q.1 Q.2 hβ₀ hy₀ c h2
    by_cases hc0 : IsLocalRing.residue O c = 0
    · exact Or.inr ⟨p1.2 hc0, p2.2 hc0⟩
    · have hu : IsUnit c := by
        by_contra hn
        exact hc0 ((IsLocalRing.residue_eq_zero_iff c).2 hn)
      obtain ⟨U, hU⟩ := hu
      exact Or.inl ⟨_, p1.1 hc0 U hU, p2.1 hc0 U hU⟩
  rcases hPQ with ⟨-, -, h⟩ | ⟨-, -, h⟩
  · obtain ⟨c, h1, h2⟩ := h _ hB
    exact fin hβ hyβ c h1 h2
  · obtain ⟨c, h1, h2⟩ := h _ hB'
    exact fin hβ' hyβ' c h1 h2

end G
end PadicSections
