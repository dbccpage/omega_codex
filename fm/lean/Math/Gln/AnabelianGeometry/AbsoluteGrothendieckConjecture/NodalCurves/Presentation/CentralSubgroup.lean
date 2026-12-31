import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.AdditiveFunctions

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P]

theorem ps_center [Finite P] [Nontrivial P] (hp : IsPGroup p P) :
    ∃ g : P, g ∈ Subgroup.center P ∧ orderOf g = p := by
  have h1 := hp.center_nontrivial
  obtain ⟨m, hm, hc⟩ := (hp.to_subgroup (Subgroup.center P)).nontrivial_iff_card.1 h1
  have : Fintype (Subgroup.center P) := Fintype.ofFinite _
  have hd : p ∣ Fintype.card (Subgroup.center P) := by
    rw [← Nat.card_eq_fintype_card, hc]; exact dvd_pow_self p hm.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hd
  exact ⟨z, z.2, by rw [Subgroup.orderOf_coe]; exact hz⟩

def ps_ι (g : P) (a : ZMod p) : P := g ^ a.val

variable {g : P}

theorem ps_ι_add (hg : orderOf g = p) (a b : ZMod p) : ps_ι g (a + b) = ps_ι g a * ps_ι g b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold ps_ι
  have h := pow_mod_orderOf g (a.val + b.val)
  rw [hg] at h
  rw [ZMod.val_add, h, pow_add]

theorem ps_ι_zero : ps_ι g (0 : ZMod p) = 1 := by
  unfold ps_ι; rw [ZMod.val_zero, pow_zero]

theorem ps_ι_neg (hg : orderOf g = p) (a : ZMod p) : ps_ι g (-a) = (ps_ι g a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← ps_ι_add hg, neg_add_cancel, ps_ι_zero])

theorem ps_ι_inj (hg : orderOf g = p) {a b : ZMod p} (h : ps_ι g a = ps_ι g b) : a = b := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold ps_ι at h
  rw [pow_eq_pow_iff_modEq, hg] at h
  apply ZMod.val_injective
  have := h
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt (ZMod.val_lt a), Nat.mod_eq_of_lt (ZMod.val_lt b)] at this

theorem ps_ι_center (hc : g ∈ Subgroup.center P) (a : ZMod p) : ps_ι g a ∈ Subgroup.center P :=
  Subgroup.pow_mem _ hc _

theorem ps_ι_surj (hg : orderOf g = p) {w : P} (hw : w ∈ Subgroup.zpowers g) :
    ∃ a : ZMod p, ps_ι g a = w := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hfo : IsOfFinOrder g := by
    rw [← orderOf_pos_iff, hg]; exact (Fact.out : p.Prime).pos
  obtain ⟨m, rfl⟩ := hfo.mem_powers_iff_mem_zpowers.2 hw
  refine ⟨(m : ZMod p), ?_⟩
  unfold ps_ι
  have h := pow_mod_orderOf g m
  rw [hg] at h
  rw [ZMod.val_natCast, h]

open Classical in
def ps_κ (g : P) (w : P) : ZMod p := if h : ∃ a : ZMod p, ps_ι g a = w then h.choose else 0

theorem ps_κ_ι (hg : orderOf g = p) (a : ZMod p) : ps_κ g (ps_ι g a) = a := by
  have h : ∃ b : ZMod p, ps_ι g b = ps_ι g a := ⟨a, rfl⟩
  unfold ps_κ
  rw [dif_pos h]
  exact ps_ι_inj hg h.choose_spec

theorem ps_ι_κ (hg : orderOf g = p) {w : P} (hw : w ∈ Subgroup.zpowers g) : ps_ι g (ps_κ (p := p) g w) = w := by
  obtain ⟨a, rfl⟩ := ps_ι_surj hg hw
  rw [ps_κ_ι hg]

theorem ps_κ_mul (hg : orderOf g = p) {w w' : P} (hw : w ∈ Subgroup.zpowers g)
    (hw' : w' ∈ Subgroup.zpowers g) : ps_κ (p := p) g (w * w') = ps_κ g w + ps_κ g w' := by
  obtain ⟨a, rfl⟩ := ps_ι_surj hg hw
  obtain ⟨b, rfl⟩ := ps_ι_surj hg hw'
  rw [← ps_ι_add hg, ps_κ_ι hg, ps_κ_ι hg, ps_κ_ι hg]

theorem ps_zpow_normal (hc : g ∈ Subgroup.center P) : (Subgroup.zpowers g).Normal := by
  refine ⟨fun w hw h => ?_⟩
  have hwc : w ∈ Subgroup.center P := Subgroup.zpowers_le.2 hc hw
  rw [Subgroup.mem_center_iff.1 hwc h, mul_inv_cancel_right]
  exact hw

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
