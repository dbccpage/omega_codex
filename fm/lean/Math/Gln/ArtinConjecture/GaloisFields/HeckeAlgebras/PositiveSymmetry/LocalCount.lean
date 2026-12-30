import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GelfandTrick
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PositiveMonoidSymmetry
open ArtinGaloisProofs.DoubleCosetLeftReps

variable {H : Type} [Group H]

structure Setup (H : Type) [Group H] where
  J : Subgroup H
  L0 : Subgroup H
  N0 : Subgroup H
  NK : Subgroup H
  LK : Subgroup H
  hN0 : N0 ≤ J
  hL0 : L0 ≤ J
  baseSubgroup_le : N0 ≤ NK
  L0_le_LK : L0 ≤ LK
  hnorm : ∀ m ∈ LK, ∀ n ∈ NK, m * n * m⁻¹ ∈ NK
  L0_normalizes_N0 : ∀ m ∈ L0, ∀ n ∈ N0, m * n * m⁻¹ ∈ N0
  hM4 : ∀ n ∈ NK, ∀ m ∈ LK, n * m ∈ J → n ∈ N0 ∧ m ∈ L0

def Pos (S : Setup H) (l : H) : Prop := l ∈ S.LK ∧ (∀ n ∈ S.N0, l * n * l⁻¹ ∈ S.N0) ∧
  ∀ j ∈ S.J, ∃ n ∈ S.N0, ∃ m ∈ S.L0, (n * m * l)⁻¹ * (j * l) ∈ S.J

lemma doubleCoset_mono_subgroup {K K' : Subgroup H} (h : K ≤ K') {a y : H} (hy : InDoubleCoset₂ K a y) : InDoubleCoset₂ K' a y := by
  obtain ⟨u, hu, u', hu', rfl⟩ := hy
  exact ⟨u, h hu, u', h hu', rfl⟩

lemma doubleCoset_mul_left_iff₂ {K : Subgroup H} {a y k : H} (hk : k ∈ K) : InDoubleCoset₂ K a (k * y) ↔ InDoubleCoset₂ K a y := by
  constructor
  · intro h
    have := inDoubleCoset_mul_left (K.inv_mem hk) h
    rwa [inv_mul_cancel_left] at this
  · exact inDoubleCoset_mul_left hk

lemma doubleCoset_mul_right_iff₂ {K : Subgroup H} {a y k : H} (hk : k ∈ K) : InDoubleCoset₂ K a (y * k) ↔ InDoubleCoset₂ K a y := by
  constructor
  · intro h
    have := inDoubleCoset_mul_right (K.inv_mem hk) h
    rwa [mul_inv_cancel_right] at this
  · exact inDoubleCoset_mul_right hk

lemma cnt_R {K : Subgroup H} {b : H} {R S' : Finset H} (hS : IsDoubleCosetLeftReps K b S') (z : H) :
    ((R ×ˢ S').filter fun p => (p.1 * p.2)⁻¹ * z ∈ K).card = cnt K R b z := by
  rw [← card_fiber hS z]
  congr 1
  exact Finset.filter_congr fun p _ => (QuotientGroup.eq (s := K)).symm

def rho (K : Subgroup H) (y : H) : H := (QuotientGroup.mk y : H ⧸ K).out

lemma rho_mem (K : Subgroup H) (y : H) : (rho K y)⁻¹ * y ∈ K :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

lemma rho_eq {K : Subgroup H} {a b : H} (h : a⁻¹ * b ∈ K) : rho K a = rho K b := by
  unfold rho; rw [QuotientGroup.eq.2 h]

lemma rho_eq' {K : Subgroup H} {a b : H} (h : rho K a = rho K b) : a⁻¹ * b ∈ K := by
  have h1 := rho_mem K a
  have h2 := rho_mem K b
  rw [h] at h1
  have := K.mul_mem (K.inv_mem h1) h2
  rwa [show ((rho K b)⁻¹ * a)⁻¹ * ((rho K b)⁻¹ * b) = a⁻¹ * b by group] at this

lemma rho_idem (K : Subgroup H) (y : H) : rho K (rho K y) = rho K y := rho_eq (rho_mem K y)

variable (S : Setup H)

lemma mem_LK_of_DC {l y : H} (hl : l ∈ S.LK) (h : InDoubleCoset₂ S.L0 l y) : y ∈ S.LK := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  exact S.LK.mul_mem (S.LK.mul_mem (S.L0_le_LK hu) hl) (S.L0_le_LK hu')

lemma levi_conj_mem_unipotent₂ {y n : H} (hy : y ∈ S.LK) (hn : n ∈ S.NK) : y⁻¹ * n * y ∈ S.NK := by
  have := S.hnorm _ (S.LK.inv_mem hy) _ hn
  rwa [inv_inv] at this

lemma pos_y {l y : H} (hl : Pos S l) (h : InDoubleCoset₂ S.L0 l y) : ∀ n ∈ S.N0, y * n * y⁻¹ ∈ S.N0 := by
  obtain ⟨u, hu, u', hu', rfl⟩ := h
  intro n hn
  have h3 := S.L0_normalizes_N0 u hu _ (hl.2.1 _ (S.L0_normalizes_N0 u' hu' n hn))
  have e : u * l * u' * n * (u * l * u')⁻¹ = u * (l * (u' * n * u'⁻¹) * l⁻¹) * u⁻¹ := by group
  rw [e]; exact h3

lemma S1 {l x : H} (hl : Pos S l) (hx : InDoubleCoset₂ S.J l x) :
    ∃ n ∈ S.N0, ∃ y, InDoubleCoset₂ S.L0 l y ∧ (n * y)⁻¹ * x ∈ S.J := by
  obtain ⟨j1, hj1, j2, hj2, rfl⟩ := hx
  obtain ⟨n, hn, m, hm, hk⟩ := hl.2.2 j1 hj1
  refine ⟨n, hn, m * l, ⟨m, hm, 1, S.L0.one_mem, by rw [mul_one]⟩, ?_⟩
  have e : (n * (m * l))⁻¹ * (j1 * l * j2) = (n * m * l)⁻¹ * (j1 * l) * j2 := by group
  rw [e]; exact S.J.mul_mem hk hj2

lemma S2 {l n m : H} (hl : Pos S l) (hn : n ∈ S.NK) (hm : m ∈ S.LK) (h : InDoubleCoset₂ S.J l (n * m)) :
    n ∈ S.N0 ∧ InDoubleCoset₂ S.L0 l m := by
  obtain ⟨j1, hj1, j2, hj2, e⟩ := h
  obtain ⟨n1, hn1, m1, hm1, hk⟩ := hl.2.2 j1 hj1
  have hy1 : m1 * l ∈ S.LK := S.LK.mul_mem (S.L0_le_LK hm1) hl.1
  have ha : (m1 * l)⁻¹ * (n1⁻¹ * n) * (m1 * l) ∈ S.NK :=
    levi_conj_mem_unipotent₂ S hy1 (S.NK.mul_mem (S.NK.inv_mem (S.baseSubgroup_le hn1)) hn)
  have hb : (m1 * l)⁻¹ * m ∈ S.LK := S.LK.mul_mem (S.LK.inv_mem hy1) hm
  have hJ : (m1 * l)⁻¹ * (n1⁻¹ * n) * (m1 * l) * ((m1 * l)⁻¹ * m) ∈ S.J := by
    have e2 : (n1 * m1 * l)⁻¹ * (j1 * l) * j2 = (n1 * m1 * l)⁻¹ * (n * m) := by rw [e]; group
    have e3 : (m1 * l)⁻¹ * (n1⁻¹ * n) * (m1 * l) * ((m1 * l)⁻¹ * m) = (n1 * m1 * l)⁻¹ * (n * m) := by group
    rw [e3, ← e2]; exact S.J.mul_mem hk hj2
  obtain ⟨ha0, hb0⟩ := S.hM4 _ ha _ hb hJ
  refine ⟨?_, ⟨m1, hm1, _, hb0, by group⟩⟩
  have hc := pos_y S hl ⟨m1, hm1, 1, S.L0.one_mem, by rw [mul_one]⟩ _ ha0
  have e4 : n = n1 * ((m1 * l) * ((m1 * l)⁻¹ * (n1⁻¹ * n) * (m1 * l)) * (m1 * l)⁻¹) := by group
  rw [e4]; exact S.N0.mul_mem hn1 hc

lemma loc_zero {l l' x h : H} (hl : Pos S l) (hl' : Pos S l') (hx : InDoubleCoset₂ S.J l x) (h1 : InDoubleCoset₂ S.J l' (x⁻¹ * h)) :
    ∃ n0 ∈ S.N0, ∃ h0 ∈ S.LK, ∃ j0 ∈ S.J, h = n0 * h0 * j0 := by
  obtain ⟨n, hn, y, hy, hj⟩ := S1 S hl hx
  obtain ⟨n2, hn2, y2, hy2, hj2⟩ := S1 S hl' (inDoubleCoset_mul_left hj h1)
  refine ⟨n * (y * n2 * y⁻¹), S.N0.mul_mem hn (pos_y S hl hy n2 hn2), y * y2,
    S.LK.mul_mem (mem_LK_of_DC S hl.1 hy) (mem_LK_of_DC S hl'.1 hy2), _, hj2, ?_⟩
  group


theorem loc_count {l l' : H} (hl : Pos S l) (hl' : Pos S l') {Rl : Finset H} (hR : IsDoubleCosetLeftReps S.J l Rl)
    {n0 h0 j0 : H} (hn0 : n0 ∈ S.N0) (hh0 : h0 ∈ S.LK) (hj0 : j0 ∈ S.J) :
    ∃ Ll : Finset H, IsDoubleCosetLeftReps S.L0 l Ll ∧ cnt S.J Rl l' (n0 * h0 * j0) = cnt S.L0 Ll l' h0 := by
  have hS1 : ∀ x, x ∈ Rl → ∃ n, n ∈ S.N0 ∧ ∃ y, InDoubleCoset₂ S.L0 l y ∧ (n * y)⁻¹ * x ∈ S.J := fun x hx => by
    obtain ⟨n, hn, y, hy, hj⟩ := S1 S hl (hR.1 x hx); exact ⟨n, hn, y, hy, hj⟩
  choose! nf hnf yf hyf hjf using hS1
  have key : ∀ x ∈ Rl, InDoubleCoset₂ S.J l' (x⁻¹ * (n0 * h0 * j0)) ↔
      ((yf x)⁻¹ * ((nf x)⁻¹ * n0) * yf x ∈ S.N0 ∧ InDoubleCoset₂ S.L0 l' ((yf x)⁻¹ * h0)) := by
    intro x hx
    have hyK := mem_LK_of_DC S hl.1 (hyf x hx)
    have e : x⁻¹ * (n0 * h0 * j0) = ((nf x * yf x)⁻¹ * x)⁻¹ *
        ((yf x)⁻¹ * ((nf x)⁻¹ * n0) * yf x * ((yf x)⁻¹ * h0)) * j0 := by group
    rw [e, doubleCoset_mul_right_iff₂ hj0, doubleCoset_mul_left_iff₂ (S.J.inv_mem (hjf x hx))]
    constructor
    · intro h
      exact S2 S hl' (levi_conj_mem_unipotent₂ S hyK (S.NK.mul_mem (S.NK.inv_mem (S.baseSubgroup_le (hnf x hx))) (S.baseSubgroup_le hn0)))
        (S.LK.mul_mem (S.LK.inv_mem hyK) hh0) h
    · rintro ⟨h1, h2⟩
      exact inDoubleCoset_mul_left (S.hN0 h1) (doubleCoset_mono_subgroup S.hL0 h2)
  have lev : ∀ x ∈ Rl, ∀ n' ∈ S.N0, ∀ z ∈ S.LK, x⁻¹ * (n' * z) ∈ S.J → (yf x)⁻¹ * z ∈ S.L0 := by
    intro x hx n' hn' z hz hJ
    have hyK := mem_LK_of_DC S hl.1 (hyf x hx)
    have e : (yf x)⁻¹ * ((nf x)⁻¹ * n') * yf x * ((yf x)⁻¹ * z) = ((nf x * yf x)⁻¹ * x) * (x⁻¹ * (n' * z)) := by
      group
    have := S.J.mul_mem (hjf x hx) hJ
    rw [← e] at this
    exact (S.hM4 _ (levi_conj_mem_unipotent₂ S hyK (S.NK.mul_mem (S.NK.inv_mem (S.baseSubgroup_le (hnf x hx))) (S.baseSubgroup_le hn'))) _
      (S.LK.mul_mem (S.LK.inv_mem hyK) hz) this).2
  have memL : ∀ b ∈ (Rl.image yf).image (rho S.L0), InDoubleCoset₂ S.L0 l b ∧ rho S.L0 b = b := by
    intro b hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨?_, rho_idem _ _⟩
    have e : rho S.L0 (yf x) = yf x * ((rho S.L0 (yf x))⁻¹ * yf x)⁻¹ := by group
    rw [e]; exact inDoubleCoset_mul_right (S.L0.inv_mem (rho_mem _ _)) (hyf x hx)
  have inL : ∀ x ∈ Rl, rho S.L0 (yf x) ∈ (Rl.image yf).image (rho S.L0) := fun x hx =>
    Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
  have hLr : IsDoubleCosetLeftReps S.L0 l ((Rl.image yf).image (rho S.L0)) := by
    refine ⟨fun b hb => (memL b hb).1, fun y' hy' => ?_⟩
    obtain ⟨x, hx, hxJ⟩ := IsDoubleCosetLeftReps.ex hR (doubleCoset_mono_subgroup S.hL0 hy')
    have hy0 : (yf x)⁻¹ * y' ∈ S.L0 :=
      lev x hx 1 S.N0.one_mem y' (mem_LK_of_DC S hl.1 hy') (by rwa [one_mul])
    refine ⟨rho S.L0 (yf x), ⟨inL x hx, ?_⟩, ?_⟩
    · have e : (rho S.L0 (yf x))⁻¹ * y' = ((rho S.L0 (yf x))⁻¹ * yf x) * ((yf x)⁻¹ * y') := by group
      rw [e]; exact S.L0.mul_mem (rho_mem _ _) hy0
    · rintro b ⟨hb, hb'⟩
      have h1 : (rho S.L0 (yf x))⁻¹ * y' ∈ S.L0 := by
        have e : (rho S.L0 (yf x))⁻¹ * y' = ((rho S.L0 (yf x))⁻¹ * yf x) * ((yf x)⁻¹ * y') := by group
        rw [e]; exact S.L0.mul_mem (rho_mem _ _) hy0
      have h2 : b⁻¹ * rho S.L0 (yf x) ∈ S.L0 := by
        have := S.L0.mul_mem hb' (S.L0.inv_mem h1)
        rwa [show b⁻¹ * y' * ((rho S.L0 (yf x))⁻¹ * y')⁻¹ = b⁻¹ * rho S.L0 (yf x) by group] at this
      rw [← (memL b hb).2, rho_eq h2, rho_idem]
  refine ⟨_, hLr, ?_⟩
  unfold cnt
  refine Finset.card_bij (fun x _ => rho S.L0 (yf x)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨inL x hx.1, ?_⟩
    have e : (rho S.L0 (yf x))⁻¹ * h0 = ((rho S.L0 (yf x))⁻¹ * yf x) * ((yf x)⁻¹ * h0) := by group
    rw [e]; exact inDoubleCoset_mul_left (rho_mem _ _) ((key x hx.1).1 hx.2).2
  · intro x1 hx1 x2 hx2 he
    rw [Finset.mem_filter] at hx1 hx2
    have hy := rho_eq' he
    have a1 := ((key x1 hx1.1).1 hx1.2).1
    have a2 := ((key x2 hx2.1).1 hx2.2).1
    refine IsDoubleCosetLeftReps.uniq hR hx2.1 hx1.1 ?_
    have e : x1⁻¹ * x2 = ((nf x1 * yf x1)⁻¹ * x1)⁻¹ * (((yf x1)⁻¹ * ((nf x1)⁻¹ * n0) * yf x1) * ((yf x1)⁻¹ * yf x2) *
        ((yf x2)⁻¹ * ((nf x2)⁻¹ * n0) * yf x2)⁻¹) * ((nf x2 * yf x2)⁻¹ * x2) := by group
    rw [e]
    exact S.J.mul_mem (S.J.mul_mem (S.J.inv_mem (hjf x1 hx1.1))
      (S.J.mul_mem (S.J.mul_mem (S.hN0 a1) (S.hL0 hy)) (S.J.inv_mem (S.hN0 a2)))) (hjf x2 hx2.1)
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hbL, hbr⟩ := memL b hb.1
    have hbJ : InDoubleCoset₂ S.J l (n0 * b) := inDoubleCoset_mul_left (S.hN0 hn0) (doubleCoset_mono_subgroup S.hL0 hbL)
    obtain ⟨x, hx, hxJ⟩ := IsDoubleCosetLeftReps.ex hR hbJ
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hx, ?_⟩
      have e : x⁻¹ * (n0 * h0 * j0) = x⁻¹ * (n0 * b) * (b⁻¹ * h0) * j0 := by group
      rw [e]; exact inDoubleCoset_mul_right hj0 (inDoubleCoset_mul_left hxJ (doubleCoset_mono_subgroup S.hL0 hb.2))
    · have h1 := lev x hx n0 hn0 b (mem_LK_of_DC S hl.1 hbL) hxJ
      show rho S.L0 (yf x) = b
      rw [rho_eq h1, hbr]

theorem loc_sym {l l' : H} (hl : Pos S l) (hl' : Pos S l')
    (hLev : ∀ (Ll Ll' : Finset H) (h0 : H), h0 ∈ S.LK → IsDoubleCosetLeftReps S.L0 l Ll → IsDoubleCosetLeftReps S.L0 l' Ll' →
      ((Ll ×ˢ Ll').filter fun q => (q.1 * q.2)⁻¹ * h0 ∈ S.L0).card =
        ((Ll' ×ˢ Ll).filter fun q => (q.1 * q.2)⁻¹ * h0 ∈ S.L0).card)
    {Rl Rl' : Finset H} (hR : IsDoubleCosetLeftReps S.J l Rl) (hR' : IsDoubleCosetLeftReps S.J l' Rl') (h : H) :
    cnt S.J Rl l' h = cnt S.J Rl' l h := by
  by_cases hex : ∃ n0 ∈ S.N0, ∃ h0 ∈ S.LK, ∃ j0 ∈ S.J, h = n0 * h0 * j0
  · obtain ⟨n0, hn0, h0, hh0, j0, hj0, rfl⟩ := hex
    obtain ⟨Ll, hLl, e1⟩ := loc_count S hl hl' hR hn0 hh0 hj0
    obtain ⟨Ll', hLl', e2⟩ := loc_count S hl' hl hR' hn0 hh0 hj0
    rw [e1, e2, ← cnt_R (R := Ll) hLl' h0, ← cnt_R (R := Ll') hLl h0]
    exact hLev Ll Ll' h0 hh0 hLl hLl'
  · have z : ∀ {a b : H} {R : Finset H}, Pos S a → Pos S b → IsDoubleCosetLeftReps S.J a R → cnt S.J R b h = 0 := by
      intro a b R ha hb hR0
      unfold cnt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx hd
      exact hex (loc_zero S ha hb (hR0.1 x hx) hd)
    rw [z hl hl' hR, z hl' hl hR']

end ArtinGaloisProofs.PositiveMonoidSymmetry
