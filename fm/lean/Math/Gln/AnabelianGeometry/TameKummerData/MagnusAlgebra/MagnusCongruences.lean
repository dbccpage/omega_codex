import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem padicInt_eq_zero_of_forall_pow_dvd_aux {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  have := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

theorem ncSeries_eq_inv_of_mul_eq_one_aux {x y : NoncommPadicPowerSeries p ι} (hy : y [] = 1) (h : mul x y = one) : x = inv y := by
  calc x = mul x one := (tr_mul_one x).symm
    _ = mul x (mul y (inv y)) := by rw [tr_mul_inv hy]
    _ = mul (mul x y) (inv y) := (tr_mul_assoc _ _ _).symm
    _ = inv y := by rw [h, tr_one_mul]

theorem prodL_append (l1 l2 : List (NoncommPadicPowerSeries p ι)) :
    prodL (l1 ++ l2) = mul (prodL l1) (prodL l2) := by
  induction l1 with
  | nil =>
    show prodL l2 = mul one (prodL l2)
    rw [tr_one_mul]
  | cons f l ih =>
    show mul f (prodL (l ++ l2)) = mul (mul f (prodL l)) (prodL l2)
    rw [ih, tr_mul_assoc]

theorem prodL_const (l : List (NoncommPadicPowerSeries p ι)) (h : ∀ f ∈ l, f [] = 1) : prodL l [] = 1 := by
  induction l with
  | nil => simp [prodL, one]
  | cons f l ih =>
    show mul f (prodL l) [] = 1
    rw [tr_mul_const, h f (by simp), ih (fun g hg => h g (by simp [hg])), one_mul]

def magnusCongrMod (k N : ℕ) (f g : NoncommPadicPowerSeries p ι) : Prop :=
  ∀ u : List ι, u.length ≤ N → (p : ℤ_[p]) ^ k ∣ f u - g u

theorem magnusCongrMod_mul {k N : ℕ} {f f' g g' : NoncommPadicPowerSeries p ι} (hf : magnusCongrMod k N f f')
    (hg : magnusCongrMod k N g g') : magnusCongrMod k N (mul f g) (mul f' g') := by
  intro u hu
  show (p : ℤ_[p]) ^ k ∣ (∑ i ∈ Finset.range (u.length + 1), f (u.take i) * g (u.drop i)) -
    ∑ i ∈ Finset.range (u.length + 1), f' (u.take i) * g' (u.drop i)
  rw [← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have e : f (u.take i) * g (u.drop i) - f' (u.take i) * g' (u.drop i) =
      f (u.take i) * (g (u.drop i) - g' (u.drop i)) +
        (f (u.take i) - f' (u.take i)) * g' (u.drop i) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_left (hg _ (by simp; omega)) _)
    (Dvd.dvd.mul_right (hf _ (by simp; omega)) _)

theorem magnusCongrMod_npow {k N : ℕ} {f f' : NoncommPadicPowerSeries p ι} (hf : magnusCongrMod k N f f') (n : ℕ) :
    magnusCongrMod k N (npow f n) (npow f' n) := by
  induction n with
  | zero => intro u _; simp [npow]
  | succ n ih => exact magnusCongrMod_mul ih hf

theorem magnusCongrMod_inv {k N : ℕ} {f f' : NoncommPadicPowerSeries p ι} (hf : magnusCongrMod k N f f') :
    magnusCongrMod k N (inv f) (inv f') := by
  have h1 : magnusCongrMod k N (neg (aug f)) (neg (aug f')) := by
    intro u hu
    by_cases h0 : u = []
    · simp [neg, aug, h0]
    · simp only [neg, aug, h0, if_false]
      rw [show -f u - -f' u = -(f u - f' u) by ring]
      exact (dvd_neg).2 (hf u hu)
  intro u hu
  show (p : ℤ_[p]) ^ k ∣ (∑ n ∈ Finset.range (u.length + 1), npow (neg (aug f)) n u) -
    ∑ n ∈ Finset.range (u.length + 1), npow (neg (aug f')) n u
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun n _ => magnusCongrMod_npow h1 n u hu

variable [DecidableEq ι]

theorem ncSeries_gen_apply_nil_aux (c : ι) : (gen c : NoncommPadicPowerSeries p ι) [] = 1 := by simp [gen, add, one, var]

def tsM (L : List (ι × Bool)) : NoncommPadicPowerSeries p ι :=
  prodL (L.map fun cb => if cb.2 then gen cb.1 else inv (gen cb.1))

theorem magnusWord_append (L1 L2 : List (ι × Bool)) : tsM (p := p) (L1 ++ L2) = mul (tsM L1) (tsM L2) := by
  simp only [tsM, List.map_append]
  exact prodL_append _ _

theorem magnusWord_red_step {L1 L2 : List (ι × Bool)} (h : FreeGroup.Red.Step L1 L2) :
    tsM (p := p) L1 = tsM L2 := by
  cases h with
  | @not L1 L2 x b =>
    rw [magnusWord_append, magnusWord_append]
    have e : tsM (p := p) ((x, b) :: (x, !b) :: L2) = tsM L2 := by
      cases b
      · show mul (inv (gen x)) (mul (gen x) (tsM L2)) = tsM L2
        rw [← tr_mul_assoc, tr_inv_mul (ncSeries_gen_apply_nil_aux x), tr_one_mul]
      · show mul (gen x) (mul (inv (gen x)) (tsM L2)) = tsM L2
        rw [← tr_mul_assoc, tr_mul_inv (ncSeries_gen_apply_nil_aux x), tr_one_mul]
    rw [e]

theorem magnusWord_red {L1 L2 : List (ι × Bool)} (h : FreeGroup.Red L1 L2) : tsM (p := p) L1 = tsM L2 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => rw [ih, magnusWord_red_step hs]

theorem magnus_freeGroup_mk (L : List (ι × Bool)) : magnus (p := p) (FreeGroup.mk L) = tsM L := by
  show tsM (FreeGroup.mk L).toWord = tsM L
  rw [FreeGroup.toWord_mk]
  exact (magnusWord_red FreeGroup.reduce.red).symm

theorem magnus_mul (w1 w2 : FreeGroup ι) :
    magnus (p := p) (w1 * w2) = mul (magnus w1) (magnus w2) := by
  rw [← FreeGroup.mk_toWord (x := w1), ← FreeGroup.mk_toWord (x := w2), FreeGroup.mul_mk,
    magnus_freeGroup_mk, magnus_freeGroup_mk, magnus_freeGroup_mk, magnusWord_append]

theorem magnus_one : magnus (p := p) (1 : FreeGroup ι) = one := by
  simp [magnus, FreeGroup.toWord_one, prodL]

theorem magnus_const (w : FreeGroup ι) : magnus (p := p) w [] = 1 := by
  show prodL _ [] = 1
  apply prodL_const
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨cb, -, rfl⟩ := hf
  split_ifs
  · exact ncSeries_gen_apply_nil_aux _
  · exact tr_inv_const (ncSeries_gen_apply_nil_aux _)

theorem magnus_inv (w : FreeGroup ι) : magnus (p := p) w⁻¹ = inv (magnus w) :=
  ncSeries_eq_inv_of_mul_eq_one_aux (magnus_const w) (by rw [← magnus_mul, inv_mul_cancel, magnus_one])

theorem subst_F_const {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : g [] = 1 := by
  have : g [] - 1 = 0 := padicInt_eq_zero_of_forall_pow_dvd_aux fun k => by
    obtain ⟨w, hw⟩ := hg 0 k
    have := hw [] (by simp)
    rwa [magnus_const] at this
  exact sub_eq_zero.1 this

theorem F_mem_of {g : NoncommPadicPowerSeries p ι} (h : ∀ N k : ℕ, ∃ g' ∈ F p ι, magnusCongrMod k N g g') :
    g ∈ F p ι := by
  intro N k
  obtain ⟨g', hg', hc⟩ := h N k
  obtain ⟨w, hw⟩ := hg' N k
  exact ⟨w, fun u hu => by
    have := dvd_add (hc u hu) (hw u hu)
    rwa [sub_add_sub_cancel] at this⟩

theorem F_magnus (w : FreeGroup ι) : (magnus w : NoncommPadicPowerSeries p ι) ∈ F p ι :=
  fun _ _ => ⟨w, fun u _ => by rw [sub_self]; exact dvd_zero _⟩

theorem freeProP_one_mem : (one : NoncommPadicPowerSeries p ι) ∈ F p ι := by
  rw [← magnus_one]
  exact F_magnus 1

theorem freeProP_mul_mem {g h : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) (hh : h ∈ F p ι) : mul g h ∈ F p ι := by
  apply F_mem_of
  intro N k
  obtain ⟨w1, h1⟩ := hg N k
  obtain ⟨w2, h2⟩ := hh N k
  exact ⟨magnus (w1 * w2), F_magnus _, by rw [magnus_mul]; exact magnusCongrMod_mul h1 h2⟩

theorem freeProP_inv_mem {g : NoncommPadicPowerSeries p ι} (hg : g ∈ F p ι) : inv g ∈ F p ι := by
  apply F_mem_of
  intro N k
  obtain ⟨w, hw⟩ := hg N k
  exact ⟨magnus w⁻¹, F_magnus _, by rw [magnus_inv]; exact magnusCongrMod_inv hw⟩

theorem F_prodL (l : List (NoncommPadicPowerSeries p ι)) (h : ∀ f ∈ l, f ∈ F p ι) : prodL l ∈ F p ι := by
  induction l with
  | nil => exact freeProP_one_mem
  | cons f l ih => exact freeProP_mul_mem (h f (by simp)) (ih fun g hg => h g (by simp [hg]))

end NoncommPadicPowerSeries

end

end TameKummerData
