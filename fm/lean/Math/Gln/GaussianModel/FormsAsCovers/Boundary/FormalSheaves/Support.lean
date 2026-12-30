import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.DegreeNorms
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Germs
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalSheaves.EffectiveDivisors

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests Filter Support
open FormsAsCovers.Tests.Sheaves hiding Null
variable {P : Type} {n : ℕ} {T : Sheaves P} {u v a B Z H : P → ℝ} {l m : Multiset (P → ℝ)} {S : Support P n}

def Support.Close (S : Support P n) (m l : Multiset (P → ℝ)) : Prop := ∀ u ∈ l, ∃ v ∈ m, Small S.chain (v - u)

namespace Support.Close

protected theorem rfl : S.Close l l := fun u e => ⟨u, e, by simpa using .zero⟩

theorem cons (h : S.Close m l) (s : Small S.chain (v - u)) : S.Close (v ::ₘ m) (u ::ₘ l) :=
  Multiset.forall_mem_cons.2 ⟨⟨v, by simp, s⟩, fun u e => (h u e).imp fun _ => .imp_left Multiset.mem_cons_of_mem⟩

theorem within {R} (h : S.Close m l) : S.Within a R l → S.Within a R m := by
  obtain ⟨W, s, le⟩ : ∃ W, Small S.chain W ∧ ∀ u ∈ l, ∃ v ∈ m, ∀ p, |v p - u p| ≤ |W p| := by
    induction l using Multiset.induction with
    | empty => exact ⟨0, .zero, by simp⟩
    | cons u l ih =>
      obtain ⟨⟨v, e, s⟩, h⟩ := Multiset.forall_mem_cons.1 h
      obtain ⟨W, t, le⟩ := ih h
      exact ⟨_, s.abs.add t.abs, Multiset.forall_mem_cons.2 ⟨⟨v, e, fun p => (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)⟩,
        fun u e => (le u e).imp fun _ => .imp_right fun le p => (le p).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (le_abs_self _))⟩⟩
  refine fun ⟨Z, t, k⟩ => ⟨_, t.add s.abs, fun p => ?_⟩
  rw [← add_assoc]
  exact (k p).imp (le_add_of_le_of_nonneg · (abs_nonneg _)) fun ⟨u, e, b⟩ =>
    (le u e).imp fun v => .imp_right fun le => (norm_le_norm_add_norm_sub' (v p) (u p)).trans (add_le_add b (le p))

theorem vertical (h : S.Close m l) : S.Vertical l → S.Vertical m | ⟨a, c, R, w⟩ => ⟨a, c, R, h.within w⟩

theorem null (h : S.Close m l) : S.Null l → S.Null m | ⟨a, c, w⟩ => ⟨a, c, by simpa [Within] using h.within (a := a) (R := 0) (by simpa [Within] using w)⟩

end Support.Close

variable [Divisors P]

theorem eventually_div : IsDivisor u → ∀ᶠ T in (allPlaces P).rich, u ∈ T.Div
  | ⟨H, d⟩ => Space.eventually_div (Space.Dominates.div (H := H) ⟨d.1, d.2⟩)

def AreEffectiveDivisors (l : Multiset (P → ℝ)) : Prop := ∀ u ∈ l, IsDivisor u ∧ 0 ≤ u

theorem AreEffectiveDivisors.cons (h : AreEffectiveDivisors l) (d : IsDivisor u) (p : 0 ≤ u) : AreEffectiveDivisors (u ::ₘ l) := Multiset.forall_mem_cons.2 ⟨⟨d, p⟩, h⟩

theorem isDivisor_nsmul (d : IsDivisor u) (k : ℕ) : IsDivisor (k • u) := (d.const_mul k).congr (by simp)

theorem exists_absorbing {v : ℕ → P → ℝ} (c : ∀ j, IsConvex (v j)) : ∃ K, IsConvex K ∧ ∀ j, ∃ c : ℕ, IsConvex ((c + 1 : ℝ) • K - v j) := by
  choose M b using fun j => (c j).exists_size
  choose ε p lt using fun j => exists_pos_mul_lt (pow_pos (one_half_pos (α := ℝ)) j) (M j)
  have b (j) := ((b j).const_mul (p j).le).mono ((mul_comm ..).trans_le (lt j).le)
  have c (j) := (c j).const_mul (p j).le
  have k := IsConvex.tsum c b summable_geometric_two
  refine ⟨_, k, fun j => ⟨⌈(ε j)⁻¹⌉₊, ?_⟩⟩
  have r := IsConvex.tsum (T := {i // i ∉ ({j} : Finset ℕ)}) (c ·) (b ·) (summable_geometric_two.subtype _)
  refine ((k.const_mul (c := ⌈(ε j)⁻¹⌉₊ + 1 - (ε j)⁻¹) (by linarith [Nat.le_ceil (ε j)⁻¹])).add (r.const_mul (inv_pos.2 (p j)).le)).congr fun x => ?_
  have := (p j).ne'
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← (SizeLE.summable b summable_geometric_two x).sum_add_tsum_subtype_compl {j}, Finset.sum_singleton]
  field

def sizeIn (T : Sheaves P) (H : P → ℝ) : ℕ := sInf {R | 1 ≤ R ∧ (R : ℝ) • T.H - H ∈ T.Nef}

theorem eventually_size (h : IsConvex H) : ∀ᶠ T in (allPlaces P).rich, 1 ≤ sizeIn T H ∧ (sizeIn T H : ℝ) • T.H - H ∈ T.Nef :=
  (Space.eventually_nef (Y := allPlaces P) h).mono fun T m => Nat.sInf_mem (s := {R : ℕ | 1 ≤ R ∧ (R : ℝ) • T.H - H ∈ T.Nef})
    ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually ((eventually_dom (T.mem_div m)).mono fun _ => And.right))).exists

namespace Family
variable {ι : Type*} {F : Filter ι} (A : Family S F)

theorem nef (h : IsConvex u) : ∀ᶠ i in F, u ∈ (A.T i).Nef := A.rich.eventually (Space.eventually_nef (Y := allPlaces P) h)

theorem div (d : IsDivisor u) : ∀ᶠ i in F, u ∈ (A.T i).Div := A.rich.eventually (eventually_div d)

theorem eff (d : IsDivisor u) (p : 0 ≤ u) : ∀ᶠ i in F, (A.T i).Eff u := (A.div d).mono fun _ d => ⟨d, p⟩

def sizes : Sizes F where
  set := (fun H i => sizeIn (A.T i) H) '' {H | IsConvex H}
  nonempty := ⟨_, 0, IsConvex.zero, rfl⟩
  directed r h := by
    choose H c e using h
    obtain ⟨K, k, le⟩ := exists_absorbing c
    refine ⟨_, ⟨K, k, rfl⟩, fun j => ?_⟩
    obtain ⟨c, le⟩ := le j
    refine ⟨c + 1, ((A.rich.eventually (eventually_size k)).and (A.nef le)).mono fun i ⟨a, b⟩ => e j ▸ Nat.sInf_le ⟨by nlinarith [a.1], ?_⟩⟩
    convert add_mem ((A.T i).Nef.smul_mem (show (0 : ℝ) ≤ c + 1 by positivity) a.2) b using 1
    push_cast; module

theorem cancel : Small S.chain Z → ∀ᶠ i in F, ∀ D D' l, (A.T i).Eff D' → (A.sheaf i).Dies D l → D ≤ D' + Z → (A.sheaf i).Dies D' l := by
  intro ⟨N, z, C, _, b⟩
  obtain ⟨d, g⟩ := A.generic z
  filter_upwards [g, A.eff d fun _ => legs_nonneg ..] with i g e D D' l e' k le
  replace k := (A.sheaf i).mono k (add_mem e'.1 (nsmul_mem e.1 ⌈C⌉₊)) <| le.trans <| add_le_add_right (fun p => by
    simpa using (le_of_abs_le (b p)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (legs_nonneg ..))) _
  generalize ⌈C⌉₊ = j at k
  induction j with
  | zero => simpa using k
  | succ j ih => exact ih (g _ _ ⟨add_mem e'.1 (nsmul_mem e.1 j), add_nonneg e'.2 (nsmul_nonneg e.2 j)⟩ (by rwa [add_assoc, ← succ_nsmul]))

theorem exists_min (h : AreEffectiveDivisors l) (d : IsDivisor a) (k : ∀ᶠ i in F, (A.sheaf i).Dies a 0) :
    ∃ D, IsDivisor D ∧ (∀ u ∈ a ::ₘ l, ∀ p, D p ≤ 4 ^ l.card * u p) ∧ ∀ᶠ i in F, (A.sheaf i).Dies D l := by
  induction l using Multiset.induction with
  | empty => exact ⟨a, d, by simp, k⟩
  | cons u l ih =>
    obtain ⟨⟨du, pu⟩, h⟩ := Multiset.forall_mem_cons.1 h
    obtain ⟨D, d, le, k⟩ := ih h
    have d : IsDivisor ((2 • D) ⊓ (2 • u)) := (isDivisor_nsmul d 2).min (isDivisor_nsmul du 2)
    refine ⟨_, isDivisor_nsmul d 2, fun v m p => ?_, ?_⟩
    · rw [Multiset.cons_swap, Multiset.mem_cons] at m
      simp only [two_nsmul, Pi.inf_apply, Pi.add_apply, Multiset.card_cons, pow_succ]
      obtain rfl | m := m
      · grw [min_le_right]; nlinarith [one_le_pow₀ (n := l.card) (show (1 : ℝ) ≤ 4 by simp), show 0 ≤ v p from pu p]
      · grw [min_le_left]; linarith [le v m p]
    filter_upwards [k, A.div d, A.eff du pu] with i k d e using (A.sheaf i).inf ((A.sheaf i).cons k e) ((A.sheaf i).self e ((A.sheaf i).eff k).2) d

theorem exists_eventually_dies (c : a ∈ S.cells) (k : ℕ) : ∃ C : ℕ, ∀ {l R} {N : ℕ}, AreEffectiveDivisors l → l.card ≤ k → S.Within a R l → C * ⌈R⌉₊ ≤ N →
    ∀ᶠ i in F, (A.sheaf i).Dies (N • S.band) l := by
  obtain ⟨b, W, m, d, t, lb, kill⟩ := A.cells c
  refine ⟨4 ^ k * (m + 1), fun {l R N} e card ⟨Z, s, w⟩ big => ?_⟩
  obtain ⟨D, -, le, h⟩ := A.exists_min e d kill
  filter_upwards [h, A.cancel (((s.abs.smul (m + 1)).add t.abs).smul (4 ^ k)), A.eff A.band S.band_nonneg] with i h g eff
  refine g _ _ _ (eff_nsmul eff N) h fun p => ?_
  have q := S.band_nonneg p
  have x : (R • S.band + Z) p ≤ ⌈R⌉₊ * S.band p + |Z p| := add_le_add (mul_le_mul_of_nonneg_right (Nat.le_ceil R) q) (le_abs_self _)
  have y : 0 ≤ ⌈R⌉₊ * S.band p + |Z p| := by positivity
  obtain ⟨u, mem, b⟩ : ∃ u ∈ b ::ₘ l, u p ≤ (m + 1) * (⌈R⌉₊ * S.band p + |Z p|) + |W p| := by
    obtain w | ⟨u, mem, w⟩ := w p
    · have lb : b p ≤ m * max (a p) 0 + W p := by simpa [posPart] using lb p
      exact ⟨b, by simp, by nlinarith [max_le (w.trans x) y, le_abs_self (W p), m.cast_nonneg (α := ℝ)]⟩
    · exact ⟨u, by simp [mem], by nlinarith [le_abs_self (u p), abs_nonneg (W p), m.cast_nonneg (α := ℝ)]⟩
  have big := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.2 big) q
  refine (le u mem p).trans (le_trans (b := 4 ^ k * ((m + 1) * (⌈R⌉₊ * S.band p + |Z p|) + |W p|)) (by grw [b]; gcongr; simp) ?_)
  simp at big ⊢; linarith

theorem eventually_isKilledBy (e : AreEffectiveDivisors l) : S.Vertical l → ∃ N : ℕ, ∀ᶠ i in F, (A.sheaf i).Dies (N • S.band) l
  | ⟨_, c, _, w⟩ => ⟨_, (A.exists_eventually_dies c l.card).choose_spec e le_rfl w le_rfl⟩

theorem mass_zero (e : AreEffectiveDivisors l) : S.Null l → ∀ᶠ i in F, (A.T i).mass ((A.sheaf i).obj l) = 0
  | ⟨_, c, w⟩ => ((A.exists_eventually_dies c l.card).choose_spec (R := 0) (N := 0) e le_rfl (by simpa [Within] using w) (by simp)).mono
    fun i k => (A.sheaf i).mass_zero (by simpa using k)

omit [Divisors P] in
theorem _root_.FormsAsCovers.Boundary.twist_of_cones {M} (d : u ∈ T.Div) (a : T.Eff u⁺) (b : T.Eff u⁻) (x : T.mass (T.cone u⁺ M) = 0) (y : T.mass (T.cone u⁻ M) = 0) :
    T.twist u M = M := by
  nth_rw 1 [← (T.ext_zero x).1 (T.ext_cone a M), ← T.twist_add d (neg_mem a.1), show u + -u⁺ = -u⁻ by linear_combination -posPart_sub_negPart u]
  exact (T.ext_zero y).1 (T.ext_cone b M)

theorem twist_null (e : AreEffectiveDivisors l) (v : S.Vertical l) (d : IsDivisor u) (z : S.Null (u ::ₘ l)) :
    ∀ᶠ i in F, (A.T i).twist u ((A.sheaf i).obj l) = (A.sheaf i).obj l := by
  have a : IsDivisor u⁺ := d.max .zero
  have b : IsDivisor u⁻ := d.neg.max .zero
  filter_upwards [A.div d, A.eff a le_sup_right, A.eff b le_sup_right, (A.eventually_isKilledBy e v).choose_spec,
    A.mass_zero (e.cons a le_sup_right) (isLower_null z (Under.rfl.pos u)), A.mass_zero (e.cons b le_sup_right) (isLower_null z (Under.rfl.neg u))] with i d a b k x y
  exact twist_of_cones d a b ((A.sheaf i).cone k a ▸ x) ((A.sheaf i).cone k b ▸ y)

theorem twist_small (d : IsDivisor u) (s : Small S.chain u) : ∀ᶠ i in F, ∀ M, (A.sheaf i).Has M → (A.T i).twist u M = M := by
  filter_upwards [A.div d, A.eff (u := u⁺) (d.max .zero) le_sup_right, A.eff (u := u⁻) (d.neg.max .zero) le_sup_right, A.cancel (s.abs.add s.abs)] with i d a b c
  rintro _ ⟨l, R, k, v, dv, rfl⟩
  have z {w} (e : (A.T i).Eff w) (le : w ≤ |u|) := (A.sheaf i).cone k e ▸
    (A.sheaf i).mass_zero (c _ 0 _ ⟨zero_mem _, le_rfl⟩ ((A.sheaf i).self e ((A.sheaf i).eff k).2) (by rw [two_nsmul, zero_add]; gcongr))
  rw [← (A.T i).twist_add d dv, add_comm, (A.T i).twist_add dv d,
    twist_of_cones d a b (z a (sup_le (le_abs_self u) (abs_nonneg u))) (z b (sup_le (neg_le_abs u) (abs_nonneg u)))]

theorem eventually_twistMassLeCost (c : IsConvex H) (d : IsDivisor u) : S.Dom H u → ∀ᶠ i in F, (A.sheaf i).TwistMassLeCost ((A.T i).cost (sizeIn (A.T i) H)) u := by
  intro ⟨⟨v, cv, s⟩, w, cw, t⟩
  filter_upwards [A.div d, A.nef c, A.nef cv, A.nef cw, A.rich.eventually (eventually_size c), A.twist_small (u := H + u - v) ((c.isDivisor.add d).sub cv.isDivisor) s,
    A.twist_small (u := -(H - u - w)) ((c.isDivisor.sub d).sub cw.isDivisor).neg t.neg] with i d c cv cw ⟨one, nef⟩ s t
  refine ⟨d, fun M m => ?_⟩
  have s := (s M m) ▸ (A.T i).twist_add (neg_mem d) (sub_mem (add_mem (mem_div c) d) (mem_div cv)) M
  have t := (t M m) ▸ (A.T i).twist_add (neg_mem d) (neg_mem (sub_mem (sub_mem (mem_div c) d) (mem_div cw))) M
  rw [← t]
  exact (A.T i).mass_twist (mod_cast one) (by convert add_mem nef cw using 1; abel) (by convert add_mem nef cv using 1; abel) (t.trans s.symm)

end Family
end FormsAsCovers.Boundary
