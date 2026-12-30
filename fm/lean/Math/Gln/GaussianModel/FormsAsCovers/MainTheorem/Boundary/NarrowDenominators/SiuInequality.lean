import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Defect

namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {A B D R U v w : P → ℝ}

theorem exists_denominator {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] (X : Variety K E d) {A B U} {x : X.Lim} (cen : ∀ s, Commute x s)
    (m : x ∈ X.𝒜 A) (l : B ≤ A) (h : X.vol (A + U) < X.vol (B + U) + X.vol U) : ∃ σ, IsUnit σ ∧ σ ∈ X.𝒜 U ∧ x * σ ∈ X.𝒜 (B + U) := by
  obtain ⟨ξ, ⟨i, j⟩, n⟩ : ∃ ξ ∈ X.Γ U ⊓ (X.Γ (B + U)).comap (X.act x), ξ ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun z => h.not_ge <| by
    have p (D) : 0 ≤ X.vol D := ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_le_ofReal_iff (p _), ENNReal.ofReal_add (p _) (p _), ← X.Rk_Γ, ← X.Rk_Γ, ← X.Rk_Γ,
      ← Rk.add_of_le (X.Γ_mono (show B + U ≤ A + U by gcongr)) bot_le, add_comm]
    gcongr ?_ + _
    rw [← z, Rk.self_inf, ← Rk.map_left]
    exact Rk.mono_left (map_le_Γ m _)
  obtain ⟨b, m, e, unit⟩ := X.exists_isUnit (κ := Unit) (g := fun _ => ![x, -1]) (p := ![1, 0]) (D := ![U, B + U]) (ξ := ![ξ, x • ξ])
    (by simp [cen]) (by simp) (Fin.forall_fin_two.2 ⟨i, j⟩) (by simp) (by simpa)
  exact ⟨b 0, by simpa using unit, m 0, (show b 1 = x * b 0 by simpa [add_neg_eq_zero, eq_comm (a := b 1)] using e ()) ▸ m 1⟩

namespace Over
variable {Y : X.Over} {s t : Y.Ring}

theorem cancel {x} (h : Y.all.IsChart A x) (a : IsConvex A) (c : IsConvex D) (m : ∀ i, x i * t ∈ Y.all.sec (D + A)) : t ∈ Y.all.sec D := by
  have one (b : _ → Y.Ring) (i) : Koszul.d x b {i} = x i * b ∅ := by simp [Koszul.d_apply, Koszul.sign, Subring.smul_def]
  obtain ⟨b, mb, e⟩ := koszul_of_isChart h c (c := Koszul.d x (Pi.single ∅ t)) (fun T => sum_mem fun i k => zsmul_mem (by
    by_cases z : T.erase i = ∅
    · obtain rfl : {i} = T := by simpa [z] using insert_erase k
      simpa [Subring.smul_def] using m i
    · simp [z]) _) (Koszul.d_d ..)
  obtain ⟨z, mz, unit⟩ := Y.exists_central (U := (d + 1) • A) (nsmul_mem (S := (convex P).Convex) a _)
  obtain ⟨f, -, top⟩ := koszul_of_isChart h (convex P).Convex.zero_mem (c := Pi.single univ z.1)
    (fun T => by obtain rfl | n := eq_or_ne T univ; exacts [by simpa using mz, by simp [n]])
    (funext fun T => sum_eq_zero fun i _ => by simp [(ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i T)).symm])
  have zero (i) : x i * (b ∅ - t) = 0 := by simpa [one, mul_sub, sub_eq_zero] using congrFun e {i}
  refine sub_eq_zero.1 (unit.mul_right_eq_zero.1 (?_ : _ * (b ∅ - t) = 0)) ▸ by simpa using mb ∅
  rw [show z.1 = Koszul.d x f univ by simp [top], Koszul.d_apply, sum_mul]
  exact sum_eq_zero fun i _ => by rw [smul_mul_assoc, Subring.smul_def, smul_eq_mul, ← Subring.mem_center_iff.1 (x i).2, mul_assoc, zero]; simp

variable (Y) in
def IsBroad (w : P → ℝ) (t : Y.Ring) : Prop := ∃ A B, IsConvex A ∧ IsConvex B ∧ B ≤ A + w ∧ ∀ s ∈ Y.all.sec A, s * t ∈ Y.all.sec B

theorem mul_mem_of_chart {x} (h : Y.all.IsChart A x) (a : IsConvex A) (k : ∀ i, x i * t ∈ Y.all.sec B) (c : IsConvex D) (l : R + B ≤ D + A)
    (m : s ∈ Y.all.sec R) : s * t ∈ Y.all.sec D :=
  cancel h a c fun i => by rw [← mul_assoc, ← Subring.mem_center_iff.1 (x i).2, mul_assoc]; exact Y.sec_le l (Y.all.mul m (k i))

namespace IsBroad

theorem mem : Y.IsBroad w t → IsConvex D → R + w ≤ D → s ∈ Y.all.sec R → s * t ∈ Y.all.sec D
  | ⟨_, _, a, _, l, k⟩, c, le => let ⟨_, h, m, _⟩ := Y.all.params a
    mul_mem_of_chart h a (k _ <| m ·) c fun p => by have := l p; have := le p; dsimp at *; linarith

theorem mono (l : v ≤ w) : Y.IsBroad v t → Y.IsBroad w t | ⟨A, B, a, b, k, h⟩ => ⟨A, B, a, b, by grw [k, l], h⟩

theorem of_mem (c : IsConvex D) (m : t ∈ Y.all.sec D) : Y.IsBroad D t := ⟨0, D, .zero, c, by simp, fun _ k => by simpa using Y.all.mul k m⟩

theorem mul : Y.IsBroad v s → Y.IsBroad w t → Y.IsBroad (v + w) (s * t)
  | ⟨A, B, a, b, l, h⟩, ⟨A', B', a', b', l', h'⟩ => ⟨A + A', B + B', a.add a', b.add b', by grw [l, l', add_add_add_comm], fun r m => mul_assoc r s t ▸
    mem (w := B' - A') ⟨A', B', a', b', by simp, h'⟩ (b.add b') (fun p => by dsimp; linarith)
      (mem (D := B + A') (w := B - A) ⟨A, B, a, b, by simp, h⟩ (b.add a') (fun p => by dsimp; linarith) m)⟩

end IsBroad
end Over

variable (X) in
def Effective (w : P → ℝ) : Prop := ∀ Y : X.Over, ∃ t, IsUnit t ∧ Y.IsBroad w t

namespace Effective

theorem mono (h : X.Effective v) (l : v ≤ w) : X.Effective w := fun Y => (h Y).imp fun _ => .imp_right (.mono l)

theorem add (h : X.Effective v) (k : X.Effective w) : X.Effective (v + w) := fun Y => let ⟨_, a, b⟩ := h Y; let ⟨_, x, y⟩ := k Y; ⟨_, a.mul x, b.mul y⟩

theorem of_convex (c : IsConvex D) : X.Effective D := fun Y => let ⟨_, m, u⟩ := Y.exists_central c; ⟨_, u, .of_mem c m⟩

theorem of_nonneg (p : 0 ≤ w) : X.Effective w := (of_convex .zero).mono p

theorem sum {ι : Type*} {s : Finset ι} {w : ι → P → ℝ} (h : ∀ i ∈ s, X.Effective (w i)) : X.Effective (∑ i ∈ s, w i) :=
  sum_induction _ _ (fun _ _ => add) (of_nonneg le_rfl) h

theorem pull {X' : Model P' d'} {π} (h : X.Effective w) (f : X.Hom X' π) : X'.Effective (π w) := fun Y => by
  obtain ⟨t, u, A, B, a, b, l, k⟩ := h (f.under Y)
  obtain ⟨x, chart, mem, -⟩ := (f.under Y).all.params a
  have c (n : ℕ) : IsConvex (n • π A) := nsmul_mem (S := (convex P').Convex) (f.isPull.convex a) n
  replace l : π B ≤ π A + π w := (f.isPull.monotone l).trans_eq (f.isPull.linear.map_add ..)
  refine ⟨(f.same Y).ring t, u.map _, _, d • π A + π B, c (d + 1), (c d).add (f.isPull.convex b), by grw [l, succ_nsmul, add_assoc], fun s m => ?_⟩
  obtain ⟨r, mr, rfl⟩ := (f.same Y).exists_sum chart (D := 0) .zero (s := s) (by rwa [zero_add])
  rw [sum_mul]
  refine sum_mem fun i _ => ?_
  rw [← Subring.mem_center_iff.1 ((f.same Y).central (x i)), mul_assoc, ← map_mul]
  exact Y.all.mul (zero_add (d • π A) ▸ mr i) ((f.same Y).mem_sec (k _ (mem i)))

theorem of_vol (a : IsConvex A) (b : IsConvex B) (u : IsConvex U) (h : X.vol (A ⊔ B + U) < X.vol (B + U) + X.vol U) :
    X.Effective ((d + 1) • U - (A - B)⁺) := fun Y => by
  have c : IsConvex (A ⊔ B) := a.max b
  obtain ⟨x, chart, -⟩ := Y.all.params c
  have one (i) : ∃ t, IsUnit t ∧ t ∈ Y.all.sec U ∧ x i * t ∈ Y.all.sec (B + U) := by
    obtain ⟨(L : ∀ k, Val (X.E k) → ℝ), y, l, params, rfl⟩ := chart
    obtain ⟨⟨Q, q⟩, N, n⟩ := And.intro (X.exists_near b) (X.exists_near u)
    have both : X.Near (A ⊔ B) (L ⊔ Q) := by simpa using Near.sup l q
    have (k : ℕ) : ∃ σ : (Y.variety k).Lim, IsUnit σ ∧ σ ∈ (Y.variety k).𝒜 (N k) ∧ ((Y.variety k).vol (L k ⊔ Q k + N k) < (Y.variety k).vol (Q k + N k) + (Y.variety k).vol (N k) →
        (y k i).1 * σ ∈ (Y.variety k).𝒜 (Q k + N k)) := by
      by_cases lt : (Y.variety k).vol (L k ⊔ Q k + N k) < (Y.variety k).vol (Q k + N k) + (Y.variety k).vol (N k)
      · exact (exists_denominator (Y.variety k) (fun s => (Subring.mem_center_iff.1 (y k i).2 s).symm) ((Y.variety k).𝒜_mono le_sup_left ((params k).mem i))
          le_sup_right lt).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
      obtain ⟨s, ⟨φ, m⟩, e⟩ := n.2 k
      exact ⟨(Y.variety k).unit φ, AddChar.val_isUnit .., (Y.variety k).unit_mem fun G => e ▸ le_sup' G m, (absurd · lt)⟩
    choose t unit mem late using this
    refine ⟨t, Pi.isUnit_iff.2 unit, (Tests.Tower.mem_sec (T := Y.tower) n).2 (.of_mem mem), (Tests.Tower.mem_sec (T := Y.tower) (q.add n)).2 fun _ R _ =>
      tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(Y.tower.tendsto (both.add n)).eventually_lt ((Y.tower.tendsto (q.add n)).add (Y.tower.tendsto n)) h] with k lt
    exact (Rk.eq_zero (map_le_Γ (late k lt) _)).symm
  have all (I : Finset _) : ∃ t, IsUnit t ∧ t ∈ Y.all.sec (#I • U) ∧ ∀ i ∈ I, x i * t ∈ Y.all.sec (B + #I • U) := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨1, isUnit_one, Y.all.one (by simp), by simp⟩
    | cons i I _ ih =>
      obtain ⟨⟨s, p, q, r⟩, t, p', q', r'⟩ := And.intro ih (one i)
      rw [card_cons, succ_nsmul, ← add_assoc]
      refine ⟨_, p.mul p', Y.all.mul q q', (forall_mem_cons ..).2 ⟨?_, fun j m => mul_assoc _ s t ▸ Y.all.mul (r j m) q'⟩⟩
      rw [← mul_assoc, ← Subring.mem_center_iff.1 (x i).2, mul_assoc, add_comm B, add_assoc]
      exact Y.all.mul q r'
  obtain ⟨t, unit, -, k⟩ := all univ
  have e : IsConvex (B + (d + 1) • U) := b.add (nsmul_mem (S := (convex P).Convex) u _)
  exact ⟨t, unit, _, _, c, e, fun p => by simp [posPart_def]; grind, fun s => Over.mul_mem_of_chart chart c (k · (mem_univ _)) e (by simp [add_comm])⟩

end Effective
end FormsAsCovers.Summit.Model
