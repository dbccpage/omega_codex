import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Period
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {j k c c' : ℕ} {x y t : BdRPlus p} {r r' : ℝ} {F : Subfield (Qp p)} {a b : Qp p} {N : Subgroup (Γ p)}
attribute [local irreducible] Bd
open P (toPadicComplex₂)
open P.DeRhamPeriods₂ (mem_of_eq)

variable (t F) in
def HasTruncatedCoefficient : ℕ → BdRPlus p → Qp p → Prop
  | 0, x, a => a ∈ F ∧ thD p x = toPadicComplex₂ a
  | j + 1, x, a => ∃ b ∈ F, ∃ y, x = fD p b + t * y ∧ HasTruncatedCoefficient j y a

theorem co_poly {α : ℕ → Qp p} (h : ∀ i, α i ∈ F) : HasTruncatedCoefficient t F j (∑ i ∈ .range (j + 1), fD p (α i) * t ^ i) (α j) := by
  induction j generalizing α with
  | zero => exact ⟨h 0, by simp [theta_fD_eq_toCp]⟩
  | succ j ih =>
    exact ⟨_, h 0, _, by rw [Finset.sum_range_succ', add_comm]; simp [Finset.mul_sum, pow_succ', mul_left_comm], ih fun i => h (i + 1)⟩

theorem co_zero : HasTruncatedCoefficient t F j 0 0 := by simpa using co_poly fun _ => F.zero_mem

theorem co_pow : ∀ {j}, HasTruncatedCoefficient t F j (t ^ j) 1
  | 0 => ⟨F.one_mem, by simp⟩
  | _ + 1 => ⟨0, F.zero_mem, _, by simp [pow_succ'], co_pow⟩

namespace HasTruncatedCoefficient

theorem add : ∀ {j x y}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F j y b → HasTruncatedCoefficient t F j (x + y) (a + b)
  | 0, _, _, h, k => ⟨add_mem h.1 k.1, by rw [map_add, map_add, h.2, k.2]⟩
  | _ + 1, _, _, ⟨_, m, _, e, h⟩, ⟨_, n, _, f, k⟩ => ⟨_, add_mem m n, _, by rw [e, f, map_add]; ring, add h k⟩

theorem smul (hb : b ∈ F) : ∀ {j x}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F j (fD p b * x) (b * a)
  | 0, _, h => ⟨mul_mem hb h.1, by rw [map_mul, map_mul, h.2, theta_fD_eq_toCp]⟩
  | _ + 1, _, ⟨_, m, _, e, h⟩ => ⟨_, mul_mem hb m, _, by rw [e, map_mul]; ring, smul hb h⟩

theorem sub (h : HasTruncatedCoefficient t F j x a) (k : HasTruncatedCoefficient t F j y b) : HasTruncatedCoefficient t F j (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (neg_mem F.one_mem))

theorem sum {ι : Type} {x : ι → BdRPlus p} {a : ι → Qp p} (s : Finset ι) (h : ∀ i, HasTruncatedCoefficient t F j (x i) (a i)) : HasTruncatedCoefficient t F j (∑ i ∈ s, x i) (∑ i ∈ s, a i) :=
  Finset.sum_hom_rel co_zero fun i _ _ => (h i).add

theorem gal (T : IsFontaineElement t) (g : Γ p) {F' : Subfield (Qp p)} (le : ∀ a ∈ F, g a ∈ F') (he : (epsL g).1 ∈ F') :
    ∀ {j x}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F' j (σDp g x) ((epsL g).1 ^ j * g a)
  | 0, _, h => by rw [pow_zero, one_mul]; exact ⟨le _ h.1, by rw [thetaBdR_galois, h.2, P.galois_toCp_comm]⟩
  | _ + 1, _, ⟨_, m, _, e, h⟩ => by
    rw [pow_succ', mul_assoc]
    exact ⟨_, le _ m, _, by rw [e, map_add, map_mul, T.σ, galois_algClosureToBdRPlus]; ring, (gal T g le he h).smul he⟩

theorem unique (T : IsFontaineElement t) : ∀ {j x}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F j x b → a = b
  | 0, _, h, k => toPadicComplex₂.injective (h.2.symm.trans k.2)
  | _ + 1, _, ⟨u, _, _, e, h⟩, ⟨v, _, _, f, k⟩ => by
    rw [e] at f
    obtain rfl : u = v := toPadicComplex₂.injective (by simpa only [map_add, map_mul, T.th, zero_mul, add_zero, theta_fD_eq_toCp] using congrArg (thD p) f)
    exact unique T h (mul_left_cancel₀ T.ne (add_left_cancel f) ▸ k)

theorem head (T : IsFontaineElement t) : ∀ {j}, HasTruncatedCoefficient t F j x a → ∃ b ∈ F, thD p x = toPadicComplex₂ b
  | 0, h => ⟨a, h⟩
  | _ + 1, ⟨_, m, _, e, _⟩ => ⟨_, m, by simp [e, T.th, theta_fD_eq_toCp]⟩

end HasTruncatedCoefficient

def BoundedWithLeadingTerm (j c : ℕ) (r : ℝ) (x : BdRPlus p) : Prop := x ∈ Bd (j + 1) c ∧ ‖thD p x‖ ≤ r

variable (T : IsFontaineElement t)
include T

theorem descend_step (le : N ≤ kerEps p) (j c : ℕ) (r0 : 0 < r) (l : r < r') : ∃ c', ∀ u, (∀ g ∈ N, BoundedWithLeadingTerm j c r (σDp g u - u)) →
    ∃ w, BoundedWithLeadingTerm j c' r' w ∧ ∃ a ∈ FixedSubfield N, ∃ y, u - w = fD p a + t * y ∧ ∀ g ∈ N, σDp g y - y ∈ Bd j c' := by
  obtain ⟨c', lift⟩ := bd_lift (p := p) (j + 1) r'
  obtain ⟨d, hd⟩ := T.bd j
  refine ⟨d + (c + c'), fun u h => ?_⟩
  obtain ⟨a, ha, near⟩ := exists_near_fixed le r0 l (u := thD p u) fun g hg => by simpa only [map_sub, thetaBdR_galois] using (h g hg).2
  obtain ⟨w, hw, e⟩ := lift _ near
  obtain ⟨y, hy⟩ := T.assoc.symm.dvd.trans ((thetaBdR_eq_zero_iff_xi_dvd (u - w - fD p a)).1 (by simp [e, theta_fD_eq_toCp]))
  refine ⟨w, ⟨bd_mono hw, e ▸ near⟩, a, ha, y, by linear_combination hy, fun g hg => hd.2 ?_⟩
  have := congrArg (σDp g) hy
  simp only [map_sub, map_mul, galois_algClosureToBdRPlus, ha g hg, T.σ, cyclotomicCharacter_val_eq_algebraMap, show chi g = 1 from le hg, map_one] at this
  exact mem_of_eq (sub_mem (bd_mono (h g hg).1) (bd_mono (sub_mem (bd_σ g hw) hw))) (by linear_combination hy - this)

theorem descend {r r' : ℝ} (le : N ≤ kerEps p) (j c : ℕ) (r0 : 0 < r) (l : r < r') :
    ∃ c', ∀ u, (∀ g ∈ N, BoundedWithLeadingTerm j c r (σDp g u - u)) → ∃ w a, BoundedWithLeadingTerm j c' r' w ∧ HasTruncatedCoefficient t (FixedSubfield N) j (u - w) a := by
  obtain ⟨c', step⟩ := descend_step T le j c r0 l
  match j with
  | 0 =>
    refine ⟨c', fun u h => ?_⟩
    obtain ⟨w, hw, a, ha, y, e, -⟩ := step u h
    exact ⟨w, a, hw, ha, by simp [e, T.th, theta_fD_eq_toCp]⟩
  | j + 1 =>
    obtain ⟨c'', ih⟩ := descend le j c' (p_pos (p := p) c') (lt_add_one _)
    obtain ⟨d, hd⟩ := T.bd (j + 1)
    refine ⟨c' + (d + c''), fun u h => ?_⟩
    obtain ⟨w, hw, a, ha, y, e, h⟩ := step u h
    obtain ⟨v, b, hv, co⟩ := ih y fun g hg => ⟨h g hg, bd_norm (h g hg)⟩
    exact ⟨w + t * v, b, ⟨add_mem (bd_mono hw.1) (bd_mono (hd.1 hv.1)), by simpa [T.th] using hw.2⟩, a, ha, _, by linear_combination e, co⟩

set_option maxHeartbeats 800000 in
theorem exists_lifts (ξ : Qp p) (j : ℕ) (r0 : 0 < r) (l : r < r') : ∃ c S, Small j r' S ∧ ∀ b ∈ FixedSubfield (kerEps p ⊓ stab ξ), ‖b‖ ≤ r →
    ∃ x ∈ Bd (j + 1) c, thD p x = toPadicComplex₂ b ∧ ∃ a ∈ S, HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j x a := by
  obtain ⟨v, hv, v1, v2⟩ := exists_between_norm (p := p) r0 l
  obtain ⟨ρ, ρ1, ρ2⟩ := exists_between v1
  obtain ⟨w, hw, w1, w2⟩ := exists_between_norm (p := p) r0 ρ1
  have w0 := r0.trans w1
  obtain ⟨Q, _, _, s, e, B, fr⟩ := exists_frame (kerEps p) ξ ((one_lt_div w0).2 (w2.trans_lt ρ2))
  obtain ⟨c, hc⟩ := (eventually_all.2 fun l => bd_ev (j + 1) (fD p (e l * v))).exists
  have sm := (Small.iUnion fun l => small_roots (j := j) ((norm_mul_le_of_le (B.le l) v2).trans_eq (one_mul _))).span (r0.trans l).le
  generalize hS : Submodule.span ℤ_[p] (M := Qp p) _ = S at sm
  refine ⟨c, S, sm, fun b hb le => ?_⟩
  let L : Submodule ℤ_[p] (Qp p) :=
    { carrier := {b | ∃ x ∈ Bd (j + 1) c, thD p x = toPadicComplex₂ b ∧ ∃ a ∈ S, HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j x a}
      zero_mem' := ⟨0, zero_mem _, by simp, 0, zero_mem _, co_zero⟩
      add_mem' := fun ⟨_, a, e, _, m, h⟩ ⟨_, b, f, _, n, k⟩ => ⟨_, add_mem a b, by rw [map_add, map_add, e, f], _, add_mem m n, h.add k⟩
      smul_mem' := by
        rintro u b ⟨x, a, e, y, m, h⟩
        refine ⟨fD p (algebraMap _ _ u) * x, ?_, ?_, _, S.smul_mem u m, ?_⟩
        · rw [algClosureToBdRPlus_padicInt, mul_comm]; exact bd_mul (c' := 0) a (aD_mem_bounded _)
        · rw [Algebra.smul_def, map_mul, map_mul, e, theta_fD_eq_toCp]
        · rw [Algebra.smul_def]; exact h.smul (F := FixedSubfield _) fun g _ => galois_apply_algebraMap_padicInt g u }
  obtain ⟨u, hu, rfl⟩ := fr w hw (norm_pos_iff.1 w0) b hb (le.trans w1.le)
  refine L.sum_mem fun l _ => ?_
  rw [← mul_div_cancel₀ (u l) (norm_pos_iff.1 (r0.trans v1)), ← mul_assoc]
  refine (Submodule.span_le (p := L.comap (.mulLeft ℤ_[p] (e l * v)))).2 ?_ (mem_span_roots (div_mem (hu l).1 hv) (by
    rw [norm_div]; exact div_le_one_of_le₀ ((hu l).2.trans_eq (div_mul_cancel₀ _ w0.ne')) (norm_nonneg _)))
  rintro ζ ⟨n, hζ⟩
  obtain ⟨a, ha, bd⟩ := T.root hζ
  show e l * v * ζ ∈ L
  refine ⟨fD p (e l * v) * (fD p ζ * ex (fD p) t (j + 1) a), bd_mul (c' := 0) (hc l) (bd j), by simp only [RingHom.map_mul, th_ex T.th, theta_fD_eq_toCp, mul_one], _, hS.le (Submodule.subset_span (Set.mem_iUnion.2 ⟨l, ζ, a, ha, rfl⟩)), ?_⟩
  have inc {x} (h : x ∈ FixedSubfield (kerEps p)) : x ∈ FixedSubfield (kerEps p ⊓ stab ξ) := fun g m => h g m.1
  simpa only [ex, Finset.mul_sum, map_mul, mul_assoc] using co_poly (t := t) (j := j) fun i => mul_mem (mul_mem (B.fix l) (inc hv))
    (mul_mem (inc (root_mem hζ)) (div_mem (pow_mem (SubfieldClass.ratCast_mem _ a) i) (natCast_mem _ i !)))

theorem small_coeff {r r' : ℝ} (ξ : Qp p) (j c : ℕ) (r0 : 0 < r) (l : r < r') : Small j r' {a | ∃ y, BoundedWithLeadingTerm j c r y ∧ HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j y a} := by
  obtain ⟨c', S, sm, lift⟩ := exists_lifts T ξ j r0 l
  have step {y a} (h : BoundedWithLeadingTerm j c r y) (co : HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j y a) :
      ∃ x ∈ Bd (j + 1) (c + c'), thD p x = 0 ∧ ∃ b ∈ S, HasTruncatedCoefficient t (FixedSubfield (kerEps p ⊓ stab ξ)) j x (a - b) := by
    obtain ⟨b, hb, e⟩ := co.head T
    obtain ⟨x, hx, f, b, hb, k⟩ := lift b hb (by rw [← P.norm_toCp_eq, ← e]; exact h.2)
    exact ⟨y - x, sub_mem (bd_mono h.1) (bd_mono hx), by rw [map_sub, e, f, sub_self], b, hb, co.sub k⟩
  match j with
  | 0 =>
    refine sm.mono fun a ⟨y, h, co⟩ => ?_
    obtain ⟨x, -, z, b, hb, -, e⟩ := step h co
    exact mem_of_eq hb (sub_eq_zero.1 ((map_eq_zero _).1 (e.symm.trans z)))
  | j + 1 =>
    obtain ⟨d, hd⟩ := T.bd (j + 1)
    have ih := (small_coeff ξ j (d + (c + c')) (p_pos (p := p) (d + (c + c'))) (lt_add_one _)).succ (r0.trans l)
    refine ((sm.union ih).span (r0.trans l).le).mono fun a ⟨y, h, co⟩ => ?_
    obtain ⟨_, hx, z, b, hb, v, -, x, rfl, co⟩ := step h co
    obtain rfl : v = 0 := by simpa [T.th, theta_fD_eq_toCp] using z
    rw [map_zero, zero_add] at hx
    rw [← add_sub_cancel b a]
    exact Submodule.add_mem _ (Submodule.subset_span (.inl hb)) (Submodule.subset_span (.inr ⟨x, ⟨hd.2 hx, bd_norm (hd.2 hx)⟩, co⟩))

end ArtinSoluble.C.Deep
