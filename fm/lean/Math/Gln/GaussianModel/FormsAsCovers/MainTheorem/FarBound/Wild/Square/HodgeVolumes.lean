import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SkodaMonomials

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Robustness.Bridge (span₀)
open Toric (seg)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' e : ℕ} {X : Model P d} {X' : Model P' d'}

namespace Loom

variable (S : Loom X) {𝒞 : Set (P → ℝ)} {A B : P → ℝ}

theorem rank_le (convex : ∀ E ∈ 𝒞, IsConvex (B + E)) (h : X.Effective (B - A)) : S.rank 𝒞 A ≤ S.rank 𝒞 B := by
  obtain ⟨t, unit, broad⟩ := h X.self
  have copy (γ : 𝔖) {D s} (m : s ∈ X.self.secs D) : γ • s ∈ X.self.secs D := by simpa using Over.IsCleared.copy_mem γ (y := 0) (Submodule.mem_sup_left m)
  refine (congrArg (Rk · ⊥) (Submodule.span_eq_iSup_of_singleton_spans _)).trans_le (gauge_biSup_le _ fun L sub fin => ?_)
  have := fin.to_subtype
  choose E s m u i eq using fun v : L => mem_iUnion.1 (sub v.2)
  obtain ⟨T, count, lies⟩ := exists_lies s
  obtain ⟨γ, off⟩ := exists_copy_off (X.self.fn t) count
  obtain ⟨τ, inv : τ * γ • X.self.fn t = 1⟩ := ((unit.map X.self.fn).map (MulSemiringAction.toRingHom 𝔖 _ γ)).exists_left_inv
  refine le_trans (Rk.mono_left (iSup₂_le fun v j => span_le.2 (singleton_subset_iff.2 ?_))) (gauge_smul_le Rk (S.x τ) _)
  obtain ⟨a, k, same⟩ := copy γ⁻¹ (m ⟨v, j⟩)
  refine ⟨_, subset_span (mem_iUnion_of_mem (E ⟨v, j⟩) ⟨_, copy γ ⟨_, broad.mem (convex _ (E _).2) (le_of_eq (by abel)) k, rfl⟩, _, i ⟨v, j⟩, rfl⟩), .trans ?_ (eq ⟨v, j⟩)⟩
  change S.x τ • S.x (γ • X.self.fn (a * t)) • u ⟨v, j⟩ = _
  rw [smul_smul, ← map_mul, map_mul X.self.fn, show X.self.fn a = _ from same, smul_mul', smul_inv_smul, (commute_of_lies (lies.apply _) off).eq, ← mul_assoc, inv, one_mul]

theorem rank_zero : S.rank {0} A = Rk (span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (S.lat A)) ⊥ := by simp [rank]

theorem le_rank (m : 0 ∈ 𝒞) : Rk (span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (S.lat A)) ⊥ ≤ S.rank 𝒞 A :=
  Rk.mono_left (Submodule.span_mono (subset_iUnion_of_subset ⟨0, m⟩ (by simp)))

end Loom

namespace Half

variable {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π) {A B A' B' : P' → ℝ} {t : ℝ}

local notation "𝚽" => UltraPower X'.F tripleUltrafilter

def Below (A B : P' → ℝ) : Prop := ∀ t > (0 : ℝ), ∃ E ∈ h.cone, X'.Effective (t • B + E - t • A)

def Nears (S : ℕ → Loom X') (e : ℕ) (Q : P' → ℝ) (μ : ℝ) : Prop := ∀ t > (0 : ℝ), (∀ r > μ * t ^ e, ∀ᶠ k in atTop, (S k).rank h.cone (t • Q) ≤ .ofReal r) ∧
  ∀ r < μ * t ^ e, ∀ᶠ k in atTop, .ofReal r ≤ Rk (span 𝚽ᵐᵒᵖ ((S k).lat (t • Q))) ⊥

variable {h}

theorem Below.of_le (l : A ≤ B) : h.Below A B := fun _ p => ⟨0, zero_mem _, .of_nonneg (by simpa using smul_le_smul_of_nonneg_left l p.le)⟩

theorem Below.smul (k : h.Below A B) (p : 0 < t) : h.Below (t • A) (t • B) := fun s z => by simpa only [mul_smul] using k _ (mul_pos z p)

theorem Below.add (k : h.Below A B) (l : h.Below A' B') : h.Below (A + A') (B + B') := fun t p =>
  let ⟨⟨_, a, b⟩, _, c, e⟩ := And.intro (k t p) (l t p); ⟨_, add_mem a c, (b.add e).mono (le_of_eq (by module))⟩

theorem Below.trans (k : h.Below A B) (l : h.Below B B') : h.Below A B' := fun t p => (k.add l t p).imp fun _ => .imp_right (·.mono (le_of_eq (by module)))

theorem Below.rank_le (k : h.Below A B) (cv : IsConvex B) (S : Loom X') : S.rank h.cone A ≤ S.rank h.cone B :=
  let ⟨E, m, k⟩ := k 1 one_pos
  (S.rank_le (fun _ i => Divisors.add_mem (Divisors.add_mem cv (h.convex m)) (h.convex i)) (by simpa using k)).trans
    (Rk.mono_left (Submodule.span_mono (iUnion_subset fun F => subset_iUnion_of_subset ⟨E + F, h.cone.add_mem m F.2⟩ (by rw [add_assoc]))))

structure Flows.Fits (f : h.Flows) (Q : P → ℝ) : Prop where
  big : ∃ K : ℝ, X.IsBig (Q + K • h.B.Z)
  out : ∃ (n : ℕ) (s : Finset (X.E n)), Q = span₀ (fun ψ p => X.val n p ψ) s ∧ ∀ ψ ∈ span ℚ (s : Set (X.E n)),
    X'.self.embed (h.change.hom ((X.chart n).x ψ)) ∈ X'.self.secs (π (X.val n · ψ)) ∧ ∀ t > 0, f.hom t (h.change.hom ((X.chart n).x ψ)) = h.change.hom ((X.chart n).x (t • ψ))

theorem Tends.nears {S Q C μ c} (k : h.Tends S e Q C μ) (cv : IsConvex Q) (c0 : (0 : ℝ) < c) {u} (cu : IsConvex u) (le : u + C ≤ c • Q) : h.Nears S e (π Q) μ := by
  refine fun t p => ⟨map_smul π t Q ▸ (k t p).1, fun r lt => ?_⟩
  obtain ⟨s, l : s < t, z, lt⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Iio t) ((eventually_gt_nhds p).and
    ((((continuous_pow e).const_mul μ).tendsto t).eventually_const_lt lt)))).exists
  have δ0 := div_pos (sub_pos.2 l) c0
  refine ((k s z).2 r lt _ δ0).mono fun k low => low.trans ?_
  rw [← Loom.rank_zero, ← Loom.rank_zero]
  refine Loom.rank_le _ (by simpa using! Divisors.smul_mem p.le (h.pull cv)) ((Effective.of_convex (h.pull (Divisors.smul_mem δ0.le cu))).mono ?_)
  rw [← map_smul, ← map_sub]
  exact h.mono ((smul_le_smul_of_nonneg_left (le_sub_iff_add_le.2 le) δ0.le).trans_eq (by match_scalars <;> field_simp))

namespace Flows

variable (f : h.Flows) (dim : e + h.B.e = d) (e0 : e ≠ 0)
include dim e0

theorem exists_nears {ι : Type} [Fintype ι] {Q : ι → P → ℝ} (fits : ∀ j, f.Fits (Q j)) (o : ι) :
    ∃ (S : ℕ → Loom X') (μ : ι → ℝ), (∀ k, h.IsFreeOverOtherHalf (S k)) ∧ μ o = 1 ∧ ∀ j, h.Nears S e (π (Q j)) (μ j) := by
  obtain ⟨Z, rich⟩ := exists_nearlyContainsRichSystem h.grows
  choose n s eq common using (fits · |>.out)
  choose K big using (fits · |>.big)
  have this {n} (s : Finset (X.E n)) : ∃ Δ, IsPolytope Δ ∧ 0 ≤ Δ ∧ Δ ≤ ∑ ψ : s, seg ψ.1 ∧ (∀ ψ ∈ s, seg ψ ≤ Δ) ∧ span₀ (fun ψ p => X.val n p ψ) s = Δ ∘ X.val n := by
    rw [s.sum_coe_sort]
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, .zero, le_rfl, le_rfl, by simp, rfl⟩
    | cons ψ s no ih =>
      obtain ⟨Δ, q, z, le, ge, eq⟩ := ih
      exact ⟨Toric.lin ψ ⊔ Δ, by fun_prop, le_sup_of_le_right z, (Finset.sum_cons no).ge.trans' (sup_le (le_add_of_le_of_nonneg (fun _ => le_max_left ..) (z.trans le))
        (le_add_of_nonneg_of_le (Toric.seg_nonneg ψ) le)), (Finset.forall_mem_cons ..).2 ⟨sup_le_sup_left z _, fun φ m => le_sup_of_le_right (ge φ m)⟩,
        (Finset.fold_cons no).trans (congrArg _ eq)⟩
  choose Δ q z le ge same using fun j => this (s j)
  obtain rfl : Q = _ := funext fun j => (eq j).trans (same j)
  choose m m0 A U fin cU lim k using fun j => f.exists_tends rich dim (q j) (z j) (le j) (big j) (by simpa using common j)
  have all (J : Finset ι) : ∃ V, IsConvex V ∧ Tendsto (fun i => ⋃ j ∈ J, A j i) iteratedPairUltrafilter ((moved X X' h.change).systems V) := by
    induction J using Finset.cons_induction with
    | empty => exact ⟨_, cU o, systems_span (lim o) (by simp)⟩
    | cons j J _ ih =>
      obtain ⟨V, c, t⟩ := ih
      exact ⟨_, Divisors.sup_mem (cU j) c, by simpa using systems_union ((lim j).mono_right (systems_mono le_sup_left)) (t.mono_right (systems_mono le_sup_right))⟩
  obtain ⟨⟨V, cV, all⟩, p⟩ := And.intro (all .univ) (m0 o)
  let κ (k : ℕ) : ℕ+ := ⟨⌈m o * (k + 1) ^ e⌉₊, by positivity⟩
  refine ⟨_, (m · / m o), fun k => f.weaves (scale Z (κ k)) (t := k + 1) (by positivity) all cV, div_self p.ne', fun j => (k j cV all
    (fun i => subset_iUnion₂_of_subset j (by simp) le_rfl) (fun i => Finite.biUnion (Finset.finite_toSet _) fun j _ => fin j i) (div_pos (m0 j) p) ?_).nears (c := (s j).card + 1)
      (X.isConvex (q j)) (by positivity) (X.isConvex (Q := Toric.lin (∑ ψ : s j, ψ.1)) (by fun_prop)) fun x => ?_⟩
  · rw [inv_div, ← one_mul (m o / _)]
    exact ((tendsto_nat_ceil_div_atTop.comp (((tendsto_pow_atTop e0).comp (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)).const_mul_atTop p)).mul_const
      _).congr fun k => by dsimp [κ]; field_simp
  change X.val _ x _ + cube X _ x ≤ _ * Δ j (X.val _ x)
  rw [map_sum, cube, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (Δ j (X.val _ x)) fun (ψ : s j) _ => le_of_eq_of_le (by simp [seg, add_max, max_comm]) (ge j ψ ψ.2 _)).trans ?_
  simpa [add_mul] using z j _

theorem exists_looms {Q : ℕ → P → ℝ} (convex : ∀ j, IsConvex (Q j)) (fits : ∀ᶠ j in atTop, f.Fits (Q j))
    (close : ∀ a > (1 : ℝ), ∀ᶠ j in atTop, ∀ m, h.Below (π (Q m)) (a • π (Q j))) : ∃ S : ℕ → Loom X', (∀ k, h.IsFreeOverOtherHalf (S k)) ∧ ∀ t > (0 : ℚ), ∀ r : ℝ,
      (t ^ e < r → ∀ᶠ k in atTop, ∀ m, (S k).rank h.cone ((t : ℝ) • π (Q m)) ≤ .ofReal r) ∧
      (r < t ^ e → ∃ j, ∀ᶠ k in atTop, .ofReal r ≤ Rk (span 𝚽ᵐᵒᵖ ((S k).lat ((t : ℝ) • π (Q j)))) ⊥) := by
  have late (a : Ioi (1 : ℚ)) := fits.and (close a.1 (mod_cast a.2))
  choose j fit le using (late · |>.exists)
  obtain ⟨S₀, -, w, -⟩ := f.exists_nears dim e0 (fun _ : Unit => fits.exists.choose_spec) ()
  have : Nonempty {S // h.IsFreeOverOtherHalf S} := ⟨_, w 0⟩
  obtain ⟨S, k⟩ := Robustness.Bridge.exists_diagonal (W := fun _ => {S // h.IsFreeOverOtherHalf S}) (tendsto_id (x := atTop)) (Q := fun (x : Ioi (1 : ℚ) × Ioi (0 : ℚ) × ℚ) _ S =>
      ((x.2.1 * x.1 : ℝ) ^ e < x.2.2 → ∀ m, S.1.rank h.cone ((x.2.1 : ℝ) • π (Q m)) ≤ .ofReal x.2.2) ∧
      (x.2.2 < (x.2.1 / x.1 : ℝ) ^ e → .ofReal x.2.2 ≤ Rk (span 𝚽ᵐᵒᵖ (S.1.lat ((x.2.1 : ℝ) • π (Q (j x.1))))) ⊥)) fun s => by
    obtain ⟨J, top, all⟩ := (fits.and (s.eventually_all.2 fun x _ => late x.1)).exists
    obtain ⟨S, μ, w, one, k⟩ := f.exists_nears dim e0 (Q := fun x : Option s => Q (x.elim J (j ·.1.1))) (Option.rec top (fit ·.1.1)) none
    refine .of_forall fun _ => (Eventually.exists (f := atTop) (s.eventually_all.2 ?_)).imp' (fun i => ⟨S i, w i⟩) fun _ => id
    rintro ⟨a, t, r⟩ mem
    have ⟨a0, t0⟩ : (0 : ℝ) < a.1 ∧ (0 : ℝ) < t.1 := ⟨mod_cast one_pos.trans a.2, mod_cast t.2⟩
    have cv {c : ℝ} (p : 0 < c) (i) := Divisors.smul_mem p.le (Divisors.smul_mem a0.le (h.pull (convex i)))
    refine (eventually_imp_distrib_left.2 fun lt => ((k none _ (mul_pos t0 a0)).1 r (by rwa [one, one_mul])).mono fun i up m =>
      ((((all _ mem).2 m).smul t0).rank_le (cv t0 _) _).trans (smul_smul (t.1 : ℝ) (a.1 : ℝ) (π (Q J)) ▸ up)).and (eventually_imp_distrib_left.2 fun lt =>
      (k (some ⟨_, mem⟩) _ t0).2 r (lt.trans_le (not_lt.1 fun no => ?_)))
    obtain ⟨x, l, u⟩ := exists_between (max_lt no (pow_pos (div_pos t0 a0) e))
    obtain ⟨y, less, u⟩ := exists_between u
    rw [max_lt_iff] at l
    obtain ⟨i, low, up⟩ := (((k none _ (div_pos t0 a0)).2 y (by rwa [one, one_mul])).and ((k (some ⟨_, mem⟩) _ t0).1 x l.1)).exists
    have := ((le a J).smul (div_pos t0 a0)).rank_le (cv (div_pos t0 a0) _) (S i)
    rw [smul_smul, div_mul_cancel₀ _ a0.ne'] at this
    exact less.not_ge ((ENNReal.ofReal_le_ofReal_iff l.2.le).1 (low.trans (((S i).le_rank h.cone.zero_mem).trans (this.trans up))))
  have near {p : ℝ → Prop} (h : ∀ᶠ a in 𝓝 1, p a) : ∃ a : Ioi (1 : ℚ), p a.1 :=
    let ⟨a, m, k⟩ := (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (s := Ioi 1) ((Rat.continuous_coe_real.tendsto' 1 1 Rat.cast_one).eventually h))).exists; ⟨⟨a, m⟩, k⟩
  refine ⟨(S ·), (S · |>.2), fun t p r => ⟨fun lt => ?_, fun lt => ?_⟩⟩ <;> obtain ⟨s, l, u⟩ := exists_rat_btwn lt
  · obtain ⟨a, l⟩ := near (((by fun_prop : Continuous fun a : ℝ => (t * a) ^ e).tendsto 1).eventually_lt_const (u := (s : ℝ)) (by simpa using l))
    exact (k (a, ⟨t, p⟩, s)).mono fun _ k m => (k.1 l m).trans (ENNReal.ofReal_le_ofReal u.le)
  obtain ⟨a, u⟩ := near ((((tendsto_const_nhds (x := (t : ℝ))).div tendsto_id one_ne_zero).pow e).eventually_const_lt (u := (s : ℝ)) (by simpa using u))
  exact ⟨j a, (k (a, ⟨t, p⟩, s)).mono fun _ k => (ENNReal.ofReal_le_ofReal l.le).trans (k.2 u)⟩

end Flows

end Half

end FormsAsCovers.Summit.Far.Halves
