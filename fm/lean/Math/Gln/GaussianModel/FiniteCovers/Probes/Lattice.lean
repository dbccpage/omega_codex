import Gln.GaussianModel.FiniteCovers.Probes.Basic

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Lin.Sub Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {w : ℕ} {β : Z → ℝ} {s : Nat.Primes →₀ ℝ}
  {X Y : L.Sub Unit} {y : P.c.Point} {t x : ℝ}

theorem lub_mem_of_closed {ι : Type*} {P : L.Sub Unit → Prop} (bot : P ⊥) (sup : ∀ {X Y}, P X → P Y → P (X ⊔ Y)) (c : IsClosed {X | P X})
    {Y : ι → L.Sub Unit} (h : ∀ i, P (Y i)) : P (lub Y) :=
  c.mem_of_tendsto (tendsto_lub Y) (.of_forall fun _ => Finset.sup_induction (p := P) bot (fun _ a _ b => sup a b) fun i _ => h i)

namespace Plane
variable (P)

def primeSum (s : Nat.Primes →₀ ℝ) : L.Place → ℝ := s.sum fun p a => a • P.c.ord p

theorem primeSum_eq (p : 0 ≤ s) : P.primeSum s = ∑ q ∈ s.support, P.prime q (s q) :=
  Finset.sum_congr rfl fun q _ => by rw [prime, max_eq_left (a := s q) (b := 0) (p q)]

theorem regular_sum_prime (S : Finset Nat.Primes) (s : Nat.Primes → ℝ) : P.c.Regular (∑ q ∈ S, P.prime q (s q)) :=
  Finset.sum_induction _ P.c.Regular (fun _ _ => P.c.C.regularLaws.add) P.c.C.regularLaws.zero fun _ _ => P.regular_prime ..

theorem regular_primeSum (p : 0 ≤ s) : P.c.Regular (P.primeSum s) := P.primeSum_eq p ▸ P.regular_sum_prime ..

theorem integral_primeSum (p : 0 ≤ s) : ∫ v, P.primeSum s v = s.degree := by
  simp only [P.primeSum_eq p, Finset.sum_apply]
  rw [integral_finsetSum _ fun _ _ => (P.regular_prime ..).integrable]
  exact Finset.sum_congr rfl fun q _ => (P.integral_prime ..).trans (max_eq_left (p q))

theorem van_primeSum (p : 0 ≤ s) : P.van w (P.primeSum s) = s.support.inf fun q => P.mult w q (s q) := by
  rw [P.primeSum_eq p]
  induction s.support using Finset.cons_induction with
  | empty => simp
  | cons p t n ih =>
    rw [Finset.sum_cons, Finset.inf_cons, P.van_add w (P.regular_prime ..) (P.regular_sum_prime ..)
      (.sum fun q m => P.coprime_prime (by rintro rfl; exact n m) _ _), ih]; rfl

theorem le_van_primeSum (p : 0 ≤ s) : X ≤ P.van w (P.primeSum s) ↔ ∀ q, X ≤ P.mult w q (s q) := by
  rw [P.van_primeSum p, Finset.le_inf_iff]
  exact forall_congr' fun q => by by_cases e : s q = 0 <;> simp [e, P.mult_of_nonpos w q le_rfl]

@[simp] theorem primeSum_zero : P.primeSum 0 = 0 := rfl

theorem van_single (q) (p : 0 ≤ x) : P.van w (P.primeSum (.single q x)) = P.mult w q x := by simp [primeSum, mult, prime, p]

theorem monotone_Γ (w) : Monotone (P.Γ w) := fun X Y l => by rw [← inf_eq_left, Γ, Γ, ← Factor.Γ_inf, inf_eq_left.2 l]

end Plane

namespace Marking
variable (M : Marking P)

theorem width_pos (m : mass M.ψ < w) : 0 < w := by exact_mod_cast (mass_nonneg M.profile.profile).trans_lt m

theorem free_zero (m : mass M.ψ < w) : M.Free w 0 := ⟨indicator_empty' M.ψ ▸ M.profile.onOpen isOpen_empty, fun _ => rfl, by simpa⟩

variable {M} in
theorem Free.mass_lt (f : M.Free w β) : mass M.ψ < w := by linarith [f.width, mass_nonneg f.profile.profile]

variable {M} in
theorem Free.fibred (f : M.Free w β) : Fibred (P.K w) β w P.IsSubspaceOfW := P.fibred f.profile (by linarith [f.width, mass_nonneg M.profile.profile])

variable {M} in
theorem Free.mono (f : M.Free w β) {φ} (o : IsOpenProfile φ) (l : φ ≤ β) : M.Free w φ :=
  ⟨o, fun {z} m => ((l z).trans_eq (f.eq_zero m)).antisymm (o.nonneg z),
    (add_le_add_right (integral_mono o.profile.integrable f.profile.profile.integrable l) _).trans_lt f.width⟩

variable {M} in
theorem Free.restrict (f : M.Free w β) {U : Set Z} (o : IsOpen U) : M.Free w (U.indicator β) :=
  f.mono (f.profile.onOpen o) (indicator_le_self' fun z _ => f.profile.nonneg z)

theorem poly_eq (m : mass M.ψ < w) : M.poly w = inter fun X : M.values => P.K w (M.cell X) ⊔ X := by
  rw [poly, (P.fibred M.profile m).cellwise_eq M.stepwise, glue]
  ext x; simp only [mem_finsetInf, Lin.Sub.mem_inter, Subtype.forall]
  refine forall₂_congr fun X _ => ?_
  by_cases e : X = ⊤ <;> simp [cell, e, sup_comm]

theorem sum_cell {F : L.Sub Unit → ℝ} (e : F ⊤ = 0) : ∑ X : M.values, mass (M.cell X) * F X = ∫ z, M.ψ z * F (M.N z) := by
  rw [(M.stepwise.isPartition M.ψ).integral_eq M.profile.profile.integrable (c := F) fun _ _ _ m _ => congrArg F (eq_of_mem_cellOf m),
    Finset.sum_coe_sort M.values fun X => mass (M.cell X) * F X]
  exact Finset.sum_congr rfl fun X _ => by by_cases n : X = ⊤ <;> simp [cell, n, e]

structure Good (y : P.c.Point) : Prop extends P.Generic y where
  dom (X : M.values) : y.Dom X.1

theorem eventually_good : ∀ᶠ y in P.c.generic, M.Good y :=
  (P.eventually_generic.and (eventually_all.2 fun X : M.values =>
    let ⟨z, e⟩ := M.stepwise.finite.mem_toFinset.1 X.2; P.c.eventually_dom (X := X.1) (e ▸ M.rat z))).mono fun _ h => ⟨h.1, h.2⟩

theorem V_eq_top (l : t ≤ -mass M.ψ) : M.V w t = ⊤ := top_unique ((le_reg _ t).trans' (by simp [l]))

theorem V_eq_bot (p : 0 < t) : M.V w t = ⊥ :=
  bot_unique ((reg_le _ (half_lt_self p)).trans (by rw [ite_eq_right (by linarith [mass_nonneg M.profile.profile]), ite_eq_left (half_pos p)]))

theorem multiples_le_span (p : 0 ≤ s) (l : w - x ≤ s.degree) : M.multiples w s ≤ M.span w x := by
  rw [span]; exact le_lub (fun s : {s : Nat.Primes →₀ ℝ // 0 ≤ s ∧ w - x ≤ s.sum fun _ a => a} => M.multiples w s.1) ⟨s, p, l⟩

namespace Good
variable {M} (g : M.Good y)
include g

abbrev lat := M.lat g.toGeneric

theorem avg_eq : M.avg y = g.lat.flag := dite_eq_left g.toGeneric

theorem integral_J (X) : ∫ v, g.lat.J X v = mass (M.cell X) := g.integral (M.profile_cell _).profile

theorem lawSupportedIn_avg_Icc_neg_mass : (M.avg y).LawSupportedIn (Icc (-mass M.ψ) 0) := by
  refine g.avg_eq ▸ g.lat.lawSupportedIn_flag_Icc_neg_size.mono (Icc_subset_Icc_left (neg_le_neg ?_))
  simp only [Plane.Lat.size, g.integral_J]
  rw [Finset.sum_coe_sort M.values fun X => mass (M.cell X), ← (M.stepwise.isPartition M.ψ).sum_mass M.profile.profile.integrable]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [cell]; split_ifs
  · rw [indicator_empty', mass_zero]; exact mass_nonneg (M.profile.onOpen (isOpen_cellOf ..)).profile
  · rfl

theorem rat (t) : P.Rat (M.avg y t) := g.avg_eq ▸ g.lat.rat_flag t

theorem inW (t) : P.IsSubspaceOfW (M.avg y t) := g.avg_eq ▸ g.lat.on_flag g.lat.off t

theorem deg_top : g.lat.deg ⊤ = M.mean := by
  rw [g.lat.deg_top, Marking.mean, ← M.sum_cell (F := (rk · - 1)) (by simp), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun X _ => by rw [g.integral_J, show rk (g.lat.N X) = _ from y.emb.rk_eq (g.dom X)]; ring

theorem mean : (M.avg y).mean = M.mean := by rw [g.avg_eq, g.lat.isShadow.mean, g.deg_top]

theorem dom_van (p : 0 ≤ s) : y.Dom (P.van w (P.primeSum s)) := P.van_primeSum p ▸ Class.finsetInf _ fun _ _ => g.dom_mult ..

def part (w : ℕ) (t : ℝ) : L.Sub Unit := g.lat.sections w ⊓ P.Γ w (M.avg y t)

theorem avg_eq_top (l : t ≤ -mass M.ψ) : M.avg y t = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 g.lawSupportedIn_avg_Icc_neg_mass).1.ge.trans ((M.avg y).antitone l))

theorem part_low (l : t ≤ -mass M.ψ) : g.part w t = g.lat.sections w := by
  rw [part, g.avg_eq_top l, P.Γ_const w (Class.top _) (Class.top _), inf_top_eq]

theorem coprime (φ) (s) : Coprime (y.graph φ) (P.primeSum s) := .sum fun p _ => (g.coprime_ord φ p).smul _

theorem rk_part_eq (f : M.Free w β) (p : 0 ≤ s) (t) :
    w * rk (g.part w t ⊓ P.van w (P.primeSum s) ⊓ y (P.K w β)) = g.lat.h0 (M.avg y t) (w - s.degree - mass β) := by
  have n := M.width_pos f.mass_lt
  have r := P.regular_primeSum p
  have r' := g.regular f.profile.profile
  have := g.lat.rk_sections n le_rfl (P.c.C.regularLaws.add r r') (fun X => (g.coprime _ s).add
    (P.coprime_graph y fun z => or_iff_not_imp_left.2 fun h => f.eq_zero (M.of_cell h).1)) (g.rat t) (g.inW t) fun _ => y.const _
  rwa [P.T_width n, inf_top_eq, P.van_add w r r' (g.coprime β s).symm, integral_add' r.integrable r'.integrable, P.integral_primeSum p,
    g.integral f.profile.profile, ← g.apply_K w f.profile.profile, ← inf_assoc, ← sub_sub] at this

theorem rk_part_K (f : M.Free w β) (p : 0 ≤ s) (l : s.degree + mass β ≤ w + t) :
    w * rk (g.part w t ⊓ P.van w (P.primeSum s) ⊓ y (P.K w β)) = g.lat.h0 ⊤ (-t) + (w + t - s.degree - mass β) * rk (M.avg y t) := by
  have := (g.lat.isStep (-t)).h0_of_ge (x' := w - s.degree - mass β) (by linarith)
  rw [neg_neg, ← g.avg_eq] at this
  rw [g.rk_part_eq f p, this]; ring

variable (m : mass M.ψ < w)
include m

theorem rk_part (p : 0 ≤ s) (l : s.degree ≤ w + t) :
    w * rk (g.part w t ⊓ P.van w (P.primeSum s)) = g.lat.h0 ⊤ (-t) + (w + t - s.degree) * rk (M.avg y t) := by
  simpa using g.rk_part_K (M.free_zero m) p (by simpa)

theorem dom_poly : y.Dom (M.poly w) := M.poly_eq m ▸ Class.inter _ fun X => Class.sup _ (g.dom_K w (M.profile_cell _).profile) (g.dom X)

theorem apply_poly : y (M.poly w) = g.lat.sections w := by
  rw [M.poly_eq m, y.emb.map_inter fun X => Class.sup _ (g.dom_K w (M.profile_cell _).profile) (g.dom X)]
  refine congrArg inter (funext fun X => ?_)
  rw [y.emb.map_sup (g.dom_K w (M.profile_cell _).profile) (g.dom X), P.Γ_const w (X := g.lat.N X) (y.const _) (g.lat.off X)]
  exact congrArg (· ⊔ _) (g.apply_K w (M.profile_cell _).profile)

theorem apply_multiples (p : 0 ≤ s) : y.Dom (M.multiples w s) ∧ y (M.multiples w s) = g.lat.sections w ⊓ P.van w (P.primeSum s) :=
  ⟨Class.inf _ (g.dom_poly m) (g.dom_van p), (y.emb.map_inf (g.dom_poly m) (g.dom_van p)).trans (congrArg₂ _ (g.apply_poly m) (y.map_const (P.const_van ..)))⟩

theorem dom_span (x) : y.Dom (M.span w x) := (isLat_class y.Dom).lub (y.closed _) fun s => (g.apply_multiples m s.2.1).1

theorem span_le (x) : y (M.span w x) ≤ g.part w (-x) := by
  have n := M.width_pos m
  refine (lub_mem_of_closed (P := fun X => y.Dom X ∧ y X ≤ g.part w (-x)) ⟨Class.bot _, by simp⟩
    (fun a b => ⟨Class.sup _ a.1 b.1, (y.emb.map_sup a.1 b.1).trans_le (sup_le a.2 b.2)⟩)
    ((y.closed _).isClosed_le y.emb.continuousOn continuousOn_const) fun ⟨s, p, l⟩ => ⟨(g.apply_multiples m p).1, ?_⟩).2
  have := g.lat.sections_le n le_rfl (P.regular_primeSum p) (fun _ => g.coprime _ s) (g.lat.rat_flag _) (g.lat.on_flag g.lat.off _)
    (fun _ => y.const _) (g.lat.isStep _)
  rw [P.T_width n, inf_top_eq, P.integral_primeSum p, ← g.avg_eq] at this
  rw [(g.apply_multiples m p).2]
  have l : w - x ≤ s.degree := l
  exact le_inf inf_le_left (this.trans (P.monotone_Γ w ((M.avg y).antitone (by linarith))))

theorem le_span (l : -t < x) : g.part w t ≤ y (M.span w x) := by
  obtain ⟨ε, e, rfl⟩ : ∃ ε > 0, x = 2 * ε - t := ⟨(x + t) / 2, by linarith, by ring⟩
  obtain ⟨p, q, ne⟩ := exists_pair_ne Nat.Primes
  have pw : (0 : ℝ) < w := by exact_mod_cast M.width_pos m
  have base {s : Nat.Primes →₀ ℝ} (z : 0 ≤ s) (l : w - (2 * ε - t) ≤ s.degree) : g.part w t ⊓ P.van w (P.primeSum s) ≤ y (M.span w (2 * ε - t)) :=
    (inf_le_inf_right _ inf_le_left).trans ((g.apply_multiples m z).2.ge.trans (y.emb.mono (g.apply_multiples m z).1 (g.dom_span m _)
      (M.multiples_le_span z l)))
  suffices ∀ (k : ℕ) (s : Nat.Primes →₀ ℝ), 0 ≤ s → w - (2 * ε - t) ≤ s.degree + k * ε → g.part w t ⊓ P.van w (P.primeSum s) ≤ y (M.span w (2 * ε - t)) by
    obtain ⟨k, h⟩ := exists_nat_ge ((w - (2 * ε - t)) / ε)
    simpa using this k 0 le_rfl (by rw [map_zero, zero_add, ← div_le_iff₀ e]; exact h)
  intro k; induction k with
  | zero => exact fun s z l => base z (by simpa using l)
  | succ k ih =>
    intro s z l
    obtain h | h := le_total (w - (2 * ε - t)) s.degree
    · exact base z h
    have up {s : Nat.Primes →₀ ℝ} (z : 0 ≤ s) (p) : 0 ≤ s + .single p ε := add_nonneg z (Finsupp.single_nonneg.2 e.le)
    have d (s : Nat.Primes →₀ ℝ) (p) : (s + .single p ε).degree = s.degree + ε := by simp
    let G (s : Nat.Primes →₀ ℝ) := g.part w t ⊓ P.van w (P.primeSum s)
    have le (p) : G (s + .single p ε) ≤ G s := inf_le_inf_left _ ((P.le_van_primeSum z).2 fun r =>
      ((P.le_van_primeSum (up z p)).1 le_rfl r).trans (P.mult_anti w r (le_add_of_nonneg_right (Finsupp.single_nonneg.2 e.le r))))
    have both : G (s + .single p ε) ⊓ G (s + .single q ε) ≤ G (s + .single p ε + .single q ε) := by
      refine le_inf (inf_le_left.trans inf_le_left) ((P.le_van_primeSum (up (up z p) q)).2 fun r => ?_)
      have k (p) : G (s + .single p ε) ≤ P.mult w r ((s + .single p ε : Nat.Primes →₀ ℝ) r) := inf_le_right.trans ((P.le_van_primeSum (up z p)).1 le_rfl r)
      simp only [Finsupp.add_apply] at k ⊢
      obtain rfl | n := eq_or_ne q r
      · rw [Finsupp.single_eq_of_ne ne.symm, add_zero]; exact inf_le_right.trans (k q)
      · rw [Finsupp.single_eq_of_ne n.symm, add_zero]; exact inf_le_left.trans (k p)
    have ih (p) := ih _ (up z p) (by rw [d]; push_cast at l; linarith)
    refine (eq_of_le_of_rk_le (sup_le (le p) (le q)) (le_of_mul_le_mul_left ?_ pw)).ge.trans (sup_le (ih p) (ih q))
    have a := g.rk_part m (t := t) z (by linarith)
    have b (p) := g.rk_part m (t := t) (up z p) (by rw [d]; linarith)
    have c := g.rk_part m (t := t) (up (up z p) q) (by rw [d, d]; linarith)
    simp only [d] at b c
    have r := rk_sup_add_inf (G (s + .single p ε)) (G (s + .single q ε))
    have both := rk_mono both
    dsimp only [G] at r both ⊢
    linear_combination a - b p - b q + c + (w : ℝ) * both - (w : ℝ) * r

theorem dom_V (t) : y.Dom (M.V w t) :=
  (near_reg _).isIn (P := (y.Dom ·)) (y.closed _) (fun t => by split_ifs; exacts [Class.top _, Class.bot _, g.dom_span m _]) t

theorem apply_V (l : -mass M.ψ < t) : y (M.V w t) = g.part w t := by
  obtain p | p := lt_or_ge 0 t
  · simp [M.V_eq_bot p, part, (lawSupportedIn_Icc_iff.1 g.lawSupportedIn_avg_Icc_neg_mass).2 t p, P.Γ_const w (Class.bot _) (Class.bot _)]
  have T : Tendsto (fun s => M.span w (-s)) (𝓝[<] t) (𝓝 (M.V w t)) :=
    (tendsto_reg _ t).congr' (eventually_of_mem (Ioo_mem_nhdsLT l) fun s h => by simp [h.1.not_ge, (h.2.trans_le p).not_gt])
  have T := (y.emb.continuousOn _ (g.dom_V m t)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨T, .of_forall fun _ => g.dom_span m _⟩)
  have pw : (0 : ℝ) < w := by exact_mod_cast M.width_pos m
  refine (eq_of_le_of_rk_le (ge_of_tendsto T (eventually_nhdsWithin_of_forall fun s h => g.le_span m (neg_lt_neg h))) (le_of_mul_le_mul_left ?_ pw)).symm
  have r {s} (l : -mass M.ψ < s) : w * rk (g.part w s) = g.lat.h0 ⊤ (-s) + (w + s) * rk (M.avg y s) := by
    simpa using g.rk_part m (t := s) le_rfl (by rw [map_zero]; linarith)
  rw [r l]
  refine le_of_tendsto_of_tendsto ((tendsto_rk T).const_mul _) (((tendsto_rk ((M.avg y).tendsto_lt t)).const_mul _).const_add _)
    (eventually_of_mem (Ioo_mem_nhdsLT l) fun s h => ?_)
  have a := g.lat.isStep (-s)
  rw [neg_neg, ← g.avg_eq] at a
  have b := rk_mono (g.span_le m (-s))
  rw [neg_neg] at b
  dsimp only [Function.comp]
  linear_combination (w : ℝ) * b + r h.1 + a.eq + g.lat.le_h0 a.bdl le_top (-t)

theorem apply_V_poly (t) : y (M.V w t ⊓ M.poly w) = g.part w t := by
  obtain l | l := le_or_gt t (-mass M.ψ)
  · rw [M.V_eq_top l, top_inf_eq, g.apply_poly m, g.part_low l]
  · exact (y.emb.map_inf (g.dom_V m t) (g.dom_poly m)).trans ((congrArg₂ _ (g.apply_V m l) (g.apply_poly m)).trans (inf_eq_left.2 inf_le_left))

omit m in
theorem rk_V (f : M.Free w β) (p : 0 ≤ s) (t) :
    rk (M.V w t ⊓ M.poly w ⊓ P.van w (P.primeSum s) ⊓ P.K w β) = rk (g.part w t ⊓ P.van w (P.primeSum s) ⊓ y (P.K w β)) := by
  have a := Class.inf _ (g.dom_V f.mass_lt t) (g.dom_poly f.mass_lt)
  have b := Class.inf _ a (g.dom_van (w := w) p)
  have c := g.dom_K w f.profile.profile
  rw [← y.emb.rk_eq (Class.inf _ b c), y.emb.map_inf b c, y.emb.map_inf a (g.dom_van p), g.apply_V_poly f.mass_lt, y.map_const (P.const_van ..)]

end Good
end Marking
end FiniteCoverTheory
