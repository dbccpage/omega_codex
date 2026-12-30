import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.BoxCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SurfaceBundle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeLimit

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Model Model.Over Finset Boxes.Chart
open Fibres.Finer (sec_congr)
open Diagonal.Seeds (raise raise_mk tendsto_outer)

section
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D E : P → ℝ} {V : ι → P → ℝ}

def ofExact : Y.Ring →+* Fn Y := raise.toRingHom.comp Y.fn

variable {Y} in
theorem ofExact_mem {s} (m : s ∈ Y.all.sec D) : ofExact Y s ∈ sec Y D := by
  have key {D Q} (q : X.Near D Q) {s : Y.Ring} (m : ∀ n, s n ∈ (Y.variety n).𝒜 (Q n)) : raise (Y.fn s) ∈ sec Y D := by
    choose z e using fun n => UltraPower.mk_surjective late (s n)
    rw [show Y.fn s = mk₂ z.uncurry from congrArg _ (funext e).symm, raise_mk, mk_mem_sec q.1]
    refine Filter.Tendsto.comp (g := fun j => Y.embed (z.uncurry j)) (fun W w => ?_) tendsto_outer
    obtain ⟨δ, p, k⟩ := exists_mem_nearby q.1 w
    exact eventually_pair_iff_eventually_eventually.2 <| (q.lim δ p).mono fun n l => ((((Y.variety n).mk_mem_iff (s := z n) (D := Q n)).1 (Set.mem_of_eq_of_mem (e n) (m n))).eventually
      (eventually_nearby (q.2 n) (k _ (X.isConvex (q.2 n)) fun p => sub_le_iff_le_add'.1 (le_of_abs_le (l p))))).mono fun _ h => h _ (Submodule.subset_span ⟨_, rfl, rfl⟩)
  obtain rfl | ⟨V, Q, q, l, m⟩ := m
  · simp
  refine sec_mono l (Diagonal.PartialClassEmbedding.mem_wide_of_units (s := low Y (ofExact Y s)) q.1 fun t p => ?_)
  have big := X.isBig_first.smul p
  obtain ⟨N, n⟩ := X.exists_near big.convex
  obtain ⟨τ, a, b, u⟩ := Model.Over.exists_terms q n big.pos ((Tests.Tower.mem_sec (T := Y.tower) q).2 m)
  exact ⟨low Y (ofExact Y τ), key n a, (u.map raise).map (low Y), by rw [← map_mul, ← map_mul]; exact key (q.add n) b⟩

theorem skoda_exact (c : ∀ i, IsConvex (V i)) {S : Finset ι} (ne : S.Nonempty) (e : IsConvex E) :
    Y.all.sec (E + (1 + #S * (1 + d)) • S.sup' ne V) ≤ ⨆ i, Y.all.sec (E + (#S * (1 + d)) • S.sup' ne V + V i) := by
  induction ne using Nonempty.cons_induction generalizing E with
  | singleton i => exact le_iSup_of_le i fun _ m => sec_congr m (by rw [sup'_singleton]; module)
  | cons i S _ ne h =>
    have w : IsConvex (S.sup' ne V) := sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => c i
    rw [sup'_cons ne, card_cons]
    intro s m
    obtain ⟨a, x, b, y, rfl⟩ := Fibres.Finer.skoda (F := Y.all) rfl e (c i) w 1 (1 + #S * (1 + d)) (sec_congr m)
    refine add_mem (AddSubgroup.mem_iSup_of_mem i (sec_congr x)) ((h (e.plus (IsConvex.nsmul' (Divisors.sup_mem (c i) w) (1 + d)))).trans
      (iSup_mono fun j _ m => Fibres.Finer.sec_mono m ?_) (sec_congr y))
    exact (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 (le_sup_right (a := V i) (b := S.sup' ne V))) (#S * (1 + d)))).trans_eq (by module)

theorem skoda_power (c : ∀ i, IsConvex (V i)) {S : Finset ι} (ne : S.Nonempty) (e : IsConvex E) (k : ℕ) :
    Y.all.sec (E + (k + #S * (1 + d)) • S.sup' ne V) ≤ ⨆ f : Fin k → ι, Y.all.sec (E + (#S * (1 + d)) • S.sup' ne V + ∑ j, V (f j)) := by
  have w : IsConvex (S.sup' ne V) := sup'_induction _ _ (fun _ a _ => Divisors.sup_mem a) fun i _ => c i
  induction k generalizing E with
  | zero => exact le_iSup_of_le Fin.elim0 fun _ m => sec_congr m (by rw [Fin.sum_univ_zero]; module)
  | succ k h =>
    refine le_trans (fun _ m => sec_congr m) ((skoda_exact Y c ne (e.plus (w.nsmul' k))).trans (iSup_le fun i => le_trans (fun _ m => sec_congr m) ((h (e.plus (c i))).trans ?_)))
    exact iSup_le fun f => le_iSup_of_le (Fin.cons i f) fun _ m => sec_congr m (by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]; module)

theorem exists_split (c : IsConvex D) (e : IsConvex E) {s} (m : s ∈ Y.all.sec (E + (d + 1) • D)) :
    ∃ x b : Fin (d + 1) → Y.Ring, (∀ i, x i ∈ Y.all.sec D ∧ b i ∈ Y.all.sec (E + d • D)) ∧ ∑ i, x i * b i = s := by
  obtain ⟨x, mem, h⟩ := Fibres.Finer.exists_exact (F := Y.all) rfl c
  obtain ⟨b, m, e⟩ := h E e (fun S => if S = univ then s else 0) (fun S => by split_ifs with e; exacts [by simpa only [e, card_fin], zero_mem _])
    (funext fun S => sum_eq_zero fun i _ => by simp [show S.erase i ≠ univ from fun e => by simpa using e.ge (mem_univ i)])
  exact ⟨(x ·), fun i => RamanujanBound.Koszul.sign i univ • b (univ.erase i), fun i => ⟨mem i, zsmul_mem (by simpa only [card_erase_of_mem (mem_univ i), card_fin] using! m (univ.erase i)) _⟩,
    (sum_congr rfl fun _ _ => mul_smul_comm ..).trans ((congrFun e univ).trans (by simp))⟩

end

variable {P ι κ : Type} [Fintype ι] [Graph.Meets 1 P] {X : Model P 2} {Y : X.Over} (C : Boxes.Chart (surface Y ⊤)) (θ ζ V : P → ℝ) (ν : ι → P → ℝ)

structure IsBand : Prop where
  unit : θ ∈ units P
  le : θ ≤ V
  band : IsConvex V ∧ V ∈ C.holo
  fibre : ζ ∈ C.holo
  rest (i) : IsConvex (ν i) ∧ ν i ∈ C.holo
  flat : ∃ H, IsConvex H ∧ V + H ∈ C.holo ∧ ∀ p, V p < 0 → ζ p < 0 → C.A p ≤ 0 ∧ 0 ≤ V p + H p
  node : ∃ c : ℕ, ∀ p, V p < 0 → ζ p < 0 → c * ζ p ≤ V p ∨ ∃ i, θ p + c * ζ p ≤ ν i p

namespace IsBand
variable {C θ ζ V ν} (h : IsBand C θ ζ V ν) {u z : (Fn Y)ˣ} {w : κ → (Fn Y)ˣ} {k : ℕ}
include h

omit [Fintype ι] in
theorem unity (z : IsConvex ζ) (pos : ∃ H, IsConvex H ∧ V + H ∈ C.holo ∧ ∀ p, ζ p < 0 → 0 ≤ V p + H p) (j b : ℕ) :
    ∃ y c : Fin 3 → Fn Y, (∀ i, y i ∈ C.sections (j • V) ∧ c i ∈ C.sections (-(j • V))) ∧ 1 - ∑ i, y i * c i ∈ C.sections (b • ζ) := by
  obtain ⟨H, c, holo, pos⟩ := pos
  have t := (h.band.1.plus c).nsmul' j; have v := h.band.1.nsmul' j
  have m := IsConvex.nsmul' (Divisors.sup_mem t (z.nsmul' b)); have top := nsmul_mem (sup_holo (nsmul_mem holo j) (nsmul_mem h.fibre b))
  obtain ⟨s, x, s', y, one⟩ := Fibres.Finer.skoda (F := Y.all) rfl convex_zero t (z.nsmul' b) 3 1 <| Y.all.one <| add_nonneg le_rfl <| nsmul_nonneg
    (fun p => le_max_iff.2 ((lt_or_ge (ζ p) 0).imp (fun l => nsmul_nonneg (pos p l) j) (nsmul_nonneg · b))) _
  obtain ⟨a, e, mem, rfl⟩ := exists_split Y v ((m 3).plus (c.nsmul' (3 * j))) (sec_congr x)
  refine ⟨(ofExact Y <| a ·), (ofExact Y <| e ·), fun i => ⟨mem_sections v (ofExact_mem (mem i).1) (zero_mem _),
    mem_sections (((m 3).plus (c.nsmul' (3 * j))).plus (v.nsmul' 2)) (ofExact_mem (mem i).2) (add_mem (top 3) (nsmul_mem holo (3 * j)))⟩, ?_⟩
  simp only [← map_mul, ← map_sum, ← map_one (ofExact Y), ← one, map_add, add_sub_cancel_left]
  exact mem_sections ((convex_zero.plus ((z.nsmul' b).nsmul' 1)).plus (m (3 + 2))) (ofExact_mem y) (top 5)

variable (hu : IsMonomial Y ((k + Fintype.card (ι ⊕ Bool) * 3) • θ) u) (hz : IsMonomial Y ζ z) (hw : ∀ f : Fin k → ι, ∃ j, IsMonomial Y (∑ i, ν (f i)) (w j))
include hu hz hw

theorem eventually_dvd (n : ℕ) : ∀ᶠ m : ℕ in Filter.atTop, ∀ j b : ℕ, u.1 ^ j * (z.1 ^ j) ^ ((k + Fintype.card (ι ⊕ Bool) * 3) * m) ∈
    (⨆ i, (C.sections 0).map (.mulLeft ((w i).1 ^ j))) ⊔ (C.sections ((n * j) • V) ⊔ C.sections (b • ζ)) := by
  classical
  obtain ⟨c, node⟩ := h.node
  filter_upwards [Filter.eventually_ge_atTop c, Filter.eventually_ge_atTop (n * c)] with m one two j b
  let W : ι ⊕ Bool → P → ℝ := Sum.elim (j • ν ·) (cond · ((n * j) • V) (b • ζ))
  have cv : ∀ i, IsConvex (W i) := Sum.rec (h.rest · |>.1.nsmul' j) (Bool.rec (hz.convex.nsmul' b) (h.band.1.nsmul' _))
  have holo : ∀ i, W i ∈ C.holo := Sum.rec (fun i => nsmul_mem (h.rest i).2 j) (Bool.rec (nsmul_mem h.fibre b) (nsmul_mem h.band.2 _))
  have skoda {E} := skoda_power Y (E := E) cv univ_nonempty
  have top i : W i ≤ univ.sup' univ_nonempty W := le_sup' W (mem_univ i)
  obtain ⟨cM, hM⟩ := sup'_mem {M | IsConvex M ∧ M ∈ C.holo} (fun _ a _ b => ⟨Divisors.sup_mem a.1 b.1, sup_holo a.2 b.2⟩) univ univ_nonempty W fun i _ => ⟨cv i, holo i⟩
  rw [show #(univ : Finset (ι ⊕ Bool)) * (1 + 2) = Fintype.card (ι ⊕ Bool) * 3 from rfl] at skoda
  generalize univ.sup' univ_nonempty W = M, Fintype.card (ι ⊕ Bool) * 3 = l at *
  obtain ⟨T, unit, hT, mono, le⟩ : ∃ T ∈ units P, T ∈ C.holo ∧ IsMonomial Y ((k + l) • T) (u ^ j * (z ^ j) ^ ((k + l) * m)) ∧ ∀ p, M p < 0 → T p ≤ M p := by
    refine ⟨j • (θ + m • ζ), nsmul_mem (add_mem h.unit (nsmul_mem hz.unit m)) j, nsmul_mem (add_mem (holo_of_le h.band.2 h.le) (nsmul_mem h.fibre m)) j,
      by convert (hu.pow j).mul ((hz.pow j).pow ((k + l) * m)) using 1; module, fun p neg => ?_⟩
    have a : V p < 0 := not_le.1 fun l => neg.not_ge ((nsmul_nonneg l (n * j)).trans (top (.inr true) p))
    have b : ζ p < 0 := not_le.1 fun l => neg.not_ge ((nsmul_nonneg l b).trans (top (.inr false) p))
    have low {t : ℕ} (l : t ≤ m) : m • ζ p ≤ t * ζ p := (nsmul_eq_mul ..).trans_le (mul_le_mul_of_nonpos_right (Nat.cast_le.2 l) b.le)
    obtain l | ⟨i, l⟩ := node p a b
    · refine le_trans ((nsmul_le_nsmul_right (?_ : θ p + m • ζ p ≤ n • V p) j).trans (mul_nsmul ..).ge) (top (.inr true) p)
      grw [low two, h.le p, nsmul_eq_mul, Nat.cast_mul, mul_assoc, l]; linarith only [a]
    exact le_trans (nsmul_le_nsmul_right ((add_le_add le_rfl (low one)).trans l) j) (top (.inl i) p)
  have plus := IsConvex.nsmul' (Divisors.sup_mem (Divisors.unit_mem unit) convex_zero) (k + l)
  have all := skoda (plus.plus mono.inv.convex) k (Y.all.one ((nsmul_nonneg (a := T ⊔ 0 - T + M) (fun p => by have := le p; dsimp; grind only [= max_def]) (k + l)).trans_eq (by module)))
  rw [← mul_one (u.1 ^ j * _), ← map_one (ofExact Y)]
  refine (AddSubgroup.mem_comap (f := (AddMonoidHom.mulLeft (u ^ j * (z ^ j) ^ ((k + l) * m)).1).comp (ofExact Y).toAddMonoidHom)).1 (SetLike.le_def.1 (iSup_le fun f s i => ?_) all)
  replace i := sec_mul mono.mem (ofExact_mem i)
  have base := plus.plus (cM.nsmul' l); have poles := add_mem (nsmul_mem (sup_holo hT (zero_mem _)) (k + l)) (nsmul_mem hM l)
  by_cases! pure : ∀ t, ∃ i, f t = .inl i
  · choose g e using pure
    obtain ⟨t, x⟩ := hw g
    refine AddSubgroup.mem_sup_left (AddSubgroup.mem_iSup_of_mem t ⟨_, mem_sections base (sec_mono (le_of_eq ?_) (sec_mul (x.pow j).inv_mem i)) poles, Units.mul_inv_cancel_left (w t ^ j) _⟩)
    simp only [e, W, Sum.elim_inl, ← smul_sum]; module
  obtain ⟨t, other⟩ := pure
  replace i : _ ∈ C.sections (W (f t)) := mem_sections (base.plus (sum_induction (W <| f ·) IsConvex (s := univ) (fun _ _ => .plus) convex_zero fun _ _ => cv _))
    (sec_mono (le_of_eq (by module)) i) (add_mem poles (sum_mem (t := univ.erase t) fun i _ => holo (f i))) (by rw [sum_erase_eq_sub (mem_univ t), add_sub_assoc])
  refine AddSubgroup.mem_sup_right ?_
  generalize f t = t at *
  obtain _ | _ | _ := t
  exacts [(other _ rfl).elim, AddSubgroup.mem_sup_right i, AddSubgroup.mem_sup_left i]

theorem certifies : C.Certifies V ζ u.1 z.1 (w · |>.1) := by
  have unit {E x} (m : IsMonomial Y E x) (k : E ∈ C.holo) : C.IsUnit E x.1 := ⟨⟨m.convex, k⟩, m.inv.convex, m.mem, _, m.inv_mem, x.mul_inv⟩
  have holo := holo_of_le h.band.2 h.le
  obtain ⟨H, c, sum, node⟩ := h.flat
  refine ⟨h.band, ⟨_, unit hu (nsmul_mem holo _)⟩, unit hz h.fibre, (node · · · |>.1), ⟨3, h.unity hz.convex
    ⟨H ⊔ 0, Divisors.sup_mem c convex_zero, by rw [add_sup, add_zero]; exact sup_holo sum h.band.2, fun p => by have := node p; dsimp; grind only [= max_def]⟩⟩, fun n => ?_⟩
  obtain ⟨m, dvd, big⟩ := ((h.eventually_dvd hu hz hw n).and (Filter.eventually_ge_atTop n)).exists
  refine ⟨_, fun j b => ⟨?_, dvd j b⟩⟩
  have pos : 0 < k + Fintype.card (ι ⊕ Bool) * 3 := by positivity
  generalize k + Fintype.card (ι ⊕ Bool) * 3 = l at *
  obtain ⟨e, eq⟩ := Nat.exists_eq_add_of_le (big.trans (Nat.le_mul_of_pos_left m (mul_pos pos pos)))
  have mono := ((hu.pow j).mul (hz.pow j)).pow (l * m)
  refine mem_sections mono.convex mono.mem (add_mem (nsmul_mem holo (e * j)) (nsmul_mem h.fibre (l * m * j)))
    ((le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 h.le) (n * j))).trans_eq ?_)
  linear_combination (norm := module) congr($eq • j • θ)

end IsBand
end FormsAsCovers.Summit.Far.Wild.Base
