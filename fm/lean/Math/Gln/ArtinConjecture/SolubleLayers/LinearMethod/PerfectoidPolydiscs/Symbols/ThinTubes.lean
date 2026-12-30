import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Symbols.TransformationLaw
noncomputable section
open Filter Topology Set
open scoped Matrix
namespace ArtinSoluble.L.BerkovichSpaces.CochainSymbols
variable {p : ℕ} [Fact p.Prime] {R ι : Type} [CommRing R] [Algebra ℂ_[p] R] [Fintype ι] [DecidableEq ι] {Z K O : Set (Pt p R)}
  {z P : ι → R} {κ : 𝔸 p R} {g : Pt p R → ℂ_[p]} {x : Pt p R}

theorem shrink (c : IsCompact K) (h : ∀ x ∈ K, (∀ i, x (z i) = 0) → O ∈ 𝓝 x) : ∀ᶠ r in 𝓝[>] 0, ∀ x ∈ K, x ∈ tube (fun _ => r) z → x ∈ O := by
  refine eventually_nhdsWithin_of_eventually_nhds (c.eventually_forall_of_forall_eventually fun x hx => ?_)
  by_cases! e : ∀ i, x (z i) = 0
  · exact (Eventually.prod_inr_nhds (h x hx e) 0).mono fun _ h _ => h
  · obtain ⟨i, e⟩ := e
    exact ((isOpen_lt continuous_fst (Pt.continuous_val (z i)).snd').eventually_mem (x := (0, x)) ((x.nonneg _).lt_of_ne' e)).mono
      fun _ l t => ((t i).not_gt l).elim

variable (Z z) in
def Good : Submodule R (𝔸 p R) where
  carrier := {κ | κ ∈ Deg 0 ∧ ∃ K ⊆ Z, IsCompact K ∧ ∀ x ∈ Z, (x ∉ K → κ ∈ NullNear x) ∧ ((∀ i, x (z i) = 0) → d κ ∈ NullNear x)}
  zero_mem' := ⟨zero_mem _, ∅, by simp⟩
  add_mem' := fun ⟨m, _, s, c, h⟩ ⟨m', _, s', c', h'⟩ => ⟨add_mem m m', _, union_subset s s', c.union c', fun x z =>
    ⟨fun n => add_mem ((h x z).1 (n ∘ .inl)) ((h' x z).1 (n ∘ .inr)), fun e => by rw [map_add]; exact add_mem ((h x z).2 e) ((h' x z).2 e)⟩⟩
  smul_mem' := fun u _ ⟨m, K, s, c, h⟩ => ⟨Submodule.smul_mem _ u m, K, s, c, fun x z =>
    ⟨fun n => Submodule.smul_mem _ u ((h x z).1 n), fun e => by rw [map_smul]; exact Submodule.smul_mem _ u ((h x z).2 e)⟩⟩

theorem good_mul {a} (m : a ∈ Deg 0) (H : ∀ x ∈ Z, (∀ i, x (z i) = 0) → d a * κ ∈ NullNear x) : κ ∈ Good Z z → a * κ ∈ Good Z z :=
  fun ⟨m', K, s, c, h⟩ => ⟨deg_mul m m', K, s, c, fun x z =>
    ⟨fun n => mul_mem_null₂ _ ((h x z).1 n), fun e => by rw [d_mul m]; exact add_mem (H x z e) (mul_mem_null₂ _ ((h x z).2 e))⟩⟩

theorem eventually_ok_of_mem_good : κ ∈ Good Z z → ∀ᶠ r in 𝓝[>] 0, IsCompactlySupportedNear Z (tube (fun _ => r) z) κ := fun ⟨m, K, s, c, h⟩ =>
  (shrink c fun x k e => (isOpen_setOf_mem_null (d κ)).mem_nhds ((h x (s k)).2 e)).mono fun _ H =>
    ⟨m, K, s, c, fun x z t => ⟨(h x z).1, (em _).elim (H x · t) fun n => d_mem_nullNear ((h x z).1 n)⟩⟩

variable (Z z) in
def Thin : Submodule R (𝔸 p R) where
  carrier := {κ | ∀ᶠ r in 𝓝[>] 0, κ * symb p (fun _ => r) z ∈ CompactSupportCoboundaries Z (Fintype.card ι)}
  zero_mem' := by simp
  add_mem' a b := (a.out.and b.out).mono fun _ h => by rw [add_mul]; exact add_mem h.1 h.2
  smul_mem' u _ a := a.out.mono fun _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ u h

theorem mem_thin : κ ∈ Thin Z z ↔ ∀ᶠ r in 𝓝[>] 0, κ * symb p (fun _ => r) z ∈ CompactSupportCoboundaries Z (Fintype.card ι) := .rfl

theorem thin (G : κ ∈ Good Z z) {a w : R} (m : a * w ∈ Ideal.span (range z)) (H : ∀ x ∈ Z, (∀ i, x (z i) = 0) → x w = 0 → κ ∈ NullNear x) :
    a • κ ∈ Thin Z z := by
  obtain ⟨-, K, s, c, h⟩ := id G
  obtain ⟨ε, H, e0 : 0 < ε⟩ := ((shrink (z := Option.elim' w z) c fun x k e =>
    (isOpen_setOf_mem_null κ).mem_nhds (H x (s k) (fun i => e (some i)) (e none))).and self_mem_nhdsWithin).exists
  have S := isSig p e0 w
  have n {b} (x) (hx : x ∈ Z) (t : ∀ i, x (z i) ≤ ε) (o : ε < x w → b ∈ NullNear x) : b * κ ∈ NullNear x :=
    (lt_or_ge _ _).elim (fun l => mul_mem_nullNear (o l) _) fun l => mul_mem_null₂ _ ((em _).elim (H x · (Option.forall.2 ⟨l, t⟩)) (h x hx).1)
  rw [mem_thin]
  filter_upwards [eventually_ok_of_mem_good (good_mul S.rep.deg (fun x hx e => n x hx (by simp [e, e0.le]) fun l => (S.out x l).2) G), Ioc_mem_nhdsGT e0] with r o hr
  have := sub_mem (Submodule.smul_mem _ a (mul_symbol_mem_exact_of_null (u := z) (fun _ => hr.1) fun x hx t => n x hx (fun i => (t i).trans hr.2) fun l => (S.out x l).1))
    (kill (fun _ => hr.1) o m)
  simpa [add_mul, mul_smul] using this

theorem vanish {a} (h : a ∈ Ideal.span (range z)) (e : ∀ i, x (z i) = 0) : x a = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact e i
  | add a b _ _ h k => exact ((x.add_le a b).trans (by simp [h, k])).antisymm (x.nonneg _)
  | _ => simp [*]

theorem frac {h e f u w : R} {A : Matrix ι ι R} {s : Finset ℂ_[p]} (sK : K ⊆ Z) (cK : IsCompact K) (hK : ∀ x ∈ Z, x ∈ tube (fun _ => 1 / 2) P → x ∈ K)
    (h1 : h - 1 ∈ Ideal.span (range P)) (hA : A *ᵥ z = fun i => h * P i) (hP : ∀ i, e * f * P i ∈ Ideal.span (range z))
    (hs : ∏ c ∈ s, (e - algebraMap _ _ c) ∈ Ideal.span (range z)) (hu : e * (f * w - u) ∈ Ideal.span (range z)) (fin : (range g).Finite) (G : κ ∈ Good Z z)
    (hg : ∀ x ∈ Z, (∀ i, x (z i) = 0) → (∀ᶠ y in 𝓝 x, g y = g x) ∧ (∀ c, x (e - algebraMap _ _ c) = 0 → g x = c) ∧
      w • κ - st g ∈ NullNear x ∧ (st g ∈ NullNear x → κ ∈ NullNear x)) :
    ∀ᶠ r in 𝓝[>] 0, u • (κ * symb p (fun _ => r) z) - (e * f * A.det) • symb p (fun _ => r) P ∈ CompactSupportCoboundaries Z (Fintype.card ι) := by
  classical
  have T (a : R) (x : Pt p R) := (Pt.continuous_val a).tendsto x
  have di (S : Set (Pt p R)) : st (S.indicator 1) ∈ Deg 0 := ⟨_, AlexanderSpanierDeRhamCochain.deg_ind S, regularStepHom _, rfl, rfl⟩
  obtain ⟨γ, γ0, γ1, γ2⟩ : ∃ γ ∈ Deg (p := p) (R := R) 0, (∀ (x : Pt p R) j, 1 / 2 < x (Option.elim' (h - 1) P j) → γ ∈ NullNear x) ∧
      ∀ x : Pt p R, (∀ i, x (P i) = 0) → 1 - γ ∈ NullNear x := by
    refine ⟨_, di (tube (fun _ => 1 / 2) (Option.elim' (h - 1) P)),
      fun x j l => mem_nullNear_of_eventually_eq_zero (((T _ x).eventually_const_lt l).mono fun _ l => indicator_of_notMem (by exact fun t => l.not_ge (t j)) _), fun x e => ?_⟩
    rw [← st.map_one, ← st.map_sub]
    refine mem_nullNear_of_eventually_eq_zero (Eventually.mono (eventually_all.2 fun j => (T (Option.elim' (h - 1) P j) x).eventually_le_const (u := 1 / 2) ?_)
      fun y m => sub_eq_zero.2 (indicator_of_mem (by exact m) _).symm)
    cases j <;> simp [e, vanish h1 e]
  have Gγ {q : ι → R} (H : ∀ x : Pt p R, (∀ i, x (q i) = 0) → ∀ i, x (h * P i) = 0) : γ ∈ Good Z q := by
    refine ⟨γ0, K, sK, cK, fun x hx => ⟨fun n => let ⟨i, l⟩ := not_forall.1 (mt (hK x hx) n); γ1 x (some i) (not_le.1 l), fun e => ?_⟩⟩
    by_cases n : x h = 0
    · have := le_map_add_map_sub' x 1 h
      exact d_mem_nullNear (γ1 x none (one_half_lt_one.trans_le (by simpa [n] using this)))
    · simpa using d_mem_nullNear (γ2 x (by simpa [n] using H x e))
  have zh (x : Pt p R) (e : ∀ i, x (z i) = 0) (i) : x (h * P i) = 0 := vanish (Ideal.mem_span_range_iff_exists_fun.2 ⟨A i, congrFun hA i⟩) e
  have g0 (x) (hx : x ∈ Z) (z : ∀ i, x (z i) = 0) (n : x e = 0) : st g ∈ NullNear x := mem_nullNear_of_eventually_eq_zero ((hg x hx z).2.1 0 (by simpa) ▸ (hg x hx z).1)
  have eh : e * f * (h - 1) ∈ Ideal.span (range z) := (Submodule.span_le (p := .comap (.mulLeft R (e * f)) (Ideal.span (range z)))).2 (range_subset_iff.2 hP) h1
  have a := thin G (mul_comm e _ ▸ hu) fun x hx z n => (hg x hx z).2.2.2 (g0 x hx z n)
  have b := thin (sub_mem (Submodule.smul_mem _ w G) (good_mul (rep_st fin).deg (fun x hx z => mul_mem_nullNear (d_st (hg x hx z).1) _) (Gγ zh)))
    (a := f) (w := e * (h - 1)) (by rwa [← mul_assoc, mul_comm f]) fun x hx z n => by
      rw [← sub_add_sub_cancel _ (st g), ← mul_one_sub]
      rw [map_mul, mul_eq_zero] at n
      refine add_mem (hg x hx z).2.2.1 (n.elim (fun n => mul_mem_nullNear (g0 x hx z n) _) fun n => mul_mem_null₂ _ (γ2 x ?_))
      have : x h ≠ 0 := (one_pos.trans_le (by simpa [n] using le_map_add_map_sub' x 1 h)).ne'
      simpa [this] using zh x z
  have c : e • γ - st g * γ ∈ Thin Z z := by
    have := Submodule.sum_mem (Thin Z z) (t := s ∪ fin.toFinset) fun c m => thin (a := e - algebraMap _ _ c)
      (good_mul (di {x | g x = c}) (fun x hx z => mul_mem_nullNear (d_st (c := if g x = c then 1 else 0)
        ((hg x hx z).1.mono fun _ h => by simp [indicator_apply, h])) _) (Gγ zh))
      (Ideal.mem_of_dvd _ ((Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left).trans (Finset.mul_prod_erase _ _ m).symm.dvd) hs) fun x hx z n => by
        rw [map_prod, Finset.prod_eq_zero_iff] at n
        obtain ⟨c', m, n⟩ := n
        exact mul_mem_nullNear (mem_nullNear_of_eventually_eq_zero ((hg x hx z).1.mono fun _ h => by simp [h, (hg x hx z).2.1 _ n, Finset.ne_of_mem_erase m])) _
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← smul_mul_assoc (algebraMap ℂ_[p] R _), ← st_smul, ← Finset.sum_mul, ← map_sum] at this
    rwa [show ∑ c ∈ s ∪ fin.toFinset, c • {x | g x = c}.indicator 1 = g by ext; simp [indicator_apply],
      show ∑ c ∈ s ∪ fin.toFinset, {x | g x = c}.indicator (1 : Pt p R → ℂ_[p]) = 1 by ext; simp [indicator_apply], map_one, one_mul] at this
  filter_upwards [mem_thin.1 (sub_mem (sub_mem b a) (Submodule.smul_mem _ f c)), eventually_ok_of_mem_good (Gγ zh), eventually_ok_of_mem_good (Gγ fun _ => id),
    eventually_ok_of_mem_good (Gγ (q := P) (by simp +contextual)), shrink cK fun x _ e => (isOpen_setOf_mem_null _).mem_nhds (γ2 x e), Ioc_mem_nhdsGT one_half_pos] with r t o1 o2 o3 n hr
  have r0 := fun _ : ι => hr.1
  have l1 := law r0 r0 A hA o1 o2
  have l2 := law r0 r0 (.diagonal fun _ => h) (funext (Matrix.mulVec_diagonal _ _)) o3 o2
  have l3 := mul_symbol_mem_exact_of_null (κ := 1 - γ) (k := Fintype.card ι) r0 fun x hx t => n x (hK x hx fun i => (t i).trans hr.2) t
  have l4 := kill r0 o1 (Ideal.mem_of_dvd _ (mul_dvd_mul_left _ (sub_one_dvd_pow_sub_one h (Fintype.card ι))) eh)
  convert sub_mem (add_mem (sub_mem t l4) (Submodule.smul_mem _ (e * f * h ^ Fintype.card ι) l1)) (Submodule.smul_mem _ (e * f * A.det) (add_mem l2 l3)) using 1
  simp only [sub_mul, smul_mul_assoc, one_mul, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  module

theorem exists_div {r : ι → ℝ} {ε : ℝ} {w : R} (r0 : ∀ i, 0 < r i) (e0 : 0 < ε) (fin : (range g).Finite) (sK : K ⊆ Z) (cK : IsCompact K)
    (hK : ∀ x ∈ Z \ K, g =ᶠ[𝓝 x] 0) (H : ∀ x ∈ Z, x ∈ tube r z → (∀ᶠ y in 𝓝 x, g y = g x) ∧ (g x ≠ 0 → ε < x w)) :
    ∃ φ κ, Rep 0 φ κ ∧ κ ∈ Good Z z ∧ IsCompactlySupportedNear Z (tube r z) κ ∧ (∀ x ∈ Z, x ∈ tube r z → w • κ - st g ∈ NullNear x ∧ (st g ∈ NullNear x → κ ∈ NullNear x)) ∧
      ∀ x ∈ Z, (AlexanderSpanierDeRhamCochain.inv ε w * AlexanderSpanierDeRhamCochain.step g - φ) * AlexanderSpanierDeRhamCochain.symbol r z ∈ deRhamComplex.null x := by
  have S := isSig p e0 w
  have o (x hx t) : (∀ᶠ y in 𝓝 x, g y = 0) ∨ ε < x w := (eq_or_ne (g x) 0).imp (fun e : g x = 0 => e ▸ (H x hx t).1) (H x hx t).2
  have a (x) (hx : x ∈ Z) (n : x ∉ K) : -(sig p ε w * st g) ∈ NullNear x := neg_mem (mul_mem_null₂ _ (mem_nullNear_of_eventually_eq_zero (hK x ⟨hx, n⟩)))
  have b (x) (hx : x ∈ Z) (t : x ∈ tube r z) : d (-(sig p ε w * st g)) ∈ NullNear x := by
    rw [map_neg, d_mul S.rep.deg]
    exact neg_mem (add_mem ((o x hx t).elim (fun n => mul_mem_null₂ _ (mem_nullNear_of_eventually_eq_zero n)) fun l => mul_mem_nullNear (S.out x l).2 _) (mul_mem_null₂ _ (d_st (H x hx t).1)))
  have m := (S.rep.mul (rep_st fin) (zero_add 0)).const (-1)
  rw [map_neg, map_one, neg_one_smul, neg_one_smul] at m
  refine ⟨_, _, m, ⟨m.deg, K, sK, cK, fun x hx => ⟨a x hx, fun e => b x hx fun i => (e i).trans_le (r0 i).le⟩⟩,
    ⟨m.deg, K, sK, cK, fun x hx t => ⟨a x hx, b x hx t⟩⟩, fun x hx t => ⟨?_, fun n => neg_mem (mul_mem_null₂ _ n)⟩, fun x hx => ?_⟩
  · rw [sub_mem_comm_iff, smul_neg, sub_neg_eq_add, ← smul_mul_assoc, ← one_add_mul]
    exact (o x hx t).elim (fun n => mul_mem_null₂ _ (mem_nullNear_of_eventually_eq_zero n)) fun l => mul_mem_nullNear (S.out x l).1 _
  by_cases! t : ∃ i, r i < x (z i)
  · obtain ⟨i, l⟩ := t
    obtain ⟨a, b, e⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))
    rw [AlexanderSpanierDeRhamCochain.symbol, AlexanderSpanierDeRhamCochain.prod, e, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
    exact AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne l.ne')) _))
  rw [sub_neg_eq_add, ← add_mul, mul_sub_one, ← add_comm_sub, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.inv, ← map_sub AlexanderSpanierDeRhamCochain.fn]
  exact AlexanderSpanierDeRhamCochain.null_mul ((o x hx t).elim (fun n => AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_step n)) fun l => AlexanderSpanierDeRhamCochain.null_mul (add_mem
    (AlexanderSpanierDeRhamCochain.null_fn (((x.tendsto_coord w).eventually_const_lt l).mono fun _ l => by simp [CylinderFunction.inv_apply, e0, l, (half_lt_self e0).trans l]))
    (AlexanderSpanierDeRhamCochain.mul_null _ (AlexanderSpanierDeRhamCochain.null_ind ((((Pt.continuous_val w).tendsto x).eventually_const_lt l).mono fun _ h => h.not_ge)))) _) _

theorem radii {r s : ι → ℝ} (r0 : ∀ i, 0 < r i) (s0 : ∀ i, 0 < s i) (o : IsCompactlySupportedNear Z (tube r z) κ) (o' : IsCompactlySupportedNear Z (tube s z) κ) (u : R) :
    u • (κ * symb p r z) - u • (κ * symb p s z) ∈ CompactSupportCoboundaries Z (Fintype.card ι) := by
  simpa [smul_sub] using Submodule.smul_mem _ u (law r0 s0 1 (Matrix.one_mulVec _) o o')

end ArtinSoluble.L.BerkovichSpaces.CochainSymbols
