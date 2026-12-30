import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.Main

namespace FormsAsCovers.Infinity.Thickness.Sub
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter Topology
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n₀ : ℕ} {M X Y W : 𝔸.Mod R} {ξ : ℝ → Form 𝒜} {v w : Form 𝒜}

variable (v w) in
def IsThickAndNilpotentOn (ξ : ℝ → Form 𝒜) (M : 𝔸.Mod R) : Prop := (Thick ξ M ∧ Thick (fun _ => v) M) ∧ Nil w M.obj

theorem thick_const : Thick (fun _ => v) M ↔ IsZero (res v M) := tendsto_const_nhds_iff.trans FinPart.isNorm.eq_zero

theorem onClass : IsTriClass (IsThickAndNilpotentOn (𝔸 := 𝔸) (R := R) v w ξ) := have n := (nilClass (𝔸 := 𝔸) (R := R) w).fin
  ⟨fun z => ⟨⟨isTriClass_thick.zero z, isTriClass_thick.zero z⟩, n.zero z⟩, fun j => .imp (.imp (isTriClass_thick.shift j) (isTriClass_thick.shift j)) (n.shift j),
    fun t a b => ⟨⟨isTriClass_thick.ext₂ t a.1.1 b.1.1, isTriClass_thick.ext₂ t a.1.2 b.1.2⟩, n.ext₂ t a.2 b.2⟩⟩

variable [Module ℝ G]

theorem IsThickAndNilpotentOn.twist (h : IsThickAndNilpotentOn v w ξ M) (A : Ample 𝔸) (g) : IsThickAndNilpotentOn v w ξ ((tw g).obj M) := ⟨⟨h.1.1.twist A g, h.1.2.twist A g⟩, nil_iff.2 ((nil_iff.1 h.2).imp fun _ => kills_twist_obj.2)⟩

def IsNefConcavePair (A : Ample 𝔸) (v w : Form 𝒜) : Prop := v.g ∈ A.nef ∧ 𝔸.h - v.g ∈ A.nef ∧ True.Layers.Concave A w

theorem IsNefConcavePair.kept {A : Ample 𝔸} {σ : Stability (𝔸.Mod R)} (h : IsNefConcavePair A v w) (m : IsMild σ) (k : Kept σ (Thick ξ)) : Kept σ (IsThickAndNilpotentOn v w ξ) :=
  have e {M : 𝔸.Mod R} : Thick (fun _ => v) M ↔ Avoids v M.obj := thick_const.trans (FinPart.isZero_iff.trans avoids_iff.symm)
  ⟨onClass, fun g x => x.twist A g, fun t x => ⟨⟨k.cuts t x.1.1, e.2 (A.avoids_cuts m h.1 h.2.1 t (e.1 x.1.2)).1⟩, ((h.2.2.kept m k).cuts t ⟨x.1.1, x.2⟩).2⟩⟩

theorem IsNefConcavePair.veronese {A : Ample 𝔸} (h : IsNefConcavePair A v w) (n : ℕ) : IsNefConcavePair (veroneseAmple A n) v w :=
  have more {g} (k : 𝔸.h - g ∈ A.nef) : (n + 1) • 𝔸.h - g ∈ A.nef := by rw [succ_nsmul, add_sub_assoc]; exact add_mem (nsmul_mem A.mem n) k
  let ⟨k, j, a, b, c, d⟩ := h.2.2; ⟨h.1, more h.2.1, k, j, fun i => (a i).imp fun m e =>
    show (𝔸.x i ^ (n + 1)) ^ m ∈ _ by rw [pow_right_comm, pow_succ]; exact Ideal.mul_mem_left _ _ e, b, more c, d⟩

variable [NeZero r] [Algebra ℚ R] (reg : RegularFrom 𝔸 n₀) {γ : G} (deg : ∀ δ, (ξ δ).g = δ • γ) (thick : IsThickAndNilpotentOn v w ξ M)
include reg deg

section
variable (A : Ample 𝔸) (fair : IsNefConcavePair A v w)
include A fair

theorem of_mild {Q} {k : ℝ} (p : 0 ≤ k) (h : ∀ σ : Stability (𝔸.Mod R), IsMild σ → Kept σ (IsThickAndNilpotentOn v w ξ) → Pieces σ.mass Q (k * σ.mass M) M) :
    Pieces (‖·‖) Q (k * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  obtain ⟨c, e⟩ := (exists_mild r n₀).choose_spec
  obtain ⟨σ, m, l⟩ := e reg R
  refine ((h σ m (fair.kept m ⟨isTriClass_thick, fun g h => h.twist A g, Thick.cuts A deg m c l⟩)).bind c fun N q => .of q (l N).2).mono ?_
  grw [(l M).1]; exact le_of_eq (by rw [cutGrowthConstantCost]; ring)

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (z : Kills (∏ i ∈ range k, y i) (𝟙 M.obj))
include thick e z

theorem small (s : ∀ i ≤ k, ∀ j ≤ k, 𝔸.h - (d j - d i) ∈ A.nef) :
    Pieces (‖·‖) (fun N => IsThickAndNilpotentOn v w ξ N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := of_mild reg deg A fair zero_le_two fun σ m kept =>
  (cut (σ := σ) (K := 1) (Z := ∅) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩ kept e (fun i j l u _ _ _ a => A.lowers m (s i (l.trans u) j u) a) M
    thick ⟨avoids_one _, nofun⟩ z).imp fun _ => .imp_left And.left

theorem large (n : ℕ) (s : ∀ i ≤ k, ∀ j ≤ k, (n + 1) • 𝔸.h - (d j - d i) ∈ A.nef) : Pieces (‖·‖) (fun N => IsThickAndNilpotentOn v w ξ N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj))
    ((r + 1) ^ 2 * (2 * (r + 1)) ^ twistCostConstant r * (2 * cutGrowthConstantCost r n₀ ^ 2) * ((r + 1) * (n + 2)) ^ growth r * ‖M‖) M := by
  have h : Akin 𝔸 (veronese A n) := fun _ => ⟨n, 0, (pow_one _).symm⟩
  obtain ⟨F, _, _, M', ⟨i⟩, comm, ρ, κ⟩ := exists_functors h M
  have down N : ‖F.obj N‖ ≤ (r + 1) * (2 * (r + 1)) ^ twistCostConstant r * ‖N‖ := by
    rw [mul_assoc]
    refine norm_le_rows _ fun j l => ?_
    have := norm_tw_le (M := N) (veroneseAmple A n) (n := r + 1) (by simp) (u := j • 𝔸.h) (add_mem (nsmul_mem (nsmul_mem A.mem _) _) (nsmul_mem A.mem _))
      (by change (r + 1) • (n + 1) • 𝔸.h - j • 𝔸.h ∈ A.nef; rw [smul_smul, sub_eq_add_neg, ← sub_nsmul _ (by nlinarith)]; exact nsmul_mem A.mem _) (.refl _)
    simpa [ρ] using (row_le_norm r.zero_le).trans this
  have up {M' M} (i : F.obj M' ≅ M) : ‖M'‖ ≤ (r + 1) * (((r + 1) * (n + 2)) ^ growth r * ‖M‖) := norm_le_rows _ fun j l => by
    rw [← ρ, row_iso i, show j • (veronese A n).h = ((j * (n + 1) : ℕ) : ℤ) • 𝔸.h by rw [natCast_zsmul, mul_smul]; rfl]
    refine (row_zsmul A M _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by simp))
    norm_cast; nlinarith
  have lift {ξ} (thick : Thick ξ M) : Thick ξ M' := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => up ((comm ..).some.symm ≪≫ Cox.resIso (ξ δ) i))
    (by simpa using (Tendsto.const_mul (((r + 1) * (n + 2) : ℝ) ^ growth r) thick).const_mul (r + 1 : ℝ))
  have back {ξ N} (q : Thick ξ N) : Thick ξ (F.obj N) := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => (FinPart.isNorm.iso (comm (ξ δ) N).some).trans_le (down _))
    ((Tendsto.const_mul _ q).mono_right (by rw [mul_zero]))
  refine ((small (h.regular reg rfl) deg ⟨⟨lift thick.1.1, lift thick.1.2⟩, nil_iff.2 ((nil_iff.1 thick.2).imp fun _ => (κ _).1)⟩ (veroneseAmple A n) (fair.veronese n) e ((κ _).1 z) s).map F
    (by positivity) fun N q => .of ⟨⟨⟨back q.1.1.1, back q.1.1.2⟩, nil_iff.2 ((nil_iff.1 q.1.2).imp fun _ => (κ _).2 N)⟩, q.2.imp fun _ => And.imp_right ((κ _).2 N)⟩ (down N)).mono ?_ i
  grw [up i]; exact le_of_eq (by ring)

end

open Cox

variable {P : Type} (K : Cox 𝔸 P) {g k : G}

omit reg deg [NeZero r] [Algebra ℚ R] in
include K in
theorem meet (y z : Form 𝒜) : Overlap (fun M : 𝔸.Mod R => IsThickAndNilpotentOn v w ξ M ∧ Nil y M.obj) fun M => IsThickAndNilpotentOn v w ξ M ∧ Nil z M.obj := by
  have c (y : Form 𝒜) : IsTriClass fun M : 𝔸.Mod R => IsThickAndNilpotentOn v w ξ M ∧ Nil y M.obj := have n := (nilClass (𝔸 := 𝔸) (R := R) y).fin
    ⟨fun z => ⟨onClass.zero z, n.zero z⟩, fun j => .imp (onClass.shift j) (n.shift j), fun t a b => ⟨onClass.ext₂ t a.1 b.1, n.ext₂ t a.2 b.2⟩⟩
  refine ⟨c y, c z, fun {X Y} f h k => ?_⟩
  obtain ⟨n, h⟩ := nil_iff.1 h.2
  obtain ⟨u, v', e⟩ := exists_factor (f := f.hom) h.src
  let O : 𝔸.Mod R := ⟨(cone (Y.obj.times (y ^ n).cen (y ^ n).g))⟦(-1 : ℤ)⟧, isFin_shift.2 (fin_cone Y.property _)⟩
  have t : IsThickAndNilpotentOn v w ξ O := onClass.iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..))
    (onClass.shift (-1) (onClass.ext₃ (ext_res (y ^ n) Y) k.1 (k.1.twist K.toAmple _)))
  exact ⟨O, ObjectProperty.homMk u, ObjectProperty.homMk v', ⟨t, (nil_of_pow (nil_cone _ _)).shift⟩, ⟨t, (nil_cone' k.2 _).shift⟩, ObjectProperty.hom_ext _ e⟩

variable (fair : IsNefConcavePair K.toAmple v w)
include K thick fair

theorem splits {y z : Form 𝒜} (h : Nil (y * z) M.obj) : Splits (fun M : 𝔸.Mod R => IsThickAndNilpotentOn v w ξ M ∧ Nil y M.obj) (fun M => IsThickAndNilpotentOn v w ξ M ∧ Nil z M.obj) M := by
  rw [nil_iff] at h
  obtain ⟨n, h⟩ := h
  let f (i : ℕ) := if i = 0 then y ^ n else z ^ n
  let d i := ∑ j ∈ range i, (f j).g
  have ev g : ∀ᶠ m : ℕ in atTop, (m + 1) • 𝔸.h - g ∈ K.nef := let ⟨c, h⟩ := K.absorbs g
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun m l => Nat.cast_smul_eq_nsmul ℝ (m + 1) 𝔸.h ▸ K.mono h (by push_cast; linarith)
  obtain ⟨m, s⟩ := ((Set.finite_Iic 2).eventually_all.2 fun i _ => (Set.finite_Iic 2).eventually_all.2 fun j _ => ev (d j - d i)).exists
  obtain ⟨c, p⟩ : ∃ c, Pieces _ _ c M :=
    ⟨_, large reg deg thick K.toAmple fair (y := f) (d := d) (k := 2) (by simp [d, sum_range_succ]) (by simpa [prod_range_succ, f, mul_pow] using h) m s⟩
  have o := meet (v := v) (w := w) (ξ := ξ) (R := R) K y z
  clear h thick
  induction p with
  | zero z => exact ⟨_, _, .id_zero _ z, o.left.zero z, o.right.zero z⟩
  | of q =>
    obtain ⟨t, _ | _, -, k⟩ := q
    · exact ⟨_, _, .id_zero _ (isZero_zero _), ⟨t, nil_iff.2 ⟨n, k⟩⟩, o.right.zero (isZero_zero _)⟩
    · exact ⟨_, _, .zero_id (isZero_zero _) _, o.left.zero (isZero_zero _), t, nil_iff.2 ⟨n, k⟩⟩
  | ext t _ _ _ a c => exact o.splits_ext t a c

theorem steps (h : k ∈ K.nef) (h' : k - g ∈ K.nef) (s : 𝔸.h - k ∈ K.nef) (a : K.ord k ⊓ K.ord g = 0) (n : Nil (K.form g) M.obj) :
    Pieces (‖·‖) (fun N => IsThickAndNilpotentOn v w ξ N ∧ Kills (K.form g ^ 3 ^ (r + 1)) (𝟙 N.obj) ∧ ∀ y : Form 𝒜, 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj) → Kills y (𝟙 N.obj))
      (2 ^ (r + 1) * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  refine of_mild reg deg K.toAmple fair (by positivity) fun σ m kept => ?_
  obtain ⟨f, d, z⟩ := K.sections h'
  obtain ⟨b, e⟩ := nil_iff.1 n
  have : Respects σ (K.form k) (.range (fun i => (K.form g * f i) ^ b) ∪ {y | 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj)}) := ⟨K.avoids_cuts m h s, by
    rintro _ (⟨i, rfl⟩ | y)
    exacts [by simpa [d] using slight_nsmul (σ := σ) (K := K.form k) b, fun _ _ _ a => K.lowers m y.1 a]⟩
  have := Thickness.layers this kept (X := M) (.ofFn fun i => K.form g * f i) (List.forall_mem_ofFn_iff.2 fun i => ⟨by simp [d], b, .inl ⟨i, rfl⟩⟩)
    thick ⟨avoids_of_nil (K.noZero a) n, by rintro _ (⟨i, rfl⟩ | y); exacts [e.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right ..) b), y.2]⟩
  rw [List.length_ofFn] at this
  refine this.imp fun N => And.imp_right fun q => ⟨?_, fun _ y => q.2 _ (.inl (.inr y))⟩
  simpa only [List.length_ofFn] using (covers_ofFn z N.obj).kills (w := K.form g)
    (List.forall_mem_ofFn_iff.2 fun i => ⟨1, q.2 _ (.inr (List.mem_ofFn.2 ⟨i, by simp⟩))⟩)

theorem thick_layers {A : P → ℝ} (h : -A ∈ K.nef.map K.ord) (h' : -A ⊔ 0 ∈ K.nef.map K.ord) (l : (K.objects R (const r n₀)).LiesOn A (ob M)) :
    (K.objects R (const r n₀)).Built (fun N => IsThickAndNilpotentOn v w ξ (IsomorphismClass.out N) ∧ K.Killed A N ∧
      ∀ y : Form 𝒜, 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj) → Kills y (𝟙 (IsomorphismClass.out N).obj)) ((2 * 1) ^ const r n₀ * ‖M‖) (ob M) := by
  obtain ⟨a, ha, ea : K.ord a = _⟩ := h
  obtain ⟨k, hk, ek : K.ord k = _⟩ := h'
  obtain ⟨c, s⟩ := K.absorbs k
  obtain ⟨x, lc, lx⟩ := exists_ge_ge c (3 ^ (r + 1))
  have px : 0 < x := lt_of_lt_of_le (by positivity) lx
  have e : K.ord (k - a) = A ⊔ 0 := by rw [map_sub, ea, ek]; ext p; dsimp; grind
  have pos : 0 ≤ K.ord (x⁻¹ • (k - a)) := by rw [map_smul, e]; exact smul_nonneg (by positivity) le_sup_right
  refine K.built ((steps reg deg thick K fair (k := x⁻¹ • k) (g := x⁻¹ • (k - a)) (K.nef.smul_mem (by positivity) hk) ?_ ?_ ?_ ((K.liesOn_ord (C := 0) pos).1 ?_)).mono ?_)
    fun N ⟨t, q, i⟩ => ⟨onClass.iso (outIso N).symm t, ?_, fun y m => kills_iso ((isFin _).ι.mapIso (outIso N).symm) (i y m)⟩
  · rw [← smul_sub, sub_sub_cancel]; exact K.nef.smul_mem (by positivity) ha
  · simpa only [smul_sub, inv_smul_smul₀ px.ne'] using K.nef.smul_mem (inv_pos.2 px).le (K.mono s lc)
  · rw [map_smul, map_smul, e, ek]; ext p; dsimp
    rw [← mul_min_of_nonneg _ _ (by positivity)]; grind
  · obtain ⟨n, l⟩ := l
    refine ⟨⌈n * x⌉₊, Killed.mono l fun p _ => ?_⟩
    rw [map_smul, e]; dsimp
    grw [← Nat.le_ceil, ← le_max_left]; apply le_of_eq; field_simp
  · exact mul_le_mul_of_nonneg_right (by simpa [const] using (exists_const r n₀).choose_spec.2.2.2 1 le_rfl) (by simp)
  · rw [← K.form_smul pos] at q
    refine K.killed_ob_iff.2 ⟨_, by rw [map_smul]; exact smul_nonneg (by positivity) pos, fun p => ?_, q⟩
    rw [smul_smul, map_smul, e]
    exact mul_le_of_le_one_left (le_max_right ..) (mul_inv_le_one_of_le₀ (by simpa) px.le)

theorem thick_cut {x : ℝ} {n : ℕ} {D : ℕ → P → ℝ} (p : 1 ≤ x) (z : D 0 = 0) (m : Monotone D) (d : ∀ i ≤ n, (K.objects R (const r n₀)).Dom x (D i))
    (h : K.Killed (D n) (ob M)) : (K.objects R (const r n₀)).Built (fun N => IsThickAndNilpotentOn v w ξ (IsomorphismClass.out N) ∧ ∃ i < n, K.Killed (D (i + 1) - D i) N) ((2 * x) ^ const r n₀ * ‖M‖) (ob M) := by
  have e i (l : i ≤ n) : K.ord (K.deg (D i)) = D i := by
    obtain ⟨g, -, e : K.ord g = x • K.ord 𝔸.h + _⟩ := (d i l).1
    rw [show D i = K.ord (g - x • 𝔸.h) by simp [e], deg_ord]
  have pos i (l : i ≤ n) : 0 ≤ K.ord (K.deg (D i)) := by rw [e i l, ← z]; exact m i.zero_le
  have le i (l : i < n) : K.ord (K.deg (D i)) ≤ K.ord (K.deg (D (i + 1))) := by rw [e i l.le, e _ l]; exact m i.le_succ
  have prod i (l : i ≤ n) : ∏ j ∈ range i, K.form (K.deg (D (j + 1)) - K.deg (D j)) = K.form (K.deg (D i)) := by
    induction i with
    | zero => simp [z, form_zero]
    | succ i ih => rw [prod_range_succ, ih (by omega), K.form_sub (pos i (by omega)) (le i l)]
  rw [← e n le_rfl, K.killed_ord (pos n le_rfl), ← prod n le_rfl] at h
  refine K.built ((large reg deg thick K.toAmple fair (d := fun i => K.deg (D i)) (fun _ => rfl) h ⌊2 * x⌋₊ fun i a j b => ?_).mono ?_)
    fun N ⟨t, i, l, k⟩ => ⟨onClass.iso (outIso N).symm t, i, l, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine K.mono (c := 2 * x) ?_ (by simpa using (Nat.lt_floor_add_one _).le)
    convert add_mem (K.deg_mem (d i a).1) (K.deg_mem (d j b).2) using 1
    simp only [map_add, map_sub, map_smul, deg_ord]; module
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ ((exists_const r n₀).choose_spec.2.2.1 x p)) (by simp)
    rw [mul_assoc _ 4]; gcongr; linarith [Nat.floor_le (show 0 ≤ 2 * x by positivity)]
  · rwa [← K.killed_ord (by simpa using le i l), map_sub, e i l.le, e _ l] at k

omit deg thick in
theorem subtheory (γ : G) : Subtheory (K.sheaves reg R) fun M => IsThickAndNilpotentOn v w (fun δ => K.form (δ • γ)) (IsomorphismClass.out M) := by
  set ξ := fun δ : ℝ => K.form (δ • γ)
  have deg (δ) : (ξ δ).g = δ • γ := rfl
  have out {M : 𝔸.Mod R} : IsThickAndNilpotentOn v w ξ (ob M).out ↔ IsThickAndNilpotentOn v w ξ M := ⟨onClass.iso (outIso M), onClass.iso (outIso M).symm⟩
  refine ⟨⟨fun z => onClass.zero (FinPart.isNorm.eq_zero.1 z), fun u h => out.2 (h.twist K.toAmple _), onClass.ext₂, onClass.ext₃⟩,
    fun D M h => out.2 ((out.2 (onClass.ext₃ (ext_res ..) h (h.twist K.toAmple _))).twist K.toAmple _),
    fun {x M n D} t p z m d h => ?_, fun {A M} t h h' l => ?_, fun {D D' t t'} e e' a a' same => ?_⟩
  · induction M using IsomorphismClass.ind with | _ M =>
    have := thick_cut reg deg (out.1 t) K fair p z m d h
    rwa [← mass_isoClass (M := M)] at this
  · induction M using IsomorphismClass.ind with | _ M =>
    have := Objects.Built.mono (T := K.sheaves reg R) (thick_layers reg deg (out.1 t) K fair h h' l) fun _ => And.imp_right And.left
    rwa [← mass_isoClass (M := M)] at this
  obtain ⟨g, p, rfl⟩ := K.of_eff (R := R) (C := const r n₀) e
  obtain ⟨g', p', rfl⟩ := K.of_eff (R := R) (C := const r n₀) e'
  have l {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := K.liesOn_ord (C := const r n₀) (M := M) p
  have up {g} {M : 𝔸.Mod R} (p : 0 ≤ K.ord g) := And.imp (out (M := M)).2 (l (M := M) p).2
  have down {g} {M : IsomorphismClass 𝔸 R} (p : 0 ≤ K.ord g) (h : (K.objects R (const r n₀)).LiesOn (K.ord g) M) := (l (M := M.out) p).1 (by rwa [isoClass_out])
  obtain ⟨s, add, u, u'⟩ := (meet (v := v) (w := w) (ξ := ξ) K (K.form g) (K.form g')).glue (t := fun M => t (ob M)) (t' := fun M => t' (ob M))
    (fun _ _ _ e x y z => a (ext_ob_iff_isExt.2 e) (up p x) (up p y) (up p z)) (fun _ _ _ e x y z => a' (ext_ob_iff_isExt.2 e) (up p' x) (up p' y) (up p' z))
    fun _ x y => same _ (out.2 x.1) (up p x).2 (up p' y).2
  have sp {M : IsomorphismClass 𝔸 R} (t : IsThickAndNilpotentOn v w ξ M.out) (h : (K.objects R (const r n₀)).LiesOn (K.ord g + K.ord g') M) :=
    splits reg deg t K fair (K.form_add p p' ▸ down (by simpa using add_nonneg p p') (by rwa [map_add]))
  exact ⟨fun M => s (IsomorphismClass.out M), fun _ _ _ e x y _ => add e (sp x.1 x.2) (sp y.1 y.2), fun M k h => (u _ ⟨k, down p h⟩).trans (congrArg t (isoClass_out M)),
    fun M k h => (u' _ ⟨k, down p' h⟩).trans (congrArg t' (isoClass_out M))⟩

end FormsAsCovers.Infinity.Thickness.Sub
