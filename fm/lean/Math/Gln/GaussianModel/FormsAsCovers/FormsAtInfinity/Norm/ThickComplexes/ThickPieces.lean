import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.CutPreservesThickness

noncomputable section

namespace FormsAsCovers.Infinity.Thickness

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Filter Topology

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n₀ : ℕ} {M X Y W : 𝔸.Mod R} {ξ : ℝ → Form 𝒜}

theorem exists_functors {𝔸' : Axes 𝒜 r} (h : Akin 𝔸 𝔸') (M : 𝔸.Mod R) : ∃ (F : 𝔸'.Mod R ⥤ 𝔸.Mod R) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (M' : 𝔸'.Mod R), Nonempty (F.obj M' ≅ M) ∧
    (∀ y N, Nonempty (res y (F.obj N) ≅ F.obj (res y N))) ∧
    (∀ N a, row (F.obj N) a = row N a) ∧ ∀ y : Form 𝒜, (Kills y (𝟙 M.obj) → Kills y (𝟙 M'.obj)) ∧ ∀ N, Kills y (𝟙 N.obj) → Kills y (𝟙 (F.obj N).obj) := by
  have := h.derives (R := R)
  have := h.symm.derives (R := R)
  let I := 𝟭 (GrMod 𝒜 (ModuleCat.{0} R))
  have hl {𝔸 𝔸' : Axes 𝒜 r} (h : Akin 𝔸 𝔸') [Derives 𝔸 𝔸' I] (E a) : ((derive 𝔸 𝔸' I).obj E).hl a = E.hl a := funext fun j => by
    rw [Large.hl, ← CategoryTheory.Functor.map_id, (model 𝔸 𝔸' I).hrank_map (h.exists_iso a j).some, Large.hl]
  have fin {𝔸 𝔸' : Axes 𝒜 r} (h : Akin 𝔸 𝔸') [Derives 𝔸 𝔸' I] : KeepsFin (derive 𝔸 𝔸' I) := ⟨fun f => isFin_of_homologyLength_lt_top fun _ _ => hl h .. ▸ esum_cohomologyLength_lt_top f _⟩
  have kills (𝔸 𝔸' : Axes 𝒜 r) [Derives 𝔸 𝔸' I] (y : Form 𝒜) (E) (k : Kills y (𝟙 E)) : Kills y (𝟙 ((derive 𝔸 𝔸' I).obj E)) := by
    have s := (Strict.toTwist (x := y.cen) (a := y.g) E.complexIso).map (model 𝔸 𝔸' I)
    rw [Strict, show (𝔸.toTwist R y.cen y.g).app E = 0 from kills_id.1 k, Functor.map_zero, zero_comp, eq_comm, Preadditive.IsIso.comp_left_eq_zero] at s
    exact kills_id.2 ((times_eq_zero_iff ((model 𝔸 𝔸' I).on E.complexIso)).2 s)
  have comm (y : Form 𝒜) (E : 𝔸'.Large R) : cone (((derive 𝔸' 𝔸 I).obj E).times y.cen y.g) ≅ (derive 𝔸' 𝔸 I).obj (cone (E.times y.cen y.g)) :=
    (coneCongr _ _ (Strict.toTwist (x := y.cen) (a := y.g) ((model 𝔸' 𝔸 I).on E.complexIso))).symm ≪≫
      coneCongr _ _ ((Strict.toTwist (x := y.cen) (a := y.g) E.complexIso).map (model 𝔸' 𝔸 I)) ≪≫ coneMap ..
  have := fin h
  have := fin h.symm
  exact ⟨FinPart.map (derive 𝔸' 𝔸 I), inferInstance, inferInstance, (FinPart.map (derive 𝔸 𝔸' I)).obj M,
    ⟨ObjectProperty.isoMk _ ((model 𝔸' 𝔸 I).on ((model 𝔸 𝔸' I).on M.obj.complexIso) ≪≫ M.obj.complexIso.symm)⟩,
    fun y N => ⟨ObjectProperty.isoMk _ (comm y N.obj)⟩,
    fun N a => congr((finiteSupportSum $(hl h.symm N.obj a)).toReal), fun y => ⟨kills _ _ y _, fun _ => kills _ _ y _⟩⟩

variable [Module ℝ G] [NeZero r] [Algebra ℚ R] (reg : RegularFrom 𝔸 n₀) {γ : G} (deg : ∀ δ, (ξ δ).g = δ • γ) (thick : Thick ξ M)
include reg deg

section
variable (A : Ample 𝔸)
include A

theorem of_mild {Q} {k : ℝ} (p : 0 ≤ k) (h : ∀ σ : Stability (𝔸.Mod R), IsMild σ → Kept σ (Thick ξ) → Pieces σ.mass Q (k * σ.mass M) M) :
    Pieces (‖·‖) Q (k * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  obtain ⟨c, e⟩ := (exists_mild r n₀).choose_spec
  obtain ⟨σ, m, l⟩ := e reg R
  refine ((h σ m ⟨isTriClass_thick, fun g h => h.twist A g, Thick.cuts A deg m c l⟩).bind c fun N q => .of q (l N).2).mono ?_
  grw [(l M).1]; exact le_of_eq (by rw [cutGrowthConstantCost]; ring)

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (z : Kills (∏ i ∈ range k, y i) (𝟙 M.obj))
include thick e z

theorem small (s : ∀ i ≤ k, ∀ j ≤ k, 𝔸.h - (d j - d i) ∈ A.nef) :
    Pieces (‖·‖) (fun N => Thick ξ N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := of_mild reg deg A zero_le_two fun σ m kept =>
  (cut (σ := σ) (K := 1) (Z := ∅) ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, nofun⟩ kept e (fun i j l u _ _ _ a => A.lowers m (s i (l.trans u) j u) a) M
    thick ⟨avoids_one _, nofun⟩ z).imp fun _ => .imp_left And.left

theorem large (n : ℕ) (s : ∀ i ≤ k, ∀ j ≤ k, (n + 1) • 𝔸.h - (d j - d i) ∈ A.nef) : Pieces (‖·‖) (fun N => Thick ξ N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj))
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
  have thick' : Thick ξ M' := squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => up ((comm ..).some.symm ≪≫ Cox.resIso (ξ δ) i))
    (by simpa using (Tendsto.const_mul (((r + 1) * (n + 2) : ℝ) ^ growth r) thick).const_mul (r + 1 : ℝ))
  refine ((small (h.regular reg rfl) deg thick' (veroneseAmple A n) e ((κ _).1 z) s).map F (by positivity) fun N q =>
    .of ⟨squeeze_zero (fun _ => FinPart.norm_nonneg _) (fun δ => (FinPart.isNorm.iso (comm (ξ δ) N).some).trans_le (down _))
      ((Tendsto.const_mul _ q.1).mono_right (by rw [mul_zero])), q.2.imp fun _ => And.imp_right ((κ _).2 N)⟩ (down N)).mono ?_ i
  grw [up i]; exact le_of_eq (by ring)

end

open Cox

variable {P : Type} (K : Cox 𝔸 P) {g k : G}

omit reg deg [NeZero r] [Algebra ℚ R] in
include K in
theorem meet (y z : Form 𝒜) : Overlap (fun M : 𝔸.Mod R => Thick ξ M ∧ Nil y M.obj) fun M => Thick ξ M ∧ Nil z M.obj := by
  have c (y : Form 𝒜) : IsTriClass fun M : 𝔸.Mod R => Thick ξ M ∧ Nil y M.obj := have n := (nilClass (𝔸 := 𝔸) (R := R) y).fin
    ⟨fun z => ⟨isTriClass_thick.zero z, n.zero z⟩, fun j => .imp (isTriClass_thick.shift j) (n.shift j), fun t a b => ⟨isTriClass_thick.ext₂ t a.1 b.1, n.ext₂ t a.2 b.2⟩⟩
  refine ⟨c y, c z, fun {X Y} f h k => ?_⟩
  obtain ⟨n, h⟩ := nil_iff.1 h.2
  obtain ⟨u, v, e⟩ := exists_factor (f := f.hom) h.src
  let O : 𝔸.Mod R := ⟨(cone (Y.obj.times (y ^ n).cen (y ^ n).g))⟦(-1 : ℤ)⟧, isFin_shift.2 (fin_cone Y.property _)⟩
  have t : Thick ξ O := isTriClass_thick.iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..))
    (isTriClass_thick.shift (-1) (isTriClass_thick.ext₃ (ext_res (y ^ n) Y) k.1 (k.1.twist K.toAmple _)))
  exact ⟨O, ObjectProperty.homMk u, ObjectProperty.homMk v, ⟨t, (nil_of_pow (nil_cone _ _)).shift⟩, ⟨t, (nil_cone' k.2 _).shift⟩, ObjectProperty.hom_ext _ e⟩

include K thick

theorem splits {y z : Form 𝒜} (h : Nil (y * z) M.obj) : Splits (fun M : 𝔸.Mod R => Thick ξ M ∧ Nil y M.obj) (fun M => Thick ξ M ∧ Nil z M.obj) M := by
  rw [nil_iff] at h
  obtain ⟨n, h⟩ := h
  let f (i : ℕ) := if i = 0 then y ^ n else z ^ n
  let d i := ∑ j ∈ range i, (f j).g
  have ev g : ∀ᶠ m : ℕ in atTop, (m + 1) • 𝔸.h - g ∈ K.nef := let ⟨c, h⟩ := K.absorbs g
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun m l => Nat.cast_smul_eq_nsmul ℝ (m + 1) 𝔸.h ▸ K.mono h (by push_cast; linarith)
  obtain ⟨m, s⟩ := ((Set.finite_Iic 2).eventually_all.2 fun i _ => (Set.finite_Iic 2).eventually_all.2 fun j _ => ev (d j - d i)).exists
  obtain ⟨c, p⟩ : ∃ c, Pieces _ _ c M :=
    ⟨_, large reg deg thick K.toAmple (y := f) (d := d) (k := 2) (by simp [d, sum_range_succ]) (by simpa [prod_range_succ, f, mul_pow] using h) m s⟩
  have o := meet (ξ := ξ) (R := R) K y z
  clear h thick
  induction p with
  | zero z => exact ⟨_, _, .id_zero _ z, o.left.zero z, o.right.zero z⟩
  | of q =>
    obtain ⟨t, _ | _, -, k⟩ := q
    · exact ⟨_, _, .id_zero _ (isZero_zero _), ⟨t, nil_iff.2 ⟨n, k⟩⟩, o.right.zero (isZero_zero _)⟩
    · exact ⟨_, _, .zero_id (isZero_zero _) _, o.left.zero (isZero_zero _), t, nil_iff.2 ⟨n, k⟩⟩
  | ext t _ _ _ a c => exact o.splits_ext t a c

theorem steps (h : k ∈ K.nef) (h' : k - g ∈ K.nef) (s : 𝔸.h - k ∈ K.nef) (a : K.ord k ⊓ K.ord g = 0) (n : Nil (K.form g) M.obj) :
    Pieces (‖·‖) (fun N => Thick ξ N ∧ Kills (K.form g ^ 3 ^ (r + 1)) (𝟙 N.obj) ∧ ∀ y : Form 𝒜, 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj) → Kills y (𝟙 N.obj))
      (2 ^ (r + 1) * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) M := by
  refine of_mild reg deg K.toAmple (by positivity) fun σ m kept => ?_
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
    (K.objects R (const r n₀)).Built (fun N => Thick ξ (IsomorphismClass.out N) ∧ K.Killed A N ∧
      ∀ y : Form 𝒜, 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj) → Kills y (𝟙 (IsomorphismClass.out N).obj)) ((2 * 1) ^ const r n₀ * ‖M‖) (ob M) := by
  obtain ⟨a, ha, ea : K.ord a = _⟩ := h
  obtain ⟨k, hk, ek : K.ord k = _⟩ := h'
  obtain ⟨c, s⟩ := K.absorbs k
  obtain ⟨x, lc, lx⟩ := exists_ge_ge c (3 ^ (r + 1))
  have px : 0 < x := lt_of_lt_of_le (by positivity) lx
  have e : K.ord (k - a) = A ⊔ 0 := by rw [map_sub, ea, ek]; ext p; dsimp; grind
  have pos : 0 ≤ K.ord (x⁻¹ • (k - a)) := by rw [map_smul, e]; exact smul_nonneg (by positivity) le_sup_right
  refine K.built ((steps reg deg thick K (k := x⁻¹ • k) (g := x⁻¹ • (k - a)) (K.nef.smul_mem (by positivity) hk) ?_ ?_ ?_ ((K.liesOn_ord (C := 0) pos).1 ?_)).mono ?_)
    fun N ⟨t, q, i⟩ => ⟨isTriClass_thick.iso (outIso N).symm t, ?_, fun y m => kills_iso ((isFin _).ι.mapIso (outIso N).symm) (i y m)⟩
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
    (h : K.Killed (D n) (ob M)) : (K.objects R (const r n₀)).Built (fun N => Thick ξ (IsomorphismClass.out N) ∧ ∃ i < n, K.Killed (D (i + 1) - D i) N) ((2 * x) ^ const r n₀ * ‖M‖) (ob M) := by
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
  refine K.built ((large reg deg thick K.toAmple (d := fun i => K.deg (D i)) (fun _ => rfl) h ⌊2 * x⌋₊ fun i a j b => ?_).mono ?_)
    fun N ⟨t, i, l, k⟩ => ⟨isTriClass_thick.iso (outIso N).symm t, i, l, ?_⟩
  · rw [← Nat.cast_smul_eq_nsmul ℝ]
    refine K.mono (c := 2 * x) ?_ (by simpa using (Nat.lt_floor_add_one _).le)
    convert add_mem (K.deg_mem (d i a).1) (K.deg_mem (d j b).2) using 1
    simp only [map_add, map_sub, map_smul, deg_ord]; module
  · refine mul_le_mul_of_nonneg_right (le_trans ?_ ((exists_const r n₀).choose_spec.2.2.1 x p)) (by simp)
    rw [mul_assoc _ 4]; gcongr; linarith [Nat.floor_le (show 0 ≤ 2 * x by positivity)]
  · rwa [← K.killed_ord (by simpa using le i l), map_sub, e i l.le, e _ l] at k

omit reg [Algebra ℚ R] in
theorem mass_twist {x : ℝ} {u v : G} (p : 1 ≤ x) (h : x • 𝔸.h + u ∈ K.nef) (h' : x • 𝔸.h - v ∈ K.nef) (e : (tw u).obj M ≅ (tw v).obj M) :
    ‖(tw u).obj M‖ ≤ (2 * x) ^ const r n₀ * ‖M‖ := by
  have m {g} (h : x • 𝔸.h - g ∈ K.nef) := K.mono h (Nat.le_ceil x)
  simp only [Nat.cast_smul_eq_nsmul] at m
  refine (norm_tw_le K.toAmple (Nat.ceil_pos.2 (by positivity)) (by simpa using m (g := -u) (by simpa)) (m h') e).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ ((exists_const r n₀).choose_spec.2.1 x p)) (by simp))
  rw [one_mul]; gcongr ?_ ^ _; linarith [Nat.ceil_lt_add_one (show 0 ≤ x by positivity)]

end FormsAsCovers.Infinity.Thickness
