import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.Pencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.ConeProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.StandardCorank.ConeRank

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Standard

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Transport FormsAsCovers.Language Finset Filter Topology Robustness.Ranks Lift
open Transport.Frame (irreg rowsOf rowModuleFunctor length_gradedPoints_obj)
open Language.Thick (coh)
open RamanujanBound.Descent (cone tri_cone ext_cone)
open scoped ENNReal NNReal Pointwise

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S α J : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {D : J → Support A} {I : Type*} {π : I → J} {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {e : I → ℝ}
  {𝒲 : Submodule ℝ (I → ℝ)} {g h : G} {x : ℝ}

local notation "𝐧" => numbers r

variable (e) in
def errors : Errors I where
  carrier := {x | ∃ C : ℝ≥0, ∀ i, x i ≤ C * .ofReal (e i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, fun i => by simpa [add_mul] using add_le_add (p i) (q i)⟩
  of_le h l := h.imp fun _ k i => (l i).trans (k i)

theorem mem_errors (pos : ∀ i, 0 ≤ e i) {x : I → ℝ≥0∞} (C : ℝ) (h : ∀ i, x i ≤ .ofReal (C * e i)) : x ∈ (errors e).1 :=
  ⟨C.toNNReal, fun i => (h i).trans (ENNReal.ofReal_mul' (pos i)).le⟩

variable (e 𝒲) in
def IsClosedUnderBoundedError : Prop := ∀ (C : ℝ) ⦃x y : I → ℝ⦄, y ∈ 𝒲 → (∀ i, |x i - y i| ≤ C * e i) → x ∈ 𝒲

theorem IsClosedUnderBoundedError.null (k : IsClosedUnderBoundedError e 𝒲) (pos : ∀ i, 0 ≤ e i) ⦃x⦄ : x ∈ (errors e).1 → (x · |>.toReal) ∈ 𝒲 := fun ⟨C, h⟩ =>
  k C 𝒲.zero_mem fun i => by simpa [pos] using ENNReal.toReal_mono (by finiteness) (h i)

theorem dom_zsmul (d : Dom A (x • h) g) (n : ℤ) : Dom A ((|(n : ℝ)| * x) • h) (n • g) := by
  have k (n : ℕ) : Dom A ((n * x) • h) (n • g) := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul]; exact ⟨by simpa only [smul_add, smul_sub] using nsmul_mem d.1 n, by simpa only [smul_add, smul_sub] using nsmul_mem d.2 n⟩
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using k n, by simpa using (k n).neg]

variable (D) in
abbrev rowAt (n : ℕ) (j : J) : G := n • (D j).h

section
variable {Y : ∀ i, α → 𝔸.Mod (R i)} (reg : ∀ i v, ∀ n ∈ Icc 1 (numbers r).N, irreg (Y i v) (n • (D (π i)).h) ≤ e i)
include reg

theorem irreg_le {n : ℕ} (m : n ∈ Icc (𝐧).b (𝐧).o) (i v) (d : Dom A (x • (D (π i)).h) g) (l : x ≤ 2 * r + 12) : irreg (Y i v) (n • (D (π i)).h + g) ≤ margin r * e i := by
  have := (𝐧).wide
  refine ((Products.First.exists_spread r (2 * r + 12)).and (eventually_ge_atTop (r + 8))).exists.choose_spec.1 ⟨A, ⟨R i⟩⟩ (D _).ample
    (fun k (le : _ ≤ (margin r : ℤ)) => ?_) (d.of_le (D _).ample.nef (by simpa))
  obtain ⟨j, eq⟩ := Int.eq_ofNat_of_zero_le (a := n + k) (by grind)
  rw [← natCast_zsmul, ← add_smul, eq, natCast_zsmul]; exact reg i v j (by grind)

variable (pos : ∀ i, 0 ≤ e i)
include pos

theorem exact {n : ℕ} {u a b c : J → G} (m : n ∈ Icc (𝐧).b (𝐧).o) (d : ∀ j, Dom A ((2⁻¹ : ℝ) • (D j).h) (b j - n • (D j).h)) (k : ∀ j, Dom A ((2⁻¹ : ℝ) • (D j).h) (u j - (D j).h))
    (p : ∀ j, a j + u j = b j) (q : ∀ j, b j + u j = c j) : ∃ am : ∀ j, IsAmple A (u j), Exact (am · |>.axes) π (errors e) (fun i v => rowsOf (Y i v)) a b c := by
  have am j : IsAmple A (u j) := by convert ((D j).ample.smul (inv_pos.2 two_pos)).add (k j).1 using 1; module
  have big j : Dom A ((2⁻¹ + 1 : ℝ) • (D j).h) (u j) := by simpa [add_smul] using (k j).add (.refl (D j).ample.nef)
  refine ⟨am, (sub_eq_of_eq_add' <| .symm <| p ·), (sub_eq_of_eq_add' <| .symm <| q ·), fun v => mem_errors pos (Frame.defectConstantCost r * margin r) fun i => ?_⟩
  rw [mul_assoc, ← q, ← p]
  refine Frame.defect_le (𝔸' := (am _).axes) fun s l => ?_
  convert irreg_le reg m i v (add_smul (_ : ℝ) _ (D (π i)).h ▸ (dom_zsmul (big _) (s - 1)).add (d _)) ?_ using 2
  · rw [← p]; change s • u _ + a _ = _; module
  linarith [show |((s - 1 : ℤ) : ℝ)| ≤ r + 6 from mod_cast by grind, r.cast_nonneg (α := ℝ)]

theorem known {f : ∀ i a b, rowsOf (Y i a) ⟶ rowsOf (Y i b)} (one : ∀ i v, f i v v = 𝟙 _) (k : IsClosedUnderBoundedError e 𝒲) (base : Known π f 𝒲 {rowAt D (r + 1)} {rowAt D (𝐧).b}) :
    letI T := {c | ∀ j, Dom A ((2⁻¹ : ℝ) • (D j).h) (c j - rowAt D (𝐧).o j)}; Known π f 𝒲 T T := by
  have := (𝐧).wide
  have fin i v c : elen ((rowsOf (Y i v)).obj c) ≠ ∞ := (length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top
  have zero {g : J → G} j : Dom A ((2⁻¹ : ℝ) • (D j).h) (g j - g j) := by simpa [Dom] using A.nef.smul_mem (by simp) (D j).ample.nef
  have succ n j : rowAt D n j + (D j).h = rowAt D (n + 1) j := (succ_nsmul ..).symm
  have gen n (l : r + 1 ≤ n) : n ≤ (𝐧).o → Generates π (errors e) (fun i v => rowsOf (Y i v)) (rowAt D (r + 1)) (rowAt D n) := by
    induction n, l using Nat.le_induction with
    | base => exact fun _ => .refl
    | succ n l ih =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
      refine fun _ => (ih (by omega)).trans ⟨_, inferInstance, fun k j => (D j).ample.axes.x k, fun k j => by rw [← succ, add_sub_cancel_left]; exact (D j).ample.axes.mem k,
        fun v => mem_errors pos _ fun i => (span_le (𝔸 := (D (π i)).ample.axes) _ (n • (D (π i)).h) ?_ ?_).trans (ENNReal.ofReal_le_ofReal (defect_coh_le_of_irreg_le fun j _ => ?_))⟩
      iterate 2 change _ • (D (π i)).h + _ = _ • _; module
      exact add_smul n j (D (π i)).h ▸ reg i v (n + j) (by grind)
  have all n (l : (𝐧).b ≤ n) : n ≤ (𝐧).o + 1 → Known π f 𝒲 {rowAt D (r + 1)} {rowAt D n} := by
    induction n, l using Nat.le_induction with
    | base => exact fun _ => base
    | succ n l ih =>
      intro _
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (show r < n by omega)
      obtain ⟨am, ex⟩ := exact reg pos (n := r + n + 1) (by grind) zero zero (succ (r + n)) (succ _)
      refine Known.step (k.null pos) fin ((ih (by omega)).spread (k.null pos) fin ?_ (by rintro _ rfl; exact .refl)) one ex fun j x m => ?_
      · rintro _ (rfl | rfl) <;> apply gen <;> omega
      rw [show (r + n + 1) • (D j).h - (r + 1) • (D j).h = n • (D j).h by module]
      exact exists_boundary (am j).rich (n := n) (by omega) (show x ∈ 𝒜 (n • (D j).h + (D j).h) by convert m using 2; module)
  refine (all _ (by omega) le_rfl).spread (k.null pos) fin (fun c d => ?_) fun c d => ?_
  · obtain ⟨n, eq⟩ := Nat.exists_eq_add_one.2 (show 0 < (𝐧).o by omega)
    exact (gen n (by omega) (by omega)).trans (exact reg pos (u := fun j => c j - rowAt D n j) (by grind) d (fun j => by rw [sub_sub, succ, ← eq]; exact d j)
      (fun _ => add_sub_cancel ..) fun _ => rfl).2.generates
  exact (exact reg pos (u := fun j => rowAt D ((𝐧).o + 1) j - c j) (by grind) d (fun j => by convert (d j).neg using 1; module) (fun _ => sub_add_cancel ..)
    fun _ => add_sub_cancel ..).2.embeds

end

def entry {T : Type} (s : Bool → T) : FreeRing (Option T) := .of (some (s true)) + .of (some (s false)) * .of none

def entries (x : B) (u v k : Bool) : Sym A := .sec (cond (cond k (u == v) (!u && v)) x 0)

theorem abs_block_rank_approx {D : Support A} {R P Q : Type} [Ring R] [Algebra ℚ R] [BigLength R] [Fintype P] [Fintype Q] {X : RamanujanBound.Ops (Sym A) (Spaces R)} {F e} {n : D.Near X.e F e} {f : X ⟶ X}
    (ρ : D.Roof n f) (pos : 0 ≤ x) (small : ∀ m ≤ (𝐧).N, Tests.Mods.row (cone ρ.j) (m • D.h) ≤ x) (u : P → Bool) (v : Q → Bool) (y mem) :
    |(Block.rank (M := fun v => rowsOf (cond v F ρ.O)) ⟨(u ·, (r + 1) • D.h), (v ·, (𝐧).b • D.h), y, mem⟩ fun a b => onRows (two ρ.g a b)).toReal -
      rank (Hall.mat (X := X.obj) (FreeRing.lift (Option.elim' f.f X.e)) fun q p => .of (some .row) * entry (entries (y p q) (u p) (v q)))| ≤
        2 * ((Fintype.card P + Fintype.card Q) * (e + 2 * x)) := by
  have := (𝐧).wide; have e0 := n.nonneg
  have iso m l := (isoError_eq _).ge.trans ((isoError_le_row (tri_cone ρ.j) _).trans (mul_le_mul_of_nonneg_left (small m l) two_pos.le))
  obtain ⟨ω, eq, of⟩ : ∃ ω : FreeRing (Option (Sym A)) →+* End X.obj, FreeRing.lift (R := End X.obj) (Option.elim' f.f X.e) = ω ∧ ∀ s, Hall.act ω (.of s) = Option.elim' f.f X.e s :=
    ⟨_, rfl, FreeRing.lift_of (R := End X.obj) _⟩
  have mul a b : Hall.act ω (a * b) = Hall.act ω b ≫ Hall.act ω a := ω.map_mul a b
  have left : ρ.w ≫ (cohMap ρ.j).app _ = _ := ρ.left; have right : ρ.w ≫ (cohMap ρ.g).app _ = _ := ρ.right
  rw [eq]; simp only [Hall.mat, mul, of]
  refine block_near (M := fun v => coh 0 (cond v F ρ.O)) (e := e + 2 * x) (fun a b => cohMap (two ρ.g a b)) n.row (n.inj.trans (add_le_add le_rfl (by linarith)))
    (fun | true => n.fst | false => ρ.w)
    (fun | true => 𝟙 _ | false => (cohMap ρ.j).app _) ?_ ?_ u v y mem (fun p q => Hall.act ω (entry (entries (y p q) (u p) (v q)))) fun p q => ?_
  · rintro (_ | _)
    · change len ((coh 0 ρ.O).obj _) ≤ rank ρ.w + _
      linarith only [(congrArg rank left).ge.trans (rank_comp_le_left ..), n.fst_le, iso (r + 1) (by omega), rank_le_tgt ((cohMap ρ.j).app ((r + 1) • D.h))]
    · exact n.fst_le.trans (add_le_add le_rfl (by linarith))
  · rintro (_ | _)
    · change len ((coh 0 ρ.O).obj _) ≤ rank ((cohMap ρ.j).app _) + _
      linarith only [e0, iso (𝐧).b (by omega), rank_le_tgt ((cohMap ρ.j).app ((𝐧).b • D.h))]
    · exact (rank_of_mono (𝟙 _)).ge.trans (le_add_of_nonneg_right (by positivity))
  rw [GrMod.Hom.comm]
  generalize u p = u, v q = v, y p q = y
  cases u <;> cases v <;> dsimp only [cond, two, entry] <;> simp [entries, mul, of, n.sec, reassoc_of% left, reassoc_of% right]

variable {O F : ∀ i, 𝔸.Mod (R i)}

variable (π) in
abbrev joins (g : ∀ i, O i ⟶ F i) (i : I) (a b : J → Bool) : rowsOf (cond (a (π i)) (F i) (O i)) ⟶ rowsOf (cond (b (π i)) (F i) (O i)) := onRows (two (g i) _ _)

theorem product_mem (g : ∀ i, O i ⟶ F i) (reg : ∀ i v, ∀ n ∈ Icc 1 (𝐧).N, irreg (cond v (F i) (O i)) (n • (D (π i)).h) ≤ e i) (pos : ∀ i, 0 ≤ e i) (k : IsClosedUnderBoundedError e 𝒲)
    (base : Known (R := R) (M := fun i (v : J → Bool) => rowsOf (cond (v (π i)) (F i) (O i))) π (joins π g) 𝒲 {rowAt D (r + 1)} {rowAt D (𝐧).b}) {V : J → Ordinary 𝒜} {s N : ℕ}
    (v : ∀ j, (V j).IsIn {g | Dom A (x • (D j).h) g}) (narrow : ∀ j, Narrow (V j) s ∧ (2 * s) ^ (V j).length ≤ N) (short : ∀ j, (V j).length * x ≤ 2⁻¹) (j) :
    (fun i => (((V (π i)).apply ((Shear.tw 𝔸 _ (rowAt D (𝐧).o (π i))).obj (cone (g i)))).obj.hl 0 j).toReal) ∈ 𝒲 := by
  have := (𝐧).wide
  have one i v : onRows (two (g i) v v) = 𝟙 _ := by cases v <;> exact (congrArg (rowModuleFunctor (R i) 𝒜).map cohMap_id).trans ((rowModuleFunctor _ 𝒜).map_id _)
  have sum (h : G) (n : ℕ) : ∀ g ∈ n • {g | Dom A (x • h) g}, Dom A ((n * x) • h) g := by
    induction n with
    | zero => simp [Dom]
    | succ n ih => rintro _ ⟨a, p, b, q, rfl⟩; simpa [add_mul, add_smul] using (ih a p).add q
  have near j : {rowAt D (𝐧).o j} + (V j).length • {g | Dom A (x • (D j).h) g} ⊆ {c | Dom A ((2⁻¹ : ℝ) • (D j).h) (c - rowAt D (𝐧).o j)} := by
    rintro _ ⟨_, rfl, a, m, rfl⟩; simpa using (sum _ _ a m).of_le (D j).ample.nef (short j)
  let K i := ((V (π i)).operation 𝔸 (R i)).F.obj (CochainComplex.mappingCone ((HomologicalComplex.single _ _ 0).map (onRows (g i))))
  have all a b : (fun i => ((unit a b (rowAt D (𝐧).o (π i))).rank (link (K i))).toReal) ∈ 𝒲 ∧ ∀ i, (unit a b (rowAt D (𝐧).o (π i))).rank (link (K i)) ≠ ∞ := by
    choose m mem eq using fun j => (unit a b (rowAt D (𝐧).o j)).exists_modules (𝔸 := 𝔸) (U := {rowAt D (𝐧).o j}) (N := 1) ⟨fun _ => rfl, fun _ => rfl, le_rfl, le_rfl⟩ (v j) (narrow j).1
    choose src tgt y my mem pad using fun j => (m j).exists_pad (N := N * 2) ⟨(near j <| (mem j).1 ·), (near j <| (mem j).2.1 ·), by
      have := (mem j).2.2; have := (narrow j).2; omega⟩ (true, rowAt D (𝐧).o j) (by simpa [Dom] using A.nef.smul_mem (by simp) (D j).ample.nef)
    let n : Blocks (J → Bool) J 𝒜 := ⟨fun p => ((src · p |>.1), (src · p |>.2)), fun p => ((tgt · p |>.1), (tgt · p |>.2)), _, fun p q j => my j p q⟩
    replace eq i : (unit a b (rowAt D (𝐧).o (π i))).rank (link (K i)) = (n.on (π i)).rank (M := fun v : J → Bool => rowsOf (cond (v (π i)) (F i) (O i))) (joins π g i) :=
      (eq _ (M := fun v => rowsOf (cond v (F i) (O i))) (fun a b => onRows (two (g i) a b)) (one i)).trans (pad _ _)
    simp only [eq]
    exact ⟨known (fun i (v : J → Bool) => reg i (v (π i))) pos (fun _ _ => one ..) k base n (fun p j => (mem j p).1) fun p j => (mem j p).2,
      fun i => Block.rank_ne_top _ _ fun _ _ => (length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top⟩
  have eq i := homology_eq (K i) j (rowAt D (𝐧).o (π i))
  simp only [← hom_eq] at eq
  have fin i := eq i ▸ (all j j).2 i
  simp only [ENNReal.add_ne_top] at fin
  refine (mem_iff (k.null pos) (mem_errors pos (8 * N * margin r) fun i => ?_) (fun i => Large.cohomologyLength_ne_top₂ ((V _).apply _).2 _ _) (fin · |>.1.2)
    fun i => exists_rows 𝔸 (n := s) (v (π i)) (narrow (π i)).1 _ (g i) (e := .ofReal (margin r * e i)) (fun a m j ne => ?_) j).2 ?_
  · grw [show (2 * s : ℝ≥0∞) ^ _ ≤ N from mod_cast (narrow (π i)).2]; simp [mul_assoc]
  · have le v := (cohomologyLength_eq _ a j).trans_le (ENNReal.ofReal_le_ofReal ((Frame.len_le_irreg ne).trans
      (add_sub_cancel _ a ▸ irreg_le reg (n := (𝐧).o) (by grind) i v (near _ m) (by linarith [r.cast_nonneg (α := ℝ)]))))
    exact ⟨le false, le true⟩
  convert sub_mem (sub_mem (all j j).1 (all j (j + 1)).1) (all (j - 1) j).1 with i
  simp [← eq, ENNReal.toReal_add, fin]

variable {X : ∀ i, RamanujanBound.Ops (Sym A) (Spaces (R i))} {f : ∀ i, X i ⟶ X i}
  (types : ∀ p, (fun i => Words.typeOf (X := (X i).obj) (Option.elim' (f i).f fun s : J → Sym A => (X i).e (s (π i))) p) ∈ 𝒲)
include types

theorem homologyLength_cone_mem {n : ∀ i, (D (π i)).Near (X i).e (F i) (e i)} (ρ : ∀ i, (D (π i)).Roof (n i) (f i)) (k : IsClosedUnderBoundedError e 𝒲) {V : J → Ordinary 𝒜} {s N : ℕ}
    (v : ∀ j, (V j).IsIn {g | Dom A (x • (D j).h) g}) (narrow : ∀ j, Narrow (V j) s ∧ (2 * s) ^ (V j).length ≤ N) (short : ∀ j, (V j).length * x ≤ 2⁻¹) (j) :
    (fun i => (((V (π i)).apply ((Shear.tw 𝔸 _ (rowAt D (𝐧).o (π i))).obj (cone (ρ i).g))).obj.hl 0 j).toReal) ∈ 𝒲 := by
  have pos i := (n i).nonneg
  have := C_pos (r := r); have := cost_twist_constant_pos r (𝐧).N; have := (𝐧).wide
  obtain ⟨C, C0, small⟩ : ∃ C ≥ 0, ∀ i, ∀ m ≤ (𝐧).N, Tests.Mods.row (cone (ρ i).j) (m • (D (π i)).h) ≤ C * e i :=
    ⟨cost r (𝐧).N * (𝐧).C * (10 ^ 9 * (𝐧).C) ^ 2, by positivity, fun i m l => by grw [((D _).window _).row_le l, (ρ i).small, ← mul_assoc]⟩
  have more i := mul_nonneg C0 (pos i)
  refine product_mem (D := D) (O := fun i => (ρ i).O) (F := F) (e := fun i => (2 * C + 1) * e i) (ρ · |>.g) (fun i v m l => ?_) (fun i => by linarith [pos i, more i])
    (fun _ _ _ m h => k _ m fun i => (h i).trans (mul_assoc ..).ge) ?_ v narrow short j
  · cases v <;> dsimp only [cond] <;> linarith [pos i, more i, (n i).reg m l, (irreg_near (ext_cone (ρ i).j) (m • (D (π i)).h)).2, small i m (mem_Icc.1 l).2]
  rintro @⟨P, Q, _, _, src, tgt, y, mem⟩ hp hq
  obtain ⟨u, rfl⟩ : ∃ u : P → J → Bool, src = (u ·, rowAt D (r + 1)) := ⟨(src · |>.1), funext fun p => Prod.ext rfl (hp p)⟩
  obtain ⟨v, rfl⟩ : ∃ v : Q → J → Bool, tgt = (v ·, rowAt D (𝐧).b) := ⟨(tgt · |>.1), funext fun q => Prod.ext rfl (hq q)⟩
  refine k (2 * (Fintype.card P + Fintype.card Q) * (2 * C + 1))
    (mat_mem types fun q p => .of (some fun _ => .row) * entry fun k j => entries (y p q j) (u p j) (v q j) k) fun i => ?_
  have of {T : Type} (ω : T → End (X i).obj) (s) : Hall.act (FreeRing.lift ω) (.of s) = ω s := FreeRing.lift_of ω s
  have same : Hall.mat (X := (X i).obj) (FreeRing.lift (Option.elim' (f i).f fun s : J → Sym A => (X i).e (s (π i))))
        (fun q p => .of (some fun _ => .row) * entry fun k j => entries (y p q j) (u p j) (v q j) k) =
      Hall.mat (X := (X i).obj) (FreeRing.lift (Option.elim' (f i).f (X i).e)) fun q p => .of (some .row) * entry (entries (y p q (π i)) (u p (π i)) (v q (π i))) := by
    simp only [Hall.mat, entry, ← Hall.act_comp, map_add, of, Option.elim'_some, Option.elim'_none]
  have eq : ((Blocks.mk (u ·, rowAt D (r + 1)) (v ·, rowAt D (𝐧).b) y mem).on (π i)).rank (M := fun v : J → Bool => rowsOf (cond (v (π i)) (F i) (ρ i).O)) (joins π (ρ · |>.g) i) =
      Block.rank (M := fun v => rowsOf (cond v (F i) (ρ i).O)) ⟨(u · (π i), (r + 1) • (D (π i)).h), (v · (π i), (𝐧).b • (D (π i)).h), (y · · (π i)), (mem · · (π i))⟩
        fun a b => onRows (two (ρ i).g a b) := rfl
  rw [same, eq]
  with_reducible refine (abs_block_rank_approx (ρ i) (more i) (small i) (u · (π i)) (v · (π i)) (y · · (π i)) (mem · · (π i))).trans_eq ?_
  ring

omit types in
theorem exists_angle {μ : ℝ} (l : |μ| ≤ 1 / 10 ^ 5) : ∃ ρ > 0, ∃ φ ∈ Set.Icc (-(1 / 10) : ℝ) (1 / 10), 1 + μ * Real.cos 1 = ρ * φ.cos ∧ -(μ * Real.sin 1) = ρ * φ.sin := by
  let z : ℂ := ⟨1 + μ * Real.cos 1, -(μ * Real.sin 1)⟩
  have a : |μ * Real.cos 1| ≤ 1 / 2 := by grw [abs_mul, l, Real.abs_cos_le_one]; norm_num
  have re : 1 / 2 ≤ z.re := by dsimp [z]; grind
  refine ⟨‖z‖, by linarith [z.re_le_norm], z.arg, abs_le.1 ?_, z.norm_mul_cos_arg.symm, z.norm_mul_sin_arg.symm⟩
  have := Real.mul_abs_le_abs_sin (z.abs_arg_le_pi_div_two_iff.2 (by linarith))
  grw [Complex.sin_arg, abs_div, abs_norm, ← re.trans z.re_le_norm, abs_neg, abs_mul, l, Real.abs_sin_le_one, Real.pi_le_four] at this
  linarith

theorem length_mem {l : Filter I} {w : I → ℝ≥0} {M μ : ℝ} (closed : ∀ ⦃x⦄, (∀ ε > 0, ∃ y ∈ 𝒲, ∀ᶠ i in l, w i * |x i - y i| ≤ ε) → x ∈ 𝒲)
    (near : ∀ i, (D (π i)).Near (X i).e (F i) (e i)) (lim : Tendsto (fun i => w i * e i) l (𝓝 0)) (bdd : ∀ᶠ i in l, w i * len (X i).obj ≤ M) (tiny : |μ| ≤ 1 / 10 ^ 5) :
    (fun i => (D (π i)).length (μ * lean (D (π i)).h ·) (cokernel (f i))) ∈ 𝒲 := by
  obtain ⟨e, F, n, lim, ⟨ρ⟩⟩ : ∃ (e : I → ℝ) (F : ∀ i, _) (n : ∀ i, (D (π i)).Near (X i).e (F i) (e i)), Tendsto (fun i => w i * e i) l (𝓝 0) ∧ Nonempty (∀ i, (D (π i)).Roof (n i) (f i)) :=
    ⟨_, _, (near · |>.trim.some), by simpa only [mul_zero, mul_left_comm _ (w _ : ℝ)] using lim.const_mul _, ⟨fun i => (Support.Near.nonempty_graphSpan _ _ ((((D (π i)).σ _).above_hi ..).between_lo _)).some⟩⟩
  have small (C) {ε : ℝ} (p : 0 < ε) := (lim.const_mul C).eventually_le_const ((mul_zero C).trans_lt p)
  have k : IsClosedUnderBoundedError e 𝒲 := fun C _ _ m h => closed fun ε p => ⟨_, m, (small C p).mono fun i l => by grw [h i]; linarith⟩
  obtain ⟨s, s0, φ, m, cos, sin⟩ := exists_angle tiny
  obtain ⟨K, K0, hK⟩ : ∃ K > 0, ∀ i, ((D (π i)).rule (R i)).K = K := ⟨_, mul_pos (by norm_num) C_pos, fun _ => rfl⟩
  suffices (fun i => ((D (π i)).σ _).rk φ (cone (ρ i).g)) ∈ 𝒲 from k ((K + 2 * K ^ 2) * 2) (𝒲.smul_mem s this) fun i => by
    rw [mul_assoc, ← hK i]
    refine (ρ i).abs_le (by simpa using Support.IsTest.lean (D := D (π i)) (R := R i) (t := 0) ⟨by simp, by simp [size_nonneg]⟩ tiny) m s0.le fun Y => ?_
    simp [Class.ν, Support.lean_eq, Stability.proj, Complex.exp_re, Complex.exp_im]
    linear_combination (((D (π i)).σ _).Z Y).re * cos + (((D (π i)).σ _).Z Y).im * sin
  refine closed fun ε p => ?_
  obtain ⟨N, v, kernel⟩ := exists_kernel A (θ := φ) (ε := ε / (K * |M| + 1)) (ξ := (8 * (r + 1))⁻¹) (by linarith [abs_le.2 m, Real.pi_gt_three]) (by positivity) (by positivity)
  choose V narrow length short kernel using fun j => kernel _ (D j).ample
  refine ⟨_, 𝒲.smul_mem v (homologyLength_cone_mem types ρ k short (fun j => ⟨narrow j, pow_le_pow (2 * N).le_succ (by simp) (length j)⟩)
    (fun j => by grw [length]; push_cast; field_simp; norm_num) (middle r)), ?_⟩
  filter_upwards [bdd, small (K ^ 2 + 2 * K) one_pos] with i a b
  have le := kernel (π i) ⟨R i⟩ ((Shear.tw 𝔸 _ ((𝐧).o • (D (π i)).h)).obj (cone (ρ i).g))
  rw [← Frame.rk_comap, ← Stability.mass_comap, abs_sub_comm] at le
  have mass : ((D (π i)).σ _).mass (cone (ρ i).g) ≤ K * len (X i).obj + (K ^ 2 + 2 * K) * e i := by
    have reg := Support.regular (n i).has (ρ i).narrow (n i).reg
    have x := reg.quot ⟨IsTri.zero_id (isZero_zero _) (F i), .zero, reg.has⟩; have y := (ρ i).small
    rw [hK] at x y
    grw [(rank_le_tgt _).trans (n i).fst_le, rank_le_src] at x
    linarith [((D (π i)).σ _).isNorm.le₃ (ext_cone (ρ i).g), ((D (π i)).σ _).isNorm.le₁ (ext_cone (ρ i).j)]
  calc _ ≤ w i * (ε / (K * |M| + 1) * ((D (π i)).σ _).mass (cone (ρ i).g)) := mul_le_mul_of_nonneg_left le (w i).2
    _ ≤ ε / (K * |M| + 1) * (K * |M| + 1) := by rw [mul_left_comm]; gcongr; grw [mass, ← le_abs_self M, ← a]; linarith
    _ = ε := by field_simp

end FormsAsCovers.Summit.Far.Standard
