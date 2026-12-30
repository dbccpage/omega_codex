import Gln.GaussianModel.Arakelov.Currents.CycleModels.ModelsAndProducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite GaussianFoundations.Laurent Locus
open QuaternionForms hiding mean
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem Embedded Λ)
open RamanujanBound (copyAlong IsHard)
open Fintype (card)
variable {F R E X : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S T : Blocks}
  [Nonempty S.ι] [Nonempty T.ι] [Fact (∀ i, S.moving i)] [Fact (∀ i, T.moving i)] {v w : ℕ} {s : VariableSiteAssignment X τ S} {t : VariableSiteAssignment X τ T} {B : Problem S F Unit} {C : Problem T F Unit}
  [IsHard (lin R)] [AlgClosed R]

def Sample.prod (P : Sample X S.locus τ) (Q : Sample X T.locus τ) : Sample X (S.prod T).locus τ := open Classical in
  ⟨fun x i c => (Part.splits_prod S T).glue (P.pt x i c) (Q.pt x i c), P.legs ∪ Q.legs, fun x i _ _ e =>
    congrArg₂ _ (P.depends x i (by simp +contextual [e])) (Q.depends x i (by simp +contextual [e]))⟩

theorem Sample.over_fst (P : Sample X S.locus τ) (Q : Sample X T.locus τ) : (P.prod Q).Over (Part.fst S T).map P := fun _ _ _ => ((Part.splits_prod S T).pt_glue ..).1

theorem Sample.over_snd (P : Sample X S.locus τ) (Q : Sample X T.locus τ) : (P.prod Q).Over (Part.snd S T).map Q := fun _ _ _ => ((Part.splits_prod S T).pt_glue ..).2

theorem lies_range (B : Problem S F Unit) (e : Site ↪ Site) : (B.map (copyAlong e)).LiesOn (.range e) := Set.forall_mem_image.2 fun _ _ _ => RamanujanBound.lies_copyAlong ..

theorem mix_sum {κ : Type} [Fintype κ] {r} (K : GaussianVarieties.Heart.Bundle R r) (c : κ → ℝ) (f : κ → ℤ → ℝ) (a : ℤ) : mix K 1 (fun l => ∑ j, c j * f j l) a = ∑ j, c j * mix K 1 (f j) a := by
  simp only [mix, mul_sum, mul_left_comm _ (c _)]; exact sum_comm

variable (s t B C) in
abbrev joint := (B.map (copyAlong (s.spot 0))).outer (C.map (copyAlong (t.spot 0)))

namespace VariableSiteAssignment.Apart
variable (d : s.Apart t)

abbrev grid := Grid.prod (Part.splits_prod S T) (Q := s.grid) (Q' := t.grid) (by simp [d.1])

instance : d.grid.Fits := ⟨Fact.out, by simp [Blocks.dim], Grid.Fits.sees.prod _ _ Grid.Fits.sees⟩

include d

theorem disjoint_range_spot_zero : Disjoint (Set.range (s.spot 0)) (.range (t.spot 0)) := Set.disjoint_range_iff.2 fun _ _ => d.1 _ _

omit d in
theorem _root_.Arakelov.Current.lies_joint {e : Site ↪ Site} (h : ∀ a b, e a ≠ s.sites (0, b)) (k : ∀ a b, e a ≠ t.sites (0, b)) : (joint s t B C).LiesOn (Set.range e)ᶜ := by
  rintro _ (⟨w, m, _, -, rfl⟩ | ⟨w, m, _, -, rfl⟩) a
  exacts [by simpa using Infinite.lies_spot s B h w m (), by simpa using Infinite.lies_spot t C k w m ()]

end VariableSiteAssignment.Apart

namespace Infinite
open Sheaf
variable (𝔓 : Infinite τ γ E) [Theta.Multipliers R] (k : EnumeratedLinearBundle (R := R) S) (l : EnumeratedLinearBundle (R := R) T) (d : s.Apart t)

variable (S T) in
theorem first : Unimodular (τ := τ) (fun j => ⟨_, (Part.fst S T).map.tame ((S.locus.frame τ).mem j).1⟩) ((Part.fst S T).map.deg 1) := unimodular_pull _ (Part.splits_prod S T).multiple_left

variable (S T) in
theorem second : Unimodular (τ := τ) (fun j => ⟨_, (Part.snd S T).map.tame ((T.locus.frame τ).mem j).1⟩) ((Part.snd S T).map.deg 1) :=
  unimodular_pull _ (Part.splits_prod S T).symm.multiple_left

@[simp] theorem deg_fst (a : S.ι → ℚ) : (Part.fst S T).map.deg a = Sum.elim a (0 : T.ι → ℚ) := funext fun
  | .inl i => (Part.fst S T).deg_block a i
  | .inr _ => (Part.fst S T).deg_out (by simp) a

@[simp] theorem deg_snd (a : T.ι → ℚ) : (Part.snd S T).map.deg a = Sum.elim (0 : S.ι → ℚ) a := funext fun
  | .inl _ => (Part.snd S T).deg_out (by simp) a
  | .inr i => (Part.snd S T).deg_block a i

variable (S T) in
def twists (a b : ℤ) : (S.prod T).ι → ℚ := Sum.elim (fun _ => a) fun _ => b

theorem twists_fst (a b k : ℤ) : twists S T a b + k • (Part.fst S T).map.deg 1 = twists S T (a + k) b := by rw [deg_fst]; ext (_ | _) <;> simp [twists]

theorem twists_snd (a b k : ℤ) : twists S T a b + k • (Part.snd S T).map.deg 1 = twists S T a (b + k) := by rw [deg_snd]; ext (_ | _) <;> simp [twists]

theorem twists_sub (a b : ℤ) (n : ℕ) : twists S T a b - n = twists S T (a - n) (b - n) := by ext (_ | _) <;> simp [twists]

variable {𝔓} in
theorem mem_theta {H : 𝔓.Host S.locus} {A : Sheaf H} {e r} {k : 𝔓.Fixed e A.obj} {off} {z : Fin (r + 1) → S.locus.tame τ} {u} {m : ∀ j, (z j).1 ∈ (S.locus.singles τ).deg (u, 0)}
    {K : GaussianVarieties.Heart.Bundle R r} {a} {v : K.cx.V 1 → H.M} :
    v ∈ (Sheaf.theta k off m K).obj (a, 0) ↔ (∀ j, v j ∈ A.obj (a + K.tw 1 • u, 0)) ∧ H.space.diff e z K 0 v = 0 := by
  rw [theta_obj]; simp [Space.theta, Space.rows, -zsmul_eq_mul]

variable {𝔓} in
theorem diff_pi {H : 𝔓.Host S.locus} {κ : Type} {e r z} {K : GaussianVarieties.Heart.Bundle R r} {v : K.cx.V 1 → κ → H.M} (h : ∀ i, H.space.diff e z K 0 (v · i) = 0) :
    (H.pi κ).space.diff e z K 0 v = 0 := by
  have pi g (v : κ → H.M) i : (H.pi κ).space.toric e z g v i = H.space.toric e z g (v i) := by
    induction g using Space.toric_induction with
    | const _ => simp
    | add _ _ a b => simp only [Space.toric_add, LinearMap.add_apply, Pi.add_apply, a, b]
    | mul _ _ a => rw [Space.toric_mul, Space.toric_mul, Space.pi_form, a]
  exact funext₂ fun j i => by simpa only [Space.diff_apply, Finset.sum_apply, pi, Pi.zero_apply] using! congrFun (h i) j

variable {𝔓} in
theorem diff_mul {X' : Type} (f : S.locus.Map T.locus) {P : Sample X S.locus τ} {Q : Grid X' T.locus τ} {π : X → X'} (o : P.Over f (Q.comap π).sample) (u : X → E) {e}
    {K : GaussianVarieties.Heart.Bundle R (card T.Var)} {v : K.cx.V 1 → Unit → X' → E} (h : ((𝔓.space Q.sample).pi Unit).diff e (fun j => ⟨_, ((T.locus.frame τ).mem j).1⟩) K 0 v = 0) :
    ((𝔓.space P).pi (Unit × Unit)).diff e (fun j => ⟨_, f.tame ((T.locus.frame τ).mem j).1⟩) K 0 (fun i _ x => v i () (π x) * u x) = 0 := by
  have toric g (v : Unit → X' → E) : ((𝔓.space P).pi (Unit × Unit)).toric e (fun j => ⟨_, f.tame ((T.locus.frame τ).mem j).1⟩) g (fun _ x => v () (π x) * u x) =
      fun _ x => ((𝔓.space Q.sample).pi Unit).toric e (fun j => ⟨_, ((T.locus.frame τ).mem j).1⟩) g v () (π x) * u x := by
    induction g using Space.toric_induction with
    | const _ => ext; simp [mul_assoc]
    | add _ _ a b => simp only [Space.toric_add, LinearMap.add_apply, a, b]; exact funext₂ fun _ _ => (add_mul ..).symm
    | mul _ _ a => rw [Space.toric_mul, Space.toric_mul, a]; ext; simp only [Space.pi_form, space_form, o.act]; exact (mul_assoc ..).symm
  refine funext₃ fun j _ x => ?_
  simpa only [Space.diff_apply, toric, Finset.sum_apply, sum_mul, Pi.zero_apply, zero_mul] using congr($h j () (π x) * u x)

variable (B C)

theorem fixed_first : 𝔓.Fixed ((s.spot 1).trans (half 1)) (𝔓.sheaf d.grid (joint s t B C)).obj := 𝔓.fixed_sheaf _ (lies_joint (by simp) fun _ _ => d.1 _ _)

abbrev once := Sheaf.theta (𝔓.fixed_first B C d) (off _) (first S T).mem k.K

theorem fixed_second : 𝔓.Fixed ((t.spot 1).trans (half 1)) (𝔓.once B C k d).obj :=
  fixed_theta _ _ _ _ (𝔓.fixed_sheaf _ (lies_joint (fun _ _ => (d.1 _ _).symm) (by simp))) (Set.disjoint_range_iff.2 (by simp [d.1]))

abbrev twice := Sheaf.theta (𝔓.fixed_second B C k d) (off _) (second S T).mem l.K

variable {B C}

def link : Link (((𝔓.host (Unit × Unit) d.grid).pi (k.K.cx.V 1)).pi (l.K.cx.V 1)) ⟨𝔓.space (s.sample.prod t.sample)⟩ where
  map := ⟨⟨fun m x => m (l.map t x).1 (k.map s x).1 ((), ()) ((s.var x).2, (t.var x).2), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  injective _ _ e := funext₃ fun j i _ => funext fun x => by
    obtain ⟨⟨a, p⟩, b, q⟩ := k.surjective s (i, (), x.1), l.surjective t (j, (), x.2)
    obtain ⟨z, u, v⟩ := d.2 a b
    simp only [Prod.ext_iff] at p q; simpa [u, v, p, q] using congrFun e z
  form _ _ := rfl
  const _ _ := rfl

variable {k l}

theorem lies_coef {w} (i : w ∈ B.map (copyAlong (s.spot 0))) : Lies (s.region 𝔓).sites (𝔓.coef (op (copyAlong (half 1) (w.2 ())))) :=
  𝔓.coef_lie (lies_copy _ (by obtain ⟨_, -, rfl⟩ := i; exact (RamanujanBound.lies_copyAlong ..).mono (Set.range_comp_subset_range _ s.sites)))

theorem over_grid : d.grid.sample.Over (Part.fst S T).map (s.grid.comap Prod.fst).sample ∧ d.grid.sample.Over (Part.snd S T).map (t.grid.comap Prod.snd).sample :=
  ⟨fun x i c => ((Part.splits_prod S T).pt_glue (x.1 i (c ∘ s.grid.legs)) (x.2 i (c ∘ t.grid.legs))).1,
    fun x i c => ((Part.splits_prod S T).pt_glue (x.1 i (c ∘ s.grid.legs)) (x.2 i (c ∘ t.grid.legs))).2⟩

theorem tensor_sheaf {a b} {m : Unit → _ → E} {n : Unit → _ → E} (h : m ∈ (𝔓.sheaf s.grid (B.map (copyAlong (s.spot 0)))).obj (a, 0))
    (h' : n ∈ (𝔓.sheaf t.grid (C.map (copyAlong (t.spot 0)))).obj (b, 0)) (p : Lies (s.region 𝔓).sites m) :
    (fun _ x => m () x.1 * n () x.2) ∈ (𝔓.sheaf d.grid (joint s t B C)).obj ((Part.fst S T).map.deg a + (Part.snd S T).map.deg b, 0) := by
  have r := d.region 𝔓
  have u := mem_sheaf.1 h
  have v := mem_sheaf.1 h'
  simp only [integral_degree] at u v
  have mul {J I I' v w} le x y (p : Lies (s.region 𝔓).sites v) := mul_mark (𝔓 := 𝔓) (J := J) (I := I) (I' := I') (a := a) (b := b) (v := v) (w := w) (Q := s.grid) (Q' := t.grid)
    (Part.splits_prod S T) (by simp [d.1]) le x y (p.mono (r.1.mono_right (Set.preimage_mono (by simp [Set.subset_def]))).subset_compl_right)
  refine mem_sheaf.2 ⟨fun _ => ⟨mul (by simp) (u.1 ()).1 (v.1 ()).1 (p.apply ()), integral_degree.ge fun _ => (integers E).mul_mem ((u.1 ()).2 _) ((v.1 ()).2 _)⟩, ?_⟩
  rintro _ (⟨w, i, _, -, rfl⟩ | ⟨w, i, _, -, rfl⟩)
  · have mem := mul (J := marked (w.1.inl T)) (fun i _ h _ _ => Ideal.mul_mem_right _ _ ((Part.fst S T).marked (m := w.1) (fun _ => .rfl) i h)) (u.2 w i) (v.1 ()).1
      ((lies_prod.2 ⟨𝔓.lies_coef i, p⟩).of fun g e => funext fun x => by simpa [row_apply] using congr(($e).1 * ($e).2 () x))
    convert mem using 1
    ext; simp [row_apply, mul_assoc, Fintype.sum_prod_type]
  · have mem := mul (J := marked (w.1.inr S)) (fun i _ _ _ h => Ideal.mul_mem_left _ _ ((Part.snd S T).marked (m := w.1) (fun _ => .rfl) i h)) (u.1 ()).1 (v.2 w i) (p.apply ())
    convert mem using 1
    ext; simp [row_apply, Fintype.sum_prod_type]; exact (r.comm ((p.apply _).apply _) (𝔓.lies_coef i)).symm.left_comm _

theorem tensor_mem {a b} {m : k.K.cx.V 1 → Unit → _ → E} {n : l.K.cx.V 1 → Unit → _ → E} (h : m ∈ (𝔓.seated k s B).obj (a, 0)) (h' : n ∈ (𝔓.seated l t C).obj (b, 0))
    (p : Lies (s.region 𝔓).sites m) (q : Lies (t.region 𝔓).sites n) :
    (fun j i _ x => m i () x.1 * n j () x.2) ∈ (𝔓.twice B C k l d).obj ((Part.fst S T).map.deg a + (Part.snd S T).map.deg b, 0) := by
  have comm i j x y : m i () x * n j () y = _ := (d.region 𝔓).comm (((p.apply i).apply ()).apply x) (((q.apply j).apply ()).apply y)
  rw [mem_theta] at h h'
  refine (mem_theta (k := 𝔓.fixed_second B C k d) (off := off _) (m := (second S T).mem) (K := l.K)).2 ⟨fun j => ?_, diff_pi (H := 𝔓.host (Unit × Unit) d.grid) fun i => ?_⟩
  · refine (mem_theta (k := 𝔓.fixed_first B C d) (off := off _) (m := (first S T).mem) (K := k.K)).2 ⟨fun i => ?_, diff_mul (Part.fst S T).map (over_grid d).1 (n j () ·.2) h.2⟩
    rw [add_right_comm, add_assoc, add_add_add_comm, ← map_zsmul (Part.fst S T).map.deg, ← map_zsmul (Part.snd S T).map.deg, ← LinearMap.map_add, ← LinearMap.map_add]
    exact 𝔓.tensor_sheaf d (h.1 i) (h'.1 j) (p.apply i)
  simp only [comm]
  exact diff_mul (Part.snd S T).map (over_grid d).2 (m i () ·.1) h'.2

theorem times_le {o o'} (p : 𝔓.Basic v k s B o) (q : 𝔓.Basic v l t C o') (a : ℚ) :
    (s.region 𝔓).times (t.region 𝔓) (p.lat a) (q.lat a) ≤ ((𝔓.twice B C k l d).obj (twists S T o o' + a • 1, 0)).map (𝔓.link k l d).map := Region.times_le.2 <| by
  rintro _ ⟨m, x, rfl⟩ u _ ⟨n, y, rfl⟩ v
  have lies {U X' β : _} [Fintype β] {π : X → β × Unit × X'} (onto : Surjective π) {m} (h : Lies U (spread (E := E) π m)) : Lies U m :=
    h.of fun g e => spread_injective onto (.trans (by ext; rfl) e)
  have := 𝔓.tensor_mem d (p.le a x) (q.le a y) (lies (k.surjective s) u.1) (lies (l.surjective t) v.1)
  rw [show (Part.fst S T).map.deg (o + a • 1) + (Part.snd S T).map.deg (o' + a • 1) = twists S T o o' + a • 1 by rw [deg_fst, deg_snd]; ext (_ | _) <;> simp [twists]] at this
  exact ⟨_, this, by ext; rfl⟩

theorem rank_joint {a b : ℤ} {c : ℚ} (p : 0 < a + c) (q : 0 < b + c) : (𝔓.sheaf d.grid (joint s t B C)).rank (twists S T a b + c • 1) =
    (𝔓.sheaf s.grid (B.map (copyAlong (s.spot 0)))).rank (a + c • 1) * (𝔓.sheaf t.grid (C.map (copyAlong (t.spot 0)))).rank (b + c • 1) := by
  obtain ⟨e, eq⟩ := Germs.exists_copy_outer d.disjoint_range_spot_zero (lies_range B _) (lies_range C _)
  rw [𝔓.rank_sheaf d.grid _ (by simpa [twists] using And.intro p q), 𝔓.rank_sheaf s.grid _ fun _ => by simpa using p, 𝔓.rank_sheaf t.grid _ fun _ => by simpa using q,
    ← GaussianVarieties.Product.dim_copy γ (joint s t B C) e, eq]
  simp [γ.dim_box, twists, comp_def]

variable [IsHard (lin F)] [AlgClosed F] [γ.HasSections] (Z Z' : RamanujanBound.Variety Qbar) [Embedded Z S] [Embedded Z' T] (k l)

theorem eventually_twice : ∀ᶠ n : ℕ in atTop, ∀ {X} {s : VariableSiteAssignment X τ S} {t : VariableSiteAssignment X τ T} (d : s.Apart t) {B C φ m} {a b : ℤ}, Adds (𝔓 := 𝔓) φ m →
    (𝔓.sheaf d.grid (joint s t B C)).Good (twists S T (a - m - n - n) (b - m - n - n)) → (𝔓.twice B C k l d).Good (twists S T a b - m) ∧
      φ (𝔓.twice B C k l d) (twists S T a b) = mix l.K 1 (fun b => mix k.K 1 (fun a => φ (𝔓.sheaf d.grid (joint s t B C)) (twists S T a b)) a) b := by
  filter_upwards [eventually_theta 𝔓 (S.prod T).locus k.linear, eventually_theta 𝔓 (S.prod T).locus l.linear, eventually_ge_atTop (card T.Var + 3)] with n H H' big X s t d B C φ m a b h good
  have H (x y : ℤ) (p : a - n ≤ x) (q : b - n ≤ y) := H (𝔓.fixed_first B C d) (off _) (first S T) (a := twists S T x y) h (good.mono (by
    rw [twists_sub, twists_sub]; exact Sum.rec (fun _ => Int.cast_mono (by omega)) fun _ => Int.cast_mono (by omega)))
  obtain ⟨p, q⟩ := H' (𝔓.fixed_second B C k d) (off _) (second S T) (a := twists S T a b) h (by
    rw [sub_right_comm, twists_sub]; exact (H _ _ le_rfl le_rfl).1)
  refine ⟨p, q.trans (sum_congr rfl fun x _ => ?_)⟩
  rw [twists_snd, (H _ _ (by omega) (by rw [l.linear.tw]; omega)).2]
  simp only [mix, smul_eq_mul, mul_one]; exact congrArg _ (sum_congr rfl fun _ _ => by rw [twists_fst])

theorem eventually_box (wide : 𝔓.Wide (S.prod T) w) (le : w ≤ v) : ∀ᶠ N in atTop, ∀ {X} {s : VariableSiteAssignment X τ S} {t : VariableSiteAssignment X τ T} {B C U} (p : 𝔓.Piece v N k s B) (q : 𝔓.Piece v N l t C) (o)
    (M : ∀ i j, 𝔓.Model (s.sample.prod t.sample) U w fun a => (s.region 𝔓).times (t.region 𝔓) ((p.basic i).lat a) ((q.basic j).lat a)), s.Apart t →
      (Λ.box (γ.cl Z B) (γ.cl Z' C), ∑ j, q.c j • ∑ i, p.c i • current ((M i j).isVolume o wide.radius)) ∈ 𝔓.has (Z.prod Z') := by
  obtain ⟨n, H⟩ := (𝔓.eventually_twice k l).exists
  obtain ⟨n', G, G'⟩ := ((eventually_theta 𝔓 S.locus k.linear).and (eventually_theta 𝔓 T.locus l.linear)).exists
  obtain ⟨c₀, box⟩ := γ.exists_defect_outer (S := S) (T := T)
  obtain ⟨c, far, room⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c₀).and (eventually_ge_atTop (S.prod T).room)).exists
  obtain ⟨m, adds⟩ : ∃ m, ∀ i : Index (S.prod T), Adds (𝔓.reads i) m := ⟨_, 𝔓.adds_reads⟩
  filter_upwards [eventually_ge_atTop (v + n + n + n' + c + card S.Var + card T.Var + 3 + m)] with N big X s t B C U p q o M d
  have good (a b : ℤ) (i : p.o - N + c ≤ a ∧ q.o - N + c ≤ b) : (𝔓.sheaf d.grid (joint s t B C)).Good (twists S T a b) := by
    have := p.big; have := q.big
    refine 𝔓.good (Sum.rec (fun _ => show ((S.prod T).room + 2 : ℚ) ≤ a by norm_cast; omega) fun _ => show ((S.prod T).room + 2 : ℚ) ≤ b by norm_cast; omega) fun y l => ?_
    refine box d.disjoint_range_spot_zero (lies_range B _) (lies_range C _) (p.regular.copy _) (q.regular.copy _) _ fun j => le_trans ?_ (Rat.cast_mono (l j))
    rify at i; cases j <;> simp [twists] <;> linarith
  have H {φ n₀} (h : Adds (𝔓 := 𝔓) φ n₀) (i : Fin (card S.Var + 1)) (j : Fin (card T.Var + 1)) (le : n₀ ≤ v + m) :=
    H d (B := B) (C := C) (a := p.o + i) (b := q.o + j) h (good _ _ (by omega))
  have rank (i : Fin (card S.Var + 1)) (j : Fin (card T.Var + 1)) (a : ℚ) (le : |a| ≤ v) : (𝔓.twice B C k l d).rank (twists S T (p.o + i) (q.o + j) + a • 1) =
      (𝔓.seated k s B).rank ((p.o + i : ℤ) + a • 1) * (𝔓.seated l t C).rank ((q.o + j : ℤ) + a • 1) := by
    have pos {o : ℤ} {r : ℕ} (h : r + 2 ≤ o - N) (i : ℕ) {x : ℤ} (l : -(card S.Var + card T.Var + 3) ≤ x) : 0 < (o + i + x : ℤ) + a := by
      linarith [abs_le.1 le, show (v : ℚ) < (o + i + x : ℤ) by norm_cast; omega]
    have x := (G (𝔓.fixed_sheaf s.grid (lies_spot s B (e := s.spot 1) (by simp))) (off _) unimodular_axes (a := (p.o + i : ℤ)) (adds_rank_at le)
      ((𝔓.good_sheaf_of_hasZeroDefect s p.regular p.big).mono fun _ => show ((p.o - N : ℤ) : ℚ) ≤ (p.o + i : ℤ) - v - n' by norm_cast; omega)).2
    have y := (G' (𝔓.fixed_sheaf t.grid (lies_spot t C (e := t.spot 1) (by simp))) (off _) unimodular_axes (a := (q.o + j : ℤ)) (adds_rank_at le)
      ((𝔓.good_sheaf_of_hasZeroDefect t q.regular q.big).mono fun _ => show ((q.o - N : ℤ) : ℚ) ≤ (q.o + j : ℤ) - v - n' by norm_cast; omega)).2
    refine (H (adds_rank_at le) i j (by omega)).2.trans (.trans ?_ congr($x * $y).symm)
    simp only [mix]; rw [mul_sum]; simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, 𝔓.rank_joint d (pos p.big i (by rw [k.linear.tw]; omega)) (pos q.big j (by rw [l.linear.tw]; omega)),
      Int.cast_add (p.o + i), Int.cast_add (q.o + j), zsmul_one, zsmul_one]; ring
  have reads i j := wide.reads (M i j) o (T := 𝔓.twice B C k l d) (a := twists S T (p.o + i) (q.o + j)) le ⟨(H (adds_rank.mono v.zero_le) i j (by omega)).1, 𝔓.link k l d, fun a =>
    ⟨𝔓.times_le d (p.basic i) (q.basic j) a, fun le => by
      rw [(d.region 𝔓).rk ((p.basic i).toric.opens.spans a) ((q.basic j).toric.opens.spans a), (p.basic i).rk le, (q.basic j).rk le, rank i j a le,
        ENNReal.ofReal_mul (p := Sheaf.rank ..) ENNReal.toReal_nonneg]⟩⟩
  obtain ⟨⟨b, b'⟩, c, c'⟩ := p.regular.isCycle.cl_copy (X := Z) (s.spot 0), q.regular.isCycle.cl_copy (X := Z') (t.spot 0)
  have cycle := b.outer c d.disjoint_range_spot_zero (lies_range _ _) (lies_range _ _)
  simpa [Prod.snd_sum] using 𝔓.mem_has (Z.prod Z') (x := Λ.box (γ.cl Z B) (γ.cl Z' C)) (∑ j, q.c j • ∑ i, p.c i • pair _ ((M i j).isVolume o wide.radius)) fun x => by
    rw [← b', ← c', ← b.cl_outer Z Z' c d.disjoint_range_spot_zero (lies_range _ _) (lies_range _ _), (𝔓.value_reads_sheaf_reading _ d.grid cycle x).unique (p.undoes.value₂ q.undoes k.linear l.linear
      (f := fun a b => 𝔓.reads x (𝔓.sheaf d.grid (joint s t B C)) (twists S T a b)) (fun b _ => ?_) fun a _ => ?_) (.of_forall fun _ => congrArg (𝔓.reads x _) (by ext (_ | _) <;> rfl))]
    · simp only [Submodule.coe_sum, Submodule.coe_smul, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, reads, (H (adds x) _ _ (by omega)).2, mix_sum]
    · convert (adds x).recurs (a := twists S T 0 b) (o := p.o - (card S.Var + 3)) (first S T) (by rw [twists_fst, twists_sub]; exact good _ _ (by omega)) using 3
      rw [twists_fst, zero_add]
    · convert (adds x).recurs (a := twists S T a 0) (o := q.o - (card T.Var + 3)) (second S T) (by rw [twists_snd, twists_sub]; exact good _ _ (by omega)) using 3
      rw [twists_snd, zero_add]

end Infinite
end Arakelov.Current
