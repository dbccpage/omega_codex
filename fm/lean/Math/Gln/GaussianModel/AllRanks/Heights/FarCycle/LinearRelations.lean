import Gln.GaussianModel.AllRanks.Heights.FarCycle.ScalarApproximation
import Gln.GaussianModel.AllRanks.Heights.FarCycle.HullBounds

noncomputable section

namespace Grand.FarCycle.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Lower Finset
open GaussianFoundations.Motives (Qbar)
open scoped Polynomial Pointwise

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {ι A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] [Fintype ι] [DecidableEq ι] (C : Base W 𝔢 ι)
  {X Y Z : ℝ → Sys C.Φ} {δ : Pos} {s t : ℝ} {U V : Set (MvRationalFunctions 𝕂 ι)ˣ}

def Spanned (δ : Pos) (X : ℝ → Sys C.Φ) (U : Set (MvRationalFunctions 𝕂 ι)ˣ) : Prop := ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (g : ℝ → B → Auto C.Φ) (u : B → (MvRationalFunctions 𝕂 ι)ˣ),
  Set.range u = U ∧ (∀ β, Spans C.k (X β) fun b => (g β b).1) ∧ ∀ b, C.Im δ (fun β => matrixClass (g β b)) (u b)

def Below (s : ℝ) (Y X : ℝ → Sys C.Φ) : Prop := ∀ ε > 0, ∀ᶠ β in 𝓝[>] 0, ∃ P, (∀ i, (C.height i).Size P (s + ε) 0) ∧ Sys.Covers C.k ε (X β * P) (Y β)

namespace Spanned
variable {C}

protected theorem one : C.Spanned δ 1 1 := ⟨Unit, inferInstance, inferInstance, 1, 1, Set.range_const, fun _ => spans_one, fun _ => .one⟩

protected theorem mul (h : C.Spanned δ X U) (k : C.Spanned δ Y V) : C.Spanned δ (X * Y) (U * V) := by
  obtain ⟨B, _, _, g, u, rfl, s, i⟩ := h
  obtain ⟨B', _, _, g', v, rfl, s', i'⟩ := k
  choose σ _ h using fun β => (s β).mul (s' β)
  exact ⟨B × B', inferInstance, inferInstance, fun β b => g β b.1 * Auto.copy (σ β) (g' β b.2), fun b => u b.1 * v b.2, (Set.image2_range ..).symm, h,
    fun b => (i _).comp (by simpa using i' b.2)⟩

protected theorem prod {α : Type*} {s : Finset α} {X : α → ℝ → Sys C.Φ} {U : α → _} (h : ∀ a, C.Spanned δ (X a) (U a)) : C.Spanned δ (∏ a ∈ s, X a) (∏ a ∈ s, U a) := by
  induction s using Finset.cons_induction with
  | empty => exact .one
  | cons a s _ ih => simpa only [prod_cons] using (h a).mul ih

protected theorem pow (h : C.Spanned δ X U) (k : ℕ) : C.Spanned δ (X ^ k) (U ^ k) := by simpa using Spanned.prod (s := range k) fun _ => h

theorem «over» (h : C.Spanned δ X U) (β) : (X β).Over C.k ⊤ :=
  have ⟨_, _, ⟨b⟩, g, _, _, s, _⟩ := h
  ((s β).cost_over_top_and_sys_eq_rels C.rich (g β b).isUnit).1

theorem pair {x : ℝ → InvertibleMatrixClass C.Φ} {u} (h : C.Im δ x u) : C.Spanned δ (fun β => pairSys C.k (x β)) {1, u} :=
  ⟨Fin 2, inferInstance, inferInstance, _, (u ^ ·.1), by ext; simp [eq_comm], fun _ => spans_pairSys C.rich _, fun _ => .pow (by simpa) _⟩

end Spanned

theorem cost_size_of_tiltedHeight_sys_le {P : Sys C.Φ} (o : P.Over C.k ⊤) {i} (h : ∀ Λ ≥ 0, (tiltedCostHeight (C.height i) Λ rfl).sys P ≤ s) : (C.height i).Size P s 0 :=
  (Maass.Height.size_iff_tilt o).2 fun Λ l => by simpa [Cost.sys, Maass.Height.tilt, abs_of_nonneg l] using h Λ l

theorem size_prod {α : Type*} {S : Finset α} {P : α → Sys C.Φ} {i} (h : ∀ a, (C.height i).Size (P a) s 0) : (C.height i).Size (∏ a ∈ S, P a) (#S * s) 0 := by
  induction S using Finset.cons_induction with
  | empty => simpa using .one
  | cons a S _ ih => simpa [add_one_mul, add_comm s] using (h a).mul ih

variable {C} in
theorem Below.mono (h : C.Below s Y X) (l : s ≤ t) : C.Below t Y X := fun ε p => (h ε p).mono fun _ ⟨P, a, b⟩ => ⟨P, fun i => (a i).mono (by gcongr) le_rfl, b⟩

theorem below_mul (h : ∀ᶠ β in 𝓝[>] 0, ∀ i, (C.height i).Size (Z β) s 0) : C.Below s (X * Z) X := fun ε p =>
  h.mono fun β h => ⟨Z β, fun i => (h i).mono (by linarith) le_rfl, (Sys.Covers.refl _ _).mono p.le⟩

variable [Nonempty ι]

variable {C} in
protected theorem Below.trans (h : C.Below s Z Y) (k : C.Below t Y X) : C.Below (s + t) Z X := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with β ⟨P, a, b⟩ ⟨Q, c, d⟩
  exact ⟨Q * P, fun i => ((c i).mul (a i)).mono (by linarith) (by simp), by simpa [mul_assoc] using (d.mul_right (a (Classical.arbitrary _)).over).trans b⟩

theorem below_of_sum [Nonempty B] {g : ℝ → B → Auto C.Φ} {g' : ℝ → B' → C.Φ.Map Unit Unit} (y : ∀ β, Spans C.k (Y β) fun b => (g β b).1)
    (x : ∀ β, Spans C.k (X β) (g' β)) (v : ℝ → Auto C.Φ) (π : B × A → B') (S : B → Finset A) {e : B × A → ℝ → Auto C.Φ} (im : ∀ a, C.Im δ (fun β => matrixClass (e a β)) 1)
    (h : ∀ β > 0, (∃ b, IsUnit (g' β b)) ∧ ∀ b, (v β).1 * g β b = ∑ a ∈ S b, g' β (π (b, a)) * e (b, a) β) : C.Below 0 Y X := fun ε p => by
  classical
  obtain ⟨J, j, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (Fintype.card (B × A) : ℝ)).eventually_le_const p)).exists
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt p (J * Fintype.card (B × A))
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun a => (im a).eventually_tilt pos] with β b low
  obtain ⟨⟨_, unit⟩, h⟩ := h β b
  have ⟨ox, cx⟩ := (x β).cost_over_top_and_sys_eq_rels C.rich unit
  have ⟨oy, cy⟩ := (y β).cost_over_top_and_sys_eq_rels C.rich (g β (Classical.arbitrary _)).isUnit
  have o a := over_pairSys C.rich (matrixClass (e a β))
  refine ⟨_, fun i => ?_, (covers_pow (ε := 0) C.rich ox oy (.prod (s := univ) fun a _ => o a) (Nat.cast_nonneg (Fintype.card (B × A))) j fun M m Λ l => ?_).mono (by simpa only [add_zero])⟩
  · rw [pow_eq_prod_const]
    refine (C.size_prod fun _ => C.size_prod (s := η) fun a => C.cost_size_of_tiltedHeight_sys_le (o a) fun Λ l => ?_).mono (by rw [card_range, card_univ]; linarith) le_rfl
    simpa [cost_sys_pairSys_eq_graph C.rich, abs_of_nonneg l, InvertibleMatrixClass.tilt_one l] using le_of_abs_le (low a i Λ l)
  have gen : Generates C.k (fun a => g' β (π a) * e a β) fun b => (v β).1 * g β b := ⟨fun b a => if a ∈ {b} ×ˢ S b then 1 else 0,
    fun b a => by beta_reduce; split; exacts [Class.HasMap.one, Class.HasMap.zero], fun b => by simp only [mul_boole, sum_ite_mem, univ_inter, sum_product, sum_singleton, h]⟩
  grw [cx, cy, ← rels_unit_mul (v β), gen.cost_rels_le_of_generates, Cost.rels_comp, zero_mul, add_zero, ← card_univ, ← nsmul_eq_mul, sum_le_card_nsmul]
  intro a mem
  rw [← Cost.apply_graph_matrixClass, ← cost_sys_pairSys_eq_graph C.rich, ← mul_prod_erase _ _ mem]
  exact excess_le_mul C.rich (o a) (.prod fun a _ => o a) m l

theorem exists_imitation (δ) (u : (MvRationalFunctions 𝕂 ι)ˣ) : ∃ a : ℝ → Auto C.Φ, C.Im δ (fun β => matrixClass (a β)) u := (C.exists_im u δ 0 u (by simp)).imp fun _ => And.right

theorem exists_spanned (δ) (f : U.Finite) (n : U.Nonempty) : ∃ X, C.Spanned δ X U := by
  have := f.fintype; have := n.to_subtype
  choose a im using C.exists_imitation δ
  choose X s using fun β => exists_spans C.rich fun u : U => (a u β).1
  exact ⟨X, U, _, this, _, _, Subtype.range_coe, s, fun u => im u⟩

variable {C} in
theorem Spanned.below (y : C.Spanned δ Y V) (x : C.Spanned δ X U) (v) (h : ∀ y ∈ V, v * y ∈ U) : C.Below 0 Y X := by
  obtain ⟨B, _, _, g, u, rfl, y, i⟩ := y
  obtain ⟨B', _, ⟨b⟩, g', u', rfl, x, i'⟩ := x
  choose π e using Set.forall_mem_range.1 h
  obtain ⟨a, im⟩ := C.exists_imitation δ v
  exact C.below_of_sum (A := Unit) (δ := δ) y x a (π ·.1) (fun _ => univ) (e := fun b β => (g' β (π b.1))⁻¹ * (a β * g β b.1))
    (fun b => inv_mul_eq_one.2 (e b.1) ▸ (i' (π b.1)).inv.comp (im.comp (i b.1))) fun β _ => ⟨⟨b, Units.isUnit _⟩, by simp⟩

theorem size_jets (z : MvRationalFunctions 𝕂 ι) : ∃ c, ∀ (δ : Pos) {B : Type} [Fintype B] (g : B → τ → Qbar[X]), (∀ b, IsPoly Adm (g b) ∧ (Width.N τ).DegLe (g b) δ) →
    ∀ᶠ β in 𝓝[>] 0, ∀ i Λ, tiltedCostHeight (C.height i) Λ rfl (rels fun b => C.jet z β (g b)) ≤ δ * c := by
  obtain ⟨c, h⟩ := C.exists_size_kernel z
  refine ⟨3 * |c|, fun δ B _ g o => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT δ.2] with β ⟨p, thin⟩ i Λ
  have lo := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (δ / β))
  have hi := (le_div_iff₀ p).1 (Nat.floor_le (div_pos δ.2 p).le)
  refine (C.cost_apply_rels_jet_le_mul_kernel z (M := ⌊δ / β⌋₊ + 2) p (by simp) (o · |>.1) (o · |>.2) (by push_cast; linarith) _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((h _ (by positivity) _ (by positivity) i).tiltHt_le (abs_nonneg Λ)) (by positivity)).trans ?_
  grw [mul_zero, add_zero, mul_assoc _ _ c, mul_inv_cancel_left₀ (by positivity), ← mul_assoc δ.1]
  exact (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)).trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) (abs_nonneg c))

theorem exists_expansion (z : MvRationalFunctions 𝕂 ι) {n : τ → ℕ} (r : (Width.N τ).Ratio n δ) (j : ℕ) {f : τ → Qbar[X]} (p : IsPoly Adm f) (d : ∀ i, (f i).natDegree ≤ n i * (j + 1)) :
    ∃ g : ℕ → τ → Qbar[X], (∀ l, IsPoly Adm (g l) ∧ (Width.N τ).DegLe (g l) δ) ∧
      ∀ β > 0, C.jet z β f = ∑ l ∈ range (j + 1), C.jet z β (g l) * C.jet z β (fun i => .X ^ n i) ^ l := by
  induction j generalizing f with
  | zero => exact ⟨fun _ => f, fun _ => ⟨p, n, r, .of_forall (by simpa using d)⟩, by simp⟩
  | succ j ih =>
    have q := (IsMonic.X_pow (R := Adm) r).quo.poly p
    have m := (IsOper.cut n).poly p
    have x : IsPoly Adm fun i => .X ^ n i := .X_pow (.of_ratio r)
    obtain ⟨g, o, e⟩ := ih q fun i => by rw [Polynomial.natDegree_divByMonic _ (by simp)]; simpa [mul_add_one] using d i
    refine ⟨fun l => l.casesOn (fun i => f i %ₘ .X ^ n i) g, fun l => l.casesOn ⟨m, n, r, .of_forall fun _ => Polynomial.natDegree_le_of_degree_le (degree_cut_lt ..).le⟩ o,
      fun β b => ?_⟩
    rw [sum_range_succ']
    simp only [pow_succ, ← mul_assoc, ← sum_mul, ← e β b, pow_zero, mul_one, Nat.rec_zero, ← C.jet_mul z b q x, ← C.jet_add z b (q.mul x) m]
    simp only [mul_comm (_ /ₘ _), add_comm _ (_ %ₘ _), Polynomial.modByMonic_add_div]

def Dom (V U : Set (MvRationalFunctions 𝕂 ι)ˣ) : Prop := ∃ c, ∀ ⦃δ k X Y⦄, C.Spanned δ X (U ^ (k : ℕ)) → C.Spanned δ Y (V ^ k) → C.Below (δ * c) Y X

theorem exchange {G : Type*} [CommGroup G] (a b c v : G) {l j : ℕ} (h : l ≤ j) : (a ^ l * b ^ (j - l) * v)⁻¹ * ((a / b) ^ l * ((c / b) ^ j)⁻¹) * (c ^ j * v) = 1 := by
  rw [pow_sub _ h]; apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_pow, ofMul_div, ofMul_one]; module

theorem eq_sum_copies {Ω : Lin} [Tensor Ω] {α : Type} {S : Finset α} {σ} {Q : Auto Ω} {P y : α → Auto Ω} {G : α → Ω.Map Unit Unit} (g : Auto Ω)
    (e : Q.1 = ∑ l ∈ S, G l * P l) (i : ∀ l, Indep (y l).1.graph (perm σ (G l).graph)) :
    g.1 = ∑ l ∈ S, (y l).1 * (perm σ).onMap (G l) * ((y l)⁻¹ * Auto.copy σ (P l * Q⁻¹) * g).1 := by
  have one := congrArg (fun f => (perm σ).toHom.onEnd Unit (f * Q⁻¹.1) * g.1) e
  simp only [Units.mul_inv, _root_.map_one, one_mul, sum_mul, map_sum, mul_assoc (G _), map_mul _ (G _)] at one
  refine one.trans (sum_congr rfl fun l _ => ?_)
  have c : Commute (y l).1 ((perm σ).onMap (G l)) := commute_of_indep (by rw [← Hom.map_graph]; exact i l)
  rw [c.eq]; simp only [mul_assoc, Units.val_mul, Units.mul_inv_cancel_left]; rfl

theorem dom_insert {a b c : (MvRationalFunctions 𝕂 ι)ˣ} {q : 𝕂} (ma : a ∈ U) (mb : b ∈ U) (e : c = (a : MvRationalFunctions 𝕂 ι) + cst (ι := ι) q * b) : C.Dom (insert c U) U := by
  refine (C.size_jets (a / b : (MvRationalFunctions 𝕂 ι)ˣ)).imp fun s size δ k X Y ⟨B', _, ⟨b'⟩, g', u', eu', x, i'⟩ ⟨B, _, _, g, u, eu, y, i⟩ => ?_
  have r := ratio_rounding (τ := τ) δ.2
  obtain ⟨P, vp, ip⟩ := C.exists_im (a / b : (MvRationalFunctions 𝕂 ι)ˣ) δ 0 (a / b) (by simp)
  obtain ⟨Q, vq, iq⟩ := C.exists_im (a / b : (MvRationalFunctions 𝕂 ι)ˣ) δ q (c / b) (by simp [e, add_div])
  have poly j : IsPoly Adm fun i => (.X + .C (𝔢 q)) ^ ((rounding τ δ i).toNat * j) :=
    .pow (add_mem (by simp) (C_mem_powerRing.2 (by simp))) (by simpa only [mul_comm] using (Short.of_ratio r).mul j)
  choose f o expand using fun j => C.exists_expansion (a / b : (MvRationalFunctions 𝕂 ι)ˣ) r j (poly j) fun i => by rw [Polynomial.natDegree_pow_X_add_C]; gcongr; simp
  let F : Option (Fin (k + 1) × Fin (k + 1)) → τ → Qbar[X] := (·.elim (fun _ => 1) fun p => f p.1 p.2)
  choose G span using fun β => exists_spans C.rich fun p => C.jet (a / b : (MvRationalFunctions 𝕂 ι)ˣ) β (F p)
  choose σ indep both using fun β => (x β).mul (span β)
  have split (k : ℕ) : ∀ y ∈ insert c U ^ k, ∃ j : Fin (k + 1), ∃ v ∈ U ^ (k - j), y = c ^ j.1 * v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rintro _ ⟨y, m, d, rfl | n, rfl⟩ <;> obtain ⟨j, v, m', rfl⟩ := ih y m
      · exact ⟨j.succ, v, by simpa, by simp [pow_succ, mul_right_comm]⟩
      · exact ⟨j.castSucc, v * d, by rw [Fin.val_castSucc, Nat.sub_add_comm j.is_le]; exact Set.mul_mem_mul m' n, mul_assoc ..⟩
  choose j v mv eq using fun p => split k _ (eu ▸ Set.mem_range_self p)
  have (p : B × Fin (k + 1)) : a ^ min p.2.1 (j p.1) * b ^ (j p.1 - min p.2.1 (j p.1)) * v p.1 ∈ Set.range u' := by
    convert Set.mul_mem_mul (Set.mul_mem_mul (Set.pow_mem_pow ma) (Set.pow_mem_pow mb)) (mv p.1)
    rw [eu', ← pow_add, ← pow_add]; congr 1; have := (j p.1).2; lia
  choose π val using this
  refine (Below.trans (C.below_of_sum (δ := δ) (X := X * G) y both 1 (fun p => (π p, some (j p.1, p.2))) (fun p => Iic (j p))
    (e := fun p β => (g' β (π p))⁻¹ * Auto.copy (σ β) (P β ^ min p.2.1 (j p.1) * (Q β ^ (j p.1).1)⁻¹) * g β p.1) (fun p => ?_) fun β pos => ⟨⟨(b', none), ?_⟩, fun p => ?_⟩)
    (C.below_mul ?_)).mono (zero_add _).le
  · refine (((i' (π p)).inv.comp (((ip.pow (min p.2.1 (j p.1))).comp (iq.pow (j p.1)).inv).copy σ)).comp (i p.1)).congr ?_
    rw [val, eq]; exact exchange _ _ _ _ (min_le_right ..)
  · simp [F, C.jet_one _ pos]
  · have pow (j : ℕ) : (Q β).1 ^ j = C.jet (a / b : (MvRationalFunctions 𝕂 ι)ˣ) β fun i => (.X + .C (𝔢 q)) ^ ((rounding τ δ i).toNat * j) := by
      induction j with
      | zero => simp [C.jet_one _ pos]
      | succ j ih => rw [pow_succ, ih, vq β pos, ← C.jet_mul _ pos (poly j) (by simpa only [mul_one] using poly 1)]; simp only [mul_add_one, pow_add]
    rw [Pi.one_apply, Units.val_one, one_mul]; dsimp only
    refine eq_sum_copies (Q := Q β ^ (j p).1) (P := fun l : Fin (k + 1) => P β ^ min l.1 (j p)) (y := fun l => g' β (π (p, l))) (g β p) ?_
      fun l => indep β _ (some (j p, l))
    rw [Units.val_pow_eq_pow_val, pow, expand _ β pos, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic, sum_map]
    exact sum_congr rfl fun l m => by rw [min_eq_left (Fin.le_def.1 (mem_Iic.1 m)), Units.val_pow_eq_pow_val, vp β pos]; simp [F]
  filter_upwards [self_mem_nhdsWithin, size δ F (Option.rec ⟨.one, _, r, by simp [F]⟩ fun _ => o ..)] with β pos h i
  have ⟨ov, cost⟩ := (span β).cost_over_top_and_sys_eq_rels (b := none) C.rich (by simp [F, C.jet_one _ pos])
  exact C.cost_size_of_tiltedHeight_sys_le ov fun Λ _ => (cost _).trans_le (h i Λ)

theorem dom_of_subset (v) (h : ∀ y ∈ V, v * y ∈ U) : C.Dom V U := ⟨0, fun δ k X Y x y => (y.below x (v ^ k) fun y m =>
  Set.pow_subset_pow_left (s := {v} * V) (by simpa [Set.mul_subset_iff, -Set.singleton_mul]) (by simpa [mul_pow, -Set.singleton_mul] using Set.mul_mem_mul (Set.mem_singleton (v ^ k)) m)).mono (by simp)⟩

variable {C} in
protected theorem Dom.trans {T} (h : C.Dom T V) (k : C.Dom V U) (f : V.Finite) (n : V.Nonempty) : C.Dom T U :=
  ⟨h.choose + k.choose, fun δ j _ _ x y => have ⟨_, z⟩ := C.exists_spanned δ (U := V ^ j) (j.rec Set.finite_one fun _ h => h.mul f) n.pow
    mul_add δ.1 .. ▸ (h.choose_spec z y).trans (k.choose_spec x z)⟩

theorem dom_of_span {y : (MvRationalFunctions 𝕂 ι)ˣ} (f : U.Finite) (m : y.1 ∈ Submodule.span 𝕂 (Units.val '' U)) : C.Dom (insert y U) U := by
  obtain ⟨S, sub, q, e⟩ := (Submodule.mem_span_image_iff_exists_fun 𝕂).1 m
  clear m
  generalize (univ : Finset S) = T at e
  induction T using Finset.cons_induction generalizing y with
  | empty => exact (y.ne_zero e.symm).elim
  | cons b T _ ih =>
    rw [sum_cons, Algebra.smul_def] at e
    by_cases z : ∑ i ∈ T, q i • (i.1 : MvRationalFunctions 𝕂 ι) = 0
    · exact C.dom_insert (sub b.2) (sub b.2) (q := q b - 1) (by rw [← e, z, map_sub, _root_.map_one]; ring)
    refine .trans (.trans (C.dom_of_subset 1 ?_) (C.dom_insert (a := .mk0 _ z) (c := y) (.inl rfl) (.inr (sub b.2)) (e.symm.trans (add_comm ..))) ?_ ?_) (ih rfl) ?_ ?_ <;>
      simp +contextual [f]

theorem dom_of_subset_span (f : U.Finite) (n : U.Nonempty) (g : V.Finite) (h : ∀ y ∈ V, y.1 ∈ Submodule.span 𝕂 (Units.val '' U)) : C.Dom (V ∪ U) U := by
  induction V, g using Set.Finite.induction_on with
  | empty => exact C.dom_of_subset 1 (by simp)
  | insert _ g ih =>
    rw [Set.forall_mem_insert] at h; rw [Set.insert_union]
    exact (C.dom_of_span (g.union f) (Submodule.span_mono (Set.image_mono Set.subset_union_right) h.1)).trans (ih h.2) (g.union f) n.inr

theorem exists_small (f : U.Finite) (n : U.Nonempty) : ∃ c, ∀ δ, ∃ X, C.Spanned δ X U ∧ ∀ᶠ β in 𝓝[>] 0, ∀ i, (C.height i).Size (X β) (δ * c) 0 := by
  have := f.fintype; have := n.to_subtype
  choose c size using C.size_jets
  refine ⟨∑ u : U, c u.1, fun δ => ?_⟩
  have r := ratio_rounding (τ := τ) δ.2
  choose a val im using fun u : U => C.exists_im u.1 δ 0 u (by simp)
  choose X s using fun β => exists_spans C.rich fun u => (a u β).1
  refine ⟨X, ⟨U, _, this, _, _, Subtype.range_coe, s, im⟩, ?_⟩
  have o : ∀ b, IsPoly Adm (![fun _ => 1, fun i => .X ^ (rounding τ δ i).toNat] b) ∧ (Width.N τ).DegLe (![fun _ => 1, fun i => .X ^ (rounding τ δ i).toNat] b) δ := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨.one, _, r, by simp⟩, .X_pow (.of_ratio r), _, r, by simp⟩
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun u : U => size u.1 δ _ o] with β p h i
  have ⟨ov, cost⟩ := (s β).cost_over_top_and_sys_eq_rels C.rich (a this.some β).isUnit
  refine C.cost_size_of_tiltedHeight_sys_le ov fun Λ _ => ?_
  have le := (tiltedCostHeight (C.height i) Λ rfl).rels_comp (g := fun _ : Unit => 1) (fun _ => ()) fun u => (a u β).1
  simp only [one_mul] at le
  rw [rels_unit, (Lin.Map.injective_iff (1 : C.Φ.Map Unit Unit)).1 fun _ _ => id, Cost.const _ C.k.bot, zero_add] at le
  rw [cost, mul_sum]
  refine le.trans (sum_le_sum fun u _ => le_trans (C.cost_apply_graph_le_rels_jet _ p ?_ _) (h u i Λ))
  rw [val u β p, map_zero, map_zero, add_zero]

end Grand.FarCycle.Base
