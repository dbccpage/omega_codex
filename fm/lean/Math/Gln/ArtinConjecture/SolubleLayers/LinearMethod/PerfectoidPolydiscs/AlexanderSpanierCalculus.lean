import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FormCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AlexanderSpanier
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.AlexanderSpanierCochain₃
variable {𝕜 I X : Type} [NontriviallyNormedField 𝕜]
local notation "𝐀" => AlexanderSpanierCochain₃ X (Form.sign (𝕜 := 𝕜) (I := I))
attribute [-simp] AlgHom.coe_pow
variable {k m : ℤ}

theorem val_cons (φ : 𝐀) (x y l) : φ.val x (y :: l) = (cone x φ).val y l := rfl
theorem cone_sub (φ ψ : 𝐀) (x) : cone x (φ - ψ) = cone x φ - cone x ψ := rfl

def cst : Form 𝕜 I →ₐ[𝕜] 𝐀 := .ofLinearMap ⟨⟨fun a => of fun _ => a, fun _ _ => by ext x l; cases l <;> simp⟩,
  fun _ _ => by ext x l; cases l <;> simp⟩ rfl fun _ _ => by ext x l; cases l <;> simp [val_mul_cons]
theorem of_const (a : Form 𝕜 I) : (of fun _ => a : 𝐀) = cst a := rfl

theorem val_mul_cst (φ : 𝐀) (a x l) : (φ * cst a).val x l = φ.val x l * a := by
  rw [← of_const]; induction l generalizing φ x <;> simp_all [val_mul_cons]

theorem sign_pow {a : Form 𝕜 I} (h : a ∈ Form.deg k) (n : ℕ) : (Form.sign ^ n : Form 𝕜 I →ₐ[𝕜] _) a = (-1 : 𝕜) ^ (k * n) • a := by
  induction n <;> simp [*, pow_succ', Form.sign_of_deg h, mul_add, zpow_add₀, smul_smul]

def Hom (k : ℤ) (φ : 𝐀) : Prop := ∀ x l, φ.val x l ∈ Form.deg (k - l.length)

theorem recast {a : Form 𝕜 I} (h : a ∈ Form.deg k) (e : k = m := by simp only [List.length_cons, List.length_nil]; omega) : a ∈ Form.deg m := e ▸ h
theorem Hom.nil {φ : 𝐀} (h : Hom k φ) (x) : φ.val x [] ∈ Form.deg k := recast (h x [])
theorem Hom.cone {φ : 𝐀} (h : Hom k φ) (x) : Hom (k - 1) (cone x φ) := fun y l => recast (h x (y :: l))
theorem hom_of {f : X → Form 𝕜 I} (h : ∀ x, f x ∈ Form.deg k) : Hom k (of f) := fun x l => by cases l <;> simp [h]
theorem Hom.mul {φ ψ : 𝐀} (h : Hom k φ) (h' : Hom m ψ) : Hom (k + m) (φ * ψ) := fun x l => by
  induction l generalizing x φ k with
  | nil => exact recast (Form.deg_mul (h.nil x) (h'.nil x))
  | cons y l ih =>
    rw [val_mul_cons, sign_pow (h.nil x)]
    exact add_mem (recast (Form.deg_mul (Submodule.smul_mem _ _ (h.nil x)) (h' x _))) (recast (ih (h.cone x) y))
theorem Hom.δ {φ : 𝐀} (h : Hom k φ) : Hom (k + 1) (δ φ) := fun x l => by
  induction l generalizing x φ k with
  | nil => simp
  | cons y l ih => exact sub_mem (sub_mem (recast (h y l)) (recast (hom_of (fun _ => h.nil x) y l))) (recast (ih (h.cone x) y))

theorem Hom.mul_cst {φ : 𝐀} (h : Hom m φ) {a} (ha : a ∈ Form.deg k) : φ * cst a = (-1 : 𝕜) ^ (k * m) • (cst a * φ) := by
  ext x l
  rw [val_mul_cst, val_smul, ← of_const, val_of_mul, sign_pow ha, Form.deg_comm ha (h x l), smul_mul_assoc, smul_smul, mul_sub,
    zpow_sub₀ (by simp), div_eq_mul_inv, ← inv_zpow, inv_neg_one]

theorem Hom.cone_mul {φ : 𝐀} (h : Hom k φ) (ψ x) :
    AlexanderSpanierCochain₃.cone x (φ * ψ) = (-1 : 𝕜) ^ k • (cst (φ.val x []) * AlexanderSpanierCochain₃.cone x ψ) + AlexanderSpanierCochain₃.cone x φ * ψ := by
  rw [AlexanderSpanierCochain₃.cone_mul, of_const, Form.sign_of_deg (h.nil x), map_smul, smul_mul_assoc]

def cupAux (m : ℤ) (ψ : 𝐀) : List X → ℤ → 𝐀 → X → Form 𝕜 I
  | [], _, _, _ => 0
  | y :: l, k, φ, x => -((-1 : 𝕜) ^ ((k - 1) * m) • (cone x ψ * cone x φ).val y l + cupAux m ψ l (k - 1) (cone x φ) y)

def cup (k m : ℤ) (φ ψ : 𝐀) : 𝐀 := mk fun x l => cupAux m ψ l k φ x
theorem cup_nil (φ ψ : 𝐀) (x) : (cup k m φ ψ).val x [] = 0 := rfl
theorem cone_cup (φ ψ : 𝐀) (x) : cone x (cup k m φ ψ) = -((-1 : 𝕜) ^ ((k - 1) * m) • (cone x ψ * cone x φ) + cup (k - 1) m (cone x φ) ψ) := rfl
theorem cup_sub (φ φ' ψ : 𝐀) : cup k m (φ - φ') ψ = cup k m φ ψ - cup k m φ' ψ := by
  ext x l
  induction l generalizing x φ φ' k with
  | nil => simp [cup_nil]
  | cons y l ih => simp only [val_cons, cone_sub, cone_cup, val_neg, val_add, val_sub, ih, mul_sub, smul_sub]; abel
theorem cup_cst (a) (ψ : 𝐀) : cup k m (cst a) ψ = 0 := by
  have : cup (k - 1) m 0 ψ = 0 := by simpa using cup_sub (k := k - 1) (m := m) 0 0 ψ
  ext x (_ | ⟨y, l⟩)
  · rfl
  · rw [val_cons, cone_cup]; simp [← of_const, this]

def HasFinitelyManyValues {T : Type} (φ : T → 𝐀) (n : ℕ) : Prop := ∃ s : Set (Form 𝕜 I), s.Finite ∧ ∀ t x l, l.length = n → (φ t).val x l ∈ s

section
variable {T : Type} {φ ψ χ : T → AlexanderSpanierCochain₃ X (Form.sign (𝕜 := 𝕜) (I := I))} {n : ℕ}
theorem few_succ_iff_cone : HasFinitelyManyValues φ (n + 1) ↔ HasFinitelyManyValues (fun t : T × X => cone t.2 (φ t.1)) n := exists_congr fun _ => and_congr_right fun _ =>
  ⟨fun h t x l e => h _ _ _ (by simpa), fun h t x (y :: l) e => h (t, x) y l (by simpa using e)⟩
theorem HasFinitelyManyValues.fst : HasFinitelyManyValues φ n → HasFinitelyManyValues (fun t : T × X => φ t.1) n := fun ⟨s, f, h⟩ => ⟨s, f, fun t => h t.1⟩
theorem HasFinitelyManyValues.op (a : HasFinitelyManyValues φ n) (b : HasFinitelyManyValues ψ n) (f : _ → _ → _) (e : ∀ t x l, l.length = n → (χ t).val x l = f ((φ t).val x l) ((ψ t).val x l)) :
    HasFinitelyManyValues χ n :=
  let ⟨_, s, a⟩ := a; let ⟨_, t, b⟩ := b
  ⟨_, s.image2 f t, fun t x l h => ⟨_, a t x l h, _, b t x l h, (e t x l h).symm⟩⟩
theorem hasFinitelyManyValues_mul (a : ∀ n, HasFinitelyManyValues φ n) (b : ∀ n, HasFinitelyManyValues ψ n) (n) : HasFinitelyManyValues (fun t => φ t * ψ t) n := by
  induction n generalizing T with
  | zero => exact (a 0).op (b 0) (· * ·) (by simp)
  | succ n ih =>
    obtain ⟨_, f1, h1⟩ := a 0
    obtain ⟨_, f2, h2⟩ := few_succ_iff_cone.1 (b (n + 1))
    obtain ⟨_, f3, h3⟩ := ih (fun n => few_succ_iff_cone.1 (a (n + 1))) fun n => (b n).fst
    refine few_succ_iff_cone.2 ⟨_, ((f1.image (Form.sign ^ (n + 1) : Form 𝕜 I →ₐ[𝕜] _)).mul f2).add f3, ?_⟩
    rintro t x l rfl
    exact Set.add_mem_add (Set.mul_mem_mul ⟨_, h1 _ _ [] rfl, rfl⟩ (h2 t x l rfl)) (h3 t x l rfl)
theorem few_coboundary (a : ∀ n, HasFinitelyManyValues φ n) (n) : HasFinitelyManyValues (fun t => δ (φ t)) n := by
  induction n generalizing T with
  | zero => exact ⟨{0}, by simp⟩
  | succ n ih =>
    obtain ⟨_, f1, h1⟩ := a n
    obtain ⟨_, f2, h2⟩ := a 0
    obtain ⟨_, f3, h3⟩ := ih fun n => few_succ_iff_cone.1 (a (n + 1))
    exact few_succ_iff_cone.2 ⟨_, (f1.sub (f2.insert 0)).sub f3, fun t x l e =>
      Set.sub_mem_sub (Set.sub_mem_sub (h1 _ x l e) (by cases l <;> simp [h2])) (h3 t x l e)⟩
theorem few_cup_product (a : ∀ n, HasFinitelyManyValues φ n) (b : ∀ n, HasFinitelyManyValues ψ n) (n) : HasFinitelyManyValues (fun t => cup k m (φ t) (ψ t)) n := by
  induction n generalizing T k with
  | zero => exact ⟨{0}, by simp [cup_nil]⟩
  | succ n ih =>
    have a' (n) := few_succ_iff_cone.1 (a (n + 1))
    exact few_succ_iff_cone.2 ((hasFinitelyManyValues_mul (fun n => few_succ_iff_cone.1 (b (n + 1))) a' n).op (ih (k := k - 1) a' fun n => (b n).fst)
      (fun u v => -((-1 : 𝕜) ^ ((k - 1) * m) • u + v)) fun _ _ _ _ => rfl)
end

theorem few_of_mem_deg {φ : 𝐀} (h : φ ∈ deg Form.deg k) (n) : HasFinitelyManyValues (fun _ : Unit => φ) n := h.1.imp fun _ h => ⟨h.1, fun _ x l _ => h.2 x l⟩
theorem Hom.deg {φ : 𝐀} (h : Hom k φ) (f : ∀ n, HasFinitelyManyValues (fun _ : Unit => φ) n) : φ ∈ deg Form.deg k := by
  choose s f H using f
  refine ⟨⟨_, ((Set.finite_Iic k.toNat).biUnion fun n _ => f n).insert 0, fun x l => (lt_or_ge k.toNat l.length).imp (fun e => ?_)
    fun e => Set.mem_biUnion e (H _ () x l rfl)⟩, h⟩
  exact (Form.deg_neg (by omega)).le (h x l)
theorem deg_mul {φ ψ : 𝐀} (h : φ ∈ deg Form.deg k) (h' : ψ ∈ deg Form.deg m) : φ * ψ ∈ deg Form.deg (k + m) :=
  (Hom.mul h.2 h'.2).deg (hasFinitelyManyValues_mul (few_of_mem_deg h) (few_of_mem_deg h'))
theorem deg_δ {φ : 𝐀} (h : φ ∈ deg Form.deg k) : δ φ ∈ deg Form.deg (k + 1) := (Hom.δ h.2).deg (few_coboundary (few_of_mem_deg h))
theorem deg_cone {φ : 𝐀} (h : φ ∈ deg Form.deg k) (x) : cone x φ ∈ deg Form.deg (k - 1) := ⟨h.1.imp fun _ h => ⟨h.1, fun _ _ => h.2 _ _⟩, Hom.cone h.2 x⟩
theorem deg_of {f : X → Form 𝕜 I} (fin : (Set.range f).Finite) (h : ∀ x, f x ∈ Form.deg k) : (of f : 𝐀) ∈ deg Form.deg k :=
  ⟨⟨_, fin.insert 0, fun x l => by cases l <;> simp⟩, hom_of h⟩
theorem deg_cup {φ ψ : 𝐀} (h : φ ∈ deg Form.deg k) (h' : ψ ∈ deg Form.deg m) : cup k m φ ψ ∈ deg Form.deg (k + m - 1) := by
  refine Hom.deg (fun x l => ?_) (few_cup_product (few_of_mem_deg h) (few_of_mem_deg h'))
  induction l generalizing x φ k with
  | nil => exact zero_mem _
  | cons y l ih =>
    exact neg_mem (add_mem (Submodule.smul_mem _ _ (recast ((deg_mul (deg_cone h' x) (deg_cone h x)).2 y l))) (recast (ih (deg_cone h x) y)))

def HasSimplexValuesIn (U : Set X) (G : AddSubgroup (Form 𝕜 I)) (φ : 𝐀) : Prop := ∀ y ∈ U, ∀ l : List X, (∀ z ∈ l, z ∈ U) → φ.val y l ∈ G

variable {U V : Set X} {G G' G'' : AddSubgroup (Form 𝕜 I)}
theorem sign_mem {a} (h : a ∈ G) (k : ℤ) : (-1 : 𝕜) ^ k • a ∈ G := by rcases k.even_or_odd with e | e <;> simpa [e.neg_one_zpow]
theorem HasSimplexValuesIn.mono {φ : 𝐀} (h : HasSimplexValuesIn U G φ) (s : V ⊆ U) : HasSimplexValuesIn V G φ := fun y a l b => h y (s a) l fun z c => s (b z c)
theorem HasSimplexValuesIn.cone {φ : 𝐀} (h : HasSimplexValuesIn U G φ) {x} (hx : x ∈ U) : HasSimplexValuesIn U G (cone x φ) := fun _ a _ b => h x hx _ (List.forall_mem_cons.2 ⟨a, b⟩)
theorem on_of {f : X → Form 𝕜 I} (h : ∀ x ∈ U, f x ∈ G) : HasSimplexValuesIn U G (of f) := fun x a l _ => by cases l <;> simp [h x a]
theorem HasSimplexValuesIn.δ {φ : 𝐀} (h : HasSimplexValuesIn U G φ) : HasSimplexValuesIn U G (δ φ) := fun x a l b => by
  induction l generalizing x φ with
  | nil => simp
  | cons y l ih =>
    obtain ⟨b, c⟩ := List.forall_mem_cons.1 b
    exact sub_mem (sub_mem (h y b l c) (on_of (fun _ _ => h x a [] (by simp)) y b l c)) (ih (h.cone a) y b c)

variable (G G' G'') in
def IsSignStableMul : Prop := ∀ a ∈ G, Form.sign a ∈ G ∧ ∀ b ∈ G', a * b ∈ G''

theorem HasSimplexValuesIn.mul {φ ψ : 𝐀} (H : IsSignStableMul G G' G'') (h : HasSimplexValuesIn U G φ) (h' : HasSimplexValuesIn U G' ψ) : HasSimplexValuesIn U G'' (φ * ψ) := fun x a l b => by
  induction l generalizing x φ with
  | nil => exact (H _ (h x a _ b)).2 _ (h' x a _ b)
  | cons y l ih =>
    have c := List.forall_mem_cons.1 b
    rw [val_mul_cons, AlgHom.coe_pow]
    exact add_mem ((H _ (Set.MapsTo.iterate (fun a h => (H a h).1) _ (h x a [] (by simp)))).2 _ (h' x a _ b)) (ih (h.cone a) y c.1 c.2)
theorem HasSimplexValuesIn.cup {φ ψ : 𝐀} (H : IsSignStableMul G' G G'') (h : HasSimplexValuesIn U G φ) (h' : HasSimplexValuesIn U G' ψ) : HasSimplexValuesIn U G'' (cup k m φ ψ) := fun x a l b => by
  induction l generalizing x φ k with
  | nil => exact zero_mem _
  | cons y l ih =>
    have c := List.forall_mem_cons.1 b
    exact neg_mem (add_mem (sign_mem ((h'.cone a).mul H (h.cone a) y c.1 l c.2) _) (ih (h.cone a) y c.1 c.2))

section
variable [TopologicalSpace X] {x : X}
theorem mem_loc {φ : 𝐀} : φ ∈ loc x G ↔ ∀ᶠ U in (𝓝 x).smallSets, HasSimplexValuesIn U G φ := (eventually_smallSets' fun _ _ s h => HasSimplexValuesIn.mono h s).symm
theorem loc_mono {φ : 𝐀} (s : G ≤ G') : φ ∈ loc x G → φ ∈ loc x G' := fun ⟨U, u, h⟩ => ⟨U, u, fun y a l b => s (h y a l b)⟩
theorem loc_inf {φ : 𝐀} (h : φ ∈ loc x G) (h' : φ ∈ loc x G') : φ ∈ loc x (G ⊓ G') :=
  mem_loc.2 (((mem_loc.1 h).and (mem_loc.1 h')).mono fun _ h y a l b => ⟨h.1 y a l b, h.2 y a l b⟩)
theorem loc_top (φ : 𝐀) : φ ∈ loc x ⊤ := ⟨_, univ_mem, fun _ _ _ _ => trivial⟩
theorem loc_nil {φ : 𝐀} : φ ∈ loc x G → φ.val x [] ∈ G := fun ⟨_, u, h⟩ => h x (mem_of_mem_nhds u) _ (by simp)
theorem loc_of {f : X → Form 𝕜 I} (h : ∀ᶠ y in 𝓝 x, f y ∈ G) : (of f : 𝐀) ∈ loc x G := ⟨_, h, on_of fun _ => id⟩
theorem loc_cone {φ : 𝐀} : φ ∈ loc x G → cone x φ ∈ loc x G := fun ⟨U, u, h⟩ => ⟨U, u, HasSimplexValuesIn.cone h (mem_of_mem_nhds u)⟩
theorem loc_δ {φ : 𝐀} : φ ∈ loc x G → δ φ ∈ loc x G := fun ⟨U, u, h⟩ => ⟨U, u, HasSimplexValuesIn.δ h⟩
theorem loc_mul {φ ψ : 𝐀} (H : IsSignStableMul G G' G'') (h : φ ∈ loc x G) (h' : ψ ∈ loc x G') : φ * ψ ∈ loc x G'' :=
  mem_loc.2 (((mem_loc.1 h).and (mem_loc.1 h')).mono fun _ h => h.1.mul H h.2)
theorem loc_cup {φ ψ : 𝐀} (H : IsSignStableMul G' G G'') (h : φ ∈ loc x G) (h' : ψ ∈ loc x G') : cup k m φ ψ ∈ loc x G'' :=
  mem_loc.2 (((mem_loc.1 h).and (mem_loc.1 h')).mono fun _ h => h.1.cup H h.2)

theorem eventually_loc {T : Type} {F : Filter T} {y : T → X} {N : T → AddSubgroup (Form 𝕜 I)} {φ : 𝐀} (d : φ ∈ deg Form.deg k)
    (h : φ ∈ loc x G) (hy : Tendsto y F (𝓝 x)) (H : ∀ a ∈ G, ∀ᶠ t in F, a ∈ N t) : ∀ᶠ t in F, φ ∈ loc (y t) (N t) := by
  obtain ⟨s, f, m⟩ := d.1
  obtain ⟨U, u, h⟩ := h
  filter_upwards [hy.eventually (eventually_mem_nhds_iff.2 u), f.eventually_all.2 fun a _ => eventually_imp_distrib_left.2 (H a)] with t u H
  exact ⟨U, u, fun z a l b => H _ (m _ _) (h z a l b)⟩
end

variable [CompleteSpace 𝕜]

def tot : 𝐀 →ₗ[𝕜] 𝐀 := δ + vert Form.d
theorem val_tot (φ : 𝐀) (x l) : (tot φ).val x l = (δ φ).val x l + (-1 : 𝕜) ^ l.length • Form.d (φ.val x l) := rfl
theorem tot_nil (φ : 𝐀) (x) : (tot φ).val x [] = Form.d (φ.val x []) := by simp [val_tot]
theorem cone_tot (φ : 𝐀) (x) : cone x (tot φ) = φ - cst (φ.val x []) - tot (cone x φ) := by
  ext y l
  rw [val_cone, val_tot, val_cons, cone_δ]; simp [val_tot, of_const, pow_succ]; abel
theorem tot_cst (a) : tot (cst a : 𝐀) = cst (Form.d a) := by
  ext x (_ | ⟨y, l⟩)
  · exact tot_nil _ _
  · rw [val_cons, cone_tot]; simp [← of_const]

theorem tot_tot (φ : 𝐀) : tot (tot φ) = 0 := by
  ext x l
  induction l generalizing x φ with
  | nil => simp [tot_nil]
  | cons y l ih => rw [val_cons]; simp [cone_tot, tot_nil, tot_cst, ih]

theorem Hom.tot_mul {φ : 𝐀} (h : Hom k φ) (ψ) : tot (φ * ψ) = tot φ * ψ + (-1 : 𝕜) ^ k • (φ * tot ψ) := by
  ext x l
  induction l generalizing x φ ψ k with
  | nil => simp [tot_nil, Form.d_mul, Form.sign_of_deg (h.nil x)]
  | cons y l ih =>
    rw [val_cons, val_cons, cone_add, cone_smul, AlexanderSpanierCochain₃.cone_mul, of_const, tot_nil, Form.sign_of_deg (Form.deg_d (h.nil x))]
    simp only [cone_tot, h.cone_mul, map_add, map_smul, val_mul_nil, map_mul, mul_sub, sub_mul, smul_mul_assoc, val_add, val_sub, val_smul,
      ih (h.cone x), ih (φ := cst (φ.val x [])) (hom_of fun _ => h.nil x), tot_cst]
    rw [zpow_sub_one₀ (by simp), zpow_add_one₀ (by simp), inv_neg_one]
    rcases k.even_or_odd with e | e <;> rw [e.neg_one_zpow] <;> module

theorem Hom.tot_cup {φ ψ : 𝐀} (h : Hom k φ) (h' : Hom m ψ) : tot (cup k m φ ψ) =
    φ * ψ - (-1 : 𝕜) ^ (k * m) • (ψ * φ) - (cup (k + 1) m (tot φ) ψ + (-1 : 𝕜) ^ k • cup k (m + 1) φ (tot ψ)) := by
  ext x l
  induction l generalizing x φ k with
  | nil => simp [tot_nil, cup_nil, Form.deg_comm (h'.nil x) (h.nil x), mul_comm]
  | cons y l ih =>
    have n : (-1 : 𝕜) ≠ 0 := by simp
    rw [val_cons, val_cons]
    simp only [cone_sub, cone_add, cone_smul, cone_tot, cone_cup, h.cone_mul, h'.cone_mul, map_neg, map_add, map_smul, (h'.cone x).tot_mul,
      add_sub_cancel_right, sub_add_cancel, cup_sub, cup_cst, mul_sub, sub_mul, (h'.cone x).mul_cst (h.nil x), val_add, val_sub, val_smul,
      cup_nil, map_zero, val_neg, val_zero, ih (h.cone x), mul_add, mul_one, one_mul, zpow_add₀ n, zpow_sub₀ n, zpow_one]
    rcases k.even_or_odd with e | e <;> rcases m.even_or_odd with e' | e' <;> rcases (k * m).even_or_odd with o | o <;>
      simp only [o.neg_one_zpow, e.neg_one_zpow, e'.neg_one_zpow, div_neg, div_one] <;> module

theorem deg_tot {φ : 𝐀} (h : φ ∈ deg Form.deg k) : tot φ ∈ deg Form.deg (k + 1) :=
  add_mem (deg_δ h) (Hom.deg (fun x l => Submodule.smul_mem _ _ (recast (Form.deg_d (h.2 x l)) (by ring))) fun n =>
    (few_of_mem_deg h n).op (few_of_mem_deg h n) (fun a _ => (-1 : 𝕜) ^ n • Form.d a) (by rintro _ _ _ rfl; rfl))

theorem loc_vert [TopologicalSpace X] {x : X} {φ : 𝐀} (H : ∀ a ∈ G, Form.d a ∈ G') : φ ∈ loc x G → vert Form.d φ ∈ loc x G' :=
  fun ⟨U, u, h⟩ => ⟨U, u, fun y a l b => by simpa [vert] using sign_mem (H _ (h y a l b)) l.length⟩
theorem loc_tot [TopologicalSpace X] {x : X} {φ : 𝐀} (H : ∀ a ∈ G, Form.d a ∈ G) (h : φ ∈ loc x G) : tot φ ∈ loc x G :=
  add_mem (loc_δ h) (loc_vert H h)

end ArtinSoluble.L.BerkovichSpaces.AlexanderSpanierCochain₃
