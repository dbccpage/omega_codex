import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.Op.FiniteDomination
open Z.K (cob cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_neg cob_map cob_nil)
variable {I J A B : Type} [AddCommGroup A] [AddCommGroup B]

theorem faces {P : List I → Prop} (nil : P []) (cons : ∀ s, s ≠ [] → (∀ t : List I, t.length + 1 = s.length → P t) → P s) (s) : P s := by
  induction h : s.length generalizing s with
  | zero => rwa [List.length_eq_zero_iff.1 h]
  | succ n ih => exact cons s (by grind) fun t e => ih t (by omega)

def rc (z : A) (φ : List I → A → A) (s : List I) : A := (fun F s => φ s (cob F s))^[s.length] (fun _ => z) s

theorem rc_eq {z : A} {φ} {s : List I} (h : s ≠ []) : rc z φ s = φ s (cob (rc z φ) s) := by
  obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [rc, List.length_cons, Function.iterate_succ_apply']
  exact congrArg _ (cob_congr fun t _ e => by rw [rc, Nat.succ_injective e])

theorem rc_map (f : I → J) (e : A →ₗ[ℤ] B) {z z' φ φ'} (h0 : z' = e z) (h : ∀ x s y, φ' ((x :: s).map f) (e y) = e (φ (x :: s) y)) (s : List I) :
    rc z' φ' (s.map f) = e (rc z φ s) := by
  induction s using faces with
  | nil => exact h0
  | cons s n ih =>
    obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil n
    rw [rc_eq n, rc_eq (by simp), ← h, cob_map, map_cob]; exact congrArg _ (cob_congr fun t _ => ih t)

abbrev Ch (I : Type) : Type := List I →₀ ℤ
def dl (s : List I) : Ch I := .single s 1
def ex (f : List I → A) : Ch I →ₗ[ℤ] A := Finsupp.linearCombination ℤ f
def bd : Ch I →ₗ[ℤ] Ch I := ex (cob dl)
def mp (f : I → J) : Ch I →ₗ[ℤ] Ch J := ex fun s => dl (s.map f)
def cone (x : I) : Ch I →ₗ[ℤ] Ch I := ex fun s => dl (x :: s)

def sp (P : List I → Prop) (n : ℕ) : Submodule ℤ (Ch I) := Finsupp.supported ℤ ℤ {t | P t ∧ t.length = n}

variable {s : List I} {z : Ch I} {P Q : List I → Prop} {n : ℕ} {x : I} {f : I → J}

@[simp] theorem extend_delta (f : List I → A) : ex f (dl s) = f s := by simp [ex, dl]
@[simp] theorem boundary_delta : bd (dl s) = cob dl s := extend_delta _
@[simp] theorem map_delta₂ : mp f (dl s) = dl (s.map f) := extend_delta _
@[simp] theorem cone_delta : cone x (dl s) = dl (x :: s) := extend_delta _

theorem listChain_linearMap_ext (f g : Ch I →ₗ[ℤ] A) (h : ∀ s, f (dl s) = g (dl s)) (z) : f z = g z := LinearMap.congr_fun (by ext s; exact h s) z

theorem ex_congr {f g : List I → A} (h : ∀ t ∈ z.support, f t = g t) : ex f z = ex g z := by
  simp only [ex, Finsupp.linearCombination_apply]; exact Finsupp.sum_congr fun t m => by rw [h t m]
theorem ex_sub (f g : List I → A) : ex (fun s => f s - g s) z = ex f z - ex g z := listChain_linearMap_ext _ (ex f - ex g) (by simp) z
theorem ex_id : ex dl z = z := listChain_linearMap_ext _ .id (by simp) z
theorem map_ex (e : A →ₗ[ℤ] B) (f : List I → A) (z) : e (ex f z) = ex (fun s => e (f s)) z := listChain_linearMap_ext (e ∘ₗ ex f) _ (by simp) z
theorem ex_bd (f : List I → A) (z) : ex f (bd z) = ex (cob f) z := listChain_linearMap_ext (ex f ∘ₗ bd) _ (by simp [map_cob]) z
theorem bd_ex {F : List I → Ch J} (h : ∀ s, bd (F s) = cob F s) (z) : bd (ex F z) = ex F (bd z) := by simp only [map_ex bd, h, ex_bd]
theorem bd_mp : bd (mp f z) = mp f (bd z) := bd_ex (by simp [cob_map]) z
theorem mp_mp {K : Type} (g : J → K) : mp g (mp f z) = mp (fun x => g (f x)) z := listChain_linearMap_ext (mp g ∘ₗ mp f) _ (by simp [Function.comp_def]) z
theorem mp_id : mp (fun x => x) z = z := listChain_linearMap_ext _ .id (by simp) z
theorem mp_cone : mp f (cone x z) = cone (f x) (mp f z) := listChain_linearMap_ext (mp f ∘ₗ cone x) (cone _ ∘ₗ mp f) (by simp) z
theorem bd_cone (h : bd z = 0) : bd (cone x z) = z := by
  simpa [h] using listChain_linearMap_ext (bd ∘ₗ cone x) (.id - cone x ∘ₗ bd) (by simp [cob_cons, map_cob]) z

theorem delta_mem_span (h : P s) (l : s.length = n) : dl s ∈ sp P n := Finsupp.single_mem_supported _ _ ⟨h, l⟩
theorem ex_mem {S : Submodule ℤ A} {f : List I → A} (hz : z ∈ sp P n) (h : ∀ t, P t → t.length = n → f t ∈ S) : ex f z ∈ S :=
  S.sum_mem fun t m => S.smul_mem _ (h t (hz m).1 (hz m).2)
theorem chainSpan_mono {m} (hz : z ∈ sp P n) (h : ∀ t, P t → Q t) (e : n = m := by grind) : z ∈ sp Q m := fun t k => ⟨h t (hz k).1, (hz k).2.trans e⟩

def sd (c : List I → J) : List I → Ch J := rc (dl []) fun s => cone (c s)

variable {c : List I → J}

theorem sd_eq (h : s ≠ []) : sd c s = cone (c s) (cob (sd c) s) := rc_eq h

theorem bd_sd (s) : bd (sd c s) = cob (sd c) s := by
  induction s using faces with
  | nil => exact boundary_delta
  | cons s n ih => rw [sd_eq n, bd_cone]; rw [map_cob, cob_congr fun t _ => ih t]; exact cob_cob

theorem sd_mem (s) : sd c s ∈ sp (fun t => t = [] ∨ ∃ x ∈ s, ∀ y ∈ t, ∃ f ⊆ s, x ∈ f ∧ f.length ≤ s.length ∧ c f = y) s.length := by
  induction s using faces with
  | nil => exact delta_mem_span (.inl rfl) rfl
  | cons s n ih =>
    rw [sd_eq n, map_cob]
    refine cob_mem fun t sub l => ex_mem (ih t l) fun r h l' => delta_mem_span (.inr ?_) (by grind)
    obtain rfl | ⟨x, hx, h⟩ := h
    · exact (List.exists_mem_of_ne_nil s n).imp fun x hx => ⟨hx, List.forall_mem_singleton.2 ⟨s, by simp, hx, le_rfl, rfl⟩⟩
    · exact ⟨x, sub hx, List.forall_mem_cons.2 ⟨⟨s, by simp, sub hx, le_rfl, rfl⟩, fun y hy => (h y hy).imp (by grind)⟩⟩

theorem sd_mem' {K : Set J} (h : ∀ f ⊆ s, f ≠ [] → c f ∈ K) : sd c s ∈ sp (∀ y ∈ ·, y ∈ K) s.length := chainSpan_mono (sd_mem s) (by
  rintro t (rfl | ⟨x, -, k⟩) y hy
  · simp at hy
  · obtain ⟨f, a, b, -, rfl⟩ := k y hy; exact h f a (by grind))

theorem cob_swap (x y : I) (l r : List I) (F : List I → A)
    (h : ∀ a b : List I, a.length + b.length < l.length + r.length → F (a ++ x :: y :: b) = -F (a ++ y :: x :: b)) :
    cob F (l ++ x :: y :: r) = -cob F (l ++ y :: x :: r) := by
  induction l generalizing F with
  | nil =>
    have : cob (fun t => F (x :: y :: t)) r = cob (fun t => -F (y :: x :: t)) r := cob_congr fun t _ e => h [] t (by omega)
    simp only [List.nil_append, cob_cons, this, cob_neg]; abel
  | cons w l ih =>
    simp only [List.cons_append, cob_cons]
    rw [h l r (by simp), ih _ fun a b e => h (w :: a) b (by grind)]; abel

theorem sd_eq_zero (c : Set I → J) (h : ¬ s.Nodup) : sd (fun s => c {x | x ∈ s}) s = 0 := by
  have alt (x y : I) (l r : List I) : sd (fun s => c {x | x ∈ s}) (l ++ x :: y :: r) = -sd (fun s => c {x | x ∈ s}) (l ++ y :: x :: r) := by
    induction e : l.length + r.length using Nat.strong_induction_on generalizing l r with | _ n ih => ?_
    rw [sd_eq (by simp), cob_swap x y l r _ fun a b k => ih _ (e ▸ k) a b rfl, map_neg, sd_eq (by simp)]
    simp only [List.mem_append, List.mem_cons, or_left_comm]
  generalize sd _ = F at alt
  obtain ⟨x, h⟩ := not_forall_not.1 (List.nodup_iff_sublist.not.1 h)
  obtain ⟨r, p⟩ := h.exists_perm_append
  have z : F ([x, x] ++ r) = 0 := self_eq_neg.1 (alt x x [] r)
  generalize [x, x] ++ r = t at p z
  clear * - p z alt
  induction p generalizing F with
  | nil => exact z
  | cons w _ ih => exact ih (fun t => F (w :: t)) (fun x y l => alt x y (w :: l)) z
  | swap x y l => exact (alt y x [] l).trans (neg_eq_zero.2 z)
  | trans _ _ a b => exact a F alt (b F alt z)

def ht (F : List I → Ch I) : List I → Ch I := rc 0 fun s z => s.head?.elim 0 fun x => cone x (dl s - F s - z)

variable {F : List I → Ch I}

theorem ht_eq (h : s ≠ []) : ht F s = cone (s.head h) (dl s - F s - cob (ht F) s) := (rc_eq h).trans (by rw [List.head?_eq_some_head h]; rfl)

theorem bd_ht (h0 : F [] = dl []) (h : ∀ s, bd (F s) = cob F s) (s) : bd (ht F s) = dl s - F s - cob (ht F) s := by
  induction s using faces with
  | nil => simp [h0, show ht F [] = 0 from rfl]
  | cons s n ih => rw [ht_eq n, bd_cone]; rw [map_sub, map_cob, cob_congr fun t _ => ih t]; simp [cob_sub, h]

theorem ht_mem {K : Set I} (h : ∀ s : List I, (∀ y ∈ s, y ∈ K) → F s ∈ sp (∀ y ∈ ·, y ∈ K) s.length) (hs : ∀ y ∈ s, y ∈ K) :
    ht F s ∈ sp (∀ y ∈ ·, y ∈ K) (s.length + 1) := by
  induction s using faces with
  | nil => exact zero_mem _
  | cons s n ih =>
    rw [ht_eq n]
    exact ex_mem (P := (∀ y ∈ ·, y ∈ K)) (sub_mem (sub_mem (delta_mem_span hs rfl) (h s hs)) (cob_mem fun t a l => l ▸ ih t l fun y m => hs y (a m)))
      fun t a l => delta_mem_span (List.forall_mem_cons.2 ⟨hs _ (s.head_mem n), a⟩) (by simp [l])

variable {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V] {C K : Set V}

def bary (s : List V) : V := (s.length : ℝ)⁻¹ • s.sum

open Pointwise in
theorem bary_eq (h : Convex ℝ K) {s : List V} (hs : ∀ y ∈ s, y ∈ K) {x} (hx : x ∈ s) {r : ℝ} (hr : r ≤ (s.length : ℝ)⁻¹) :
    ∃ y ∈ K, r • x + (1 - r) • y = bary s := by
  classical
  have sum (t : List V) (ht : ∀ y ∈ t, y ∈ K) : t.sum ∈ (t.length : ℝ) • K := by
    induction t with
    | nil => exact ⟨x, hs x hx, by simp⟩
    | cons y t ih =>
      rw [List.length_cons, Nat.cast_succ, add_comm, h.add_smul zero_le_one (by positivity), one_smul]
      exact add_mem_add (ht y (by simp)) (ih (by grind))
  obtain ⟨w, hw, e⟩ := sum (s.erase x) fun y m => hs y (List.mem_of_mem_erase m)
  have l : (s.length : ℝ) = (s.erase x).length + 1 := mod_cast (List.length_erase_add_one hx).symm
  obtain ⟨y, hy, k⟩ := h.exists_mem_add_smul_eq (hs x hx) hw (sub_nonneg.2 hr) (by positivity : 0 ≤ (s.length : ℝ)⁻¹ * (s.erase x).length)
  rw [show (s.length : ℝ)⁻¹ - r + (s.length : ℝ)⁻¹ * (s.erase x).length = 1 - r by rw [l]; field_simp; ring] at k
  exact ⟨y, hy, by rw [k, bary, ← List.sum_erase hx, ← e]; module⟩

def Small (C : Set V) (S : Set V → Prop) (t : List V) : Prop := ∃ K ⊆ C, Convex ℝ K ∧ S K ∧ ∀ y ∈ t, y ∈ K

theorem sd_convex (h : Convex ℝ K) (s : List V) (hs : ∀ y ∈ s, y ∈ K) : sd bary s ∈ sp (∀ y ∈ ·, y ∈ K) s.length :=
  sd_mem' fun f a n => by simpa using bary_eq h (fun y m => hs y (a m)) (f.head_mem n) (r := 0) (by positivity)

theorem mesh {z : Ch V} {d : ℝ} (h : z ∈ sp (Small C fun K => ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ d) (n + 1)) :
    ex (sd bary) z ∈ sp (Small C fun K => ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ (1 - (n + 1 : ℝ)⁻¹) * d) (n + 1) := by
  refine ex_mem h fun s ⟨K, KC, cv, dm, hs⟩ l t m => ?_
  obtain ⟨rfl | ⟨x, hx, k⟩, l'⟩ := sd_mem s m
  · simp [l] at l'
  have r0 : 0 ≤ 1 - (n + 1 : ℝ)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp))
  refine ⟨⟨_, ?_, cv.affinity ((n + 1 : ℝ)⁻¹ • x) (1 - (n + 1 : ℝ)⁻¹), ?_, fun y hy => ?_⟩, l'.trans l⟩
  · exact image_subset_iff.2 fun y hy => KC (cv (hs x hx) hy (by positivity) r0 (by simp))
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg r0]; exact mul_le_mul_of_nonneg_left (dm a ha b hb) r0
  · obtain ⟨f, a, b, c, rfl⟩ := k y hy
    exact bary_eq cv (fun y m => hs y (a m)) b (inv_anti₀ (mod_cast List.length_pos_of_mem b) (mod_cast l ▸ c))

theorem acyclic (cv : Convex ℝ C) (ne : C.Nonempty) {S : Set V → Prop} (h : ∀ x ∈ C, ∃ W ∈ 𝓝 x, ∀ K ⊆ W, K.Nonempty → S K)
    {z : Ch V} (hz : z ∈ sp (Small C S) n) (cl : bd z = 0) : ∃ w ∈ sp (Small C S) (n + 1), bd w = z := by
  obtain ⟨x₀, h₀⟩ := ne
  have hw : cone x₀ z ∈ sp (∀ y ∈ ·, y ∈ C) (n + 1) := ex_mem hz fun t ⟨K, a, _, _, b⟩ l => delta_mem_span (by grind) (by simp [l])
  have e := bd_cone (x := x₀) cl
  generalize cone x₀ z = w at hw e
  have ev (t) (m : t ∈ w.support) : ∀ᶠ j : ℕ in atTop, (ex (sd bary) ^ j) (dl t) ∈ sp (Small C S) (n + 1) := by
    have cp := t.finite_toSet.isCompact_convexHull ℝ
    have sub := convexHull_min (s := {x | x ∈ t}) (hw m).1 cv
    choose W nb sm using h
    obtain ⟨δ, δ0, leb⟩ := lebesgue_number_lemma_of_metric cp (c := fun x : C => interior (W x x.2)) (fun _ => isOpen_interior)
      fun x hx => mem_iUnion.2 ⟨⟨x, sub hx⟩, mem_interior_iff_mem_nhds.2 (nb _ _)⟩
    obtain ⟨d, hd⟩ := Metric.isBounded_iff.1 cp.isBounded
    have it (j : ℕ) : (ex (sd bary) ^ j) (dl t) ∈
        sp (Small (convexHull ℝ {x | x ∈ t}) fun K => ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ (1 - (n + 1 : ℝ)⁻¹) ^ j * d) (n + 1) := by
      induction j with
      | zero => exact delta_mem_span ⟨_, le_rfl, convex_convexHull _ _, by simpa using hd, fun y m => subset_convexHull _ _ m⟩ (hw m).2
      | succ j ih => rw [pow_succ', pow_succ', mul_assoc]; exact mesh ih
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - (n + 1 : ℝ)⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ (by simp)))
      (sub_lt_self _ (by positivity))).mul_const d).eventually_lt_const (u := δ) (by simpa)] with j lt s m
    obtain ⟨⟨K, a, b, dm, hs⟩, l⟩ := it j m
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_eq_add_one l
    obtain ⟨i, hi⟩ := leb x (a (hs x hx))
    exact ⟨⟨K, a.trans sub, b, sm i i.2 K (fun y hy => interior_subset (hi ((dm y hy x (hs x hx)).trans_lt lt))) ⟨x, hs x hx⟩, hs⟩, l⟩
  obtain ⟨j, hj⟩ := (w.support.eventually_all.2 ev).exists
  replace hj : (ex (sd bary) ^ j) w ∈ sp (Small C S) (n + 1) := by
    rw [listChain_linearMap_ext (ex (sd bary) ^ j) (ex fun t => (ex (sd bary) ^ j) (dl t)) (by simp) w]
    exact Submodule.sum_mem _ fun t m => Submodule.smul_mem _ _ (hj t m)
  clear ev hw
  induction j generalizing z w with
  | zero => exact ⟨w, hj, e⟩
  | succ j ih =>
    obtain ⟨v, hv, k⟩ := ih (z := ex (sd bary) z) (ex_mem hz fun t ⟨K, a, b, c, d⟩ l => chainSpan_mono (sd_convex b t d) fun _ d => ⟨K, a, b, c, d⟩)
      (by rw [bd_ex bd_sd, cl, map_zero]) (ex (sd bary) w) (by rw [bd_ex bd_sd, e]) hj
    refine ⟨v + ex (ht (sd bary)) z, add_mem hv (ex_mem hz fun t ⟨K, a, b, c, d⟩ l => chainSpan_mono (ht_mem (sd_convex b) d) fun _ d => ⟨K, a, b, c, d⟩), ?_⟩
    rw [map_add, k, ← eq_sub_iff_add_eq']
    rw [map_ex bd, funext (bd_ht (F := sd (bary (V := V))) rfl bd_sd), ex_sub, ex_sub, ← ex_bd, cl, map_zero, sub_zero, ex_id]

variable {G 𝒜 : Type} [Group G] [MulAction G 𝒜]

open Pointwise in
theorem exists_pick (free : ∀ (γ : G) (a : 𝒜), γ • a = a → IsOfFinOrder γ → γ = 1) :
    ∃ c : 𝒜 → Set G → G, ∀ a S, S.Finite → S.Nonempty → c a S ∈ S ∧ ∀ γ : G, c (γ • a) (γ • S) = γ * c a S := by
  obtain ⟨r, r1, r2⟩ : ∃ r : 𝒜 × Set G → 𝒜 × Set G, (∀ (γ : G) z, r (γ • z) = r z) ∧ ∀ z, ∃ g : G, g • r z = z :=
    ⟨fun z => (Quotient.mk (MulAction.orbitRel G _) z).out, fun γ z => congrArg _ (Quotient.sound ⟨γ, rfl⟩),
      fun z => (MulAction.orbitRel G _).symm (Quotient.mk_out z)⟩
  choose g hg using r2
  refine ⟨fun a S => g (a, S) * Classical.epsilon (· ∈ (r (a, S)).2), fun a S fin ⟨x, hx⟩ => ⟨?_, fun γ => ?_⟩⟩
  · have e : g (a, S) • (r (a, S)).2 = S := congrArg Prod.snd (hg (a, S))
    exact e.le ⟨_, Classical.epsilon_spec (p := (· ∈ (r (a, S)).2)) ((e.ge hx).imp fun _ h => h.1), rfl⟩
  have fr (γ : G) (e : γ ∈ MulAction.stabilizer G (a, S)) : γ = 1 := free γ a (congrArg Prod.fst e)
    (finite_powers.1 ((fin.preimage (mul_left_injective x).injOn).subset (by
      rintro _ ⟨j, rfl⟩; exact (show γ ^ j • S = S from congrArg Prod.snd (pow_mem e j)).le ⟨x, hx, rfl⟩)))
  have := fr (γ⁻¹ * g (γ • (a, S)) * (g (a, S))⁻¹) (by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.2 (hg (a, S)).symm, ← r1 γ, hg, inv_smul_smul])
  rw [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at this
  dsimp only; rw [← Prod.smul_mk, r1, this, mul_assoc]

variable (G 𝒜) in
structure Dominated where
  P : 𝒜 → List G → Ch G
  T : Set (List G × 𝒜)
  fin : T.Finite
  nil : ∀ a, P a [] = dl []
  bd_eq : ∀ a s, bd (P a s) = cob (P a) s
  eqv : ∀ (γ : G) a s, P (γ • a) (s.map (γ * ·)) = mp (γ * ·) (P a s)
  mem : ∀ a s, P a s ∈ sp (fun t => ∃ γ : G, (t.map (γ * ·), γ • a) ∈ T) s.length

open Pointwise in
theorem dominated (free : ∀ (γ : G) (a : 𝒜), γ • a = a → IsOfFinOrder γ → γ = 1) (ρ : Representation ℝ G V) (cv : Convex ℝ C) (ne : C.Nonempty)
    (st : ∀ γ, ∀ x ∈ C, ρ γ x ∈ C) (O : 𝒜 → G → Set V) (eq : ∀ γ {a g}, ∀ x ∈ O a g, ρ γ x ∈ O (γ • a) (γ * g))
    (cov : ∀ a, ∀ x ∈ C, ∃ g, O a g ∈ 𝓝 x) (fin : {q : 𝒜 × G | ∃ x ∈ C, x ∈ O q.1 1 ∧ x ∈ O q.1 q.2}.Finite) : Nonempty (Dominated G 𝒜) := by
  classical
  let S (a) := sp (Small C fun K => K.Nonempty ∧ ∃ g, K ⊆ O a g)
  have mv (γ) {a n z} (h : z ∈ S a n) : mp (ρ γ) z ∈ S (γ • a) n := ex_mem h fun t ⟨K, a, b, ⟨n, g, c⟩, d⟩ l =>
    delta_mem_span ⟨ρ γ '' K, image_subset_iff.2 fun x m => st γ x (a m), b.linear_image _, ⟨n.image _, γ * g, image_subset_iff.2 fun x m => eq γ x (c m)⟩,
      List.forall_mem_map.2 fun x m => ⟨x, d x m, rfl⟩⟩ (by simpa)
  choose! fill f1 f2 using fun a n z (h : z ∈ S a n) => acyclic cv ne (S := fun K => K.Nonempty ∧ ∃ g, K ⊆ O a g)
    (fun x hx => let ⟨g, h⟩ := cov a x hx; ⟨_, h, fun K a b => ⟨b, g, a⟩⟩) h
  obtain ⟨F, F0, Fe, hF⟩ : ∃ F : 𝒜 → List G → Ch V, (∀ a, F a [] = dl []) ∧ (∀ γ a s, F (γ • a) (s.map (γ * ·)) = mp (ρ γ) (F a s)) ∧
      ∀ a s, F a s ∈ S a s.length ∧ bd (F a s) = cob (F a) s := by
    let φ (a : 𝒜) (s : List G) (z : Ch V) := mp (ρ (s.headD 1)) (fill ((s.headD 1)⁻¹ • a) (s.length - 1) (mp (ρ (s.headD 1)⁻¹) z))
    refine ⟨fun a => rc (dl []) (φ a), fun _ => rfl, fun γ a => rc_map _ _ (by simp) (by simp [φ, mp_mp, mul_smul, Module.End.coe_mul, Function.comp_def]), fun a s => ?_⟩
    dsimp only
    induction s using faces with
    | nil =>
      obtain ⟨x, hx⟩ := ne
      exact ⟨delta_mem_span ⟨{x}, by simpa, convex_singleton x, by simpa using (cov a x hx).imp fun _ => mem_of_mem_nhds⟩ rfl, boundary_delta⟩
    | cons s n ih =>
      have m : cob (rc (dl []) (φ a)) s ∈ S a (s.length - 1) := cob_mem fun t _ l => l ▸ (ih t l).1
      have c : bd (mp (ρ (s.headD 1)⁻¹) (cob (rc (dl []) (φ a)) s)) = 0 := by rw [bd_mp, map_cob bd, cob_congr fun t _ l => (ih t l).2]; simp
      have k := mv (s.headD 1) (f1 _ _ _ (mv _ m) c)
      rw [smul_inv_smul, Nat.sub_add_cancel (List.length_pos_iff.2 n)] at k
      rw [rc_eq n]
      exact ⟨k, by rw [bd_mp, f2 _ _ _ (mv _ m) c]; simp [mp_mp, mp_id]⟩
  obtain ⟨D, hD⟩ : ∃ D : Finset (𝒜 × G), ∀ {a g h}, ∀ x ∈ C, x ∈ O a g → x ∈ O a h → (g⁻¹ • a, g⁻¹ * h) ∈ D :=
    ⟨fin.toFinset, @fun a g h x c u v => fin.mem_toFinset.2 ⟨_, st g⁻¹ x c, inv_mul_cancel g ▸ eq g⁻¹ x u, eq g⁻¹ x v⟩⟩
  obtain ⟨c, hc⟩ := exists_pick free
  obtain ⟨v, hv⟩ : ∃ v : 𝒜 → V → G, ∀ a, ∀ x ∈ C, x ∈ O a (v a x) ∧ ∀ γ, v (γ • a) (ρ γ x) = γ * v a x := by
    refine ⟨fun a x => c a {g | x ∈ O a g}, fun a x hx => ?_⟩
    obtain ⟨g, hg⟩ := (cov a x hx).imp fun _ => mem_of_mem_nhds
    refine (hc a {g | x ∈ O a g} ((D.finite_toSet.image (g * ·.2)).subset fun h m => ⟨_, hD x hx hg m, by simp⟩) ⟨g, hg⟩).imp id
      fun h γ => Eq.trans (congrArg _ (ext fun g => ?_)) (h γ)
    rw [mem_smul_set_iff_inv_smul_mem]
    exact ⟨fun h => by simpa using eq γ⁻¹ _ h, fun h => by simpa using eq γ _ h⟩
  let N := D.image Prod.snd
  refine ⟨fun a s => ex (sd fun t => c a {x | x ∈ t}) (mp (v a) (F a s)), _,
    ((List.finite_length_le N N.card).image (List.map Subtype.val)).prod (D.finite_toSet.image Prod.fst), fun a => by simp [F0]; rfl,
    fun a s => by rw [bd_ex bd_sd, bd_mp, (hF a s).2, map_cob, map_cob], fun γ a s => ?_, fun a s => ?_⟩
  · rw [Fe, mp_mp, mp, map_ex, mp.eq_1 (v a), map_ex, map_ex]
    refine ex_congr fun t m => ?_
    obtain ⟨K, KC, -, -, ht⟩ := ((hF a s).1 m).1
    simp only [extend_delta]
    rw [show t.map (fun x => v (γ • a) (ρ γ x)) = (t.map (v a)).map (γ * ·) by simpa using fun x m => (hv a x (KC (ht x m))).2 γ]
    refine rc_map _ _ (by simp) (fun x s y => ?_) _
    rw [mp_cone, ← (hc a _ (x :: s).finite_toSet ⟨x, by simp⟩).2]; simp only [List.mem_map]; rfl
  rw [mp, map_ex]
  refine ex_mem (hF a s).1 fun t ⟨K, KC, _, ⟨⟨x, hx⟩, g, KO⟩, ht⟩ l => ?_
  rw [extend_delta]
  by_cases nd : (t.map (v a)).Nodup; swap
  · rw [sd_eq_zero _ nd]; exact zero_mem _
  have inN : ∀ h ∈ t.map (v a), g⁻¹ * h ∈ N := List.forall_mem_map.2 fun x m =>
    Finset.mem_image_of_mem _ (hD x (KC (ht x m)) (KO (ht x m)) (hv a x (KC (ht x m))).1)
  intro r m
  obtain ⟨r1, r2⟩ := sd_mem' (K := {h | g⁻¹ * h ∈ N}) (fun f sub n => inN _ (sub (hc a _ f.finite_toSet (List.exists_mem_of_ne_nil f n)).1)) m
  refine ⟨⟨g⁻¹, ⟨r.pmap (fun h m => ⟨g⁻¹ * h, m⟩) r1, ?_, by simp [List.map_pmap]⟩, _, hD x (KC hx) (KO hx) (KO hx), rfl⟩, by simp [r2, l]⟩
  rw [mem_setOf_eq, List.length_pmap, r2, ← List.toFinset_card_of_nodup nd]
  exact Finset.card_le_card_of_injOn (g⁻¹ * ·) (fun h m => inN h (List.mem_toFinset.1 m)) (mul_right_injective _).injOn

end ArtinSoluble.L.Op.FiniteDomination
