import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.KoszulAlgebra
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.SmoothFunctions

noncomputable section
open Filter Topology Set

namespace ArtinSoluble.Z.K.DolbeaultComparison

variable {V I ι X : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] {O : Set V} {z : V} {n : ℕ} {l : List (I ⊕ V)}
  {σ a : I × ι → SmoothFunctionRing V} {c c' : List (I × ι) → SmoothFunctionRing V} {y y' : List (I ⊕ V) → SmoothFunctionRing V} {f : SmoothFunctionRing V} {x : I}

def stp (y : List (I ⊕ V) → SmoothFunctionRing V) (l : List (I ⊕ V)) : SmoothFunctionRing V := if ∀ x ∈ l, x.isLeft then y l.tail else koszulCoboundary₂ (tot db) y l

def stair (σ : I × ι → SmoothFunctionRing V) : ℕ → (List (I × ι) → SmoothFunctionRing V) → List (I ⊕ V) → SmoothFunctionRing V
  | 0, c, _ => c []
  | n + 1, c, l => (fv l).elim 0 fun x => ∑ k, σ (x, k) * stp (fun t => stair σ n (fun s => c ((x, k) :: s)) t) l

theorem stair_none (h : fv l = none) : stair σ (n + 1) c l = 0 := by rw [stair, h]; rfl
theorem stair_some (h : fv l = some x) :
    stair σ (n + 1) c l = ∑ k, σ (x, k) * stp (fun t => stair σ n (fun s => c ((x, k) :: s)) t) l := by rw [stair, h]; rfl

theorem staircaseStep_add : stp (fun t => y t + y' t) l = stp y l + stp y' l := by unfold stp; split_ifs; exacts [rfl, koszulDifferential_add₂]
theorem staircaseStep_sub : stp (fun t => y t - y' t) l = stp y l - stp y' l := by unfold stp; split_ifs; exacts [rfl, koszulDifferential_sub₂]
theorem staircaseStep_smul (r : ℂ) : stp (fun t => r • y t) l = r • stp y l := by unfold stp; split_ifs; exacts [rfl, koszulDifferential_smul₂ r]

variable (σ n l) in
def staircaseLinearMap : (List (I × ι) → SmoothFunctionRing V) →ₗ[ℂ] SmoothFunctionRing V where
  toFun c := stair σ n c l
  map_add' c c' := by
    rw [Pi.add_def]
    induction n generalizing c c' l with
    | zero => rfl
    | succ n ih => cases h : fv l <;> simp [stair, h, ih, staircaseStep_add, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    rw [Pi.smul_def]
    induction n generalizing c l with
    | zero => rfl
    | succ n ih => cases h : fv l <;> simp [stair, h, ih, staircaseStep_smul, Finset.smul_sum]

@[simp] theorem staircaseLinearMap_apply : staircaseLinearMap n l σ c = stair σ n c l := rfl

theorem staircaseStep_mem {S : Submodule ℂ (SmoothFunctionRing V)} (hS : ∀ v, ∀ f ∈ S, db v f ∈ S) (h : ∀ t ⊆ l, t.length = l.length - 1 → y t ∈ S) : stp y l ∈ S := by
  unfold stp; split_ifs
  exacts [h _ l.tail_subset (by simp), koszulDifferential_mem fun x t a b _ => tot_mem hS x (h t a (by omega))]

theorem stair_mem (S : List (I × ι) → Submodule ℂ (SmoothFunctionRing V)) (hS : ∀ s v, ∀ f ∈ S s, db v f ∈ S s)
    (mul : ∀ i s, ∀ f ∈ S (s ++ [i]), σ i * f ∈ S s) (h : ∀ s, s.length = n → c s ∈ S s) : stair σ n c l ∈ S [] := by
  induction n generalizing c l S with
  | zero => exact h [] rfl
  | succ n ih =>
    obtain e | ⟨x, e⟩ := (fv l).eq_none_or_eq_some
    · simp [stair_none e]
    rw [stair_some e]
    exact sum_mem fun k _ => mul _ _ _ (staircaseStep_mem (hS _) fun t _ _ =>
      ih (fun s => S ((x, k) :: s)) (fun _ => hS _) (fun i s => mul i (_ :: s)) fun s e => h _ (by simpa))

theorem isOpen_meet {U : X → Set V} (h : ∀ i, IsOpen (U i)) (s) : IsOpen (meet U s) := by
  induction s <;> simp [IsOpen.inter, *]

abbrev supp (σ : X → SmoothFunctionRing V) (s : List X) : Set V := meet (fun i => tsupport (σ i)) s

theorem isClosed_supp (σ : X → SmoothFunctionRing V) (s) : IsClosed (supp σ s) := by
  induction s with
  | nil => simp
  | cons i s h => rw [supp, meet_cons]; exact (isClosed_tsupport _).inter h

theorem stair_congr (hO : IsOpen O) (h : ∀ s, s.length = n → ∀ z ∈ O, z ∈ supp σ s → c s z = c' s z) (hz : z ∈ O) :
    stair σ n c l z = stair σ n c' l z := by
  have := stair_mem (σ := σ) (l := l) (c := c - c') (fun s => van (O ∩ meet (fun i => Function.support (σ i)) s))
    (fun s => wd_van (hO.inter (isOpen_meet (fun i => (σ i).cont.isOpen_support) s)))
    (fun i s f h z hz => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => h z ⟨hz.1, List.forall_mem_append.2 ⟨hz.2, by simpa using! n⟩⟩))
    (fun s e => sub_van.2 fun z hz => h s e z hz.1 fun i hi => subset_closure (hz.2 i hi)) z (by simpa)
  rwa [← staircaseLinearMap_apply, map_sub, SmoothFunctionRing.sub_apply, sub_eq_zero] at this

theorem stair_map (T : SmoothFunctionRing V →ₐ[ℂ] SmoothFunctionRing V) (g : I → I) (A : V → V) (hT : ∀ v f, T (db v f) = db (A v) (T f))
    (hσ : ∀ x k, T (σ (x, k)) = σ (g x, k)) (h : ∀ s, T (c s) = c' (s.map (Prod.map g id))) :
    T (stair σ n c l) = stair σ n c' (l.map (Sum.map g A)) := by
  induction n generalizing c c' l with
  | zero => exact h []
  | succ n ih =>
    rw [stair, stair, firstInl_map]
    obtain _ | x := fv l
    · exact map_zero T
    refine (map_sum T _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    have := fun l => ih (l := l) (c := fun s => c ((x, k) :: s)) (c' := fun s => c' ((g x, k) :: s)) fun s => h _
    simp only [map_mul, hσ, stp, List.forall_mem_map, Sum.isLeft_map, koszulDifferential_map, ← List.map_tail, ← this]
    split_ifs
    · rfl
    · exact congrArg _ (map_koszulDifferential T.toLinearMap (by rintro (_ | v) t; exacts [rfl, hT _ _]))

theorem staircaseStep_congr (hO : IsOpen O) (h : ∀ t ⊆ l, t.length = l.length - 1 → ∀ z ∈ O, y t z = y' t z) : ∀ z ∈ O, stp y l z = stp y' l z := by
  rw [← sub_van, ← staircaseStep_sub]; exact staircaseStep_mem (wd_van hO) fun t a b => sub_van.2 (h t a b)

theorem koszulDiff_total_mul_of_dbar_eq_zero (h : ∀ v, .inr v ∈ l → db v f z = 0) : koszulCoboundary₂ (tot db) (fun t => f * y t) l z = f z * koszulCoboundary₂ (tot db) y l z := by
  induction l generalizing y with
  | nil => simp [koszulCoboundary₂]
  | cons x l ih =>
    rw [koszulCoboundary₂, koszulCoboundary₂, SmoothFunctionRing.sub_apply, ih fun v m => h v (.tail _ m), SmoothFunctionRing.sub_apply, mul_sub]
    obtain _ | v := x
    · rfl
    · simp [wd_mul, h v (.head _)]

theorem staircaseStep_mul_of_dbar_eq_zero (h : ∀ v, db v f z = 0) : stp (fun t => f * y t) l z = f z * stp y l z := by
  unfold stp; split_ifs; exacts [rfl, koszulDiff_total_mul_of_dbar_eq_zero fun v _ => h v]

theorem stair_mul (hO : IsOpen O) (h : ∀ z ∈ O, ∀ v, db v f z = 0) (hz : z ∈ O) :
    stair σ n (fun s => f * c s) l z = (f * stair σ n c l) z := by
  induction n generalizing c l z with
  | zero => rfl
  | succ n ih =>
    obtain e | ⟨x, e⟩ := (fv l).eq_none_or_eq_some
    · simp [stair_none e]
    simp only [stair_some e, SmoothFunctionRing.sum_apply, SmoothFunctionRing.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [staircaseStep_congr hO (fun t _ _ z hz => ih hz) z hz, staircaseStep_mul_of_dbar_eq_zero (h z hz), mul_left_comm]

abbrev kos (a : X → SmoothFunctionRing V) := koszulCoboundary₂ fun i => LinearMap.mulLeft ℂ (a i)

theorem kos_one {c : List X → SmoothFunctionRing V} {s} : kos 1 c s z = cob (c · z) s := by
  simp only [kos, Pi.one_apply, LinearMap.mulLeft_one, ← Module.End.one_eq_id, koszulDifferential_one_eq_coboundary]; exact map_cob (ev z) _ _

theorem stair_kos (hO : IsOpen O) (ha : ∀ i, ∀ z ∈ O, ∀ v, db v (a i) z = 0)
    (one : ∀ x, .inl x ∈ l → ∀ z ∈ O, ∑ k, σ (x, k) z * a (x, k) z = 1)
    (hol : ∀ s, s.length = n → ∀ z ∈ O, z ∈ supp σ s → ∀ v, db v (c s) z = 0) (hl : l.length = n + 1) (hz : z ∈ O) :
    stair σ (n + 1) (kos a c) l z = koszulCoboundary₂ (tot db) (stair σ n c) l z := by
  induction n generalizing c l z O with
  | zero =>
    obtain ⟨x | v, rfl⟩ := List.length_eq_one_iff.1 hl
    · simp [stair, stp, koszulCoboundary₂, ← mul_assoc, ← Finset.sum_mul, one x (.head _) z hz]
    · simp [stair, koszulCoboundary₂, hol [] rfl z hz]
  | succ n ih =>
    obtain e | ⟨x, e⟩ := (fv l).eq_none_or_eq_some
    · rw [stair_none e, koszulDifferential_congr fun t h _ => stair_none (fv_eq_none_of_subset e h), koszulDifferential_zero]
    have : ∀ k, σ (x, k) z * stp (fun t => stair σ (n + 1) (fun s => kos a c ((x, k) :: s)) t) l z =
        σ (x, k) z * stp (fun t => a (x, k) * stair σ (n + 1) c t - koszulCoboundary₂ (tot db) (stair σ n fun s => c ((x, k) :: s)) t) l z := fun k => by
      have o := hO.inter (σ (x, k)).cont.isOpen_support
      refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun h => staircaseStep_congr o (fun t ht len z hz => ?_) z ⟨hz, h⟩)
      rw [SmoothFunctionRing.sub_apply, ← stair_mul hO (ha _) hz.1, ← ih o (fun i z hz => ha i z hz.1) (fun x m z hz => one x (ht m) z hz.1)
        (fun s e z hz m => hol _ (by simpa) z hz.1 (List.forall_mem_cons.2 ⟨subset_closure hz.2, m⟩)) (by omega) hz]
      exact congr($((staircaseLinearMap (n + 1) t σ).map_sub (fun s => a (x, k) * c s) (kos a fun s => c ((x, k) :: s))) z)
    rw [stair_some e]
    simp only [SmoothFunctionRing.sum_apply, SmoothFunctionRing.mul_apply, this, staircaseStep_sub, SmoothFunctionRing.sub_apply, staircaseStep_mul_of_dbar_eq_zero (ha _ z hz), mul_sub, Finset.sum_sub_distrib,
      ← mul_assoc, ← Finset.sum_mul, one x (inl_mem_of_firstInl_eq e) z hz, one_mul]
    unfold stp; split_ifs with h
    swap
    · simp [koszulDifferential_koszulDifferential (tot_comm (D := db (V := V)) wd_comm)]
    obtain _ | ⟨x | v, l⟩ := l
    · cases e
    swap
    · cases h _ (.head _)
    cases e
    rw [koszulCoboundary₂, koszulDifferential_congr (c := fun t => stair σ (n + 1) c (.inl x :: t))
      (c' := fun t => ∑ k, σ (x, k) * stair σ n (fun s => c ((x, k) :: s)) t) fun t ht _ => Finset.sum_congr rfl fun k _ =>
        congrArg _ (if_pos fun y m => h y (List.cons_subset_cons _ ht m)), koszulDiff_sum, SmoothFunctionRing.sub_apply, SmoothFunctionRing.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (koszulDiff_total_mul_of_dbar_eq_zero fun v m => by cases h _ (.tail _ m)).symm)

theorem sum_cons (F : (Fin (n + 1) → ι) → ℂ) : ∑ f, F f = ∑ k, ∑ f, F (Fin.cons k f) := by
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]; rfl

theorem stair_head (x : Fin n → I) : stair σ n c ((List.ofFn x).map .inl) z =
    ∑ f : Fin n → ι, c (.ofFn fun i => (x i, f i)) z * ∏ i, σ (x i, f i) z := by
  induction n generalizing c with
  | zero => simp [stair]
  | succ n ih =>
    have : ∀ y : List (I ⊕ V) → SmoothFunctionRing V, stp y ((List.ofFn x).map .inl) = y ((List.ofFn fun i : Fin n => x i.succ).map .inl) := fun y => by
      rw [stp, if_pos, List.ofFn_succ]; exacts [rfl, List.forall_mem_map.2 fun _ _ => rfl]
    rw [stair_some (x := x 0) (by simp), sum_cons]
    simp only [this, SmoothFunctionRing.sum_apply, SmoothFunctionRing.mul_apply, ih]
    simp [Finset.mul_sum, Fin.prod_univ_succ, mul_left_comm]

def jac (e : Fin n → V) (τ : Fin n → SmoothFunctionRing V) : SmoothFunctionRing V := (Matrix.of fun k j => db (e j) (τ k)).det

theorem jac_apply (e : Fin n → V) (τ) : jac e τ z = (Matrix.of fun k j => db (e j) (τ k) z).det := (ev z).map_det _

def res (e : Fin n → V) (σ : ι → SmoothFunctionRing V) (c : List ι → V → ℂ) (z : V) : ℂ := ∑ f : Fin n → ι, c (.ofFn f) z * jac e (fun i => σ (f i)) z

theorem wd_tsupport {r v} (h : z ∉ tsupport f) : wd r v f z = 0 := wd_of_const (c' := 0) (notMem_tsupport_iff_eventuallyEq.1 h)

theorem res_congr {e : Fin n → V} {σ : ι → SmoothFunctionRing V} {c c' : List ι → V → ℂ} (h : ∀ s, s.length = n → z ∈ supp σ s → c s z = c' s z) :
    res e σ c z = res e σ c' z :=
  Finset.sum_congr rfl fun f _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun n => h _ (by simp) (List.forall_mem_ofFn_iff.2
    fun i => by_contra fun h => n (by rw [jac_apply]; exact Matrix.det_eq_zero_of_row_eq_zero i fun _ => wd_tsupport h)))

variable (σ x n c) in
def foot (l : List V) : SmoothFunctionRing V := koszulCoboundary₂ (tot db) (stair σ n c) (.inl x :: l.map .inr)

theorem foot_succ (l : List V) : foot (n + 1) σ c x l = -koszulCoboundary₂ db (fun t => stair σ (n + 1) c (.inl x :: t.map .inr)) l := by
  rw [foot, koszulCoboundary₂, stair_none fv_inr_eq, map_zero, zero_sub, koszulDifferential_map]; rfl

theorem foot_eq (e : Fin n → V) (hol : ∀ s, s.length = n → z ∈ supp σ s → ∀ v, db v (c s) z = 0) :
    foot n σ c x (.ofFn e) z = (-1) ^ n * res e (fun k => σ (x, k)) (fun s => c (s.map (x, ·))) z := by
  induction n generalizing c with
  | zero => simp [foot, koszulCoboundary₂, stair, res, jac]
  | succ n ih =>
    have : ∀ t : List V, stair σ (n + 1) c (.inl x :: t.map .inr) = ∑ k, σ (x, k) * foot n σ (fun s => c ((x, k) :: s)) x t :=
      fun t => Finset.sum_congr rfl fun k _ => congrArg _ (by
        obtain _ | ⟨v, t⟩ := t
        · simp [stp, foot, koszulCoboundary₂]
        · exact if_neg fun h => by cases h _ (.tail _ (.head _)))
    simp only [foot_succ, this, koszulDiff_sum, SmoothFunctionRing.neg_apply, SmoothFunctionRing.sum_apply, pow_succ, mul_neg_one, neg_mul, neg_inj]
    rw [res, sum_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : z ∈ tsupport (σ (x, k))
    swap
    · rw [koszulDiff_ofFn]; simp [wd_mul, wd_tsupport h, image_eq_zero_of_notMem_tsupport h, jac_apply, Matrix.det_succ_row_zero]
    have hol := fun s (e : s.length = n) m => hol ((x, k) :: s) (by simpa) (List.forall_mem_cons.2 ⟨h, m⟩)
    have cl : koszulCoboundary₂ db (foot n σ (fun s => c ((x, k) :: s)) x) (.ofFn e) z = 0 := by
      cases n
      · simpa [koszulCoboundary₂, foot, stair] using hol [] rfl nofun (e 0)
      · rw [funext foot_succ, koszulDifferential_neg, koszulDifferential_koszulDifferential wd_comm]; simp
    rw [← sub_zero (koszulCoboundary₂ db _ _ z), ← mul_zero (σ (x, k) z), ← cl]
    simp only [koszulDiff_ofFn, wd_mul, SmoothFunctionRing.sum_apply, SmoothFunctionRing.smul_apply, SmoothFunctionRing.add_apply, SmoothFunctionRing.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      mul_add, mul_left_comm (σ (x, k) z), add_sub_cancel_left, ih _ hol, res, jac_apply, Matrix.det_succ_row_zero, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.submatrix]; ring

theorem foot_sub {M : Submodule ℂ (SmoothFunctionRing V)} (cl : ∀ l, l.length = n + 1 → koszulCoboundary₂ (tot db) (stair σ n c) l ∈ M) (x x' : I) {E : List V}
    (hE : E.length = n) : foot n σ c x E - foot n σ c x' E ∈ im db ⊥ M E := by
  have := koszulDifferential_koszulDifferential (tot_comm (D := db) wd_comm) (c := stair σ n c) (l := .inl x :: .inl x' :: E.map .inr)
  unfold foot
  generalize koszulCoboundary₂ (tot db) (stair σ n c) = w at *
  simp only [koszulCoboundary₂, koszulDifferential_map, Sum.elim_inl, Sum.elim_inr, Module.End.one_apply, sub_eq_zero] at this
  rw [this, sub_sub_cancel]
  exact koszulDifferential_mem fun v t _ e m => mem_im m (cl _ (by simp; omega))

theorem foot_cob {M N : Submodule ℂ (SmoothFunctionRing V)} (cl : ∀ l, l.length = n + 1 → stair σ (n + 1) c' l - koszulCoboundary₂ (tot db) y l ∈ M) (x : I) {E : List V}
    (hE : E.length = n + 1) (h0 : koszulCoboundary₂ (tot db) y (E.map .inr) ∈ N) : foot (n + 1) σ c' x E ∈ im db N M E := by
  have := koszulDifferential_koszulDifferential (tot_comm (D := db) wd_comm) (c := y) (l := .inl x :: E.map .inr)
  generalize koszulCoboundary₂ (tot db) y = w at *
  simp only [koszulCoboundary₂, koszulDifferential_map, Sum.elim_inl, Sum.elim_inr, Module.End.one_apply, sub_eq_zero] at this
  rw [foot_succ, neg_mem_iff, ← Submodule.sub_mem_iff_left _ (le_im h0), this, ← koszulDifferential_sub₂]
  exact koszulDifferential_mem fun v t _ e m => mem_im m (cl _ (by simp; omega))

end ArtinSoluble.Z.K.DolbeaultComparison
