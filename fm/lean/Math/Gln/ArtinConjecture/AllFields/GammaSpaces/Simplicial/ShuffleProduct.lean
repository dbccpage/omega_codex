import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Defs
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
open CategoryTheory AlgebraicTopology Simplicial
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.EilenbergZilber
open Ch ArtinSoluble.Z.K Shuffle

section lists
variable {P Q M : Type} [Preorder P] [Preorder Q] [AddCommGroup M]

abbrev Inc (s : List P) : Prop := s.Pairwise (· ≤ ·)
abbrev rg (n : ℕ) : List ℕ := .range (n + 1)

theorem increasing_range (n) : Inc (rg n) := List.pairwise_le_range
theorem inc_map {s : List P} (h : Inc s) {f : P → Q} (m : Monotone f) : Inc (s.map f) := List.Pairwise.map f (fun _ _ => (m ·)) h

theorem inc_cases {s : List P} (h : Inc s) : s = [] ∨ ∃ (f : ℕ →o P) (n : ℕ), s = (rg n).map f := by
  rcases e : s.length with _ | n
  · exact .inl (List.length_eq_zero_iff.1 e)
  refine .inr ⟨⟨fun i => s[min i n]'(by omega), fun i j l => ?_⟩, n, List.ext_getElem (by simp [e]) fun i a _ => ?_⟩
  · exact h.rel_get_of_le (a := ⟨min i n, by omega⟩) (b := ⟨min j n, by omega⟩) (min_le_min_right n l)
  · rw [List.getElem_map, List.getElem_range]
    exact getElem_congr_idx (show i = min i n by omega)

theorem cob_mem_sublist {P : Type} {S : AddSubgroup M} {c : List P → M} {s : List P} (h : ∀ t, t.Sublist s → c t ∈ S) : cob c s ∈ S := by
  induction s generalizing c with
  | nil => simp
  | cons x s ih => rw [cob_cons]; exact sub_mem (h _ (by simp)) (ih fun t u => h _ (u.cons_cons x))

theorem shuffle_mem_of_inc {S : AddSubgroup M} {c : List (P × Q) → M} {s t} (hs : Inc s) (ht : Inc t)
    (h : ∀ r, Inc r → r.map Prod.fst ⊆ s → r.map Prod.snd ⊆ t → c r ∈ S) : ez c s t ∈ S := by
  induction s, t using ind generalizing c with
  | l => simp
  | r => simp
  | cons x s y t i j =>
    have k (r) (a : Inc r) (u : r.map Prod.fst ⊆ x :: s) (v : r.map Prod.snd ⊆ y :: t) : c ((x, y) :: r) ∈ S :=
      h _ (.cons (fun z m => ⟨hs.rel_head (u (List.mem_map_of_mem m)), ht.rel_head (v (List.mem_map_of_mem m))⟩) a)
        (List.cons_subset.2 ⟨by simp, u⟩) (List.cons_subset.2 ⟨by simp, v⟩)
    rw [eilenbergZilber_cons_cons₂]
    exact add_mem (add_mem (zsmul_mem (zsmul_mem (k [] .nil (by simp) (by simp)) _) _)
      (i hs.of_cons ht fun r a u v => k r a (List.subset_cons_of_subset _ u) v))
      (zsmul_mem (j hs ht.of_cons fun r a u v => k r a u (List.subset_cons_of_subset _ v)) _)

theorem shuffle_congr_of_inc {c c' : List (P × Q) → M} {s t} (hs : Inc s) (ht : Inc t)
    (h : ∀ r, Inc r → r.map Prod.fst ⊆ s → r.map Prod.snd ⊆ t → c r = c' r) : ez c s t = ez c' s t := by
  rw [← sub_eq_zero, ← eilenbergZilber_sub₂]
  exact shuffle_mem_of_inc (S := ⊥) hs ht fun r a u v => sub_eq_zero.2 (h r a u v)

theorem shuffle_singleton_left {P Q : Type} (c : List (P × Q) → M) (x) {t} (h : t ≠ []) : ez c [x] t = c (t.map (x, ·)) := by
  induction t generalizing c with
  | nil => cases h rfl
  | cons y t ih =>
    rw [eilenbergZilber_cons_cons₂]
    cases t
    · simp
    · rw [ih _ (by simp)]; simp
end lists

variable {R : Type} [CommRing R] {A B C A' B' C' : SimplicialObject (ModuleCat.{0} R)} {P Q : Type} [Preorder P] [Preorder Q]

variable (A) in
abbrev MooreTotalModule : Type := Tot ((alternatingFaceMapComplex _).obj A)

variable (A) in
def sof (n : ℕ) : A _⦋n⦌ →ₗ[R] MooreTotalModule A := Tot.of ((alternatingFaceMapComplex _).obj A) n

abbrev smap (f : A ⟶ A') : MooreTotalModule A →ₗ[R] MooreTotalModule A' := Tot.map ((alternatingFaceMapComplex _).map f)

def simplicialTotalDesc {M : Type} [AddCommGroup M] [Module R M] (f : ∀ n : ℕ, A _⦋n⦌ →ₗ[R] M) : MooreTotalModule A →ₗ[R] M := Tot.desc f

@[simp] theorem simplicialTotalDesc_sof {M : Type} [AddCommGroup M] [Module R M] (f : ∀ n : ℕ, A _⦋n⦌ →ₗ[R] M) (n x) : simplicialTotalDesc f (sof A n x) = f n x :=
  Tot.desc_of ..
@[simp] theorem smap_sof_eq_sof_app (f : A ⟶ A') (n x) : smap f (sof A n x) = sof A' n (f.app _ x) := Tot.map_of ..
theorem sof_mem (n : ℕ) (x) : sof A n x ∈ DifferentialGrading.X (n : ℤ) := Tot.of_mem ..
theorem exists_sof {n : ℕ} {x : MooreTotalModule A} (h : x ∈ DifferentialGrading.X (n : ℤ)) : ∃ y, sof A n y = x := h
@[elab_as_elim] theorem simplicialTotal_induction {P : MooreTotalModule A → Prop} (x) (of : ∀ n x, P (sof A n x)) (add : ∀ x y, P x → P y → P (x + y)) : P x := Tot.induct x of add
@[elab_as_elim] theorem hind {P : MooreTotalModule A → Prop} (x) (of : ∀ n : ℕ, ∀ x ∈ DifferentialGrading.X n, P x) (add : ∀ x y, P x → P y → P (x + y)) : P x :=
  simplicialTotal_induction x (fun n x => of n _ (sof_mem n x)) add

theorem d_sof (n : ℕ) (x) : d (sof A (n + 1) x) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • sof A n (A.δ i x) := by
  refine (Tot.d_of_succ ..).trans ?_
  rw [alternatingFaceMapComplex_obj_d]
  change sof A n ((∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • A.δ i : A _⦋n + 1⦌ ⟶ A _⦋n⦌).hom x) = _
  simp [ModuleCat.hom_sum]

def clamp (f : ℕ →o ℕ) (n m : ℕ) : ⦋n⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨min (f i) m, by omega⟩, fun _ _ h => min_le_min_right m (f.mono h)⟩

theorem simplex_ext {n m : ℕ} {u v : ⦋n⦌ ⟶ ⦋m⦌} (h : ∀ i : Fin (n + 1), (u.toOrderHom i).1 = v.toOrderHom i) : u = v := by ext i; exact h i

open scoped Classical in
def face (s : List ℕ) : MooreTotalModule A →ₗ[R] MooreTotalModule A :=
  if h : ∃ z : (ℕ →o ℕ) × ℕ, s = (rg z.2).map z.1 then simplicialTotalDesc fun m => sof A _ ∘ₗ (A.map (clamp h.choose.1 h.choose.2 m).op).hom else 0

@[simp] theorem face_nil : face (A := A) [] = 0 := dif_neg (by simp)

theorem face_sof (f : ℕ →o ℕ) (n m x) : face ((rg n).map f) (sof A m x) = sof A n (A.map (clamp f n m).op x) := by
  have h : ∃ z : (ℕ →o ℕ) × ℕ, (rg n).map f = (rg z.2).map z.1 := ⟨(f, n), rfl⟩
  rw [face, dif_pos h, simplicialTotalDesc_sof]
  have e := h.choose_spec
  generalize h.choose = z at e ⊢
  obtain rfl : n = z.2 := by simpa using congrArg List.length e
  rw [show clamp f z.2 m = clamp z.1 z.2 m from simplex_ext fun i => congrArg (min · m) (List.map_inj_left.1 e i (List.mem_range.2 i.2))]
  rfl

theorem range_eq_ofFn (n) : rg n = .ofFn fun i : Fin (n + 1) => i.1 := List.ext_getElem (by simp) fun i _ _ => by simp [-List.ofFn_succ]

theorem face_ofFn {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) (x) : face (.ofFn fun i : Fin (n + 1) => (θ.toOrderHom i).1) (sof A m x) = sof A n (A.map θ.op x) := by
  let f : ℕ →o ℕ := ⟨fun i => θ.toOrderHom (⟨min i n, by omega⟩ : Fin (n + 1)), fun _ _ h => θ.toOrderHom.mono (min_le_min_right n h)⟩
  have e (i : Fin (n + 1)) : f i = θ.toOrderHom i := congrArg (fun i => (θ.toOrderHom i).1) (Fin.ext (min_eq_left i.is_le))
  have := face_sof (A := A) f n m x
  rwa [show clamp f n m = θ from simplex_ext fun i => (congrArg (min · m) (e i)).trans (min_eq_left (Fin.is_le _)),
    range_eq_ofFn, List.map_ofFn, show (f ∘ fun i : Fin (n + 1) => i.1) = _ from funext e] at this

theorem face_range₂ {n : ℕ} {x : MooreTotalModule A} (h : x ∈ DifferentialGrading.X (n : ℤ)) : face (rg n) x = x := by
  obtain ⟨x, rfl⟩ := exists_sof h
  rw [range_eq_ofFn]
  exact (face_ofFn (𝟙 _) x).trans (by simp)

theorem d_eq_cob {n : ℕ} {x : MooreTotalModule A} (h : x ∈ DifferentialGrading.X (n : ℤ)) : d x = cob (face · x) (rg n) := by
  obtain ⟨x, rfl⟩ := exists_sof h
  rw [range_eq_ofFn, cob_ofFn]
  cases n
  · exact (Tot.d_of_zero _).trans (by simp)
  · rw [d_sof]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (face_ofFn (SimplexCategory.δ i) x).symm

theorem smap_face_comm (f : A ⟶ A') (s x) : smap f (face s x) = face s (smap f x) := by
  unfold face
  split_ifs
  · induction x using simplicialTotal_induction with
    | of n x => simp
    | add x y a b => simp only [map_add, a, b]
  · simp

structure Simp (c : List P → MooreTotalModule A) : Prop where
  nil : c [] = 0
  mem (f : ℕ →o P) (n : ℕ) : c ((rg n).map f) ∈ DifferentialGrading.X (n : ℤ)
  comp (f : ℕ →o P) {n : ℕ} {t} : Inc t → t ⊆ rg n → face t (c ((rg n).map f)) = c (t.map f)

theorem simp_face (x : MooreTotalModule A) : Simp (face · x) where
  nil := by simp
  mem f n := by
    induction x using simplicialTotal_induction with
    | of m x => rw [face_sof]; exact sof_mem ..
    | add x y a b => rw [map_add]; exact add_mem a b
  comp f n t h u := by
    obtain rfl | ⟨g, k, rfl⟩ := inc_cases h
    · simp
    induction x using simplicialTotal_induction with
    | of m x =>
      rw [List.map_map, face_sof, face_sof]
      refine .trans ?_ (face_sof (f.comp g) ..).symm
      rw [show clamp (f.comp g) k m = clamp g k n ≫ clamp f n m from simplex_ext fun i => congrArg (fun j => min (f j) m)
        (min_eq_left (Nat.le_of_lt_succ (List.mem_range.1 (u (List.mem_map_of_mem (List.mem_range.2 i.2)))))).symm]
      simp
    | add x y a b => simp only [map_add, a, b]

theorem Simp.comap {c : List P → MooreTotalModule A} (h : Simp c) {g : Q → P} (m : Monotone g) : Simp fun s : List Q => c (s.map g) where
  nil := h.nil
  mem f n := by rw [List.map_map]; exact h.mem (.comp ⟨g, m⟩ f) n
  comp f n t a u := by rw [List.map_map, List.map_map]; exact h.comp (.comp ⟨g, m⟩ f) a u

theorem Simp.mem' {c : List P → MooreTotalModule A} (h : Simp c) {s} (a : Inc s) {n : ℕ} (e : s.length = n + 1) : c s ∈ DifferentialGrading.X (n : ℤ) := by
  obtain rfl | ⟨g, k, rfl⟩ := inc_cases a
  · cases e
  · obtain rfl : k = n := by simpa using e
    exact h.mem ..

theorem Simp.d_eq {c : List P → MooreTotalModule A} (h : Simp c) {s} (a : Inc s) : d (c s) = cob c s := by
  obtain rfl | ⟨g, k, rfl⟩ := inc_cases a
  · simp [h.nil]
  rw [d_eq_cob (h.mem g k), cob_map, ← sub_eq_zero, ← cob_sub]
  exact cob_mem_sublist (S := ⊥) fun t u => sub_eq_zero.2 (h.comp g ((increasing_range k).sublist u) u.subset)

theorem exists_bilin {M : Type} [AddCommGroup M] [Module R M] (φ : ℕ → ℕ → MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] M) :
    ∃ F : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] M, ∀ {m n : ℕ} {a b}, a ∈ DifferentialGrading.X m → b ∈ DifferentialGrading.X n → F a b = φ m n a b :=
  ⟨simplicialTotalDesc fun m => (simplicialTotalDesc fun n => (φ m n).flip ∘ₗ sof B n).flip ∘ₗ sof A m, fun a b => by
    obtain ⟨a, rfl⟩ := exists_sof a
    obtain ⟨b, rfl⟩ := exists_sof b
    simp⟩

variable (A B C) in
structure Pair where
  mul : ∀ n, A.obj n →ₗ[R] B.obj n →ₗ[R] C.obj n
  nat : ∀ {m n} (θ : m ⟶ n) x y, C.map θ (mul m x y) = mul n (A.map θ x) (B.map θ y)

namespace Pair
variable (μ : Pair A B C)

def lev : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] MooreTotalModule C :=
  simplicialTotalDesc fun n => ((μ.mul _).compr₂ (sof C n)).compl₂ (Tot.get ((alternatingFaceMapComplex _).obj B) n)

@[simp] theorem lev_sof (n x y) : μ.lev (sof A n x) (sof B n y) = sof C n (μ.mul _ x y) := by
  rw [lev, simplicialTotalDesc_sof]
  exact congrArg (fun y => sof C n (μ.mul _ x y)) (Tot.get_of (C := (alternatingFaceMapComplex _).obj B) n y)

theorem simp_lev {a : List P → MooreTotalModule A} {b : List P → MooreTotalModule B} (ha : Simp a) (hb : Simp b) : Simp fun s => μ.lev (a s) (b s) := by
  refine ⟨by simp [ha.nil], fun f n => ?_, fun f n t h u => ?_⟩ <;> obtain ⟨x, hx⟩ := exists_sof (ha.mem f n) <;>
    obtain ⟨y, hy⟩ := exists_sof (hb.mem f n)
  · rw [← hx, ← hy, lev_sof]; exact sof_mem ..
  · rw [← ha.comp f h u, ← hb.comp f h u, ← hx, ← hy]
    obtain rfl | ⟨g, k, rfl⟩ := inc_cases h
    · simp
    · simp only [lev_sof, face_sof, μ.nat]

theorem simp_cross {a : List P → MooreTotalModule A} {b : List Q → MooreTotalModule B} (ha : Simp a) (hb : Simp b) :
    Simp fun r : List (P × Q) => μ.lev (a (r.map Prod.fst)) (b (r.map Prod.snd)) :=
  μ.simp_lev (ha.comap monotone_fst) (hb.comap monotone_snd)

theorem exists_shuffle : ∃ F : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] MooreTotalModule C, ∀ {m n : ℕ} {a b}, a ∈ DifferentialGrading.X m → b ∈ DifferentialGrading.X n →
    F a b = ez (fun r => μ.lev (face (r.map Prod.fst) a) (face (r.map Prod.snd) b)) (rg m) (rg n) := by
  obtain ⟨F, h⟩ := exists_bilin fun m n => ez (fun r => μ.lev.compl₁₂ (face (r.map Prod.fst)) (face (r.map Prod.snd))) (rg m) (rg n)
  exact ⟨F, fun {m n a b} u v => (h u v).trans
    (map_eilenbergZilber₂ (AddMonoidHom.mk' (fun F : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] MooreTotalModule C => F a b) fun _ _ => rfl) ..)⟩

def shuffle : MooreTotalModule A →ₗ[R] MooreTotalModule B →ₗ[R] MooreTotalModule C := μ.exists_shuffle.choose

variable {m n : ℕ} {a : MooreTotalModule A} {b : MooreTotalModule B}

theorem shuffle_eq (u : a ∈ DifferentialGrading.X m) (v : b ∈ DifferentialGrading.X n) :
    μ.shuffle a b = ez (fun r => μ.lev (face (r.map Prod.fst) a) (face (r.map Prod.snd) b)) (rg m) (rg n) := μ.exists_shuffle.choose_spec u v

theorem shuffle_simp {a : List P → MooreTotalModule A} {b : List Q → MooreTotalModule B} (ha : Simp a) (hb : Simp b) {s t} (hs : Inc s) (ht : Inc t) :
    μ.shuffle (a s) (b t) = ez (fun r => μ.lev (a (r.map Prod.fst)) (b (r.map Prod.snd))) s t := by
  obtain rfl | ⟨f, m, rfl⟩ := inc_cases hs
  · simp [ha.nil]
  obtain rfl | ⟨g, n, rfl⟩ := inc_cases ht
  · simp [hb.nil]
  rw [μ.shuffle_eq (ha.mem f m) (hb.mem g n), ez_list_map_map]
  refine shuffle_congr_of_inc (increasing_range m) (increasing_range n) fun r i u v => ?_
  rw [ha.comp f (inc_map i monotone_fst) u, hb.comp g (inc_map i monotone_snd) v]
  simp only [List.map_map]; rfl

theorem shuffle_mem (u : a ∈ DifferentialGrading.X m) (v : b ∈ DifferentialGrading.X n) : μ.shuffle a b ∈ DifferentialGrading.X (m + n) := by
  rw [μ.shuffle_eq u v, eilenbergZilber_congr₂ (c' := fun r => if r.length = m + n + 1 then μ.lev (face (r.map Prod.fst) a) (face (r.map Prod.snd) b) else 0)
    fun r _ e _ _ => (if_pos (by simp at e; omega)).symm]
  refine shuffle_mem_of_inc (increasing_range m) (increasing_range n) fun r i _ _ => ?_
  split_ifs with e
  exacts [(μ.simp_cross (simp_face a) (simp_face b)).mem' i e, zero_mem _]

theorem d_shuffle (u : a ∈ DifferentialGrading.X m) (b) : d (μ.shuffle a b) = μ.shuffle (d a) b + (-1 : ℤ) ^ m • μ.shuffle a (d b) := by
  induction b using hind with
  | add x y i j => simp only [map_add, i, j, smul_add]; abel
  | of n b v =>
    have k (c c' : List ℕ → MooreTotalModule C) (n) (h : ∀ t, Inc t → c t = c' t) : cob c (rg n) = cob c' (rg n) := by
      rw [← sub_eq_zero, ← cob_sub]
      exact cob_mem_sublist (S := ⊥) fun t u => sub_eq_zero.2 (h t ((increasing_range n).sublist u))
    rw [μ.shuffle_eq u v, map_eilenbergZilber₂, shuffle_congr_of_inc (increasing_range m) (increasing_range n) fun r i _ _ => (μ.simp_cross (simp_face a) (simp_face b)).d_eq i, ez_cob_eq_cob_sub_sign_smul_cob,
      ← k _ _ m fun t i => μ.shuffle_simp (simp_face a) (simp_face b) i (increasing_range n),
      ← k _ _ n fun t i => μ.shuffle_simp (simp_face a) (simp_face b) (increasing_range m) i, d_eq_cob u, d_eq_cob v, map_cob (μ.shuffle a),
      ← μ.shuffle.flip_apply (cob _ _), map_cob]
    simp [face_range₂ u, face_range₂ v, pow_succ]

theorem map_shuffle (ν : Pair A' B' C') (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (e : ∀ n x y, h.app n (μ.mul n x y) = ν.mul n (f.app n x) (g.app n y)) (a b) : smap h (μ.shuffle a b) = ν.shuffle (smap f a) (smap g b) := by
  induction a using hind with | add x y i j => simp only [map_add, LinearMap.add_apply, i, j] | of m a u
  induction b using hind with | add x y i j => simp only [map_add, i, j] | of n b v
  rw [μ.shuffle_eq u v, ν.shuffle_eq (m := m) (n := n) ((Tot.isHom_map _).deg u) ((Tot.isHom_map _).deg v), map_eilenbergZilber₂]
  refine shuffle_congr_of_inc (increasing_range m) (increasing_range n) fun r i _ _ => ?_
  obtain rfl | ⟨w, k, rfl⟩ := inc_cases i
  · simp
  obtain ⟨x, hx⟩ := exists_sof (((simp_face a).comap monotone_fst).mem w k)
  obtain ⟨y, hy⟩ := exists_sof (((simp_face b).comap monotone_snd).mem w k)
  rw [← smap_face_comm, ← smap_face_comm, ← hx, ← hy]
  simp only [lev_sof, smap_sof_eq_sof_app, e]

theorem swap_shuffle (ν : Pair B A C') (h : C ⟶ C') (e : ∀ n x y, h.app n (μ.mul n x y) = ν.mul n y x) (u : a ∈ DifferentialGrading.X m) (v : b ∈ DifferentialGrading.X n) :
    smap h (μ.shuffle a b) = (-1 : ℤ) ^ (m * n) • ν.shuffle b a := by
  rw [μ.shuffle_eq u v, ν.shuffle_eq v u, map_eilenbergZilber₂, ez_eq_neg_one_pow_smul_swap]
  congr 1
  · rw [List.length_range, List.length_range, show (m + 1 + 1) * (n + 1 + 1) = m * n + 2 * (m + n + 2) by ring, pow_add]; simp
  refine shuffle_congr_of_inc (increasing_range n) (increasing_range m) fun r i _ _ => ?_
  rw [List.map_map, List.map_map]
  change smap h (μ.lev (face (r.map Prod.snd) a) (face (r.map Prod.fst) b)) = _
  obtain rfl | ⟨w, k, rfl⟩ := inc_cases i
  · simp
  obtain ⟨x, hx⟩ := exists_sof (((simp_face a).comap monotone_snd).mem w k)
  obtain ⟨y, hy⟩ := exists_sof (((simp_face b).comap monotone_fst).mem w k)
  simp only [← hx, ← hy, lev_sof, smap_sof_eq_sof_app, e]

theorem assoc_shuffle {E W W' : SimplicialObject (ModuleCat.{0} R)} (μ' : Pair C E W) (ν : Pair B E C') (ν' : Pair A C' W') (h : W ⟶ W')
    (e : ∀ n x y z, h.app n (μ'.mul n (μ.mul n x y) z) = ν'.mul n x (ν.mul n y z)) (a b c) :
    smap h (μ'.shuffle (μ.shuffle a b) c) = ν'.shuffle a (ν.shuffle b c) := by
  induction a using hind with | add x y i j => simp only [map_add, LinearMap.add_apply, i, j] | of m a u
  induction b using hind with | add x y i j => simp only [map_add, LinearMap.add_apply, i, j] | of n b v
  induction c using hind with | add x y i j => simp only [map_add, i, j] | of l c w
  have h1 := shuffle_congr_of_inc (increasing_range m) (increasing_range n) fun r i _ _ => μ'.shuffle_simp (μ.simp_cross (simp_face a) (simp_face b)) (simp_face c) i (increasing_range l)
  have h2 := shuffle_congr_of_inc (increasing_range n) (increasing_range l) fun r i _ _ => ν'.shuffle_simp (simp_face a) (ν.simp_cross (simp_face b) (simp_face c)) (increasing_range m) i
  rw [face_range₂ w] at h1
  rw [face_range₂ u] at h2
  rw [μ.shuffle_eq u v, ν.shuffle_eq v w, ← μ'.shuffle.flip_apply, map_eilenbergZilber₂ (μ'.shuffle.flip c), map_eilenbergZilber₂ (ν'.shuffle a), h2]
  simp only [LinearMap.flip_apply]
  rw [h1, ez_ez_eq_ez_prodAssoc, map_eilenbergZilber₂]
  refine shuffle_congr_of_inc (increasing_range n) (increasing_range l) fun r i _ _ => (map_eilenbergZilber₂ ..).trans (shuffle_congr_of_inc (increasing_range m) i fun r i _ _ => ?_)
  simp only [List.map_map]
  change smap h (μ'.lev (μ.lev (face (r.map Prod.fst) a) (face (r.map (Prod.fst ∘ Prod.snd)) b)) (face (r.map (Prod.snd ∘ Prod.snd)) c)) = _
  obtain rfl | ⟨f, k, rfl⟩ := inc_cases i
  · simp
  obtain ⟨x, hx⟩ := exists_sof (((simp_face a).comap monotone_fst).mem f k)
  obtain ⟨y, hy⟩ := exists_sof (((simp_face b).comap (monotone_fst.comp monotone_snd)).mem f k)
  obtain ⟨z, hz⟩ := exists_sof (((simp_face c).comap (monotone_snd.comp monotone_snd)).mem f k)
  simp only [← hx, ← hy, ← hz, lev_sof, smap_sof_eq_sof_app, e]

theorem shuffle_vertex (θ : ⦋n⦌ ⟶ ⦋0⦌) (x y) : μ.shuffle (sof A 0 x) (sof B n y) = sof C n (μ.mul _ (A.map θ.op x) y) := by
  rw [μ.shuffle_eq (sof_mem 0 x) (sof_mem n y), show rg 0 = [0] from rfl, shuffle_singleton_left _ _ (by simp), List.map_map, List.map_map]
  change μ.lev (face ((rg n).map (OrderHom.const ℕ 0)) _) (face ((rg n).map id) _) = _
  rw [List.map_id, face_range₂ (sof_mem n y), face_sof, lev_sof, Subsingleton.elim θ (clamp (OrderHom.const ℕ 0) n 0)]

end Pair
end ArtinAllFields.GammaSpaceModel.EilenbergZilber
