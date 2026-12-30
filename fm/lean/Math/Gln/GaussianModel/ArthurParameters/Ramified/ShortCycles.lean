import Gln.GaussianModel.ArthurParameters.Ramified.FinitePanelCycles
import Gln.GaussianModel.ArthurParameters.Satake.AmpleWeights

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Soergel Satake Module Matrix
open scoped Kronecker
variable {ι I J K I' J' V W : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype I] [Fintype J]
  [Fintype K] [Fintype I'] [Fintype J'] {M : Obj C I} {N : Obj C J} {P : Obj C K} {u u' w : List C.Node} {d i j : ℤ} {A : Matrix J I (Frac ι)}

variable (M N d) in
def slides : Submodule ℂ (Matrix J I (Frac ι)) := ⨆ i, (homs M (N.cons (Node.aff (.inl i))) d).map (σ₁₂ := .id ℂ) ⟨⟨(·.submatrix (Prod.mk false) id), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem of_slides (f : Matrix J I (Frac ι) →ₗ[ℂ] V) (S : Submodule ℂ V) (m : A ∈ slides M N d)
    (h : ∀ i B, IsHom M (N.cons (Node.aff (.inl i))) d B → f (B.submatrix (Prod.mk false) id) ∈ S) : f A ∈ S :=
  (show slides M N d ≤ S.comap f from iSup_le fun i => Submodule.map_le_iff_le_comap.2 (h i)) m

theorem mem_slides {i B} (h : IsHom M (N.cons (Node.aff (.inl i))) d B) (e : ∀ y x, B (false, y) x = A y x) : A ∈ slides M N d :=
  Submodule.mem_iSup_of_mem i ⟨B, h, Matrix.ext e⟩

theorem slides_le : slides M N d ≤ homs M N d := fun _ m => of_slides .id _ m fun _ _ h => ⟨fun _ _ ne => by simpa using h.ep _ _ ne, fun m => (h.maps m).1⟩

theorem mul_slides {B} (h : IsHom N P i B) (m : A ∈ slides M N j) (e : i + j = d := by omega) : B * A ∈ slides M P d :=
  of_slides (mulLeftLinearMap _ ℂ B) _ m fun _ _ k => mem_slides ((h.whisker _).mul k) (by simp [mul_apply, Fintype.sum_prod_type])

theorem slides_mul {B} (m : A ∈ slides M N j) (h : IsHom P M i B) (e : i + j = d := by omega) : A * B ∈ slides P N d :=
  of_slides (mulRightLinearMap _ ℂ B) _ m fun _ _ k => mem_slides (k.mul h) fun _ _ => rfl

def correspondenceCycleLinear : Mat u u' →ₗ[ℂ] Sub (u' ++ u.reverse) → Frac ι := ⟨⟨(correspondenceCycle · _), fun _ _ => funext fun _ => add_mul ..⟩, fun _ _ => funext fun _ => smul_mul_assoc ..⟩

theorem shortCycles_bent_injective : Function.Injective (correspondenceCycleLinear (u := u) (u' := u')) := fun _ _ e => Matrix.ext fun y x => by simpa [correspondenceCycleLinear] using congrFun e (.append (y, .reverse x))

theorem map_homs : (homs (H u) (H u') d).map correspondenceCycleLinear = onto _ {1} (u.length + d) := le_antisymm
  (Submodule.map_le_iff_le_comap.2 fun _ h => ⟨(bend_mem_iff_isHom (IsHom.keeps h) rfl).2 h, fun x => not_imp_comm.1 ((IsHom.keeps h).walk_eq_one_of_correspondenceCycle_ne_zero rfl x)⟩)
  fun _ m => exists_isHom_correspondenceCycle_eq rfl m.1 fun x => not_imp_comm.1 (m.2 x)

theorem map_slides : (slides (H u) (H u') d).map correspondenceCycleLinear = finiteFirstStepClasses _ {1} (u.length + d) := by
  have e {s} (B : Mat u (s :: u')) : correspondenceCycleLinear (B.submatrix (fun x => .cons (false, x)) id) = stay s (correspondenceCycleLinear B) :=
    funext (Sub.append.surjective.forall.2 (Prod.forall.2 fun y => Sub.reverse.surjective.forall.2 fun x => (bend_apply_append_reverse _ y x).trans (bend_apply_append_reverse B (.cons (false, y)) x).symm))
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun A m => of_slides correspondenceCycleLinear (finiteFirstStepClasses _ _ _) m fun i B h => Submodule.mem_iSup_of_mem i
    ⟨_, map_homs.le ⟨_, h.submatrix (.refl _) (Same.word ..).symm, rfl⟩, (e _).symm⟩) (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun v m => ?_)
  obtain ⟨B, h, rfl⟩ := (map_homs (u' := .inl i :: u')).ge m
  exact ⟨B.submatrix (fun x => .cons (false, x)) id, mem_slides (IsHom.submatrix h (.refl _) (Same.word ..)) fun _ _ => rfl, e B⟩

instance : FiniteDimensional ℂ (homs (H u) (H u') d) :=
  (((homs (H u) (H u') d).equivMapOfInjective _ shortCycles_bent_injective).trans (.ofEq _ _ map_homs)).symm.finiteDimensional

open Classical in
def traceOn (S : Submodule ℂ V) (F : End ℂ V) : ℂ := if h : ∀ x ∈ S, F x ∈ S then (F.restrict h).trace ℂ S else 0

theorem traceOn_add {S : Submodule ℂ V} {F F' X : End ℂ V} (p : ∀ x ∈ S, F x ∈ S) (q : ∀ x ∈ S, F' x ∈ S) (e : ∀ x, X x = F x + F' x) :
    traceOn S X = traceOn S F + traceOn S F' := by
  obtain rfl : X = F + F' := LinearMap.ext e
  simp only [traceOn]; rw [dite_eq_left p, dite_eq_left q, dite_eq_left (c := ∀ x ∈ S, (F + F') x ∈ S) fun x m => add_mem (p x m) (q x m), ← map_add]; rfl

theorem traceOn_comm {S : Submodule ℂ V} {S' : Submodule ℂ W} [FiniteDimensional ℂ S] [FiniteDimensional ℂ S'] (F : V →ₗ[ℂ] W) (F' : W →ₗ[ℂ] V)
    (p : ∀ x ∈ S, F x ∈ S') (q : ∀ x ∈ S', F' x ∈ S) {X : End ℂ V} {Y : End ℂ W} (e : ∀ x, X x = F' (F x)) (f : ∀ x, Y x = F (F' x)) : traceOn S X = traceOn S' Y := by
  obtain ⟨rfl, rfl⟩ : X = F' ∘ₗ F ∧ Y = F ∘ₗ F' := ⟨LinearMap.ext e, LinearMap.ext f⟩
  exact (dite_eq_left (c := ∀ x ∈ S, (F' ∘ₗ F) x ∈ S) fun x m => q _ (p x m)).trans <|
    (LinearMap.trace_comp_comm' (F.restrict p) (F'.restrict q)).trans (.symm (dite_eq_left (c := ∀ x ∈ S', (F ∘ₗ F') x ∈ S') fun x m => p _ (q x m)))

theorem traceOn_idem {S : Submodule ℂ V} [FiniteDimensional ℂ S] {F : End ℂ V} (p : ∀ x ∈ S, F x ∈ S) (e : ∀ x, F (F x) = F x) : traceOn S F = finrank ℂ (S.map F) := by
  rw [traceOn, dite_eq_left p, (LinearMap.IsIdempotentElem.isProj_range (F.restrict p) (LinearMap.ext fun _ => Subtype.ext (e _))).trace,
    ← Submodule.finrank_map_subtype_eq, ← LinearMap.range_comp, ← LinearMap.range_domRestrict]; rfl

def corner (a : Mat u u) (b : Mat u' u') : End ℂ (Mat u u') := mulRightLinearMap _ ℂ a ∘ₗ mulLeftLinearMap _ ℂ b

@[simp] theorem corner_apply (a : Mat u u) (b : Mat u' u') (A) : corner a b A = b * A * a := rfl

theorem finrank_corner {c y} (h : IsKazhdanLusztigElement c y) (S : ∀ u u' : List C.Node, ℤ → Submodule ℂ (Mat u u')) (le : ∀ u u' d, S u u' d ≤ homs (H u) (H u') d)
    (left : ∀ {u u' w i j d A B}, IsHom (H u') (H w) i B → A ∈ S u u' j → i + j = d → B * A ∈ S u w d)
    (right : ∀ {u u' w i j d A B}, IsHom (H w) (H u) i B → A ∈ S u u' j → i + j = d → A * B ∈ S w u' d) (d) :
    finrank ℂ ((S _ _ d).map (corner (simple y).x (simple y).x)) =
      c.sum fun u m => m * c.sum fun u' n => n * finrank ℂ (S u u' (d + (y.length - u.length) / 2 - (y.length - u'.length) / 2)) := by
  have (u u' d : _) := Submodule.finiteDimensional_of_le (le u u' d)
  have maps {u u' a b d} (p : IsHom (H u) (H u) 0 a) (q : IsHom (H u') (H u') 0 b) : ∀ A ∈ S u u' d, corner a b A ∈ S u u' d :=
    fun _ m => right p (left q m (zero_add _)) (zero_add _)
  have X := (simple y).primitive
  have one := h.graded (t := fun u a n => traceOn (S u _ (-n)) (corner a (simple y).x))
    (fun p q _ => traceOn_add (maps p X.hom) (maps q X.hom) fun _ => Matrix.mul_add ..)
    (fun {_ _ _ a b} p q n => traceOn_comm (mulRightLinearMap _ ℂ a ∘ₗ mulLeftLinearMap _ ℂ (simple y).x) (mulRightLinearMap _ ℂ b)
      (fun _ m => right p (left X.hom m rfl) (by omega)) (fun _ m => right q m (by omega)) (by simp [Matrix.mul_assoc]) (by simp [Matrix.mul_assoc])) (-d)
  have two (u) := h.graded (t := fun u' a n => traceOn (S u u' n) (corner 1 a))
    (fun p q _ => traceOn_add (maps .one p) (maps .one q) (by simp [Matrix.add_mul]))
    fun {_ _ _ a b} p q n => traceOn_comm (mulLeftLinearMap _ ℂ b) (mulLeftLinearMap _ ℂ a)
      (fun _ m => left q m (by omega)) (fun _ m => left p m (by omega)) (by simp [Matrix.mul_assoc]) (by simp [Matrix.mul_assoc])
  have unit (u u' d) : traceOn (S u u' d) (corner 1 1) = finrank ℂ (S u u' d) := by
    rw [show corner (1 : Mat u u) (1 : Mat u' u') = .id by ext1; simp, traceOn_idem (by simp) (by simp), Submodule.map_id]
  rw [traceOn_idem (maps X.hom X.hom) fun A => by simp only [corner_apply, ← mul_assoc, X.idem]; rw [mul_assoc, X.idem], neg_neg] at one
  simp only [two, unit] at one
  refine Int.cast_injective (α := ℂ) (one.trans ?_)
  push_cast
  refine Finsupp.sum_congr fun u _ => ?_
  rw [neg_sub, sub_neg_eq_add, add_comm]

variable (M N d) in
def negligible : Submodule ℂ (Matrix J I (Frac ι)) := slides M N d ⊔ (homs M N (d - 1)).map (DistribSMul.toLinearMap ℂ _ (δ : Frac ι))

theorem corner_mem {y : C.AffWeyl} {A} (h : IsHom (H _) (H _) d A) (lt : longest C < d) : (simple y).x * A * (simple y).x ∈ negligible (H _) (H _) d := by
  obtain ⟨⟨c, kl⟩, d, rfl⟩ := And.intro (exists_isKazhdanLusztigElement y) (show ∃ k, k + 1 = d from add_right_surjective 1 d)
  have X := (simple y).primitive
  have (d : _) := Submodule.finiteDimensional_of_le (slides_le (M := H (simple y).D) (N := H (simple y).D) (d := d))
  let a (d) := (homs (H _) (H _) d).map (corner (simple y).x (simple y).x)
  let b (d) := (slides (H _) (H _) d).map (corner (simple y).x (simple y).x)
  have count : (finrank ℂ (a (d + 1)) - finrank ℂ (b (d + 1)) - (finrank ℂ (a d) - finrank ℂ (b d)) : ℤ) = 0 := by
    refine .trans ?_ (((low_skew.comb (isKazhdanLusztigElement_rev kl)).comb kl).coeff (z := 1) (k := 2 * (d + 1)) (fun _ => by simp) (by omega))
    simp only [a, b, finrank_corner kl (fun u u' => homs (H u) (H u')) (by simp) (fun p q _ => p.mul q) fun p q _ => IsHom.mul q p,
      finrank_corner kl (fun u u' => slides (H u) (H u')) (fun _ _ _ => slides_le) (fun p q _ => mul_slides p q) fun p q _ => slides_mul q p]
    rw [comb, rev, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain, ← End.mul_apply]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub, LinearMap.sum_apply, Finset.sum_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    congr! 2 with u m u' m'
    have := kl.parity u m; have := kl.parity u' m'
    have e (d) : finrank ℂ (homs (H u) (H u') d) - finrank ℂ (slides (H u) (H u') d) = spare (u' ++ u.reverse) {1} (u.length + d) := by
      rw [spare, ← map_homs, ← map_slides]; simp only [← (Submodule.equivMapOfInjective _ shortCycles_bent_injective _).finrank_eq]
    rw [e, e, smul_mul_smul_comm, ← mul_assoc]
    refine congrArg _ (?_ : _ = (((u.map onRight).prod * (u'.reverse.map onRight).prod) skew 1).coeff _)
    convert spare_eq (u := u' ++ u.reverse) (y := 1) (fun _ => by simp) using 3
    exacts [by omega, by simp, by simp; omega]
  let D := DistribSMul.toLinearMap ℂ (Mat (simple y).D (simple y).D) (δ : Frac ι)
  have le (d) : a d ≤ homs (H _) (H _) d := Submodule.map_le_iff_le_comap.2 fun _ h => (X.hom.mul h rfl).mul X.hom
  have le' (d) : b d ≤ slides (H _) (H _) d := Submodule.map_le_iff_le_comap.2 fun _ h => slides_mul (mul_slides X.hom h rfl) X.hom
  suffices b (d + 1) ⊔ (a d).map D = a (d + 1) from sup_le_sup (le' _) (Submodule.map_mono (by simpa using le d)) (this.ge ⟨A, h, rfl⟩)
  refine Submodule.eq_of_le_of_finrank_le (sup_le (Submodule.map_mono slides_le) ?_) ?_
  · rintro _ ⟨_, ⟨A, h, rfl⟩, rfl⟩; exact ⟨_, IsHom.left δ_mem h, by simp [D]⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq (b (d + 1)) ((a d).map D)
  have := ((a d).equivMapOfInjective D (smul_right_injective _ δ_ne_zero)).finrank_eq
  suffices b (d + 1) ⊓ (a d).map D ≤ (b d).map D by have := (Submodule.finrank_mono this).trans (Submodule.finrank_map_le ..); omega
  rintro _ ⟨m, A, k, rfl⟩
  have o := map_homs.le ⟨A, le d k, rfl⟩
  refine ⟨A, ⟨A, shortCycles_bent_injective.mem_set_image.1 (map_slides.ge ((onto_inf_null_eq_slidingCycles_of_inCone fun _ => by simp).le ⟨o, mem_null.2 fun x => ?_⟩)), ?_⟩, rfl⟩
  · refine .trans ?_ (mem_null.1 (slidingCycles_le_null (map_slides.le ⟨_, le' _ m, rfl⟩)) x)
    rw [show correspondenceCycleLinear (D A) x = δ ^ 1 * correspondenceCycleLinear A x by simp [correspondenceCycleLinear, correspondenceCycle, D, mul_assoc], axis_mul (pow_mem_forms δ_mem 1) (word_forms o.1 x), axis_pow, one_mul]
  obtain ⟨A, -, rfl⟩ := k
  simp only [corner_apply, ← mul_assoc, X.idem]; rw [mul_assoc, X.idem]

theorem map_negligible {M' : Obj C I'} {N' : Obj C J'} (f : Matrix J I (Frac ι) →ₗ[Frac ι] Matrix J' I' (Frac ι)) (m : A ∈ negligible M N j)
    (p : ∀ A ∈ slides M N j, f A ∈ slides M' N' d) (q : ∀ A, IsHom M N (j - 1) A → IsHom M' N' (d - 1) (f A)) : f A ∈ negligible M' N' d := by
  obtain ⟨a, h, _, ⟨b, k, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
  exact map_add f .. ▸ Submodule.add_mem_sup (p a h) ⟨_, q b k, (f.map_smul ..).symm⟩

theorem mul_negligible {B} (h : IsHom N P i B) (m : A ∈ negligible M N j) (e : i + j = d := by omega) : B * A ∈ negligible M P d :=
  map_negligible (mulLeftLinearMap _ _ B) m (fun _ m => mul_slides h m) fun _ k => h.mul k

theorem negligible_mul {B} (m : A ∈ negligible M N j) (h : IsHom P M i B) (e : i + j = d := by omega) : A * B ∈ negligible P N d :=
  map_negligible (mulRightLinearMap _ _ B) m (fun _ m => slides_mul m h) fun _ k => k.mul h

variable [DecidableEq I] [DecidableEq J] {l : C.AffWeyl → Frac ι} {n : ℕ} {z z' : I → Frac ι}

variable (M n z) in
structure HasNegligiblePowers : Prop where
  hom : IsHom M M 1 (diagonal z)
  mem : ∀ k > n, diagonal z ^ k ∈ negligible M M k

theorem dies_longest_of_isAmple (h : IsAmple l) (u) : HasNegligiblePowers (H u) (longest C) (l <| walk u ·.1) := by
  have hom (u) : IsHom (H u) (H u) 1 (diagonal (l <| walk u ·.1)) := .diagonal fun m => mul_mem_word (by simpa using cocycle_mem h.mul h.mem u u.length) m (add_comm ..)
  refine ⟨hom u, fun k lt => ?_⟩
  obtain ⟨L, e⟩ := exists_pieces u
  rw [← mul_one (_ ^ k), ← e, ← List.sum_map_mul_left]
  refine list_sum_mem (List.forall_mem_map.2 fun p _ => ?_)
  convert negligible_mul (d := k) (mul_negligible p.hom_a (corner_mem ((hom _).pow k) (by omega)) rfl) p.hom_b using 1
  simp only [← Matrix.mul_assoc, p.a_mul]; rw [Matrix.mul_assoc _ _ p.b, Matrix.mul_assoc _ _ p.b, p.mul_b, ← Matrix.mul_assoc]; congr 1
  ext y x; simpa [diagonal_pow, wordOf_endpoint, mul_comm] using p.hom_a.keeps.swap (l · ^ k) y x

theorem HasNegligiblePowers.tensor (h : HasNegligiblePowers M n z) (N : Obj C J) : HasNegligiblePowers (M.tensor N) n (z ·.1) := by
  have e (z : I → Frac ι) : diagonal z ⊗ₖ (1 : Matrix J J _) = diagonal (z ·.1) := by rw [← diagonal_one, diagonal_kronecker_diagonal]; simp
  refine ⟨e z ▸ h.hom.kron_one N, fun k lt => ?_⟩
  simpa [diagonal_pow, e] using! map_negligible (M' := M.tensor N) (N' := M.tensor N) (d := k) ⟨⟨(· ⊗ₖ 1), fun _ _ => add_kronecker ..⟩, fun _ _ => smul_kronecker ..⟩ (h.mem k lt)
    (fun _ m => of_slides ⟨⟨(· ⊗ₖ 1), fun _ _ => add_kronecker ..⟩, fun _ _ => smul_kronecker ..⟩ _ m fun _ _ h =>
      mem_slides ((h.kron_one N).submatrix (.refl _) (Same.cons_tensor ..).symm) fun _ _ => rfl) fun _ h => h.kron_one N

theorem HasNegligiblePowers.same (h : HasNegligiblePowers M n z) {e} (s : Same N M e) : HasNegligiblePowers N n (z ∘ e) :=
  ⟨by simpa using h.hom.submatrix s s, fun k lt => by
    simpa [diagonal_pow] using! map_negligible (M' := N) (N' := N) (d := k) (reindexLinearEquiv _ _ e.symm e.symm).toLinearMap (h.mem k lt)
      (fun _ m => of_slides (reindexLinearEquiv _ _ e.symm e.symm).toLinearMap _ m fun _ _ h => mem_slides (h.submatrix s (s.cons _)) fun _ _ => rfl) fun _ h => h.submatrix s s⟩

theorem HasNegligiblePowers.sub (p : HasNegligiblePowers M n z) (q : HasNegligiblePowers M n z') : HasNegligiblePowers M (2 * n) (z - z') := by
  refine ⟨(p.hom.sub q.hom).congr (diagonal_sub ..), fun k lt => ?_⟩
  rw [diagonal_pow, sub_pow, ← diagonalRingHom_apply, map_sum]
  refine sum_mem fun j m => ?_
  rw [Finset.mem_range] at m
  suffices diagonal z ^ j * diagonal z' ^ (k - j) ∈ negligible M M k by
    convert zsmul_mem this ((-1) ^ (j + k) * k.choose j) using 1
    simp only [← diagonalRingHom_apply, ← map_pow, ← map_mul, ← map_zsmul]; congr 1; simp; ring
  obtain l | l := lt_or_ge n j
  exacts [negligible_mul (p.mem j l) (q.hom.pow _), mul_negligible (p.hom.pow _) (q.mem _ (by omega))]

variable {q R : ℕ} (T : Trace V W q R w) (big : 1 < q) {φ ψ : Loop u w}

theorem tr_zero (le : u.length ≤ R) : T.tr u d 0 = 0 := by simpa using T.linear (d := d) 1 le .zero .zero

theorem tr_add (le : u.length ≤ R) (a : IsLoop d φ) (b : IsLoop d ψ) : T.tr u d (φ + ψ) = T.tr u d φ + T.tr u d ψ := by simpa using T.linear 1 le a b

def create (u : List C.Node) (v : Sub w → Frac ι) : Loop u w := .of fun y x => if y.1 = x then walk u x.1 • v y.2 else 0

theorem isLoop_create {v} (m : v ∈ onto w {1} d) : IsLoop d (create u v) :=
  ⟨fun y x ne => by simp [create, smul_eq_zero_iff_eq] at ne; simp [wordOf_endpoint, ne.1, show walk w y.2.1 = 1 from not_imp_comm.1 (m.2 _) ne.2],
    fun k => Obj.congr (Obj.pair_mem k m.1 rfl) (by simp [Obj.pair, create, mulVec, dotProduct, wordOf_endpoint, mul_comm])⟩

include big

theorem tr_smul (le : u.length ≤ R) {r} (m : r ∈ forms ι 1) (h : IsLoop d φ) : T.tr u (1 + d) (r • φ) = 0 := by
  have := T.cyclic le le (IsHom.one.left m (add_zero 1)) h
  simp only [smul_kronecker, one_kronecker_one, smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, zpow_one] at this
  exact (smul_eq_zero_iff_right (sub_ne_zero.2 (mod_cast big.ne' : (q : ℂ) ≠ 1))).1 (by rw [sub_smul, ← this, one_smul, sub_self])

theorem tr_slide (lt : u.length < R) {s : C.Node} {B} (h : IsHom (H u) (((H u).tensor (H w)).cons s.aff) d B) {f} (z : T.B s f = 0) :
    T.tr u d (B.submatrix (Prod.mk false) id) f = 0 := by
  obtain ⟨d, rfl⟩ : ∃ k, 1 + k = d := add_left_surjective 1 d
  have a := (Same.word Node.aff s u).symm
  have b := (a.tensor (.refl (H w))).trans (Same.cons_tensor ..)
  have dot {I : Type} [Fintype I] [DecidableEq I] (M : Obj C I) : IsHom (M.cons s.aff) M 0 (.submatrix 1 (Prod.mk false) id) :=
    ⟨fun y x ne => by simp [one_apply] at ne; simp [← ne], fun m => Obj.congr m.1 (by simp [mulVec, dotProduct, one_apply])⟩
  obtain ⟨Ψ, hom, e⟩ : ∃ Ψ : Loop (s :: u) w, IsLoop d Ψ ∧ ∀ b c y v x, Ψ (.cons (b, y), v) (.cons (c, x)) = step s.aff c • (B (b ^^ c, y, v) x / root s.aff) := by
    refine ⟨_, (IsHom.of_up (A := .of fun y x => step s.aff x.1 • (B (y.1 ^^ x.1, y.2) x.2 / root s.aff)) ?_
      fun m => Obj.congr (Obj.up_mem _ (h.maps m).2) ?_).submatrix a b, by simp⟩
    · rintro ⟨b, y⟩ ⟨c, x⟩ ne
      have := h.ep _ _ (div_ne_zero_iff.1 (right_ne_zero_of_smul (a := step s.aff c) (b := B (b ^^ c, y) x / _) ne)).1
      simp only [Obj.cons_ep, ← this]; cases b <;> cases c <;> simp
    rintro ⟨_ | _, y⟩ <;> simp [mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, smul_sub] <;> congr! 1 <;> ring
  let ρ : Mat (s :: u) (s :: u) := diagonal fun x => (2 : ℂ) • divisor (s :: u) 0 x.1 - root s.aff
  have r : IsHom (H _) (H _) 1 ρ := .diagonal fun m => mul_mem_word (sub_mem (Submodule.smul_mem _ 2 (divisor_mem _ 0)) (const_mem_word (root_mem _) _)) m
  have loop : IsLoop (1 + d) (B.submatrix (Prod.mk false) id) := ((dot _).mul h).congr (by ext; simp [mul_apply, one_apply]) (zero_add _)
  have h' := h.submatrix (.refl _) b
  have dot := (dot _).submatrix a (.refl _)
  have one : ρ ⊗ₖ (1 : Mat w w) * Ψ + Ψ * ρ = Loop.cons s (B.submatrix (Prod.mk false) id + B.submatrix (Prod.mk false) id) := by
    ext ⟨y, v⟩ x
    obtain ⟨⟨⟨b, y⟩, rfl⟩, ⟨c, x⟩, rfl⟩ := And.intro (Sub.cons.surjective y) (Sub.cons.surjective x)
    rw [← diagonal_one, diagonal_kronecker_diagonal]
    cases b <;> cases c <;> simp [ρ, e, divisor, Loop.cons, two_smul, field]
  have two : root s.aff • Ψ + Ψ * ρ = (fun {X : Loop (s :: u) w} (_ : IsLoop (1 + d) X) => X + X) (h'.mul dot) := by
    ext ⟨y, v⟩ x
    obtain ⟨⟨⟨b, y⟩, rfl⟩, ⟨c, x⟩, rfl⟩ := And.intro (Sub.cons.surjective y) (Sub.cons.surjective x)
    simp only [Matrix.add_apply, ρ, mul_diagonal]
    cases c <;> simp [e, divisor, two_smul, mul_apply, one_apply, field]
  replace one := congr(T.tr _ (1 + d) $one f)
  replace two := congr(T.tr _ (1 + d) $two f)
  have le : (s :: u).length ≤ R := lt
  have turn := T.cyclic le lt.le dot h'
  rw [show _ ⊗ₖ _ * _ = B.submatrix (Prod.mk false) id by ext; simp [mul_apply, Fintype.sum_prod_type, one_apply, Sub.sum_cons], zero_add] at turn
  rw [tr_add T le ((r.kron_one _).mul hom) (hom.mul r), T.cyclic le le r hom, T.cons s lt (loop.add loop)] at one
  rw [tr_add T le (hom.left (root_mem _)) (hom.mul r), tr_smul T big le (root_mem _) hom, tr_add T le (h'.mul dot) (h'.mul dot)] at two
  refine (smul_eq_zero_iff_right (show (2 * (q + 1) : ℂ) ≠ 0 by norm_cast)).1 ?_
  simp only [turn, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, z, map_zero, zero_add, zpow_one, zpow_zero] at one two ⊢
  linear_combination (norm := module) one - (q + 1 : ℂ) • two

theorem tr_short (h : IsAmple l) {D D' : List C.Node} (e : w = D ++ D') {v} (m : v ∈ onto w {1} d) (lt : u.length < R) (high : 2 * longest C < n) {f}
    (z : ∀ i, T.B (.inl i) f = 0) : T.tr [] (n + d) (.of fun y _ => l (walk D y.2.1) ^ n * v y.2) ((u.map T.B).prod f) = 0 := by
  have mem (n : ℕ) : (fun y => l (walk D y.1) ^ n * v y) ∈ onto w {1} (n + d) := ⟨by
    induction n with
    | zero => simpa using m.1
    | succ n ih => exact Obj.congr (mul_mem_word (cocycle_mem h.mul h.mem w D.length) ih rfl) fun _ => by simp [e]; ring, fun x k => mul_eq_zero_of_right _ (m.2 x k)⟩
  trans T.tr u.reverse (n + d) (create _ fun y => l (walk D y.1) ^ n * v y) f
  · clear z
    induction u using List.reverseRecOn generalizing f with
    | nil => congr 2; ext y x; simp [create, Subsingleton.elim y.1 x]
    | append_singleton u s ih =>
      simp only [List.length_append] at lt
      rw [List.reverse_concat', List.map_append, List.prod_append, End.mul_apply, ih (by omega)]
      refine congr($(T.cons s (u := u.reverse) (by simp; omega) (isLoop_create (mem n))) f).symm.trans ?_
      congr 2; ext ⟨y, v⟩ x
      obtain ⟨⟨⟨b, y⟩, rfl⟩, ⟨c, x⟩, rfl⟩ := And.intro (Sub.cons.surjective y) (Sub.cons.surjective x)
      simp [Loop.cons, create, ite_and, mul_smul]
  rw [← List.length_reverse] at lt
  generalize u.reverse = u at lt
  obtain ⟨a, p, _, ⟨b, q, rfl⟩, e⟩ := (Submodule.mem_sup (x := create u fun y => l (walk D y.1) ^ n * v y)).1 <| show _ ∈ negligible (H u) ((H u).tensor (H w)) (n + d) by
    subst e
    convert mul_negligible (M := H u) .one (negligible_mul (((((dies_longest_of_isAmple h (u ++ D)).same (Same.append ..)).tensor (H D')).same
      (((Same.refl _).tensor (Same.append ..).symm).trans (Same.assoc ..).symm) |>.sub ((dies_longest_of_isAmple h u).tensor _)).mem n high) (isLoop_create m) (add_comm ..)) (zero_add _) using 1
    ext ⟨y, v⟩ x
    obtain ⟨v, rfl⟩ := Sub.append.surjective v
    simp +contextual [diagonal_pow, create, walk_append, h.mul]
  rw [← e, DistribSMul.toLinearMap_apply, tr_add T lt.le (slides_le p) (IsHom.left δ_mem q), show T.tr u (n + d) (δ • b) = 0 by simpa using tr_smul T big lt.le δ_mem q, add_zero]
  exact (of_slides .id ⟨⟨⟨{a | IsLoop (n + d) a ∧ T.tr u (n + d) a f = 0}, fun p q => ⟨p.1.add q.1, by simp [tr_add T lt.le p.1 q.1, p.2, q.2]⟩⟩, .zero, by simp [tr_zero T lt.le]⟩,
    fun c _ p => ⟨p.1.smul c, by simpa [tr_zero T lt.le, p.2] using congr($(T.linear c lt.le p.1 .zero) f)⟩⟩ p fun i _ h =>
      ⟨slides_le (mem_slides h fun _ _ => rfl), tr_slide T big lt h (z i)⟩).2

end ArthurParameters.Ramified
