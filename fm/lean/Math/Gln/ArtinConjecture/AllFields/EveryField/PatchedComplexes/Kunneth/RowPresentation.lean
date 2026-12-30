import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open CategoryTheory Ch Function
variable {R A : Type} [CommRing R] [CommRing A]

section
variable {L L' F : Type} [AddCommGroup L] [Module R L] [DifferentialGrading L] [AddCommGroup L'] [Module A L'] [DifferentialGrading L'] [FunLike F L L'] [AddMonoidHomClass F L L']
  (h : IsDifferentialGraded R L) (k : IsDifferentialGraded A L')

theorem exists_degreeProjection (i : ℤ) : ∃ F : L →ₗ[R] h.cx.X i, ∀ j x, x ∈ DifferentialGrading.X j → h.val i (F x) = if j = -i then x else 0 := by
  obtain ⟨G, e⟩ := KunnethModels.exists_map (P := L) h fun j => if j = -i then .id else 0
  replace e (j x) (m : x ∈ DifferentialGrading.X j) : G x = if j = -i then x else 0 := by rw [e m]; split_ifs <;> rfl
  refine ⟨G.codRestrict (h.term i) (KunnethModels.ind h (fun j x m => ?_) fun x y a b => by rw [map_add]; exact add_mem a b), e⟩
  rw [e _ _ m]
  split_ifs with q
  exacts [show x ∈ DifferentialGrading.X (-i) from q ▸ m, zero_mem _]

def pr (i : ℤ) : L →ₗ[R] h.cx.X i := (exists_degreeProjection h i).choose

theorem val_degreeProjection {i j x} (m : x ∈ DifferentialGrading.X j) : h.val i (pr h i x) = if j = -i then x else 0 := (exists_degreeProjection h i).choose_spec j x m

@[simp] theorem degreeProjection_val (i x) : pr h i (h.val i x) = x := h.val_injective (by rw [val_degreeProjection h (h.val_mem x), if_pos rfl])

theorem map_pr (f : F) (dg : Deg 0 f) (i) : ∀ x, f (h.val i (pr h i x)) = k.val i (pr k i (f x)) :=
  KunnethModels.ind h (fun j x m => by rw [val_degreeProjection h m, val_degreeProjection k (dg m), add_zero, apply_ite f, map_zero]) (by simp +contextual)

include h k in
theorem mem_of_inj (f : F) (dg : Deg 0 f) (inj : Injective f) {j x} (m : f x ∈ DifferentialGrading.X j) : x ∈ DifferentialGrading.X j := by
  have : h.val (-j) (pr h _ x) = x := inj (by rw [map_pr h k f dg, val_degreeProjection k m, if_pos (by simp)])
  simpa only [this, neg_neg] using h.val_mem (pr h (-j) x)

theorem exists_val_map {N : Type} [AddCommGroup N] [Module R N] (f : ∀ i, h.cx.X i →ₗ[R] N) : ∃ G : L →ₗ[R] N, ∀ i x, G (h.val i x) = f i x := by
  obtain ⟨G, e⟩ := KunnethModels.exists_map h fun j => f (-j) ∘ₗ pr h (-j)
  exact ⟨G, fun i x => by rw [e (h.val_mem x), neg_neg]; simp⟩
end

variable {M M' M'' : ℤ → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, DifferentialGrading (M a)] [∀ a, AddCommGroup (M' a)] [∀ a, Module R (M' a)] [∀ a, DifferentialGrading (M' a)]
  [∀ a, AddCommGroup (M'' a)] [∀ a, Module R (M'' a)] [∀ a, DifferentialGrading (M'' a)] {s : Set ℤ} {o o' o'' a n n' e : ℤ}

section
variable {L L' F : Type} [AddCommGroup L] [DifferentialGrading L] [AddCommGroup L'] [DifferentialGrading L'] [FunLike F L L'] [AddMonoidHomClass F L L'] {x y : L}

structure Gen (s : Set ℤ) (o a n : ℤ) (x : L) : Prop where
  mem : x ∈ DifferentialGrading.X (a - n - o)
  col : a ∉ s → x = 0

theorem Gen.zero : Gen s o a n (0 : L) := ⟨zero_mem _, fun _ => rfl⟩
theorem Gen.add (g : Gen s o a n x) (g' : Gen s o a n y) : Gen s o a n (x + y) := ⟨add_mem g.1 g'.1, fun h => by rw [g.2 h, g'.2 h, add_zero]⟩
theorem Gen.cast (g : Gen s o a n x) (q : n' + o' = n + o) : Gen s o' a n' x := ⟨by convert g.1 using 2; omega, g.2⟩
theorem Gen.map (g : Gen s o a n x) (f : F) (dg : Deg e f) (q : n' + o' + e = n + o) : Gen s o' a n' (f x) :=
  ⟨by rw [show a - n' - o' = a - n - o + e by omega]; exact dg g.1, fun h => by rw [g.2 h, map_zero]⟩
end

structure Pres (s : Set ℤ) (δ : ∀ a, M a →ₗ[R] M (a + 1)) (o : ℤ) (Y : ArtinAllFields.OperatorCalculus.Cx R) where
  of : ∀ a n, M a →ₗ[R] Y.X n
  dg : ∀ a, IsDifferentialGraded R (M a)
  deg : ∀ a, Deg 0 (δ a)
  next : ∀ a, a + 1 ∉ s → δ a = 0
  d_of : ∀ {a n n' x}, Gen s o a n x → n + 1 = n' → (Y.d n n').hom (of a n x) = of (a + 1) n' (δ a x) + a.negOnePow • of a n' (d x)
  ext : ∀ {n} {N : Type} [AddCommGroup N] [Module R N] {f g : Y.X n →ₗ[R] N}, (∀ a x, Gen s o a n x → f (of a n x) = g (of a n x)) → f = g
  desc : ∀ (n) {N : Type} [AddCommGroup N] [Module R N] (f : ∀ a, M a →ₗ[R] N), ∃ F : Y.X n →ₗ[R] N, ∀ {a x}, Gen s o a n x → F (of a n x) = f a x

namespace Pres
variable {δ : ∀ a, M a →ₗ[R] M (a + 1)} {δ' : ∀ a, M' a →ₗ[R] M' (a + 1)} {δ'' : ∀ a, M'' a →ₗ[R] M'' (a + 1)} {Y Y' Y'' : ArtinAllFields.OperatorCalculus.Cx R}
  (P : Pres s δ o Y) (P' : Pres s δ' o' Y') (P'' : Pres s δ'' o'' Y'')

include P in
theorem gen_d {x : M a} (g : Gen s o a n x) (q : n + 1 = n') : Gen s o a n' (d x) := g.map (e := -1) d (P.dg a).deg_dLin (by omega)

include P in
theorem gen_δ {x : M a} (g : Gen s o a n x) (q : n + 1 = n') : Gen s o (a + 1) n' (δ a x) :=
  ⟨by rw [show a + 1 - n' - o = a - n - o + 0 by omega]; exact P.deg a g.1, fun h => by rw [P.next a h]; rfl⟩

def Lies (f : ∀ a, M a → M' a) (F : Y ⟶ Y') : Prop := ∀ ⦃a n x⦄, Gen s o a n x → Gen s o' a n (f a x) ∧ (F.f n).hom (P.of a n x) = P'.of a n (f a x)

theorem exists_lies (f : ∀ a, M a →ₗ[R] M' a) (hom : ∀ a, IsHom e (f a)) (q : o' + e = o) (c : ∀ a x, f _ (δ a x) = δ' a (f a x)) :
    ∃ F, P.Lies P' (fun a => f a) F := by
  choose F h using fun n => P.desc n fun a => P'.of a n ∘ₗ f a
  have G {a n x} (g : Gen s o a n x) : Gen s o' a n (f a x) := g.map _ (hom a).deg (by omega)
  refine ⟨⟨fun n => ModuleCat.ofHom (F n), fun n n' (r : n + 1 = n') => ModuleCat.hom_ext (P.ext fun a x g => ?_)⟩, fun a n x g => ⟨G g, h n g⟩⟩
  change (Y'.d n n').hom (F n _) = F n' ((Y.d n n').hom _)
  rw [P.d_of g r, map_add, Units.smul_def, map_zsmul, h n g, h n' (P.gen_δ g r), h n' (P.gen_d g r)]
  simp only [LinearMap.comp_apply, P'.d_of (G g) r, c, (hom a).comm, Units.smul_def]

theorem lies_id : P.Lies P (fun _ x => x) (𝟙 Y) := fun _ _ _ g => ⟨g, rfl⟩

variable {P P' P''} {f g : ∀ a, M a → M' a} {F G : Y ⟶ Y'}

theorem Lies.congr (l : P.Lies P' f F) (e : ∀ a x, g a x = f a x) : P.Lies P' g F := fun a _ x h => e a x ▸ l h

theorem Lies.comp (l : P.Lies P' f F) {g G} (l' : P'.Lies P'' g G) : P.Lies P'' (fun a x => g a (f a x)) (F ≫ G) :=
  fun _ n _ h => ⟨(l' (l h).1).1, (congrArg (G.f n).hom (l h).2).trans (l' (l h).1).2⟩

theorem Lies.unique (l : P.Lies P' f F) (l' : P.Lies P' f G) : F = G :=
  HomologicalComplex.hom_ext _ _ fun _ => ModuleCat.hom_ext (P.ext fun _ _ h => (l h).2.trans (l' h).2.symm)

theorem Lies.sum {f : ℕ → ∀ a, M a → M' a} {F : ℕ → (Y ⟶ Y')} (l : ∀ k, P.Lies P' (f k) (F k)) (t : Finset ℕ) :
    P.Lies P' (fun a x => ∑ k ∈ t, f k a x) (∑ k ∈ t, F k) := fun a n x h => by
  induction t using Finset.induction_on with
  | empty => exact ⟨.zero, by simp⟩
  | insert k t m i =>
    simp only [Finset.sum_insert m, map_add]
    exact ⟨(l k h).1.add i.1, congrArg₂ (· + ·) (l k h).2 i.2⟩

theorem Lies.htpy (l : P.Lies P' f F) (l' : P.Lies P' g G) (h : ∀ a, M a →ₗ[R] M' a) (dg : ∀ a, Deg (e + 1) (h a)) (q : o' + e = o)
    (c : ∀ a x, h _ (δ a x) = δ' a (h a x)) (eq : ∀ a x, f a x - g a x = d (h a x) + h a (d x)) : Nonempty (Homotopy F G) := by
  choose H k using fun n n' => P.desc n fun a => (a.negOnePow : ℤ) • P'.of a n' ∘ₗ h a
  refine ⟨fun i j => if j + 1 = i then ModuleCat.ofHom (H i j) else 0, fun _ _ n => if_neg n, fun n => ?_⟩
  rw [dNext_eq _ (i' := n + 1) (by simp), prevD_eq _ (j' := n - 1) (by simp), if_pos rfl, if_pos (by omega)]
  refine ModuleCat.hom_ext (P.ext fun a x m => ?_)
  change (F.f n).hom _ = H _ _ ((Y.d n (n + 1)).hom _) + (Y'.d (n - 1) n).hom (H _ _ _) + (G.f n).hom _
  rw [(l m).2, (l' m).2, P.d_of m rfl, map_add, Units.smul_def, map_zsmul, k _ _ m, k _ _ (P.gen_δ m rfl), k _ _ (P.gen_d m rfl), sub_eq_iff_eq_add.1 (eq a x)]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul, P'.d_of (m.map (n' := n - 1) _ (dg a) (by omega)) (sub_add_cancel n 1), c, map_add,
    Int.negOnePow_succ]
  obtain u | u := Int.units_eq_one_or a.negOnePow <;> simp [u] <;> abel

theorem shift (P : Pres s δ 0 Y) (o : ℤ) : ∃ Q : Pres s δ o (Y⟦o⟧), ∀ f F, P.Lies P f F → Q.Lies Q f (F⟦o⟧') := by
  have G {a n} {x : M a} (g : Gen s o a n x) : Gen s 0 a (n + o) x := g.cast (add_zero _)
  have G' {a n} {x : M a} (g : Gen s 0 a (n + o) x) : Gen s o a n x := g.cast (add_zero _).symm
  refine ⟨⟨fun a n => (((o * n).negOnePow : ℤ) • P.of a (n + o) : M a →ₗ[R] Y.X (n + o)), P.dg, P.deg, P.next, ?_, ?_, fun n N _ _ f => ?_⟩,
    fun f F l a n x g => ⟨G' (l (G g)).1, (map_zsmul (F.f (n + o)).hom _ _).trans (congrArg (_ • ·) (l (G g)).2)⟩⟩
  · rintro a n _ x g rfl
    change o.negOnePow • (Y.d (n + o) (n + 1 + o)).hom (((o * n).negOnePow : ℤ) • P.of a (n + o) x) =
      ((o * (n + 1)).negOnePow : ℤ) • P.of _ (n + 1 + o) (δ a x) + a.negOnePow • ((o * (n + 1)).negOnePow : ℤ) • P.of a (n + 1 + o) (d x)
    rw [map_zsmul, P.d_of (G g) (by omega), mul_add, mul_one, Int.negOnePow_add]
    simp only [Units.smul_def, Units.val_mul]; module
  · intro n N _ _ (f : Y.X (n + o) →ₗ[R] N) (g : Y.X (n + o) →ₗ[R] N) h
    exact P.ext (n := n + o) fun a x m => (smul_left_cancel_iff (o * n).negOnePow).1 ((map_zsmul f _ _).symm.trans ((h a x (G' m)).trans (map_zsmul g _ _)))
  · obtain ⟨F, h⟩ := P.desc (n + o) fun a => ((o * n).negOnePow : ℤ) • f a
    refine ⟨F, fun {a x} g => (map_zsmul F _ _).trans ?_⟩
    rw [h (G g), LinearMap.smul_apply, smul_smul, Int.units_coe_mul_self, one_smul]

theorem exact {P : Pres s δ 0 Y} {P' : Pres s δ' 0 Y'} {P'' : Pres s δ'' 0 Y''} {f : ∀ a, M a →ₗ[R] M' a} {g : ∀ a, M' a →ₗ[R] M'' a} {F G}
    (l : P.Lies P' (fun a => f a) F) (l' : P'.Lies P'' (fun a => g a) G)
    (h : ∀ a, IsHom 0 (f a) ∧ IsHom 0 (g a) ∧ Function.Injective (f a) ∧ Exact (f a) (g a) ∧ Surjective (g a)) (n) :
    Function.Injective (F.f n).hom ∧ Exact (F.f n).hom (G.f n).hom ∧ Surjective (G.f n).hom := by
  choose hf hg inj ex su using h
  let q (a) := (P'.dg a).val (n - a) ∘ₗ pr (P'.dg a) (n - a)
  let N := (F.f n).hom.range
  have fac (a) : ∃ t : M'' a →ₗ[R] Y'.X n ⧸ N, ∀ x, Gen s 0 a n x → t (g a x) = N.mkQ (P'.of a n x) := by
    by_cases m : a ∈ s
    swap; exact ⟨0, fun x k => by simp [k.2 m]⟩
    refine ⟨(g a).ker.liftQ (N.mkQ ∘ₗ P'.of a n ∘ₗ q a) (fun x z => ?_) ∘ₗ ((g a).quotKerEquivOfSurjective (su a)).symm.toLinearMap, fun x k => ?_⟩
    · obtain ⟨y, rfl⟩ := (ex a x).1 z
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨_, (l ⟨?_, (absurd m ·)⟩).2.trans (congrArg _ (map_pr (P.dg a) (P'.dg a) (f a) (hf a).deg (n - a) y))⟩
      simpa using (P.dg a).val_mem (pr (P.dg a) (n - a) y)
    · simp [q, val_degreeProjection _ k.1]
  choose t ht using fac
  obtain ⟨T, hT⟩ := P''.desc n t
  have TG : T ∘ₗ (G.f n).hom = N.mkQ := P'.ext fun a x k => by rw [LinearMap.comp_apply, (l' k).2, hT (l' k).1, ht a x k]
  refine ⟨?_, LinearMap.exact_of_comp_eq_zero_of_ker_le_range (P.ext fun a x k => ?_) fun x (z : _ = _) => ?_, ?_⟩
  · obtain ⟨J, j⟩ := P.desc n (DFinsupp.lsingle (R := R) (M := M))
    obtain ⟨J', j'⟩ := P'.desc n (DFinsupp.lsingle (R := R) (M := M'))
    have a : DFinsupp.lsum ℕ (P.of · n) ∘ₗ J = .id := P.ext fun a x k => by simp [j k]
    have b : J' ∘ₗ (F.f n).hom = DFinsupp.mapRange.linearMap f ∘ₗ J := P.ext fun a x k => by
      rw [LinearMap.comp_apply, (l k).2, j' (l k).1]; simp [j k]
    refine .of_comp (f := J') ?_
    rw [← LinearMap.coe_comp, b]
    exact ((DFinsupp.mapRange_injective _ fun a => map_zero (f a)).2 inj).comp (LinearMap.injective_of_comp_eq_id _ _ a)
  · exact (l.comp l' k).2.trans (by simp [(ex a).apply_apply_eq_zero])
  · exact (Submodule.Quotient.mk_eq_zero N).1 ((LinearMap.congr_fun TG x).symm.trans ((congrArg T z).trans T.map_zero))
  · have : (G.f n).hom.range.mkQ = 0 := P''.ext fun a x k => (Submodule.Quotient.mk_eq_zero _).2 <| by
      by_cases m : a ∈ s
      swap; simp [k.2 m]
      obtain ⟨y, rfl⟩ := su a x
      refine ⟨_, (l' (x := q a y) ⟨by simpa [q] using (P'.dg a).val_mem (pr (P'.dg a) (n - a) y), (absurd m ·)⟩).2.trans (congrArg _ ?_)⟩
      exact (map_pr (P'.dg a) (P''.dg a) (g a) (hg a).deg (n - a) y).trans (by simp [val_degreeProjection _ k.1])
    exact fun y => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun this y)

end ArtinAllFields.EF.Sh.PatchedKunneth.Row.Pres
