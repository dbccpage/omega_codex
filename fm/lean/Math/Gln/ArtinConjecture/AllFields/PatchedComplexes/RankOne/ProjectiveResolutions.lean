import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Pat.RankOne₂
open CategoryTheory ArtinAllFields.CyclicPatchedModules Module
variable {A L M N : Type} [CommRing A] [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {P Q Y : Cx A}

theorem exists_lift [Module.Projective A M] (f : M →ₗ[A] N) (g : L →ₗ[A] N) (h : ∀ x, ∃ z, g z = f x) : ∃ a : M →ₗ[A] L, ∀ x, g (a x) = f x :=
  (projective_lifting_property g.rangeRestrict (f.codRestrict _ h) g.surjective_rangeRestrict).imp fun _ e x => congrArg Subtype.val (LinearMap.congr_fun e x)

def downRec {T : ℤ → Type} (t : ∀ k, T k) (s : ∀ k, T (k + 1) → T k) (k : ℤ) : T k := if k < 0 then s k (downRec t s (k + 1)) else t k
termination_by (-k).toNat

theorem down_ind {G : ℤ → Prop} (z : ∀ k ≥ 0, G k) (s : ∀ k < 0, G (k + 1) → G k) (k) : G k :=
  if h : k < 0 then s k h (down_ind z s (k + 1)) else z k (by omega)
termination_by (-k).toNat

theorem down_choice {T : ℤ → Type} (t₀ : ∀ k, T k) (G : ∀ k, T k → Prop) (r : ∀ k, T k → T (k + 1) → Prop) (z : G 0 (t₀ 0))
    (s : ∀ k < 0, ∀ b, G (k + 1) b → ∃ a, G k a ∧ r k a b) : ∃ t : ∀ k, T k, (∀ k ≥ 0, t k = t₀ k) ∧ ∀ k < 0, r k (t k) (t (k + 1)) := by
  have ne (k) : Nonempty (T k) := ⟨t₀ k⟩
  choose! s a b using s
  have : ∀ k ≤ 0, G k (downRec t₀ s k) := down_ind (fun k a b => by rw [le_antisymm b a, downRec]; exact z) fun k l ih _ => by
    rw [downRec, if_pos l]; exact a k l _ (ih l)
  exact ⟨downRec t₀ s, fun k l => by rw [downRec, if_neg (by omega)], fun k l => by rw [downRec.eq_1 _ _ k, if_pos l]; exact b k l _ (this _ l)⟩

def mkHom (f : ∀ k, P.X k →ₗ[A] Q.X k) (h : ∀ k x, dif Q k (k + 1) (f k x) = f (k + 1) (dif P k _ x)) : P ⟶ Q :=
  ⟨fun k => ModuleCat.ofHom (f k), by rintro k _ rfl; exact ModuleCat.hom_ext (LinearMap.ext (h k))⟩

variable (P Q) in
def at' (k : ℤ) : (P ⟶ Q) →ₗ[A] P.X k →ₗ[A] Q.X k := ⟨⟨fun f => (f.f k).hom, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem sum_at {C : Type} [Fintype C] (f : C → (P ⟶ Q)) (k x) : (∑ c, f c).f k x = ∑ c, (f c).f k x := map_sum ((at' P Q k).flip x) f _

variable (P Q) in
def NullMapsInDegree (𝔠 : Ideal A) (k : ℤ) : Submodule A (P ⟶ Q) := (nulls P Q 𝔠 k k).comap (at' P Q k)

variable {𝔠 𝔡 : Ideal A} {k : ℤ} {f : P ⟶ Q}
theorem null_mat : Null 𝔠 0 (mat f) ↔ ∀ k, f ∈ NullMapsInDegree P Q 𝔠 k := by simp [null_iff, NullMapsInDegree, at']
theorem mem_null_mono (h : f ∈ NullMapsInDegree P Q 𝔠 k) (le : 𝔠 ≤ 𝔡) : f ∈ NullMapsInDegree P Q 𝔡 k := let ⟨a, b, h⟩ := h; ⟨a, b, small_mono le h⟩
theorem comp_mem_null_of_left (h : f ∈ NullMapsInDegree P Q 𝔠 k) (g : Q ⟶ Y) : f ≫ g ∈ NullMapsInDegree P Y 𝔠 k := by
  have := (isCh_zero_mat g).post_nulls h k; rwa [mat_same] at this
theorem comp_mem_null_of_right (h : f ∈ NullMapsInDegree P Q 𝔠 k) (g : Y ⟶ P) : g ≫ f ∈ NullMapsInDegree Y Q 𝔠 k := by
  have := (isCh_zero_mat g).pre_nulls h k; rwa [mat_same] at this
theorem smul_mem_null {a} (h : a ∈ 𝔠) (f) : a • f ∈ NullMapsInDegree P Q 𝔠 k := ⟨0, 0, by simpa using Submodule.smul_mem_smul h (Submodule.mem_top (R := A) (x := at' P Q k f))⟩

variable (P Y) in
def Dom : Prop := ∃ (C : Type) (_ : Fintype C) (π : C → (Y ⟶ P)) (ι : C → (P ⟶ Y)), ∀ k, 𝟙 Y - ∑ c, π c ≫ ι c ∈ NullMapsInDegree Y Y ⊥ k

theorem Dom.nl (h : Dom P Q) (h' : Dom P Y) {f : Q ⟶ Y} (z : ∀ a b, a ≫ f ≫ b ∈ NullMapsInDegree P P 𝔠 k) : f ∈ NullMapsInDegree Q Y 𝔠 k := by
  have this (b) : f ≫ b ∈ NullMapsInDegree Q P 𝔠 k := by
    obtain ⟨C, _, π, ι, h⟩ := h
    simpa [Preadditive.sum_comp] using add_mem (comp_mem_null_of_left (mem_null_mono (h k) bot_le) (f ≫ b)) (sum_mem (t := .univ) fun c _ => comp_mem_null_of_right (z (ι c) b) (π c))
  obtain ⟨C, _, π, ι, h⟩ := h'
  simpa [Preadditive.comp_sum] using add_mem (comp_mem_null_of_right (mem_null_mono (h k) bot_le) f) (sum_mem (t := .univ) fun c _ => comp_mem_null_of_left (this (π c)) (ι c))

variable (P) in
structure IsRes (ε : P.X 0 →ₗ[A] N) : Prop where
  proj : ∀ k, Module.Projective A (P.X k)
  pos : ∀ k > 0, Subsingleton (P.X k)
  exact : ∀ i k, i + 1 = k → k < 0 → Function.Exact (dif P i k) (dif P k (k + 1))
  zero : Function.Exact (dif P (-1) 0) ε
  surj : Function.Surjective ε

namespace IsRes
variable {ε : P.X 0 →ₗ[A] N} {ε' : Q.X 0 →ₗ[A] N} (h : IsRes P ε)
include h

theorem nl {f : P ⟶ P} (z : ∀ x, ε (f.f 0 x) = 0) (k) : f ∈ NullMapsInDegree P P ⊥ k := by
  have := h.proj
  suffices ∀ k i, i + 1 = k → ∃ (a : P.X k →ₗ[A] P.X i) (b : P.X (k + 1) →ₗ[A] P.X k), ∀ x, f.f k x = dif P i k (a x) + b (dif P k _ x) by
    obtain ⟨a, b, e⟩ := this k (k - 1) (by omega)
    exact ⟨a, b, by rw [Submodule.bot_smul, Submodule.mem_bot]; ext x; simp [at', e]⟩
  refine down_ind (fun k l i e => ?_) fun k l ih i e => ?_
  · obtain rfl | l := l.eq_or_lt
    · obtain rfl : i = -1 := by omega
      obtain ⟨a, e⟩ := exists_lift (f.f 0).hom (dif P (-1) 0) fun x => (h.zero _).1 (z x)
      exact ⟨a, 0, fun x => by simp [e]⟩
    exact ⟨0, 0, fun _ => (h.pos k l).elim _ _⟩
  obtain ⟨b, c, H⟩ := ih k rfl
  obtain ⟨a, e⟩ := exists_lift ((f.f k).hom - b ∘ₗ dif P k _) (dif P i k) fun x => (h.exact i k e l _).1 (by simp [← hom_dif, H])
  exact ⟨a, b, fun x => by simp [e]⟩

theorem exists_map (h' : IsRes Q ε') : ∃ f : P ⟶ Q, ∀ x, ε' (f.f 0 x) = ε x := by
  have := h.proj
  obtain ⟨a, ha⟩ := exists_lift ε ε' fun _ => h'.surj _
  obtain ⟨t, z, c⟩ := down_choice (T := fun k => P.X k →ₗ[A] Q.X k) (Pi.single 0 a) (fun k f => ∀ i, i + 1 = k → ∀ x, ∃ z, dif Q i k z = f (dif P i k x))
    (fun k f g => ∀ x, dif Q k (k + 1) (f x) = g (dif P k _ x))
    (fun i e x => by
      obtain rfl : i = -1 := by omega
      exact (h'.zero _).1 (by rw [Pi.single_eq_same, ha, h.zero.apply_apply_eq_zero]))
    fun k l b H => (exists_lift (b ∘ₗ dif P k _) _ (H k rfl)).imp fun a e => ⟨fun i q x => (h'.exact i k q l _).1 (by simp [e]), e⟩
  exact ⟨mkHom t fun k => if l : k < 0 then c k l else fun _ => (h'.pos _ (by omega)).elim _ _, fun x => by simp [mkHom, z, ha]⟩

theorem dom (h' : IsRes Q ε') : ∃ (π : Q ⟶ P) (ι : P ⟶ Q), Null ⊥ 0 (mat (𝟙 Q - π ≫ ι)) := by
  obtain ⟨π, a⟩ := h'.exists_map h
  obtain ⟨ι, b⟩ := h.exists_map h'
  exact ⟨π, ι, null_mat.2 (h'.nl fun x => by simp [a, b])⟩

end IsRes
namespace IsRes
variable {ε : P.X 0 →ₗ[A] A ⧸ 𝔠} (h : IsRes P ε)
include h

theorem isLine : IsLine P ⊥ 0 𝔠 := by
  have b (y) : y ∈ boundary₂ P ⊥ 0 ↔ ε y = 0 := by simp [mem_boundaries_iff_sub_mem_smul_top (show (-1 : ℤ) + 1 = 0 from rfl), h.zero y, sub_eq_zero, eq_comm (a := y)]
  obtain ⟨v, e⟩ := h.surj 1
  have s (a : A) : ε (a • v) = Ideal.Quotient.mk _ a := by simp [e, Algebra.smul_def]
  refine ⟨⟨fun i l y _ => by rw [(h.pos i l).elim y 0]; exact zero_mem _, v, ?_, fun y _ => ?_, fun a => by rw [b, s, Ideal.Quotient.eq_zero_iff_mem]⟩,
    fun i l y m => Submodule.mem_sup_left ((h.exact (i - 1) i (by omega) l y).1 (by simpa [cyc] using m))⟩
  · rw [mem_cyc_iff (zero_add 1), (h.pos 1 one_pos).elim (dif P 0 1 v) 0]; exact zero_mem _
  exact (Ideal.Quotient.mk_surjective (ε y)).imp fun a e => by rw [b, map_sub, s, e, sub_self]

theorem flat {B : Type} [CommRing B] {f : A →+* B} (fl : f.Flat) {Q : Cx B} {n : ℤ → ℕ} (b : ∀ k, Basis (Fin (n k)) A (P.X k))
    (c : ∀ k, Basis (Fin (n k)) B (Q.X k)) (m : ∀ i k, (dif Q i k).toMatrix (c i) (c k) = ((dif P i k).toMatrix (b i) (b k)).map f) :
    ∃ ε : Q.X 0 →ₗ[B] B ⧸ 𝔠.map f, IsRes Q ε := by
  algebraize [f]
  let e (k) := (Algebra.TensorProduct.basis B (b k)).equiv (c k) (.refl _)
  have sq (i k) : dif Q i k ∘ₗ (e i).toLinearMap = (e k).toLinearMap ∘ₗ (dif P i k).baseChange B := by
    apply (LinearMap.toMatrix (Algebra.TensorProduct.basis B (b i)) (c k)).injective
    rw [LinearMap.toMatrix_comp _ (c i), LinearMap.toMatrix_comp _ (Algebra.TensorProduct.basis B (b k)), LinearMap.toMatrix_baseChange, m]
    simp only [e, LinearMap.toMatrix_basis_equiv, Matrix.mul_one, Matrix.one_mul]; rfl
  let q : TensorProduct A B (A ⧸ 𝔠) ≃ₗ[B] B ⧸ 𝔠.map f := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B 𝔠).symm.toLinearEquiv
  exact ⟨q.toLinearMap ∘ₗ ε.baseChange B ∘ₗ (e 0).symm.toLinearMap, fun k => .of_basis (c k), fun k l => have := h.pos k l; (e k).symm.subsingleton,
    fun i k a l => .of_ladder_linearEquiv_of_exact (sq _ _) (sq _ _) (Module.Flat.lTensor_exact B (h.exact i k a l)),
    .of_ladder_linearEquiv_of_exact (e₃ := q) (f₂₃ := ε.baseChange B) (sq _ _) (LinearMap.ext fun _ => by simp) (Module.Flat.lTensor_exact B h.zero),
    q.surjective.comp ((LinearMap.lTensor_surjective B h.surj).comp (e 0).symm.surjective)⟩

end IsRes

theorem exists_res [IsNoetherianRing A] (𝔠 : Ideal A) :
    ∃ (P : Cx A) (n : ℤ → ℕ) (_ : ∀ k, Basis (Fin (n k)) A (P.X k)) (ε : P.X 0 →ₗ[A] A ⧸ 𝔠), n 0 = 1 ∧ IsRes P ε := by
  obtain ⟨t, z, c⟩ := down_choice (T := fun _ => Σ n, Submodule A (Fin n → A)) (fun k => if k = 0 then ⟨1, LinearMap.ker (𝔠.mkQ ∘ₗ .proj 0)⟩ else ⟨0, ⊥⟩)
    (fun _ _ => True) (fun _ a b => ∃ D : (Fin a.1 → A) →ₗ[A] Fin b.1 → A, LinearMap.ker D = a.2 ∧ LinearMap.range D = b.2) trivial fun k _ b _ => by
      obtain ⟨n, f, s⟩ := Module.Finite.exists_fin' A b.2
      exact ⟨⟨n, LinearMap.ker (b.2.subtype ∘ₗ f)⟩, trivial, b.2.subtype ∘ₗ f, rfl, by simp [LinearMap.range_comp, LinearMap.range_eq_top.2 s]⟩
  choose! D k r using c
  obtain ⟨ε, n, s, e⟩ : ∃ ε : (Fin (t 0).1 → A) →ₗ[A] A ⧸ 𝔠, (t 0).1 = 1 ∧ Function.Surjective ε ∧ LinearMap.ker ε = (t 0).2 := by
    rw [z 0 le_rfl, if_pos rfl]; exact ⟨𝔠.mkQ ∘ₗ .proj 0, rfl, by rintro ⟨a⟩; exact ⟨fun _ => a, rfl⟩, rfl⟩
  have pos (k) (l : k > 0) : Subsingleton (Fin (t k).1 → A) := by rw [z k l.le, if_neg l.ne']; infer_instance
  have ex (i) (l : i + 1 < 0) : Function.Exact (D i) (D (i + 1)) := LinearMap.exact_iff.2 ((k _ l).trans (r i (by omega)).symm)
  let P : Cx A := .of (fun k => .of A (Fin (t k).1 → A)) (fun k => ModuleCat.ofHom (D k)) fun i => ModuleCat.hom_ext (LinearMap.ext fun x =>
    if l : i + 1 < 0 then (ex i l).apply_apply_eq_zero x else (pos _ (by omega)).elim _ _)
  have d (k) : dif P k (k + 1) = D k := by simp [dif, P]
  refine ⟨P, fun k => (t k).1, fun k => Pi.basisFun A _, ε, n, fun k => .of_basis (Pi.basisFun A _), pos, ?_,
    LinearMap.exact_iff.2 (e.trans ((congrArg LinearMap.range (d (-1))).trans (r (-1) (by omega))).symm), s⟩
  rintro i _ rfl l; rw [d, d]; exact ex i l

end ArtinAllFields.Pat.RankOne₂
