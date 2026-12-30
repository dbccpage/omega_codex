import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CoefficientPolynomials
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces.FaceGluing
open MonoidAlgebra
set_option maxHeartbeats 600000
variable {A k R E V L : Type} [CommRing A] [CommRing k] [CommRing R] [Ring E] [Algebra k E] [AddCommGroup V] [Module k V] (x : A →+* k) (𝔭 : Ideal A)

def Over (ρ : L → V) (e : V) : Prop := ∃ c ∉ 𝔭, ∃ (ι : Type) (_ : Fintype ι) (d : ι → A) (l : ι → L), x c • e = ∑ i, x (d i) • ρ (l i)

def Keeps (ρ' ρ : L → V) (y : A →+* R) (f' f : L → R) : Prop := ∀ (a : L) (c' c : A) (ι : Type) [Fintype ι] (d : ι → A) (l : ι → L),
  x c' • ρ' a + x c • ρ a = ∑ i, x (d i) • ρ (l i) → y c' * f' a + y c * f a = ∑ i, y (d i) * f (l i)

variable {P P' : Type*} [Ring P] [Ring P']

structure Coef (M : Subring P) (op : L → P) (v : P → k) (ℓ : E →ₗ[k] k) (ρ : L → E) : Prop where
  add : ∀ X Y, v (X + Y) = v X + v Y
  gen : ∃ s, M = .closure (Set.range op ∪ s) ∧ ∀ T ∈ s, ∃ t, ∀ X, ∀ Y ∈ M, v (X * T * Y) = x t * v (X * Y)
  word : ∀ w, v (FreeMonoid.lift op w) = ℓ (FreeMonoid.lift ρ w)

variable {x 𝔭} {M : Subring P} {M' : Subring P'} {op : L → P} {op' : L → P'} {v : P → k} {ℓ : E →ₗ[k] k} {ρ ρ' : L → E}

theorem Coef.mem (h : Coef x M op v ℓ ρ) (l) : op l ∈ M := by
  obtain ⟨s, rfl, -⟩ := h.gen; exact Subring.subset_closure (.inl ⟨l, rfl⟩)

section
variable [Algebra A E] (sm : ∀ (a : A) (e : E), x a • e = a • e)
include sm

theorem exists_acts {M : Type*} [Monoid M] (o : L → M) (v : M → k) (word : ∀ w, v (FreeMonoid.lift o w) = ℓ (FreeMonoid.lift ρ w)) :
    ∃ H : Subalgebra A (A[M] × E), (∀ z ∈ H, lin x v z.1 = ℓ z.2) ∧ (∀ l, (single (o l) 1, ρ l) ∈ H) ∧
      ∀ {z}, z ∈ H → ∀ T, (∀ X Y, v (X * T * Y) = lin x (fun T => v (X * T * Y)) z.1) → (single T 1, z.2) ∈ H := by
  let α := MonoidAlgebra.lift A A[M] (FreeMonoid L) ((of A M).comp (FreeMonoid.lift o))
  let β := MonoidAlgebra.lift A E (FreeMonoid L) (FreeMonoid.lift ρ)
  let H : Subalgebra A (A[M] × E) :=
    { carrier := {z | ∃ w, β w = z.2 ∧ ∀ X Y, lin x v (X * z.1 * Y) = lin x v (X * α w * Y)}
      add_mem' := fun ⟨w, a, b⟩ ⟨w', a', b'⟩ => ⟨w + w', by simp [a, a'], by simp [mul_add, add_mul, b, b']⟩
      mul_mem' := fun ⟨w, a, b⟩ ⟨w', a', b'⟩ => ⟨w * w', by simp [a, a'], fun X Y => by
        rw [Prod.fst_mul, ← mul_assoc, b', mul_assoc, b]; simp only [map_mul, mul_assoc]⟩
      algebraMap_mem' := fun a => ⟨algebraMap A _ a, β.commutes a, fun _ _ => by rw [α.commutes]; rfl⟩ }
  have lt (l) : (single (o l) 1, ρ l) ∈ H := ⟨single (.of l) 1, by simp [β], by simp [α]⟩
  have cg {z : A[M] × E} (m : z ∈ H) (T : M) (e : ∀ X Y : M, v (X * T * Y) = lin x (fun T : M => v (X * T * Y)) z.1) : (single T 1, z.2) ∈ H := by
    obtain ⟨w, a, b⟩ := m
    refine ⟨w, a, fun X Y => ?_⟩
    rw [← b, ← sub_eq_zero, ← lin_sub, ← sub_mul, ← mul_sub]
    exact kills_iff.1 (fun X Y => by rw [lin_sub, ← e]; simp) X Y
  have eq : ∀ z ∈ H, lin x v z.1 = ℓ z.2 := by
    rintro z ⟨w, a, b⟩
    specialize b 1 1; simp only [one_mul, mul_one] at b
    rw [← a, b]; clear a b
    induction w using induction_linear with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | single => simp [α, β, ← sm, word]
  exact ⟨H, eq, lt, cg⟩

theorem Coef.acts (h : Coef x M op v ℓ ρ) : ∃ H : Subalgebra A (A[M] × E), (∀ z ∈ H, lin x (fun X : M => v X) z.1 = ℓ z.2) ∧
    (∀ l, (single ⟨op l, h.mem l⟩ 1, ρ l) ∈ H) ∧ (∀ T, ∃ e ∈ Algebra.adjoin A (Set.range ρ), (single T 1, e) ∈ H) ∧
    ∀ e ∈ Algebra.adjoin A (Set.range ρ), ∃ F, (F, e) ∈ H := by
  let o (l) : M := ⟨op l, h.mem l⟩
  obtain ⟨H, eq, lt, cg⟩ := exists_acts sm (ℓ := ℓ) (ρ := ρ) o (fun X : M => v X) fun w =>
    (congrArg v (FreeMonoid.hom_map_lift M.subtype.toMonoidHom o w)).trans (h.word w)
  refine ⟨H, eq, lt, fun ⟨T, m⟩ => ?_, fun e m => ?_⟩; swap
  · obtain ⟨z, mz, rfl⟩ := Algebra.adjoin_le (S := H.map (.snd A _ _)) (Set.range_subset_iff.2 fun l => ⟨_, lt l, rfl⟩) m
    exact ⟨z.1, mz⟩
  obtain ⟨s, hs, sc⟩ := h.gen
  obtain ⟨v, rfl⟩ : ∃ f : P →+ k, ⇑f = v := ⟨.mk' v h.add, rfl⟩
  have m' := hs.le m
  induction m' using Subring.closure_induction with
  | mem T a =>
    obtain ⟨l, rfl⟩ | a := a
    · exact ⟨_, Algebra.subset_adjoin ⟨l, rfl⟩, lt l⟩
    obtain ⟨t, e⟩ := sc T a
    exact ⟨_, Subalgebra.algebraMap_mem _ t, cg (H.algebraMap_mem t) _ fun X Y => by simp [e _ _ Y.2]⟩
  | zero => exact ⟨0, zero_mem _, cg H.zero_mem _ (by simp)⟩
  | one => exact ⟨1, one_mem _, H.one_mem⟩
  | neg _ a i => obtain ⟨e, a, b⟩ := i (hs.ge a); exact ⟨_, sub_mem (zero_mem _) a, cg (H.sub_mem H.zero_mem b) _ (by simp [-zero_sub]; simp)⟩
  | add _ _ a a' i i' =>
    obtain ⟨e, a, b⟩ := i (hs.ge a); obtain ⟨e', a', b'⟩ := i' (hs.ge a')
    exact ⟨_, add_mem a a', cg (H.add_mem b b') _ (by simp [mul_add, add_mul])⟩
  | mul _ _ a a' i i' =>
    obtain ⟨e, a, b⟩ := i (hs.ge a); obtain ⟨e', a', b'⟩ := i' (hs.ge a')
    exact ⟨_, mul_mem a a', by simpa using H.mul_mem b b'⟩

theorem over_adjoin (q : 𝔭.IsPrime) (h : ∀ l, Over x 𝔭 ρ (ρ' l)) {e} (m : e ∈ Algebra.adjoin A (Set.range ρ')) : ∃ c ∉ 𝔭, c • e ∈ Algebra.adjoin A (Set.range ρ) := by
  induction m using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨l, rfl⟩ := m
    obtain ⟨c, n, ι, _, d, l, e⟩ := h l
    simp only [sm] at e
    exact ⟨c, n, by rw [e]; exact sum_mem fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _⟩
  | algebraMap a => exact ⟨1, q.one_notMem, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, n, a⟩ := a; obtain ⟨c', n', b⟩ := b
    exact ⟨_, q.mul_notMem n n', by simpa only [smul_add, smul_smul, mul_comm c'] using add_mem (Subalgebra.smul_mem _ a c') (Subalgebra.smul_mem _ b c)⟩
  | mul _ _ _ _ a b =>
    obtain ⟨c, n, a⟩ := a; obtain ⟨c', n', b⟩ := b
    exact ⟨_, q.mul_notMem n n', by rw [← smul_mul_smul_comm]; exact mul_mem a b⟩
end

def alike [Algebra A E] [Algebra A P] [Algebra A P'] (H' : Subalgebra A (P' × E)) (H : Subalgebra A (P × E)) : Subalgebra A (P' × P) where
  carrier := {z | ∃ e, (z.1, e) ∈ H' ∧ (z.2, e) ∈ H}
  add_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, H'.add_mem a a', H.add_mem b b'⟩
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, H'.mul_mem a a', H.mul_mem b b'⟩
  algebraMap_mem' a := ⟨_, H'.algebraMap_mem a, H.algebraMap_mem a⟩

theorem glue {g : A →+* R} {j : R →+* k} (inj : Function.Injective j) (q : 𝔭.IsPrime) {v : P → R} {v' : P' → R} (h' : Coef (j.comp g) M' op' (j ∘ v') ℓ ρ')
    (h : Coef (j.comp g) M op (j ∘ v) ℓ ρ) (o : ∀ l, Over (j.comp g) 𝔭 ρ (ρ' l) ∧ Over (j.comp g) 𝔭 ρ' (ρ l)) :
    ∃ Γ : Glue g 𝔭 (fun X : M' => v' X) fun X : M => v X, ∀ (Q : Type) [CommRing Q] (y : A →+* Q) (f' : P' → Q) (f : P → Q),
      Γ.Pair y (f' ·.1) (f ·.1) → Keeps (j.comp g) ρ' ρ y (f' ∘ op') (f ∘ op) := by
  obtain ⟨_, sm⟩ : ∃ _ : Algebra A E, ∀ (a : A) (e : E), j.comp g a • e = a • e := ⟨.compHom E (j.comp g), fun _ _ => rfl⟩
  obtain ⟨H, eq, lt, all, back⟩ := h.acts sm
  obtain ⟨H', eq', lt', all', back'⟩ := h'.acts sm
  refine ⟨⟨alike H' H, fun z ⟨e, a, b⟩ => inj ?_, fun T => ?_, fun T => ?_⟩, fun Q _ y f' f p a c' c ι _ d l e => ?_⟩
  · rw [map_lin, map_lin]; exact (eq' _ a).trans (eq _ b).symm
  · obtain ⟨e, m, a⟩ := all' T
    obtain ⟨c, n, m⟩ := over_adjoin sm q (fun l => (o l).1) m
    exact ⟨c, n, (back _ m).imp fun F b => ⟨c • e, by simpa using H'.smul_mem a c, b⟩⟩
  · obtain ⟨e, m, a⟩ := all T
    obtain ⟨c, n, m⟩ := over_adjoin sm q (fun l => (o l).2) m
    exact ⟨c, n, (back' _ m).imp fun F b => ⟨c • e, b, by simpa using H.smul_mem a c⟩⟩
  simp only [sm] at e
  have := p (c' • single ⟨op' a, h'.mem a⟩ 1, ∑ i, d i • single ⟨op (l i), h.mem _⟩ 1 - c • single ⟨op a, h.mem a⟩ 1) ⟨c' • ρ' a, H'.smul_mem (lt' a) c', by
    convert H.sub_mem (H.sum_mem (t := .univ) fun i _ => H.smul_mem (lt (l i)) (d i)) (H.smul_mem (lt a) c) using 1
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← e]⟩
  have s (F : ι → A[M]) : lin y (f ·.1) (∑ i, F i) = ∑ i, lin y (f ·.1) (F i) := map_sum (AddMonoidHom.mk' (lin y fun X : M => f X) fun _ _ => lin_add) _ _
  simpa [s, eq_sub_iff_add_eq] using this

end ArtinAllFields.EF.Rat.CompressionFaces.FaceGluing
