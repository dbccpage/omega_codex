import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.LetterModulesDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.TowerConstituents
variable {R R' L k K B U : Type} [CommRing R] [CommRing R'] [CommRing k] [CommRing K] [Ring B] [Algebra k B] [Ring U] {g : R →+* k} {ρ : L → B} {s : R →+* K} {θ : L → K}

variable (R) in
def X (l : L) : Pol R L := MonoidAlgebra.of R _ (.of l)

@[simp] theorem ev_C (r) : ev g ρ (algebraMap R _ r) = algebraMap k B (g r) := by simp [ev, MonoidAlgebra.liftNCRingHom]
@[simp] theorem ev_X (l) : ev g ρ (X R l) = ρ l := by simp [ev, X, MonoidAlgebra.liftNCRingHom]

@[elab_as_elim] theorem ind {Φ : Pol R L → Prop} (C : ∀ r, Φ (algebraMap R _ r)) (X : ∀ l, Φ (X R l)) (add : ∀ a b, Φ a → Φ b → Φ (a + b))
    (mul : ∀ a b, Φ a → Φ b → Φ (a * b)) (f) : Φ f := by
  refine MonoidAlgebra.induction_on f (fun w => ?_) add fun r f h => by rw [Algebra.smul_def]; exact mul _ _ (C r) h
  induction w with
  | one => simpa only [map_one] using C 1
  | of l => exact X l
  | mul a b h k => rw [map_mul]; exact mul _ _ h k

theorem ext {E : Type*} [Ring E] {f f' : Pol R L →+* E} (C : ∀ r, f (algebraMap R _ r) = f' (algebraMap R _ r)) (X : ∀ l, f (X R l) = f' (X R l)) : f = f' :=
  RingHom.ext (ind C X (fun _ _ a b => by rw [map_add, map_add, a, b]) fun _ _ a b => by rw [map_mul, map_mul, a, b])

theorem centre_char : centre (kerOf s θ) = RingHom.ker s := by ext; simp only [Ideal.mem_comap, RingHom.mem_ker, ev_C]; rfl
theorem centre_ker (M : GeometricPointModule R L) : centre M.ker = RingHom.ker M.g := by ext; simp only [Ideal.mem_comap, RingHom.mem_ker, ev_C, map_eq_zero]

theorem exists_char {K : Type} [Field K] [CharZero K] (s : R →+* K) (θ : L → K) : ∃ (M : GeometricPointModule R L) (φ : K →+* M.k), M.g = φ.comp s ∧
    (M.ρ = fun l => algebraMap _ _ (φ (θ l))) ∧ M.Simple ∧ Nonempty (M.k ≃ₗ[M.k] M.V) := by
  obtain ⟨k, _, _, _, ⟨φ⟩⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharZero k), Nonempty (K →+* k) :=
    ⟨AlgebraicClosure K, inferInstance, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  refine ⟨⟨k, k, φ.comp s, fun l => algebraMap k (Module.End k k) (φ (θ l))⟩, φ, rfl, rfl, eq_top_iff.2 fun (f : Module.End k k) _ => ?_, ⟨.refl _ _⟩⟩
  rw [show f = algebraMap k _ (f 1) from LinearMap.ext_ring (by simp)]
  exact Subalgebra.algebraMap_mem _ _

theorem ev_char (φ : K →+* k) : ev (φ.comp s) (fun l => algebraMap k B (φ (θ l))) = ((algebraMap k B).comp φ).comp (ev s θ) :=
  ext (fun _ => by simp only [RingHom.comp_apply, ev_C]; rfl) (by simp)

theorem kerOf_char {K : Type} [Field K] [Nontrivial B] (φ : K →+* k) (s : R →+* K) (θ : L → K) : kerOf (φ.comp s) (fun l => algebraMap k B (φ (θ l))) = kerOf s θ := by
  rw [kerOf, ev_char, RingHom.ker_comp_of_injective _ (RingHom.injective _)]

theorem map_subst {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module K V'] {φ : k →+* K} (f : V →ₛₗ[φ] V') (d) (ρ : L → V) (l) :
    f (subst d g ρ l) = subst d (φ.comp g) (fun l => f (ρ l)) l := by simp [subst, map_finsuppSum]

theorem subst_char (φ : K →+* k) (d l) : subst d (φ.comp s) (fun l => algebraMap k B (φ (θ l))) l = algebraMap k B (φ (subst d s θ l)) := by
  simp [subst, map_finsuppSum, Algebra.smul_def]

def IsFractionSpecialization (f : U →+* B) (f' : U →+* K) (x : B) (x' : K) : Prop := ∃ a c, f' c ≠ 0 ∧ (∀ y, Commute (f c) y) ∧ f c * x = f a ∧ f' c * x' = f' a

variable [IsDomain K] {f : U →+* B} {f' : U →+* K} {x y : B} {x' y' : K}
namespace IsFractionSpecialization
theorem of (a) : IsFractionSpecialization f f' (f a) (f' a) := ⟨a, 1, by simp⟩

theorem add : IsFractionSpecialization f f' x x' → IsFractionSpecialization f f' y y' → IsFractionSpecialization f f' (x + y) (x' + y') := by
  rintro ⟨a, c, n, z, e, e'⟩ ⟨b, d, m, w, h, h'⟩
  refine ⟨d * a + c * b, c * d, ?_⟩
  simp only [map_mul, map_add, ← e, ← e', ← h, ← h']
  exact ⟨mul_ne_zero n m, fun y => (z y).mul_left (w y), by rw [mul_add, mul_assoc, mul_assoc, (z _).left_comm], by ring⟩

theorem mul : IsFractionSpecialization f f' x x' → IsFractionSpecialization f f' y y' → IsFractionSpecialization f f' (x * y) (x' * y') := by
  rintro ⟨a, c, n, z, e, e'⟩ ⟨b, d, m, w, h, h'⟩
  refine ⟨a * b, c * d, ?_⟩
  simp only [map_mul, ← e, ← e', ← h, ← h']
  exact ⟨mul_ne_zero n m, fun y => (z y).mul_left (w y), (w _).mul_mul_mul_comm _ _, by ring⟩

theorem of_nsmul {m : ℕ} (ne : (m : K) ≠ 0) : IsFractionSpecialization f f' (m • x) (m • x') → IsFractionSpecialization f f' x x' := by
  rintro ⟨a, c, n, z, e, e'⟩
  refine ⟨a, c * m, ?_⟩
  simp only [map_mul, map_natCast, ← e, ← e', nsmul_eq_mul, mul_assoc, and_true]
  exact ⟨mul_ne_zero n ne, fun y => (z y).mul_left (m.cast_commute y)⟩

variable (C : ∀ r, IsFractionSpecialization f f' (algebraMap k B (g r)) (s r)) (X : ∀ l, IsFractionSpecialization f f' (ρ l) (θ l))
include C X

theorem subst (d l) : IsFractionSpecialization f f' (subst d g ρ l) (subst d s θ l) := by
  classical
  simp only [Purity₃.subst, Finsupp.sum]
  induction (d l).support using Finset.induction with
  | empty => simpa using of (f := f) (f' := f') 0
  | insert a t n ih => rw [t.sum_insert n, t.sum_insert n, Algebra.smul_def]; exact ((C _).mul (X _)).add ih

theorem ev (e) : IsFractionSpecialization f f' (ev g ρ e) (ev s θ e) := by
  induction e using ind with
  | C r => rw [ev_C, ev_C]; exact C r
  | X l => rw [ev_X, ev_X]; exact X l
  | add _ _ a b => rw [map_add, map_add]; exact a.add b
  | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul b

theorem kerOf_le (l : RingHom.ker f ≤ RingHom.ker f') : kerOf g ρ ≤ kerOf s θ := fun e (z : Purity₃.ev g ρ e = 0) => by
  obtain ⟨a, c, n, -, h, h'⟩ := ev C X e
  rw [z, mul_zero] at h
  exact (mul_eq_zero.1 (h'.trans (l h.symm))).resolve_left n

theorem kerOf_eq (l : RingHom.ker f = RingHom.ker f') (u : ∀ c, f c ≠ 0 → IsUnit (f c)) : kerOf g ρ = kerOf s θ :=
  (kerOf_le C X l.le).antisymm fun e (z : Purity₃.ev s θ e = 0) => by
    obtain ⟨a, c, n, -, h, h'⟩ := ev C X e
    rw [z, mul_zero] at h'
    exact (u c fun z => n (l.le z)).mul_right_eq_zero.1 (h.trans (l.ge h'.symm))

end ArtinAllFields.EF.RankInduction₂.Purity₃.TowerConstituents.IsFractionSpecialization
