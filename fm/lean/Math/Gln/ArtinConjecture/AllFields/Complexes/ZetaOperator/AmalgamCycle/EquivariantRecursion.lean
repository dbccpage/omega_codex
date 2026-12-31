import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.CyclicGroupDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinSoluble.Z.K
variable {Γ J M R : Type} [Group Γ] [AddCommGroup M] [CommRing R]

structure IsFree (act : Γ → J → J) : Prop where
  one : ∀ i, act 1 i = i
  mul : ∀ γ γ' i, act (γ * γ') i = act γ (act γ' i)
  free : ∀ γ i, act γ i = i → γ = 1

variable {act : Γ → J → J}

theorem IsFree.exists_rec [Module R M] (h : IsFree act) (τ : Representation R Γ M) (Q : List J → M → M → Prop)
    (eqv : ∀ γ s y x, Q s y x → Q (s.map (act γ)) (τ γ y) (τ γ x)) (nil : Q [] 0 0)
    (step : ∀ (H : List J → M) s, H [] = 0 → s ≠ [] → (∀ t, t.length + 1 = s.length → Q t (cob H t) (H t)) → ∃ x, Q s (cob H s) x) :
    ∃ H : List J → M, H [] = 0 ∧ (∀ γ s, H (s.map (act γ)) = τ γ (H s)) ∧ ∀ s, Q s (cob H s) (H s) := by
  have v : (⟨act, fun _ => id, ⊤, ⊥⟩ : Sys R Γ J R).Valid :=
    ⟨h.one, h.mul, h.free, fun _ => LinearMap.id.isLinear, by simp, by simp, by simp, by simp, by simp, by simp⟩
  obtain ⟨fr, hf⟩ := v.exists_frame
  dsimp only at hf
  let φ (s : List J) (y : M) : M := if s = [] then 0 else τ (fr s)⁻¹ (Classical.epsilon (Q (s.map (act (fr s))) (τ (fr s) y)))
  have e γ s y : φ (s.map (act γ)) (τ γ y) = τ γ (φ s y) := by
    by_cases n : s = []; simp [φ, n]
    simp [φ, n, hf γ s n, Function.comp_def, ← h.mul]
  let G : ℕ → List J → M := fun n => n.rec (fun _ => 0) fun _ G s => φ s (cob G s)
  have Ge γ n : ∀ s, G n (s.map (act γ)) = τ γ (G n s) := by
    induction n with
    | zero => simp [G]
    | succ n ih => intro s; change φ _ (cob (G n) _) = τ γ (φ s (cob (G n) s)); simp only [← e, cob_map, map_cob, ih]
  refine ⟨fun s => G s.length s, rfl, by simp [Ge], fun s => ?_⟩
  induction l : s.length generalizing s with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero l; exact nil
  | succ n ih =>
    have ne : s ≠ [] := by rintro rfl; simp at l
    obtain ⟨x, k⟩ := step (fun s => G s.length s) s rfl ne fun t _ => ih t (by omega)
    have c : cob (fun s => G s.length s) s = cob (G n) s := cob_congr fun t _ _ => by rw [show t.length = n by omega]
    simp only [c, l] at k ⊢
    change Q s _ (φ s (cob (G n) s))
    simpa [φ, ne, Function.comp_def, ← h.mul, h.one] using eqv (fr s)⁻¹ _ _ _ (Classical.epsilon_spec ⟨_, eqv (fr s) _ _ _ k⟩)

variable {q : ℕ} [Module (Cyc R q) M] {N : Type} [AddCommGroup N] [Module (Cyc R q) N]

@[simp] theorem add_at (x y : Fix R q M) (k) : (x + y) k = x k + y k := rfl
@[simp] theorem sub_at (x y : Fix R q M) (k) : (x - y) k = x k - y k := rfl
@[simp] theorem neg_at (x : Fix R q M) (k) : (-x) k = -x k := rfl
@[simp] theorem zero_at (k) : (0 : Fix R q M) k = 0 := rfl
@[simp] theorem smul_at (a : R) (x : Fix R q M) (k) : (a • x) k = algebraMap R (Cyc R q) a • x k := rfl
@[simp] theorem map_at (f : M →ₗ[Cyc R q] N) (x : Fix R q M) (k) : Fix.map f x k = f (x k) := rfl
def atHom (k : ℕ) : Fix R q M →+ M := .mk' (· k) fun _ _ => rfl
theorem cob_at (F : List J → Fix R q M) (s k) : cob F s k = cob (F · k) s := map_cob (atHom k) F s
theorem sum_at {ι : Type} (T : Finset ι) (F : ι → Fix R q M) (k) : (∑ i ∈ T, F i) k = ∑ i ∈ T, F i k := map_sum (atHom k) F T
theorem ext {x y : Fix R q M} (h : ∀ k, x k = y k) : x = y := funext h
theorem map_of (f : M →ₗ[Cyc R q] N) (x : M) : Fix.map f (.of x) = .of (f x) := ext fun k => by simp [Fix.of, apply_ite f]

variable [DifferentialGrading M] [DifferentialGrading N]

theorem d_zero (y : Fix R q M) : d y 0 = d (y 0) := by change (-1 : ℤ) ^ 0 • d (y 0) + (0 : Cyc R q) • y 0 = _; simp
theorem d_succ (y : Fix R q M) (k) : d y (k + 1) = (-1 : ℤ) ^ (k + 1) • d (y (k + 1)) + per R q k • y k := rfl
theorem mem_iff {y : Fix R q M} {i : ℤ} : y ∈ DifferentialGrading.X i ↔ ∀ k : ℕ, y k ∈ DifferentialGrading.X (i + k) := ⟨fun h k => h k trivial, fun h k _ => h k⟩

theorem isHom_map {f : M →ₗ[Cyc R q] N} {e} (h : IsHom e f) : IsHom e (Fix.map f) :=
  ⟨fun _ _ m => mem_iff.2 fun k => by rw [add_right_comm]; exact h.deg (mem_iff.1 m k),
    fun x => ext fun k => by cases k <;> simp [d_zero, d_succ, h.comm]⟩

theorem htpy_map {f g : M →ₗ[Cyc R q] N} {e} : Htpy (Cyc R q) e f g → Htpy R e (Fix.map f) (Fix.map g) := fun ⟨h, a, b⟩ => by
  obtain ⟨H, k⟩ : ∃ H : Fix R q M →ₗ[R] Fix R q N, ∀ y k, H y k = (-1 : ℤ) ^ k • h (y k) :=
    ⟨⟨⟨fun y k => ((-1 : ℤ) ^ k • h) (y k), fun x y => ext fun k => map_add _ (x k) (y k)⟩,
      fun r y => ext fun k => map_smul _ (algebraMap R (Cyc R q) r) (y k)⟩, fun _ _ => rfl⟩
  refine ⟨H, fun _ _ m => mem_iff.2 fun j => by rw [add_right_comm, k]; exact zsmul_mem (a (mem_iff.1 m j)) _, fun x => ext fun j => ?_⟩
  rcases j with _ | j; simp [d_zero, k, b]
  rcases neg_one_pow_eq_or ℤ j with s | s <;> simp [d_succ, k, b, pow_succ, s] <;> abel

variable (act) in
structure IsFam (τ : Representation (Cyc R q) Γ M) (car : List J → Submodule (Cyc R q) M) (e : ℤ) (F : List J → Fix R q M) : Prop where
  nil : F [] = 0
  deg : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s k, F s k ∈ car s
  eqv : ∀ γ s, F (s.map (act γ)) = Fix.map (τ γ) (F s)

theorem IsFam.exists_norm {τ : Representation (Cyc R q) Γ M} {car e F} (h : IsFam act τ car e F) (fr : IsFree act) (cl : ∀ s, d (F s) = cob F s)
    (hom : ∀ γ, IsHom 0 (τ γ)) (mono : ∀ t s, t ⊆ s → car t ≤ car s) (st : ∀ γ s, ∀ x ∈ car s, τ γ x ∈ car (s.map (act γ)))
    (tate : ∀ s, s ≠ [] → ∀ i (y : Fix R q M), y ∈ DifferentialGrading.X i → (∀ k, y k ∈ car s) → (∀ k, d y (k + 1) = 0) →
      ∃ x ∈ DifferentialGrading.X i, ∃ w ∈ DifferentialGrading.X (M := Fix R q M) (i + 1), x ∈ car s ∧ (∀ k, w k ∈ car s) ∧ y = Fix.of (per R q 1 • x) + d w) :
    ∃ (x : List J → M) (w : _), IsFam act τ car e (fun s => .of (x s)) ∧ IsFam act τ car (e + 1) w ∧
      ∀ s, F s - cob w s = Fix.of (per R q 1 • x s) + d (w s) := by
  let sn : M × (ℕ → M) →+ Fix R q M := AddMonoidHom.snd M (ℕ → M)
  let τ' : Representation (Cyc R q) Γ (M × (ℕ → M)) := τ.prod ⟨⟨fun γ => (τ γ).compLeft ℕ, by ext; simp⟩, fun _ _ => by ext; simp⟩
  have s2 γ z : sn (τ' γ z) = Fix.map (τ γ) (sn z) := rfl
  have s1 γ z : (τ' γ z).1 = τ γ z.1 := rfl
  have z : (Fix.of 0 : Fix R q M) = 0 := ext (by simp [Fix.of])
  obtain ⟨H, n, eq, k⟩ := fr.exists_rec τ' (fun s y z => z.1 ∈ DifferentialGrading.X (s.length - 1 + e) ∧ sn z ∈ DifferentialGrading.X (s.length - 1 + e + 1) ∧ z.1 ∈ car s ∧
      (∀ k, sn z k ∈ car s) ∧ F s - sn y = Fix.of (per R q 1 • z.1) + d (sn z))
    (fun γ s y z ⟨a, b, c, m, u⟩ => ⟨by simpa [s1] using (hom γ).deg a, by simpa [s2] using (isHom_map (hom γ)).deg b, st _ _ _ c,
      fun k => st _ _ _ (m k), by rw [h.eqv, s2, s2, s1, ← map_sub, u, map_add, map_of, map_smul, (isHom_map (hom γ)).comm]⟩)
    (by simp [h.nil, z]) (by
      intro H s _ ne ih
      obtain ⟨x, a, w, b⟩ := tate s ne _ (F s - cob (fun t => sn (H t)) s)
        (sub_mem (h.deg s) (cob_mem fun t _ l => by convert (ih t l).2.1 using 2; omega))
        (fun k => sub_mem (h.mem s k) (by rw [cob_at]; exact cob_mem fun t u l => mono _ _ u ((ih t l).2.2.2.1 k))) fun k => by
          have := cob_congr fun t _ l => (ih t l).2.2.2.2
          simp only [map_cob, cob_sub, cob_add, cob_cob, sub_zero] at this
          rw [map_sub, cl, this, map_cob, add_sub_cancel_right, cob_at]; simp [Fix.of]
      exact ⟨(x, w), a, by rw [map_cob]; exact b⟩)
  refine ⟨fun s => (H s).1, fun s => sn (H s), ⟨by simp [n, z], fun s => mem_iff.2 fun j => ?_, fun s j => ?_, by simp [eq, s1, map_of]⟩,
    ⟨by simp [n], fun s => by rw [← add_assoc]; exact (k s).2.1, fun s => (k s).2.2.2.1, by simp [eq, s2]⟩, fun s => map_cob sn H s ▸ (k s).2.2.2.2⟩
  · cases j <;> simp [Fix.of, (k s).1]
  · cases j <;> simp [Fix.of, (k s).2.2.1]

end ArtinAllFields.Zeta.AmalgamCycle
