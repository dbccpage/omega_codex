import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LarsenMatrixCoefficients
variable {E : Type} [Field E] {G : Type} [Group G]

theorem proj {A M : Type} [Ring A] [Algebra E A] [AddCommGroup M] [Module E M] (σ : G →* A) (τ : G →* Module.End E M)
    (hs : IsSemisimpleRing (Algebra.adjoin E (Set.range σ)))
    (hk : ∀ c : G →₀ E, (c.sum fun g a => a • σ g) = 0 → (c.sum fun g a => a • τ g) = 0)
    (L : Submodule E M) (hL : ∀ g, ∀ x ∈ L, τ g x ∈ L) :
    ∃ P : Module.End E M, (∀ x, P x ∈ L) ∧ (∀ x ∈ L, P x = x) ∧ ∀ g x, P (τ g x) = τ g (P x) := by
  let B := Algebra.adjoin E (Set.range σ)
  let σ' : G →* B := σ.codRestrict B fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  let π : MonoidAlgebra E G →ₐ[E] B := MonoidAlgebra.lift E B G σ'
  let θ : MonoidAlgebra E G →ₐ[E] Module.End E M := MonoidAlgebra.lift E _ G τ
  have hπ : Function.Surjective π := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ⟨MonoidAlgebra.of E G g, by simp [π, σ']⟩
    | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes]; rfl⟩
    | add x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩
    | mul x y _ _ hx hy => obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
  have hker : RingHom.ker π.toRingHom ≤ RingHom.ker θ.toRingHom := by
    intro c hc
    have hc' : π c = 0 := hc
    show θ c = 0
    simp only [θ, π, MonoidAlgebra.lift_apply] at hc' ⊢
    apply hk
    have := congrArg (B.val) hc'
    rw [map_finsuppSum] at this
    simpa [σ'] using this
  let ψ : B →+* Module.End E M := RingHom.liftOfSurjective π.toRingHom hπ ⟨θ.toRingHom, hker⟩
  have hψ : ∀ c, ψ (π c) = θ c := fun c => RingHom.liftOfRightInverse_comp_apply π.toRingHom _ _ ⟨θ.toRingHom, hker⟩ c
  letI : Module B M := Module.compHom M ψ
  have hsm : ∀ (b : B) (x : M), b • x = ψ b x := fun _ _ => rfl
  have hθ : ∀ c, ∀ x ∈ L, θ c x ∈ L := by
    intro c x hx
    simp only [θ, MonoidAlgebra.lift_apply, Finsupp.sum, LinearMap.sum_apply]
    exact L.sum_mem fun g _ => L.smul_mem _ (hL g x hx)
  let L' : Submodule B M :=
    { toAddSubmonoid := L.toAddSubmonoid
      smul_mem' := fun b x hx => by
        obtain ⟨c, rfl⟩ := hπ b
        rw [hsm, hψ]; exact hθ c x hx }
  obtain ⟨K, hK⟩ := exists_isCompl L'
  let Q : M →ₗ[B] L' := L'.projectionOnto K hK
  have hQ : ∀ c x, (Q (θ c x) : M) = θ c (Q x) := by
    intro c x
    rw [← hψ, ← hsm, ← hsm, map_smul]; rfl
  refine ⟨{ toFun := fun x => Q x, map_add' := fun x y => by simp, map_smul' := fun a x => ?_ }, fun x => (Q x).2, fun x hx => ?_, fun g x => ?_⟩
  · have := hQ (algebraMap _ _ a) x
    rw [AlgHom.commutes] at this
    simpa using this
  · have : Q (⟨x, hx⟩ : L') = ⟨x, hx⟩ := Submodule.projectionOnto_apply_left hK (⟨x, hx⟩ : L')
    exact congrArg Subtype.val this
  · simpa [θ] using hQ (MonoidAlgebra.of E G g) x

theorem det_mem {R : Type} [CommRing R] [Algebra E R] (C : Submodule E R) {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (h : ∀ a b, A a b ∈ C) : A.det ∈ C ^ n := by
  rw [det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have : ∏ i, A (s i) i ∈ C ^ n := by
    have h2 : ∀ t : Finset (Fin n), ∏ i ∈ t, A (s i) i ∈ C ^ t.card := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp [Submodule.one_eq_span, Submodule.mem_span_singleton_self]
      | insert a t ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact Submodule.mul_mem_mul (h _ _) ih
    simpa using h2 Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e <;> rw [e]
  · simpa using this
  · simpa using this

theorem adj_mem {R : Type} [CommRing R] [Algebra E R] (C : Submodule E R) {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (h : ∀ a b, A a b ∈ C) (a b c d : Fin n) : A a b * A.adjugate c d ∈ C ^ n := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    rw [adjugate_fin_succ_eq_det_submatrix, pow_succ']
    refine Submodule.mul_mem_mul (h _ _) ?_
    have := det_mem C (A.submatrix d.succAbove c.succAbove) fun _ _ => h _ _
    rcases neg_one_pow_eq_or R (d + c : ℕ) with e | e <;> rw [e]
    · simpa using this
    · simpa using this

def MatrixCoefficientSpan₃ {n : Type} (ρ : G → Matrix n n E) : Submodule E (G → E) := Submodule.span E (Set.range fun x : n × n => fun g => ρ g x.1 x.2)

theorem co_pow {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) E) (h : (Set.range fun g => (ρ g).det).Finite) :
    ∃ k, (1 : G → E) ∈ MatrixCoefficientSpan₃ ρ ^ k ∧ ∀ a b c d, (fun g => ρ g a b * ρ g⁻¹ c d) ∈ MatrixCoefficientSpan₃ ρ ^ k := by
  let δ : G →* Eˣ := (Matrix.detMonoidHom.comp ρ).toHomUnits
  have hf : Finite δ.range := by
    have : (Set.range δ).Finite := by
      refine Set.Finite.of_finite_image (f := Units.val) ?_ Units.val_injective.injOn
      rw [← Set.range_comp]; exact h
    exact this
  obtain ⟨m, hm⟩ : ∃ m, Nat.card δ.range = m + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  have h1 : ∀ g, (ρ g).det ^ (m + 1) = 1 := by
    intro g
    have := congrArg (fun x : δ.range => ((x : Eˣ) : E)) (pow_card_eq_one' (x := (⟨δ g, g, rfl⟩ : δ.range)))
    rw [hm] at this
    simpa [δ] using this
  let A : Matrix (Fin n) (Fin n) (G → E) := Matrix.of fun a b g => ρ g a b
  have hA : ∀ a b, A a b ∈ MatrixCoefficientSpan₃ ρ := fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  have hm' : ∀ g, (Pi.evalRingHom (fun _ : G => E) g).mapMatrix A = ρ g := fun g => rfl
  have hd : ∀ g, A.det g = (ρ g).det := fun g => by rw [← hm', ← RingHom.map_det]; rfl
  have ha : ∀ g c d, A.adjugate c d g = (ρ g).adjugate c d := fun g c d => by rw [← hm', ← RingHom.map_adjugate]; rfl
  refine ⟨n * (m + 1), ?_, fun a b c d => ?_⟩
  · have : (1 : G → E) = A.det ^ (m + 1) := by ext g; simp [hd, h1]
    rw [this, pow_mul]; exact Submodule.pow_mem_pow _ (det_mem _ A hA) _
  · have : (fun g => ρ g a b * ρ g⁻¹ c d) = A.det ^ m * (A a b * A.adjugate c d) := by
      ext g
      have e : ρ g⁻¹ = (ρ g).det ^ m • (ρ g).adjugate := by
        have : ρ g * ((ρ g).det ^ m • (ρ g).adjugate) = 1 := by
          rw [Matrix.mul_smul, mul_adjugate, smul_smul, ← pow_succ, h1, one_smul]
        rw [← mul_one (ρ g⁻¹), ← this, ← mul_assoc, ← map_mul]; simp
      simp only [Pi.mul_apply, Pi.pow_apply, hd, ha, e, Matrix.smul_apply, smul_eq_mul, A, Matrix.of_apply]; ring
    rw [this, pow_mul, pow_succ]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (det_mem _ A hA) _) (adj_mem _ A hA _ _ _ _)

variable {N : ℕ} {d : Fin N → ℕ} (ρ : (i : Fin N) → G →* Matrix (Fin (d i)) (Fin (d i)) E)
def wd {k : ℕ} (w : Fin k → Fin N) : G →* Matrix ((s : Fin k) → Fin (d (w s))) ((s : Fin k) → Fin (d (w s))) E where
  toFun g := Matrix.of fun u v => ∏ s, ρ (w s) g (u s) (v s)
  map_one' := by
    ext u v
    simp only [map_one, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, funext_iff]; simp
  map_mul' g h := by
    ext u v
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
    rw [Finset.prod_univ_sum]; simp

theorem exists_wd (h : ∀ i, (Set.range fun g => (ρ i g).det).Finite) :
    ∃ (k : ℕ) (w : Fin k → Fin N), ∀ i a b c e, (fun g => ρ i g a b * ρ i g⁻¹ c e) ∈ MatrixCoefficientSpan₃ (wd ρ w) := by
  choose n h1 h2 using fun i => co_pow (ρ i) (h i)
  let e := Fintype.equivFin ((i : Fin N) × Fin (n i))
  refine ⟨_, fun s => (e.symm s).1, fun i a b c f => ?_⟩
  have e1 : ∏ s, MatrixCoefficientSpan₃ (ρ (e.symm s).1) = ∏ j, MatrixCoefficientSpan₃ (ρ j) ^ n j := by
    rw [Equiv.prod_comp e.symm (fun x => MatrixCoefficientSpan₃ (ρ x.1)), Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun j _ => (Finset.prod_const (s := Finset.univ) (MatrixCoefficientSpan₃ (ρ j))).trans (by simp)
  have e2 : ∏ s, MatrixCoefficientSpan₃ (ρ (e.symm s).1) ≤ MatrixCoefficientSpan₃ (wd ρ fun s => (e.symm s).1) := by
    simp only [MatrixCoefficientSpan₃]
    rw [Submodule.prod_span]
    refine Submodule.span_mono fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := (Set.mem_fintype_prod _ _).1 hx
    choose z hz using hy
    refine ⟨(fun s => (z s).1, fun s => (z s).2), ?_⟩
    ext g; simp [wd, ← hz]
  apply e2
  rw [e1, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : (1 : G → E) ∈ ∏ j ∈ Finset.univ.erase i, MatrixCoefficientSpan₃ (ρ j) ^ n j :=
    Finset.prod_induction _ (fun C : Submodule E (G → E) => (1 : G → E) ∈ C)
      (fun a b ha hb => by simpa using Submodule.mul_mem_mul ha hb) (Submodule.one_le.1 le_rfl) fun j _ => h1 j
  simpa using Submodule.mul_mem_mul (h2 i a b c f) this
end PadicSections.G.FunctionFieldLanglands.LarsenMatrixCoefficients
