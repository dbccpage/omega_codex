import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.TensorRegular
import Gln.GaussianModel.Ramanujan.Laminations.Operators.Limit

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Variety LeafTransversalData Filter CategoryTheory Function TensorProduct

variable {k : Type} [Field k] {X : Variety k} {U V : Type} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module X.A V] {δ g : X.G} {n : ℕ}

theorem single_one (a : X.A) : (.single 1 a : Poly X U) = a • 1 := by simp [MonoidAlgebra.one_def]

theorem single_cons (a : X.A) (i w) : (.single (.of i * w) a : Poly X U) = letter X U (1 ⊗ₜ Module.Free.chooseBasis k U i) * .single w a := by
  rw [letter_basis, MonoidAlgebra.single_mul_single, one_mul]

@[elab_as_elim] theorem poly_induction {P : Poly X U → Prop} (F) (one : ∀ a : X.A, P (a • 1)) (cons : ∀ v G, P G → P (letter X U v * G))
    (add : ∀ F G, P F → P G → P (F + G)) : P F := by
  induction F using MonoidAlgebra.induction_linear with
  | zero => simpa using one 0
  | add _ _ a b => exact add _ _ a b
  | single w a =>
    induction w using FreeMonoid.inductionOn' with
    | one => rw [single_one]; exact one a
    | of_mul i w ih => rw [single_cons]; exact cons _ _ ih

@[elab_as_elim] theorem polyDeg_cases {P : Poly X U → Prop} {F} (h : F ∈ polyDeg U δ n g) (one : ∀ a ∈ X.deg g, P (a • 1))
    (cons : ∀ m, n = m + 1 → ∀ u, ∀ G ∈ polyDeg U δ m (g - δ), P (letter X U (1 ⊗ₜ u) * G)) (add : ∀ F G, P F → P G → P (F + G)) : P F := by
  refine polyDeg_induction h (fun w l a ha => ?_) add
  induction w using FreeMonoid.inductionOn' with
  | one => rw [single_one]; exact one a (by simpa using ha)
  | of_mul i w _ =>
    rw [FreeMonoid.length_mul, FreeMonoid.length_of] at l ha
    rw [single_cons]; exact cons (n - 1) (by omega) _ _ (single_mem_polyDeg ha (by omega) (by module))

theorem exists_linear (one : V) (β : X.A ⊗[k] U →ₗ[X.A] Poly X U →ₗ[X.A] V) : ∃ π : Poly X U →ₗ[X.A] V, π 1 = one ∧ ∀ v G, π (letter X U v * G) = β v G := by
  let B := MonoidAlgebra.basis (FreeMonoid (Module.Free.ChooseBasisIndex k U)) X.A
  obtain ⟨π, h⟩ : ∃ π : Poly X U →ₗ[X.A] V, ∀ w, π (.single w 1) =
      (FreeMonoid.toList w).casesOn one fun i w => β (1 ⊗ₜ Module.Free.chooseBasis k U i) (.single (.ofList w) 1) := ⟨B.constr ℕ _, B.constr_basis ℕ _⟩
  have : ((LinearMap.mul X.A _).compr₂ π) ∘ₗ letter X U = β := ((Module.Free.chooseBasis k U).baseChange X.A).ext fun i => B.ext fun w => by
    rw [Module.Basis.baseChange_apply]
    exact (congrArg π (single_cons 1 i w).symm).trans (h _)
  exact ⟨π, h 1, LinearMap.congr_fun₂ this⟩

theorem exists_algHom {S : Type} [Ring S] [Algebra X.A S] (l : X.A ⊗[k] U →ₗ[X.A] S) : ∃ Φ : Poly X U →ₐ[X.A] S, ∀ v, Φ (letter X U v) = l v := by
  let Φ : Poly X U →ₐ[X.A] S := MonoidAlgebra.lift _ _ _ (FreeMonoid.lift fun i => l (1 ⊗ₜ Module.Free.chooseBasis k U i))
  refine ⟨Φ, LinearMap.congr_fun (((Module.Free.chooseBasis k U).baseChange X.A).ext (f₁ := Φ.toLinearMap ∘ₗ letter X U) fun i => ?_)⟩
  simp [Φ, letter_basis]

namespace Letters

variable {N : X.Mod} (E : Letters N)

inductive Rel : Poly X E.U → Prop
  | letter {v} (F G) : E.q v = 0 → Rel (F * (letter X E.U v * G))
  | add {F G} : Rel F → Rel G → Rel (F + G)
  | glue {F} (s : X.Point → X.Form) : (∀ x, (s x).val ∉ x.ideal) → (∀ x, Rel ((s x).val • F)) → Rel F

variable {E} in
theorem Rel.mul {F} (h : E.Rel F) (G H) : E.Rel (G * F * H) := by
  induction h with
  | letter A B z => simpa only [mul_assoc] using Rel.letter (G * A) (B * H) z
  | add _ _ a b => simpa only [mul_add, add_mul] using a.add b
  | glue s o _ a => exact .glue s o (by simpa only [mul_smul_comm, smul_mul_assoc] using a)

def rel : Ideal (Poly X E.U) where
  carrier := {F | E.Rel F}
  add_mem' := .add
  zero_mem' := by simpa using Rel.letter (E := E) 0 0 (map_zero _)
  smul_mem' G _ h := by simpa using Rel.mul h G 1

instance : E.rel.IsTwoSided := ⟨fun G h => show E.Rel _ by simpa using Rel.mul h 1 G⟩

variable {E} {F : Poly X E.U}

theorem letter_mem_rel {v} (z : E.q v = 0) (G) : letter X E.U v * G ∈ E.rel := one_mul (_ * G) ▸ Rel.letter 1 G z

theorem map_rel (h : F ∈ E.rel) (free : NoTorsion X V) (π : Poly X E.U →ₗ[X.A] V) (z : ∀ v F G, E.q v = 0 → π (F * (letter X E.U v * G)) = 0) : π F = 0 := by
  change E.Rel F at h
  induction h with
  | letter _ _ h => exact z _ _ _ h
  | add _ _ a b => rw [map_add, a, b, add_zero]
  | glue s o _ a => exact free _ fun x => ⟨s x, o x, (map_smul ..).symm.trans (a x)⟩

variable (E)

theorem noTorsion : NoTorsion X (Poly X E.U ⧸ E.rel) := (Submodule.Quotient.mk_surjective _).forall.2 fun F h => by
  choose s o e using h
  exact (Submodule.Quotient.mk_eq_zero _).2 (Rel.glue s o fun x => (Submodule.Quotient.mk_eq_zero E.rel).1 (e x))

structure Presents (δ : X.G) (n : ℕ) (M : X.Mod) (π : Poly X E.U →ₗ[X.A] M) : Prop where
  flat : X.FlatOn .univ M
  regular : M.IsRegular
  mem {m : ℕ} {g : X.G} {F : Poly X E.U} : F ∈ polyDeg E.U δ m g → π F ∈ M.deg g
  onto {g : X.G} {m : M} : m ∈ M.deg g → ∃ F ∈ polyDeg E.U δ n g, π F = m
  zero {F : Poly X E.U} : F ∈ E.rel → π F = 0
  back : ∃ σ : M →ₗ[X.A] Poly X E.U ⧸ E.rel, ∀ g, ∀ F ∈ polyDeg E.U δ n g, σ (π F) = Ideal.Quotient.mkₐ X.A E.rel F

variable {E} in
theorem Presents.mem_rel {M π} (h : E.Presents δ n M π) (m : F ∈ polyDeg E.U δ n g) (z : π F = 0) : F ∈ E.rel :=
  let ⟨σ, e⟩ := h.back; Ideal.Quotient.eq_zero_iff_mem.1 ((e g F m).symm.trans (by rw [z, map_zero]))

variable [X.Projective] (δ)

theorem presents_zero : ∃ M π, E.Presents δ 0 M π ∧ ∀ v G, π (letter X E.U v * G) = 0 := by
  let M := X.O.quot (X.torsion X.A)
  obtain ⟨π, one, cons⟩ := exists_linear (X := X) (U := E.U) (V := M) (Submodule.Quotient.mk 1) 0
  have smul (a : X.A) : π (a • 1) = Submodule.Quotient.mk a := by rw [map_smul, one]; exact congrArg Submodule.Quotient.mk (mul_one a)
  refine ⟨M, π, ⟨?_, eventually_large.2 fun _ h => h.eventually_good M, fun h => ?_, ?_, fun h => map_rel h ?_ π fun v F G _ => ?_, ?_⟩, cons⟩
  · exact (IsoOn.mk (f := (X.torsion X.A).mkQ) (.of_null (Submodule.ker_mkQ _).le) (.of_surjective (Submodule.mkQ_surjective _))).flatOn_iff.1 flatOn_of_flat
  · exact polyDeg_cases h (fun a h => smul a ▸ ⟨a, h, rfl⟩) (by simp [cons]) fun _ _ a b => by rw [map_add]; exact add_mem a b
  · rintro g _ ⟨a, h, rfl⟩
    exact ⟨_, single_one (U := E.U) a ▸ single_mem_polyDeg h le_rfl (by simp), smul a⟩
  · refine (Submodule.Quotient.mk_surjective _).forall.2 fun a h => (Submodule.Quotient.mk_eq_zero _).2 (mem_torsion_iff_forms.2 fun x => ?_)
    obtain ⟨s, hs, e⟩ := h x
    obtain ⟨t, ht, e⟩ := mem_torsion_iff_forms.1 ((Submodule.Quotient.mk_eq_zero _).1 e) x
    exact ⟨t * s, x.isPrime.mul_notMem ht hs, (mul_smul ..).trans e⟩
  · exact poly_induction F (by simp [cons]) (by simp [mul_assoc, cons]) (by simp +contextual [add_mul])
  obtain ⟨σ, e⟩ := exists_desc (X.torsion X.A).mkQ_surjective (.toSpanSingleton X.A (Poly X E.U ⧸ E.rel) 1) fun a z => E.noTorsion _ fun x =>
    (mem_torsion_iff_forms.1 ((Submodule.Quotient.mk_eq_zero _).1 z) x).imp fun _ => .imp_right fun e => by rw [← map_smul, e, map_zero]
  exact ⟨σ, fun g F h => polyDeg_cases h (fun a _ => by rw [smul, map_smul, map_one]; exact e a) (by simp) fun _ _ a b => by simp only [map_add, a, b]⟩

theorem presents (n : ℕ) : ∃ M π, E.Presents δ n M π := by
  obtain ⟨M₀, π₀, h₀, cons₀⟩ := E.presents_zero δ
  induction n with
  | zero => exact ⟨_, _, h₀⟩
  | succ n ih =>
  obtain ⟨M, π, h⟩ := ih
  obtain ⟨P, flat, reg, free, u, onto, zero, desc⟩ := (E.product h.flat h.regular).some
  obtain ⟨ρ, one, (cons : ∀ v G, _ = u (v ⊗ₜ π G))⟩ := exists_linear (U := E.U) (0 : P) (((TensorProduct.mk X.A _ M).compr₂ u.hom).compl₂ π)
  refine ⟨M₀.prod (P.twist (-E.deg - δ)), π₀.prod ρ, h₀.flat.prod flat,
    (Eventually.and h₀.regular (regular_twist reg _)).mono fun _ => Mod.good_prod.2, fun {_ g F} m => ⟨h₀.mem m, ?_⟩, fun {g m} ⟨a, b⟩ => ?_,
    fun m => Prod.ext (h₀.zero m) (map_rel m free ρ fun v F G z => ?_), ?_⟩
  · refine polyDeg_cases (P := fun F => ρ F ∈ P.deg (g + (-E.deg - δ))) m (by simp [one]) (fun _ _ w G m => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b
    rw [cons]
    exact u.map_mem (Mod.tmul_mem ((X.const E.U).twist E.deg) M (g := -E.deg) (tmul_mem_constDeg (by simpa using X.one_mem) w) (h.mem m))
  · obtain ⟨F, hF, e⟩ := h₀.onto a
    obtain ⟨z, hz, q⟩ := Mod.exists_preimage u b (onto _)
    obtain ⟨G, hG, a, b⟩ : ∃ G ∈ polyDeg E.U δ (n + 1) g, π₀ G = 0 ∧ ρ G = u z := by
      refine Mod.tensor_induction hz (fun a b v hv m hm e => ?_) fun _ _ ⟨F, a⟩ ⟨G, b⟩ => ⟨F + G, add_mem a.1 b.1, by simp only [map_add, a.2, b.2, add_zero, and_self]⟩
      obtain ⟨G, hG, rfl⟩ := h.onto hm
      exact ⟨_, add_comm 1 n ▸ mul_mem_polyDeg (letter_mem hv rfl) hG (by rw [eq_sub_of_add_eq e]; abel), cons₀ v G, cons v G⟩
    have : ρ F = 0 := polyDeg_cases hF (by simp [one]) (by simp) (by simp +contextual)
    exact ⟨F + G, add_mem (polyDeg_mono (Nat.zero_le _) hF) hG, Prod.ext (by simp [a, e]) (by simpa [this, b] using q)⟩
  · refine poly_induction F (fun a => ?_) (fun w F _ => ?_) (by simp +contextual [add_mul])
    · rw [smul_mul_assoc, one_mul, map_smul, cons, zero _ z, smul_zero]
    · rw [mul_assoc, cons, h.zero (E.rel.mul_mem_left _ (letter_mem_rel z G)), tmul_zero, map_zero]
  obtain ⟨⟨σ₀, e₀⟩, σ, e⟩ := h₀.back, h.back
  obtain ⟨τ, q⟩ := desc ((LinearMap.mul X.A (Poly X E.U ⧸ E.rel)).compl₁₂ ((Ideal.Quotient.mkₐ X.A E.rel).toLinearMap ∘ₗ letter X E.U) σ) E.noTorsion
    fun v m z => mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2 (mul_one (letter X E.U v) ▸ letter_mem_rel z 1)) (σ m)
  refine ⟨σ₀.coprod τ, fun g F m => polyDeg_cases (P := fun F => σ₀ (π₀ F) + τ (ρ F) = Ideal.Quotient.mkₐ X.A E.rel F) m (fun a h => ?_) (fun m i w G hG => ?_)
    fun _ _ a b => by simp only [map_add, ← a, ← b]; abel⟩
  · rw [map_smul ρ, one, smul_zero, map_zero, add_zero]
    exact e₀ g _ (single_one (U := E.U) a ▸ single_mem_polyDeg h le_rfl (by simp))
  · cases i
    rw [cons₀, map_zero, zero_add, cons, q, map_mul, ← e _ G hG]; rfl

end Letters

end ArthurParameters.Nef
