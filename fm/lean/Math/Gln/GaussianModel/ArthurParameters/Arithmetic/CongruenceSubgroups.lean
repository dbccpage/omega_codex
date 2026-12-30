import Gln.GaussianModel.ArthurParameters.Arithmetic.Minkowski

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open Matrix RamanujanBound.Arith
open Chevalley (intMap)
open scoped ComplexOrder
variable {p : ℕ} {O F R J m : Type} [Fintype m] [DecidableEq m] [CommRing R] {B : Matrix m m ℤ}

theorem Bdd.descend {D X T : Type} [Group D] [Group X] [TopologicalSpace X] [ContinuousMul X] {φ : D →* X} {f : J → X} {γ : J → D}
    (b : Bdd fun j => f j * φ (γ j)) {c : J → T} (fin : (Set.range c).Finite) :
    ∃ r : J → J, (∀ j, c (r j) = c j) ∧ Bdd fun j => f j * φ (γ j * (γ (r j))⁻¹) :=
  let ⟨r, e, h⟩ := exists_reps fin; ⟨r, e, (b.prod (h fun j => φ (γ j)⁻¹)).map _ continuous_mul (by simp [mul_assoc])⟩

def modulo (M : R) : Matrix m m R →+* Matrix m m (R ⧸ Ideal.span {M}) := (Ideal.Quotient.mk _).mapMatrix

theorem modulo_eq {M : R} {X Y : Matrix m m R} : modulo M X = modulo M Y ↔ ∀ a b, M ∣ X a b - Y a b := by
  simp [modulo, ← Matrix.ext_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem modulo_mono {M N : R} (d : M ∣ N) {X : Matrix m m R} (e : modulo N X = 1) : modulo M X = 1 :=
  (modulo_eq.2 fun a b => d.trans (modulo_eq.1 (e.trans (map_one _).symm) a b)).trans (map_one _)

variable (R B) in
def special [StarRing R] : Subgroup SL[m, R] := (isometries R B).comap SpecialLinearGroup.toGL

theorem adjoint_eq [StarRing R] {g} (h : g ∈ isometries R B) : g.1ᴴ * intMap R B = intMap R B * g⁻¹.1 := g.eq_mul_inv_iff_mul_eq.2 h
theorem adjoint_special [StarRing R] {g} (h : g ∈ special R B) : g.1ᴴ * intMap R B = intMap R B * g⁻¹.1 := adjoint_eq h

variable [CommRing O] [NormedField F] [Algebra O F] (E : CMFieldOrder p O F)

theorem Bdd.deepen {M : E.Λ} (ne : M ≠ 0) {Γ : Subgroup SL[m, E.Λ]} {f : J → SL[m, F]} {γ : J → _} (h : ∀ j, γ j ∈ Γ)
    (b : Bdd fun j => f j * (γ j).map E.ι) : ∃ γ : J → _, (∀ j, γ j ∈ Γ ∧ modulo M (γ j).1 = 1) ∧ Bdd fun j => f j * (γ j).map E.ι := by
  have := Ring.HasFiniteQuotients.finiteQuotient (I := .span {M}) (by simpa)
  obtain ⟨r, e, b⟩ := b.descend (c := fun j => modulo M (γ j).1) (Set.toFinite _)
  refine ⟨_, fun j => ⟨mul_mem (h j) (inv_mem (h (r j))), ?_⟩, b⟩
  rw [Matrix.SpecialLinearGroup.coe_mul, map_mul, ← e, ← map_mul]; simp [mul_adjugate]

variable [IsDomain O] [IsDiscreteValuationRing O] [CharZero F]

theorem eq_of_modulo {X Y : Matrix m m E.Λ} (h : ∀ M ≠ 0, modulo M X = modulo M Y) : X = Y := Matrix.ext fun a b =>
  let ⟨M, ne, z⟩ := exists_level E (Set.finite_singleton (X a b - Y a b)); sub_eq_zero.1 (z _ rfl (modulo_eq.1 (h M ne) a b))

variable (pos : (intMap ℂ B).PosDef)
include pos

theorem bdd_unitary {γ : J → _} (h : ∀ j, γ j ∈ isometries E.Λ B) (s) : Bdd fun j => (γ j).1.map (E.σ s) :=
  let ⟨_, l⟩ := bounded_isometries pos; bdd_of_norm fun j => l _ (map_mem_isometries _ (E.σ_star s) (h j))

variable [IsLocal p O F]

theorem finite_of_adjoint {X Y : J → Matrix m m E.Λ} (e : ∀ j, (X j)ᴴ * intMap E.Λ B = intMap E.Λ B * Y j) (u : Bdd fun j => (X j).map E.ι)
    (v : Bdd fun j => (Y j).map E.ι) (w : ∀ s, Bdd fun j => (X j).map (E.σ s)) : (Set.range X).Finite :=
  let ⟨b, h⟩ := isUnit_form pos F
  finite_matrices E u (v.map (b.1 * · * b⁻¹.1) (by fun_prop) fun j => b.mul_inv_eq_iff_eq_mul.2 (by simpa [h] using congr(($(e j)).map E.ι).symm)) w

theorem exists_deep {Z : Set F} (c : IsCompact Z) : ∃ M ≠ 0, ∀ γ ∈ isometries E.Λ B,
    modulo M γ.1 = 1 → E.ι γ.1.trace ∈ Z → E.ι γ⁻¹.1.trace ∈ Z → γ = 1 := by
  have conj {γ} (h : γ ∈ isometries E.Λ B) : star γ.1.trace = γ⁻¹.1.trace := injective_of_algebraic E.ι <| by
    obtain ⟨b, e⟩ := isUnit_form pos F
    rw [← trace_conjTranspose, AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← trace_units_conj b (γ⁻¹.1.map _)]
    exact congrArg _ (b.eq_mul_inv_iff_mul_eq.2 (by simpa [e] using congr(($(adjoint_eq h)).map E.ι)))
  let J := {γ // γ ∈ isometries E.Λ B ∧ E.ι γ.1.trace ∈ Z ∧ E.ι γ⁻¹.1.trace ∈ Z}
  have fin := finite_of_bdd E (x := fun γ : J => γ.1.1.trace) ⟨Z, c, (·.2.2.1)⟩ ⟨Z, c, fun γ => by simpa only [conj γ.2.1] using γ.2.2.2⟩
    fun s => (bdd_unitary E pos (fun γ : J => γ.2.1) s).map trace (by fun_prop) fun _ => (AddMonoidHom.map_trace ..).symm
  obtain ⟨M, ne, z⟩ := exists_level E (fin.image (· - (1 : Matrix m m E.Λ).trace))
  refine ⟨M, ne, fun γ h e u v => Chevalley.map_injective' (injective_of_algebraic (E.σ 0)) ?_⟩
  have t : γ.1.trace = (1 : Matrix m m _).trace := sub_eq_zero.1 <| z _ ⟨_, ⟨⟨γ, h, u, v⟩, rfl⟩, rfl⟩ <|
    (Finset.dvd_sum fun a _ => modulo_eq.1 (e.trans (map_one _).symm) a a).trans (Finset.sum_sub_distrib ..).dvd
  have : ((γ⁻¹.1 - 1) * (γ.1 - 1)).trace = 0 := by simp [mul_sub, sub_mul, ← conj h, t, -Matrix.coe_units_inv]
  rw [map_one]
  refine eq_one_of_trace pos (map_mem_isometries _ (E.σ_star 0) h) ?_
  change (((E.σ 0).mapMatrix γ⁻¹.1 - 1) * ((E.σ 0).mapMatrix γ.1 - 1)).trace = 0
  rw [← map_one (E.σ 0).mapMatrix, ← map_sub, ← map_sub, ← map_mul, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, this, map_zero]

end ArthurParameters.Arithmetic
