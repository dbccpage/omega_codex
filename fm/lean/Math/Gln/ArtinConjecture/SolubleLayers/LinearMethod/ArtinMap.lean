import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev PadicAbsoluteGaloisGroup₂ : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

def HasDeg (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : Prop := ∀ x : PadicAlgCl p, ‖x‖ ≤ 1 → ‖s x ^ p ^ n - x‖ < 1

variable (K : PField p)

structure IsArtin (a : Kˣ →ₜ* TopologicalAbelianization K.fixingSubgroup) : Prop where
  deg : ∀ (u : Kˣ) (s : K.fixingSubgroup) (n : ℕ), a u = QuotientGroup.mk s →
    ‖Algebra.norm ℚ_[p] (u : K)‖ = ‖(p : ℚ_[p])‖ ^ n → HasDeg s.1 n
  norm : ∀ (M : IntermediateField K (PadicAlgCl p)) [FiniteDimensional K M] [IsAbelianGalois K M] (u : Kˣ)
    (s : K.fixingSubgroup), a u = QuotientGroup.mk s → ((∀ x ∈ M, s.1 x = x) ↔ ∃ y : M, Algebra.norm K y = u)

def artin : Kˣ →ₜ* TopologicalAbelianization K.fixingSubgroup := Classical.epsilon (IsArtin K)

def art (u : Kˣ) : K.fixingSubgroup := Quotient.out (artin K u)

theorem mk_art_eq_artin (u : Kˣ) : QuotientGroup.mk (art K u) = artin K u := Quotient.out_eq _

variable {K} {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G]

theorem exists_onUnits (φ : K.fixingSubgroup →ₜ* G) : ∃ f : Kˣ →ₜ* G, ∀ u, φ (art K u) = f u := by
  let f : TopologicalAbelianization K.fixingSubgroup →ₜ* G :=
    ⟨QuotientGroup.lift _ φ.toMonoidHom (Subgroup.topologicalClosure_minimal _
      (Abelianization.commutator_subset_ker _) ((isClosed_singleton (x := 1)).preimage φ.continuous)),
      continuous_quot_lift _ φ.continuous⟩
  exact ⟨f.comp (artin K), fun u => congrArg f (mk_art_eq_artin K u)⟩

def onUnits (φ : K.fixingSubgroup →ₜ* G) : Kˣ →ₜ* G where
  toFun u := φ (art K u)
  map_one' := by obtain ⟨f, h⟩ := exists_onUnits φ; simp only [h, map_one]
  map_mul' a b := by obtain ⟨f, h⟩ := exists_onUnits φ; simp only [h, map_mul]
  continuous_toFun := by obtain ⟨f, h⟩ := exists_onUnits φ; simp only [h]; exact f.continuous

theorem onUnits_apply (φ : K.fixingSubgroup →ₜ* G) (u : Kˣ) : onUnits φ u = φ (art K u) := rfl

def inclUnits {M : PField p} (h : K ≤ M) : Kˣ →* Mˣ := Units.map (IntermediateField.inclusion h).toMonoidHom

def normUnits {M : PField p} (h : K ≤ M) : Mˣ →* Kˣ :=
  letI := (IntermediateField.inclusion h).toAlgebra; Units.map (Algebra.norm K)

end ArtinSoluble.L
