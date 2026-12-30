import Gln.Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex GT TensorProduct NumberField.InfinitePlace.Completion
noncomputable section
namespace QuaternionJacquetLanglands.IndependentRestatement
abbrev FiniteAdeles₅ (F : Type) [Field F] [NumberField F] := FiniteAdeleRing (𝓞 F) F
variable {F : Type} [Field F] [NumberField F]
def finiteAdelicToAdelicGL2 : GL (Fin 2) (FiniteAdeles₅ F) →* G F := emb
  { toFun := fun x => ((0, x) : Ad F)
    map_zero' := rfl
    map_add' := fun _ _ => Prod.ext (add_zero _).symm rfl
    map_mul' := fun _ _ => Prod.ext (mul_zero _).symm rfl }
structure IsCuspWt2 (φ : G F → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin 2) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  level : IsOpen {k | ∀ g, φ (g * finiteAdelicToAdelicGL2 k) = φ g}
  smooth : ∀ (w : InfinitePlace F) (hw : w.IsReal), SmoothAt (jInf w (ringEquivRealOfIsReal hw)) φ
  wt : ∀ (w : InfinitePlace F) (hw : w.IsReal) (θ : ℝ) g,
    φ (g * jInf w (ringEquivRealOfIsReal hw) (ex !![0, 1; -1, 0] θ)) = exp (2 * θ * I) * φ g
  hol : ∀ (w : InfinitePlace F) (hw : w.IsReal) g, lie (jInf w (ringEquivRealOfIsReal hw)) !![1, 0; 0, -1] φ g
    - I * lie (jInf w (ringEquivRealOfIsReal hw)) !![0, 1; 1, 0] φ g = 0
  cen : ∀ (w : InfinitePlace F) (hw : w.IsReal) (c : ℝˣ) g, φ (g * jInf w (ringEquivRealOfIsReal hw) (diag c c)) = φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ (μ : Measure (Ad F)) [μ.IsAddHaarMeasure] (D : Set (Ad F)),
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ → ∀ g, ∫ x in D, φ (n x * g) ∂μ = 0
variable (F) in
def S2 : Submodule ℂ (G F → ℂ) := Submodule.span ℂ {φ | IsCuspWt2 φ}
variable {D : Type} [DivisionRing D] [Algebra F D] (ι : FiniteAdeles₅ F ⊗[F] D ≃ₐ[FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₅ F))
def quaternionUnitsToFiniteAdelicGL2 : Dˣ →* GL (Fin 2) (FiniteAdeles₅ F) := Units.map
  ((ι : FiniteAdeles₅ F ⊗[F] D →+* Matrix (Fin 2) (Fin 2) (FiniteAdeles₅ F)).comp Algebra.TensorProduct.includeRight.toRingHom)
def SmoothQuaternionicForms : Submodule ℂ (GL (Fin 2) (FiniteAdeles₅ F) → ℂ) where
  carrier := {f | (∀ (d : Dˣ) x, f (quaternionUnitsToFiniteAdelicGL2 ι d * x) = f x) ∧ ∃ U : OpenSubgroup (GL (Fin 2) (FiniteAdeles₅ F)), ∀ u ∈ U, ∀ x, f (x * u) = f x}
  add_mem' := fun ⟨h1, U, hU⟩ ⟨h2, V, hV⟩ => ⟨fun d x => by simp [h1, h2], U ⊓ V, fun u hu x => by simp [hU u hu.1, hV u hu.2]⟩
  zero_mem' := ⟨fun _ _ => rfl, ⊤, fun _ _ _ => rfl⟩
  smul_mem' := fun c f ⟨h1, U, hU⟩ => ⟨fun d x => by simp [h1], U, fun u hu x => by simp [hU u hu]⟩
def ρD : Representation ℂ (GL (Fin 2) (FiniteAdeles₅ F)) (SmoothQuaternionicForms ι) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun d x => by simp [mul_assoc, f.2.1 d],
        (f.2.2.choose.comap ⟨⟨fun u => g⁻¹ * u * g, by simp⟩, fun u v => by group⟩
          ((continuous_const.mul continuous_id).mul continuous_const)), fun u hu x => by
          have := f.2.2.choose_spec _ hu (x * g); simpa [mul_assoc] using this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' := fun g h => by ext f x; simp [mul_assoc]
def detPart : Submodule ℂ (SmoothQuaternionicForms ι) where
  carrier := {f | ∃ h : (FiniteAdeles₅ F)ˣ → ℂ, ∀ x, f.1 x = h (GeneralLinearGroup.det x)}
  add_mem' := fun ⟨h, hh⟩ ⟨k, hk⟩ => ⟨h + k, fun x => by simp [hh, hk]⟩
  zero_mem' := ⟨0, fun _ => rfl⟩
  smul_mem' := fun c f ⟨h, hh⟩ => ⟨c • h, fun x => by simp [hh]⟩
def Statement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (D : Type) [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D], 1 < Module.finrank ℚ F → Module.finrank F D = 4 →
    (∀ τ : F →+* ℝ, letI := τ.toAlgebra; Nonempty ((ℝ ⊗[F] D) ≃ₐ[ℝ] Quaternion ℝ)) →
    ∀ ι : FiniteAdeles₅ F ⊗[F] D ≃ₐ[FiniteAdeles₅ F] Matrix (Fin 2) (Fin 2) (FiniteAdeles₅ F),
    (∃ T : (SmoothQuaternionicForms ι ⧸ detPart ι) ≃ₗ[ℂ] S2 F, ∀ g (f : SmoothQuaternionicForms ι), (T (Submodule.Quotient.mk (ρD ι g f)) : G F → ℂ) =
      fun x => (T (Submodule.Quotient.mk f) : G F → ℂ) (x * finiteAdelicToAdelicGL2 g)) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 2) (FiniteAdeles₅ F)) V),
      π.IsIrreducible → ∀ S T : Representation.IntertwiningMap π (ρD ι), S ≠ 0 → ∃ c : ℂ, ∀ v, T v = c • S v
end QuaternionJacquetLanglands.IndependentRestatement
