import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.MarkedExtensionSingleLevel.Conjugation

namespace AbsoluteGrothendieck.VertexKernelTriviality.Ba
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ cE)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def conjHomOfConjMem {V W : Subgroup F} (u : F) (h : ∀ d ∈ V, u * d * u⁻¹ ∈ W) : V →* W where
  toFun d := ⟨u * d * u⁻¹, h d d.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem continuous_conjHomOfConjMem {V W : Subgroup F} (u : F) (h : ∀ d ∈ V, u * d * u⁻¹ ∈ W) : Continuous (conjHomOfConjMem u h) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

def characterComapConj {V W O : Subgroup F} {C : Type} [Group C] (u : F) (h : ∀ d ∈ V, u * d * u⁻¹ ∈ W)
    (hO : ∀ d ∈ O, u * d * u⁻¹ ∈ O) (χ : {χ : W →* C // IsLocallyConstant χ ∧ ∀ d : W, (d : F) ∈ O → χ d = 1}) :
    {χ : V →* C // IsLocallyConstant χ ∧ ∀ d : V, (d : F) ∈ O → χ d = 1} :=
  ⟨χ.1.comp (conjHomOfConjMem u h), χ.2.1.comp_continuous (continuous_conjHomOfConjMem u h),
    fun _ hd => χ.2.2 _ (hO _ hd)⟩

theorem card_characters_conjSubgroup_eq {V O : Subgroup F} {C : Type} [Group C] {u : F} (hu : u ∈ SubgroupNormaliser O) :
    Nat.card {χ : cj u V →* C // IsLocallyConstant χ ∧ ∀ d : cj u V, (d : F) ∈ O → χ d = 1} =
      Nat.card {χ : V →* C // IsLocallyConstant χ ∧ ∀ d : V, (d : F) ∈ O → χ d = 1} := by
  have h1 : ∀ d ∈ V, u * d * u⁻¹ ∈ cj u V := fun d hd => mem_conjSubgroup_iff₁₄.2 (by simpa [mul_assoc] using hd)
  have h2 : ∀ d ∈ cj u V, u⁻¹ * d * u⁻¹⁻¹ ∈ V := fun d hd => by simpa using mem_conjSubgroup_iff₁₄.1 hd
  refine Nat.card_congr ⟨characterComapConj u h1 fun d hd => conj_mem_of_mem_normaliser₃ hu hd, characterComapConj u⁻¹ h2 fun d hd => conj_mem_of_mem_normaliser₃ (inv_mem hu) hd,
    fun χ => Subtype.ext (MonoidHom.ext fun d => ?_), fun χ => Subtype.ext (MonoidHom.ext fun d => ?_)⟩
  · have e : conjHomOfConjMem u h1 (conjHomOfConjMem u⁻¹ h2 d) = d := Subtype.ext (by simp [conjHomOfConjMem, mul_assoc])
    exact congrArg χ.1 e
  · have e : conjHomOfConjMem u⁻¹ h2 (conjHomOfConjMem u h1 d) = d := Subtype.ext (by simp [conjHomOfConjMem, mul_assoc])
    exact congrArg χ.1 e
end

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* Γ)

theorem cE_ker_coe (h : π.ker) (X : Subgroup π.ker) : cE π (h : E) X = cj h X := by
  unfold cE cj
  congr 1

theorem treeData_dg_cj {n : ℕ} (x : Fin n → π.ker) {N : Subgroup π.ker} {u : π.ker} (hu : u ∈ N) (V : Subgroup π.ker) :
    (treeDataOfMarkedExtension p π x).dg N (cj u V) = (treeDataOfMarkedExtension p π x).dg N V := by
  have := card_characters_conjSubgroup_eq (V := V) (C := Multiplicative (ZMod p)) (Nm_le_Nm_Op (p := p) N (le_normaliser_self N hu))
  exact congrArg (fun m : ℕ => Nat.log p m - 1) this

theorem treeData_dg_eq_of_Rk {n : ℕ} (x : Fin n → π.ker) {N V : Subgroup π.ker} {d : ℕ} (h : LevelTreeComparison.HasCharacterRank p (LevelTreeComparison.Op p N) V (d + 1)) :
    (treeDataOfMarkedExtension p π x).dg N V = d := by
  have h2 : (treeDataOfMarkedExtension p π x).dg N V = Nat.log p (p ^ (d + 1)) - 1 := congrArg (fun m : ℕ => Nat.log p m - 1) h
  rw [h2, Nat.log_pow (Fact.out : p.Prime).one_lt]
  rfl

end
end AbsoluteGrothendieck.VertexKernelTriviality.Ba
