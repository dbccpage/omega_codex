import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Covers
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.CauchyInequality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
open IntermediateField

variable {p : ℕ} [hp : Fact p.Prime] {k F E Ω : Type} {P : ProfiniteGrp.{0}}

def Lifts [Field k] [Field E] [Algebra k E] [MulSemiringAction P E] (σ : k ≃+* k) (α : P ≃ₜ* P) (s : Finset E) : Prop :=
  ∃ ε : E ≃+* E, (∀ c, ε (algebraMap k E c) = algebraMap k E (σ c)) ∧ (∀ (γ : P) y, ε (γ • y) = α γ • ε y) ∧
    ∀ y ∈ s, ε y = y

theorem Lifts.mono [Field k] [Field E] [Algebra k E] [MulSemiringAction P E] {σ : k ≃+* k} {α : P ≃ₜ* P}
    {s s' : Finset E} (h : Lifts σ α s) (hs : s' ⊆ s) : Lifts σ α s' :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun y hy => h.2.2 y (hs hy)⟩

variable (P) in
abbrev whole : OpenNormalSubgroup P := ⟨⟨⊤, isOpen_univ⟩, inferInstanceAs (⊤ : Subgroup P).Normal⟩

namespace Cover
variable [NormedField k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F] [Field E]
  [Algebra k E] [Algebra F E] [IsScalarTower k F E] [MulSemiringAction P E] (X : Cover p k F E P)

instance instIsParameterT : IsParameter k X.t := .of_transcendental X.pencil.transcendental

def forms (M : OpenNormalSubgroup P) : Set E := 
  Subtype.val '' (polar k (algebraMap F (X.level M) X.t) : Set (X.level M))

theorem forms_subset (M : OpenNormalSubgroup P) : X.forms M ⊆ polar k (algebraMap F E X.t) := by
  rintro _ ⟨y, hy, rfl⟩
  have := (map_mem_polar_iff (t := algebraMap F (X.level M) X.t) (x := y) ((X.level M).val.restrictScalars k)).2 hy
  simpa using this

include X in
theorem smul_algebraMap (γ : P) (x : F) : γ • algebraMap F E x = algebraMap F E x :=
  (X.mem_level (M := whole P)).1 (IntermediateField.algebraMap_mem _ x) γ trivial

variable [IsGalois F E]

theorem one_mem_forms (M : OpenNormalSubgroup P) : 1 ∈ X.forms M :=
  ⟨1, ⟨Subalgebra.one_mem _, by simpa using self_mem_regular⟩, rfl⟩

theorem t_mem_forms (M : OpenNormalSubgroup P) : algebraMap F E X.t ∈ X.forms M :=
  ⟨algebraMap F _ X.t, ⟨self_mem_regular, by simp [IsParameter.ne_zero k X.t]⟩, rfl⟩

variable [Field Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω]

variable (Ω) in
def proj : Gal(Ω/F) →* P := X.galois.toMonoidHom.comp (AlgEquiv.restrictNormalHom E)

theorem proj_smul (γ : Gal(Ω/F)) (y : E) : algebraMap E Ω (X.proj Ω γ • y) = γ • algebraMap E Ω y :=
  (congrArg _ (X.galois_smul _ y)).trans (γ.restrictNormal_commutes E y)

theorem proj_eq {γ : Gal(Ω/F)} {g : P} (h : ∀ y, γ • algebraMap E Ω y = algebraMap E Ω (g • y)) : X.proj Ω γ = g :=
  X.galois.symm.injective <| AlgEquiv.ext fun y => (algebraMap E Ω).injective <| by
    simpa [← X.galois_smul, proj_smul] using h y

theorem proj_mem_iff {γ : Gal(Ω/F)} {M : OpenNormalSubgroup P} :
    X.proj Ω γ ∈ M ↔ ∀ y ∈ X.level M, γ • algebraMap E Ω y = algebraMap E Ω y := by
  simp only [← X.proj_smul, (algebraMap E Ω).injective.eq_iff]
  exact ⟨fun h y hy => X.mem_level.1 hy _ h, X.mem_of_smul_eq⟩

variable [IsGalois F Ω]

variable (Ω) in
theorem proj_surjective : Function.Surjective (X.proj Ω) :=
  X.galois.surjective.comp (AlgEquiv.restrictNormalHom_surjective Ω)

theorem exists_eq_of_fixed {y : Ω} (h : ∀ γ, X.proj Ω γ = 1 → γ • y = y) : ∃ x, algebraMap E Ω x = y :=
  have := IsGalois.tower_top_of_isGalois F E Ω
  (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2 fun γ => h (γ.restrictScalars F) (X.proj_eq (by simp))

variable [Algebra k Ω] [IsScalarTower k F Ω] [IsUltrametricDist k]

variable (Ω) in
theorem exists_growth (small : ‖(p : k)‖ < 1) {ι : Type} [Finite ι] {β : ι → P → ℤ_[p]} (hβ : ∀ i, IsCharacter ⊤ (β i)) :
    ∃ K > 0, ∀ N : OpenNormalSubgroup P, ∃ M ≤ N, ∃ n : ℕ, (∀ γ ∈ M, ∀ i, ‖β i γ‖ ≤ (p : ℝ)⁻¹ ^ n) ∧ ∀ f ∈ X.level M,
      gaussNorm k (algebraMap F Ω X.t) (derivative k (algebraMap F Ω X.t) (algebraMap E Ω f) / algebraMap E Ω f) ≤
        K / ‖(p : k)‖ ^ n := by
  obtain ⟨K, hK, bound⟩ := exists_logDerivative_le_of_roots Ω small X.t
  refine ⟨K, hK, fun N => ?_⟩
  have := IsFunctionField.finiteDimensional k F (X.level N)
  obtain ⟨n, bound⟩ := bound ((X.level N).map (IsScalarTower.toAlgHom F E Ω))
    ((X.level N).equivMap _).toLinearEquiv.finiteDimensional
  let χ : P →* Multiplicative (ι → ZMod (p ^ n)) := .mk' (fun γ => .ofAdd fun i => (β i γ).toZModPow n) fun a b =>
    funext fun i => (congrArg _ ((hβ i).2 a trivial b trivial)).trans ((PadicInt.toZModPow n).map_add ..)
  have mem {γ} : γ ∈ χ.ker ↔ ∀ i, (β i γ).toZModPow n = 0 := funext_iff
  have isOpen : IsOpen (χ.ker : Set P) := by
    convert isOpen_iInter_of_finite fun i =>
      (isLocallyConstant_toZModPow n {0}).preimage (continuousOn_univ.1 (hβ i).1) using 1
    exact Set.ext fun γ => mem.trans (by simp)
  refine ⟨N ⊓ ⟨⟨χ.ker, isOpen⟩, χ.normal_ker⟩, inf_le_left, n, fun γ hγ i => ?_, fun f hf => bound _ ?_⟩
  · simpa using toZModPow_eq_iff.1 ((mem.1 hγ.2 i).trans (map_zero _).symm)
  refine (InfiniteGalois.fixedField_fixingSubgroup _).le fun ⟨γ, hγ⟩ => (X.proj_mem_iff (γ := γ)).1 ?_ f hf
  refine ⟨X.proj_mem_iff.2 fun y hy => hγ ⟨_, subset_adjoin _ _ (.inl ⟨y, hy, rfl⟩)⟩, mem.2 fun i => ?_⟩
  obtain ⟨y, f, y0, hf, -, eigen⟩ := X.kummer (M := whole P) (hβ i) n
  have : X.proj Ω γ • y = y := (algebraMap E Ω).injective <| (X.proj_smul γ y).trans <| hγ ⟨_, subset_adjoin _ _ <| .inr <|
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun g => by
      rw [← map_pow, hf]
      exact (X.proj_mem_iff (γ := g) (M := whole P)).1 trivial _ f.2⟩
  rw [← map_zero (PadicInt.toZModPow n), ← X.roots.pow_eq_iff]
  exact smul_left_injective k y0 (by simpa [eigen _ trivial] using this)

end Cover

end MainClauses.AnabelianReciprocity.Forms.Rigidity.MochizukiProPIsomorphism
