import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli.HodgeTateWeightZeroSubrepresentations
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.Torelli.Mochizuki
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateDecomposition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torelli
open Filter Topology Function Submodule Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Matrix
open AnabelianReciprocityLaw.DeRham (LocalGroup act AxSenTate)

variable {p g : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

section
variable {P : ProfiniteGrp.{0}} {M : Subgroup P} {e : n → P} {b : n → P → ℤ_[p]} {α α' : MulAut P}
  {β β' : P → ℂ_[p]}

variable (M α) in
structure ActsOn : Prop where
  continuous : Continuous α
  mem : ∀ y ∈ M, α y ∈ M

theorem ActsOn.mul (h : ActsOn M α) (h' : ActsOn M α') : ActsOn M (α * α') := ⟨h.1.comp h'.1, fun y hy => h.2 _ (h'.2 y hy)⟩

theorem actsOn_conj (M : Subgroup P) [h : M.Normal] (a : P) : ActsOn M (MulAut.conj a) :=
  ⟨IsTopologicalGroup.continuous_conj a, fun y hy => h.conj_mem y hy a⟩

theorem ActsOn.isCharacter (h : ActsOn M α) (hβ : IsCharacter M β) : IsCharacter M (β ∘ α) :=
  ⟨hβ.1.comp h.1.continuousOn h.2, fun x hx y hy => by simpa using hβ.2 _ (h.2 x hx) _ (h.2 y hy)⟩

variable (p M α) in
def FixesCohomology : Prop := ∀ β : P → ℂ_[p], IsCharacter M β → ∀ y ∈ M, β (α y) = β y

theorem fixesCohomology_conj {a : P} (ha : a ∈ M) : FixesCohomology p M (MulAut.conj a) := fun β hβ y hy => by
  rw [MulAut.conj_apply, hβ.2 _ (mul_mem ha hy) _ (inv_mem ha), hβ.2 a ha y hy, hβ.map_inv ha, add_neg_cancel_comm]

variable (e b α) in
def homologyMatrix : Matrix n n ℚ_[p] := of fun i j => b i (α (e j))

variable (dual : IsDualBasis M e b)
include dual

theorem exists_character (v : n → ℂ_[p]) : ∃ β, IsCharacter M β ∧ β ∘ e = v :=
  ⟨_, .sum (dual.padic ℂ_[p]).2 v, funext ((dual.padic ℂ_[p]).sum_apply v)⟩

theorem comp_eq_iff (h : IsCharacter M β) (h' : IsCharacter M β') : β ∘ e = β' ∘ e ↔ ∀ y ∈ M, β y = β' y := by
  refine ⟨fun eq y hy => ?_, fun h => funext fun i => h _ (dual.mem i)⟩
  rw [← (dual.padic ℂ_[p]).eq_sum h y hy, ← (dual.padic ℂ_[p]).eq_sum h' y hy]
  simp only [show ∀ i, β (e i) = β' (e i) from congrFun eq]

theorem vecMul_homologyMatrix (h : ActsOn M α) (hβ : IsCharacter M β) :
    (β ∘ e) ᵥ* complexify (homologyMatrix e b α) = (β ∘ α) ∘ e :=
  funext fun j => .trans (by rw [Finset.sum_apply]; rfl) ((dual.padic ℂ_[p]).eq_sum hβ _ (h.2 _ (dual.mem j)))

theorem matrix_eq_iff {A B : Matrix n n ℂ_[p]} : A = B ↔ ∀ β, IsCharacter M β → (β ∘ e) ᵥ* A = (β ∘ e) ᵥ* B :=
  ⟨by simp +contextual, fun h => ext_iff_vecMul.2 fun v => (exists_character dual v).elim fun β hβ => hβ.2 ▸ h β hβ.1⟩

theorem homologyMatrix_mul (h : ActsOn M α) (h' : ActsOn M α') :
    homologyMatrix e b (α * α') = homologyMatrix e b α * homologyMatrix e b α' :=
  complexify_injective <| (matrix_eq_iff dual).2 fun β hβ => by
    rw [map_mul, ← vecMul_vecMul, vecMul_homologyMatrix dual h hβ, vecMul_homologyMatrix dual h' (h.isCharacter hβ)]
    exact vecMul_homologyMatrix dual (h.mul h') hβ

theorem homologyMatrix_eq_one (h : ActsOn M α) : homologyMatrix e b α = 1 ↔ FixesCohomology p M α := by
  rw [← map_eq_one_iff _ complexify_injective, matrix_eq_iff dual]
  exact forall₂_congr fun β hβ => by rw [vecMul_homologyMatrix dual h hβ, vecMul_one, comp_eq_iff dual (h.isCharacter hβ) hβ]; rfl

theorem homologyMatrix_one : homologyMatrix e b 1 = 1 :=
  (homologyMatrix_eq_one dual ⟨continuous_id, fun _ => id⟩).2 fun _ _ _ _ => rfl

end

variable {P : ProfiniteGrp.{0}} (Y : Curve p (PadicAlgCl p) P) {M : OpenNormalSubgroup P} {e : n → P} {b : n → P → ℤ_[p]}
  {β : P → ℂ_[p]}

variable (M) in
theorem eventually_actsOn : ∀ᶠ σ in 𝓝 1, ActsOn M.toSubgroup (localAut Y σ) :=
  (Descent.eventually_mem_iff ((isLocalAction Y).1 M)).mono fun _ h => ⟨Y.continuous_aut _, fun y => (h y).1⟩

theorem eventually_mem_galois : ∀ᶠ σ : LocalGroup p in 𝓝 1, σ.toRingEquiv ∈ Y.galois :=
  localGalois_le_globalGalois Y.eventually_mem_galois

variable (e b) in
abbrev galoisHomologyMatrix (σ : LocalGroup p) : Matrix n n ℚ_[p] := homologyMatrix e b (localAut Y σ)

variable (dual : IsDualBasis M.toSubgroup e b)
include dual

theorem isGerm_galoisHomologyMatrix : IsGerm (galoisHomologyMatrix Y e b) := by
  refine ⟨?_, (eventually_subgroup ((eventually_mem_galois Y).and (eventually_actsOn Y M))).mono fun U h σ hσ τ hτ =>
    (congrArg _ (Y.aut_mul (h σ hσ).1 (h τ hτ).1)).trans (homologyMatrix_mul dual (h σ hσ).2 (h τ hτ).2)⟩
  have lim (y : P) : Tendsto (localAut Y · y) (𝓝 1) (𝓝 y) := by
    simpa using Tendsto.const_mul y (f := fun σ => y⁻¹ * localAut Y σ y)
      fun _ hU => ((HodgeTate.tendsToOne Y).eventually_mem_nhds hU).mono fun _ h => h y
  rw [← homologyMatrix_one dual]
  exact tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (continuous_subtype_val.tendsto _).comp
    (((dual.2 i).1.continuousAt (M.isOpen.mem_nhds (dual.mem j))).tendsto.comp (lim _))

theorem image_semiInvariant (w : ℕ) : LinearMap.funLeft ℂ_[p] ℂ_[p] e ''
    {β | IsSemiInvariant (localAut Y) M.toSubgroup (fun σ => (cyclotomicValue σ ^ w)⁻¹) β} =
      {v | IsHodgeTateWeightVector (galoisHomologyMatrix Y e b) w v} := by
  have key {β : P → ℂ_[p]} (hβ : IsCharacter M.toSubgroup β) : IsHodgeTateWeightVector (galoisHomologyMatrix Y e b) w (β ∘ e) ↔
      ∀ᶠ σ in 𝓝 1, ∀ y ∈ M.toSubgroup, act σ (β y) = (cyclotomicValue σ ^ w)⁻¹ * β (localAut Y σ y) :=
    eventually_congr <| (eventually_actsOn Y M).mono fun σ h => by
      rw [vecMul_homologyMatrix dual h hβ, eq_comm, ← eq_inv_smul_iff₀ (pow_ne_zero w (cyclotomicValue_ne_zero σ))]
      exact comp_eq_iff dual (β := act σ ∘ β) ⟨(AnabelianReciprocityLaw.DeRham.continuous_act σ).comp_continuousOn hβ.1,
        fun x hx y hy => by simp [hβ.2 x hx y hy]⟩ ((h.isCharacter hβ).smul _)
  refine Set.Subset.antisymm (by rintro _ ⟨β, h, rfl⟩; exact (key h.1).2 h.2) fun v h => ?_
  obtain ⟨β, hβ, rfl⟩ := exists_character dual v
  exact ⟨β, ⟨hβ, (key hβ).1 h⟩, rfl⟩

theorem map_weightZero : (weightZero (localAut Y) M.toSubgroup).map (LinearMap.funLeft _ _ e) = hodgeTateWeightZeroPart₂ (galoisHomologyMatrix Y e b) := by
  simp only [hodgeTateWeightZeroPart₂, ← image_semiInvariant Y dual, weightZero, map_span, pow_zero, inv_one, Pi.one_def]

variable [RiemannExistence] (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g)
include hP hg

theorem vecMul_mem_hodgeTateWeightZeroPart_iff {α : MulAut P} (h : ActsOn M.toSubgroup α) (hβ : IsCharacter M.toSubgroup β) :
    (β ∘ e) ᵥ* complexify (homologyMatrix e b α) ∈ hodgeTateWeightZeroPart₂ (galoisHomologyMatrix Y e b) ↔ HasWeightZero Y (β ∘ α) := by
  rw [vecMul_homologyMatrix dual h hβ, ← map_weightZero Y dual]
  exact ⟨fun ⟨_, mem, eq⟩ => ⟨M.toOpenSubgroup, mem_weightZero_congr ((isLocalAction Y).1 M) mem
    ((comp_eq_iff dual (isCharacter_of_mem mem) (h.isCharacter hβ)).1 eq)⟩, fun zero => ⟨_, zero.mem hP hg M (h.isCharacter hβ), rfl⟩⟩

theorem isHodgeTateGerm (tate : AxSenTate p) : IsHodgeTateGerm (galoisHomologyMatrix Y e b) := by
  refine ⟨isGerm_galoisHomologyMatrix Y dual, eq_top_iff'.2 fun v => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := exists_character dual v
  obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  have mem := mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] e) (HodgeTate.mem_sup (hP := hP) T tate hβ)
  have one := image_semiInvariant Y dual 1
  simp only [pow_one] at one
  rw [Submodule.map_sup, map_weightZero Y dual, map_span, one, hodgeTateWeightZeroPart₂, ← span_union] at mem
  exact span_mono (fun _ h => h.elim (⟨0, ·⟩) (⟨1, ·⟩)) mem

end MainClauses.AnabelianReciprocity.ProP.Two.Torelli
