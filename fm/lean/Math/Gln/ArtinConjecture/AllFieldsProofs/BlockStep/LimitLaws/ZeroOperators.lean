import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitMap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh

section
variable {A ι ι' : Type} [CommRing A] {r : ℕ}

def zeroOperator (Y : BoundarySequence A) : Y.SequenceOperator := ⟨0, 0, 0, 0, by simp, by simp⟩

variable {X Z Q : Cx A}

theorem mat_zero : mat (0 : X ⟶ Z) = 0 := by
  funext i j; simp [mat]

theorem comp_zero' (n : ℤ) (g : Mat Z Q) : g ∘[n] (0 : Mat X Z) = 0 := by
  funext i j; simp [comp]

theorem zero_comp' (n : ℤ) (f : Mat X Z) : (0 : Mat Z Q) ∘[n] f = 0 := by
  funext i j; simp [comp]

theorem null_zero (𝔟 : Ideal A) (n : ℤ) : Null 𝔟 n (0 : Mat X Z) := fun i j _ => ⟨0, 0, by simp⟩

theorem isChainMap_zero (𝔟 : Ideal A) (n : ℤ) : IsChainMapMod 𝔟 n (0 : Mat X Z) := fun i j _ => by
  simp [ArtinAllFields.CyclicPatchedModules.comm, comp_zero', zero_comp']

theorem inter_zero (𝔟 : Ideal A) (n : ℤ) (f : Mat X Z) : Inter 𝔟 n f 0 0 := by
  simpa [ArtinAllFields.CyclicPatchedModules.Inter, mat_zero, comp_zero', zero_comp'] using null_zero (X := X) (Z := Z) 𝔟 n

variable {Y : BoundarySequence A} {Φ : Maps r Y} {p : ℕ} {𝔟 : Ideal A} {g : ℤ} {Zc : Y.E ⟶ Y.E} {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)}
  {op : ι → Y.SequenceOperator} {own polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E}

theorem vanishes_zero₂ (k : ℤ) : Φ.VanishesOnCommonKernel 𝔟 g k 0 := ⟨0, 0, isChainMap_zero _ _, isChainMap_zero _ _, by
  simpa [zero_comp'] using null_zero (X := Y.B) (Z := Y.E) 𝔟 (g + k)⟩

theorem laws_mix (h : Φ.Laws p 𝔟 g Zc dZ op own polar b φ) (op' : ι' → Y.SequenceOperator) (own' polar' : Set ι')
    (hop : ∀ ν, op' ν = zeroOperator Y ∨ ∃ ν₀, op' ν = op ν₀ ∧ (ν ∈ own' → ν₀ ∈ own) ∧ (ν ∈ polar' → ν₀ ∈ polar)) :
    Φ.Laws p 𝔟 g Zc dZ op' own' polar' b φ where
  split := h.split
  augmentation_compatibility := h.augmentation_compatibility
  Theta_isChainMap := h.Theta_isChainMap
  m_isChainMap := h.m_isChainMap
  iZero_isChainMap := h.iZero_isChainMap
  cap_isChainMap := h.cap_isChainMap
  cap_incl := h.cap_incl
  cap_proj := h.cap_proj
  Θ_incl := h.Θ_incl
  proj_m := h.proj_m
  i₀_Z := h.i₀_Z
  mirror := h.mirror
  root := h.root
  op_aug ν := by
    rcases hop ν with e | ⟨ν₀, e, -, -⟩
    · rw [e]; simpa [zeroOperator] using inter_zero 𝔟 g Φ.aug
    · rw [e]; exact h.op_aug ν₀
  op_capB ν c := by
    rcases hop ν with e | ⟨ν₀, e, -, -⟩
    · rw [e]; exact inter_zero 𝔟 _ _
    · rw [e]; exact h.op_capB ν₀ c
  op_i₀ ν hν := by
    rcases hop ν with e | ⟨ν₀, e, o, -⟩
    · rw [e]; simpa [zeroOperator] using inter_zero 𝔟 (-g - r) Φ.i₀
    · rw [e]; exact h.op_i₀ ν₀ (o hν)
  op_capX ν hν c := by
    rcases hop ν with e | ⟨ν₀, e, o, -⟩
    · rw [e]; exact inter_zero 𝔟 _ _
    · rw [e]; exact h.op_capX ν₀ (o hν) c
  cap_comm := h.cap_comm
  kos := h.kos
  ends ν hν := by
    rcases hop ν with e | ⟨ν₀, e, -, o⟩
    · rw [e]; refine ⟨fun _ => 0, fun _ => isChainMap_zero _ _, ?_⟩
      convert null_zero (X := Y.B) (Z := Y.B) 𝔟 0 using 1; funext i j; simp [zeroOperator, mat_zero, comp_zero']
    · rw [e]; exact h.ends ν₀ (o hν)
  pole ν hν ν' hν' := by
    rcases hop ν with e | ⟨ν₀, e, -, o⟩ <;> rcases hop ν' with e' | ⟨ν₀', e', -, o'⟩
    · rw [e, e']; refine ⟨fun _ => 0, fun _ => isChainMap_zero _ _, ?_⟩
      convert null_zero (X := Y.W) (Z := Y.X) 𝔟 0 using 1; funext i j; simp [zeroOperator, mat_zero, comp_zero']
    · rw [e, e']; refine ⟨fun _ => 0, fun _ => isChainMap_zero _ _, ?_⟩
      convert null_zero (X := Y.W) (Z := Y.X) 𝔟 0 using 1; funext i j; simp [zeroOperator, mat_zero, comp_zero']
    · rw [e, e']; refine ⟨fun _ => 0, fun _ => isChainMap_zero _ _, ?_⟩
      convert null_zero (X := Y.W) (Z := Y.X) 𝔟 0 using 1; funext i j; simp [zeroOperator, mat_zero, comp_zero']
    · rw [e, e']; exact h.pole ν₀ (o hν) ν₀' (o' hν')
  one ν hν := by
    rcases hop ν with e | ⟨ν₀, e, -, o⟩
    · rw [e]; simpa [zeroOperator, mat_zero, comp_zero'] using vanishes_zero₂ (Φ := Φ) (𝔟 := 𝔟) (g := g) 1
    · rw [e]; exact h.one ν₀ (o hν)
  two ν hν := by
    rcases hop ν with e | ⟨ν₀, e, -, o⟩
    · rw [e]; simpa [zeroOperator, mat_zero, comp_zero'] using vanishes_zero₂ (Φ := Φ) (𝔟 := 𝔟) (g := g) 2
    · rw [e]; exact h.two ν₀ (o hν)

end

theorem padic_hom_ext {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (h : IsNilpotent (p : R)) (f g : ℤ_[p] →+* R) : f = g := by
  obtain ⟨k, hk⟩ := h
  have key : ∀ φ : ℤ_[p] →+* R, ∀ x, φ x = ((PadicInt.appr x k : ℕ) : R) := fun φ x => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec k x)
    have e : x = (PadicInt.appr x k : ℤ_[p]) + y * (p : ℤ_[p]) ^ k := by rw [hy]; ring
    calc φ x = φ ((PadicInt.appr x k : ℤ_[p]) + y * (p : ℤ_[p]) ^ k) := congrArg φ e
      _ = _ := by rw [map_add, map_mul, map_pow, map_natCast, map_natCast, hk, mul_zero, add_zero]
  exact RingHom.ext fun x => (key f x).trans (key g x).symm

theorem exists_kroneckerClass_stageRing {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : ArtinAllFields.Cx.Side p K} {W R : Type} [CommRing W] [Algebra ℤ_[p] W]
    [CommRing R] [Algebra ℤ_[p] R] [Algebra W R] (nil : IsNilpotent (p : R)) (κ : ArtinAllFields.Cx.Side.KroneckerData W X) :
    ∃ κ' : ArtinAllFields.Cx.Side.KroneckerData R X, ∀ N₁ N₂ s U, ArtinAllFields.Zeta.kernel κ' N₁ N₂ s U = algebraMap W R (ArtinAllFields.Zeta.kernel κ N₁ N₂ s U) := by
  have hc : ∀ x : ℤ_[p], algebraMap W R (algebraMap ℤ_[p] W x) = algebraMap ℤ_[p] R x := fun x =>
    congrArg (fun ψ : ℤ_[p] →+* R => ψ x) (padic_hom_ext nil ((algebraMap W R).comp (algebraMap ℤ_[p] W)) (algebraMap ℤ_[p] R))
  let φ : W →ₐ[ℤ_[p]] R := { algebraMap W R with commutes' := hc }
  obtain ⟨κ', h⟩ := ArtinAllFields.Zeta.exists_kernel_eq_map κ φ
  exact ⟨κ', h⟩

theorem isLetter_comp {Λ G H : Type} [CommRing Λ] [IsLocalRing Λ] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    {l : G → Λ} (hl : IsLetter l) (m : H →ₜ* G) : IsLetter (l ∘ m) := fun k => by
  obtain ⟨U, hU⟩ := hl k
  refine ⟨U.comap m.toMonoidHom m.continuous_toFun, fun g h hh => ?_⟩
  simpa only [Function.comp_apply, map_mul] using hU (m g) (m h) hh

theorem baseChange_congr {R A M N : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (L₁ L₂ : M →ₗ[R] N) (s : R) (hs : algebraMap R A s = 0) (h : ∀ v, L₁ v = L₂ v + s • (L₁ v - L₂ v)) :
    L₁.baseChange A = L₂.baseChange A := by
  ext v
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply, LinearMap.coe_restrictScalars,
    LinearMap.baseChange_tmul]
  rw [h v, TensorProduct.tmul_add, ← TensorProduct.smul_tmul, Algebra.smul_def, hs, zero_mul, TensorProduct.zero_tmul, add_zero]

theorem patch_map_congr_of_eventually_eq {R : ℕ → Type} [∀ j, CommRing (R j)] {A : Type} [CommRing A] {x : StageRingProduct R →+* A}
    (hx : ∀ a b : StageRingProduct R, (∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a i = b i) → x a = x b) {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)}
    {f g : ∀ i, Y i ⟶ Y' i} (e : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), f i = g i) : (patchingFunctor x).map f = (patchingFunctor x).map g := by
  classical
  let _ : Algebra (StageRingProduct R) A := x.toAlgebra
  let s : StageRingProduct R := fun i => if f i = g i then 0 else 1
  have hs : x s = 0 := by
    rw [← map_zero x]; exact hx _ _ (e.mono fun i h => by simp [s, h])
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext ?_
  exact baseChange_congr (R := StageRingProduct R) (A := A) (ArtinAllFields.OperatorCalculus.piMod.map fun i => (f i).f k).hom (ArtinAllFields.OperatorCalculus.piMod.map fun i => (g i).f k).hom s hs
    fun v => by
      funext i
      change ((f i).f k).hom (v i) = ((g i).f k).hom (v i) + (if f i = g i then (0 : R i.1) else 1) • (((f i).f k).hom (v i) - ((g i).f k).hom (v i))
      by_cases h : f i = g i
      · rw [if_pos h, zero_smul, add_zero, h]
      · rw [if_neg h, one_smul, add_sub_cancel]

theorem isKos_zero {A : Type} [CommRing A] {r : ℕ} {B E : Cx A} (g : ℤ) (t : Fin r → A) :
    IsKos g t (fun _ => (0 : Mat B E)) := fun J i j _ => by
  simp [ArtinAllFields.CyclicPatchedModules.comm, comp_zero', zero_comp']

end ArtinAllFieldsProofs.StageLimitDictionary
