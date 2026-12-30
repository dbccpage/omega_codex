import Gln.ArtinConjecture.GaloisFields.Topology.FiniteDimensionality.LinearityOfClosedForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.InvariantCochainAlgebra
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.DeRhamListComparison ArtinSoluble
open ArtinSoluble.Z.K (cob)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

def coboundaryLinearMap₃ (X : Setup K N) : Coc X →ₗ[ℂ] Coc X where
  toFun := cob
  map_add' θ θ' := funext fun s => ArtinSoluble.Z.K.cob_add
  map_smul' c θ := funext fun s => ArtinSoluble.Z.K.cob_smul c

theorem invariantCochain_zero : IsInvariantCochain X 0 := ⟨rfl, fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩

theorem invariantCochain_add {θ θ' : Coc X} (h : IsInvariantCochain X θ) (h' : IsInvariantCochain X θ') : IsInvariantCochain X (θ + θ') :=
  ⟨by simp [h.nil, h'.nil], fun γ s a => by simp [h.left, h'.left, mulVec_add],
    fun u hu s a => by simp [h.right u hu, h'.right u hu]⟩

theorem invariantCochain_smul (c : ℂ) {θ : Coc X} (h : IsInvariantCochain X θ) : IsInvariantCochain X (c • θ) :=
  ⟨by simp [h.nil], fun γ s a => by simp [h.left, mulVec_smul],
    fun u hu s a => by simp [h.right u hu]⟩

theorem invariantCochain_sub {θ θ' : Coc X} (h : IsInvariantCochain X θ) (h' : IsInvariantCochain X θ') : IsInvariantCochain X (θ - θ') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ θ']; exact invariantCochain_add h (invariantCochain_smul _ h')

theorem invariantCochain_sum_smul {m : ℕ} (d : Fin m → ℂ) (θ : Fin m → Coc X) (h : ∀ j, IsInvariantCochain X (θ j)) : IsInvariantCochain X (∑ j, d j • θ j) :=
  Finset.sum_induction _ (IsInvariantCochain X) (fun _ _ h₁ h₂ => invariantCochain_add h₁ h₂) invariantCochain_zero fun j _ => invariantCochain_smul (d j) (h j)

def CocyclesModInvariantCoboundaries (X : Setup K N) : Submodule ℂ (Coc X) where
  carrier := {v | ∃ θ β : Coc X, IsInvariantCochain X θ ∧ cob θ = 0 ∧ (∀ s, s.length ≠ X.q + 1 → θ s = 0) ∧ IsInvariantCochain X β ∧
    v = θ - cob β}
  zero_mem' := ⟨0, 0, invariantCochain_zero, (coboundaryLinearMap₃ X).map_zero, fun _ _ => rfl, invariantCochain_zero, by
    show (0 : Coc X) = 0 - coboundaryLinearMap₃ X 0; simp⟩
  add_mem' := by
    rintro _ _ ⟨θ, β, h1, h2, h3, h4, rfl⟩ ⟨θ', β', h1', h2', h3', h4', rfl⟩
    refine ⟨θ + θ', β + β', invariantCochain_add h1 h1', ?_, fun s hs => by simp [h3 s hs, h3' s hs], invariantCochain_add h4 h4', ?_⟩
    · show coboundaryLinearMap₃ X (θ + θ') = 0; rw [map_add]; exact (congrArg₂ (· + ·) h2 h2').trans (add_zero 0)
    · show _ = _ - coboundaryLinearMap₃ X (β + β'); rw [map_add]; show _ = θ + θ' - (cob β + cob β'); abel
  smul_mem' := by
    rintro c _ ⟨θ, β, h1, h2, h3, h4, rfl⟩
    refine ⟨c • θ, c • β, invariantCochain_smul c h1, ?_, fun s hs => by simp [h3 s hs], invariantCochain_smul c h4, ?_⟩
    · show coboundaryLinearMap₃ X (c • θ) = 0; rw [map_smul]; exact (congrArg (c • ·) h2).trans (smul_zero c)
    · show _ = _ - coboundaryLinearMap₃ X (c • β); rw [map_smul]; show c • (θ - cob β) = c • θ - c • cob β; rw [smul_sub]
end

theorem finDimQ_of_split (h1 : ListFinG) (h2 : DeRhamSurjectiveAllDegrees) (h3 : DeRhamInjectiveAllDegrees) : ArtinGalois.CyclePoincareDualitySplit.FinDimQ := by
  unfold ArtinGalois.CyclePoincareDualitySplit.FinDimQ
  intro K _ _ N X hS
  obtain ⟨m, b, hb⟩ := h1 K N X hS
  let T : Submodule ℂ (Coc X) := Submodule.span ℂ (Set.range b) ⊓ CocyclesModInvariantCoboundaries X
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hT : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.iff_fg.mp hT)
  have hgT : ∀ j, g j ∈ T := fun j => hg ▸ Submodule.subset_span (Set.mem_range_self j)
  have hgW : ∀ j, g j ∈ CocyclesModInvariantCoboundaries X := fun j => (hgT j).2
  choose θ β hθ hcθ hdθ hβ hgθ using hgW
  choose w hw γ hγ hwγ using fun j => h2 K N X hS (θ j) (hθ j) (hcθ j) (hdθ j)
  refine ⟨n, w, hw, fun ζ hζ => ?_⟩
  obtain ⟨c, β₁, hβ₁, e1⟩ := hb (dRγ X ζ) (invariantCochain_deRham_of_closed hζ) (cob_dRγ hζ) (deg_dRγ ζ)
  have hmem : ∑ i, c i • b i ∈ T := by
    refine ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)), ?_⟩
    refine ⟨dRγ X ζ, β₁, invariantCochain_deRham_of_closed hζ, cob_dRγ hζ, deg_dRγ ζ, hβ₁, ?_⟩
    show _ = _ - coboundaryLinearMap₃ X β₁
    rw [e1]; show _ = _ + cob β₁ - cob β₁; abel
  rw [← hg] at hmem
  obtain ⟨d, e2⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨d, h3 K N X hS ζ (∑ j, d j • w j) hζ (closed0_lin d w hw)
    (β₁ + ∑ j, d j • (γ j - β j)) (invariantCochain_add hβ₁ (invariantCochain_sum_smul d _ fun j => invariantCochain_sub (hγ j) (hβ j))) ?_⟩
  have lin : dRγ X (∑ j, d j • w j) = ∑ j, d j • dRγ X (w j) := by
    funext s a
    rw [dRγ_lin d w (fun j => (hw j).smooth) s a]
    simp only [Finset.sum_apply, Pi.smul_apply]
  have e34 : ∀ j, coboundaryLinearMap₃ X (γ j) - coboundaryLinearMap₃ X (β j) = g j - dRγ X (w j) := by
    intro j
    show cob (γ j) - cob (β j) = _
    rw [← hwγ j, hgθ j]; abel
  show _ = coboundaryLinearMap₃ X _
  rw [lin, map_add, map_sum]
  simp_rw [map_smul, map_sub, e34, smul_sub, Finset.sum_sub_distrib, e2]
  rw [e1]; show _ = cob β₁ + _; abel

end ArtinGaloisProofs.InvariantCochainAlgebra

theorem ArtinGalois.DeRhamListComparison.finiteDimOfDeRhamBijective_holds : ArtinGalois.DeRhamListComparison.FiniteDimOfDeRhamBijective := by
  unfold ArtinGalois.DeRhamListComparison.FiniteDimOfDeRhamBijective
  exact ArtinGaloisProofs.InvariantCochainAlgebra.finDimQ_of_split
