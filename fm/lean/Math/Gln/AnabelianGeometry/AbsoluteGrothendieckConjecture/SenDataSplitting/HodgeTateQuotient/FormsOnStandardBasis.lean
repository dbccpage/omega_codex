import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.DualBasis

namespace AbsoluteGrothendieck.W71.HodgeTateQuotient₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def isDeterminedByStdBasis (m : ℕ) (f : padicRationalSpace p m → ℂ_[p]) : Prop :=
  ∀ v, f v = ∑ i, algebraMap ℚ_[p] ℂ_[p] (v i) * f (Pi.single i 1)

def stdBasisDeterminedForms (m : ℕ) : Submodule ℂ_[p] (padicRationalSpace p m → ℂ_[p]) where
  carrier := {f | isDeterminedByStdBasis m f}
  add_mem' := fun {f g} hf hg v => by
    show f v + g v = ∑ i, _ * (f _ + g _)
    rw [hf v, hg v, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (mul_add _ _ _).symm
  zero_mem' := fun v => by simp
  smul_mem' := fun a f hf v => by
    show a • f v = ∑ i, _ * (a • f _)
    rw [hf v, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring

theorem stdBasisDeterminedForms_of {m : ℕ} (f : padicRationalSpace p m →+ ℂ_[p]) (hf : Continuous f) : (⇑f) ∈ stdBasisDeterminedForms m :=
  fun v => AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single f hf v

def evalAtStdBasis (m : ℕ) : (padicRationalSpace p m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin m → ℂ_[p]) :=
  LinearMap.pi fun i => LinearMap.proj (Pi.single i 1)

theorem evalAtStdBasis_apply {m : ℕ} (f : padicRationalSpace p m → ℂ_[p]) (i : Fin m) :
    evalAtStdBasis m f i = f (Pi.single i 1) := rfl

theorem evalAtStdBasis_inj {m : ℕ} {f : padicRationalSpace p m → ℂ_[p]} (hf : f ∈ stdBasisDeterminedForms m) (h0 : evalAtStdBasis m f = 0) :
    f = 0 := by
  funext v
  rw [hf v]
  have : ∀ i, f (Pi.single i 1) = 0 := fun i => congrFun h0 i
  simp [this]

theorem card_le_of_linearIndependent_stdBasisForms {m : ℕ} {ι : Type} [Fintype ι] {F : ι → padicRationalSpace p m → ℂ_[p]}
    (hF : ∀ i, F i ∈ stdBasisDeterminedForms m) (hli : LinearIndependent ℂ_[p] F) : Fintype.card ι ≤ m := by
  have hli' : LinearIndependent ℂ_[p] (evalAtStdBasis m ∘ F) := by
    refine hli.map ?_
    rw [Submodule.disjoint_def]
    intro f hf hk
    refine evalAtStdBasis_inj ((Submodule.span_le.2 ?_) hf) hk
    rintro _ ⟨i, rfl⟩
    exact hF i
  have := hli'.fintype_card_le_finrank
  rwa [Module.finrank_fin_fun] at this

theorem le_card_of_coord_mem_span {m : ℕ} {ι : Type} [Fintype ι] {F : ι → padicRationalSpace p m → ℂ_[p]}
    (hsp : ∀ i : Fin m, (fun v : padicRationalSpace p m => algebraMap ℚ_[p] ℂ_[p] (v i)) ∈
      Submodule.span ℂ_[p] (Set.range F)) : m ≤ Fintype.card ι := by
  have htop : Submodule.span ℂ_[p] (Set.range (evalAtStdBasis m ∘ F)) = ⊤ := by
    rw [Set.range_comp, Submodule.span_image, eq_top_iff, ← (Pi.basisFun ℂ_[p] (Fin m)).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := Submodule.mem_map_of_mem (f := evalAtStdBasis m) (hsp i)
    have heq : Pi.basisFun ℂ_[p] (Fin m) i =
        evalAtStdBasis m (fun v : padicRationalSpace p m => algebraMap ℚ_[p] ℂ_[p] (v i)) := by
      funext j
      rw [evalAtStdBasis_apply, Pi.basisFun_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_apply, hij, Ne.symm hij]
    rw [SetLike.mem_coe, heq]
    exact this
  have h := finrank_range_le_card (R := ℂ_[p]) (evalAtStdBasis m ∘ F)
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun] at h
  exact h

end

end AbsoluteGrothendieck.W71.HodgeTateQuotient₂
