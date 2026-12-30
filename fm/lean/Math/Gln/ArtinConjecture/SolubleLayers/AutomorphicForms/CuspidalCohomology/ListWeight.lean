import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.OneFactor
import Gln.Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.LatticeFiltration
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)

namespace RepresentationWeight
open L.Loc
variable {N : ℕ} (𝒱 : Weight N)

theorem eq_top {v : 𝒱.d → ℂ} (h : v ≠ 0) (y : 𝒱.d → ℂ) : ∃ A, A *ᵥ v = y := by
  obtain ⟨j, h : v j ≠ 0⟩ := Function.ne_iff.1 h
  exact ⟨.of fun i => Pi.single j (y i / v j), funext fun i => by simp [mulVec, dotProduct, Pi.single_apply, h]⟩

theorem mem_of_ρ (M : Submodule ℂ (Matrix 𝒱.d 𝒱.d ℂ)) (h : ∀ g : GL (Fin N) ℂ, 𝒱.ρ g.1 ∈ M) (A) : A ∈ M :=
  ((𝒱.span_rep ℂ).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => M.smul_mem _ (h g)))) trivial

open Weight Highest in
theorem exists_low : ∃ u : 𝒱.d → ℂ, u ≠ 0 ∧ ∀ b : Matrix (Fin N) (Fin N) ℂ, b.BlockTriangular id → u ᵥ* 𝒱.ρ bᵀ = (∏ i, b i i ^ 𝒱.hw i) • u := by
  obtain ⟨u, u0, h⟩ := Highest.exists_covec 𝒱
  have nz {v : 𝒱.d → ℤ} (h : v ≠ 0) : (fun i => (v i : ℂ)) ≠ 0 := by simpa [funext_iff] using h
  have tr (l : Matrix (Fin N) (Fin N) ℂ) : top (diffs 𝒱) lᵀ = top (diffs 𝒱) l := by simp only [Highest.top, minor, ← transpose_submatrix, det_transpose]
  let l (w : 𝒱.d → ℂ) : Matrix 𝒱.d 𝒱.d ℂ →ₗ[ℂ] ℂ := ⟨⟨fun A => w ⬝ᵥ A *ᵥ fun i => 𝒱.vec i, by simp [add_mulVec]⟩, by simp [smul_mulVec]⟩
  refine ⟨_, nz (v := u) (by rintro rfl; simp at u0), fun b hb => dotProduct_eq _ _ fun y => ?_⟩
  obtain ⟨A, rfl⟩ := eq_top 𝒱 (nz 𝒱.vec_ne) y
  refine mem_of_ρ 𝒱 (LinearMap.eqLocus (l _) (l _)) (fun g => ?_) A
  show _ ⬝ᵥ _ = _ ⬝ᵥ _
  rw [← dotProduct_mulVec, mulVec_mulVec, ← 𝒱.ρ.map_mul, smul_dotProduct, h, h, ← tr, transpose_mul, transpose_transpose, top_mul_upper _ _ hb, tr, top_upper _ hb]
  simp only [sum_diffs, smul_eq_mul]; ring

def tr (g : GL (Fin N) ℂ) : GL (Fin N) ℂ := ((isUnit_transpose _).2 g.isUnit).unit
@[simp] theorem tr_val (g : GL (Fin N) ℂ) : (tr g).1 = g.1ᵀ := rfl

theorem exists_transp {d : ℕ} (c : Fin d ≃ 𝒱.d) : ∃ ξ, DefiniteUnitaryGroup.IsHighestWeightRep (fun j => 𝒱.hw j) ξ ∧ ∀ g : GL (Fin N) ℂ, ξ g = (𝒱.ρ g.1ᵀ)ᵀ.submatrix c c := by
  obtain ⟨ξ, E⟩ : ∃ ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ, ∀ g, ξ g = (𝒱.ρ g.1ᵀ)ᵀ.submatrix c c :=
    ⟨⟨⟨fun g => (𝒱.ρ g.1ᵀ)ᵀ.submatrix c c, by simp⟩, by simp⟩, fun _ => rfl⟩
  refine ⟨ξ, ⟨⟨0, fun i j => .rename Prod.swap (.map (Int.castRingHom ℂ) (𝒱.poly (c j) (c i))), fun g i j => ?_⟩,
    ⟨(Function.ne_iff.1 𝒱.vec_ne).elim fun i _ => (c.symm i).pos, fun V hV => or_iff_not_imp_left.2 fun h => eq_top_iff.2 fun y _ => ?_⟩, ?_⟩, E⟩
  · rw [pow_zero, mul_one, MvPolynomial.eval_rename, MvPolynomial.eval_map, E]; rfl
  · obtain ⟨v, m, v0⟩ := V.ne_bot_iff.1 h
    obtain ⟨A, e⟩ := eq_top 𝒱 (c.symm.surjective.injective_comp_right.ne v0) (y ∘ c.symm)
    obtain ⟨l, hl⟩ : ∃ l : Matrix 𝒱.d 𝒱.d ℂ →ₗ[ℂ] Fin d → ℂ, ∀ A, l A = Aᵀ.submatrix c c *ᵥ v :=
      ⟨⟨⟨fun A => Aᵀ.submatrix c c *ᵥ v, by simp [submatrix_add, add_mulVec]⟩, by simp [submatrix_smul, smul_mulVec]⟩, fun _ => rfl⟩
    simpa [hl, submatrix_mulVec_equiv, e, Function.comp_assoc] using mem_of_ρ 𝒱 (V.comap l) (fun g => by simpa [E, hl] using hV (tr g) v m) Aᵀ
  · obtain ⟨u, u0, h⟩ := exists_low 𝒱
    refine ⟨u ∘ c, c.surjective.injective_comp_right.ne u0, fun b hb => ?_⟩
    rw [E, submatrix_mulVec_equiv, Function.comp_assoc, c.self_comp_symm, Function.comp_id, mulVec_transpose, h _ hb]
    ext; simp

theorem exists_dual {d : ℕ} (c : Fin d ≃ 𝒱.d) (k : ℤ) : ∃ ξ, DefiniteUnitaryGroup.IsHighestWeightRep (fun j => -(𝒱.hw j.rev + (𝒱.shift + k))) ξ ∧
    ∀ g i j, ξ g i j = g⁻¹.1.det ^ k * 𝒱.rep g⁻¹ (c j) (c i) := by
  obtain ⟨ξ, h, E⟩ := exists_transp 𝒱 c
  obtain ⟨t, ht⟩ : ∃ t : GL (Fin N) ℂ →* GL (Fin N) ℂ, ∀ g, (t g).1 = g⁻¹.1ᵀ := ⟨.mk' (tr ·⁻¹) fun a b => Units.ext (by simp), fun _ => rfl⟩
  refine ⟨(AutomorphicCohomology.HighestWeightDeterminantTwist.tw (𝒱.shift + k) ξ).comp t, ?_, fun g i j => ?_⟩
  · exact NonPolarizableAndCovers.SingleFactorModel.hwD (a := fun j => 𝒱.hw j + (𝒱.shift + k)) (AutomorphicCohomology.HighestWeightDeterminantTwist.isHighestWeight_twist h _) fun g g' e => by rw [MonoidHom.comp_apply, Units.ext ((ht g).trans e.symm)]
  show (t g).1.det ^ (𝒱.shift + k) * ξ (t g) i j = _ * ((g⁻¹.det ^ 𝒱.shift).1 * 𝒱.ρ g⁻¹.1 (c j) (c i))
  rw [E, ht, det_transpose, zpow_add₀ g⁻¹.det_ne_zero, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, transpose_transpose,
    submatrix_apply, transpose_apply]; ring

theorem exists_places (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] :
    ∃ t : AutomorphicRepresentationsGL.CP K ⊕ AutomorphicRepresentationsGL.CP K ≃ (K →+* ℂ), ∀ i, t (.inl i) = AutomorphicRepresentationsGL.coE i ∧ t (.inr i) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
  refine ⟨.ofBijective (Sum.elim (·.1.embedding) fun i => ComplexEmbedding.conjugate i.1.embedding) ⟨?_, fun τ => ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · rintro (i | i) (j | j) e <;> obtain rfl : i = j := Subtype.ext (by simpa using congrArg InfinitePlace.mk e)
    exacts [rfl, (IsTotallyComplex.complexEmbedding_not_isReal _ e.symm).elim, (IsTotallyComplex.complexEmbedding_not_isReal _ e).elim, rfl]
  · obtain e | e := InfinitePlace.embedding_mk_eq τ
    exacts [⟨.inl ⟨.mk τ, IsTotallyComplex.isComplex _⟩, e⟩, ⟨.inr ⟨.mk τ, IsTotallyComplex.isComplex _⟩, by simp [e]⟩]

theorem exists_gal {K : IntermediateField ℚ Qb} (σ : K →+* ℂ) : ∃ g : GQ, Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb)) = σ := by
  obtain ⟨g, h⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC (ComplexEmbedding.lift Qb σ) (Subsingleton.elim _ _)
  exact ⟨g.symm, by rw [← RingHom.comp_assoc, h, ComplexEmbedding.lift_comp_algebraMap]⟩

theorem antitone_highestWeight : Antitone 𝒱.hw := by
  cases N
  · exact fun i => i.elim0
  refine Fin.antitone_iff_succ_le.2 fun i => ?_
  have a := 𝒱.highestWeightEq i.succ; have b := 𝒱.highestWeightEq i.castSucc; have c := 𝒱.anti i.castSucc_lt_succ
  rw [Fin.val_succ] at a; rw [Fin.val_castSucc] at b; omega

theorem anti (k : ℤ) : Antitone fun j : Fin N => -(𝒱.hw j.rev + k) := fun i j h => by have := antitone_highestWeight 𝒱 (Fin.rev_le_rev.2 h); simp only; omega

theorem isWt {K : IntermediateField ℚ Qb} [NumberField K] [IsTotallyComplex K] {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (k : E → ℤ) :
    ArtinGalois.RCt.IsWt (E := K) (fun σ j => -(𝒱.hw j.rev + (𝒱.shift + k (e.symm σ)))) (rows (complexTwistedRep e 𝒱 k)) := by
  obtain ⟨d, ⟨c⟩⟩ := Finite.exists_equiv_fin 𝒱.d
  choose ξ h v using fun σ => exists_dual 𝒱 c.symm (k (e.symm σ))
  obtain ⟨t, ht⟩ := exists_places K
  obtain ⟨b, hb⟩ : ∃ b : (AutomorphicRepresentationsGL.CP K → Fin d × Fin d) ≃ (E → 𝒱.d), ∀ p i, b p (e.symm (t i)) = c.symm (i.elim (fun i => (p i).1) fun i => (p i).2) :=
    ⟨((Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans ((t.trans e.symm).arrowCongr c.symm),
      by rintro p (i | i) <;> simp⟩
  have ent (γ : GL (Fin N) K) (p q) : complexTwistedRep e 𝒱 k γ p q = ∏ σ, (γ.map (e σ)).1.det ^ k σ * 𝒱.rep (γ.map (e σ)) (p σ) (q σ) := by
    rw [Finset.prod_mul_distrib]
    refine congrArg₂ (fun a b : ℂ => a * b) ?_ rfl
    simp [RingHom.map_det]
  refine ⟨⟨fun σ j => -(𝒱.hw j.rev + (𝒱.shift + k (e.symm σ))), fun _ => anti 𝒱 _, fun _ => d, fun _ => d, _, _, fun _ => h _, fun _ => h _⟩, .funCongrLeft ℂ ℂ b, rfl, fun γ x p => ?_⟩
  classical
  refine (Fintype.sum_equiv b _ (fun q => x q * complexTwistedRep e 𝒱 k γ⁻¹ q (b p)) fun q => ?_).symm
  rw [ent, mul_comm]
  refine congrArg (x (b q) * ·) ?_
  rw [← (t.trans e.symm).prod_comp, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.trans_apply, hb, e.apply_symm_apply, v]
  rw [(ht i).1, (ht i).2]; rfl
end RepresentationWeight

theorem exists_isWt (f : Z.Form) [IsTotallyComplex f.K] {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (f.K →+* ℂ)) (𝒱 : L.Loc.Weight f.f.n) (k : E → ℤ)
    (h : ArtinGalois.Z.HasWeights₂ f f.K fun σ i => 𝒱.wt i + k (e.symm σ)) {P} (hP : f.IsCusp P) :
    ∃ wt, ArtinGalois.RCt.IsWt (E := f.K) wt (rows (complexTwistedRep e 𝒱 k)) ∧ (P.twAbs (f.x + (f.f.n - 1) / 2 : ℝ)).Wt wt := by
  refine ⟨_, RepresentationWeight.isWt 𝒱 e k, fun σ => ⟨RepresentationWeight.anti 𝒱 _, ?_⟩⟩
  have w : f.weights σ = Finset.univ.image fun i => 𝒱.wt i + k (e.symm σ) := by obtain ⟨g, rfl⟩ := RepresentationWeight.exists_gal σ; exact h.2.2 g
  rw [DeterminantTwist.inf_z (k := f.K), hP.inf, w, Finset.image_val_of_injOn (𝒱.anti.add_const _).injective.injOn]
  conv_rhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  have a := congrArg (Int.cast (R := ℂ)) (𝒱.highestWeightEq i)
  have b : (i.rev.1 : ℂ) + i.1 + 1 = f.f.n := by norm_cast; rw [Fin.val_rev]; omega
  simp only [Function.comp, Fin.revPerm_apply, Fin.rev_rev, AutomorphicRepresentationsGL.rhoB, L.Loc.Weight.shift]
  push_cast at a ⊢
  linear_combination -a - b

end ArtinSoluble.X.CuspidalCohomology
