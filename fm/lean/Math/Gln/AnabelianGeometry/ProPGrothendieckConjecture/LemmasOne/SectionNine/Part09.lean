import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Main

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (IsLatticePreservingMatrix IsCutOutOfCurves₂ exists_embedding_relations_mod_range exists_sum_comp_proj_eq_sum det_pi_comp_proj)
variable {l : ℕ} [Fact l.Prime] {Ω κ F W : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k k₀ : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
theorem sectionNine_lemma8 (fy : MovedPartInLargerChart) {z} (le : (ms T z - 1).range ≤ c.U) {ρ : Au l → End ℚ_[l] (ms T z - 1).range} (dk : IsCommutingOrderPrimeAut τ M.t k z) (hρ : ∀ σ, IsIsometryFixingField k σ → ∀ v, (ρ σ v).1 = ms T (τ σ) v)
    (h : ∃ ν, finrank ℚ_[l] (ms T z - 1).range = 2 * ν ∧ ∃ y : Fin (4 * ν) → c.lat, LinearIndependent ℚ_[l] fun i => (y i).1 ∘ₗ Submodule.inclusion le) :
    ∃ (ν : ℕ) (M' : GaussModel b F) (k₃ : FinitePadicSubfield l), ∀ (k : FinitePadicSubfield l) (Λ : AbsoluteGenusZero.N.Lw b a ε k), k₃.1 ≤ k.1 → ∃ (c : AbsoluteGenusZero.N.Lc τ T Λ M') (ι : _), HasRationalLatticeLogarithms Λ.E c.X ι ρ ν := by
  refine Exists.elim h fun ν hy => ?_
  refine Exists.elim (fy l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c z le ρ ν dk hy.1 hρ hy.2) fun M' h' => Exists.elim h' fun k₃ gf => ?_
  have f := gf.2
  refine Exists.elim ((q1_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1).2 _ gf.1) fun k₄ f4 => Exists.elim (l8_up ![k₃, k₄]) fun k₅ f5 => ?_
  exact ⟨ν, M', k₅, fun k Λ o => (f4 k ((f5 1).trans o) Λ).elim fun c => (f k Λ c ((f5 0).trans o)).elim fun _ v => ⟨c, _, v⟩⟩
variable {Y : Cy l (Au l) Λ.E.toSv.Z} (is : Λ.IsCompatibleCyclotomicDatum k₀ Y) {j r : ℕ} {u : Au l → End ℚ_[l] W} [FiniteDimensional ℚ_[l] W] (fu : Y.AttainsHomBound u)
include is fu
theorem l8_in (ι : (Fin j → W) →ₗ[ℚ_[l]] Fin r → Fin T.w → ℚ_[l]) (eq : ∀ σ, IsIsometryFixingField k σ → ∀ v i, ι (u σ ∘ v) i = ms T (τ σ) (ι v i)) : ∃ ι₀ : _ →ₗ[ℚ_[l]] Fin r → c.U, c.U.subtype.compLeft _ ∘ₗ ι₀ = ι :=
  ⟨.pi fun i => (LinearMap.proj i ∘ₗ ι).codRestrict c.U (sectionNine_lemma14 _ _ fun x => q4_mem c is (.proj i ∘ₗ ι ∘ₗ LinearMap.single ℚ_[l] (fun _ => W) x) fu
    fun σ o => LinearMap.ext fun v => (congrArg (ι · i) (l8_sc _ x v)).trans (eq σ ((is.2.2 σ).1.1 o) _ i)), rfl⟩
variable {ι : (Fin j → W) →ₗ[ℚ_[l]] Fin r → c.U} (eq : ∀ σ, IsIsometryFixingField k σ → ∀ v i, (ι (u σ ∘ v) i).1 = ms T (τ σ) (ι v i))
include eq
theorem sectionNine_lemma4 (v i) : c.S.V.π (c.ι (ι v i)) = ((ε : ℤ) * l) ^ Λ.f • c.ι (ι v i) ∧ ∀ σ, IsIsometryFixingField k σ → c.ι (ι ((u σ).compLeft _ v) i) = c.S.V.g σ (c.ι (ι v i)) :=
  have gz (σ) (o : IsIsometryFixingField k σ) (v) : c.ι (ι ((u σ).compLeft _ v) i) = c.S.V.g σ (c.ι (ι v i)) := (galois_apply_inclusion_eq Λ.E Λ.Y c.X T c.ι c.ok.2.1 c.ok.2.2.1 o _ _ (eq σ o v i)).symm
  ⟨@sectionNine_lemma5 l _ W c.S.Z _ _ _ c.S.md j (c.ι ∘ₗ .proj i ∘ₗ ι) c.S.V.π _ (fun x => q4_pi c is ((c.ι ∘ₗ .proj i ∘ₗ ι) ∘ₗ LinearMap.single ℚ_[l] (fun _ => W) x) fu
    fun σ o => LinearMap.ext fun v => (congrArg (fun v => c.ι (ι v i)) (l8_sc _ x v)).trans (gz σ ((is.2.2 σ).1.1 o) _)) v, fun σ o => gz σ o v⟩
set_option maxHeartbeats 800000 in
theorem sectionNine_lemma7 (fl : TargetLatticeFillsBound) {A : Type} [Fintype A] {C V : A → Type} [∀ x, Field (C x)] [∀ x, Algebra Ω (C x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[l] (V x)] [∀ x, FiniteDimensional ℚ_[l] (V x)] {M' : ∀ x, GaussModel b (C x)} {τ' : ∀ x, Au l → ConstantPreservingAut₃ Ω (C x)} {T' : ∀ x, PicardTorsionBasis l Ω (C x)}
    {ρ : ∀ x, Au l → End ℚ_[l] (V x)} {ν : A → ℕ} (f : ∀ x, ∃ (c : AbsoluteGenusZero.N.Lc (τ' x) (T' x) Λ (M' x)) (ι : _), HasRationalLatticeLogarithms Λ.E c.X ι (ρ x) (ν x)) (P : (∀ x, V x) ≃ₗ[ℚ_[l]] Fin j → W) (hP : ∀ σ v, P (fun x => ρ x σ (v x)) = (u σ).compLeft _ (P v)) (i' : Injective ι)
    (pr : ∀ z : Fin r → c.S.Z, (∀ i γ, Λ.P.θ (c.S.V.lg γ (z i)) = 0) → (HoldsOnOpenSubgroup₂ fun σ => c.S.V.g σ ∘ z - z ∈ (c.ι.compLeft _ ∘ₗ ι).range) → z ∈ (c.ι.compLeft _ ∘ₗ ι).range) :
    ∃ y : Fin (4 * ∑ x, ν x) → Fin r → c.lat, LinearIndependent ℚ_[l] fun q => ∑ i, (y q i).1 ∘ₗ .proj i ∘ₗ ι := by
  have key : ∀ (X X' Z : Type) [AddCommGroup X] [Module ℚ_[l] X] [AddCommGroup X'] [Module ℚ_[l] X'] [AddCommMonoid Z] [Module ℚ_[l] Z] (g : X' →ₗ[ℚ_[l]] Z) (e : X ≃ₗ[ℚ_[l]] X')
      (Q : Submodule ℚ_[l] Z → Prop), Q g.range → Q (g ∘ₗ e.toLinearMap).range :=
    fun X X' Z _ _ _ _ _ _ g e Q h => (congrArg Q (LinearMap.range_comp_of_range_eq_top g e.range)).mpr h
  refine Exists.elim (Classical.axiomOfChoice f) fun c' f' => Exists.elim (Classical.axiomOfChoice f') fun ι' f => ?_
  have ci : Injective c.ι := injective_of_coverInclusionCondition c.X T c.ι c.ok.2.1
  have pr' := key _ _ _ (c.ι.compLeft _ ∘ₗ ι) P (fun R => ∀ z : Fin r → c.S.Z, (∀ i γ, Λ.P.θ (c.S.V.lg γ (z i)) = 0) → (HoldsOnOpenSubgroup₂ fun σ => c.S.V.g σ ∘ z - z ∈ R) → z ∈ R) pr
  refine Exists.elim (fl l Ω κ b a ε k Λ F M τ c.r c.S c.X A C V M' τ' (fun x => (c' x).r) (fun x => (c' x).S) (fun x => (c' x).X) ι' ρ ν r ((c.ι.compLeft _ ∘ₗ ι) ∘ₗ P.toLinearMap)
    f c.ok.2.2.2 (fun v w o => P.injective (i' (funext fun i => ci (congrFun o i))))
    (fun v i => ⟨q6_L c.X T c.ι c.ok.2.1 (ι (P v) i), (sectionNine_lemma4 c is fu eq (P v) i).1, fun σ o => (congrArg (fun v => c.ι (ι v i)) (hP σ v)).trans ((sectionNine_lemma4 c is fu eq (P v) i).2 σ o)⟩) pr') fun y lf => ?_
  exact ⟨fun s i => ⟨_, comp_inclusion_mem_lattice c (y s i).2⟩, @sectionNine_lemma10 l _ (Fin j → W) Λ.E.toSv.Z c.U c.S.Z A _ _ _ Λ.E.toSv.md _ _ _ c.S.md V _ _ r _ P.toLinearMap ι c.ι (fun s i => (y s i).1) lf⟩
end ProPGrothendieck.ProPGrothendieckLemmas.L
