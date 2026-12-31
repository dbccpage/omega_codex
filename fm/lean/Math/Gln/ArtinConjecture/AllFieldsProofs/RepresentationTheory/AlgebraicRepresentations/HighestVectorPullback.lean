import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix Kronecker
open Matrix
namespace ArtinAllFieldsLemmas.HighestVectorPullback
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosQ AutomorphicCohomology.UnipotentRadicalStructureProof

theorem deg_pullbackAction_mulVec {c κ δ : Type} [Fintype c] [DecidableEq c] [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ] {a b : ℕ}
    (R : (c → GL (Fin (a + b)) ℂ) →* Matrix δ δ ℂ) (Pm : Matrix κ ((Fin a × Fin b) × c) ℂ)
    (Pn : Matrix ((Fin a × Fin b) × c) κ ℂ) (h : Pn * Pm = 1) (h' : Pm * Pn = 1)
    (z : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ)) (i : ℕ) (v : Finset κ × δ → ℂ) (hv : Deg i v) :
    Deg i (LeviExteriorRep R Pm Pn h h' z *ᵥ v) := by
  intro S r hS
  refine Finset.sum_eq_zero fun Tc _ => ?_
  obtain ⟨T, c⟩ := Tc
  by_cases hT : T.card = i
  · show UnitaryBaseChange.Lam _ S T * _ * v (T, c) = 0
    rw [UnitaryBaseChange.Lam_deg _ S T (by omega), zero_mul, zero_mul]
  · simp [hv T c hT]

theorem prod_emb (E : CharactersWithLocalConditions.Fld) [NumberField E] [NumberField.IsTotallyComplex E] (f : (E →+* ℂ) → ℂ) :
    ∏ τ, f τ = ∏ i : AutomorphicRepresentationsGL.CP E, f (AutomorphicRepresentationsGL.coE i) * f (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i)) := by
  let π : (E →+* ℂ) → AutomorphicRepresentationsGL.CP E := fun τ => ⟨NumberField.InfinitePlace.mk τ, NumberField.IsTotallyComplex.isComplex _⟩
  rw [← Fintype.prod_fiberwise π f]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hne : AutomorphicRepresentationsGL.coE i ≠ NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := fun e =>
    (NumberField.InfinitePlace.isComplex_iff.1 i.2) e.symm
  refine (Finset.prod_subtype _ ?_ f).symm.trans (Finset.prod_pair hne)
  intro τ
  simp only [Finset.mem_insert, Finset.mem_singleton, π, Subtype.ext_iff]
  constructor
  · rintro (rfl | rfl)
    · exact NumberField.InfinitePlace.mk_embedding i.1
    · rw [NumberField.InfinitePlace.mk_conjugate_eq]; exact NumberField.InfinitePlace.mk_embedding i.1
  · intro e
    rcases NumberField.InfinitePlace.embedding_mk_eq τ with h | h
    · left; rw [← h, e]; rfl
    · right
      rw [AutomorphicRepresentationsGL.coE, ← e, h]
      exact (star_star τ).symm

theorem exists_tensorRep_highestWeightVector {E : CharactersWithLocalConditions.Fld} [NumberField E] [NumberField.IsTotallyComplex E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) :
    ∃ v : l.δ → ℂ, v ≠ 0 ∧ ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, (∀ τ, (x τ).val.BlockTriangular id) →
      lR l x *ᵥ v = (∏ τ, ∏ k, (x τ).val k k ^ l.a τ k) • v := by
  choose v v0 hv using fun i => (l.hw i).2.2
  choose v' v0' hv' using fun i => (l.hw' i).2.2
  refine ⟨fun p => ∏ i, v i (p i).1 * v' i (p i).2, ?_, fun x hx => ?_⟩
  · choose j hj using fun i => Function.ne_iff.1 (v0 i)
    choose j' hj' using fun i => Function.ne_iff.1 (v0' i)
    exact Function.ne_iff.2 ⟨fun i => (j i, j' i),
      Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (hj i) (hj' i)⟩
  · funext p
    show ∑ q : l.δ, (∏ i, l.ξ i (x (AutomorphicRepresentationsGL.coE i)) (p i).1 (q i).1 *
      l.ξ' i (x (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (p i).2 (q i).2) *
        (∏ i, v i (q i).1 * v' i (q i).2) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (q : Fin (l.d i) × Fin (l.d' i)) => l.ξ i (x (AutomorphicRepresentationsGL.coE i)) (p i).1 q.1 *
      l.ξ' i (x (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (p i).2 q.2 * (v i q.1 * v' i q.2))]
    rw [prod_emb E, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e1 := congrFun (hv i (x (AutomorphicRepresentationsGL.coE i)) (hx _)) (p i).1
    have e2 := congrFun (hv' i (x (NumberField.ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i))) (hx _)) (p i).2
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [mul_mul_mul_comm, ← e1, ← e2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Finset.sum_congr rfl fun q _ => by ring

theorem lR_ent {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (l : ArtinGalois.RCt.WeightWithModels E N) (γ : ArithmeticGroupCohomology.GLq E N) :
    Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      lR l fun τ => Matrix.GeneralLinearGroup.map τ γ := rfl

theorem kron_vec {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) (w : n → ℂ)
    (α β : ℂ) (hu : A *ᵥ u = α • u) (hw : B *ᵥ w = β • w) :
    (Matrix.kroneckerMap (· * ·) A B) *ᵥ (fun p => u p.1 * w p.2) = (α * β) • fun p => u p.1 * w p.2 := by
  funext p
  have e1 := congrFun hu p.1
  have e2 := congrFun hw p.2
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply] at e1 e2 ⊢
  rw [mul_mul_mul_comm, ← e1, ← e2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun q _ => by ring

theorem pull {G m m' : Type} [Monoid G] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (ρ₁ : G →* Matrix m m ℂ) (ρ₂ : G →* Matrix m' m' ℂ) (f : Matrix m' m ℂ) (X : Submodule ℂ (m → ℂ))
    (hX : ∀ g, ∀ v ∈ X, ρ₁ g *ᵥ v ∈ X) (hf : ∀ g, ∀ v ∈ X, f *ᵥ (ρ₁ g *ᵥ v) = ρ₂ g *ᵥ (f *ᵥ v))
    (hs : ∀ w, ∃ v ∈ X, f *ᵥ v = w)
    (hcr : ∀ B : Submodule ℂ (m → ℂ), B ≤ X → (∀ z, ∀ v ∈ B, ρ₁ z *ᵥ v ∈ B) →
      ∃ C : Submodule ℂ (m → ℂ), C ≤ X ∧ (∀ z, ∀ v ∈ C, ρ₁ z *ᵥ v ∈ C) ∧ B ⊓ C = ⊥ ∧ B ⊔ C = X)
    (h : m' → ℂ) : ∃ ψ ∈ X, f *ᵥ ψ = h ∧ ∀ g (χ : ℂ), ρ₂ g *ᵥ h = χ • h → ρ₁ g *ᵥ ψ = χ • ψ := by
  obtain ⟨C, hCX, hCi, hI, hS⟩ := hcr (X ⊓ LinearMap.ker (Matrix.mulVecLin f)) inf_le_left (fun g v hv => by
    refine Submodule.mem_inf.2 ⟨hX g v (Submodule.mem_inf.1 hv).1, ?_⟩
    have h0 : f *ᵥ v = 0 := (Submodule.mem_inf.1 hv).2
    show f *ᵥ (ρ₁ g *ᵥ v) = 0
    rw [hf g v (Submodule.mem_inf.1 hv).1, h0, Matrix.mulVec_zero])
  obtain ⟨v, hv, hvw⟩ := hs h
  rw [← hS] at hv
  obtain ⟨u, hu, ψ, hψ, rfl⟩ := Submodule.mem_sup.1 hv
  have hu0 : f *ᵥ u = 0 := (Submodule.mem_inf.1 hu).2
  rw [Matrix.mulVec_add, hu0, zero_add] at hvw
  refine ⟨ψ, hCX hψ, hvw, fun g χ hg => ?_⟩
  have hd : ρ₁ g *ᵥ ψ - χ • ψ ∈ C := C.sub_mem (hCi g ψ hψ) (C.smul_mem χ hψ)
  have hk : ρ₁ g *ᵥ ψ - χ • ψ ∈ LinearMap.ker (Matrix.mulVecLin f) := by
    show f *ᵥ (ρ₁ g *ᵥ ψ - χ • ψ) = 0
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hf g ψ (hCX hψ), hvw, hg, sub_self]
  have h0 : ρ₁ g *ᵥ ψ - χ • ψ ∈ (⊥ : Submodule ℂ (m → ℂ)) := by
    rw [← hI]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hCX hd, hk⟩, hd⟩
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 h0)

end ArtinAllFieldsLemmas.HighestVectorPullback

open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosG ArtinAllFieldsProofs.P3_11.KosC ArtinAllFieldsProofs.P3_11.KosQ ArtinAllFieldsLemmas.HighestVectorPullback in
theorem ArtinAllFieldsProofs.P3_11.highestWeightCocycleExists_holds : ArtinAllFieldsProofs.P3_11.HighestWeightCocycleExists := by
  unfold ArtinAllFieldsProofs.P3_11.HighestWeightCocycleExists
  intro hTr hCR hRP hLP hComm hDC E _ _ a b l i δ'' _ _ W'' z hsur hker hint l₁ l₂ P P' hPP hP
  let X : Submodule ℂ (Finset (Fin (rE E * (a * b))) × l.δ → ℂ) :=
    { carrier := {v | Deg i v ∧ koszulOperatorMatrix (KoszulModelOperators l) *ᵥ v = 0}
      add_mem' := fun {u v} hu hv => ⟨fun S r hS => by simp [hu.1 S r hS, hv.1 S r hS], by
        rw [Matrix.mulVec_add, hu.2, hv.2, add_zero]⟩
      zero_mem' := ⟨fun _ _ _ => rfl, Matrix.mulVec_zero _⟩
      smul_mem' := fun c v hv => ⟨fun S r hS => by simp [hv.1 S r hS], by
        rw [Matrix.mulVec_smul, hv.2, smul_zero]⟩ }
  have hX : ∀ g, ∀ v ∈ X, RcM l g *ᵥ v ∈ X := fun g v hv => ⟨deg_pullbackAction_mulVec _ _ _ _ _ g i v hv.1, by
    rw [Matrix.mulVec_mulVec, ← hComm hDC E a b l g, ← Matrix.mulVec_mulVec, hv.2, Matrix.mulVec_zero]⟩
  let f : Matrix (l₁.δ × l₂.δ) (Finset (Fin (rE E * (a * b))) × l.δ) ℂ :=
    LinearMap.toMatrix' ((Matrix.mulVecLin P).comp z)
  have hfv : ∀ v, f *ᵥ v = P *ᵥ z v := fun v => LinearMap.toMatrix'_mulVec _ v
  have hq : ∀ g, ∀ v ∈ X, f *ᵥ (RcM l (tP g) *ᵥ v) = lR2 l₁ l₂ (tP g) *ᵥ (f *ᵥ v) := fun g v hv => by
    rw [hfv, hfv, hint g v hv.1 hv.2, Matrix.mulVec_mulVec, hP g, ← Matrix.mulVec_mulVec, lR_ent, lR_ent]
    rfl
  have hall := hTr E a b _ _ (RcM l) (lR2 l₁ l₂) (hRP E a b l) (hLP E a b l₁ l₂) f X hq
  obtain ⟨u₁, h1, e1⟩ := exists_tensorRep_highestWeightVector l₁
  obtain ⟨u₂, h2, e2⟩ := exists_tensorRep_highestWeightVector l₂
  obtain ⟨ψ, hψ, hfψ, heig⟩ := pull (RcM l) (lR2 l₁ l₂) f X hX hall
    (fun w => by
      obtain ⟨v, d, c, e⟩ := hsur (P' *ᵥ w)
      exact ⟨v, ⟨d, c⟩, by rw [hfv, e, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]⟩)
    (fun B hB hBi => hCR (E →+* ℂ) a b _ (RcM l) (hRP E a b l) X B hB hX hBi)
    (fun p => u₁ p.1 * u₂ p.2)
  refine ⟨ψ, hψ.1, hψ.2, fun u hu => ?_, fun g hg => heig g _ ?_⟩
  · rw [hfv, (hker ψ hψ.1 hψ.2).2 ⟨u, hu⟩, Matrix.mulVec_zero] at hfψ
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h1
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h2
    exact mul_ne_zero hp hq (congrFun hfψ (p, q)).symm
  · rw [chB, Finset.prod_mul_distrib]
    exact kron_vec _ _ u₁ u₂ _ _ (e1 g.1 fun τ => (hg τ).1) (e2 g.2 fun τ => (hg τ).2)
