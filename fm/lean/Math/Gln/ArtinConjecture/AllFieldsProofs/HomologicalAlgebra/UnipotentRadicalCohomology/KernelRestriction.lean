import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ProductAnnihilationStatements
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFieldsLemmas.ProjectionKernelRestriction
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology AutomorphicCohomology.ProductGroupAnnihilation

variable {T T' 𝒢 𝒢' Γ Γ' δ δ' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
  [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

def kerIso : Γ' ≃* (MonoidHom.fst Γ Γ').ker where
  toFun g := ⟨((1 : Γ), g), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (Eq.symm x.2) rfl)
  map_mul' g g' := Subtype.ext (Prod.ext (one_mul (1 : Γ)).symm rfl)

def row (i : δ) : (δ × δ' → ℂ) →ₗ[ℂ] (δ' → ℂ) where
  toFun v j := v (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row_rep (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ)
    (hW : ∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2)) (g : Γ') (i : δ) (v : δ × δ' → ℂ) :
    row i (matRep W₁₂ ((1 : Γ), g) v) = matRep W₂ g (row i v) := by
  funext j
  show Matrix.mulVec (W₁₂ ((1 : Γ), g)) v (i, j) = Matrix.mulVec (W₂ g) (fun j' => v (i, j')) j
  simp [hW, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]

theorem row_transl (i : δ) (t : MonoidAlgebra ℂ 𝒢') (f : 𝒢' → δ × δ' → ℂ) (g : 𝒢') :
    row i (transl (δ × δ' → ℂ) t f g) = transl (δ' → ℂ) t (fun y => row i (f y)) g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

variable {K : Subgroup 𝒢} {K' : Subgroup 𝒢'} {b : (Level.triv ℂ (K.prod K')).Act T'}
  {a' : (Level.triv ℂ K').Act T}

theorem inr_comm (x : 𝒢 ⧸ K) (h : 𝒢') :
    MonoidHom.inr 𝒢 𝒢' h * (x.out, (1 : 𝒢')) = (x.out, (1 : 𝒢')) * MonoidHom.inr 𝒢 𝒢' h := by
  simp

def rowCut (p : (𝒢 ⧸ K) × δ) : Fn b (δ × δ' → ℂ) →+ Fn a' (δ' → ℂ) :=
  AddMonoidHom.mk' (fun f => ⟨fun g => row p.2 (f.val (MonoidHom.inr 𝒢 𝒢' g * (p.1.out, (1 : 𝒢')))),
    triv_mem.2 fun k hk g => congrArg (row p.2) (by
      rw [map_mul, mul_assoc, inr_comm, ← mul_assoc]
      exact triv_mem.1 f.2 _ ⟨K.one_mem, hk⟩ _)⟩) (fun f f' => rfl)

theorem rowCut_bij : Function.Bijective fun (f : Fn b (δ × δ' → ℂ)) (p : (𝒢 ⧸ K) × δ) => rowCut (a' := a') p f := by
  constructor
  · intro f f' h
    have hv : ∀ (x : 𝒢 ⧸ K) (g : 𝒢'), f.val (MonoidHom.inr 𝒢 𝒢' g * (x.out, (1 : 𝒢'))) =
        f'.val (MonoidHom.inr 𝒢 𝒢' g * (x.out, (1 : 𝒢'))) := fun x g => funext fun ij =>
      congrFun (congrArg (fun u : Fn a' (δ' → ℂ) => u.val g) (congrFun h (x, ij.1))) ij.2
    obtain ⟨u, -, hu⟩ := glue_inr K K' (fun x g => f.val (MonoidHom.inr 𝒢 𝒢' g * (x.out, (1 : 𝒢'))))
      fun x => triv_mem.2 fun k hk g => by
        rw [map_mul, mul_assoc, inr_comm, ← mul_assoc]
        exact triv_mem.1 f.2 _ ⟨K.one_mem, hk⟩ _
    have h1 := hu f.val ⟨f.2, fun _ _ => rfl⟩
    have h2 := hu f'.val ⟨f'.2, fun i g => (hv i g).symm⟩
    exact Subtype.ext (h1.trans h2.symm)
  · intro F
    obtain ⟨u, ⟨hu, hu'⟩, -⟩ := glue_inr K K' (fun x g (ij : δ × δ') => (F (x, ij.1)).val g ij.2)
      fun x => triv_mem.2 fun k hk g => funext fun ij => congrFun (triv_mem.1 (F (x, ij.1)).2 k hk g) ij.2
    exact ⟨⟨u, hu⟩, funext fun p => Subtype.ext (funext fun g => funext fun j =>
      congrFun (hu' p.1 g) (p.2, j))⟩

theorem rowCut_smul (f : T') (t : T)
    (hf : b.op f - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t) ∈ (Level.triv ℂ (K.prod K')).ideal)
    (p : (𝒢 ⧸ K) × δ) (F : Fn b (δ × δ' → ℂ)) :
    rowCut (a' := a') p (f • F) = t • rowCut (a' := a') p F := by
  refine Subtype.ext (funext fun g => ?_)
  show row p.2 (transl _ (b.op f) F.val (MonoidHom.inr 𝒢 𝒢' g * (p.1.out, (1 : 𝒢')))) =
    transl _ (a'.op t) (fun y => row p.2 (F.val (MonoidHom.inr 𝒢 𝒢' y * (p.1.out, (1 : 𝒢'))))) g
  have h1 : transl (δ × δ' → ℂ) (b.op f) F.val =
      transl (δ × δ' → ℂ) (MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t)) F.val :=
    Level.Act.congr _ hf F.2
  rw [h1, AutomorphicCohomology.ProductGroupAnnihilation.transl_map (p.1.out, (1 : 𝒢')) (inr_comm p.1), row_transl]

theorem smul_groupCohomology_res_ker_fst_eq_zero (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ) (W₂ : Γ' →* Matrix δ' δ' ℂ)
    (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ) (q : ℕ) (f : T') (t : T)
    (hW : ∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2))
    (hf : b.op f - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢 𝒢') (a'.op t) ∈ (Level.triv ℂ (K.prod K')).ideal)
    (hk : ∀ x : AutomorphicCohomology.coefficientCohomology a' (AutomorphicCohomology.matRep W₂) ι' q, t • x = 0)
    (x : groupCohomology (Rep.res (MonoidHom.fst Γ Γ').ker.subtype
      (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι'))) q) : f • x = 0 := by
  refine AutomorphicCohomology.CocycleAdditiveEquivalence.kill_family (Rep.res (MonoidHom.fst Γ Γ').ker.subtype
    (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι'))) (AutomorphicCohomology.coefficientModule a' (AutomorphicCohomology.matRep W₂) ι') kerIso
    (fun p : (𝒢 ⧸ K) × δ => rowCut (b := b) (a' := a') p) ?_ rowCut_bij t f ?_ q hk x
  · intro p g (F : Fn b (δ × δ' → ℂ))
    refine Subtype.ext (funext fun y => ?_)
    show row p.2 (matRep W₁₂ ((1 : Γ), g)
        (F.val (((ι.prodMap ι') ((1 : Γ), g))⁻¹ * (MonoidHom.inr 𝒢 𝒢' y * (p.1.out, (1 : 𝒢')))))) =
      matRep W₂ g (row p.2 (F.val (MonoidHom.inr 𝒢 𝒢' ((ι' g)⁻¹ * y) * (p.1.out, (1 : 𝒢')))))
    rw [row_rep W₁ W₂ W₁₂ hW]
    simp
  · exact fun p F => rowCut_smul f t hf p F

end ArtinAllFieldsLemmas.ProjectionKernelRestriction

namespace ArtinAllFieldsProofs.P3_11

theorem nKillR_holds : ArtinAllFieldsProofs.P3_11.NKillR := by
  unfold ArtinAllFieldsProofs.P3_11.NKillR
  intro T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a' q f t hW hf hk x
  exact ArtinAllFieldsLemmas.ProjectionKernelRestriction.smul_groupCohomology_res_ker_fst_eq_zero ι ι' W₁ W₂ W₁₂ q f t hW hf hk x

end ArtinAllFieldsProofs.P3_11
