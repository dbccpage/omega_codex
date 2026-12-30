import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.OuterProductStatements
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.QuotientRetract
open ArithmeticGroupCohomology

variable {S 𝒢 T : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] {N M : Type} [AddCommGroup N] [Module S N]
  [AddCommGroup M] [Module S M] {L : ArithmeticGroupCohomology.Level S 𝒢}

theorem transl_comp (u : N →ₗ[S] M) (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl M t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl N t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

def push (a : L.Act T) (u : N →ₗ[S] M) : ↥(L.sub N) →+ ArithmeticGroupCohomology.Fn a M where
  toFun F := ⟨fun g => u (F.1 g), fun k g => by
    show u (F.1 (g * k)) = _ • u (F.1 g)
    rw [F.2 k g, map_smul]⟩
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun _ => map_zero u
  map_add' F F' := ArithmeticGroupCohomology.Fn.ext fun g => map_add u (F.1 g) (F'.1 g)

def join {J : Type} (a : L.Act T) (P : (J → M) →ₗ[S] N) : (J → ArithmeticGroupCohomology.Fn a M) →+ ↥(L.sub N) where
  toFun y := ⟨fun g => P (fun j => ArithmeticGroupCohomology.Fn.val (a := a) (y j) g), fun k g => by
    show P (fun j => ArithmeticGroupCohomology.Fn.val (a := a) (y j) (g * k)) = _ • P (fun j => ArithmeticGroupCohomology.Fn.val (a := a) (y j) g)
    rw [← map_smul]
    exact congrArg P (funext fun j => (y j).2 k g)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero P)
  map_add' y y' := Subtype.ext (funext fun g =>
    map_add P (fun j => ArithmeticGroupCohomology.Fn.val (a := a) (y j) g) (fun j => ArithmeticGroupCohomology.Fn.val (y' j) g))

end ArtinAllFieldsLemmas.QuotientRetract

open ArithmeticGroupCohomology in
open ArtinAllFieldsLemmas.QuotientRetract in
set_option maxHeartbeats 800000 in
theorem ArtinAllFieldsProofs.P3_11.cutQuoRet_holds : ArtinAllFieldsProofs.P3_11.CutQuoRet := by
  unfold ArtinAllFieldsProofs.P3_11.CutQuoRet ArtinAllFieldsProofs.P3_11.OuterProductCohomologyModel ArtinAllFieldsProofs.P3_11.QuoRet
  intro hX T T' 𝒢 𝒢' Γ Γ' δ δ' _ _ _ _ _ _ _ _ _ _ _ _ K K' ι ι' W₁ W₂ W₁₂ b a q hW
  obtain ⟨U, _, _, Φ, hγ, hop⟩ := hX T T' 𝒢 𝒢' Γ Γ' δ δ' K K' ι ι' W₁ W₂ W₁₂ b a q hW
  let J : Type := ↑(Module.Basis.ofVectorSpaceIndex ℂ U)
  let B : Module.Basis J ℂ U := Module.Basis.ofVectorSpace ℂ U
  let e : U →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j => B.coord j
  obtain ⟨p, hp⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (fun x y h => B.ext_elem fun j => congrFun h j))
  have hpe : ∀ u, p (e u) = u := fun u => LinearMap.congr_fun hp u
  let u : J → ((δ → U) →ₗ[ℂ] (δ → ℂ)) := fun j => (LinearMap.proj j ∘ₗ e).compLeft δ
  let P : (J → δ → ℂ) →ₗ[ℂ] (δ → U) := LinearMap.pi fun r => p ∘ₗ (LinearMap.proj r).compLeft J
  have hu : ∀ j v r, u j v r = e (v r) j := fun j v r => rfl
  have hP : ∀ y r, P y r = p (fun j => y j r) := fun y r => rfl
  refine ⟨J, (AddMonoidHom.pi fun j => push a (u j)).comp Φ.toAddMonoidHom,
    Φ.symm.toAddMonoidHom.comp (join a P), ?_, ?_, ?_, ?_⟩
  · intro x
    refine Φ.symm_apply_eq.2 (Subtype.ext (funext fun g => funext fun r => ?_))
    exact hpe _
  · intro γ x
    funext j; refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => funext fun r => ?_
    show e ((Φ _).1 g r) j = (W₁ γ).mulVec (fun c => e ((Φ x).1 ((ι γ)⁻¹ * g) c) j) r
    rw [hγ γ x g r]
    simp [Matrix.mulVec, dotProduct]
  · intro γ y
    apply Φ.injective
    refine Subtype.ext (funext fun g => funext fun r => ?_)
    rw [hγ γ _ g r]
    simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, AddEquiv.apply_symm_apply]
    show p (fun j => (W₁ γ).mulVec (ArithmeticGroupCohomology.Fn.val (a := a) (y j) ((ι γ)⁻¹ * g)) r)
      = ∑ c, W₁ γ r c • p (fun j => ArithmeticGroupCohomology.Fn.val (a := a) (y j) ((ι γ)⁻¹ * g) c)
    simp_rw [← map_smul, ← map_sum]
    refine congrArg p (funext fun j => ?_)
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  · intro f t hft x
    funext j; refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    show u j ((Φ (f • x)).1 g)
      = ArithmeticGroupCohomology.transl (δ → ℂ) (a.op t) (fun y => u j ((Φ x).1 y)) g
    rw [hop f t hft x]
    exact (transl_comp (u j) (a.op t) (Φ x).1 g).symm
