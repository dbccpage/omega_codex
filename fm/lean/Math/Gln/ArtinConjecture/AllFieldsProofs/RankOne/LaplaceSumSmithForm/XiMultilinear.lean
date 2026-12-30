import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.LaplaceSumSmithForm
open ArtinAllFieldsProofs.RankOneLaplace ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An

section App
variable {R G ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem app_eq_of_subset (Δ : (ι → G) → R) (c : ι → G →₀ R) (S : ι → Finset G) (hS : ∀ i, (c i).support ⊆ S i) :
    C.Gal.app Δ c = ∑ g ∈ Fintype.piFinset S, (∏ i, c i (g i)) * Δ g := by
  unfold C.Gal.app
  apply Finset.sum_subset (Fintype.piFinset_subset _ _ hS)
  intro g _ hg
  rw [Fintype.mem_piFinset] at hg
  push_neg at hg
  obtain ⟨i, hi⟩ := hg
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi), zero_mul]

theorem prod_update_apply (c : ι → G →₀ R) (k : ι) (w : G →₀ R) (g : ι → G) :
    ∏ i, Function.update c k w i (g i) = w (g k) * ∏ i ∈ Finset.univ \ {k}, c i (g i) := by
  rw [← Finset.prod_update_of_mem (Finset.mem_univ k) (fun i => c i (g i)) (w (g k))]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = k
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem app_update_add (Δ : (ι → G) → R) (c : ι → G →₀ R) (k : ι) (x y : G →₀ R) :
    C.Gal.app Δ (Function.update c k (x + y)) =
      C.Gal.app Δ (Function.update c k x) + C.Gal.app Δ (Function.update c k y) := by
  let S : ι → Finset G := fun i => (c i).support ∪ (x.support ∪ y.support)
  have hS : ∀ w : G →₀ R, w.support ⊆ x.support ∪ y.support → ∀ i, (Function.update c k w i).support ⊆ S i := by
    intro w hw i
    by_cases h : i = k
    · subst h; rw [Function.update_self]; exact hw.trans Finset.subset_union_right
    · rw [Function.update_of_ne h]; exact Finset.subset_union_left
  rw [app_eq_of_subset Δ _ S (hS _ Finsupp.support_add), app_eq_of_subset Δ _ S (hS _ Finset.subset_union_left),
    app_eq_of_subset Δ _ S (hS _ Finset.subset_union_right), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [prod_update_apply, prod_update_apply, prod_update_apply, Finsupp.add_apply]
  ring

theorem app_update_smul (Δ : (ι → G) → R) (c : ι → G →₀ R) (k : ι) (s : R) (x : G →₀ R) :
    C.Gal.app Δ (Function.update c k (s • x)) = s * C.Gal.app Δ (Function.update c k x) := by
  let S : ι → Finset G := fun i => (c i).support ∪ x.support
  have hS : ∀ w : G →₀ R, w.support ⊆ x.support → ∀ i, (Function.update c k w i).support ⊆ S i := by
    intro w hw i
    by_cases h : i = k
    · subst h; rw [Function.update_self]; exact hw.trans Finset.subset_union_right
    · rw [Function.update_of_ne h]; exact Finset.subset_union_left
  rw [app_eq_of_subset Δ _ S (hS _ Finsupp.support_smul), app_eq_of_subset Δ _ S (hS _ subset_rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [prod_update_apply, prod_update_apply, Finsupp.smul_apply, smul_eq_mul]
  ring

end App

theorem push_add {G H ι A : Type} [CommRing A] (φ : G → H) (y z : Form G ι A) :
    Form.push φ (y + z) = Form.push φ y + Form.push φ z := Finsupp.mapDomain_add

theorem push_smul {G H ι A : Type} [CommRing A] (φ : G → H) (s : A) (y : Form G ι A) :
    Form.push φ (s • y) = s • Form.push φ y := Finsupp.mapDomain_smul _ _

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev}

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem glue_update {A : Type} [CommRing A] (base : Conds B F Unit A)
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) (i : Half u × Unit) (z : Form u.K.fixingSubgroup Unit A) :
    Conds.glue (Function.update base u (Function.update c i z)) =
      Function.update (Conds.glue (Function.update base u c)) ⟨u, i⟩ (Form.push (B.loc F.K u.emb) z) := by
  funext ⟨v, k⟩
  by_cases hv : v = u
  · subst hv
    by_cases hk : k = i
    · subst hk; simp [Conds.glue]
    · rw [Function.update_of_ne (by simp [hk])]; simp [Conds.glue, hk]
  · rw [Function.update_of_ne (fun e => hv (congrArg Sigma.fst e))]
    simp [Conds.glue, hv]

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem xi_update_add (t : Bool) (j : CompletedUnramifiedIntegers p u.K →+* R) {A : Type} [CommRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T)
    (φ : Iwasawa (𝕆 R) 𝒯.G →+* A) (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) (i : Half u × Unit)
    (y z : Form u.K.fixingSubgroup Unit A) :
    r.xi t j x φ (Function.update c i (y + z)) = r.xi t j x φ (Function.update c i y) + r.xi t j x φ (Function.update c i z) := by
  simp only [Retr.xi, MC.xi]
  rw [glue_update, glue_update, glue_update, push_add]
  exact app_update_add _ _ _ _ _

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem xi_update_smul (t : Bool) (j : CompletedUnramifiedIntegers p u.K →+* R) {A : Type} [CommRing A] (x : MatRep F.G Unit R) (r : Retr 𝒯 X T)
    (φ : Iwasawa (𝕆 R) 𝒯.G →+* A) (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) (i : Half u × Unit)
    (s : A) (y : Form u.K.fixingSubgroup Unit A) :
    r.xi t j x φ (Function.update c i (s • y)) = s * r.xi t j x φ (Function.update c i y) := by
  simp only [Retr.xi, MC.xi]
  rw [glue_update, glue_update, push_smul]
  exact app_update_smul _ _ _ _ _

theorem xi_eq_zero_of_eq (t : Bool) (j : CompletedUnramifiedIntegers p u.K →+* R) {A : Type} [CommRing A] [IsLocalRing A] (x : MatRep F.G Unit R)
    (r : Retr 𝒯 X T) (sm : Small T x) (φ : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (reg : Regular (atU φ) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g))
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) {a b : Half u × Unit} (hab : a ≠ b) (h : c a = c b) :
    r.xi t j x φ c = 0 := by
  let τ : Half u × Unit → Half u × Unit := fun k => if k = b then a else k
  have hc : (fun k => c (τ k)) = c := by
    funext k
    by_cases hk : k = b
    · simp only [τ, hk, if_true, h]
    · simp only [τ, hk, if_false]
  let Mt : Matrix (Half u × Unit) (Half u × Unit) A := Matrix.of fun i k => if k = τ i then 1 else 0
  have key := Retr.xi_change (t := t) (j := j) (x := x) (f := φ) (c := c) r sm reg (c' := fun k => c (τ k)) Mt
    (fun i => by simp [Mt, ite_smul, Finset.sum_ite_eq'])
  rw [hc] at key
  have hM : Mt.det = 0 := Matrix.det_zero_of_row_eq hab (by funext k; simp [Mt, τ])
  rw [hM, zero_mul] at key
  exact key

def xiAlt (t : Bool) (j : CompletedUnramifiedIntegers p u.K →+* R) {A : Type} [CommRing A] [IsLocalRing A] (x : MatRep F.G Unit R)
    (r : Retr 𝒯 X T) (sm : Small T x) (φ : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (reg : Regular (atU φ) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g)) :
    Form u.K.fixingSubgroup Unit A [⋀^(Half u × Unit)]→ₗ[A] A where
  toFun c := r.xi t j x φ c
  map_update_add' := by
    intro _ c i y z
    convert xi_update_add t j x r φ c i y z
  map_update_smul' := by
    intro _ c i s y
    rw [smul_eq_mul]
    convert xi_update_smul t j x r φ c i s y
  map_eq_zero_of_eq' := fun c a b h hab => xi_eq_zero_of_eq t j x r sm φ reg c hab h

theorem xiAlt_apply (t : Bool) (j : CompletedUnramifiedIntegers p u.K →+* R) {A : Type} [CommRing A] [IsLocalRing A] (x : MatRep F.G Unit R)
    (r : Retr 𝒯 X T) (sm : Small T x) (φ : Iwasawa (𝕆 R) 𝒯.G →+* A)
    (reg : Regular (atU φ) (locTw 𝒯.π (cpt x u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g))
    (c : Half u × Unit → Form u.K.fixingSubgroup Unit A) :
    xiAlt t j x r sm φ reg c = r.xi t j x φ c := rfl

omit [Fact (7 ≤ p)] [B.Over F.G] in
theorem hu_pos [HasQuad u.K] : 0 < hu u := by
  have h2 := CohomologyPosition.BoundarySplittingRank.two_card u.K true
  have hpos : 0 < Module.finrank ℚ_[p] u.K := Module.finrank_pos
  unfold hu
  omega

end ArtinAllFieldsProofs.LaplaceSumSmithForm
