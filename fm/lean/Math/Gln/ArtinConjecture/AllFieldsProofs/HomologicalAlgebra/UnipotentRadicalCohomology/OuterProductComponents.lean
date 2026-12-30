import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.OuterProductStatements
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.CocycleFamilies
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory groupCohomology
noncomputable section
namespace ArtinAllFieldsLemmas.CocycleFamilies
open ArithmeticGroupCohomology (Level Fn transl)
open AutomorphicCohomology AutomorphicCohomology.ProductGroupAnnihilation AutomorphicCohomology.CocycleAdditiveEquivalence

variable {T T' 𝒢 𝒢' Γ Γ' δ δ' : Type} [CommRing T] [Algebra ℂ T] [CommRing T'] [Algebra ℂ T'] [Group 𝒢] [Group 𝒢']
  [Group Γ] [Group Γ'] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

def kerIso : Γ' ≃* (MonoidHom.fst Γ Γ').ker where
  toFun g := ⟨((1 : Γ), g), rfl⟩
  invFun x := x.1.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext (Eq.symm x.2) rfl)
  map_mul' g g' := Subtype.ext (Prod.ext (one_mul (1 : Γ)).symm rfl)

theorem conj_kerIso (γ : Γ) (g : Γ') :
    MulAut.conjNormal (MonoidHom.inl Γ Γ' γ)⁻¹ (kerIso (Γ := Γ) g) = kerIso g := by
  refine Subtype.ext ?_
  simp [kerIso]

def secondFactorCoeffRep (K' : Subgroup 𝒢') (ι' : Γ' →* 𝒢') (W₂ : Γ' →* Matrix δ' δ' ℂ) :
    Representation ℂ Γ' ↥((Level.triv ℂ K').sub (δ' → ℂ)) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => matRep W₂ γ (f.1 ((ι' γ)⁻¹ * g)), triv_mem.2 fun k hk g => by
        rw [← mul_assoc, triv_mem.1 f.2 k hk]⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun _ => map_smul _ c _) }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show matRep W₂ 1 (f.1 _) = f.1 g
    simp)
  map_mul' x y := LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show matRep W₂ (x * y) (f.1 _) = matRep W₂ x (matRep W₂ y (f.1 _))
    simp [mul_assoc])

abbrev repY (K' : Subgroup 𝒢') (ι' : Γ' →* 𝒢') (W₂ : Γ' →* Matrix δ' δ' ℂ) : Rep ℂ Γ' :=
  Rep.of (secondFactorCoeffRep K' ι' W₂)

variable (K : Subgroup 𝒢) (K' : Subgroup 𝒢') (ι : Γ →* 𝒢) (ι' : Γ' →* 𝒢') (W₁ : Γ →* Matrix δ δ ℂ)
  (W₂ : Γ' →* Matrix δ' δ' ℂ) (W₁₂ : Γ × Γ' →* Matrix (δ × δ') (δ × δ') ℂ)
  (hW : ∀ g, W₁₂ g = Matrix.kroneckerMap (· * ·) (W₁ g.1) (W₂ g.2))
  (b : (Level.triv ℂ (K.prod K')).Act T') (q : ℕ)

abbrev kerFstRestrictionRep : Rep T' (MonoidHom.fst Γ Γ').ker :=
  Rep.res (MonoidHom.fst Γ Γ').ker.subtype (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι'))

def proj (g : 𝒢) (r : δ) : (kerFstRestrictionRep K K' ι ι' W₁₂ b).V →+ (repY K' ι' W₂).V :=
  AddMonoidHom.mk' (fun (f : Fn b (δ × δ' → ℂ)) => ⟨fun g' s => f.val (g, g') (r, s), triv_mem.2 fun k hk g' =>
    funext fun s => congrFun (show f.val (g, g' * k) = f.val (g, g') by
      have h := triv_mem.1 f.2 ((1 : 𝒢), k) ⟨K.one_mem, hk⟩ (g, g')
      rw [Prod.mk_mul_mk, mul_one] at h
      exact h) (r, s)⟩) (fun _ _ => rfl)

theorem proj_val (g : 𝒢) (r : δ) (f : Fn b (δ × δ' → ℂ)) (g' : 𝒢') (s : δ') :
    ((proj K K' ι ι' W₂ W₁₂ b g r f).1 g' s) = f.val (g, g') (r, s) := rfl

theorem proj_right (g : 𝒢) (k : 𝒢) (hk : k ∈ K) (r : δ) :
    proj K K' ι ι' W₂ W₁₂ b (g * k) r = proj K K' ι ι' W₂ W₁₂ b g r := by
  refine AddMonoidHom.ext fun (f : Fn b (δ × δ' → ℂ)) => Subtype.ext (funext fun g' => funext fun s => ?_)
  show f.val (g * k, g') (r, s) = f.val (g, g') (r, s)
  have h := triv_mem.1 f.2 (k, (1 : 𝒢')) ⟨hk, K'.one_mem⟩ (g, g')
  rw [Prod.mk_mul_mk, mul_one] at h
  exact congrFun h (r, s)

include hW in
theorem proj_rho (g : 𝒢) (r : δ) (γ' : Γ') (x : (kerFstRestrictionRep K K' ι ι' W₁₂ b).V) :
    proj K K' ι ι' W₂ W₁₂ b g r ((kerFstRestrictionRep K K' ι ι' W₁₂ b).ρ ((kerIso (Γ := Γ)).toMonoidHom γ') x) =
      (repY K' ι' W₂).ρ γ' (proj K K' ι ι' W₂ W₁₂ b g r x) := by
  refine Subtype.ext (funext fun g' => funext fun s => ?_)
  show Matrix.mulVec (W₁₂ ((1 : Γ), γ')) (Fn.val (a := b) (N := δ × δ' → ℂ) x
      (((ι.prodMap ι') ((1 : Γ), γ'))⁻¹ * (g, g'))) (r, s) =
    Matrix.mulVec (W₂ γ') (fun s' => Fn.val (a := b) (N := δ × δ' → ℂ) x (g, (ι' γ')⁻¹ * g') (r, s')) s
  simp [hW, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]

include hW in
theorem proj_inl (g : 𝒢) (r : δ) (γ : Γ) (x : (kerFstRestrictionRep K K' ι ι' W₁₂ b).V) :
    proj K K' ι ι' W₂ W₁₂ b g r
        ((AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')).ρ (MonoidHom.inl Γ Γ' γ) x) =
      ∑ c, W₁ γ r c • proj K K' ι ι' W₂ W₁₂ b ((ι γ)⁻¹ * g) c x := by
  refine Subtype.ext (funext fun g' => funext fun s => ?_)
  show Matrix.mulVec (W₁₂ (γ, (1 : Γ'))) (Fn.val (a := b) (N := δ × δ' → ℂ) x
      (((ι.prodMap ι') (γ, (1 : Γ')))⁻¹ * (g, g'))) (r, s) = _
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp [hW, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, Matrix.kroneckerMap_apply]
  rfl

theorem proj_bij : Function.Bijective fun (x : (kerFstRestrictionRep K K' ι ι' W₁₂ b).V) (p : (𝒢 ⧸ K) × δ) =>
    proj K K' ι ι' W₂ W₁₂ b p.1.out p.2 x := by
  constructor
  · intro (f : Fn b (δ × δ' → ℂ)) (f' : Fn b (δ × δ' → ℂ)) h
    refine Subtype.ext (funext fun p => funext fun rs => ?_)
    obtain ⟨g, g'⟩ := p
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    have e : ∀ r, proj K K' ι ι' W₂ W₁₂ b g r f = proj K K' ι ι' W₂ W₁₂ b g r f' := fun r => by
      have h1 := congrFun h ((QuotientGroup.mk g : 𝒢 ⧸ K), r)
      simp only [hk] at h1
      rwa [proj_right K K' ι ι' W₂ W₁₂ b g k k.2] at h1
    exact congrFun (congrFun (congrArg Subtype.val (e rs.1)) g') rs.2
  · intro F
    obtain ⟨u, ⟨hu, hu'⟩, -⟩ := glue_inr K K' (fun i g' (rs : δ × δ') => (F (i, rs.1)).1 g' rs.2)
      fun i => triv_mem.2 fun k hk g' => funext fun rs =>
        congrFun (triv_mem.1 (F (i, rs.1)).2 k hk g') rs.2
    refine ⟨(⟨u, hu⟩ : Fn b (δ × δ' → ℂ)), funext fun p => Subtype.ext (funext fun g' => funext fun s => ?_)⟩
    show u (p.1.out, g') (p.2, s) = _
    simpa using congrFun (hu' p.1 g') (p.2, s)

def comp (g : 𝒢) (r : δ) : groupCohomology (kerFstRestrictionRep K K' ι ι' W₁₂ b) q →+ groupCohomology (repY K' ι' W₂) q :=
  cohAdd (kerFstRestrictionRep K K' ι ι' W₁₂ b) (repY K' ι' W₂) (kerIso (Γ := Γ)).toMonoidHom
    (proj K K' ι ι' W₂ W₁₂ b g r) (by exact proj_rho K K' ι ι' W₁ W₂ W₁₂ hW b g r) q

theorem comp_pi (g : 𝒢) (r : δ) (z : cocycles (kerFstRestrictionRep K K' ι ι' W₁₂ b) q) :
    comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r (π _ q z) = π (repY K' ι' W₂) q
      (pullbackCocycle (kerFstRestrictionRep K K' ι ι' W₁₂ b) (repY K' ι' W₂) (kerIso (Γ := Γ)).toMonoidHom
        (proj K K' ι ι' W₂ W₁₂ b g r) (by exact proj_rho K K' ι ι' W₁ W₂ W₁₂ hW b g r) q z) :=
  cohAdd_pi _ _ _ _ _ q z

theorem comp_right (g k : 𝒢) (hk : k ∈ K) (r : δ) :
    comp K K' ι ι' W₁ W₂ W₁₂ hW b q (g * k) r = comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r := by
  unfold comp
  congr 1
  exact proj_right K K' ι ι' W₂ W₁₂ b g k hk r

def toFun₀ : groupCohomology (kerFstRestrictionRep K K' ι ι' W₁₂ b) q →+
    ↥((Level.triv ℂ K).sub (δ → groupCohomology (repY K' ι' W₂) q)) :=
  AddMonoidHom.mk' (fun x => ⟨fun g r => comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r x,
    triv_mem.2 fun k hk g => funext fun r => by rw [comp_right K K' ι ι' W₁ W₂ W₁₂ hW b q g k hk r]⟩)
    (fun x y => Subtype.ext (funext fun g => funext fun r => map_add _ x y))

theorem toFun₀_bij : Function.Bijective (toFun₀ K K' ι ι' W₁ W₂ W₁₂ hW b q) := by
  have H := coh_family_bij (kerFstRestrictionRep K K' ι ι' W₁₂ b) (repY K' ι' W₂) (kerIso (Γ := Γ) (Γ' := Γ'))
    (fun p : (𝒢 ⧸ K) × δ => proj K K' ι ι' W₂ W₁₂ b p.1.out p.2)
    (fun p => proj_rho K K' ι ι' W₁ W₂ W₁₂ hW b p.1.out p.2) (proj_bij K K' ι ι' W₂ W₁₂ b) q
  constructor
  · intro x y h
    exact H.1 (funext fun p => congrFun (congrFun (congrArg Subtype.val h) p.1.out) p.2)
  · intro F
    obtain ⟨x, hx⟩ := H.2 fun p => F.1 p.1.out p.2
    refine ⟨x, Subtype.ext (funext fun g => funext fun r => ?_)⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    show comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r x = F.1 g r
    rw [← comp_right K K' ι ι' W₁ W₂ W₁₂ hW b q g k k.2 r, ← triv_mem.1 F.2 k k.2 g, ← hk]
    exact congrFun hx (QuotientGroup.mk g, r)

theorem comp_conj (γ : Γ) (g : 𝒢) (r : δ) (x : groupCohomology (kerFstRestrictionRep K K' ι ι' W₁₂ b) q) :
    comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r (ArithmeticGroupCohomology.HochschildSerrePairMaps.conjRho (MonoidHom.fst Γ Γ').ker
        (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) q (MonoidHom.inl Γ Γ' γ) x) =
      ∑ c, W₁ γ r c • comp K K' ι ι' W₁ W₂ W₁₂ hW b q ((ι γ)⁻¹ * g) c x := by
  obtain ⟨z, rfl⟩ := pi_surj _ q x
  let φ := ArithmeticGroupCohomology.HochschildSerrePairMaps.conjRepMap (MonoidHom.fst Γ Γ').ker
    (AutomorphicCohomology.coefficientModule b (AutomorphicCohomology.matRep W₁₂) (ι.prodMap ι')) (MonoidHom.inl Γ Γ' γ)
  let z' := pullbackCocycle _ _ _ φ.l.toAddMonoidHom φ.h q z
  have h1 : φ.coh q (π _ q z) = π _ q z' :=
    ArithmeticGroupCohomology.HochschildSerrePairMaps.coh_pi φ q z z' fun y => pullbackCocycle_val _ _ _ φ.l.toAddMonoidHom φ.h q z y
  show comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r (φ.coh q (π _ q z)) = _
  rw [h1]
  simp only [comp_pi, ← pi_smul]
  refine Eq.trans ?_ (map_sum (π (repY K' ι' W₂) q).hom _ _)
  refine congrArg (π (repY K' ι' W₂) q) (cocycles_ext_iCocycles _ q fun y => ?_)
  rw [iCocycles_sum_apply, pullbackCocycle_val]
  refine (congrArg (proj K K' ι ι' W₂ W₁₂ b g r)
    (pullbackCocycle_val _ _ _ φ.l.toAddMonoidHom φ.h q z fun i => (kerIso (Γ := Γ) (Γ' := Γ')).toMonoidHom (y i))).trans ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun c _ =>
    ((iCocycles_smul_apply _ q _ _ y).trans (congrArg _ (pullbackCocycle_val _ _ _ _ _ q z y))).symm)
  refine Eq.trans ?_ (proj_inl K K' ι ι' W₁ W₂ W₁₂ hW b g r γ _)
  refine congrArg (proj K K' ι ι' W₂ W₁₂ b g r) (congrArg (φ.l) (congrArg _ ?_))
  exact funext fun i => conj_kerIso γ (y i)

theorem comp_smul (a : (Level.triv ℂ K).Act T) (f : T') (t : T)
    (hf : b.op f - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t) ∈ (Level.triv ℂ (K.prod K')).ideal)
    (g : 𝒢) (r : δ) (x : groupCohomology (kerFstRestrictionRep K K' ι ι' W₁₂ b) q) :
    comp K K' ι ι' W₁ W₂ W₁₂ hW b q g r (f • x) =
      transl (δ → groupCohomology (repY K' ι' W₂) q) (a.op t)
        (toFun₀ K K' ι ι' W₁ W₂ W₁₂ hW b q x).1 g r := by
  obtain ⟨z, rfl⟩ := pi_surj _ q x
  have key : ∀ u : MonoidAlgebra ℂ 𝒢, ∃ w : cocycles (repY K' ι' W₂) q,
      π (repY K' ι' W₂) q w = transl (δ → groupCohomology (repY K' ι' W₂) q) u
        (toFun₀ K K' ι ι' W₁ W₂ W₁₂ hW b q (π _ q z)).1 g r ∧
      ∀ y g' s, ((iCocycles (repY K' ι' W₂) q w : (Fin q → Γ') → (repY K' ι' W₂).V) y).1 g' s =
        transl (δ × δ' → ℂ) u (fun h => Fn.val (a := b) (N := δ × δ' → ℂ) ((iCocycles (kerFstRestrictionRep K K' ι ι' W₁₂ b) q z :
          (Fin q → (MonoidHom.fst Γ Γ').ker) → (kerFstRestrictionRep K K' ι ι' W₁₂ b).V) fun i => kerIso (y i)) (h, g'))
          g (r, s) := by
    intro u
    induction u using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp, fun y g' s => by rw [iCocycles_zero]; simp; rfl⟩
    | add s t hs ht =>
      obtain ⟨w, h1, h2⟩ := hs
      obtain ⟨w', h1', h2'⟩ := ht
      refine ⟨w + w', ?_, fun y g' s => ?_⟩
      · simp [h1, h1']
      · rw [iCocycles_add_apply, Submodule.coe_add, Pi.add_apply, Pi.add_apply, h2, h2']
        simp
    | single h c =>
      refine ⟨c • pullbackCocycle (kerFstRestrictionRep K K' ι ι' W₁₂ b) (repY K' ι' W₂) (kerIso (Γ := Γ) (Γ' := Γ')).toMonoidHom
        (proj K K' ι ι' W₂ W₁₂ b (g * h) r) (proj_rho K K' ι ι' W₁ W₂ W₁₂ hW b (g * h) r) q z, ?_,
        fun y g' s => ?_⟩
      · rw [pi_smul, ← comp_pi, ArithmeticGroupCohomology.transl_single]
        rfl
      · rw [iCocycles_smul_apply, pullbackCocycle_val, ArithmeticGroupCohomology.transl_single]
        rfl
  obtain ⟨w, h1, h2⟩ := key (a.op t)
  rw [← h1, ← pi_smul, comp_pi]
  refine congrArg (π (repY K' ι' W₂) q) (cocycles_ext_iCocycles _ q fun y => ?_)
  refine Subtype.ext (funext fun g' => funext fun s => ?_)
  rw [pullbackCocycle_val, iCocycles_smul_apply, h2]
  let m : Fn b (δ × δ' → ℂ) := (iCocycles (kerFstRestrictionRep K K' ι ι' W₁₂ b) q z :
    (Fin q → (MonoidHom.fst Γ Γ').ker) → (kerFstRestrictionRep K K' ι ι' W₁₂ b).V) fun i => kerIso (y i)
  show transl (δ × δ' → ℂ) (b.op f) m.val (g, g') (r, s) =
    transl (δ × δ' → ℂ) (a.op t) (fun h => m.val (h, g')) g (r, s)
  have h3 : transl (δ × δ' → ℂ) (b.op f) m.val =
      transl (δ × δ' → ℂ) (MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢 𝒢') (a.op t)) m.val :=
    Level.Act.congr _ hf m.2
  have h4 := AutomorphicCohomology.ProductGroupAnnihilation.transl_map ((1 : 𝒢), g') (fun h => by simp) (j := MonoidHom.inl 𝒢 𝒢') (a.op t) m.val g
  rw [h3]
  simpa using congrFun h4 (r, s)

end ArtinAllFieldsLemmas.CocycleFamilies
