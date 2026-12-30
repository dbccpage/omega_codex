import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.LimitOverOpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.RationalPoints
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicEquivalence
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisHomotopyComposition
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

theorem tprod_ne_zero {L ι : Type} [Field L] [Finite ι] {s : ι → Type} [∀ i, AddCommGroup (s i)]
    [∀ i, Module L (s i)] (f : ∀ i, s i) (hf : ∀ i, f i ≠ 0) : PiTensorProduct.tprod L f ≠ 0 := by
  haveI := Fintype.ofFinite ι
  have h : ∀ i, ∃ φ : s i →ₗ[L] L, φ (f i) ≠ 0 := fun i => by
    by_contra hh
    push_neg at hh
    exact hf i ((Module.forall_dual_apply_eq_zero_iff L (f i)).1 hh)
  choose φ hφ using h
  intro h0
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L ι L).compLinearMap φ)) h0
  rw [PiTensorProduct.lift.tprod, map_zero] at h1
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply] at h1
  exact Finset.prod_ne_zero_iff.2 (fun i _ => hφ i) h1

theorem fac_exists {γ : AbsGaloisRat} {hγ : GalK D γ} {P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)}
    (hP : IsPermV D W0 γ hγ P) (i : Fac D) : ∃ j : Fac D, j.res = i.res.comp (gRes D γ hγ) := by
  by_contra hne
  push_neg at hne
  haveI : Nonempty (Fin D.N) := ⟨lastIndex₂ D⟩
  obtain ⟨v0, hv0⟩ : ∃ v0 : TensorPowerDetModel (Ql B.p) D.N W0.m, v0 ≠ 0 :=
    ⟨PiTensorProduct.tprod (Ql B.p) (fun j => match j with
        | Sum.inl _ => (show Fin D.N → Ql B.p from fun _ => 1)
        | Sum.inr _ => (show Ql B.p from 1)),
      tprod_ne_zero _ (by
        rintro (q | q)
        · exact fun h => one_ne_zero (congrFun h (lastIndex₂ D) : (1 : Ql B.p) = 0)
        · exact (one_ne_zero : (1 : Ql B.p) ≠ 0))⟩
  let m : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m := fun _ => v0
  have h1 := hP m m (fun _ _ _ => rfl)
  have h2 := hP m (Function.update m i 0) (fun k j hj => by
    rw [Function.update_of_ne]
    rintro rfl
    exact hne j hj)
  rw [h1] at h2
  exact tprod_ne_zero (L := Ql B.p) (ι := Fac D) m (fun _ => hv0)
    (h2.trans ((PiTensorProduct.tprod (Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)).map_coord_zero i (Function.update_self i 0 m)))

theorem galK_mul_of_galK {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') : GalK D (g * g') := ArtinGaloisProofs.f7_71.galK_mul h h'

theorem gRes_mul {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') (hh : GalK D (g * g')) :
    gRes D (g * g') hh = (gRes D g h).comp (gRes D g' h') := RingHom.ext fun _ => rfl

theorem isPermV_comp {g g' : AbsGaloisRat} {h : GalK D g} {h' : GalK D g'} (hh : GalK D (g * g'))
    {P P' : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)} (hP : IsPermV D W0 g h P) (hP' : IsPermV D W0 g' h' P') :
    IsPermV D W0 (g * g') hh (P ∘ₗ P') := by
  intro m m' hm
  choose σ hσ using fac_exists hP
  choose σ' hσ' using fac_exists hP'
  let m1 : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m := fun i => m (σ' i)
  have e1 : ∀ i j : Fac D, j.res = i.res.comp (gRes D g' h') → m1 i = m j := fun i j hj =>
    congrArg m (ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.res_injective ((hσ' i).trans hj.symm))
  have e2 : ∀ i j : Fac D, j.res = i.res.comp (gRes D g h) → m' i = m1 j := fun i j hj =>
    hm i (σ' j) (by rw [hσ' j, hj, gRes_mul h h' hh, RingHom.comp_assoc])
  exact (congrArg P (hP' m m1 e1)).trans (hP m1 m' e2)

theorem trivE_mul (g g' : AbsGaloisRat) : FixesBaseFieldPointwise (B := B) (g * g') ↔ (FixesBaseFieldPointwise (B := B) g ↔ FixesBaseFieldPointwise (B := B) g') := by
  have hn : Normal ℚ B.E := by
    have : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩
    infer_instance
  have hE : ∀ x ∈ B.E, g' x ∈ B.E := fun x hx => by
    have e := AlgEquiv.restrictNormal_commutes g' B.E ⟨x, hx⟩
    rw [show g' x = g' (algebraMap B.E Qb ⟨x, hx⟩) from rfl, ← e]
    exact SetLike.coe_mem _
  by_cases hg : FixesBaseFieldPointwise (B := B) g <;> by_cases hg' : FixesBaseFieldPointwise (B := B) g'
  · refine iff_of_true (fun x hx => ?_) (iff_of_true hg hg')
    show g (g' x) = x
    rw [hg' x hx, hg x hx]
  · refine iff_of_false (fun h => hg' fun x hx => ?_) (fun h => hg' (h.1 hg))
    have := h x hx
    change g (g' x) = x at this
    rwa [hg _ (hE x hx)] at this
  · refine iff_of_false (fun h => hg fun x hx => ?_) (fun h => hg (h.2 hg'))
    have := h x hx
    change g (g' x) = x at this
    rwa [hg' x hx] at this
  · have hi : ¬ FixesBaseFieldPointwise (B := B) g'⁻¹ := fun h => hg' ((ArtinGaloisProofs.GaloisOperatorOnForms.trivE_inv g').1 h)
    have := ArtinGaloisProofs.LevelGaloisStability.quad_inv hg hi
    rw [inv_inv] at this
    exact iff_of_true this (iff_of_false hg hg')

theorem gA_trans_mul (a a' : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (g g' : AbsGaloisRat) (x : FiniteAdelicGL₁₁ D) :
    gA D (a'.trans a) (g * g') x = gA D a g (gA D a' g' x) := by
  unfold gA
  have key := trivE_mul (B := B) g g'
  by_cases hg : FixesBaseFieldPointwise (B := B) g <;> by_cases hg' : FixesBaseFieldPointwise (B := B) g' <;> simp only [hg, hg', if_true, if_false] <;>
    [rw [if_pos (key.2 (iff_of_true hg hg'))]; rw [if_neg (fun h => hg' ((key.1 h).1 hg))];
     rw [if_neg (fun h => hg ((key.1 h).2 hg'))]; rw [if_pos (key.2 (iff_of_false hg hg'))]] <;>
    (try simp only [MonoidHom.comp_apply, ArtinGaloisProofs.GaloisOperatorOnForms.map_thetaGL_comm₂, ArtinGaloisProofs.GaloisOperatorOnForms.thetaGL_involutive₂]) <;> rfl

theorem gK_mul_eq_comp {g g' : AbsGaloisRat} (h : GalK D g) (h' : GalK D g') (hh : GalK D (g * g')) :
    gK D (g * g') hh = (gK D g h).comp (gK D g' h') := by
  refine MonoidHom.ext fun x => ?_
  unfold gK
  have key := trivE_mul (B := B) g g'
  by_cases hg : FixesBaseFieldPointwise (B := B) g <;> by_cases hg' : FixesBaseFieldPointwise (B := B) g' <;> simp only [hg, hg', if_true, if_false] <;>
    [rw [if_pos (key.2 (iff_of_true hg hg'))]; rw [if_neg (fun h => hg' ((key.1 h).1 hg))];
     rw [if_neg (fun h => hg ((key.1 h).2 hg'))]; rw [if_pos (key.2 (iff_of_false hg hg'))]] <;>
    (try simp only [MonoidHom.comp_apply, ArtinGaloisProofs.GaloisOperatorOnForms.map_thetaGL_comm₂, ArtinGaloisProofs.GaloisOperatorOnForms.thetaGL_involutive₂]) <;> rfl

theorem gK_eq_of_eq {g g' : AbsGaloisRat} (e : g = g') (h : GalK D g) (h' : GalK D g') : gK D g h = gK D g' h' := by
  subst e; rfl

theorem cochains_congr {k G H : Type} [CommRing k] [Group G] [Group H] {A : Rep.{0} k H} {C : Rep.{0} k G}
    {f f' : G →* H} (e : f = f') (φ : Rep.res f A ⟶ C) (φ' : Rep.res f' A ⟶ C)
    (h : ∀ x : A, φ.hom.toLinearMap x = φ'.hom.toLinearMap x) :
    groupCohomology.cochainsMap f φ = groupCohomology.cochainsMap f' φ' := by
  subst e
  rw [show φ = φ' from Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext h))]

theorem galMap_comp (hPu : PermUniqEx) {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} {g g' : AbsGaloisRat} (h : GalK D g)
    (h' : GalK D g') (hh : GalK D (g * g')) (hi : GalK D g⁻¹) (hi' : GalK D g'⁻¹) (hhi : GalK D (g * g')⁻¹)
    {φ φ' φc} (hφ : IsGalOpI D c W0 n 𝔞 cc g h hi φ) (hφ' : IsGalOpI D c W0 n 𝔞 cc g' h' hi' φ')
    (hφc : IsGalOpI D c W0 n 𝔞 cc (g * g') hh hhi φc) :
    galMapI D c W0 n 𝔞 cc g' hi' φ' ≫ galMapI D c W0 n 𝔞 cc g hi φ = galMapI D c W0 n 𝔞 cc (g * g') hhi φc := by
  obtain ⟨⟨a, ha, hac⟩, -⟩ := adUniqEx_holds B D g h
  obtain ⟨⟨a', ha', hac'⟩, -⟩ := adUniqEx_holds B D g' h'
  obtain ⟨⟨P, hP, hPs⟩, -⟩ := hPu B D c W0 g h
  obtain ⟨⟨P', hP', hPs'⟩, -⟩ := hPu B D c W0 g' h'
  have hA : ∀ x : D.K, (a'.trans a) (algebraMap D.K _ x) = algebraMap D.K _ (gRes D (g * g') hh x) := fun x => by
    rw [gRes_mul h h' hh, RingEquiv.trans_apply, ha', ha]; rfl
  have hAc : Continuous (a'.trans a) := hac.comp hac'
  have hPP : ∀ x ∈ DescendedBasicLattice c W0, (P ∘ₗ P') x ∈ DescendedBasicLattice c W0 := fun x hx => hPs _ (hPs' x hx)
  have ek : gK D (g * g')⁻¹ hhi = (gK D g'⁻¹ hi').comp (gK D g⁻¹ hi) :=
    (gK_eq_of_eq (mul_inv_rev g g') hhi (galK_mul_of_galK hi' hi)).trans (gK_mul_eq_comp hi' hi _)
  unfold galMapI
  rw [← groupCohomology.cochainsMap_comp]
  refine cochains_congr ek.symm _ _ fun F => ?_
  show φ.hom.toLinearMap (φ'.hom.toLinearMap F) = φc.hom.toLinearMap F
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨y, rfl⟩ := (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv (a'.trans a) (g * g')).surjective y
  show _ = (φc.hom.toLinearMap F).1 (gA D (a'.trans a) (g * g') y)
  rw [hφc (a'.trans a) (P ∘ₗ P') hPP hA hAc (isPermV_comp hh hP hP')]
  show (φ.hom.toLinearMap (φ'.hom.toLinearMap F)).1 (gA D (a'.trans a) (g * g') y) = _
  rw [gA_trans_mul, hφ a P hPs ha hac hP, hφ' a' P' hPs' ha' hac' hP']
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  rfl
end ArtinGaloisProofs.GaloisHomotopyComposition
