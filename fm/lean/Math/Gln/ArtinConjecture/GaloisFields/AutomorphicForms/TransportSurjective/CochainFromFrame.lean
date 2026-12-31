import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.CoefficientIdentification
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.SmoothnessTwist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.Injective
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainSurjectivityFrame

def mkAlt {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I]
    (k : ℕ) (φ : Mo →ₗ[ℂ] (I → ℂ)) (F : {P : Finset I // P.card = k} → N) : Mo [⋀^Fin k]→ₗ[ℂ] N :=
  ∑ P : {P : Finset I // P.card = k}, (LinearMap.toSpanSingleton ℂ N (F P)).compAlternatingMap
    ((Matrix.detRowAlternating : (Fin k → ℂ) [⋀^Fin k]→ₗ[ℂ] ℂ).compLinearMap
      ((LinearMap.funLeft ℂ ℂ (P.1.orderEmbOfFin P.2)).comp φ))

theorem mkAlt_apply {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I]
    (k : ℕ) (φ : Mo →ₗ[ℂ] (I → ℂ)) (F : {P : Finset I // P.card = k} → N) (X : Fin k → Mo) :
    mkAlt k φ F X = ∑ P : {P : Finset I // P.card = k},
      (Matrix.of fun m m' => φ (X m) (P.1.orderEmbOfFin P.2 m')).det • F P := by
  have h : ∀ (s : Finset {P : Finset I // P.card = k}) (f : {P : Finset I // P.card = k} → Mo [⋀^Fin k]→ₗ[ℂ] N),
      (∑ i ∈ s, f i) X = ∑ i ∈ s, f i X := fun s f => by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AlternatingMap.add_apply, ih]
  rw [mkAlt, h]
  rfl

theorem mkAlt_zero {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I]
    (k : ℕ) (φ : Mo →ₗ[ℂ] (I → ℂ)) (F : {P : Finset I // P.card = k} → N) (X : Fin k → Mo) (m : Fin k)
    (h : φ (X m) = 0) : mkAlt k φ F X = 0 := by
  rw [mkAlt_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [Matrix.det_eq_zero_of_row_eq_zero m (fun m' => by rw [Matrix.of_apply, h]; rfl), zero_smul]

theorem mkAlt_frame {Mo N I : Type} [AddCommGroup Mo] [Module ℂ Mo] [AddCommGroup N] [Module ℂ N] [Fintype I] [LinearOrder I]
    (k : ℕ) (φ : Mo →ₗ[ℂ] (I → ℂ)) (F : {P : Finset I // P.card = k} → N) (v : I → Mo)
    (hv : ∀ q, φ (v q) = Pi.single q 1) (Q : Finset I) (hQ : Q.card = k) :
    mkAlt k φ F (fun m => v (Q.orderEmbOfFin hQ m)) = F ⟨Q, hQ⟩ := by
  rw [mkAlt_apply, Finset.sum_eq_single (⟨Q, hQ⟩ : {P : Finset I // P.card = k})]
  · rw [show (Matrix.of fun m m' => φ (v (Q.orderEmbOfFin hQ m)) (Q.orderEmbOfFin hQ m')) = 1 from
      Matrix.ext fun a b => by
        rw [Matrix.of_apply, hv, Pi.single_apply, Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp
        · rw [if_neg h, if_neg (fun e => h ((Q.orderEmbOfFin hQ).injective e).symm)],
      Matrix.det_one, one_smul]
  · intro P _ hP
    have hne : ¬ Q ⊆ P.1 := fun hs => hP (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [P.2, hQ])).symm)
    obtain ⟨q, hq, hqP⟩ := Finset.not_subset.1 hne
    have hr : q ∈ Set.range (Q.orderEmbOfFin hQ) := by rw [Finset.range_orderEmbOfFin]; exact hq
    obtain ⟨m, hm⟩ := hr
    rw [Matrix.det_eq_zero_of_row_eq_zero m (fun m' => by
      rw [Matrix.of_apply, hv, hm, Pi.single_apply, if_neg]
      intro e
      exact hqP (e ▸ Finset.orderEmbOfFin_mem _ _ _)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_Lam_smul_eq_mulVec {ι δ : Type} [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ] {k : ℕ} (a : Matrix ι ι ℝ)
    (ha : aᵀ * a = 1) (W : Matrix δ δ ℂ) (c0 c1 : Finset ι × δ → ℂ)
    (he : (((UnitaryBaseChange.Lam a).map Complex.ofReal) ⊗ₖ W) *ᵥ c1 = c0) (hd : ∀ p, p.1.card ≠ k → c0 p = 0) (T : Finset ι) (hT : T.card = k) :
    (∑ P : {P : Finset ι // P.card = k}, ((UnitaryBaseChange.Lam a P.1 T : ℝ) : ℂ) • fun b => c0 (P.1, b)) =
      W *ᵥ fun b => c1 (T, b) := by
  funext b
  rw [Finset.sum_apply]
  have h1 : ∀ S T' : Finset ι, ∑ P : Finset ι, ((UnitaryBaseChange.Lam a P S : ℝ) : ℂ) * ((UnitaryBaseChange.Lam a P T' : ℝ) : ℂ) =
      if S = T' then 1 else 0 := by
    intro S T'
    have h := congrFun (congrFun (UnitaryBaseChange.Lam_mul aᵀ a) S) T'
    rw [ha, UnitaryBaseChange.Lam_one, UnitaryBaseChange.Lam_transpose, Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.transpose_apply] at h
    rw [show (if S = T' then (1 : ℂ) else 0) = ((if S = T' then (1 : ℝ) else 0 : ℝ) : ℂ) by split_ifs <;> simp, h]
    push_cast
    rfl
  have e0 : ∀ P, c0 (P, b) = ∑ T', ((UnitaryBaseChange.Lam a P T' : ℝ) : ℂ) * (W *ᵥ fun b' => c1 (T', b')) b := by
    intro P
    rw [← he]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Finset.mul_sum, mul_assoc]
  have e1 : ∑ P : {P : Finset ι // P.card = k}, ((UnitaryBaseChange.Lam a P.1 T : ℝ) : ℂ) * c0 (P.1, b) =
      ∑ P : Finset ι, ((UnitaryBaseChange.Lam a P T : ℝ) : ℂ) * c0 (P, b) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun P : Finset ι => P.card = k) (fun P => by simp)
      (fun P => ((UnitaryBaseChange.Lam a P T : ℝ) : ℂ) * c0 (P, b))]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun P _ hP => by
      rw [hd (P, b) (fun h => hP (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), mul_zero]
  show ∑ P : {P : Finset ι // P.card = k}, ((UnitaryBaseChange.Lam a P.1 T : ℝ) : ℂ) * c0 (P.1, b) = _
  rw [e1]
  simp only [e0, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem det_minor_eq_Lam {ι : Type} [Fintype ι] [LinearOrder ι] {k : ℕ} (a : Matrix ι ι ℝ) (S T : Finset ι) (hS : S.card = k)
    (hT : T.card = k) :
    (Matrix.of fun m m' => ((a (S.orderEmbOfFin hS m') (T.orderEmbOfFin hT m) : ℝ) : ℂ)).det = ((UnitaryBaseChange.Lam a S T : ℝ) : ℂ) := by
  rw [UnitaryBaseChange.ExteriorMultiplicationMatrices.Lam_eq a S T hS hT, ← Matrix.det_transpose]
  exact (Complex.ofRealHom.map_det _).symm

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem embeddingComponent_mul' (κ : D.K →+* ℂ) (x y : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j κ (x * y) = twistedInfiniteCoordinate D j κ x * twistedInfiniteCoordinate D j κ y := by
  unfold twistedInfiniteCoordinate
  split_ifs <;> simp [map_mul]

theorem tw_K (ht : IsRealPowerOfAbsDet M tw) {g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hg : g ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) : tw (g, 1) = 1 := by
  obtain ⟨s, hs⟩ := tw_inf ht
  rw [hs]
  have h1 : ∀ l : AutomorphicRepresentationsGL.CP D.K, ‖(g l).val.det‖ ^ 2 = 1 := by
    intro l
    have hu : (g l).valᴴ * (g l).val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (((Sym.pi_mem_K _ _ _ _).1 hg) l)
    have := congrArg (fun x => ‖Matrix.det x‖) hu
    simpa [Matrix.det_mul, Matrix.det_conjTranspose, sq] using this
  simp [h1]

theorem fst_one (hi : IsStandardIdentification j M ι) {h : RamanujanSelberg.G D.K D.N} (hh : ∀ κ, twistedInfiniteCoordinate D j κ h = 1) : (ι.symm h).1 = 1 := by
  funext l
  obtain ⟨ι0, -, -, hg⟩ := coord hi (ι.symm h).1 l
  have e : twistedInfiniteCoordinate D j ι0 (ι ((ι.symm h).1, 1)) = 1 := by
    have h2 := hh ι0
    rw [show h = ι (((ι.symm h).1, 1) * (1, (ι.symm h).2)) by
      rw [Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, MulEquiv.apply_symm_apply]] at h2
    rwa [map_mul, embeddingComponent_mul', hi.inf1, mul_one] at h2
  refine Units.ext ?_
  rw [e, Units.val_one, map_one] at hg
  rcases hg with hg | hg
  · exact hg
  · exact hg.trans (Matrix.map_one _ (map_zero _) (map_one _))

theorem twc_eq_one_of_fst_eq_one {h : RamanujanSelberg.G D.K D.N} (h1 : ∀ a b, (h.val a b).1 = if a = b then 1 else 0) (κ : D.K →+* ℂ) :
    twistedInfiniteCoordinate D j κ h = 1 := by
  have e : Matrix.GeneralLinearGroup.map
      ((ext D κ).comp ((Pi.evalRingHom _ (InfinitePlace.mk κ)).comp (RingHom.fst _ _))) h = 1 := by
    refine Units.ext (Matrix.ext fun a b => ?_)
    show ((ext D κ).comp ((Pi.evalRingHom _ (InfinitePlace.mk κ)).comp (RingHom.fst _ _))) (h.val a b) = (1 : Matrix _ _ ℂ) a b
    show ext D κ ((h.val a b).1 (InfinitePlace.mk κ)) = _
    rw [h1, Matrix.one_apply]
    split_ifs
    · exact map_one (ext D κ)
    · exact map_zero (ext D κ)
  unfold twistedInfiniteCoordinate
  rw [e]
  split_ifs
  · rfl
  · exact map_one _

end ArtinGaloisProofs.CochainSurjectivityFrame
