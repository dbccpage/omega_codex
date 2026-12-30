import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeTransferCentralNorm
import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SelectedVectors.GlobalOperatorExistence
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.GlobalRepresentatives
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetDisjointPlaces
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne adelicGroup_ext_localComponent)
open ArtinGaloisProofs.GlobalHeckeOperator (mem_U comp_eq)

variable {B : Base} {D : Datum B} {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))} {S : Set (RamanujanSelberg.Pl D.K)}

theorem isHecke_unique {t : FiniteAdelicGL₁₁ D} {ψ ψ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (h : IsDoubleCosetHeckeOperator₃ D U σ t ψ) (h' : IsDoubleCosetHeckeOperator₃ D U σ t ψ') : ψ = ψ' := by
  apply Rep.hom_ext
  exact Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => (h F g).trans (h' F g).symm))

theorem cohomologyEnd_comp (ψ ψ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (i : ℕ) (x : HcV D U σ i) :
    CohomologyEndomorphism₂ D U σ (ψ ≫ ψ') i x = CohomologyEndomorphism₂ D U σ ψ' i (CohomologyEndomorphism₂ D U σ ψ i x) := by
  unfold CohomologyEndomorphism₂
  rw [Functor.map_comp, ModuleCat.hom_comp]
  rfl

theorem cohomologyEnd_apply_of_mem_level {t : FiniteAdelicGL₁₁ D} {ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)} (ht : t ∈ U) (h : IsDoubleCosetHeckeOperator₃ D U σ t ψ)
    (i : ℕ) (x : HcV D U σ i) : CohomologyEndomorphism₂ D U σ ψ i x = x := by
  have horb : MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) = {((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)} := by
    ext c
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, rfl⟩
      show (((u : FiniteAdelicGL₁₁ D) * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [QuotientGroup.eq, mul_one]
      exact U.inv_mem (U.mul_mem u.2 ht)
    · rintro rfl
      refine ⟨⟨t⁻¹, U.inv_mem ht⟩, ?_⟩
      show ((t⁻¹ * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = _
      rw [inv_mul_cancel]
  have hψ : ψ = 𝟙 _ := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
    have e := h F g
    rw [horb, finsum_mem_singleton] at e
    refine e.trans ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U (1 : FiniteAdelicGL₁₁ D)
    rw [show Quotient.out ((1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) = 1 * (u : FiniteAdelicGL₁₁ D) from hu, one_mul]
    exact F.2 u u.2 g
  subst hψ
  unfold CohomologyEndomorphism₂
  rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  rfl

theorem isHecke_mul₂ (hL : Lev D U Uw S) (w : RamanujanSelberg.Pl D.K) (t1 t2 : FiniteAdelicGL₁₁ D) (h1 : ∀ v, v ≠ w → atW D v t1 = 1)
    (h2 : atW D w t2 = 1) {ψ1 ψ2 : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
    (hψ1 : IsDoubleCosetHeckeOperator₃ D U σ t1 ψ1) (hψ2 : IsDoubleCosetHeckeOperator₃ D U σ t2 ψ2) : IsDoubleCosetHeckeOperator₃ D U σ (t1 * t2) (ψ2 ≫ ψ1) := by
  intro f g
  have m : ∀ g : FiniteAdelicGL₁₁ D, g ∈ U ↔ ∀ v, atW D v g ∈ Uw v := mem_U D hL.1
  have hf : ∀ t : FiniteAdelicGL₁₁ D, (MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U)).Finite := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite D hL
  have hinv : ∀ (x y : FiniteAdelicGL₁₁ D), (x : FiniteAdelicGL₁₁ D ⧸ U) = (y : FiniteAdelicGL₁₁ D ⧸ U) →
      (f : FiniteAdelicGL₁₁ D → V) (g * x) = (f : FiniteAdelicGL₁₁ D → V) (g * y) := by
    intro x y hxy
    rw [QuotientGroup.eq] at hxy
    have := f.2 _ hxy (g * x)
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact this.symm
  have e1 : ((((ψ2 ≫ ψ1).hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U)) : FiniteAdelicGL₁₁ D → V) g =
      ((ψ1.hom (ψ2.hom f) : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) g := rfl
  rw [e1, hψ1 (ψ2.hom f) g, finsum_mem_eq_finite_toFinset_sum _ (hf t1)]
  simp only [hψ2 f, finsum_mem_eq_finite_toFinset_sum _ (hf t2)]
  rw [finsum_mem_eq_finite_toFinset_sum _ (hf (t1 * t2)), ← Finset.sum_product']
  have hout : ∀ (t : FiniteAdelicGL₁₁ D) (c : FiniteAdelicGL₁₁ D ⧸ U), c ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U) →
      ∃ u ∈ U, ∃ k ∈ U, c.out = u * t * k := by
    rintro t _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t)
    exact ⟨u.1, u.2, k.1, k.2, hk⟩
  refine Finset.sum_bij (fun c _ => ((c.1.out * c.2.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)) ?_ ?_ ?_ ?_
  · rintro ⟨c1, c2⟩ hc
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at hc ⊢
    obtain ⟨u, hu, k, hk, e⟩ := hout t1 c1 hc.1
    obtain ⟨u', hu', k', hk', e'⟩ := hout t2 c2 hc.2
    have hm : k * u' ∈ U := U.mul_mem hk hu'
    have hl : loc w D.N (atW D w (k * u')) ∈ U := (m _).2 fun v => by
      by_cases hv : v = w
      · subst hv; rw [localComponent_loc_self]; exact (m _).1 hm _
      · rw [localComponent_loc_of_ne hv]; exact (Uw v).one_mem
    refine ⟨⟨u * ((k * u') * (loc w D.N (atW D w (k * u')))⁻¹), U.mul_mem hu (U.mul_mem hm (U.inv_mem hl))⟩, ?_⟩
    show ((u * ((k * u') * (loc w D.N (atW D w (k * u')))⁻¹) * (t1 * t2) : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U) =
      ((c1.out * c2.out : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
    have key : c1.out * c2.out = u * ((k * u') * (loc w D.N (atW D w (k * u')))⁻¹) * (t1 * t2) *
        (loc w D.N (atW D w (k * u')) * k') := by
      rw [e, e']
      refine adelicGroup_ext_localComponent fun v => ?_
      by_cases hv : v = w
      · subst hv; simp only [map_mul, map_inv, localComponent_loc_self, h2]; group
      · simp only [map_mul, map_inv, localComponent_loc_of_ne hv, h1 v hv]; group
    rw [key, QuotientGroup.mk_mul_of_mem _ (U.mul_mem hl hk')]
  · rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb e
    simp only [Finset.mem_product, Set.Finite.mem_toFinset] at ha hb
    rw [QuotientGroup.eq] at e
    obtain ⟨u, hu, k, hk, ea⟩ := hout t1 a1 ha.1
    obtain ⟨u', hu', k', hk', ea'⟩ := hout t2 a2 ha.2
    obtain ⟨v, hv, l, hl, eb⟩ := hout t1 b1 hb.1
    obtain ⟨v', hv', l', hl', eb'⟩ := hout t2 b2 hb.2
    have hd : a1.out⁻¹ * b1.out ∈ U := by
      rw [m]
      intro z
      by_cases hz : z = w
      · subst hz
        have hA : atW D z a2.out ∈ Uw z := by
          rw [ea', map_mul, map_mul, h2, mul_one]; exact (Uw z).mul_mem ((m _).1 hu' z) ((m _).1 hk' z)
        have hB : atW D z b2.out ∈ Uw z := by
          rw [eb', map_mul, map_mul, h2, mul_one]; exact (Uw z).mul_mem ((m _).1 hv' z) ((m _).1 hl' z)
        have he := (Uw z).mul_mem ((Uw z).mul_mem hA ((m _).1 e z)) ((Uw z).inv_mem hB)
        convert he using 1
        simp only [map_mul, map_inv]; group
      · have hA : atW D z a1.out ∈ Uw z := by
          rw [ea, map_mul, map_mul, h1 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hu z) ((m _).1 hk z)
        have hB : atW D z b1.out ∈ Uw z := by
          rw [eb, map_mul, map_mul, h1 z hz, mul_one]; exact (Uw z).mul_mem ((m _).1 hv z) ((m _).1 hl z)
        rw [map_mul, map_inv]; exact (Uw z).mul_mem ((Uw z).inv_mem hA) hB
    have h' : a1 = b1 := by rw [← a1.out_eq', ← b1.out_eq', QuotientGroup.eq]; exact hd
    subst h'
    have h'' : a2 = b2 := by
      rw [← a2.out_eq', ← b2.out_eq', QuotientGroup.eq]
      convert e using 1
      simp only; group
    rw [h'']
  · intro c hc
    simp only [Set.Finite.mem_toFinset] at hc
    obtain ⟨u, rfl⟩ := hc
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * t1)
    refine ⟨(((u.1 * t1 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U), ((k.1⁻¹ * t2 : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)), ?_, ?_⟩
    · simp only [Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨u, rfl⟩, ⟨k⁻¹, rfl⟩⟩
    · obtain ⟨k2, hk2⟩ := QuotientGroup.mk_out_eq_mul U (k.1⁻¹ * t2)
      show _ = ((u.1 * (t1 * t2) : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U)
      simp only [hk, hk2]
      rw [show u.1 * t1 * k.1 * (k.1⁻¹ * t2 * k2.1) = u.1 * (t1 * t2) * k2.1 by group]
      exact QuotientGroup.mk_mul_of_mem _ k2.2
  · rintro ⟨c1, c2⟩ hc
    rw [mul_assoc]
    exact hinv _ _ (Quotient.out_eq' _).symm

theorem localHeckeResCorIdentity_ex {x : LocalCorrespondence.LF} {n : ℕ} (τ : LocalCorrespondence.Irr x n) (K : Subgroup (GL (Fin n) x.K))
    (ho : IsOpen (K : Set (GL (Fin n) x.K))) (hc : IsCompact (K : Set (GL (Fin n) x.K))) (t : GL (Fin n) x.K) :
    ∃ T, IsLocalHeckeOperator τ K t T := by
  have hf := ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite_loc K ho hc t
  let T0 : τ.V →ₗ[ℂ] τ.V := ∑ c ∈ hf.toFinset, τ.π c.out
  have mem : ∀ v : τ.V, v ∈ ArtinGalois.CohomologicalHeckeSystems.Fix τ K ↔ ∀ g ∈ K, τ.π g v = v := by
    intro v; simp [ArtinGalois.CohomologicalHeckeSystems.Fix, Submodule.mem_iInf, sub_eq_zero]
  refine ⟨LinearMap.restrict T0 (p := ArtinGalois.CohomologicalHeckeSystems.Fix τ K) (q := ArtinGalois.CohomologicalHeckeSystems.Fix τ K) fun v hv => ?_, fun v => ?_⟩
  · rw [mem] at hv ⊢
    intro g hg
    simp only [T0, LinearMap.sum_apply, map_sum]
    have step : ∀ (k : K) (c : GL (Fin n) x.K ⧸ K), τ.π k.1 (τ.π c.out v) = τ.π (k • c).out v := by
      intro k c
      obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul K (k.1 * c.out)
      have e : k • c = ((k.1 * c.out : GL (Fin n) x.K) : GL (Fin n) x.K ⧸ K) := by
        conv_lhs => rw [← c.out_eq']
        rfl
      rw [e, hk', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hv _ k'.2]
    refine Finset.sum_nbij' (fun c => (⟨g, hg⟩ : K) • c) (fun c => (⟨g, hg⟩ : K)⁻¹ • c) ?_ ?_
      (fun c _ => inv_smul_smul _ c) (fun c _ => smul_inv_smul _ c) fun c _ => step ⟨g, hg⟩ c
    · intro c hc'
      simp only [Set.Finite.mem_toFinset] at hc' ⊢
      exact (MulAction.mapsTo_smul_orbit _ _) hc'
    · intro c hc'
      simp only [Set.Finite.mem_toFinset] at hc' ⊢
      exact (MulAction.mapsTo_smul_orbit _ _) hc'
  · rw [LinearMap.coe_restrict_apply, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp [T0, LinearMap.sum_apply]

end ArtinGaloisProofs.DoubleCosetDisjointPlaces
