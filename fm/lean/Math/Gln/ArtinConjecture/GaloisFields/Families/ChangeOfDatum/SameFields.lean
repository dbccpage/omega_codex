import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.PlacesBelow

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam

theorem liesOver_unique_above_of_eq {A A' : Fld} [NumberField A] [NumberField A'] (h : A = A') {v' : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (hv : PlaceLiesAbove v' v) : ∀ {v'' : RamanujanSelberg.Pl A'}, PlaceLiesAbove v'' v → v'' = v' := by
  subst h
  obtain ⟨P, _, h1, h2⟩ := hv
  rintro v'' ⟨Q, _, k1, k2⟩
  exact HeightOneSpectrum.ext (by rw [← k1, k2, ← h2, h1])

theorem liesOver_unique_below_of_eq {A A' : Fld} [NumberField A] [NumberField A'] (h : A = A') {v' : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (hv : PlaceLiesAbove v' v) : ∀ {v'' : RamanujanSelberg.Pl A}, PlaceLiesAbove v' v'' → v'' = v := by
  subst h
  obtain ⟨P, _, h1, h2⟩ := hv
  rintro v'' ⟨Q, _, k1, k2⟩
  exact HeightOneSpectrum.ext (by rw [← k2, k1, ← h1, h2])

theorem liesOver_self {A : Fld} [NumberField A] (v : RamanujanSelberg.Pl A) : PlaceLiesAbove v v := by
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over v
  exact ⟨P, hP, e, e⟩

theorem exists_liesOver_of_eq {A A' : Fld} [NumberField A] [NumberField A'] (h : A = A') (v : RamanujanSelberg.Pl A) : ∃ v' : RamanujanSelberg.Pl A', PlaceLiesAbove v' v := by
  subst h; exact ⟨v, liesOver_self v⟩

theorem loc {A A' : Fld} [NumberField A] [NumberField A'] (h : A = A') (hle : A ≤ A') {v' : RamanujanSelberg.Pl A'} {v : RamanujanSelberg.Pl A}
    (hv : PlaceLiesAbove v' v) : ∃ (e : LocalCorrespondence.Ext (lf v) (lf v')) (θ : (v'.adicCompletionIntegers A')ˣ ≃* (v.adicCompletionIntegers A)ˣ),
      EOv hle e ∧ ∀ x : (v'.adicCompletionIntegers A')ˣ, e.nm ((x : v'.adicCompletionIntegers A') : v'.adicCompletion A') =
        ((θ x : v.adicCompletionIntegers A) : v.adicCompletion A) := by
  subst h
  obtain rfl : v = v' := liesOver_unique_above_of_eq rfl hv (liesOver_self v)
  refine ⟨⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩, MulEquiv.refl _, fun _ => rfl, fun x => ?_⟩
  have h : (RingHom.id (v.adicCompletion A)).toAlgebra = Algebra.id (v.adicCompletion A) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  show @Algebra.norm (v.adicCompletion A) (v.adicCompletion A) _ _ (RingHom.id (v.adicCompletion A)).toAlgebra _ = _
  rw [h, Algebra.norm_self]
  rfl

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable [CanP] {B : Base} {D D' : Datum B}

theorem rho_bij (L : DatumLiesOver D D') (hF : D'.F = D.F) : Function.Bijective L.ρ := by
  obtain ⟨n, h1, h2, -⟩ := L.hR.exists
  refine ⟨fun i j e => ?_, fun i => ?_⟩
  · have := liesOver_unique_above_of_eq hF.symm (e ▸ (h1 i).1) (h1 j).1
    exact (congrArg Prod.fst (D'.hq (a₁ := (j, n)) (a₂ := (i, n)) this)).symm
  · obtain ⟨v', hv'⟩ := exists_liesOver_of_eq hF.symm (D.q i n)
    obtain ⟨i', hi', -⟩ := h2 i v' hv'
    exact ⟨i', hi'⟩

theorem nu_bij (L : DatumLiesOver D D') (hF : D'.F = D.F) : Function.Bijective L.ν := by
  obtain ⟨hρi, hρs⟩ := rho_bij L hF
  have hex : ∀ v : D.P, ∃ v' : D'.P, PlaceLiesAbove v'.1 v.1 := fun v => by
    obtain ⟨v', hv'⟩ := exists_liesOver_of_eq hF.symm v.1
    exact ⟨⟨v', (L.hP v').2 ⟨v.1, v.2, hv'⟩⟩, hv'⟩
  choose σ hσ using hex
  have σb : Function.Bijective σ := ⟨fun a b e => Subtype.ext (liesOver_unique_below_of_eq hF.symm (hσ b) (e ▸ hσ a)), fun v' => by
    obtain ⟨v, hv, ho⟩ := (L.hP v'.1).1 v'.2
    exact ⟨⟨v, hv⟩, Subtype.ext (liesOver_unique_above_of_eq hF.symm ho (hσ ⟨v, hv⟩))⟩⟩
  choose e θ he hθ using fun v : D.P => loc hF.symm L.hF (hσ v)
  let Φ : (∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) →* (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) :=
    { toFun := fun a v => θ v (a (σ v))
      map_one' := funext fun v => map_one _
      map_mul' := fun a b => funext fun v => map_mul _ _ _ }
  have Φb : Function.Bijective Φ := by
    refine ⟨fun a b h => funext fun v' => ?_, fun b => ?_⟩
    · obtain ⟨v, rfl⟩ := σb.2 v'
      exact (θ v).injective (congrFun h v)
    · choose τ hτ using σb.2
      refine ⟨fun v' => cast (congrArg (fun w : D'.P => (w.1.adicCompletionIntegers D'.F)ˣ) (hτ v'))
        ((θ (τ v')).symm (b (τ v'))), funext fun v => ?_⟩
      have key : ∀ w, ∀ (hw : σ w = σ v), θ v (cast (congrArg (fun w : D'.P => (w.1.adicCompletionIntegers D'.F)ˣ) hw)
          ((θ w).symm (b w))) = b v := by
        intro w hw
        obtain rfl := σb.1 hw
        simp
      exact key _ (hτ (σ v))
  have P_fin : Finite D'.P := ArtinGaloisProofs.f6_65.P_finite
  have := Fintype.ofFinite D'.P
  have hW : ∀ a, L.ν (QuotientGroup.mk a, 1) = (QuotientGroup.mk (Φ a), 1) := by
    let f1 : (∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) →* WeightGroup D × Dg D :=
      L.ν.comp ((MonoidHom.inl _ _).comp (QuotientGroup.mk' _))
    let f2 : (∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) →* WeightGroup D × Dg D :=
      (MonoidHom.inl _ _).comp ((QuotientGroup.mk' _).comp Φ)
    have : f1 = f2 := MonoidHom.pi_ext fun v' x' => by
      obtain ⟨v, rfl⟩ := σb.2 v'
      have h := L.νW (σ v) v (e v) (he v) x' (θ v x') (hθ v x')
      refine h.trans (Prod.ext (congrArg QuotientGroup.mk (funext fun w => ?_)) rfl)
      show atv v (θ v x') w = Φ (Pi.mulSingle (σ v) x') w
      rcases eq_or_ne w v with rfl | hw
      · simp [atv, Φ]
      · simp [atv, Φ, hw, σb.1.ne hw]
    exact fun a => DFunLike.congr_fun this a
  let ρe := Equiv.ofBijective _ ⟨hρi, hρs⟩
  have hD : ∀ z : Fin D'.r → ℤ_[B.p],
      L.ν (1, Multiplicative.ofAdd z) = (1, Multiplicative.ofAdd fun i => z (ρe.symm i)) := fun z => by
    rw [L.νD z]
    refine Prod.ext rfl (congrArg Multiplicative.ofAdd (funext fun i => ?_))
    have : (Finset.univ.filter fun i' => L.ρ i' = i) = {ρe.symm i} := Finset.ext fun i' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Equiv.eq_symm_apply]; rfl
    rw [this, Finset.sum_singleton]
  have tor : ∀ a, Φ a ∈ CommGroup.torsion _ ↔ a ∈ CommGroup.torsion (∀ v : D'.P, (v.1.adicCompletionIntegers D'.F)ˣ) :=
    fun a => by simp only [CommGroup.mem_torsion]; exact Φb.1.isOfFinOrder_iff (f := Φ)
  have hν : ∀ a z, L.ν (QuotientGroup.mk a, Multiplicative.ofAdd z) =
      (QuotientGroup.mk (Φ a), Multiplicative.ofAdd fun i => z (ρe.symm i)) := fun a z => by
    have : ((QuotientGroup.mk a, Multiplicative.ofAdd z) : WeightGroup D' × Dg D') =
        (QuotientGroup.mk a, 1) * (1, Multiplicative.ofAdd z) := Prod.ext (mul_one _).symm (one_mul _).symm
    rw [this, map_mul, hW, hD]
    exact Prod.ext (mul_one _) (one_mul _)
  refine ⟨(injective_iff_map_eq_one L.ν).2 fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨a, z⟩ := g
    induction a using QuotientGroup.induction_on with
    | H a =>
      have h := (hν a (Multiplicative.toAdd z)).symm.trans hg
      have h1 := (QuotientGroup.eq_one_iff _).1 (congrArg Prod.fst h)
      refine Prod.ext ((QuotientGroup.eq_one_iff a).2 ((tor a).1 h1)) ?_
      have h2 := congrArg Multiplicative.toAdd (congrArg Prod.snd h)
      exact Multiplicative.toAdd.injective (funext fun i' => by simpa using congrFun h2 (ρe i'))
  · obtain ⟨b, z⟩ := g
    induction b using QuotientGroup.induction_on with
    | H b =>
      obtain ⟨a, rfl⟩ := Φb.2 b
      refine ⟨(QuotientGroup.mk a, Multiplicative.ofAdd fun i' => Multiplicative.toAdd z (ρe i')), ?_⟩
      rw [hν]
      exact Prod.ext rfl (congrArg Multiplicative.ofAdd (funext fun i => by
        show Multiplicative.toAdd z (ρe (ρe.symm i)) = _
        rw [Equiv.apply_symm_apply]; rfl))

theorem nu_inv (L : DatumLiesOver D D') (hF : D'.F = D.F) :
    ∃ ψ : WeightGroup D × Dg D →* WeightGroup D' × Dg D', Continuous ψ ∧ (∀ g, ψ (L.ν g) = g) ∧ ∀ g, L.ν (ψ g) = g := by
  have i1 := (ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D').1
  have i2 := (ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D).1
  have c1 : CompactSpace (WeightGroup D') := i1.compactSpace
  have g2 : IsTopologicalGroup (WeightGroup D) := i2.isTopologicalGroup
  have t2 : TotallyDisconnectedSpace (WeightGroup D) := i2.totallyDisconnectedSpace
  have h2 : T2Space (WeightGroup D) := IsTopologicalGroup.t2Space_iff_one_closed.2 (by
    rw [← connectedComponent_eq_singleton (1 : WeightGroup D)]
    exact isClosed_connectedComponent)
  have h3 : T2Space (WeightGroup D × Dg D) := Prod.t2Space
  let E := MulEquiv.ofBijective L.ν (nu_bij L hF)
  have hc : Continuous E.toEquiv := L.cont
  exact ⟨E.symm.toMonoidHom, Continuous.continuous_symm_of_equiv_compact_to_t2 hc, E.symm_apply_apply,
    E.apply_symm_apply⟩

theorem sm_bijective_of_field_eq (L : DatumLiesOver D D') (c : Coef B) (hF : D'.F = D.F) : Function.Bijective (L.sm c) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := nu_inv L hF
  refine Function.bijective_iff_has_inverse.2 ⟨ArtinSoluble.Iwasawa.push c.O ⟨ψ, hψ⟩, fun x => ?_, fun x => ?_⟩
  · show ArtinSoluble.Iwasawa.push c.O ⟨ψ, hψ⟩ (ArtinSoluble.Iwasawa.push c.O ⟨L.ν, L.cont⟩ (ArtinSoluble.Iwasawa.mapCoeff _ _ x)) = x
    rw [ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.push_push,
      show ContinuousMonoidHom.comp ⟨ψ, hψ⟩ ⟨L.ν, L.cont⟩ = ContinuousMonoidHom.id _ from ContinuousMonoidHom.ext h1,
      ArtinSoluble.Iwasawa.push_id]
  · show ArtinSoluble.Iwasawa.push c.O ⟨L.ν, L.cont⟩ (ArtinSoluble.Iwasawa.mapCoeff _ _ (ArtinSoluble.Iwasawa.push c.O ⟨ψ, hψ⟩ x)) = x
    rw [ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.push_push,
      show ContinuousMonoidHom.comp ⟨L.ν, L.cont⟩ ⟨ψ, hψ⟩ = ContinuousMonoidHom.id _ from ContinuousMonoidHom.ext h2,
      ArtinSoluble.Iwasawa.push_id]

end ArtinGaloisProofs.F9_two
