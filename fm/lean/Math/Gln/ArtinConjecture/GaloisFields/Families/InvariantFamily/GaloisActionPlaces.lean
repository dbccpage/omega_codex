import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.EisensteinPolynomial
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal)

variable {B : Base} {D : Datum B}

theorem map_K_eq {g : AbsGaloisRat} (hg : GalK D g) : D.K.toSubalgebra.toSubmodule.map g.toLinearMap = D.K.toSubalgebra.toSubmodule := by
  have : FiniteDimensional ℚ D.K.toSubalgebra.toSubmodule := inferInstanceAs (FiniteDimensional ℚ D.K)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x, hx, rfl⟩
    exact hg.2 x hx
  · exact ((Submodule.equivMapOfInjective g.toLinearMap g.injective _).finrank_eq).symm

theorem galK_inv {g : AbsGaloisRat} (hg : GalK D g) : GalK D g⁻¹ := by
  refine ⟨(Gal D.F).inv_mem hg.1, fun x hx => ?_⟩
  have h : x ∈ D.K.toSubalgebra.toSubmodule.map g.toLinearMap := by rw [map_K_eq hg]; exact hx
  obtain ⟨y, hy, rfl⟩ := h
  show g.symm (g y) ∈ D.K
  rw [AlgEquiv.symm_apply_apply]; exact hy

theorem conj_mem {g s : AbsGaloisRat} (hg : GalK D g) (hs : s ∈ Gal D.K) : g * s * g⁻¹ ∈ Gal D.K := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at hs ⊢
  intro x hx
  show g (s (g⁻¹ x)) = x
  rw [hs _ ((galK_inv hg).2 x hx)]
  exact g.apply_symm_apply x

theorem under_smul {K : Fld} {t : AbsGaloisRat} (ht : t ∈ Gal K) (Q : Ideal Zb) : (t • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  rw [Gal, IntermediateField.mem_fixingSubgroup_iff] at ht
  ext x
  simp only [Ideal.mem_comap, Ideal.under]
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have e : t⁻¹ • algebraMap (𝓞 K) Zb x = algebraMap (𝓞 K) Zb x := by
    apply RingOfIntegers.ext
    show t.symm ((x : K) : Qb) = ((x : K) : Qb)
    rw [AlgEquiv.symm_apply_eq]
    exact (ht _ (x : K).2).symm
  rw [e]

theorem mv_unique {g : AbsGaloisRat} (hg : GalK D g) {w w' w'' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') (h' : MapsPlaceTo₅ D g w w'') : w' = w'' := by
  obtain ⟨P, hP, e1, e2⟩ := h
  obtain ⟨P', hP', e1', e2'⟩ := h'
  haveI := hP
  haveI := hP'
  obtain ⟨s, hs, rfl⟩ := CharactersWithLocalConditions.trans_primes D.K P P' (e1.trans e1'.symm)
  refine HeightOneSpectrum.ext ?_
  rw [← e2, ← e2', show g • (s • P) = (g * s * g⁻¹) • (g • P) by rw [smul_smul, smul_smul, inv_mul_cancel_right],
    under_smul (conj_mem hg hs)]

theorem mv_exists (g : AbsGaloisRat) (w : RamanujanSelberg.Pl D.K) : ∃ w', MapsPlaceTo₅ D g w w' := by
  obtain ⟨P, hP, e⟩ := ArtinGaloisProofs.F8E_pol.exists_lies w
  haveI := hP
  have hne : g • P ≠ ⊥ := by
    intro h
    apply w.ne_bot
    have : P = ⊥ := by rw [← inv_smul_smul g P, h, Ideal.pointwise_smul_def]; exact Ideal.map_bot
    rw [← e, this]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 D.K) Zb)
  have hm : (g • P).IsMaximal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ Zb g)
  haveI := hm
  refine ⟨⟨(g • P).under (𝓞 D.K), inferInstance, ?_⟩, P, hP, e, rfl⟩
  exact fun h => hne (Ideal.eq_bot_of_comap_eq_bot h)

theorem mvF_eq_of_mv {g : AbsGaloisRat} (hg : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') : mvF (D := D) g w = w' :=
  mv_unique hg (Classical.epsilon_spec (p := fun w'' => MapsPlaceTo₅ D g w w'') ⟨w', h⟩) h

theorem mv_symm {g : AbsGaloisRat} {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') : MapsPlaceTo₅ D g⁻¹ w' w := by
  obtain ⟨P, hP, e1, e2⟩ := h
  refine ⟨g • P, ?_, e2, by rw [inv_smul_smul, e1]⟩
  haveI := hP
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ Zb g)

theorem tendsto_mvF {g : AbsGaloisRat} (hg : GalK D g) : Tendsto (mvF (D := D) g) cofinite cofinite := by
  refine Function.Injective.tendsto_cofinite fun a b hab => ?_
  have ha := Classical.epsilon_spec (mv_exists (D := D) g a)
  have hb := Classical.epsilon_spec (mv_exists (D := D) g b)
  change Classical.epsilon _ = Classical.epsilon _ at hab
  rw [hab] at ha
  exact mv_unique (galK_inv hg) (mv_symm ha) (mv_symm hb)

theorem mv_absNorm {g : AbsGaloisRat} (hg : GalK D g) {w w' : RamanujanSelberg.Pl D.K} (h : MapsPlaceTo₅ D g w w') :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by
  obtain ⟨P, hP, e1, e2⟩ := h
  let σ : D.K ≃+* D.K :=
    { toFun := fun x => ⟨g x, hg.2 x x.2⟩
      invFun := fun x => ⟨g⁻¹ x, (galK_inv hg).2 x x.2⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul g (x : Qb) y)
      map_add' := fun x y => Subtype.ext (map_add g (x : Qb) y) }
  let τ : 𝓞 D.K ≃+* 𝓞 D.K := RingOfIntegers.mapRingEquiv σ
  have e : w'.asIdeal = w.asIdeal.map (τ : 𝓞 D.K →+* 𝓞 D.K) := by
    rw [← e1, ← e2]
    ext x
    rw [Ideal.mem_map_iff_of_surjective (τ : 𝓞 D.K →+* 𝓞 D.K) τ.surjective]
    simp only [Ideal.under, Ideal.mem_comap]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have k : ∀ y, g⁻¹ • algebraMap (𝓞 D.K) Zb y = algebraMap (𝓞 D.K) Zb (τ.symm y) := fun y => rfl
    rw [k]
    exact ⟨fun hx => ⟨_, hx, τ.apply_symm_apply x⟩, by rintro ⟨y, hy, rfl⟩; exact (τ.symm_apply_apply y).symm ▸ hy⟩
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv w.asIdeal w'.asIdeal τ e).toEquiv).symm

end ArtinGaloisProofs.f2_22
