import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSums

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem comp_mem_jacobianHom {T T' T'' : ThetaVarietyData k Ω} {u : ZarhinThetaJacobians.ThetaQuotientGroup T' →+ ZarhinThetaJacobians.ThetaQuotientGroup T''} {w : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T'}
    (hu : u ∈ ZarhinThetaJacobians.Hom k T' T'') (hw : w ∈ ZarhinThetaJacobians.Hom k T T') : u.comp w ∈ ZarhinThetaJacobians.Hom k T T'' := by
  intro X X'' hX
  obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (w (ZarhinThetaJacobians.cl T X))
  have hY' : w (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' Y := hY.symm
  have hu' : u (ZarhinThetaJacobians.cl T' Y) = ZarhinThetaJacobians.cl T'' X'' := by rw [← hY', ← hX]; rfl
  obtain ⟨w1, w2⟩ := hw X Y hY'
  obtain ⟨u1, u2⟩ := hu Y X'' hu'
  refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
  · show u (w _) = _; rw [w1 σ hσ, u1 σ hσ]
  · show u (w _) = _; rw [w2 s hs, u2 s hs]

theorem place_push_push {C : Cv k Ω} (a b : C.F ≃ₐ[Ω] C.F) (V : C.CurvePlace₂) :
    B.HPlace.push (ka a) (B.HPlace.push (ka b) V) = B.HPlace.push (ka (a * b)) V := by
  apply Subtype.ext
  ext x
  have e : (a * b).symm x = b.symm (a.symm x) := by
    apply (a * b).injective; simp [AlgEquiv.mul_apply]
  simp [B.HPlace.push, ka, ValuationSubring.mem_comap, e]

theorem degreeZeroDivisorPushHom_mul {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (a b : C.F ≃ₐ[Ω] C.F)
    (X : T.M) : DegreeZeroDivisorPushHom i (ka a) (DegreeZeroDivisorPushHom i (ka b) X) = DegreeZeroDivisorPushHom i (ka (a * b)) X := by
  apply i.injective; apply Subtype.ext
  rw [degreeZeroDivisorPushHom_spec, degreeZeroDivisorPushHom_spec, degreeZeroDivisorPushHom_spec]
  have h : B.HPlace.push (ka a) ∘ B.HPlace.push (ka b) = B.HPlace.push (ka (a * b)) :=
    funext fun V => place_push_push a b V
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, h]

def WeightedJacobianSum {C : Cv k Ω} {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) {G : Type} [Group G] [Fintype G]
    (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ε : G → ℤ) : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T :=
  ∑ g, ε g • JacobianPushHom hJ (ka (ρ g))

theorem jacobianPushHom_comp {C : Cv k Ω} {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω}
    {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ} {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i)
    (a b : C.F ≃ₐ[Ω] C.F) (x : ZarhinThetaJacobians.ThetaQuotientGroup T) :
    JacobianPushHom hJ (ka a) (JacobianPushHom hJ (ka b) x) = JacobianPushHom hJ (ka (a * b)) x := by
  induction x using QuotientAddGroup.induction_on with
  | H X =>
    show JacobianPushHom hJ (ka a) (JacobianPushHom hJ (ka b) (ZarhinThetaJacobians.cl T X)) = JacobianPushHom hJ (ka (a * b)) (ZarhinThetaJacobians.cl T X)
    rw [jacobianPushHom_cl, jacobianPushHom_cl, jacobianPushHom_cl, degreeZeroDivisorPushHom_mul]

theorem equivariant_hom_groupRing_action (hInducedJacobianMapProperty : InducedJacobianMapProperty) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C C' : Cv k Ω}
    (hC : C.IsCurveModelWithThetaCharacteristic) {T : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) (hT : T.IsThetaVariety p k C.g)
    {T' : ThetaVarietyData k Ω} {i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)}
    {G G' : Type} [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G') (hAu : ∀ g, ρ g ∈ RationalAutomorphisms k C) (ε : G → ℤ)
    (hcomm : ∀ a b : G, a * b = b * a)
    (hconv : ∀ g : G, ∑ g' : G, ε g' * ε (g'⁻¹ * g) = Fintype.card G * ε g)
    (u : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (hu : u ∈ ZarhinThetaJacobians.Hom k T T')
    (hequ : ∀ (g : G) (X X₁ : T.M) (Y Y₁ : T'.M),
      (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
      (i' Y₁ : C'.Dv) = B.HDiv.push (ka (ρ' (φ g))) (i' Y : C'.Dv) →
      u (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' Y → u (ZarhinThetaJacobians.cl T X₁) = ZarhinThetaJacobians.cl T' Y₁)
    {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (w : n → ℚ_[l])
    (hnz : u (WeightedJacobianSum hJ ρ ε (ι₀ w)) ≠ 0) :
    ∃ v, IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v ∧ IsNonTorsionHom T T' v := by
  set eT := WeightedJacobianSum hJ ρ ε with heT
  have hHomg : ∀ g, JacobianPushHom hJ (ka (ρ g)) ∈ ZarhinThetaJacobians.Hom k T T := fun g =>
    (hInducedJacobianMapProperty p k k Ω hp hU C hC.1 hC T Φ d η i hJ hT (ρ g) (hAu g) (DegreeZeroDivisorPushHom i (ka (ρ g)))
      (DegreeZeroDivisorPushHom i (ka (ρ g)⁻¹)) (JacobianPushHom hJ (ka (ρ g))) (JacobianPushHom hJ (ka (ρ g)⁻¹))
      (degreeZeroDivisorPushHom_spec i _) (degreeZeroDivisorPushHom_spec i _) (jacobianPushHom_cl hJ _) (jacobianPushHom_cl hJ _)).1.1
  have hHomE : eT ∈ ZarhinThetaJacobians.Hom k T T := by
    rw [heT]; unfold WeightedJacobianSum
    exact Finset.sum_induction _ (· ∈ ZarhinThetaJacobians.Hom k T T) (fun _ _ h1 h2 => ClassMapAdditivity.hom_add hT h1 h2)
      (ClassMapAdditivity.hom_zero T hT) (fun g _ => ClassMapAdditivity.hom_zsmul hT (hHomg g) (ε g))
  have hE : ∀ x, eT x = ∑ g, ε g • JacobianPushHom hJ (ka (ρ g)) x := fun x => by
    rw [heT]; unfold WeightedJacobianSum; rw [AddMonoidHom.finset_sum_apply]; rfl
  have hcommE : ∀ g x, eT (JacobianPushHom hJ (ka (ρ g)) x) = JacobianPushHom hJ (ka (ρ g)) (eT x) := by
    intro g x
    rw [hE, hE, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_zsmul, jacobianPushHom_comp, jacobianPushHom_comp, ← map_mul, ← map_mul, hcomm]
  have hEE : ∀ x, eT (eT x) = (Fintype.card G : ℤ) • eT x := by
    intro x
    set U : G → ZarhinThetaJacobians.ThetaQuotientGroup T := fun g => JacobianPushHom hJ (ka (ρ g)) x with hU
    have sA : eT (eT x) = ∑ h, ∑ g, (ε h * ε g) • U (h * g) := by
      rw [hE (eT x), hE x]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_zsmul, jacobianPushHom_comp, ← map_mul, smul_smul]
    have sB : ∀ h, (∑ g, (ε h * ε g) • U (h * g)) = ∑ x', (ε h * ε (h⁻¹ * x')) • U x' := fun h =>
      Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => by simp)
    rw [sA]
    simp_rw [sB]
    rw [Finset.sum_comm, hE x, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.sum_smul, hconv, smul_smul]
  refine ⟨u.comp eT, ⟨comp_mem_jacobianHom hu hHomE, ?_, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hnz
    have := congrArg (fun f : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T' => f (ι₀ w)) h0
    simpa using this
  · intro g X X₁ Y Y₁ hX₁ hY₁ hv
    obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (eT (ZarhinThetaJacobians.cl T X))
    have hZ' : eT (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T Z := hZ.symm
    have huZ : u (ZarhinThetaJacobians.cl T Z) = ZarhinThetaJacobians.cl T' Y := by rw [← hZ']; exact hv
    have hX₁' := degreeZeroDivisorPushHom_eq i _ X X₁ hX₁
    show u (eT (ZarhinThetaJacobians.cl T X₁)) = ZarhinThetaJacobians.cl T' Y₁
    rw [hX₁', ← jacobianPushHom_cl hJ, hcommE, hZ', jacobianPushHom_cl]
    exact hequ g Z _ Y Y₁ (degreeZeroDivisorPushHom_spec i _ Z) hY₁ huZ
  · intro X Xs hXs
    have h1 : ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) = eT (ZarhinThetaJacobians.cl T X) := by
      rw [quotientClass_sum, hE]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [show ZarhinThetaJacobians.cl T (ε g • Xs g) = ε g • ZarhinThetaJacobians.cl T (Xs g) from QuotientAddGroup.mk_zsmul _ _ _,
        degreeZeroDivisorPushHom_eq i _ X (Xs g) (hXs g), ← jacobianPushHom_cl hJ]
    show u (eT (ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g))) = Fintype.card G • u (eT (ZarhinThetaJacobians.cl T X))
    rw [h1, hEE, map_zsmul, natCast_zsmul]
  · intro m hm
    set w' : n → ℚ_[l] := (m : ℚ_[l])⁻¹ • w with hw'
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (ι₀ w')
    refine ⟨a, ?_⟩
    have hm' : (m : ℚ_[l]) ≠ 0 := by exact_mod_cast hm
    have hw : ι₀ w = m • ι₀ w' := by
      rw [← map_zsmul]; congr 1; funext j
      simp only [hw', Pi.smul_apply, smul_eq_mul, zsmul_eq_mul]
      field_simp
    show m • u (eT (QuotientAddGroup.mk a)) ≠ 0
    rw [ha, ← map_zsmul, ← map_zsmul, ← hw]
    exact hnz

end W

end PadicSections.G.Mv
