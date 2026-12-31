import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.DegreesLevelPoints
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.QuadraticOrderIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.TorsionRigidity
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.AttachedIsogenyUniqueness
open ModularityOverCMFields.LevelSubgroupIntegrality MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp orderActionOnPoints)
open MiddleDegreeVanishing.SG.Lvc _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {L : SplitPlaceIdempotents₂ D.O D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem exists_mem_level_rel_of_mid {i : Lev D} {p p' : InfiniteLevelPoint₃ D s} {α : Hom p.X p'.X} (h : MiddleDegreeVanishing.SG.Lvc.Mid i p p' α) :
    ∃ a ∈ i.K, Rel a p p' ∧ ∀ y, Hom.app α _ (p.μ.η (a • y)) = p'.μ.η y := by
  obtain ⟨hα, l, q, a1, a2⟩ := h
  have q' : cl _ (invertible_tensorPower p.inv i.t) = cl _ (invertible_tensorPower (invertible_pullback (Hom.m α) p'.inv) i.t) := by
    rw [cl_tensorPower p.inv, cl_tensorPower (invertible_pullback _ p'.inv), cl_pullback₂ _ p'.inv, ← map_nsmul, q]
  obtain ⟨ε⟩ := cl_eq.1 q'
  obtain ⟨A, hA⟩ := exists_A D.Λ ((Hom.app α _).comp p.μ.η) p'.μ.η (fun b x => orderActionOnPoints p'.i b x)
    (fun y => (map_eq_zero_iff _ (app_inj α _)).trans (p.μ.ker y)) p'.μ.ker
    (fun b y => (congrArg (Hom.app α _) (p.μ.lin b y)).trans (app_orderActionOnPoints l b _)) p'.μ.lin
    (fun y => by
      obtain ⟨m, hm, hy⟩ := D.tors y
      obtain ⟨x, hx⟩ := app_surj α _ (p'.μ.η y)
      obtain ⟨z, rfl⟩ := p.μ.surj x m hm (app_inj α _ (by rw [map_nsmul, hx, eta_tors _ hy, map_zero]))
      exact ⟨z, hx⟩)
    (fun z => by
      obtain ⟨m, hm, hz⟩ := D.tors z
      exact p'.μ.surj _ m hm (by rw [← map_nsmul, AddMonoidHom.comp_apply, (p.μ.ker _).2 hz, map_zero]))
  simp only [AddMonoidHom.comp_apply] at hA
  obtain ⟨ζ, hζ, hw⟩ := p.μ.weil
  obtain ⟨ζ', hζ', hw'⟩ := p'.μ.weil
  obtain ⟨v, hv⟩ := exists_u ζ ζ' hζ hζ'
  obtain ⟨δ, d1, d2⟩ := D.G_full A v fun m y y' z z' hm hy hy' e e' => by
    rw [hA] at e e'
    have t1 : ∀ {y z}, m • y ∈ D.Λ → Hom.app α _ (p.μ.η z) = p'.μ.η y → m • p.μ.η z = 0 := fun hy e =>
      app_inj α _ (by rw [map_nsmul, e, eta_tors _ hy, map_zero])
    have t2 : ∀ {z}, m • p.μ.η z = 0 → m • z ∈ D.Λ := fun hz => by rwa [← map_nsmul, p.μ.ker] at hz
    have w := hw' m y y' hm hy hy'
    rw [← e, ← e', ← hv] at w
    have := (_root_.UnitaryShimuraModels.Lvc.W.existsUnique_weilPairing_value p.inv hm (t1 hy e) (t1 hy' e')).unique (hw m z z' hm (t2 (t1 hy e)) (t2 (t1 hy' e')))
      (_root_.UnitaryShimuraModels.Lvc.W.weilPairing_of_tensorPower_iso (invertible_pullback _ p'.inv) p.inv hm (t_pos i) ε (t1 hy e) (t1 hy' e') (_root_.UnitaryShimuraModels.Lvc.W.pb α (t1 hy e) w))
    have := hζ (Units.ext this)
    rw [one_mul] at this
    exact this
  have fix : ∀ y, Hom.app α _ (p.μ.η y) = p'.μ.η y → δ • y - y ∈ D.Λ := fun y e =>
    (Submodule.Quotient.eq _).1 ((d2 y).trans ((hA y y).2 e))
  refine ⟨δ, ⟨d1, fun j => fix _ (a1 j), fun j => fix _ (a2 j)⟩, ⟨1, i.t, i.t, α, one_pos, t_pos i, t_pos i, l, ?_,
    fun y => ?_⟩, fun y => (hA _ _).1 (d2 y).symm⟩
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower p.inv _), q']
  · rw [one_smul]; exact (hA _ _).1 (d2 y).symm


omit [IsAlgClosed Ω] [CharZero Ω] in
theorem mid_of {i : Lev D} {p q : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X} {ϑ : Hom q.X u.X}
    {ϑi : Hom u.X q.X} (hθ : MiddleDegreeVanishing.HeckeCorrespondence.IsLevelImageBy i p u θ) (hϑ : MiddleDegreeVanishing.HeckeCorrespondence.IsLevelImageBy i q u ϑ) (k1 : Hom.comp ϑi ϑ = Hom.id _)
    (k2 : Hom.comp ϑ ϑi = Hom.id _) : MiddleDegreeVanishing.SG.Lvc.Mid i p q (Hom.comp ϑi θ) := by
  have idm : Hom.m (Hom.id u.X) = 𝟙 _ := rfl
  have idm' : Hom.m (Hom.id q.X) = 𝟙 _ := rfl
  haveI : IsIso (Hom.m θ) := hθ.1
  haveI : IsIso (Hom.m ϑi) := ⟨⟨Hom.m ϑ, by rw [← Hom.comp_m, k2, idm], by rw [← Hom.comp_m, k1, idm']⟩⟩
  have hp : pbc (Hom.m θ) (cl u.u.pol u.u.pol_isInvertible) = i.t • cl p.L p.inv :=
    ((lIso_pb_iff_pbc_cl_eq u.u.pol_isInvertible (invertible_tensorPower p.inv _)).1 hθ.2.2.1).trans (cl_tensorPower p.inv _ _)
  have hq : pbc (Hom.m ϑ) (cl u.u.pol u.u.pol_isInvertible) = i.t • cl q.L q.inv :=
    ((lIso_pb_iff_pbc_cl_eq u.u.pol_isInvertible (invertible_tensorPower q.inv _)).1 hϑ.2.2.1).trans (cl_tensorPower q.inv _ _)
  have lv : ∀ y0 (P : u.X.Pt (𝟙 _)), (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1 →
      (q.μ.η y0).1 ≫ Hom.m ϑ = spm (algebraMap Ω Ω) ≫ P.1 → Hom.app (Hom.comp ϑi θ) _ (p.μ.η y0) = q.μ.η y0 :=
    fun y0 P h1 h2 => by
      have e : Hom.app θ _ (p.μ.η y0) = Hom.app ϑ _ (q.μ.η y0) :=
        Subtype.ext (by rw [Hom.app_val, Hom.app_val, h1, h2])
      rw [Hom.comp_app, e, ← Hom.comp_app, k1, app_id]
  refine ⟨by rw [Hom.comp_m]; infer_instance, orderLinear_comp₄ (A := p.toPObj.ob) (B := underlyingSchemeWithAction u) (C := q.toPObj.ob)
    hθ.2.1 (orderLinear_inv hϑ.2.1 k1 k2), ?_, fun j => lv _ _ (hθ.2.2.2.1 j) (hϑ.2.2.2.1 j),
    fun r => lv _ _ (hθ.2.2.2.2 r) (hϑ.2.2.2.2 r)⟩
  rw [← hq, Hom.comp_m, picPullback_comp, Category.assoc, ← Hom.comp_m, k2, idm, Category.comp_id, hp]

theorem app_sub' {R : Type} [CommRing R] {g : ℕ} {X Y : AbS R g} (f f' : Hom X Y) {T : SmallScheme₄} (t : T ⟶ Sp R)
    (x : X.Pt t) : Hom.app (f - f') t x = Hom.app f t x - Hom.app f' t x := by
  show Pt.res Y x.1 x.2 ((f - f' : Hom X Y) : Y.Pt X.f) = _
  rw [AddSubgroup.coe_sub, map_sub]; rfl
theorem smul_rat (γ : D.G) (c : ℚ) (z : D.V) : γ • c • z = c • γ • z :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V γ) c z

theorem attached_isogeny_eq_iff (hRC : RelCalc) (i : Lev D) (p p' q q' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) (φ φ' : Hom u.X u'.X)
    (δ δ' : D.G) (hr : Rel δ p p') (hr' : Rel δ' q q') (hA : IsAttachedIsogeny₂ L.l δ p p' u u' φ)
    (hA' : IsAttachedIsogeny₂ L.l δ' q q' u u' φ') : φ = φ' ↔ ∃ a ∈ i.K, Rel a p q ∧ δ⁻¹ * a * δ' ∈ i.K := by
  unfold RelCalc at hRC
  have R := hRC k D Ω s
  obtain ⟨θ, θ', hθ, hθ', hφ⟩ := hA
  obtain ⟨ϑ, ϑ', hϑ, hϑ', hφ'⟩ := hA'
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨ϑi, k1, k2⟩ := inv_ex ϑ hϑ.1
  obtain ⟨ϑi', l1, l2⟩ := inv_ex ϑ' hϑ'.1
  obtain ⟨a, haK, hra, ha⟩ := exists_mem_level_rel_of_mid (mid_of hθ hϑ k1 k2)
  obtain ⟨b, hbK, hrb, hb⟩ := exists_mem_level_rel_of_mid (mid_of hθ' hϑ' l1 l2)
  have X : ∀ z, Hom.app ϑi' _ (Hom.app φ _ (Hom.app θ _ (p.μ.η z))) = q'.μ.η (b⁻¹ • L.l • δ⁻¹ • z) := fun z => by
    have h1 := hφ (δ⁻¹ • z); rw [smul_inv_smul] at h1
    have h2 := hb (b⁻¹ • L.l • δ⁻¹ • z); rw [smul_inv_smul, Hom.comp_app] at h2
    rw [h1, h2]
  have Y : ∀ z, Hom.app ϑi' _ (Hom.app φ' _ (Hom.app θ _ (p.μ.η z))) = q'.μ.η (L.l • δ'⁻¹ • a⁻¹ • z) := fun z => by
    have h0 : Hom.app θ _ (p.μ.η z) = Hom.app ϑ _ (q.μ.η (a⁻¹ • z)) := by
      have := ha (a⁻¹ • z); rw [smul_inv_smul, Hom.comp_app] at this
      rw [← this, ← Hom.comp_app ϑ ϑi, k2, app_id]
    have h1 := hφ' (δ'⁻¹ • a⁻¹ • z); rw [smul_inv_smul] at h1
    rw [h0, h1, ← Hom.comp_app ϑi' ϑ', l1, app_id]
  have key : δ⁻¹ * a * δ' = b ↔ ∀ z, b⁻¹ • L.l • δ⁻¹ • z - L.l • δ'⁻¹ • a⁻¹ • z ∈ D.Λ := by
    constructor
    · intro h z
      have e : b⁻¹ * δ⁻¹ = δ'⁻¹ * a⁻¹ := by rw [← h]; group
      rw [sc', ← mul_smul, e, mul_smul, sub_self]; exact Submodule.zero_mem _
    · intro h
      have hl0 : L.l ≠ 0 := L.prime.ne_zero
      have h' : ∀ z, (b⁻¹ * δ⁻¹) • z - (δ'⁻¹ * a⁻¹) • z ∈ D.Λ := fun z => by
        have := h ((L.l : ℚ)⁻¹ • z)
        rwa [smul_rat δ⁻¹, nsmul_inv' _ hl0, smul_rat a⁻¹, smul_rat δ'⁻¹, nsmul_inv' _ hl0, ← mul_smul,
          ← mul_smul] at this
      have e := D.G_faith ((b⁻¹ * δ⁻¹) * (δ'⁻¹ * a⁻¹)⁻¹) fun w => by
        have := h' ((δ'⁻¹ * a⁻¹)⁻¹ • w)
        rwa [smul_inv_smul, ← mul_smul] at this
      have e' := congrArg (·⁻¹) (mul_inv_eq_one.1 e)
      simp only [_root_.mul_inv_rev, inv_inv] at e'
      calc δ⁻¹ * a * δ' = δ⁻¹ * (a * δ') := by group
        _ = δ⁻¹ * (δ * b) := by rw [← e']
        _ = b := by group
  constructor
  · rintro rfl
    refine ⟨a, haK, hra, ?_⟩
    rw [key.2 fun z => (q'.μ.ker _).1 (by rw [map_sub, ← X, ← Y, sub_self])]; exact hbK
  · rintro ⟨a₁, ha₁, hra₁, hk⟩
    have e1 : a⁻¹ * a₁ = 1 := R.2.2.2.2.2 i _ q (i.K.mul_mem (i.K.inv_mem haK) ha₁) (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hra) hra₁)
    have ea : a = a₁ := inv_mul_eq_one.1 e1
    have hk' : δ⁻¹ * a * δ' ∈ i.K := by rw [ea]; exact hk
    have rk : Rel (δ⁻¹ * a * δ') p' q' := R.2.1 _ _ _ _ _ (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hr) hra) hr'
    have e2 : b⁻¹ * (δ⁻¹ * a * δ') = 1 :=
      R.2.2.2.2.2 i _ q' (i.K.mul_mem (i.K.inv_mem hbK) hk') (R.2.1 _ _ _ _ _ (R.2.2.1 _ _ _ hrb) rk)
    have hz := key.1 (inv_mul_eq_one.1 e2).symm
    have h0 : Hom.comp (Hom.comp ϑi' φ) θ - Hom.comp (Hom.comp ϑi' φ') θ = 0 := by
      refine _root_.UnitaryShimuraModels.AbelianSchemeRigidity.rigid_tor Ω _ _ _ _ _ 2 Nat.prime_two two_ne_zero fun n x hx => ?_
      obtain ⟨z, rfl⟩ := p.μ.surj x (2 ^ n) (pow_pos two_pos n) hx
      rw [app_sub', Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, X, Y, ← map_sub]
      exact (q'.μ.ker _).2 (hz z)
    have h1 := congrArg (fun f => Hom.comp ϑ' (Hom.comp f θi)) (sub_eq_zero.1 h0)
    simp only [Hom.comp_assoc, i2, Hom.comp_id] at h1
    simpa only [← Hom.comp_assoc, l2, Hom.id_comp] using h1
end MiddleDegreeVanishing.AttachedIsogenyUniqueness
namespace MiddleDegreeVanishing.LocDone
open MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence

theorem dict_of_typeIsogenyFromLattice (K : MiddleDegreeVanishing.LocalIsogenyCalculus₂) (hL : MiddleDegreeVanishing.HeckeTypeLattices) (hO : MiddleDegreeVanishing.SG.IsogenyOfLocalElementCharZero) (hT : MiddleDegreeVanishing.SG.TypeIsogenyFromLattice) (hRC : MiddleDegreeVanishing.SG.RelCalc)
    (hLC : MiddleDegreeVanishing.SG.LevelStructureCalculus) : MiddleDegreeVanishing.HeckeCorrespondence.IsogenyLatticeDictionary₂ := by
  unfold IsogenyLatticeDictionary₂
  intro k _ _ D i L w E _ _ v lw Ω _ _ _ s j hn _ hm hdis _ hj4
  exact ⟨ModularityOverCMFields.LevelSubgroupIntegrality.inc_mem_level_iff lw i hn hm, fun a ha => ModularityOverCMFields.LevelSubgroupIntegrality.exists_local_component_commute lw i a ha,
    fun p p' u u' δ hδ hr hu hu' => ModularityOverCMFields.LevelSubgroupIntegrality.exists_attached_isogeny hL hO lw i hj4 p p' u u' δ hδ hr hu hu',
    fun p p' u u' φ δ hδ hr hA => ModularityOverCMFields.LevelSubgroupIntegrality.tyL_of_attached K hL hO lw i hj4 hn hm p p' u u' φ δ hδ hr hA,
    fun p u u' φ hu hadm hty => ModularityOverCMFields.LevelSubgroupIntegrality.exists_attached_of_tyL K hL hT hLC lw i hj4 hn hm hdis p u u' φ hu hadm hty,
    fun p p' q q' u u' φ φ' δ δ' hr hr' hA hA' =>
      MiddleDegreeVanishing.AttachedIsogenyUniqueness.attached_isogeny_eq_iff hRC i p p' q q' u u' φ φ' δ δ' hr hr' hA hA'⟩
theorem dict : MiddleDegreeVanishing.HeckeCorrespondence.IsogenyLatticeDictionary₂ := dict_of_typeIsogenyFromLattice localIsogenyCalculus_holds latT isogO_holds typeIsogenyFromLattice_holds₂ MiddleDegreeVanishing.SG.Done.relCalc MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃
end MiddleDegreeVanishing.LocDone
