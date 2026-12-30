import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Places
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GroundFieldData
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Places
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.LayerLemmas
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Main LayerFamilies TensorProduct
open ArtinGalois.Fam (WeightDiamondIwasawaAlgebra WeightGroup Dg DatumLiesOver IsFamilyBaseChangeMap)
open PadicHodge (Qp)
open Lines (inK)
variable {B : ArtinGalois.Fam.Base} {Δ : Main.Data B} {c : ArtinGalois.Fam.Coef B} {G G' : Ground Δ c} {Bl : Base B.p} (M : Model G Bl)
  {J : Type} [CommRing J] [Algebra c.Ep J]

structure OfGerm (a : J →ₐ[c.Ep] c.Ep) (f : G.fam.TT →+* J) : Prop where
  lin : ∀ o : c.O, f (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (algebraMap c.O _ o)) = algebraMap c.Ep J ⟨o.1, o.2.1⟩
  wt : ∀ w : WeightGroup G.D, f (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ (Iwasawa.of c.O (w, 1))) = 1
  res : ∀ t, (a (f t)).1 = (CrystallineBoundaryPoints.origin G t).1

structure IsLift (a : J →ₐ[c.Ep] c.Ep) (f : G.fam.TT →+* J) (r : MatRep M.S.GK (ZMod B.p) J) : Prop where
  det : ∀ ρ, R.IsRho M.Y ρ → ρ.map (f.comp M.e.toRingHom) = .of r
  rep : letI := (f.comp M.e.toRingHom).toAlgebra; r.IsRep M.Y.𝕋 M.S.pR
  seed : ∀ (g : M.S.GK) i j, (a (r g i j)).1 = CrystallineBoundaryPoints.toQ M.toMain (if i = M.S.act g j then M.Y.ψ j g else 0)

variable {a : J →ₐ[c.Ep] c.Ep} {f : G.fam.TT →+* J}

open Classical in
theorem ν_weight {D D' : ArtinGalois.Fam.Datum B} (l : DatumLiesOver D D') (w) : ∃ v, l.ν (w, 1) = (v, 1) := by
  have : Finite D'.P := D'.S0.finite_toSet.subset fun u h => let ⟨_, x, y⟩ := LayerGroundFields.of_mem_P h
    D'.hS0 u (x.2.le ((FrobeniusInertiaGalois₂.nat_mem_under D'.F _ _).2 ((FrobeniusInertiaGalois₂.nat_mem_under D'.kk _ _).1 (y.2.ge D'.hvv))))
  suffices e : (MonoidHom.snd _ _).comp (l.ν.comp ((MonoidHom.inl _ _).comp (.fst (WeightGroup D') (Dg D')))) = 1 from ⟨_, Prod.ext rfl congr($e (w, 1))⟩
  refine LayerGroundFields.hom_ext (fun w z => ?_) fun _ => congrArg Prod.snd l.ν.map_one
  obtain ⟨v, hv, o⟩ := (l.hP _).1 w.2
  obtain ⟨e, h, n⟩ := LayerGroundFields.exists_ext l.hF o
  obtain ⟨y, hy⟩ := n z
  exact congrArg Prod.snd (l.νW w ⟨v, hv⟩ e h z y hy)

theorem iwasawaAlgebraMap_id {O P Q : Type} [CommRing O] [CommGroup P] [CommGroup Q] [TopologicalSpace P] [TopologicalSpace Q] (ν : P →* Q) (h : Continuous ν) :
    (∀ o, ArtinGalois.Fam.iwasawaAlgebraMap (.id O) ν h (algebraMap O _ o) = algebraMap O _ o) ∧ ∀ g g', ν g = g' → ArtinGalois.Fam.iwasawaAlgebraMap (.id O) ν h (Iwasawa.of O g) = Iwasawa.of O g' :=
  ⟨by simp [ArtinGalois.Fam.iwasawaAlgebraMap], by rintro g _ rfl; simp [ArtinGalois.Fam.iwasawaAlgebraMap]; rfl⟩

theorem OfGerm.comp (h : OfGerm a f) (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) {l : DatumLiesOver G.D G'.D} {b} (bc : IsFamilyBaseChangeMap G'.fam G.fam l b) : OfGerm a (f.comp b) :=
  have k {s s'} (e : l.sm c s = s') : f.comp b (algebraMap (WeightDiamondIwasawaAlgebra G'.D c) _ s) = f (algebraMap (WeightDiamondIwasawaAlgebra G.D c) _ s') := e ▸ congrArg f (bc.1.1 s)
  ⟨fun o => (k ((iwasawaAlgebraMap_id l.ν l.cont).1 o)).trans (h.lin o), fun w => (ν_weight l w).elim fun v e => (k ((iwasawaAlgebraMap_id l.ν l.cont).2 _ _ e)).trans (h.wt v),
    fun t => (h.res _).trans (RingHom.congr_fun ((CrystallineBoundaryPoints.atOrigin_iff_eq_origin hF hS G').1 (bc.2.2.1 _ ((CrystallineBoundaryPoints.atOrigin_iff_eq_origin hF hS G).2 rfl))) t)⟩

theorem exists_unit {K : FrobeniusInertiaGalois₂.Fld} [NumberField K] (w : RamanujanSelberg.Pl K) (z : (LocalCorrespondence.lf w).K) (h : ‖z‖ = 1) : ∃ y : (w.adicCompletionIntegers K)ˣ, y.1.1 = z := by
  have m (z : w.adicCompletion K) (h : ‖z‖ = 1) : z ∈ w.adicCompletionIntegers K := Valued.toNormedField.norm_le_one_iff.1 h.le
  exact ⟨.mkOfMulEqOne ⟨_, m z h⟩ ⟨_, m (z⁻¹ : (LocalCorrespondence.lf w).K) (show ‖z⁻¹‖ = 1 by rw [norm_inv, h, inv_one])⟩
    (Subtype.ext (mul_inv_cancel₀ (a := z) (norm_ne_zero_iff.1 (h.trans_ne one_ne_zero)))), rfl⟩

theorem OfGerm.central (h : OfGerm a f) (hF : FamilyTheorems) {g} (x : M.S.GK) (hx : x.1 ∈ (Bl.place g).I) : f (M.e (M.Y.central x)) = 1 := by
  obtain ⟨v, n, e⟩ : ∃ (v : QPlace) (n : M.S.GK), Place.ofQ B.p v = n.1 • Bl.place g :=
    ⟨(toAbsoluteGalois B.p g)⁻¹ • Bl.v₀, ⟨ofAbsGaloisRat B.p (toAbsoluteGalois B.p g)⁻¹ * g, M.S.K_fixed _ (by simp)⟩, by rw [Base.place, mul_smul, smul_inv_smul, Place.ofAbsGaloisRat_smul_ofQ]⟩
  have hv : Place.ofQ B.p v ∈ pPlaces B.p := by rw [e]; simpa using Bl.place_mem g
  replace hx : (n * x * n⁻¹).1 ∈ (Place.ofQ B.p v).I := e ▸ Place.conj_mem_I_smul.2 hx
  rw [show M.Y.central x = M.Y.central (n * x * n⁻¹) by simp]
  generalize n * x * n⁻¹ = x at hx
  obtain ⟨ζ, cen, e⟩ := M.central
  obtain ⟨ar, ε, r, l⟩ := BoundaryDataConstruction.exists_isL
  have hK := (M.fits.K x).1 x.2
  obtain ⟨w, i, u, lies, ov, deg, img⟩ := BoundaryDataConstruction.exists_weil G.D.K _ ((Place.bijOn_ofQ v).2.1 hx) hK
  obtain ⟨off, on⟩ := ((hF.f8_2b _ _ _ _ _ G.fam).2 ζ cen).2 (fun w _ => (hF.f10_1 _ _ _ _ _ G.seed).1.2 w) ar ε r l w i u _ ⟨x, hK⟩
    (by rw [← lies.2, Ideal.mem_comap, map_natCast]; exact (R.Construct.isOver (Filter.Germ.const_inj.1 ((Place.char_ofSeq fun _ => v).symm.trans hv))).2) ov deg img (Place.ofAbsGaloisRat_toGQ_of_mem_decomposition (Place.I_le_D _ hx)).symm
  rw [e x ⟨x, hK⟩ rfl]
  by_cases m : G.D.LiesAbovePlaceSet₂ G.D.P w
  · obtain ⟨v, hv, o⟩ := m
    obtain ⟨e, he, n⟩ := LayerGroundFields.exists_ext G.D.hFK o
    obtain ⟨z, hz⟩ := exists_unit w _ (((l.1 _).2.1 u).trans (by rw [deg, zpow_zero]))
    obtain ⟨y, hy⟩ := n z
    exact (congrArg f (on ⟨v, hv⟩ e y he (hz ▸ hy))).trans (h.wt _)
  · rw [off m]; exact f.map_one

theorem OfGerm.exists_lift [IsLocalRing J] [FiniteDimensional c.Ep J] (h : OfGerm a f) (hR : R.HasRho M.Y) : ∃ r, IsLift M a f r := by
  obtain ⟨ρ, hρ, uniq⟩ := hR.existsUnique
  let _ := (f.comp M.e.toRingHom).toAlgebra
  have := IsArtinianRing.of_finite c.Ep J
  obtain ⟨r, s, d, -, rep, -⟩ := hR.d ρ hρ J c.Ep a.toRingHom ((CrystallineBoundaryPoints.toQ M.toMain).codRestrict c.Ep fun o => (M.eO o).2.1) (fun x => ⟨_, a.commutes x⟩)
    (fun x y e => CrystallineBoundaryPoints.toQ_injective M.toMain congr($e.1)) (RingHom.ext fun t => Subtype.ext ((h.res _).trans congr($(CrystallineBoundaryPoints.origin_e M.toMain t).1)))
  exact ⟨r.res M.S.K_le_kF, fun ρ' k => uniq ρ' k ▸ d, ⟨rep.p_mem, rep.cont.pull (continuous_subtype_val.subtype_mk _), fun g k => rep.unr _ k⟩,
    fun g i j => congr(($s ⟨g, M.S.K_le_kF g.2⟩ i j).1)⟩

theorem crystalline (hF : FamilyTheorems) (hS : ArtinGalois.Fam.WeightRingProperties) (hR : R.HasRho M.Y)
    (h : ∀ (J : Type) [CommRing J] [IsLocalRing J] [Algebra c.Ep J] [FiniteDimensional c.Ep J] (a : J →ₐ[c.Ep] c.Ep) f r, OfGerm a f → IsLift M a f r →
      ∀ g ∈ Bl.E₀, g ∉ Bl.LimitFieldOfE → (Bl.pr M.S.K g).emb = g →
      IsCrystallineAtEmb M.setting (r.map (Algebra.TensorProduct.includeRight : J →ₐ[c.Ep] Qp B.p ⊗[c.Ep] J).toRingHom) g) (P : Ideal AlgebraicIntegers₃) : M.Crystalline P := by
  intro x g hx hg J _ _ _ _ π hπ ρ hρ r hr r' hr' j hj
  obtain ⟨τ, rfl, rfl⟩ := CrystallineBoundaryPoints.exists_ind Bl.toZ hj
  obtain ⟨a, ha⟩ : ∃ a : J →ₐ[c.Ep] c.Ep, ∀ z, a (π z) = z.constantCoeff :=
    (CrystallineBoundaryPoints.exists_aug c.Ep π hπ).2.elim fun a h => ⟨a.comp Algebra.TensorProduct.includeRight, h⟩
  have := (CrystallineBoundaryPoints.exists_aug (Qp B.p) π hπ).1
  have jet : OfGerm a (π.toRingHom.comp g) := ⟨fun o => (congrArg π (hg.1 o)).trans (π.commutes _), fun w => (congrArg π (hg.2.1 w)).trans (map_one π),
    fun t => (congrArg Subtype.val (ha _)).trans ((hg.2.2.2 t).trans (RingHom.congr_fun ((CrystallineBoundaryPoints.atOrigin_iff_eq_origin hF hS G).1 hx) t))⟩
  rw [← RingHom.comp_assoc] at hr
  generalize π.toRingHom.comp g = f at jet hr
  obtain ⟨s, hs⟩ := jet.exists_lift M hR
  have key (A : Type) [CommRing A] [IsLocalRing A] [Algebra (Qp B.p) A] [Module.Finite (Qp B.p) A] (i : J →+* A)
      (h : ∀ g ∈ Bl.E₀, g ∉ Bl.LimitFieldOfE → (Bl.pr M.S.K g).emb = g → IsCrystallineAtEmb M.setting (s.map i) g) : IsCrystallineAtEmb M.setting (r.map i) (ofAbsGaloisRat _ τ) := by
    have e {r : MatRep M.S.GK (ZMod B.p) J} (h : ρ.map (f.comp M.e.toRingHom) = .of r) : Det.of (r.map i) = ρ.map (i.comp (f.comp M.e.toRingHom)) := by
      rw [← Det.map_map, h, Det.map_of]; rfl
    have := IsLocalHom.of_surjective a.toRingHom fun x => ⟨_, a.commutes x⟩
    have irr : (Det.of (r.map i)).Irreducible := e hr ▸ Det.irreducible_iff.2 (Det.irreducibleAt_map.2 ((hR.e ρ hρ).irreducible_seed.mono le_rfl fun t k => by
      have z : a (f (M.e t)) = 0 := by_contra fun n => k ((isUnit_of_map_unit a.toRingHom _ (Ne.isUnit n)).map i)
      exact M.eO.map_eq_zero_iff.1 (Subtype.ext (by rw [← CrystallineBoundaryPoints.origin_e, ← jet.res, z]; rfl))))
    refine everywhere (D := M.setting) irr (fun g => ?_) (fun g x y z => (h g x y z).congr irr fun g => ?_) _
    · rw [← Det.trace_of, ← Det.trace_of, e hr]; simp only [Det.trace, Det.map_poly, hρ.polarised, inv_inv]
    · rw [← Det.trace_of, ← Det.trace_of, e hr, e (hs.det ρ hρ)]
  have cr := key _ _ (h J a f s jet hs)
  have d (s) : Bl.dec (ofAbsGaloisRat _ τ) s = ofAbsGaloisRat B.p (DworkFamily.St.res (Bl.toZ.emb τ) s) := by
    refine .trans ?_ (congrArg (ofAbsGaloisRat B.p) (congrFun (Bl.toZ.loc_eq_res τ) s))
    rw [Bl.dec_apply, Bl.dec₀_eq]
    conv_rhs => rw [← one_mul τ, Bl.toZ.loc_mul_left, map_mul, map_mul, map_inv]
    rfl
  have e : DworkFamily.St.localGaloisSubgroup (Bl.toZ.emb τ) G.D.K (Bl.toZ.inducedPlace τ).ideal = M.S.K.toSubgroup.comap (Bl.dec (ofAbsGaloisRat _ τ)).toMonoidHom := Subgroup.ext fun s => by
    change _ ↔ Bl.dec _ s ∈ M.S.K
    rw [M.fits.K, d, toAbsGaloisRat_ofAbsGaloisRat]
    exact and_iff_right (((PadicHodge.trans B.p).range _ _ (Bl.toZ.ind_inducedPlace τ)).le ⟨s, rfl⟩)
  rw [e]
  refine CrystallineBoundaryPoints.crystalline_of_reindex (r := fun s => r (inK _ (Bl.dec (ofAbsGaloisRat _ τ) s))) cr ⟨fun i : Fin B.p => ((i : ℕ) : ZMod B.p), fun z => ⟨z.val, z.val_lt⟩,
    fun i => Fin.ext (ZMod.val_cast_of_lt i.2), ZMod.natCast_zmod_val⟩ fun s (hs : Bl.dec _ s ∈ M.S.K.toSubgroup) x y => ?_
  rw [d] at hs ⊢
  rw [inK, dif_pos hs]
  exact hr' _ hs x y

end ArtinSoluble.L.Crys.CrystallineJets
