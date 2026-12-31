import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Splitting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearedSystems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Main
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.AuxiliarySets
noncomputable section
namespace ArtinSoluble.L
open Function Iwasawa R.Divides
open Rep (BoundaryRing boundaryRingReduction)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} [X.Principal] {A O : Type} [CommRing A] [CommRing O]

namespace LagrangianBundles.BundleSplitting

theorem eq_kurihara_number_of_isKurihara [PComplete p A] {μ : KuriharaNumbers.Sys D.B D.K X.Λ} {θ : System D.K.toSubgroup A} (ψ : ∀ T : KuriharaNumbers.KuriharaLevel D.K, KuriharaNumbers.Rg D.B X.Λ T →+* Iwasawa A (Cl D.K.toSubgroup T.S))
    (i : X.Λ →+* A) (χ : D.GK → A) (un : ∀ w ∉ pPlaces p, ∀ g : D.GK, g.1 ∈ w.I → χ g = 1) (co : ∀ T a, ψ T (algebraMap _ _ a) = algebraMap _ _ (i a))
    (ch : ∀ T g, ψ T (algebraMap _ _ (of X.Λ (toCl _ T.S g))) = algebraMap _ _ (χ g) * of A (toCl _ T.S g))
    {S : KuriharaNumbers.KuriharaLevel D.K} (low : ∀ T (h : S ≤ T) a, ψ S (KuriharaNumbers.lower h a) = System.lower _ _ (show S.S ⊆ T.S from h) (ψ T a))
    (me : ∀ T, S ≤ T → θ.meas T.S = ψ T (μ.meas T)) (H : ∀ w ∉ S.S, ∀ φ : D.GK, w.IsFrob D.K φ → θ.H w = ((μ.H w).map i).comp (.C (χ φ) * .X)) (nr : θ.NormRel S.S)
    {f : _ →+* O} {ι : Type} [Fintype ι] [DecidableEq ι] {Q : ι → Marked p} (t : μ.Through ⟨S, f.comp (ψ S)⟩ Q) {d} (k : θ.IsKurihara S.S Q f d) :
    d = μ.kurihara₂ ⟨S, f.comp (ψ S)⟩ Q := by
  have ev (T) (P : Polynomial X.Λ) (g : D.GK) : ψ T (algebraMap _ _ (P.aeval (of X.Λ (cl D.K T.S g)))) = ((P.map i).comp (.C (χ g) * .X)).aeval (of A (cl D.K T.S g)) := by
    rw [cl_coe, ← Polynomial.aeval_algebraMap_apply, Polynomial.map_aeval_eq_aeval_map (φ := i) (RingHom.ext fun a => (co T a).symm), ch, Polynomial.aeval_comp]; simp
  have eu (T) {w φ} (n : w ∉ S.S) (h : w.IsFrob D.K φ) : θ.euler T.S w φ = ψ T (algebraMap _ _ (μ.base.euler T.S w φ)) :=
    (congrArg _ (H w n ⟨φ, h.1⟩ h)).trans (ev T _ ⟨φ, h.1⟩).symm
  have eq (T j) := eu T (t.2.notMem j) (t.2.deep j).isFrob
  have cf (j) : θ.cofactor S.S (Q j) = ψ S (algebraMap _ _ (μ.base.cofactor S.S (Q j))) := by
    have h := (t.2.deep j).isFrob
    refine (congrArg (Polynomial.aeval _) ?_).trans (ev S _ ⟨_, h.1⟩).symm
    rw [H _ (t.2.notMem j) ⟨_, h.1⟩ h]; simp [Polynomial.derivative_comp]; ring
  obtain ⟨T, hT, r⟩ := t.2.rich
  have t' : θ.Through S.S Q f := ⟨⟨t.2.odd, t.2.complex, nr, _, hT.union S.level.1, r.mono fun a h _ q d s n m => by
    simp only [eu S (n ∘ .inr) d.isFrob]; exact h q d s (n ∘ .inl) (ramKer_mono le_rfl Set.subset_union_left m)⟩,
    t.2.deep, t.2.notMem, t.2.inj, fun j => eq S j ▸ t.2.root j, fun j => cf j ▸ t.2.simple j⟩
  refine t'.unique k fun T h l m => ?_
  obtain ⟨T, rfl⟩ : ∃ T' : KuriharaNumbers.KuriharaLevel D.K, T'.S = T := ⟨⟨T, l⟩, rfl⟩
  obtain ⟨u, c, hu, e, hc⟩ := t.isKur T h m
  refine ⟨ψ T u, ψ T ∘ c, (congrArg (IsUnit <| f ·) (low T h u)).mp hu, ?_, fun J => ((congrArg f (low T h _)).symm.trans (hc J)).trans (congrArg₂ _ (congrArg f (low T h u)) ?_)⟩
  · rw [me T h, ← map_mul, e, Expansion.map_form]
    refine congrArg₂ _ (funext fun j => ?_) (funext fun j => (eq T j).symm)
    have := ch T ⟨_, (t.2.deep j).isTau.1.2⟩
    rw [un _ (t.2.notMem j <| S.level.2 ·) _ (t.2.deep j).isTau.1.1, ← cl_coe] at this
    simpa using this
  simp only [cf]
  have := ((ψ S).comp (algebraMap (Iwasawa X.Λ (Cl D.K.toSubgroup S.S)) _)).toMonoidHom.map_finprod_mem
    (s := {v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p) | v.out ∈ T.S \ (S.S ∪ ⋃ i, (Q i).w.prime D.K)})
    (fun v => μ.base.euler S.S v.out (Classical.epsilon (v.out.IsFrob D.K))) ((System.finite_out l.1).subset fun _ h => h.1)
  refine congrArg (f · * _) (this.trans (finprod_congr fun v => finprod_congr fun m => ?_))
  exact (eu S (m.2 ∘ .inl) (Classical.epsilon_spec (v.out.exists_isFrob D.K))).symm

theorem aeval_ne [IsDomain A] [PComplete p A] [IsDomain (Iwasawa A D.Γ)] {g : D.Γ} (h : g ≠ 1) {P : Polynomial A} (ne : P ≠ 0) : P.aeval (of A g) ≠ 0 := by
  obtain ⟨P', e, n⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd ne 1
  rw [e, map_mul, map_pow]
  exact mul_ne_zero (pow_ne_zero _ fun z => h (of_injective (p := p) (A := A) (by simpa [sub_eq_zero] using z)))
    fun z => n (Polynomial.dvd_iff_isRoot.2 (by simpa [← Polynomial.aeval_algHom_apply] using congrArg (aug A _) z))

theorem at_gauss {M : SliceTheory.Meas X} (hM : M.Layers) {x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ O} {t b} {Q : Finset D.Probe} (th : (M.baseFieldSystem t b).Thru x fun q : Q => q.1.toMarked)
    (hu : ∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.clToΓ x.T.level.2) r) ≠ 0 → IsUnit (x.iwasawaTwist r)) {T} (l : x.T ≤ T) (g : SliceTheory.AllGood D T.S) :
    (M.baseFieldSystem t b).Through x (fun q : Q => q.1.toMarked) ∧
      ∃ c, ∀ J, (M.baseFieldSystem t b).kurihara₂ x (fun q : Q => q.1.toMarked) J = c * (M.baseFieldSystem t b).lead (x.raise l) (fun q : Q => q.1.toMarked) J := by
  have eu {w a} (n : w ∉ x.T.S) (h : D.IsNontrivialInGamma a) : IsUnit (x.iwasawaTwist ((M.baseFieldSystem t b).base.euler x.T.S w a)) := hu _ (by
    rw [System.euler, ← Polynomial.aeval_algHom_apply, push_of, cl_of_mem h.1, D.clToΓ_toCl,
      Polynomial.map_aeval_eq_aeval_map (φ := Ideal.Quotient.mk X.𝔓) (RingHom.ext fun a => (mapCoeff_algebraMap _ a).symm), mapCoeff_of]
    exact aeval_ne h.2 fun z => by simpa [th.const w n] using congr(($z).coeff 0))
  have tr := th.through ⟨th.odd, th.complex, ⟨th.norm.level, th.norm.H_smul, by simp⟩, _, x.T.level, (ArtinSoluble.R.Moduli.rich_isNontrivialInGamma (D := D.toR)).mono fun a h _ q d _ n m => by
      simp only [System.euler]
      rw [← mul_inv_cancel_left a q.φ, cl_mul h.1 (mul_mem (inv_mem h.1) d.isFrob.1), cl_eq_one_of_mem_ramKer m, mul_one]; exact eu n h⟩
    fun q => hu _ (by
      rw [AlgHom.commutes, mapCoeff_algebraMap, hM.heckePolynomial_eq_of_testPlace, ← Polynomial.eval_one_map, ← Polynomial.derivative_map]
      exact (hM.simple_iff_derivative ⊥ q).1 (R.Setting.simple_bot _))
  have u : IsUnit ((M.baseFieldSystem t b).eul x (T.S \ x.T.S)) := (M.baseFieldSystem t b).base.eul_mem ((IsUnit.submonoid O).comap x.iwasawaTwist) fun w m φ h =>
    have g := g w m.1 (m.2 <| x.T.level.2 ·); eu m.2 ((D.good_iff g.1 h).1 g)
  obtain ⟨c, e⟩ := (u.mul (IsUnit.prod_univ_iff.2 tr.2.simple)).exists_left_inv
  refine ⟨tr, c, fun J => ?_⟩
  rw [th.lead_raise l fun _ => g.probe _, th.lead_eq_prod_mul_kuriharaNumber tr, ← mul_assoc, ← mul_assoc, mul_assoc c]
  exact ((congrArg (· * _) e).trans (one_mul _)).symm

theorem mul_eq {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : KuriharaNumbers.KuriharaLevel D.K} {γ} (h : (Fam.edge D.B D.K S.S).IsHom E γ) (j : E.𝔸 X.Λ →+* O)
    {U : OpenSubgroup (Cl D.K.toSubgroup S.S)} {η} (e : ∀ g ∈ D.K, η g = (levelChar O U (cl D.K S.S g)).1) :
    ∀ ⦃γ'⦄ (h' : (Fam.edge D.B D.K S.S).IsHom E γ'), γ = γ' → (KuriharaNumbers.BoundaryTwist.map ⟨S, Edge.map h' (.id X.Λ)⟩ ((algebraMap O _).comp j)).mul η = ⟨S, ((proj U).toRingHom.comp (mapCoeff _ j)).comp (Rep.Shear.hom X.Λ h)⟩ := by
  rintro _ _ rfl
  obtain ⟨k, hk⟩ := Cl.exists_pow_mem U
  have pw := (Fam.edge D.B D.K S.S).isHom_ppow k
  refine KuriharaNumbers.BoundaryTwist.IsMul.eq_mk ⟨fun g m => ?_, k, pw, fun a => ?_⟩
  · change proj U (mapCoeff _ j (Rep.Shear.hom X.Λ h ((Fam.edge D.B D.K S.S).univ X.Λ (cl D.K S.S g)).1)) =
      algebraMap O _ (j (Edge.map h (.id _) ((Fam.edge D.B D.K S.S).univ X.Λ (cl D.K S.S g)).1)) * η g
    rw [Rep.Shear.hom_univ, Rep.Shear.map_univ, map_mul, map_mul, mapCoeff_algebraMap, mapCoeff_of, AlgHom.commutes, e g m]; rfl
  simp only [RingHom.comp_apply]
  rw [Rep.Shear.hom_push (h.comp pw) pw h fun _ => rfl, Lead.map_map pw h (h.comp pw) fun _ => rfl, ← Rep.Shear.aug_hom, ← push_mapCoeff, ← aug_mapCoeff]
  generalize mapCoeff (Cl D.K.toSubgroup S.S) j _ = z
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, proj_push _ U U fun g _ => by simpa using hk g, aug_eq U]
  induction proj U z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b x y => simp only [map_add, x, y]
  | single g a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    have : (g : _ ⧸ U.toSubgroup) ^ p ^ k = 1 := (QuotientGroup.eq_one_iff _).2 (hk g)
    simp [levelMap, evalLevel, this]; exact (mul_one a).symm

end LagrangianBundles.BundleSplitting

namespace SliceTheory.Meas.Layers
open LagrangianBundles.BundleSplitting
variable [CA.IsCNL X.Λ] {M : Meas X} (hM : M.Layers) (θ : Bool → Bool → Rep.Whole D X.Λ) (br : ∀ t b, (θ t b).b = b) (H : ∀ t b, ∀ w ∉ D.pR, (θ t b).H w = X.H w)
  (eq : ∀ t b (T : KuriharaNumbers.KuriharaLevel D.K), D.pR ⊆ T.S → Fam.CentralTwist.centre D X.Λ le_rfl T.S ((θ t b).Θ T.lev) = (M.baseFieldSystem t b).meas T)
include br H eq

theorem leadingForm_aux_compatibility [PComplete p O] (j : BoundaryRing D X.Λ →+* O) (hj : ∀ r : Iwasawa X.Λ D.Γ, mapCoeff _ (Ideal.Quotient.mk X.𝔓) r ≠ 0 → IsUnit (j (algebraMap _ _ r)))
    {S L Q t b} (r : IsRamifiedLevel (D := D) L S) (sp : L.Splits Q) {U : OpenSubgroup (Cl D.K.toSubgroup S.S)} (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S.S g ∈ U)
    {d} (kurihara₂ : (θ t b).sheared.IsKurihara S.S (fun q : Q => q.1.toMarked) ((Iwasawa.proj U).toRingHom.comp (mapCoeff _ j)) d) :
    ∃ c, ∀ J, d J = c * ∑ g, algebraMap O _ (j (hM.blkForm ⊥ L Q t J g)) * eta O b U (L.lift g) := by
  obtain ⟨η, hη⟩ : ∃ η : L.Gal →* Level O U, ∀ g, η (L.toGal g) = levelChar O U (toCl _ S.S g) :=
    ⟨(Units.coeHom _).comp (QuotientGroup.lift L.sub ((levelChar O U).comp (toCl _ S.S).toMonoidHom) fun g hg => levelChar_eq_one U (hU g hg)), fun _ => rfl⟩
  have pc : IsPChar η := (Cl.exists_pow_mem U).imp fun k hk => L.toGal_surjective.forall.2 fun g => by
    rw [hη, ← Units.val_pow_eq_pow_val, ← map_pow, levelChar_eq_one U (hk _)]; rfl
  have et (g) : eta O b U (L.lift g) = η g * (L.branchGal b g : ℤ) := by
    conv_rhs => rw [← L.toGal_lift g]
    generalize L.lift g = g
    cases b <;> simp [eta_apply, hη, R.Setting.Layer.branchGal]
  have key {A : Type} [CommRing A] (x y : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ A) (i : A →+* Level O U) (r : IsRamifiedLevel L x.T) (r' : IsRamifiedLevel L y.T) (o : ∀ q : D.Probe, x.ch q.φ = 1)
      (o' : ∀ q : D.Probe, y.ch q.φ = 1) (e : ∀ T (l : x.T ≤ T) (l' : y.T ≤ T), x.raise l = y.raise l') (z) (hz : (x.map i).mul (ofGal L η) = z)
      (hu : ∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.clToΓ z.T.level.2) r) ≠ 0 → IsUnit (z.iwasawaTwist r)) : (M.baseFieldSystem t b).Through z (fun q : Q => q.1.toMarked) ∧
      ∃ c, ∀ J, (M.baseFieldSystem t b).kurihara₂ z (fun q : Q => q.1.toMarked) J = c * M.blkAt Q t b (y.map i) η J := by
    subst hz
    obtain ⟨T, l, l', g⟩ : ∃ T, x.T ≤ T ∧ y.T ≤ T ∧ AllGood D T.S := ⟨_, le_sup_left, le_sup_right, r.2.2.union r'.2.2⟩
    obtain ⟨tr, c, hc⟩ := at_gauss hM (hM.baseFieldSystem_through_mul_ofGal sp (x := x.map i) r (fun q => (congrArg i (o q)).trans i.map_one) t b pc) hu l g
    rw [KuriharaNumbers.BoundaryTwist.mul_raise (x := x.map i) (pc.isFin r.2.1), show (x.map i).raise l = (y.map i).raise l' from congrArg (·.map i) (e T l l'),
      ← KuriharaNumbers.BoundaryTwist.mul_raise (x := y.map i) (pc.isFin r'.2.1)] at hc
    exact ⟨tr, _, fun J => (hc J).trans ((congrArg _ ((hM.baseFieldSystem_through_mul_ofGal sp (x := y.map i) r' (fun q => (congrArg i (o' q)).trans i.map_one) t b pc).lead_raise l'
      (fun _ => g.probe _) J)).trans (mul_assoc ..).symm)⟩
  have mu := mul_eq (S := S) (Rep.Shear.isHom_cl S.lev) j (U := U) (η := ofGal L η) fun g m => by rw [ofGal, dif_pos m, hη, ← cl_coe]
  obtain ⟨tr, c, hc⟩ := key (antiTw (S := ⊥) X le_rfl S S.level.2) (antiTw X le_rfl _ (blkLv_spec L ⊥).1) ((algebraMap O _).comp j) r (blkLv_spec L ⊥).2 (antiTw_ch_probe_eq_one _) (antiTw_ch_probe_eq_one _)
    (fun T l l' => by rw [anti_raise, anti_raise]) _ (mu (isHom_anti (S := ⊥) (T := S) le_rfl S.level.2) (ContinuousMonoidHom.ext ((toCl_surjective _ _).forall.2 fun g => by
      rw [D.clToΓ_toCl, ← cl_coe, D.toTorus_cl _ _ g.2]; rfl))) fun r n =>
      IsUnit.map (Iwasawa.proj U) (x := mapCoeff _ j (Rep.Shear.hom X.Λ (Rep.Shear.isHom_cl S.lev) (algebraMap _ _ r)))
        ((isUnit_iff (p := p) _).2 (by rw [aug_mapCoeff, Rep.Shear.hom_meas, aug_mapCoeff, aug_shear]; exact hj _ n))
  have := eq_kurihara_number_of_isKurihara (fun T => Rep.shearCl X.Λ T.lev) (algebraMap _ _) (fun g => ((Rep.edgeΓ D).univ X.Λ (D.toΓ g)).1)
    (fun w n g m => by rw [show D.toΓ g = 1 from toTor_inertia n m, map_one]; rfl) (fun _ => Rep.Shear.hom_algebraMap _)
    (fun T g => (Rep.Shear.hom_univ (Rep.Shear.isHom_cl T.lev) _).trans (by rw [D.clToΓ_toCl])) (S := S) (fun T h => Rep.shearCl_down (S := S.lev) (T := T.lev) h)
    (fun T h => ((θ t b).sheared_meas T.lev).trans (congrArg _ (eq t b T (r.1.trans h))))
    (fun w n φ h => by rw [(θ t b).sheared_H (n <| r.1 ·) h, br, H t b w (n <| r.1 ·), show (M.baseFieldSystem t b).H w = _ from M.sys_frob t b .K (n <| S.level.2 ·) h, hM.H_K])
    ((θ t b).sheared_normRel.mono S.level r.1) tr kurihara₂
  simp only [et]
  exact ⟨c, fun J => ((congrFun this J).trans (hc J)).trans (congrArg _ (hM.blkForm_eq (S := ⊥) sp ((algebraMap O _).comp j) pc t b J).symm)⟩

theorem leadingForms_compatibility : LagrangianBundles.Forms.KuriharaProportionalAtGaussPoint (X := X) (hM.tower.F ⊥) fun t b => (θ t b).sheared := by
  intro t b S _ lg _ L Q U _ _ un sp _ hU d kurihara₂
  have := R.Divides.pComplete_O (boundaryRingReduction X) ⊥ (Rep.boundarySite (R.Slice.SafeAt.bot (X := X) ‹L.Safe› sp).site).dvd
  have hj (r : Iwasawa X.Λ D.Γ) (n : mapCoeff _ (Ideal.Quotient.mk X.𝔓) r ≠ 0) : IsUnit (algebraMap (BoundaryRing D X.Λ) ((boundaryRingReduction X).O ⊥) (algebraMap _ _ r)) :=
    (boundaryRingReduction X).isUnit_algebraMap ⊥ fun h => n ((Rep.under_bot (X := X)).le (by rwa [Rep.boundaryRing_pi_algebraMap] at h))
  exact hM.leadingForm_aux_compatibility θ br H eq (S := ⟨S, lg.toIsLevel⟩) _ hj ⟨Set.union_subset lg.pPlaces_subset lg.R_subset, un, lg.good⟩ sp hU kurihara₂

theorem split (I : LagrangianBundles.Imports (X := X) (hM.tower.F ⊥)) : ∃ Y : Rep.SelmerModules X, Nonempty (Rep.Split Y fun t b => (θ t b).sheared) :=
  I.split (fun t b => by simpa only [br] using (θ t b).isSys (H t b)) (hM.leadingForms_compatibility θ br H eq)

end SliceTheory.Meas.Layers
end ArtinSoluble.L
