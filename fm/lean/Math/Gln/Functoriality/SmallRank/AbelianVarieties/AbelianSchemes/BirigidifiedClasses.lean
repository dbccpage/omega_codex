import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.BirigidifiedTorsionFree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianIsomorphismLocusClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianIsomorphismOverSquareZeroExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.DescentAlongInjective
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.Cl
open AbS
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {g : ℕ} {X : AbS R g} {X' : AbS S g} {T : SmallScheme₄}
def IsBirigidified (Q : Pic (pullback X.f X.f)) : Prop :=
  ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x : X.Pt t), pbc (pair x 0) Q = 0 ∧ pbc (pair 0 x) Q = 0
theorem isBirigidified_mumford (c : Pic X.A) : IsBirigidified (mum c) := fun _ _ _ => by simp [picPullback_pair_mum_eq_bil]
def TrivOn (Q : Pic (pullback X.f X.f)) (φ : R →+* S) : Prop :=
  ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (t' : T ⟶ Sp S), t' ≫ spm φ = t → ∀ x y : X.Pt t, pbc (pair x y) Q = 0
theorem specMap_comp_eq₁₃ (φ : R →+* S) (ψ : S →+* S') : spm (ψ.comp φ) = spm ψ ≫ spm φ := by
  rw [← Spec.map_comp]; rfl
theorem trivOn_id {Q : Pic (pullback X.f X.f)} (h : TrivOn Q (RingHom.id R)) : Q = 0 :=
  eq_zero_iff_pair.2 fun T t => h T t t (by simp [spm])
section BC
variable {φ : R →+* S} {gX : X'.A ⟶ X.A} (hb : IsBC φ X X' gX)
def push (t' : T ⟶ Sp S) : X'.Pt t' →+ X.Pt (t' ≫ spm φ) :=
  AddMonoidHom.mk' (fun x => ⟨x.1 ≫ gX, by rw [Category.assoc, hb.pb.w, ← Category.assoc, x.2]⟩)
    fun x y => Subtype.ext (hb.add t' x y)
theorem push_val (t' : T ⟶ Sp S) (x : X'.Pt t') : (push hb t' x).1 = x.1 ≫ gX := rfl
theorem push_surj (t' : T ⟶ Sp S) (x : X.Pt (t' ≫ spm φ)) : ∃ x', push hb t' x' = x :=
  ⟨⟨hb.pb.lift x.1 t' x.2, hb.pb.lift_snd _ _ _⟩, Subtype.ext (hb.pb.lift_fst _ _ _)⟩
def g2 : pullback X'.f X'.f ⟶ pullback X.f X.f :=
  pullback.lift (pullback.fst _ _ ≫ gX) (pullback.snd _ _ ≫ gX) (by
    rw [Category.assoc, Category.assoc, hb.pb.w, ← Category.assoc, pullback.condition, Category.assoc])
theorem pair_g2 {t' : T ⟶ Sp S} (x y : X'.Pt t') : pair x y ≫ g2 hb = pair (push hb t' x) (push hb t' y) := by
  apply pullback.hom_ext <;>
    simp [pair, g2, push_val, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc]
theorem bil_push (c : Pic X.A) {t' : T ⟶ Sp S} (x y : X'.Pt t') :
    bil (pbc gX c) x y = bil c (push hb t' x) (push hb t' y) := by
  unfold bil
  rw [← map_add, ← map_zero (push hb t')]
  simp only [picPullback_comp, push_val]
theorem mumford_pullbackClass (c : Pic X.A) : mum (pbc gX c) = pbc (g2 hb) (mum c) := by
  rw [← sub_eq_zero, eq_zero_iff_pair]
  intro T t x y
  rw [map_sub, picPullback_comp, pair_g2, picPullback_pair_mum_eq_bil, picPullback_pair_mum_eq_bil, bil_push hb, sub_self]
theorem IsBirigidified.bc {Q : Pic (pullback X.f X.f)} (h : IsBirigidified Q) : IsBirigidified (pbc (g2 hb) Q) := fun T t x => by
  simp only [picPullback_comp, pair_g2, map_zero]; exact h _ _ _
theorem trivOn_comp_iff (Q : Pic (pullback X.f X.f)) (ψ : S →+* S') :
    TrivOn Q (ψ.comp φ) ↔ TrivOn (pbc (g2 hb) Q) ψ := by
  constructor
  · intro h T t t' e x y
    rw [picPullback_comp, pair_g2]
    exact h _ _ t' (by rw [specMap_comp_eq₁₃, ← e, Category.assoc]) _ _
  · intro h T t t' e x y
    rw [specMap_comp_eq₁₃, ← Category.assoc] at e
    subst e
    obtain ⟨x, rfl⟩ := push_surj hb _ x
    obtain ⟨y, rfl⟩ := push_surj hb _ y
    rw [← pair_g2, ← picPullback_comp]
    exact h _ _ t' rfl _ _
theorem trivOn_iff (Q : Pic (pullback X.f X.f)) : TrivOn Q φ ↔ pbc (g2 hb) Q = 0 :=
  (trivOn_comp_iff hb Q (RingHom.id S)).trans ⟨trivOn_id, fun h _ _ _ _ _ _ => by rw [h, map_zero]⟩
end BC
theorem exists_ideal {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q) :
    ∃ I : Ideal R, ∀ (S : Type) [CommRing S] (φ : R →+* S), TrivOn Q φ ↔ I ≤ RingHom.ker φ := by
  induction Q using cl_ind with
  | h M hM =>
  obtain ⟨Z, ι, hι, -, H⟩ := (bundle2 X).exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
    (X.L.prod X.L) M _ hM (inv_unit _)
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 hι
  refine ⟨I, fun S _ φ => ?_⟩
  have hp := IsPullback.of_hasPullback (pullback.fst X.f X.f ≫ X.f) (spm φ)
  have H1 := H S φ _ hp
  rw [locIso_iff _ (invertible_pullback _ hM) (invertible_pullback _ (inv_unit _)), cl_pullback₂ _ hM, cl_pullback₂ _ (inv_unit _), cl_unit, map_zero,
    sub_zero, mem_loc_iff ((bundle2 X).of_isPullback hp)
      (pullback.lift (pair (0 : X.Pt (𝟙 _ ≫ spm φ)) 0) (𝟙 _) (pair_over _ _)) (pullback.lift_snd _ _ _)
      (by rw [picPullback_comp, pullback.lift_fst]; exact (hQ _ _ _).1)] at H1
  refine Iff.trans ⟨fun h => ?_, fun h T t t' e x y => ?_⟩ (H1.symm.trans ⟨?_, fun h => ?_⟩)
  · have := h _ _ (pullback.snd _ _) hp.w.symm (Pt.res X _ rfl (p1 X)) (Pt.res X _ rfl (p2 X))
    rwa [← comp_pair, pair_p1_p2, Category.comp_id] at this
  · rw [← pullback.lift_fst (pair x y) t' ((pair_over x y).trans e.symm), ← picPullback_comp, h, map_zero]
  · rintro ⟨y, hy⟩ r hr
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (y ≫ e.hom)
    rw [← Category.assoc, ← hψ, ← Spec.map_comp] at hy
    have := congrArg (fun u => u.hom r) (Spec.map_injective hy)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero] at this
    exact this.symm
  · refine ⟨spm (Ideal.Quotient.lift I φ h) ≫ e.inv, ?_⟩
    rw [Category.assoc, e.inv_hom_id_assoc, ← specMap_comp_eq₁₃]; rfl
theorem IsBirigidified.slices {M : (pullback X.f X.f).Modules} {hM : Inv M} (h : IsBirigidified (cl M hM)) (t : T ⟶ Sp R) :
    Nonempty (pb (sliceAt X.f (X.L.one t)) M ≅ 𝟙_ _) ∧
      Nonempty (pb (sliceAt X.f (X.L.one t)) (pb (pullbackSymmetry X.f X.f).hom M) ≅ 𝟙_ _) := by
  have e : sliceAt X.f (X.L.one t) = pair (t := pullback.snd X.f t ≫ t)
      ⟨pullback.fst X.f t, pullback.condition⟩ 0 :=
    (sliceAt_eq (0 : X.Pt t)).trans (by rw [map_zero])
  refine ⟨(cl_eq_zero (h := invertible_pullback _ hM)).1 ?_, (cl_eq_zero (h := invertible_pullback _ (invertible_pullback _ hM))).1 ?_⟩
  · rw [cl_pullback₂ _ hM, e]; exact (h _ _ _).1
  · rw [cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ hM, picPullback_comp, e]
    convert (h _ (pullback.snd X.f t ≫ t) ⟨pullback.fst X.f t, pullback.condition⟩).2 using 3
    apply pullback.hom_ext <;> simp [pair, pullback.lift_fst, pullback.lift_snd]
theorem tensorPow_eq {A : SmallScheme₄} (M : A.Modules) : ∀ n, M.tensorPow n = tp M n
  | 0 => rfl
  | n + 1 => congrArg (· ⊗ M) (tensorPow_eq M n)
theorem field_case {k : Type} [Field k] [IsAlgClosed k] {X : AbS k g} {Q : Pic (pullback X.f X.f)}
    (hQ : IsBirigidified Q) {n : ℕ} (hn : 0 < n) (h : n • Q = 0) : Q = 0 := by
  induction Q using cl_ind with
  | h M hM =>
  rw [← cl_tensorPower hM n (invertible_tensorPower hM n), cl_eq_zero, ← tensorPow_eq] at h
  exact cl_eq_zero.2 (nonempty_iso_unit_of_tensorPow_iso_unit_of_birigidified k X.f X.L X.comm X.bundle g X.dim
    n hn M hM (hQ.slices _).1 (hQ.slices _).2 h)
theorem small_ext (bc : AbelianSchemeBaseChangeExists) [IsLocalRing R] [IsNoetherianRing R] (K : Ideal R) (hK : K * K = ⊥)
    (hm : IsLocalRing.maximalIdeal R * K = ⊥) {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q)
    (h : TrivOn Q (Ideal.Quotient.mk K)) : Q = 0 := by
  obtain ⟨X₀, gX, hb⟩ := bc R _ (Ideal.Quotient.mk K) g X
  rw [trivOn_iff hb] at h
  induction Q using cl_ind with
  | h M hM =>
  have hz : IsBirigidified (cl (𝟙_ (pullback X.f X.f).Modules) (inv_unit _)) := fun _ _ _ => ⟨map_zero _, map_zero _⟩
  have hk : RingHom.ker (algebraMap R (R ⧸ K)) = K := Ideal.mk_ker
  refine cl_eq_zero.2
    (X.bundle.nonempty_iso_of_pullback_iso_of_sliceAt_one_of_isPullback_of_ker_mul_self_of_isNoetherianRing
      (B₀ := R ⧸ K) Ideal.Quotient.mk_surjective (by rwa [hk]) (by rwa [hk]) X.L X₀.L gX hb.pb hb.add M _ hM
      (inv_unit _) ?_ (hQ.slices _).1 (hQ.slices _).2 (hz.slices _).1 (hz.slices _).2)
  refine (cl_eq (h := invertible_pullback (g2 hb) hM) (h' := invertible_pullback (g2 hb) (inv_unit _))).1 ?_
  rw [cl_pullback₂ _ hM, h, cl_pullback₂ _ (inv_unit _), cl_unit, map_zero]
end UnitaryShimuraModels.Cl
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicGeometry.Polarisation IsLocalRing
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.Cl
open AbS
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g}
theorem local_step (bc : AbelianSchemeBaseChangeExists) {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q) {I : Ideal R}
    (hI : ∀ (S : Type) [CommRing S] (φ : R →+* S), TrivOn Q φ ↔ I ≤ RingHom.ker φ)
    [IsLocalRing S] [IsNoetherianRing S] (φ : R →+* S) (h : I.map φ ≤ maximalIdeal S) : I.map φ = ⊥ := by
  set J := I.map φ with hJ
  set N := maximalIdeal S * J with hN
  have : Nontrivial (S ⧸ N) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top Ideal.mul_le_left)
  have : IsLocalRing (S ⧸ N) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have h0 : (maximalIdeal S).map (Ideal.Quotient.mk N) * J.map (Ideal.Quotient.mk N) = ⊥ := by
    rw [← Ideal.map_mul, Ideal.map_quotient_self]
  have hm : maximalIdeal (S ⧸ N) ≤ (maximalIdeal S).map (Ideal.Quotient.mk N) := fun x hx => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.mem_map_of_mem _ fun hs => hx (hs.map _)
  obtain ⟨X₁, gX, hb⟩ := bc R _ ((Ideal.Quotient.mk N).comp φ) g X
  have h1 : TrivOn Q ((Ideal.Quotient.mk (J.map (Ideal.Quotient.mk N))).comp ((Ideal.Quotient.mk N).comp φ)) :=
    (hI _ _).2 fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hr))
  have h2 := small_ext bc _ (le_bot_iff.1 (h0 ▸ Ideal.mul_mono_left (Ideal.map_mono h)))
    (le_bot_iff.1 (h0 ▸ Ideal.mul_mono_left hm)) (hQ.bc hb) ((trivOn_comp_iff hb Q _).1 h1)
  have h3 := (hI _ _).1 ((trivOn_iff hb Q).2 h2)
  refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) J (IsNoetherian.noetherian _) ?_
    (maximalIdeal_le_jacobson _)
  exact Ideal.map_le_iff_le_comap.2 fun r hr => (Ideal.Quotient.eq_zero_iff_mem (I := N) (a := φ r)).1 (h3 hr)
theorem eq_zero_of_points (bc : AbelianSchemeBaseChangeExists) [IsNoetherianRing R] {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q)
    (h : ∀ m : Ideal R, m.IsMaximal → ∃ (K : Type) (_ : CommRing K) (π : R →+* K),
      RingHom.ker π ≤ m ∧ TrivOn Q π) : Q = 0 := by
  obtain ⟨I, hI⟩ := exists_ideal hQ
  refine trivOn_id ((hI _ _).2 (le_trans (Ideal.le_of_localization_maximal (J := ⊥) fun m hm => ?_) bot_le))
  obtain ⟨K, _, π, h1, h2⟩ := h m hm
  rw [local_step bc hQ hI (algebraMap R (Localization.AtPrime m))
    (Localization.AtPrime.map_eq_maximalIdeal (I := m) ▸ Ideal.map_mono (((hI _ _).1 h2).trans h1))]
  exact bot_le
theorem eq_zero_of_injective {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q) {φ : R →+* S}
    (hφ : Function.Injective φ) (h : TrivOn Q φ) : Q = 0 := by
  obtain ⟨I, hI⟩ := exists_ideal hQ
  refine trivOn_id ((hI _ _).2 (((hI _ _).1 h).trans ?_))
  rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le
theorem eq_zero_of_nsmul (bc : AbelianSchemeBaseChangeExists) [IsNoetherianRing R] {Q : Pic (pullback X.f X.f)} (hQ : IsBirigidified Q)
    {n : ℕ} (hn : 0 < n) (h : n • Q = 0) : Q = 0 := by
  refine eq_zero_of_points bc hQ fun m hm => ?_
  let _ := Ideal.Quotient.field m
  let π : R →+* AlgebraicClosure (R ⧸ m) := (algebraMap (R ⧸ m) _).comp (Ideal.Quotient.mk m)
  obtain ⟨X₁, gX, hb⟩ := bc R _ π g X
  refine ⟨_, inferInstance, π, fun r hr => Ideal.Quotient.eq_zero_iff_mem.1
    ((map_eq_zero (algebraMap (R ⧸ m) (AlgebraicClosure (R ⧸ m)))).1 hr), (trivOn_iff hb Q).2 ?_⟩
  exact field_case (hQ.bc hb) hn (by rw [← map_nsmul, h, map_zero])
theorem mumford_sub (c d : Pic X.A) : mum (c - d) = mum c - mum d := bil_sub _ _ _ _
theorem mumford_nsmul (n : ℕ) (c : Pic X.A) : mum (n • c) = n • mum c := bil_nsmul _ _ _ _
theorem app_nsmul_id (n : ℕ) {T : SmallScheme₄} (t : T ⟶ Sp R) (x : X.Pt t) : Hom.app (n • Hom.id X) t x = n • x := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul]; exact map_zero (Pt.res X x.1 x.2)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, Hom.add_app, ih]
    exact congrArg (n • x + ·) (Subtype.ext (Category.comp_id x.1))
end UnitaryShimuraModels.Cl
namespace UnitaryShimuraModels
open AbS Cl
theorem clCalc_of_bcEx (bc : AbelianSchemeBaseChangeExists) : ClCalc := by
  intro R _ _ g g' X Y
  refine ⟨⟨fun M => (sameCl_iff_mum_cl_eq M.2 M.2).2 rfl, fun {M N} h => ?_, fun {M N P} h h' => ?_⟩,
    fun M M' hM hM' h => ?_, fun M M' N N' hM hM' hN hN' h h' => ?_, fun M M' n hM hM' hn => ?_,
    fun M n hM => ?_, fun φ M M' hM hM' h => ?_, fun M M' hM hM' h T _ _ x => ?_,
    fun M n hM T _ _ x => ?_, fun φ M hM T _ _ x h => ?_⟩
  · exact (sameCl_iff_mum_cl_eq N.2 M.2).2 ((sameCl_iff_mum_cl_eq M.2 N.2).1 h).symm
  · exact (sameCl_iff_mum_cl_eq M.2 P.2).2 (((sameCl_iff_mum_cl_eq M.2 N.2).1 h).trans ((sameCl_iff_mum_cl_eq N.2 P.2).1 h'))
  · refine (sameCl_iff hM hM').2 fun T t x y => ?_
    rw [← sub_eq_zero, ← bil_sub]
    exact bil_of_mem_loc ((locIso_iff _ hM hM').1 h) x y
  · refine (sameCl_iff (inv_tensor hM hN) (inv_tensor hM' hN')).2 fun T t x y => ?_
    rw [cl_tensor hM hN, cl_tensor hM' hN', bil_add, bil_add, (sameCl_iff hM hM').1 h, (sameCl_iff hN hN').1 h']
  · rw [sameCl_iff_mum_cl_eq (invertible_tensorPower hM n) (invertible_tensorPower hM' n), sameCl_iff_mum_cl_eq hM hM', cl_tensorPower hM, cl_tensorPower hM',
      mumford_nsmul, mumford_nsmul]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rw [← sub_eq_zero, ← mumford_sub]
    exact eq_zero_of_nsmul bc (isBirigidified_mumford _) hn (by rw [mumford_sub, nsmul_sub, h, sub_self])
  · refine (sameCl_iff (invertible_pullback _ hM) (invertible_tensorPower hM _)).2 fun T t x y => ?_
    rw [cl_pullback₂ _ hM, cl_tensorPower hM, bil_picPullback_eq_bil_app, app_nsmul_id, app_nsmul_id, bil_nsmul_left, bil_nsmul_right, bil_nsmul,
      ← mul_nsmul', sq]
  · refine (sameCl_iff (invertible_pullback _ hM) (invertible_pullback _ hM')).2 fun T t x y => ?_
    rw [cl_pullback₂ _ hM, cl_pullback₂ _ hM', bil_picPullback_eq_bil_app, bil_picPullback_eq_bil_app, (sameCl_iff hM hM').1 h]
  · simp only [inK_iff_pairing_eq_zero hM, inK_iff_pairing_eq_zero hM', (sameCl_iff hM hM').1 h]
  · simp only [inK_iff_pairing_eq_zero hM, inK_iff_pairing_eq_zero (invertible_tensorPower hM n), cl_tensorPower hM, bil_nsmul, map_nsmul, bil_nsmul_right]
  · refine (inK_iff_pairing_eq_zero (invertible_pullback _ hM) x).2 fun T' ψ y => ?_
    rw [cl_pullback₂ _ hM, bil_picPullback_eq_bil_app, Hom.app_res]
    exact (inK_iff_pairing_eq_zero hM _).1 h T' ψ _
theorem clRigid_of_bcEx (bc : AbelianSchemeBaseChangeExists) : ClRigid := by
  intro R R' _ _ φ g X X' gX M M' hb hM hM'
  have k : SameCl X' (pb gX M) (pb gX M') ↔ TrivOn (mum (cl M hM - cl M' hM')) φ := by
    rw [trivOn_iff hb, sameCl_iff_mum_cl_eq (invertible_pullback _ hM) (invertible_pullback _ hM'), cl_pullback₂ _ hM, cl_pullback₂ _ hM', mumford_pullbackClass hb,
      mumford_pullbackClass hb, mumford_sub, map_sub, sub_eq_zero]
  have k' : SameCl X M M' ↔ mum (cl M hM - cl M' hM') = 0 := by
    rw [sameCl_iff_mum_cl_eq hM hM', mumford_sub, sub_eq_zero]
  rw [k, k']
  refine ⟨fun _ h _ _ _ _ _ _ => by rw [h, map_zero], fun _ _ _ _ h => ?_, fun _ hφ =>
    ⟨eq_zero_of_injective (isBirigidified_mumford _) hφ, fun h =>
      LocIsoOnBase.of_pullback_of_isPullback_of_injective φ hφ X.L X.bundle M M' hM hM' gX hb.pb h⟩⟩
  refine eq_zero_of_points bc (isBirigidified_mumford _) fun m hm => ⟨R', inferInstance, φ, ?_, h⟩
  rw [eq_maximalIdeal hm]
  exact le_maximalIdeal (RingHom.ker_ne_top φ)
end UnitaryShimuraModels
end
end
