import Gln.ArtinConjecture.GaloisFields.Families.RamificationAndTwists.TwistReadingStatements
import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.InvariantRamification
import Gln.ArtinConjecture.GaloisFields.Families.FamilyModel.MovedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.CharacterSums
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.ClassGroupAndUnits
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.DualRestrictionSymmetry
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (WD lf)

theorem rho_ne {x : LocalCorrespondence.LF} (U : WD x 1) (u : x.W) : U.ρ u 0 0 ≠ 0 := by
  have h := ArtinGaloisProofs.InertiaCharacterMatching.val_mul U u u⁻¹
  rw [mul_inv_cancel, map_one, Matrix.one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h.symm

theorem localParameter_of_eqv {K : Fld} [NumberField K] {n : ℕ} {φ ψ : RamanujanSelberg.G K n → ℂ} (cφ : IsAlmostSphericalCuspForm φ) (cψ : IsAlmostSphericalCuspForm ψ)
    (e : ArtinGaloisProofs.InvariantCyclicDescent.Eqv ψ φ) {r : LocalCorrespondence.Rec} {w : RamanujanSelberg.Pl K} {V : WD (lf w) n} (h : ArtinGalois.Aut.HasFiniteLocalParameter r w ψ V) :
    ArtinGalois.Aut.HasFiniteLocalParameter r w φ V := by
  obtain ⟨σ, ⟨-, T, hT0, hTg, hTy⟩, hiso⟩ := h
  refine ⟨σ, ⟨cφ.2, T, hT0, hTg, fun y hy => ⟨(hTy y hy).1, ?_⟩⟩, hiso⟩
  filter_upwards [(hTy y hy).2, e, ArtinGaloisProofs.InvariantCyclicDescent.eventually_satake_pr cψ] with u h1 h2 h3 a ha
  rw [← ArtinGaloisProofs.InvariantCyclicDescent.satakeParameter_eq cφ ha, ← h2]
  exact h1 _ h3

theorem perm_dual {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) {U : Fin n → WD x 1} {Uc : Fin n → WD y 1}
    {V : WD x n} {V' V'' : WD y n} (hU : WD.IsSum U 0 V) (hUc : WD.IsSum Uc 0 V'') (hr : WD.IsRes e V V')
    (hd : WD.IsDual V' V'') :
    ∃ σ : Equiv.Perm (Fin n), ∀ k u' u, e.Im u' u → (Uc (σ k)).ρ u' 0 0 * (U k).ρ u 0 0 = 1 := by
  obtain ⟨J, hJ, hJρ, -⟩ := ArtinGaloisProofs.f42.sum_mat hU
  obtain ⟨Jc, hJc, hJcρ, -⟩ := ArtinGaloisProofs.f42.sum_mat hUc
  obtain ⟨X, -, hX⟩ := hr
  obtain ⟨Bm, -, hB⟩ := hd
  let M : Matrix (Fin n) (Fin n) ℂ := Jcᵀ * Bm.valᵀ * X.val * J
  have key : ∀ u' u, e.Im u' u →
      Matrix.diagonal (fun k => (Uc k).ρ u' 0 0) * M * Matrix.diagonal (fun k => (U k).ρ u 0 0) = M := by
    intro u' u hu
    have h1 := hJρ u
    have h2 := hJcρ u'
    have h3 := hX u' u hu
    have h4 := hB u'
    calc Matrix.diagonal (fun k => (Uc k).ρ u' 0 0) * M * Matrix.diagonal (fun k => (U k).ρ u 0 0)
        = (Jc * Matrix.diagonal (fun k => (Uc k).ρ u' 0 0))ᵀ * Bm.valᵀ * X.val *
            (J * Matrix.diagonal (fun k => (U k).ρ u 0 0)) := by
          simp only [M, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = (V''.ρ u' * Jc)ᵀ * Bm.valᵀ * (X.val * V.ρ u) * J := by
          rw [← h1, ← h2]; simp only [Matrix.mul_assoc]
      _ = Jcᵀ * ((V'.ρ u')ᵀ * Bm.val * V''.ρ u')ᵀ * X.val * J := by
          rw [← h3]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = M := by rw [h4]
  have hM : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp only [M, Matrix.det_mul, Matrix.det_transpose]
    refine (((Matrix.isUnit_iff_isUnit_det _).1 hJc).mul ?_).mul ?_ |>.mul ((Matrix.isUnit_iff_isUnit_det _).1 hJ)
    · exact (Matrix.isUnit_iff_isUnit_det _).1 Bm.isUnit
    · exact (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ k, M (σ k) k ≠ 0 := by
    by_contra hc
    push Not at hc
    have hd : M.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      obtain ⟨k, hk⟩ := hc σ
      exact (congrArg (fun z => Equiv.Perm.sign σ • z)
        (Finset.prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ k) hk)).trans (smul_zero _)
    exact ((Matrix.isUnit_iff_isUnit_det M).1 hM).ne_zero hd
  refine ⟨σ, fun k u' u hu => ?_⟩
  have h := congrFun (congrFun (key u' u hu) (σ k)) k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have h' : ((Uc (σ k)).ρ u' 0 0 * (U k).ρ u 0 0) * M (σ k) k = 1 * M (σ k) k := by
    rw [one_mul]; nth_rewrite 2 [← h]; ring
  exact mul_right_cancel₀ (hσ k) h'

theorem natDeg_prod {p : ℕ} [Fact p.Prime] {ι : Type} (T : Finset ι) (a : ι → Ql p) (ha : ∀ j ∈ T, a j ≠ 0) :
    (∏ j ∈ T, (1 - C (a j) * X)).natDegree = T.card := by
  have h1 : ∀ j ∈ T, (1 - C (a j) * X : (Ql p)[X]).natDegree = 1 := fun j hj => by
    have e : (C (a j) * X : (Ql p)[X]).natDegree = 1 := natDegree_C_mul_X _ (ha j hj)
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [e, natDegree_one]; exact Nat.one_pos), e]
  rw [natDegree_prod _ _ fun j hj h0 => by
    have := h1 j hj; rw [h0, natDegree_zero] at this; exact zero_ne_one this]
  rw [Finset.sum_congr rfl h1]; simp

theorem eul_deg {B : Base} (hI : AutomorphicInputs) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (cφ : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a0 : LocalCorrespondence.ArtinMapFamily} {ε0 : LocalCorrespondence.EpsilonFactorFunction} {r0 : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a0 ε0 r0) {V0 : WD (lf w) n}
    (hV0 : ArtinGalois.Aut.HasFiniteLocalParameter r0 w φ V0) {U : Fin n → WD (lf w) 1} (hU : WD.IsSum U 0 V0) (η : Gal K →* ℂˣ)
    (E : (lf w).W →* ℂˣ) (hE : ∀ i u g, RegularReciprocity.St.Over w i → RegularReciprocity.St.IsWeilGroupImage i u g → galoisCharacterValue η g = E u) :
    ∃ P : (Ql B.p)[X], EulTw B w φ η P ∧
      P.natDegree = (Finset.univ.filter fun j =>
        ∀ u : (lf w).W, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 * (E u : ℂ) = 1).card := by
  have hall : ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → WD.IsSum U 0 V := by
    intro ar' ε' r' hL' W hW
    obtain ⟨σ, hσ, hiso⟩ := hW
    have hW' : ArtinGalois.Aut.HasFiniteLocalParameter r0 w φ W :=
      ⟨σ, hσ, ArtinGaloisProofs.StrongMultiplicityOneSatake₂.wdIso_trans (hI.llc.2.2.2.2.2.1 a0 ε0 r0 ar' ε' r' hL hL' _ _ σ) hiso⟩
    exact ArtinGaloisProofs.F8f_ord.sum_iso hU (ArtinGaloisProofs.StrongMultiplicityOneSatake₂.finiteParameter_unique hn φ cφ.1 hL w W V0 hW' hV0)
  obtain ⟨i0, hi0⟩ := ArtinGaloisProofs.e_loc3.over_ex w
  obtain ⟨Φ0, hΦ0⟩ := (hI.llc.2.1.1 (lf w)).2.2
  obtain ⟨g0, hg0, hg0K⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 Φ0
  refine ⟨_, ArtinGaloisProofs.InertiaCharacterMatching.eul (B := B) η (θ := fun j u => (U j).ρ u 0 0) (fun _ _ _ => rfl) hall i0 Φ0 g0 hi0 hΦ0
    hg0, ?_⟩
  have hchv : galoisCharacterValue η g0 ≠ 0 := by rw [galoisCharacterValue, dif_pos hg0K]; exact Units.ne_zero _
  rw [natDeg_prod _ _ fun j _ => (map_ne_zero B.iC.symm).2 (mul_ne_zero (rho_ne _ _) hchv)]
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro h u hu
    obtain ⟨g', hg', -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi0 u
    rw [← hE i0 u g' hi0 hg']
    exact h u g' hu hg'
  · intro h u g' hu hg'
    rw [hE i0 u g' hi0 hg']
    exact h u hu

theorem character_conj_eq₃ {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f) (η : Y.Ch)
    {g : AbsGaloisRat} (hg : g ∈ Gal D.F) {h : AbsGaloisRat} (hh : h ∈ Gal D.K) (hc : g * h * g⁻¹ ∈ Gal D.K) :
    η.1 ⟨g * h * g⁻¹, hc⟩ = η.1 ⟨h, hh⟩ := by
  obtain ⟨-, -, -, hnorm, σ, -, hpow⟩ := Y.cF
  have hFK : ∀ x ∈ Gal D.K, x ∈ Gal D.F := fun x hx => by
    unfold DworkFamily.St.Gal at hx ⊢
    rw [IntermediateField.mem_fixingSubgroup_iff] at hx ⊢
    exact fun y hy => hx y (D.hFK hy)
  have comm : ∀ a ∈ Gal D.F, ∀ b ∈ Gal D.F, ∀ y ∈ D'.F, a (b y) = b (a y) := by
    intro a ha b hb y hy
    obtain ⟨m, hm⟩ := hpow a ha
    obtain ⟨m', hm'⟩ := hpow b hb
    rw [hm (b y) (hnorm b hb y hy), hm' y hy, hm' (a y) (hnorm a ha y hy), hm y hy, ← AlgEquiv.mul_apply,
      ← AlgEquiv.mul_apply, ← pow_add, ← pow_add, add_comm]
  have hF' : g * h * g⁻¹ * h⁻¹ ∈ Gal D'.F := by
    unfold DworkFamily.St.Gal
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hh' := hFK h hh
    have hy : g⁻¹ (h⁻¹ x) ∈ D'.F := hnorm _ (inv_mem hg) _ (hnorm _ (inv_mem hh') x hx)
    simp only [AlgEquiv.mul_apply]
    rw [comm g hg h hh' _ hy]
    simp [← AlgEquiv.mul_apply]
    rw [AlgEquiv.mul_apply]
    exact AlgEquiv.apply_symm_apply h x
  have hm : g * h * g⁻¹ * h⁻¹ ∈ Gal D.K := mul_mem hc (inv_mem hh)
  have hK' : g * h * g⁻¹ * h⁻¹ ∈ Gal D'.K := by
    show _ ∈ IntermediateField.fixingSubgroup D'.K
    rw [Y.hK, IntermediateField.fixingSubgroup_sup]
    exact ⟨hm, hF'⟩
  have e : (⟨g * h * g⁻¹, hc⟩ : Gal D.K) = ⟨g * h * g⁻¹ * h⁻¹, hm⟩ * ⟨h, hh⟩ :=
    Subtype.ext (by simp)
  rw [e, map_mul, η.2 _ hK', one_mul]

theorem over_tr {K : Fld} [NumberField K] {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf w) (lf w')) {g : AbsGaloisRat} (s : K ≃+* K)
    (hs : ∀ x : K, (s x : Qb) = g x) (hef : ∀ x : K, e.f (algebraMap K _ x) = algebraMap K _ (s x))
    (hgi : ∀ x ∈ K, g⁻¹ x ∈ K) {i : Qb →+* (lf w).Kb} (hi : RegularReciprocity.St.Over w i) :
    RegularReciprocity.St.Over w' ((e.b : (lf w).Kb →+* (lf w').Kb).comp (i.comp (g⁻¹ : AbsGaloisRat).toAlgHom.toRingHom)) := by
  intro a
  have hb : g⁻¹ (a : Qb) ∈ K := hgi a a.2
  have hsa : s ⟨g⁻¹ (a : Qb), hb⟩ = a := Subtype.ext (by
    rw [hs]; show g (g⁻¹ (a : Qb)) = a; rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
  have h1 := hi ⟨g⁻¹ (a : Qb), hb⟩
  show e.b (i (g⁻¹ (a : Qb))) = _
  rw [show i (g⁻¹ (a : Qb)) = i ((⟨g⁻¹ (a : Qb), hb⟩ : K) : Qb) from rfl, h1, e.comm, hef, hsa]

theorem img_tr {K : Fld} [NumberField K] {w w' : RamanujanSelberg.Pl K} (e : LocalCorrespondence.Ext (lf w) (lf w')) {g : AbsGaloisRat}
    {i : Qb →+* (lf w).Kb} {u : (lf w).W} {u' : (lf w').W} {h : AbsGaloisRat} (hu : e.Im u' u) (hh : RegularReciprocity.St.IsWeilGroupImage i u h) :
    RegularReciprocity.St.IsWeilGroupImage ((e.b : (lf w).Kb →+* (lf w').Kb).comp (i.comp (g⁻¹ : AbsGaloisRat).toAlgHom.toRingHom)) u' (g * h * g⁻¹) := by
  intro x
  show e.b (i (g⁻¹ ((g * h * g⁻¹) x))) = u'.1.1 (e.b (i (g⁻¹ x)))
  rw [← hu, ← hh, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply h,
    show g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ by group]

theorem im_back {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) (u' : y.W) (hu' : LocalCorrespondence.LF.deg u' = 0) :
    ∃ u : x.W, LocalCorrespondence.LF.deg u = 0 ∧ e.Im u' u := by
  obtain ⟨u, hu0, him⟩ := ArtinGaloisProofs.e_s3.lift_inertia (ArtinGaloisProofs.DescentAtP.extInv e hd) (ArtinGaloisProofs.DescentAtP.extInv_deg e hd)
    (ArtinGaloisProofs.a5_l5s.q_eq e hd) u' hu'
  refine ⟨u, hu0, fun z => ?_⟩
  have h1 := him (e.b z)
  change e.b.symm (u'.1.1 (e.b z)) = u.1.1 (e.b.symm (e.b z)) at h1
  rw [RingEquiv.symm_apply_apply] at h1
  rw [← h1, RingEquiv.apply_symm_apply]

end ArtinGaloisProofs.DualRestrictionSymmetry
