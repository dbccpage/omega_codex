import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kg

theorem not_same {F : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (far : Far P P') : ¬ Same F P P' := by
  rintro ⟨g, -, rfl⟩
  obtain ⟨p, hp, m⟩ := @exists_prime_under P hP
  refine far p hp m ?_
  have := Ideal.smul_mem_pointwise_smul g (p : Zb) P m
  rwa [show g • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g) p] at this

theorem tow (hFl : PolarisedDeformation.K.Fl) {K : Fld} (hK : Fd K) {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (far : Far P P') {N : Fld} (fN : FiniteDimensional ℚ N)
    (hN : ∀ g ∈ loc (kp K) P, ∀ h ∈ loc K P ⊓ Gal N, g * h * g⁻¹ ∈ Gal N) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ loc K₁ P ≤ Gal N ∧ loc K P ⊓ Gal N ≤ Gal K₁ ∧ loc K P' ≤ Gal K₁ := by
  have fk : FiniteDimensional ℚ K := hK.1.fd
  have fF : FiniteDimensional ℚ (kp K) := hu.fd_le hK.1.le
  have far' : Far P' P := fun p hp m m' => far p hp m' m
  have ne : P ≠ P' := by
    rintro rfl
    obtain ⟨p, hp, m⟩ := @exists_prime_under P hP
    exact far p hp m m
  have reps : GreenbergWilesCohomology.Reps (kp K) {P, P'} := ⟨by simp [hP, hP'], fun Q hQ Q' hQ' hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ hQ'
    rcases hQ with rfl | rfl <;> rcases hQ' with rfl | rfl
    · rfl
    · exact absurd hs (not_same hP far)
    · exact absurd hs (not_same hP' far')
    · rfl⟩
  let Nf : Ideal Zb → Fld := fun Q => if Q = P then N else K
  have n1 : Nf P = N := if_pos rfl
  have n2 : Nf P' = K := if_neg ne.symm
  obtain ⟨K₁, t, f, -, -, H⟩ := hFl.1 K (kp K) {P, P'} Nf hK fF
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ reps (fun Q hQ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · rw [n1]; exact ⟨fN, hN⟩
      · rw [n2]; exact ⟨fk, fun g hg h hh => hu.gal_normal hK hg.2 hh.2⟩)
  have H1 : ∀ Q ∈ ({P, P'} : Finset (Ideal Zb)), ∀ x, x ∈ loc K₁ Q ↔ x ∈ loc K Q ⊓ Gal (Nf Q) := fun Q hQ x => by
    simpa using (H Q hQ 1 (one_mem _)).2 x
  have a := H1 P (by simp)
  have b := H1 P' (by simp)
  rw [n1] at a
  rw [n2] at b
  exact ⟨K₁, t, f, fun x hx => ((a x).1 hx).2, fun x hx => ((a x).2 hx).2,
    fun x hx => ((b x).2 ⟨hx, hx.2⟩).2⟩

variable {l n : ℕ} [Fact l.Prime]

theorem perm_of_det {T : Matrix (Fin n) (Fin n) ℂ} (dT : T.det ≠ 0) : ∃ σ : Equiv.Perm (Fin n), ∀ i, T (σ i) i ≠ 0 := by
  by_contra! hh
  refine dT ?_
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i, hi⟩ := hh σ
  have : ∏ j, T (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [this, smul_zero]

theorem rel_of_inertialType {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {X X' : Multiset (G → ℂ)}
    (h : InT ι K P R X) (h' : InT ι K P R X') :
    Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X' := by
  obtain ⟨χ, Y, rfl, d⟩ := h
  obtain ⟨χ', Y', rfl, d'⟩ := h'
  let φ := ι.toRingHom.mapMatrix (m := Fin n)
  obtain ⟨T, hT⟩ : ∃ T, T = φ (Y' * Y⁻¹).val := ⟨_, rfl⟩
  have uT : IsUnit T := hT ▸ (Y' * Y⁻¹).isUnit.map φ
  obtain ⟨σ, hσ⟩ := perm_of_det ((Matrix.isUnit_iff_isUnit_det _).1 uT).ne_zero
  have key : ∀ g ∈ Ine P ⊓ Gal K, ∀ i, χ i g = χ' (σ i) g := fun g hg i => by
    have e : (Y' * gen R g * Y'⁻¹) * (Y' * Y⁻¹) = (Y' * Y⁻¹) * (Y * gen R g * Y⁻¹) := by group
    have e1 : φ (Y' * gen R g * Y'⁻¹).val * T = T * φ (Y * gen R g * Y⁻¹).val := by
      rw [hT, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, e]
    have a : φ (Y' * gen R g * Y'⁻¹).val = Matrix.diagonal fun j => χ' j g := d' g hg
    have b : φ (Y * gen R g * Y⁻¹).val = Matrix.diagonal fun j => χ j g := d g hg
    rw [a, b] at e1
    have e2 := congrFun (congrFun e1 (σ i)) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at e2
    exact (mul_left_cancel₀ (hσ i) e2).symm
  have e : (Finset.univ.val.map χ' : Multiset (G → ℂ)) = Finset.univ.val.map (χ' ∘ σ) := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  rw [e]
  exact Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun i _ g hg => key g hg i)

theorem isPotentiallyPrincipalSeries_rel {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {P : Ideal Zb} {X X' : Multiset (G → ℂ)}
    (h : IsPotentiallyPrincipalSeries π P X) (r : Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X X') : IsPotentiallyPrincipalSeries π P X' := by
  obtain ⟨K₂, _, h₂, hn, A₂, t₂, i₂, u₂, w₂, hP, Y, a, b, c⟩ := h
  exact ⟨K₂, inferInstance, h₂, hn, A₂, t₂, i₂, u₂, w₂, hP, Y, a, b,
    kb.rel_comp (fun _ _ _ p q g hg => (p g hg).trans (q g ⟨hg.1, Gal_anti h₂ hg.2⟩)) c r⟩

theorem isUnlinkedPrincipalSeries_of_decomposition_le (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) {K L K₁ : Fld} [NumberField K] [NumberField L] [NumberField K₁]
    (hK : Fd K) {π : Cusp K (Fin n)} {π₁ : Cusp K₁ (Fin n)} (hn : 0 < n) (u₁ : π₁.Unitary) (tL : FieldTower₃ K L)
    (t₁ : FieldTower₃ K K₁) (hL : K ≤ L) (bc : IsWeakBaseChangeOf π π₁) {A : Isob L} (uA : AutomorphicTensorProduct.Unit A) (bA : WBC hL {cf π hn} A)
    {P : Ideal Zb} {hP : P.IsMaximal} {X : Multiset (G → ℂ)} (ps : kb3.IsobaricPrincipalSeriesAtPoint A P hP X) (l : loc K₁ P ≤ Gal L) :
    IsUnlinkedPrincipalSeries π₁ P X := by
  have a₁ : FieldTower₃ K₁ (K₁ ⊔ L) := ke.fieldTower_sup_of_towers hK tL t₁
  have a₂ : FieldTower₃ L (K₁ ⊔ L) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK t₁ tL
  have f₁ := ke.fieldTower_isUnramifiedCMField_and_le t₁ hK
  have f₄ := ke.fieldTower_isUnramifiedCMField_and_le a₁ f₁.1
  let := da.nf f₄.1
  obtain ⟨hle, _, w⟩ := bc
  obtain ⟨A₄, u₄, b₄⟩ := da.exists_weakBaseChange_of_fieldTower S a₁ f₄.2 {cf π₁ hn} (kb3.unitary_singleton_of_unitary hn u₁)
  obtain ⟨A₅, u₅, b₅⟩ := da.exists_weakBaseChange_of_fieldTower S a₂ le_sup_right A uA
  obtain rfl := da.weakBaseChange_unique₃ S u₄ u₅ (da.weakBaseChange_trans S w b₄) (da.weakBaseChange_trans S bA b₅)
  exact (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (kb3.unlinkedIsobaric_of_principalSeriesAtPoint (kb3.psv_descent_of_loc_le_gal S B2 a₁ f₄.2 (kb3.unitary_singleton_of_unitary hn u₁) u₄ b₄
    (fun x hx => mem_Gal_sup.2 ⟨hx.2, l hx⟩) (kb3.psv_baseChange S B2 a₂ le_sup_right uA u₄ b₅ ps)))

def C1 : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (P₁ : Ideal Zb), Rg π → Spl K P₁ → IsSupercuspidalAt₂ π P₁ → (l : Zb) ∉ P₁ → ∀ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Cmp π ι R

theorem c1 (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hSat : hu.SatakeBaseChangeSplit) (hFl : PolarisedDeformation.K.Fl) (hCh : Chebotarev) : C1 :=
  fun _ _ _ _ _ _ _ _ hr hs hc hn R ha ss => hu.compatible_of_isAttached_of_semisimple hAt hUp hBc hSat hFl hCh hr hs hc hn R ha ss

theorem up (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hG : C1) {K K₁ : Fld} [NumberField K] [NumberField K₁]
    {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P' : Ideal Zb} {R : Rep n (Ol l)} (hr : Rg π) (ha : IsAttachedIntegerExponent π ι (hf n) R)
    (hs : Spl K P') (hc : IsSupercuspidalAt₂ π P') (hl' : (l : Zb) ∉ P') (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (t : FieldTower₃ K K₁)
    (sp : loc K P' ≤ Gal K₁) : ∃ π₁ : Cusp K₁ (Fin n), π₁.Unitary ∧ IsWeakBaseChangeOf π π₁ ∧ Rg π₁ ∧ IsAttachedIntegerExponent π₁ ι (hf n) R ∧
      Spl K₁ P' ∧ IsSupercuspidalAt₂ π₁ P' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K₁) (gen R) ∧ Cmp π₁ ι R := by
  have hn : 0 < n := by have := hr.one; omega
  obtain ⟨π₁, u₁, bc⟩ := hBc n K K₁ π P' hn hr.fd t hr.conjSelfDual₂.1 hc sp
  have U := hUp n K K₁ π π₁ hr.fd t hr.conjSelfDual₂.1 u₁ bc
  have r₁ := U.2.2.2.2.1 hr
  have a₁ := ((hAt l n K ι π (hf n) R hn hr.conjSelfDual₂.1 ha).1 K₁ π₁ (hu.le_of_fieldTower₂ t)).1 bc
  have s₁ := (U.2.2.2.2.2.2 P').1 hs
  have c₁ := ((U.2.2.2.2.2.2 P').2.2.2.2.2.2.2.2 sp).2.1 hc
  have ss₁ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff n l K K₁ (gen R) r₁.fd.1.fd (hu.le_of_fieldTower₂ t) (hu.hom_gen ha.1.1) ss
  exact ⟨π₁, u₁, bc, r₁, a₁, s₁, c₁, ss₁, hG l n K₁ ι π₁ P' r₁ s₁ c₁ hl' R a₁ ss₁⟩

end PolarisedDeformation.kg
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ch cc cN)
open WeilDeligneTheory (ptV chQ)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.kg
variable {l n : ℕ} [Fact l.Prime]

theorem cl1 (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit)
    (hG : C1) {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {P P' : Ideal Zb}
    {R : Rep n (Ol l)} (hr : Rg π) (ha : IsAttachedIntegerExponent π ι (hf n) R) (hs : Spl K P') (hc : IsSupercuspidalAt₂ π P') (hl' : (l : Zb) ∉ P')
    (far : Far P P') (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (hl : (l : Zb) ∉ P) {X : Multiset (G → ℂ)}
    (h : IsPotentiallyPrincipalSeries π P X) : InT ι K P R X := by
  obtain ⟨L, _, hL, hn, hP, A, tL, nL, iL, uA, bA, ps⟩ := kb3.isPotentiallyPrincipalSeries_L S B2 hFl hr.fd hr.conjSelfDual₂.1 h
  obtain ⟨K₁, t₁, f₁, c1, c2, c3⟩ := tow hFl hr.fd hP hc.1 far (N := L) inferInstance
    fun g hg h hh => nL g hg.2 h hh.2
  let := da.nf f₁
  obtain ⟨π₁, u₁, bc, -, -, s₁, sc₁, -, cmp⟩ := up hAt hUp hBc hG hr ha hs hc hl' ss t₁ c3
  have auxiliary_property := isUnlinkedPrincipalSeries_of_decomposition_le S B2 hr.fd hn u₁ tL t₁ hL bc uA bA ps c1
  obtain ⟨χ, Y, e, d⟩ := ((cmp.2 P hP ⟨P', s₁, sc₁, hl', far⟩).1 hl).2 X auxiliary_property
  refine ⟨χ, Y, e, fun g hg => d g ⟨hg.1, c2 ⟨LocalLiftingRing.B.mem_loc_of_mem_inertia hg, ?_⟩⟩⟩
  have := iL 1 (one_mem _)
  rw [one_smul] at this
  exact this hg

theorem triv {ι : Ql l ≃+* ℂ} {K : Fld} {P : Ideal Zb} {R : Rep n (Ol l)} {X : Multiset (G → ℂ)}
    (h : InT ι K P R X) (u : Unram K P R) :
    Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g) X (Multiset.replicate n (1 : G → ℂ)) := by
  obtain ⟨χ, Y, rfl, d⟩ := h
  refine kb.rel_rep.2 ⟨by simp, fun ξ hξ g hg => ?_⟩
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hξ
  have e := d g hg
  have g1 : gen R g = 1 := by
    unfold gen
    rw [u g hg]
    simp
  rw [g1, mul_one, mul_inv_cancel, Units.val_one] at e
  have e2 := congrFun (congrFun e j) j
  simpa using e2.symm

theorem exp_dn {a a' : Fld} [NumberField a] [NumberField a'] (h : a ≤ a') {v : AutomorphicTensorProduct.Pl a} {w : AutomorphicTensorProduct.Pl a'} (e : und h w = v)
    {χ : BaseChangeAndInduction.Chr (ptV a v)} (c : Continuous χ) {z : ℂ} (hz : cN h w χ = nu (ptV a' w) z) :
    ∃ s : ℂ, s.re = z.re ∧ ∀ b, ‖(χ b : ℂ)‖ = ‖(nu _ s b : ℂ)‖ := by
  obtain ⟨s, ξ, N, N0, -, hN, rfl⟩ := BaseChangeAndInduction.SupportCharacterSeparation.fin_char c
  have uξ : ∀ b, ‖(ξ b : ℂ)‖ = 1 := fun b => Complex.norm_eq_one_of_pow_eq_one (n := N)
    (by rw [← Units.val_pow_eq_pow_val, hN]; rfl) N0.ne'
  refine ⟨s, (kb.re_eq (ptV a' w) fun b => ?_).symm, fun b => ?_⟩
  · rw [← hz, ← AutomorphicTensorProduct.nu_comp_norm h v w e s]
    have E : ∀ μ : BaseChangeAndInduction.Chr (ptV a v), cN h w μ b = μ (LocalCoefficients.BaseChangeRankOne.nmP (ptV a v) (ptV a' w) h b) := fun _ => rfl
    rw [E, E, MonoidHom.mul_apply, Units.val_mul, norm_mul, uξ, one_mul]
  · rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, uξ, one_mul]

theorem sph_step (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) {a a' : Fld} [NumberField a] [NumberField a'] {d s σ η}
    (C : CycExt a a' d s σ η) (st : Step d a a') {ι : Ql l ≃+* ℂ} {π : Cusp a (Fin n)} {π' : Cusp a' (Fin n)}
    {R : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal) (uπ : π.Unitary) (uπ' : π'.Unitary) (bc : IsWeakBaseChangeOf π π')
    (cmp : ∀ X, IsUnlinkedPrincipalSeries π P X → InT ι a P R X) (unr : Unram a P R) (sph : Sph π' P) : Sph π P := by
  have hd := st.2.2.1
  by_cases sp : AutomorphicTensorProduct.SplitIn C.le (pt a P hP).v
  · have := (ke.splitIn_iff a a' P hP C.le).1 sp 1 (one_mem _)
    rw [one_smul] at this
    exact kb2.sph_dn_spl S B2 (.single ⟨d, st⟩) uπ uπ' bc this sph
  obtain ⟨hle, hn, wbc⟩ := bc
  have pl := AutomorphicTensorProduct.places a a' d s σ η C hd (pt a P hP).v
  obtain ⟨w, hw⟩ := pl.2.2.1.1 sp
  have e := ka.under_place_point C.le P hP
  obtain rfl : (pt a' P hP).v = w := by
    have := (pl.1 (pt a' P hP).v).2 e
    rw [hw] at this
    exact Finset.mem_singleton.1 this
  have L := (S.locN a a' d s σ η C hd _ _ hw).1 {cf π hn} {cf π' hn} (kb3.unitary_singleton_of_unitary hn uπ) (kb3.unitary_singleton_of_unitary hn uπ') wbc
  obtain ⟨_, hs⟩ := sph
  obtain ⟨Z, eZ, bZ⟩ := kb.sph_supp S.glob S.exp hn uπ' hs
  have eS := (kb2.support_isobaric_singleton hn).trans eZ
  have ps : BaseChangeAndInduction.PS (isobaricSupport {cf π hn} (pt a P hP).v) := L.2.1 fun b m => by
    rw [eS] at m
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨nu _ z, BaseChangeAndInduction.nu_cont z, by rw [AutomorphicTensorProduct.nu_comp_norm C.le _ _ e]⟩
  obtain ⟨Y, cY, e1, e2⟩ := L.1 ps
  have psv : kb3.IsobaricPrincipalSeriesAtPoint {cf π hn} P hP (Y.map fun χ => chQ (pt a P hP) χ) := by
    refine ⟨Y, e1, fun χ m => ⟨cY χ m, ?_⟩, Multiset.rel_map_right.2
      (Multiset.rel_refl_of_refl_on fun χ _ g _ => rfl)⟩
    have m' : ch (cN C.le (pt a' P hP).v χ) ∈ isobaricSupport {cf π' hn} (pt a' P hP).v := by
      rw [e2]
      exact Multiset.mem_map_of_mem (fun χ => ch (cN C.le (pt a' P hP).v χ)) m
    rw [eS] at m'
    obtain ⟨z, hz, hc⟩ := Multiset.mem_map.1 m'
    obtain ⟨s', r, n'⟩ := exp_dn C.le e (cY χ m) (BaseChangeAndInduction.charClass_injective hc).symm
    exact ⟨s', r ▸ bZ z hz, n'⟩
  have auxiliary_property := (kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).2 (kb3.unlinkedIsobaric_of_principalSeriesAtPoint psv)
  exact kb.spherical_of_principalSeries_replicate_one S.glob hn (kb.isUnlinkedPrincipalSeries_of_rel auxiliary_property (triv (cmp _ auxiliary_property) unr))

end PolarisedDeformation.kg
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC cf)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation
namespace kg
variable {l n : ℕ} [Fact l.Prime]

theorem chain (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (hG : C1) {K₁ : Fld}
    [NumberField K₁] {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P P' : Ideal Zb} (hP : P.IsMaximal) (hl' : (l : Zb) ∉ P')
    (far : Far P P') (hl : (l : Zb) ∉ P) {π₁ : Cusp K₁ (Fin n)} (hn : 0 < n) (u₁ : π₁.Unitary) (sph : Sph π₁ P)
    {a : Fld} (t : FieldTower₃ a K₁) : ∀ [NumberField a] (_ : a ≤ K₁) (π : Cusp a (Fin n)), Rg π → IsAttachedIntegerExponent π ι (hf n) R →
      Spl a P' → IsSupercuspidalAt₂ π P' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal a) (gen R) → Unram a P R → loc a P' ≤ Gal K₁ → IsWeakBaseChangeOf π π₁ → Sph π P := by
  refine da.fieldTower_induction_bottom (Q := fun a _ _ => ∀ π : Cusp a (Fin n), Rg π → IsAttachedIntegerExponent π ι (hf n) R →
      Spl a P' → IsSupercuspidalAt₂ π P' → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal a) (gen R) → Unram a P R → loc a P' ≤ Gal K₁ → IsWeakBaseChangeOf π π₁ → Sph π P)
    (fun π hr _ _ _ _ _ _ bc => ?_) (fun a b _ _ _ _ d s σ η C h st _ _ t ih π hr ha hs hc ss un sp bc => ?_) t
  · obtain ⟨_, _, w⟩ := bc
    have e := da.weakBaseChange_unique₃ S (kb3.unitary_singleton_of_unitary hn u₁) (kb3.unitary_singleton_of_unitary hn hr.conjSelfDual₂.1) w (da.weakBaseChange_refl _ _)
    obtain ⟨hP', q⟩ := sph
    refine ⟨hP', (kb2.spherical_isobaric_singleton_iff hn).1 ?_⟩
    rw [← e]
    exact (kb2.spherical_isobaric_singleton_iff hn).2 q
  · have ta : FieldTower₃ a b := .single ⟨d, st⟩
    have lo : loc b P' ≤ Gal K₁ := fun x hx => sp (hu.loc_anti C.le P' hx)
    obtain ⟨π', u', bc', r', a', s', c', ss', -⟩ := up hAt hUp hBc hG hr ha hs hc hl' ss ta
      fun x hx => Gal_anti h (sp hx)
    obtain ⟨π₂, u₂, _, _, w₃⟩ := hBc n b K₁ π' P' hn st.2.1 t u' c' lo
    have w₁ := bc.2.2
    have w₂ := bc'.2.2
    have e := da.weakBaseChange_unique₃ S (kb3.unitary_singleton_of_unitary hn u₁) (kb3.unitary_singleton_of_unitary hn u₂) w₁ (da.weakBaseChange_trans S w₂ w₃)
    have bc₃ : IsWeakBaseChangeOf π' π₁ := ⟨h, hn, by rw [e]; exact w₃⟩
    have s1 := ih π' r' a' s' c' ss' (fun g hg => un g ⟨hg.1, Gal_anti C.le hg.2⟩) lo bc₃
    exact sph_step S B2 C st hP hr.conjSelfDual₂.1 u' bc' (fun X hX =>
      (((hG l n a ι π P' hr hs hc hl' R ha ss).2 P hP ⟨P', hs, hc, hl', far⟩).1 hl).2 X hX) un s1

theorem cl2 (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : PolarisedDeformation.K.Fl) (hAt : PolarisedDeformation.K.At) (hUp : PolarisedDeformation.K.Up) (hBc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit)
    (hG : C1) {K K' : Fld} [NumberField K] [NumberField K'] {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)}
    {π' : Cusp K' (Fin n)} {P P' : Ideal Zb} {R : Rep n (Ol l)} (hr : Rg π) (ha : IsAttachedIntegerExponent π ι (hf n) R) (hs : Spl K P')
    (hc : IsSupercuspidalAt₂ π P') (hl' : (l : Zb) ∉ P') (far : Far P P') (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (t : FieldTower₃ K K') (u' : π'.Unitary) (bc : IsWeakBaseChangeOf π π') (sph : Sph π' P) (unr : Unram K P R) :
    Sph π P := by
  have hn : 0 < n := by have := hr.one; omega
  obtain ⟨N, hN, fN, gN⟩ := kb.gal_closure K'
  obtain ⟨K₁, t₁, f₁, c1, -, c3⟩ := tow hFl hr.fd hP hc.1 far fN
    fun g hg h hh => gN.2 g (Gal_anti bot_le hg.2) h hh.2
  let := da.nf f₁
  obtain ⟨π₁, u₁, bc₁, -, -, -, -, -, -⟩ := up hAt hUp hBc hG hr ha hs hc hl' ss t₁ c3
  obtain ⟨hle, _, w⟩ := bc
  obtain ⟨_, ps⟩ := kb3.exists_principalSeriesAtPoint_of_unlinked ((kb2.isUnlinkedPrincipalSeries_iff_isobaric hn).1 ((kb.sph_iff S.glob S.exp hn u').1 sph))
  have p1 := isUnlinkedPrincipalSeries_of_decomposition_le S B2 hr.fd hn u₁ t t₁ hle bc₁ (kb3.unitary_singleton_of_unitary hn u') w ps fun x hx => Gal_anti hN (c1 hx)
  exact chain S B2 hAt hUp hBc hG hP hl' far hl hn u₁ (kb.spherical_of_principalSeries_replicate_one S.glob hn p1) t₁ (hu.le_of_fieldTower₂ t₁) π hr ha hs hc ss
    unr c3 bc₁

end kg

theorem K.gt (S : da.Sp) (B2 : BaseChangeAndInduction.LocBC2) (hFl : K.Fl) (hAt : K.At) (hUp : K.Up) (hBc : K.BaseChangeSupercuspidalSplit) (hSat : hu.SatakeBaseChangeSplit)
    (hCh : Chebotarev) : K.InertialTypeCompatibility := by
  have hG := kg.c1 hAt hUp hBc hSat hFl hCh
  intro l n _ K _ ι π R P P' hr ha hs hc hl' far ss hP hl
  refine ⟨fun X h => ?_, fun K' _ π' t u' bc sph unr => kg.cl2 S B2 hFl hAt hUp hBc hG hr ha hs hc hl' far ss hP hl t u' bc sph unr⟩
  have i := kg.cl1 S B2 hFl hAt hUp hBc hG hr ha hs hc hl' far ss hl h
  exact ⟨i, fun X' i' => kg.isPotentiallyPrincipalSeries_rel h (kg.rel_of_inertialType i i')⟩

end PolarisedDeformation
end
end
