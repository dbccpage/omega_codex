import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.Evaluation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharFieldExtFamilyAxis
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable [CanP] {B : Base} {D : Datum B} (A : F0 D) (c : Coef B)
variable {K2 : Fld} [NumberField K2] (h : D.kF ≤ K2)

theorem isGal_of_isCharFieldExtension (hkw : A.IsCharFieldExtension K2) : (D.noR K2 h).IsGal := by
  intro g hg x hx
  change g x ∈ K2
  suffices e0 : g x ∈ IntermediateField.fixedField K2.fixingSubgroup by
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at e0
  rw [IntermediateField.mem_fixedField_iff]
  intro k hk
  obtain ⟨hkK, hω⟩ := (hkw k).1 hk
  have hc : g⁻¹ * k * g ∈ Gal K2 := by
    refine (hkw _).2 ⟨(IntermediateField.mem_fixingSubgroup_iff D.K _).2 fun y hy => ?_, ?_⟩
    · change g⁻¹ (k (g y)) = y
      rw [(IntermediateField.mem_fixingSubgroup_iff D.K k).1 hkK _ (A.gal g hg y hy)]
      exact g.symm_apply_apply y
    · have hF : k ∈ Gal D.F := IntermediateField.fixingSubgroup_antitone D.hFK hkK
      rw [A.ωmul _ (mul_mem (inv_mem hg) hF) _ hg, A.ωmul _ (inv_mem hg) _ hF, hω, mul_one,
        ← A.ωmul _ (inv_mem hg) _ hg, inv_mul_cancel]
      have h1 := A.ωmul 1 (one_mem _) 1 (one_mem _)
      rw [one_mul] at h1
      rcases A.ωpm 1 with e | e
      · exact e
      · rw [e] at h1; norm_num at h1
  have e : (g⁻¹ * k * g) x = x := (IntermediateField.mem_fixingSubgroup_iff K2 _).1 hc x hx
  change g⁻¹ (k (g x)) = x at e
  calc k (g x) = g (g⁻¹ (k (g x))) := (g.apply_symm_apply _).symm
    _ = g x := by rw [e]

theorem isForm_all {χ : Arith (D.noR K2 h)} {φ : RamanujanSelberg.G K2 B.p → ℂ} (hf : IsForm (D := D.noR K2 h) 0 χ φ) (hδ : χ.δ = 1)
    (n : ℕ) : IsForm (D := D.noR K2 h) n χ φ := by
  obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := hf
  have e : (D.noR K2 h).AuxiliaryPlaceSet₂ n = (D.noR K2 h).AuxiliaryPlaceSet₂ 0 := by
    unfold Datum.AuxiliaryPlaceSet₂
    rw [if_pos rfl]
    split_ifs
    · rfl
    · exact Set.eq_empty_of_forall_notMem fun v ⟨i, _⟩ => i.elim0
  refine ⟨h1, fun x => by rw [hδ]; rfl, h3, ?_, h5, h6, fun i => i.elim0⟩
  rw [e]; exact h4

variable (j : WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (hS : D.S0p) (hv : A.ValIn c) (hK : ∀ g ∈ Gal K2, g ∈ Gal D.K) (hO : CoefficientRingProperties)
  (aS : WeightRingProperties)
include c aS

theorem exists_chi (η : A.Wax →* (Ql B.p)ˣ) (hf : IsOfFinOrder η) :
    ∃ χ : Arith (D.noR K2 h), χ.μ = η.comp j ∧ χ.δ = 1 ∧ IsOfFinOrder χ.μ ∧ (∀ τ, χ.m τ = 0) := by
  have hm : IsOfFinOrder (η.comp j : WeightGroup (D.noR K2 h) →* (Ql B.p)ˣ) := by
    obtain ⟨m, hm, e⟩ := hf.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, MonoidHom.ext fun x => by
      exact DFunLike.congr_fun e (j x)⟩
  obtain ⟨χ, h1, h2, h3, -⟩ := (aS B (D.noR K2 h) c).2.2.2.1 (η.comp j) 1 hm IsOfFinOrder.one
  exact ⟨χ, h1, h2, h1.symm ▸ hm, h3⟩

omit [NumberField K2] in
theorem existsUnique_isIwasawaUltralimit (x : ℕ → A.AxisIwasawaAlgebra c) : ∃! y, IsIwasawaUltralimit B.p x y := by
  obtain ⟨-, -, -, -, -, -, hu⟩ := aS B D c
  exact hu A.Wax x

include j hj hS hv hK hO

omit aS hj hS hv hK hO j in
def atH (n : ℕ) : bT (D.noR K2 h) c →+* AbstractLevelHeckeAlgebra (D.noR K2 h) c n where
  toFun t := t n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def phi : bT (D.noR K2 h) c →+* A.AxisIwasawaAlgebra c :=
  limHom (existsUnique_isIwasawaUltralimit A c aS) fun n => (heckeToAxisRing A c h j hj.1 hS hv hK hO n).comp (atH c h n)

theorem phi_spec (t : bT (D.noR K2 h) c) :
    IsIwasawaUltralimit B.p (fun n => heckeToAxisRing A c h j hj.1 hS hv hK hO n (t n)) (phi A c h j hj hS hv hK hO aS t) :=
  limHom_spec (existsUnique_isIwasawaUltralimit A c aS) _ t

theorem phi_levelwiseAlgebraMap_eq_sig (s : bS (D.noR K2 h) c) (x : WeightDiamondIwasawaAlgebra (D.noR K2 h) c) (hx : IsLimS (D.noR K2 h) c s x) :
    phi A c h j hj hS hv hK hO aS (levelwiseAlgebraMap (D.noR K2 h) c s) = sig A c h j hj.1 x := by
  refine limHom_eq _ _ ?_
  have e : ∀ n, (heckeToAxisRing A c h j hj.1 hS hv hK hO n).comp (atH c h n) (levelwiseAlgebraMap (D.noR K2 h) c s) =
      sig A c h j hj.1 (liftLevelToIwasawa (D.noR K2 h) c (s n)) := fun n =>
    phn_algebraMap A c h j hj.1 hS hv hK hO n (s n)
  simp only [e]
  exact lim_map hx _ _

theorem isLim_phi (η : A.Wax →* (Ql B.p)ˣ) (hf : IsOfFinOrder η) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1) :
    IsLim ((evU η U hU).comp (phi A c h j hj hS hv hK hO aS))
      fun n => (evU η U hU).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n) :=
  fun t => tendsto_evU_of_isIwasawaUltralimit norm_p (norm_O c) η hf U hU (phi_spec A c h j hj hS hv hK hO aS t)

variable (h0 : AxisWeightMapUnique) (hdesc : DescentsExistUnique) (hform : DescentsToralLevelZero) (hok : D.SatisfiesStandingConditions) (hkw : A.IsCharFieldExtension K2)
include h0 hdesc hform hok hkw

theorem limOf_eta (η : A.Wax →* (Ql B.p)ˣ) (hf : IsOfFinOrder η) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1)
    {φ1 : RamanujanSelberg.G K2 B.p → ℂ} (h1 : A.IsDescE η K2 φ1) (χ : Arith (D.noR K2 h)) (hμ : χ.μ = η.comp j) (hδ : χ.δ = 1) :
    IsOld (D := D.noR K2 h) χ φ1 ∧
      LimOf (D := D.noR K2 h) χ ((evU η U hU).comp (phi A c h j hj hS hv hK hO aS)) fun _ => φ1 := by
  have hA : A.Ari η := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hf
  have hmid := mid_of_isCharFieldExtension A h hkw
  obtain ⟨-, -, -, -, -, hF⟩ := hform B D A η hA hok hS K2 hmid φ1 h1
  have f0 := hF j χ hj hμ
  refine ⟨⟨f0, Eventually.of_forall fun n => isForm_all h f0 hδ n⟩, _, Eventually.of_forall fun n => ?_,
    isLim_phi A c h j hj hS hv hK hO aS η hf U hU⟩
  exact ⟨isForm_all h f0 hδ n, evF_heckeToAxis A c h j hj hS hv hK hO η U hU aS hdesc hA hmid hkw h1 χ hμ hδ n⟩

theorem occ_evU_comp_phi_of_isOfFinOrder {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (hRec : ApiRec) (𝔊 : Loci (D.noR K2 h) c) (𝓕 : FamilyThroughAnchor 𝔊 φ2)
    (η : A.Wax →* (Ql B.p)ˣ) (hf : IsOfFinOrder η) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1) :
    𝔊.occ (Ql B.p) ((evU η U hU).comp (phi A c h j hj hS hv hK hO aS)) := by
  obtain ⟨χ, hμ, hδ, hfμ, -⟩ := exists_chi A c h j aS η hf
  obtain ⟨φ1, h1⟩ := (hdesc B D A η (ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hf) K2 (mid_of_isCharFieldExtension A h hkw)).1
  exact (hRec B (D.noR K2 h) c 𝔊 φ2 𝓕).1 χ _ _ hfμ
    (limOf_eta A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw η hf U hU h1 χ hμ hδ).2

omit j hj hS hv hK hO aS h0 hdesc hform hok hkw c in
theorem one_triv : ∀ g ∈ (⊤ : OpenSubgroup A.Wax), (1 : A.Wax →* (Ql B.p)ˣ) g = 1 := fun _ _ => rfl

theorem anchor_one (h8 : L8a) {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2) (χ : Arith (D.noR K2 h))
    (hμ : χ.μ = 1) (hδ : χ.δ = 1) : Anchor (D := D.noR K2 h) χ φ2 := by
  have hf : IsOfFinOrder (1 : A.Wax →* (Ql B.p)ˣ) := IsOfFinOrder.one
  have hA : A.Ari 1 := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hf
  have hmid := mid_of_isCharFieldExtension A h hkw
  obtain ⟨-, htor, -, -, hinv, hF⟩ := hform B D A 1 hA hok hS K2 hmid φ2 h2
  have hμj : χ.μ = (1 : A.Wax →* (Ql B.p)ˣ).comp j := by rw [hμ]; rfl
  have f0 := hF j χ hj hμj
  refine ⟨hinv (isGal_of_isCharFieldExtension A h hkw), ⟨f0, Eventually.of_forall fun n => isForm_all h f0 hδ n⟩, hμ ▸ IsOfFinOrder.one, hδ,
    ?_, htor⟩
  have hCu : IsAlmostSphericalCuspForm φ2 := ⟨h2.1, ArtinGaloisProofs.F8F_rec.sph_of_form f0⟩
  refine ⟨fun w => if hs : ∃ a, RamanujanSelberg.Sat w φ2 a then hp B hs.choose else 0, ?_, ?_⟩
  · filter_upwards [hCu.2] with w hw
    exact ⟨hw.choose, hw.choose_spec, dif_pos hw⟩
  · refine h8 B D A 1 hf K2 hmid.1 _ ?_
    filter_upwards [hCu.2, h2.2.2] with w hw hd P f hP hfr
    rw [dif_pos hw]
    have e := (hd P f hw.choose hP hfr hw.choose_spec).2
    simpa [((hkw f).1 hfr.1).2] using e

set_option maxHeartbeats 800000 in
theorem eq_evU_comp_phn_of_evF {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2) (χ : Arith (D.noR K2 h))
    (hμ : χ.μ = 1) (hδ : χ.δ = 1) (n : ℕ) (f : AbstractLevelHeckeAlgebra (D.noR K2 h) c n →+* Ql B.p) (hf : EvF n χ φ2 f) :
    f = (evU 1 ⊤ (one_triv A)).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n) := by
  have hfo : IsOfFinOrder (1 : A.Wax →* (Ql B.p)ˣ) := IsOfFinOrder.one
  have hμj : χ.μ = (1 : A.Wax →* (Ql B.p)ˣ).comp j := by rw [hμ]; rfl
  have hA : A.Ari 1 := ArtinGaloisProofs.DescentMatchAlmostAll.arithmetic_of_isOfFinOrder A h0 hfo
  have he := evF_heckeToAxis A c h j hj hS hv hK hO 1 ⊤ (one_triv A) aS hdesc hA (mid_of_isCharFieldExtension A h hkw) hkw h2 χ hμj hδ n
  have hT : ∀ (w : PlaceOutsideLevel (D.noR K2 h) n) (i : ℕ), 0 < i → i ≤ B.p → f (T (D.noR K2 h) c n w i) =
      (evU 1 ⊤ (one_triv A)).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n) (T (D.noR K2 h) c n w i) := fun w i hi hiN => by
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := h2.2.1 w.1 (prime_notMem_asIdeal_of_Gn h hS w)
    rw [hf.2 w i a hi hiN ⟨ψ, hψ, hne, ha⟩, he.2 w i a hi hiN ⟨ψ, hψ, hne, ha⟩]
  have hSn : f.comp (algebraMap (LevelWeightDiamondAlgebra (D.noR K2 h) c n) (AbstractLevelHeckeAlgebra (D.noR K2 h) c n)) =
      ((evU 1 ⊤ (one_triv A)).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n)).comp (algebraMap _ _) :=
    (((aS B (D.noR K2 h) c).2.2.1 χ).2 n (fun x => by rw [hδ]; rfl)).1.unique hf.1 he.1
  have e : f = (evU 1 ⊤ (one_triv A)).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n) := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun s => RingHom.congr_fun hSn s) fun x => ?_)
    have hX : ∀ (w : PlaceOutsideLevel (D.noR K2 h) n) (i : Fin (D.noR K2 h).N),
        T (D.noR K2 h) c n w (i.val + 1) = AbstractLevelHeckeAlgebra.mk (D.noR K2 h) c (MvPolynomial.X (Sum.inl (w, i))) := fun w i => by
      unfold T
      rw [dif_pos ⟨Nat.succ_pos _, i.isLt⟩]
      simp
    rcases x with ⟨w, i⟩ | w
    · have := hT w (i.val + 1) (Nat.succ_pos _) i.isLt
      rw [hX] at this
      exact this
    · have h1 : (AbstractLevelHeckeAlgebra.mk (D.noR K2 h) c (MvPolynomial.X (Sum.inl (w, lastIndex₂ (D.noR K2 h))))) *
          AbstractLevelHeckeAlgebra.mk (D.noR K2 h) c (MvPolynomial.X (Sum.inr w)) = 1 := by
        rw [AbstractLevelHeckeAlgebra.mk, AbstractLevelHeckeAlgebra.mk]
        refine (map_mul (Ideal.Quotient.mk (heckeRelationIdeal (D.noR K2 h) c n)) _ _).symm.trans ?_
        exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨w, rfl⟩)
      have ea := hT w ((lastIndex₂ (D.noR K2 h)).val + 1) (Nat.succ_pos _) (lastIndex₂ (D.noR K2 h)).isLt
      rw [hX] at ea
      have e1 := congrArg f h1
      have e2 := congrArg ((evU 1 ⊤ (one_triv A)).comp (heckeToAxisRing A c h j hj.1 hS hv hK hO n)) h1
      rw [map_mul, map_one] at e1 e2
      rw [← ea] at e2
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e1) (e1.trans e2.symm)
  exact e

theorem ordinaryOccurs_trivial_character {φ2 : RamanujanSelberg.G K2 B.p → ℂ} (h2 : A.IsDescE 1 K2 φ2) (χ : Arith (D.noR K2 h))
    (hμ : χ.μ = 1) (hδ : χ.δ = 1) : ContainsEigenvalues (D := D.noR K2 h) c χ φ2 := by
  refine ⟨fun n f hf t => ?_, fun g => by rw [hμ]; exact one_mem _⟩
  have hfo : IsOfFinOrder (1 : A.Wax →* (Ql B.p)ˣ) := IsOfFinOrder.one
  have e := eq_evU_comp_phn_of_evF A c h j hj hS hv hK hO aS h0 hdesc hform hok hkw h2 χ hμ hδ n f hf
  refine ⟨?_, ?_⟩
  · rw [e]
    let z := heckeToAxisRing A c h j hj.1 hS hv hK hO n t
    have hcl : ∀ u : ArtinSoluble.Iwasawa.Level c.O (⊤ : OpenSubgroup A.Wax),
        ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype (1 : A.Wax →* (Ql B.p)ˣ) ⊤ (one_triv A) u ∈ c.Ep := fun u => by
      induction u using ArtinSoluble.Iwasawa.Level.induction with
      | single g a => rw [ArtinSoluble.Iwasawa.evalLevel_single]; simpa using a.2.1
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    exact hcl _
  · rw [e]
    exact (Valuation.mem_valuationSubring_iff _ _).2 (norm_evU_le_one (norm_O c) 1 hfo ⊤ (one_triv A) _)

end ArtinGaloisProofs.CharFieldExtFamilyAxis
