import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.GammaFactorFamilies
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.EulerPolynomials
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k L : Fld} [NumberField k] [IsCMField k] [NumberField L] [IsCMField L]
theorem nf_le {E L : Fld} [NumberField L] (h : E ≤ L) : NumberField E :=
  { to_finiteDimensional := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
      (IntermediateField.inclusion h).injective }
theorem loc_dec (f1 : F1) (rs : NRs) (ch : SubextensionChains) (b : Base k) (g : GalOver k L) (u : Unr k L) {E : Fld} [NumberField E]
    {P : Ideal Zb} {hP : P.IsMaximal} (D : IsDec k L E P) {A B : Isob k} {A' B' : Isob E} (sA : Sys L A) (sB : Sys L B)
    (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B') (wA : WBC D.1 A A') (wB : WBC D.1 B B') {K : Fld} [NumberField K] (h : k ≤ K) (hL : K ≤ L)
    (nil : ∀ E, K ≤ E → E ≤ L → Chain K E) {a c : Isob K} (ua : AutomorphicTensorProduct.Unit a) (uc : AutomorphicTensorProduct.Unit c) (wa : WBC h A a) (wc : WBC h B c)
    (w : AutomorphicTensorProduct.Pl K) (hw : und h w = (PolarisedDeformation.pt k P hP).v) : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ χ : Chr (ptV k (PolarisedDeformation.pt k P hP).v), Continuous χ →
      MeromorphicEq (isobaricTwistedLocalGamma a c w (cN h w χ)) fun s => c₀ * ∏ j ∈ Finset.range (fd h w),
        isobaricTwistedLocalGamma A' B' (PolarisedDeformation.pt E P hP).v (cN D.1 _ χ) (s + sh (PolarisedDeformation.pt k P hP).v (fd h w) j) := by
  have gK : GalOver K L := ⟨hL, fun x hx y hy => g.2 x (Gal_anti h hx) y hy⟩
  obtain ⟨-, -, -, p4, p5, -, p7⟩ := f1 k L g
  obtain ⟨-, -, -, -, -, q6, q7⟩ := f1 K L gK
  obtain ⟨Q, hQ, rfl⟩ := q6 w
  obtain ⟨s, hs, rfl⟩ := p5 P hP Q hQ (hw.symm.trans (p4 k K h Q hQ).1)
  obtain ⟨E₁, D₁, c₁⟩ := p7 _ hQ
  obtain ⟨E₂, D₂, -⟩ := q7 _ hQ
  haveI := nf_le D₁.2.1
  haveI := nf_le D₂.2.1
  have l : E₁ ≤ E₂ := gal_le_gal_iff.1 (by rw [D₁.2.2, D₂.2.2]; exact sup_le_sup_right (inf_le_inf_left _ (Gal_anti h)) _)
  obtain ⟨A₁, u₁, a₁⟩ := sA.2 E₁ D₁.1 D₁.2.1
  obtain ⟨B₁, u₁', b₁⟩ := sB.2 E₁ D₁.1 D₁.2.1
  obtain ⟨A₂, u₂, a₂⟩ := sA.2 E₂ (h.trans D₂.1) D₂.2.1
  obtain ⟨B₂, u₂', b₂⟩ := sB.2 E₂ (h.trans D₂.1) D₂.2.1
  obtain ⟨x, H1⟩ := ch k b L g u K E₂ h D₂.1 A B a c A₂ B₂ (PolarisedDeformation.pt E₂ _ hQ).v D₂.2.1 (nil _ D₂.1 D₂.2.1) sA sB ua uc u₂ u₂' wa wc a₂ b₂
  obtain ⟨y, H2⟩ := ch k b L g u E₁ E₂ D₁.1 l A B A₁ B₁ A₂ B₂ (PolarisedDeformation.pt E₂ _ hQ).v D₂.2.1 (c₁ (u _ hQ) _ l D₂.2.1) sA sB u₁ u₁' u₂ u₂'
    a₁ b₁ a₂ b₂
  obtain ⟨e1, e1', -⟩ := p4 K E₂ D₂.1 _ hQ
  obtain ⟨e2, -, -⟩ := p4 E₁ E₂ l _ hQ
  obtain ⟨e3, e3', -⟩ := p4 k E₁ D₁.1 _ hQ
  have f1 := e1' (by rw [D₂.2.2]; exact le_sup_left)
  have f3 := e3' (by rw [D₁.2.2]; exact le_sup_left)
  have ev : (PolarisedDeformation.pt k (s • P) hQ).v = (PolarisedDeformation.pt k P hP).v := (p4 k K h _ hQ).1.symm.trans hw
  have ff : fd l (PolarisedDeformation.pt E₂ _ hQ).v = fd h (PolarisedDeformation.pt K _ hQ).v := by
    have t1 := BaseChangeAndInduction.fd_trans h D₂.1 (PolarisedDeformation.pt E₂ _ hQ).v
    have t2 := BaseChangeAndInduction.fd_trans D₁.1 l (PolarisedDeformation.pt E₂ _ hQ).v
    rw [e1, f1, mul_one] at t1
    rw [e2, f3, one_mul] at t2
    exact t2.symm.trans t1
  have qq : SymplecticTransfer.qv (PolarisedDeformation.pt E₁ _ hQ).v = SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v := by
    erw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree D₁.1 (PolarisedDeformation.pt E₁ _ hQ).v, f3, pow_one, e3, ev]; rfl
  obtain ⟨x0, H1⟩ := (gammaRelation_iff D₂.1 e1).1 H1
  obtain ⟨y0, H2⟩ := (gammaRelation_iff l e2).1 H2
  have cj : ∀ t, t ∈ Gal E ↔ s * t * s⁻¹ ∈ Gal E₁ := fun t => by
    rw [D₁.2.2, D.2.2, dec_smul_inf_sup_eq_conj (conj_smul_eq_of_conj_mem (fun x hx => mul_mem (mul_mem hs hx) (inv_mem hs))
      (fun x hx => mul_mem (mul_mem (inv_mem hs) hx) hs)) (conj_smul_eq_of_conj_mem (g.2 s hs) (by simpa using g.2 _ (inv_mem hs))),
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def, mul_assoc]
  refine ⟨x⁻¹ * y, mul_ne_zero (inv_ne_zero x0) y0, fun χ c => ?_⟩
  have k1 := H1 _ (BaseChangeAndInduction.continuous_compNorm hw c)
  have k2 := H2 _ (BaseChangeAndInduction.continuous_compNorm (e3.trans ev) c)
  have k3 := rs k E E₁ D.1 D₁.1 s P hP hQ A B A' B' A₁ B₁ hs cj uA' uB' u₁ u₁' wA wB a₁ b₁ _ χ (p4 k E D.1 P hP).1 c
  have n1 := BaseChangeAndInduction.characterCompNorm_trans h D₂.1 (PolarisedDeformation.pt E₂ _ hQ).v (v := (PolarisedDeformation.pt k P hP).v) (by rw [e1, hw]) χ
  have n2 := BaseChangeAndInduction.characterCompNorm_trans D₁.1 l (PolarisedDeformation.pt E₂ _ hQ).v (v := (PolarisedDeformation.pt k P hP).v) (by rw [e2, e3, ev]) χ
  rw [e1] at n1
  rw [e2] at n2
  rw [← n1, f1] at k1
  rw [← n2, ff] at k2
  have k4 : MeromorphicEq (fun z => y * ∏ j ∈ Finset.range (fd h (PolarisedDeformation.pt K _ hQ).v),
      isobaricTwistedLocalGamma A₁ B₁ (PolarisedDeformation.pt E₁ _ hQ).v (cN D₁.1 _ χ) (z + sh (PolarisedDeformation.pt E₁ _ hQ).v (fd h (PolarisedDeformation.pt K _ hQ).v) j)) fun z =>
      y * ∏ j ∈ Finset.range (fd h (PolarisedDeformation.pt K _ hQ).v),
        isobaricTwistedLocalGamma A' B' (PolarisedDeformation.pt E P hP).v (cN D.1 _ χ) (z + sh (PolarisedDeformation.pt k P hP).v (fd h (PolarisedDeformation.pt K _ hQ).v) j) :=
    MeromorphicEq.rfl.mul (MeromorphicEq.prod _ fun j _ => by simp only [sh, qq]; exact k3.shift _)
  filter_upwards [k1, k2, k4] with z a1 a2 a3
  have a4 := a3.symm.trans (a2.symm.trans a1)
  have s0 : ∀ w : AutomorphicTensorProduct.Pl K, sh w 1 0 = 0 := fun w => by simp [sh]
  erw [Finset.prod_range_one, s0, add_zero] at a4
  exact ((eq_inv_mul_iff_mul_eq₀ x0).2 a4.symm).trans (mul_assoc _ _ _).symm
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)
open Polynomial
variable {k : Fld} [NumberField k]
def ScaledPolynomialProduct (γ : Multiset ℂ) : ℂ[X] →* ℂ[X] where
  toFun p := (γ.map fun b => p.comp (C b * X)).prod
  map_one' := by simp
  map_mul' p q := by simp [mul_comp, Multiset.prod_map_mul]
theorem Ph_one_sub_X (γ : Multiset ℂ) : ScaledPolynomialProduct γ (1 - X) = eulerPolynomial₂ γ := by simp [ScaledPolynomialProduct, eulerPolynomial₂]
theorem tens_tw (α β : Multiset ℂ) (f : ℕ) (u : ℂ) : tens ((α.map (· ^ f)).map (· * u)) (β.map (· ^ f)) =
    tens {u} ((tens α β).map (· ^ f)) := by
  simp only [tens, Multiset.singleton_bind, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  exact Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => by rw [mul_pow]; ring
theorem eul_tr (I : In) (c : UnitaryHeckeCharacterOver k) (hc : ∀ w, ∃ z, lch c.χ w = nu _ z ∧ satI (heckeCharIsobaric c.χ) w = {(SymplecticTransfer.qv w : ℂ) ^ (-z)})
    {A B : Isob k} {a b : Isob c.K} (ua : AutomorphicTensorProduct.Unit (twI c.χ a)) (ub : AutomorphicTensorProduct.Unit b) (wa : WBC c.le A a) (wb : WBC c.le B b) :
    ∀ᶠ v in cofinite, Tr.eul ⟨c.K, c.le, twI c.χ a, b, ua, ub⟩ v = ScaledPolynomialProduct (tens (satI A v) (satI B v)) (inducedEulerFactor c.le (heckeCharIsobaric c.χ) v) := by
  filter_upwards [(BaseChangeAndInduction.eventually_iff_forall_placesOver (h := c.le)).1 ((wa.and wb).and (AutomorphicTensorProduct.Sl.isobaric_satake_twist_eventually_eq I c.χ a))] with v H
  rw [inducedEulerFactor, map_prod]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := H w hw
  obtain ⟨z, z1, z2⟩ := hc w
  have : (c.χ.loc w (SymplecticTransfer.unif w) : ℂ) = (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
    have := BaseChangeAndInduction.SupportCharacterSeparation.nu_unif (x := ptV c.K w) z
    rw [← z1] at this; exact this
  refine Eq.trans ?_ (BaseChangeAndInduction.LocalBaseChange₃.prod_comp_expand_eulerPoly _ _ _).symm
  show expand ℂ _ (eulerPolynomial₂ (tens (satI (twI c.χ a) w) (satI b w))) = _
  rw [e3, e1, e2, BaseChangeAndInduction.mem_placesOver₆.1 hw, tens_tw, z2, this]
theorem eulP_finset_sum {ι : Type*} (S : Finset ι) (F : ι → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ S, F i) = ∏ i ∈ S, eulerPolynomial₂ (F i) := by
  induction S using Finset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, BaseChangeAndInduction.LocalBaseChange₃.eulerPoly_add_eq_mul, ih]
theorem multiset_map_finset_sum₅ {ι α β : Type*} (S : Finset ι) (F : ι → Multiset α) (f : α → β) :
    (∑ i ∈ S, F i).map f = ∑ i ∈ S, (F i).map f := map_sum (Multiset.mapAddMonoidHom f) F S
theorem nR0 (I : In) (f1 : F1) (br : BrG) (rs : NRs) (ch : SubextensionChains) : DecompositionFieldRelation := by
  intro k _ _ b L _ _ g u E _ P hP D A B A' B' sA sB uA' uB' wA wB
  obtain ⟨Fp, Fm, h1, h2⟩ := br k L g u
  obtain ⟨e0, e0', -⟩ := (f1 k L g).2.2.2.1 k E D.1 P hP
  have f0 := e0' (by rw [D.2.2]; exact le_sup_left)
  generalize hv : (PolarisedDeformation.pt k P hP).v = v₀ at e0
  let v : AutomorphicTensorProduct.Pl k := v₀
  let G' : Chr (ptV k v) → ℂ → ℂ := fun χ => isobaricTwistedLocalGamma A' B' (PolarisedDeformation.pt E P hP).v (cN D.1 _ χ)
  let φ : ℂ → ℂ := fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)
  have key : ∀ c : UnitaryHeckeCharacterOver k, ∃ (t : Tr k) (Z : Multiset ℂ) (c₀ : ℂ), c ∈ Fp + Fm → c₀ ≠ 0 ∧
      (∀ᶠ x in cofinite, t.eul x = ScaledPolynomialProduct (tens (satI A x) (satI B x)) (inducedEulerFactor c.le (heckeCharIsobaric c.χ) x)) ∧
      eulerPolynomial₂ (Z.map φ) = inducedEulerFactor c.le (heckeCharIsobaric c.χ) v ∧ ∀ χ : Chr (ptV k v), Continuous χ →
        MeromorphicEq (t.gam v χ) fun s => c₀ * (Z.map fun z => G' χ (s + z)).prod := fun c => by
    by_cases m : c ∈ Fp + Fm
    swap
    · exact ⟨⟨k, le_rfl, A, B, sA.1, sB.1⟩, 0, 0, fun m' => absurd m' m⟩
    obtain ⟨l, nil, hc⟩ := h1 c m
    obtain ⟨a, ua, wa⟩ := sA.2 c.K c.le l
    obtain ⟨a', ua', wa'⟩ := sB.2 c.K c.le l
    have ut := BaseChangeAndInduction.LocalBaseChange₃.unitary_isobaricTwist_of_unitary I.glob ua c.u
    choose z z1 z2 using hc
    have := fun w (hw : w ∈ ov c.le v) => loc_dec f1 rs ch b g u D sA sB uA' uB' wA wB c.le l nil ua ua' wa wa' w
      ((BaseChangeAndInduction.mem_placesOver₆.1 hw).trans hv.symm)
    subst hv
    choose! c₀ c0 hc₀ using this
    refine ⟨⟨c.K, c.le, twI c.χ a, a', ut, ua'⟩,
      ∑ w ∈ ov c.le v, (Finset.range (fd c.le w)).val.map fun j => z w + sh v (fd c.le w) j, ∏ w ∈ ov c.le v, c₀ w, fun _ =>
      ⟨Finset.prod_ne_zero_iff.2 c0, eul_tr I c (fun w => ⟨_, z1 w, z2 w⟩) ut ua' wa wa', ?_, fun χ cχ => ?_⟩⟩
    · rw [multiset_map_finset_sum₅, eulP_finset_sum]
      exact Finset.prod_congr rfl fun w hw => by rw [eul_roots c.le (BaseChangeAndInduction.mem_placesOver₆.1 hw), z2]
    · refine (MeromorphicEq.prod _ fun w hw => ?_ : MeromorphicEq _ fun s => ∏ w ∈ ov c.le v, c₀ w *
        ∏ j ∈ Finset.range (fd c.le w), G' χ (s + (z w + sh v (fd c.le w) j))).trans (MeromorphicEq.of_eq fun s => ?_)
      · have e : isobaricTwistedLocalGamma (twI c.χ a) a' w (cN c.le w χ) = isobaricTwistedLocalGamma a a' w (cN c.le w χ * nu _ (z w)) := by
          rw [isobaricTwistedLocalGamma, isobaricTwistedLocalGamma, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_isobaricTwist, Multiset.map_map, z1]
          simp only [Function.comp_def, tw_tw]
        refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) (((hc₀ w hw χ cχ).shift (z w)).trans (MeromorphicEq.of_eq fun s => ?_))
        · show isobaricTwistedLocalGamma (twI c.χ a) a' w (cN c.le w χ) s = _
          rw [e, twistedLocalGamma_mul_nu_key _ _ _ _ (BaseChangeAndInduction.continuous_compNorm (BaseChangeAndInduction.mem_placesOver₆.1 hw) cχ)]
        · simp only [add_assoc]; rfl
      · rw [Finset.prod_mul_distrib, multiset_map_finset_sum₅, Multiset.prod_sum]
        simp only [Multiset.map_map, Function.comp_def]; rfl
  choose t Z c₀ key using key
  have kp := fun c (m : c ∈ Fp) => key c (Multiset.mem_add.2 (.inl m))
  have km := fun c (m : c ∈ Fm) => key c (Multiset.mem_add.2 (.inr m))
  have ev : ∀ F : Multiset (UnitaryHeckeCharacterOver k), (∀ c ∈ F, c ∈ Fp + Fm) → ∀ᶠ x in cofinite, ((F.map t).map fun t => t.eul x).prod =
      ScaledPolynomialProduct (tens (satI A x) (satI B x)) (F.map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) x).prod := fun F hF => by
    filter_upwards [(Filter.eventually_all_finset F.toFinset).2 fun c m => (key c (hF c (Multiset.mem_toFinset.1 m))).2.1] with x H
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun c m => H c (Multiset.mem_toFinset.2 m))
  obtain ⟨c, c0, hc⟩ := gammaFactor_prod_family_eq_const_mul I (Fp.map t) (⟨k, le_rfl, A, B, sA.1, sB.1⟩ ::ₘ Fm.map t) (by
    filter_upwards [ev Fp fun c m => Multiset.mem_add.2 (.inl m), ev Fm fun c m => Multiset.mem_add.2 (.inr m)] with x a1 a2
    rw [a1, h2, map_mul, Multiset.map_cons, Multiset.prod_cons, a2, Ph_one_sub_X, Tr.eul]
    simp only [BaseChangeAndInduction.LocalBaseChange₃.placesOver_refl₄, Finset.prod_singleton, BaseChangeAndInduction.LocalBaseChange₃.fd_refl, expand_one]) v
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  have nz : ∀ W : Multiset ℂ, ∀ a ∈ W.map φ, a ≠ 0 := fun W a m => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact Complex.cpow_ne_zero_iff.2 (.inl q0)
  have eb : ∀ F : Multiset (UnitaryHeckeCharacterOver k), (∀ c ∈ F, c ∈ Fp + Fm) → eulerPolynomial₂ ((F.bind Z).map φ) =
      (F.map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) v).prod := fun F hF => by
    rw [Multiset.map_bind, BaseChangeAndInduction.LocalBaseChange₃.eulerPoly_bind₃]
    exact congrArg _ (Multiset.map_congr rfl fun c m => (key c (hF c m)).2.2.1)
  have eZ : (Fp.bind Z).map φ = (0 ::ₘ Fm.bind Z).map φ := BaseChangeAndInduction.eq_of_eulerPoly_eq (nz _) (nz _) (by
    rw [eb Fp fun c m => Multiset.mem_add.2 (.inl m), h2, ← eb Fm fun c m => Multiset.mem_add.2 (.inr m), Multiset.map_cons,
      ← Multiset.singleton_add, BaseChangeAndInduction.LocalBaseChange₃.eulerPoly_add_eq_mul]
    simp [eulerPolynomial₂, φ])
  have gb : ∀ F : Multiset (UnitaryHeckeCharacterOver k), (∀ c ∈ F, c ∈ Fp + Fm) → ∀ χ : Chr (ptV k v), Continuous χ →
      MeromorphicEq (fun s => ((F.map t).map fun t => t.gam v χ s).prod)
        fun s => (F.map c₀).prod * ((F.bind Z).map fun z => G' χ (s + z)).prod := fun F hF χ cχ => by
    simp only [Multiset.map_map, Function.comp_def, Multiset.map_bind, Multiset.prod_bind, ← Multiset.prod_map_mul]
    exact MeromorphicEq.mprod F fun c m => (key c (hF c m)).2.2.2 χ cχ
  have p0 : (Fp.map c₀).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
    obtain ⟨c, m, e⟩ := Multiset.mem_map.1 m; exact (kp c m).1 e
  have m0 : (Fm.map c₀).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
    obtain ⟨c, m, e⟩ := Multiset.mem_map.1 m; exact (km c m).1 e
  refine ⟨(Fp.map c₀).prod⁻¹ * c * (Fm.map c₀).prod, (gammaRelation_iff D.1 (v := v) e0).2
    ⟨mul_ne_zero (mul_ne_zero (inv_ne_zero p0) c0) m0, fun χ cχ => ?_⟩⟩
  have cc := BaseChangeAndInduction.continuous_compNorm e0 cχ
  have qq : SymplecticTransfer.qv (PolarisedDeformation.pt E P hP).v = SymplecticTransfer.qv v := by erw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree D.1 (PolarisedDeformation.pt E P hP).v, f0, pow_one, e0]
  have mG : IsMeromorphicNowhereLocallyZero (G' χ) := mer_gamI _ _ _ _ cc
  have a1 := shift_congr (g := G' χ) (φ := φ) (fun z z' e => gammaFactor_periodic _ _ _ _ cc z z' (by erw [qq]; exact e)) _ _ eZ
  have a2 := hc χ cχ
  have mm : IsMeromorphicNowhereLocallyZero fun s => ((Fm.bind Z).map fun z => G' χ (s + z)).prod := IsMeromorphicNowhereLocallyZero.mprod _ fun z _ => mG.shift z
  filter_upwards [a1, a2, gb Fp (fun c m => Multiset.mem_add.2 (.inl m)) χ cχ,
    gb Fm (fun c m => Multiset.mem_add.2 (.inr m)) χ cχ, mm.ne] with s b1 b2 b3 b4 b5
  rw [Multiset.map_cons, Multiset.prod_cons] at b1 b2
  rw [b3, b4, b1, add_zero] at b2
  have s0 : sh v 1 0 = 0 := by simp [sh]
  have b6 : Tr.gam ⟨k, le_rfl, A, B, sA.1, sB.1⟩ v χ s = isobaricTwistedLocalGamma A B v χ s := by
    simp only [Tr.gam, BaseChangeAndInduction.LocalBaseChange₃.placesOver_refl₄, Finset.prod_singleton, BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl]
  rw [b6] at b2
  rw [f0, Finset.prod_range_one, s0, add_zero]
  show G' χ s = _
  apply mul_right_cancel₀ b5
  apply mul_left_cancel₀ p0
  rw [b2]
  field_simp
end CMBaseChange
end
end
