import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Statement
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.ClassForm
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.PadicGroups.PrincipalSeries.QuasiCharacterParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

theorem classAtPrime_eq_localComponentClass (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    clP π P hP = AutomorphicTensorProduct.localComponentClass π (pt K P hP).v := rfl

theorem chQ_inertia_trivial_iff_units (x : WeilDeligneTheory.Pt) (χ : BaseChangeAndInduction.Chr x) :
    (∀ g ∈ Ine x.P ⊓ Gal x.k, chQ x χ g = 1) ↔ ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → χ u = 1 := by
  have h1 : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
  have nr : ∀ w : x.W, ‖(weilReciprocityMap x w : x.K)‖ = (x.q : ℝ) ^ deg x.k x.P w := fun w => by
    rw [SymplecticTransfer.norm_of_val _ (LocalCoefficients.Loc.WeilGroupRankOne.rc.val x w), ClassFieldsTheory.H.residueCard_cast_eq]
  refine ⟨fun h u hu => ?_, fun h g hg => ?_⟩
  · obtain ⟨w, rfl⟩ := LocalCoefficients.Loc.WeilGroupRankOne.rc.surj x u
    have hw := (mem_localInertiaGroup_iff_deg_eq_zero weil w.2).2 (zpow_right_injective₀ (by linarith) h1.ne'
      (((nr w).symm.trans hu).trans (zpow_zero _).symm))
    have := h w hw
    rw [DefiniteUnitaryGroup.weilCharacter_apply] at this
    exact Units.ext this
  · lift g to x.W using (weil.le x).1 hg
    rw [DefiniteUnitaryGroup.weilCharacter_apply, h _ (by rw [nr, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg, zpow_zero]), Units.val_one]

theorem support_classAtPrime (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    supp (clP π P hP) = supp (x := WeilDeligneTheory.ptV K (pt K P hP).v) (AutomorphicTensorProduct.localComponentClass π (pt K P hP).v) := rfl

theorem characterClass_transport (P : Ideal Zb) (hP : P.IsMaximal) (χ : BaseChangeAndInduction.Chr (pt K P hP)) :
    BaseChangeAndInduction.ch (x := WeilDeligneTheory.ptV K (pt K P hP).v) χ = BaseChangeAndInduction.ch (x := pt K P hP) χ := rfl

theorem normPowerChar_apply_eq_cpow (x : WeilDeligneTheory.Pt) (s : ℂ) (a : x.Kˣ) :
    (BaseChangeAndInduction.nu x s a : ℂ) = ((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-(WeilDeligneTheory.E.F.od a : ℂ) * s) := by
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, AutomorphicTensorProduct.TensorLocalData.qq]

theorem nu_eq (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) :
    BaseChangeAndInduction.nu (pt K P hP) z = BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K (pt K P hP).v) z :=
  MonoidHom.ext fun a => Units.ext ((normPowerChar_apply_eq_cpow _ z a).trans (normPowerChar_apply_eq_cpow (WeilDeligneTheory.ptV K (pt K P hP).v) z a).symm)

theorem norm_one {x : WeilDeligneTheory.Pt} {u : x.Kˣ} (h : Valued.v (u : x.K) = 1) : ‖(u : x.K)‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le) (Valued.toNormedField.one_le_norm_iff.2 h.ge)

theorem unr_ex (x : WeilDeligneTheory.Pt) (χ : BaseChangeAndInduction.Chr x) (h : ∀ g ∈ Ine x.P ⊓ Gal x.k, chQ x χ g = 1) : ∃ z, χ = BaseChangeAndInduction.nu x z :=
  SimpleTraceFormula.Glob.unr_nu x χ fun u hu => (chQ_inertia_trivial_iff_units x χ).1 h u (norm_one hu)

theorem chQ_nu_inertia_eq_one (x : WeilDeligneTheory.Pt) (z : ℂ) : ∀ g ∈ Ine x.P ⊓ Gal x.k, chQ x (BaseChangeAndInduction.nu x z) g = 1 :=
  (chQ_inertia_trivial_iff_units x _).2 fun _ hu => WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one z (DefiniteUnitaryGroup.v_of_norm hu)

theorem re_eq (x : WeilDeligneTheory.Pt) {z z' : ℂ} (h : ∀ a, ‖(BaseChangeAndInduction.nu x z a : ℂ)‖ = ‖(BaseChangeAndInduction.nu x z' a : ℂ)‖) : z.re = z'.re := by
  have e := h (SymplecticTransfer.unif x.v)
  rw [AutomorphicTensorProduct.norm_nu, AutomorphicTensorProduct.norm_nu, SymplecticTransfer.norm_unif] at e
  have q1 := SymplecticTransfer.one_lt_residueCard₇ x.v
  have b0 : (0 : ℝ) < (SymplecticTransfer.qv x.v)⁻¹ := inv_pos.2 (by linarith)
  have b1 : Real.log (SymplecticTransfer.qv x.v)⁻¹ ≠ 0 := by
    rw [Real.log_inv]; exact neg_ne_zero.2 (Real.log_pos q1).ne'
  have := congrArg Real.log e
  rw [Real.log_rpow b0, Real.log_rpow b0] at this
  exact mul_right_cancel₀ b1 this

theorem rel_comp {α β γ : Type*} {r : α → β → Prop} {p : β → γ → Prop} {q : α → γ → Prop}
    (h : ∀ a b c, r a b → p b c → q a c) {s : Multiset α} {t : Multiset β} {u : Multiset γ}
    (r1 : Multiset.Rel r s t) (r2 : Multiset.Rel p t u) : Multiset.Rel q s u := by
  induction t using Multiset.induction_on generalizing s u with
  | empty => rw [Multiset.rel_zero_right.mp r1, Multiset.rel_zero_left.mp r2, Multiset.rel_zero_left]
  | cons x t ih =>
    obtain ⟨a, as, ha1, ha2, rfl⟩ := Multiset.rel_cons_right.mp r1
    obtain ⟨b, bs, hb1, hb2, rfl⟩ := Multiset.rel_cons_left.mp r2
    exact Multiset.Rel.cons (h _ _ _ ha1 hb1) (ih ha2 hb2)

theorem rel_rep {α β : Type*} {r : α → β → Prop} {m : Multiset α} {a : β} {n : ℕ} :
    Multiset.Rel r m (Multiset.replicate n a) ↔ Multiset.card m = n ∧ ∀ x ∈ m, r x a := by
  refine ⟨fun h => ⟨(Multiset.card_eq_card_of_rel h).trans (Multiset.card_replicate _ _), fun x hx => ?_⟩,
    fun ⟨hc, h⟩ => ?_⟩
  · obtain ⟨b, hb, e⟩ := Multiset.exists_mem_of_rel_of_mem h hx
    rwa [Multiset.eq_of_mem_replicate hb] at e
  · rw [← hc, ← Multiset.map_const']
    exact Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun x hx => h x hx)

end kb
end PolarisedDeformation
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open AutomorphicRepresentationsGL (Cusp Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace kb
variable {K : Fld} [NumberField K] {n : ℕ}

theorem re_bound {q : ℝ} (hq : 1 < q) {z : ℂ}
    (h : ‖(q : ℂ) ^ (-z)‖ ^ 2 < q ∧ ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q) : |z.re| < 1 / 2 := by
  have q0 : 0 < q := by linarith
  rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : (q ^ (-z.re)) ^ 2 = q ^ (-2 * z.re) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
  have e2 : ((q ^ (-z.re))⁻¹) ^ 2 = q ^ (2 * z.re) := by
    rw [← Real.rpow_neg q0.le, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]; congr 1; push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have a1 := (Real.rpow_lt_rpow_left_iff hq).1 (h1.trans_le (Real.rpow_one q).symm.le)
  have a2 := (Real.rpow_lt_rpow_left_iff hq).1 (h2.trans_le (Real.rpow_one q).symm.le)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem card_of_supp {x : WeilDeligneTheory.Pt} {a : Cl x} (h : 0 < dm a) (Z : Multiset ℂ)
    (e : supp a = Z.map fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) : Multiset.card Z = dm a := by
  rw [← BaseChangeAndInduction.rk_supp h, e, BaseChangeAndInduction.rk, Multiset.map_map,
    show (dm ∘ fun z => BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x z)) = fun _ => 1 from funext fun z => BaseChangeAndInduction.dim_charClass (WeilDeligneTheory.E.continuous_normQuasicharacter z)]
  simp

theorem psu_replicate_one_of_sph (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) {π : Cusp K (Fin n)} {P : Ideal Zb} (hn : 0 < n)
    (hu : π.Unitary) : Sph π P → IsUnlinkedPrincipalSeries π P (Multiset.replicate n 1) := by
  rintro ⟨hP, hs⟩
  obtain ⟨-, -, -, hdm, -, -, -, -, -, hsph, -, -, -⟩ := hG K n π (pt K P hP).v hn
  obtain ⟨-, Z, hsat, hsupp⟩ := hsph hs
  have hb := ((hE K n π (pt K P hP).v hn hu).1 hs).1
  have e2 : supp (clP π P hP) = (Z.map (BaseChangeAndInduction.nu (pt K P hP))).map BaseChangeAndInduction.ch := by
    rw [support_classAtPrime, hsupp, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by rw [Function.comp_apply, nu_eq]; exact rfl
  have e3 : ∀ z ∈ Z, |z.re| < 1 / 2 := fun z hz =>
    re_bound (SymplecticTransfer.one_lt_residueCard₇ _) (hb _ (hsat ▸ Multiset.mem_map_of_mem _ hz))
  refine ⟨hP, Z.map (BaseChangeAndInduction.nu (pt K P hP)), e2, fun χ hχ => ?_, rel_rep.2 ⟨?_, fun χ hχ => ?_⟩⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hχ
    exact ⟨WeilDeligneTheory.E.continuous_normQuasicharacter z, z, e3 z hz, fun _ => rfl⟩
  · rw [Multiset.card_map, card_of_supp (by rw [hdm]; exact hn) Z hsupp, hdm]
  · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hχ
    exact fun g hg => (chQ_nu_inertia_eq_one (pt K P hP) z g hg).trans rfl

theorem spherical_of_principalSeries_replicate_one (hG : BaseChangeAndInduction.Glob) {π : Cusp K (Fin n)} {P : Ideal Zb} (hn : 0 < n) :
    IsUnlinkedPrincipalSeries π P (Multiset.replicate n 1) → Sph π P := by
  rintro ⟨hP, Y, hsupp, hY, hrel⟩
  obtain ⟨-, hone⟩ := rel_rep.1 hrel
  have ex : ∀ χ ∈ Y, ∃ z, χ = BaseChangeAndInduction.nu (pt K P hP) z ∧ |z.re| < 1 / 2 := fun χ hχ => by
    obtain ⟨z, rfl⟩ := unr_ex _ χ fun g hg => hone χ hχ g hg
    obtain ⟨-, z', hz', hn'⟩ := hY _ hχ
    exact ⟨z, rfl, (re_eq _ hn') ▸ hz'⟩
  let f : BaseChangeAndInduction.Chr (pt K P hP) → ℂ := fun χ =>
    if h : ∃ z, χ = BaseChangeAndInduction.nu (pt K P hP) z ∧ |z.re| < 1 / 2 then h.choose else 0
  have hf : ∀ χ ∈ Y, χ = BaseChangeAndInduction.nu (pt K P hP) (f χ) ∧ |(f χ).re| < 1 / 2 := fun χ hχ => by
    simp only [f, dif_pos (ex χ hχ)]; exact (ex χ hχ).choose_spec
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsph', -, -⟩ := hG K n π (pt K P hP).v hn
  refine ⟨hP, (hsph' (Y.map f) ?_ fun z hz z' hz' => ?_).1⟩
  · rw [← support_classAtPrime, hsupp, Multiset.map_map]
    exact Multiset.map_congr rfl fun χ hχ => by
      rw [Function.comp_apply, ← nu_eq, characterClass_transport, ← (hf χ hχ).1]
  · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨χ', hχ', rfl⟩ := Multiset.mem_map.1 hz'
    have a := (hf χ hχ).2
    have b := (hf χ' hχ').2
    rw [Complex.sub_re]
    rw [abs_lt] at a b ⊢
    constructor <;> linarith

theorem sph_iff (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) {π : Cusp K (Fin n)} {P : Ideal Zb} (hn : 0 < n)
    (hu : π.Unitary) : Sph π P ↔ IsUnlinkedPrincipalSeries π P (Multiset.replicate n 1) :=
  ⟨psu_replicate_one_of_sph hG hE hn hu, spherical_of_principalSeries_replicate_one hG hn⟩

end kb
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial WeilDeligneTheory

noncomputable section
namespace PolarisedDeformation.kc
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n : ℕ}

theorem inertialType_of_galoisChar_eq {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {P : Ideal Zb} {hP : P.IsMaximal} {ξ : Fin n → BaseChangeAndInduction.Chr (pt K P hP)}
    {z : ℂ} (rep : IsRep (Gal K) R) {e : ℕ} (he : 0 < e) (hR : ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1)
    (tr : ∀ g : (pt K P hP).W, ι (gen R g).val.trace = ∑ i, WeilDeligneTheory.chQ (pt K P hP) (ξ i * BaseChangeAndInduction.nu _ z) g)
    (χ₀ : Fin n → G → ℂ) (hχ : ∀ i, ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ (pt K P hP) (ξ i) g = χ₀ i g) :
    InT ι K P R (Finset.univ.val.map χ₀) := by
  have one : R 1 = 1 := by
    have := rep.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have ml : ∀ g ∈ Gal K, ∀ h ∈ Gal K, gen R (g * h) = gen R g * gen R h := fun g hg h hh => by
    simp only [gen, rep.1 g hg h hh, map_mul]
  let φ : Matrix (Fin n) (Fin n) (Ql l) →+* Matrix (Fin n) (Fin n) ℂ := ι.toRingHom.mapMatrix
  let M : ↥(Ine P ⊓ Gal K) →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g => φ (gen R g).val
      map_one' := by simp [gen, one]
      map_mul' := fun a b => by
        rw [show ((a * b : ↥(Ine P ⊓ Gal K)) : G) = a * b from rfl, ml _ a.2.2 _ b.2.2, Units.val_mul, map_mul] }
  let j : ↥(Ine P ⊓ Gal K) →* (pt K P hP).W := Subgroup.inclusion (weil.le (pt K P hP)).1
  let c : Fin n → ↥(Ine P ⊓ Gal K) →* ℂ := fun i =>
    (Units.coeHom ℂ).comp ((ξ i).comp ((weilReciprocityMap (pt K P hP)).comp j))
  have hc : ∀ i (g : ↥(Ine P ⊓ Gal K)), c i g = χ₀ i g := fun i g => by
    rw [← hχ i g g.2]
    exact (DefiniteUnitaryGroup.weilCharacter_apply (ξ i) (j g)).symm
  have ht : ∀ g, (M g).trace = ∑ i, c i g := fun g => by
    show ((gen R g).val.map ι).trace = _
    rw [show ((gen R g).val.map ι).trace = ι (gen R g).val.trace from (AddMonoidHom.map_trace ι.toAddEquiv.toAddMonoidHom _).symm]
    refine (tr (j g)).trans (Finset.sum_congr rfl fun i _ => ?_)
    have n2 : ((BaseChangeAndInduction.nu (pt K P hP) z (weilReciprocityMap (pt K P hP) (j g)) : ℂˣ) : ℂ) = 1 :=
      (DefiniteUnitaryGroup.weilCharacter_apply _ (j g)).symm.trans (kb.chQ_nu_inertia_eq_one (pt K P hP) z g g.2)
    rw [DefiniteUnitaryGroup.weilCharacter_apply, MonoidHom.mul_apply, Units.val_mul, n2, mul_one]
    rfl
  have hp : ∀ g, M g ^ e = 1 := fun g => by
    show (φ (gen R g).val) ^ e = 1
    have : gen R g ^ e = 1 := by simp only [gen, ← map_pow, hR g g.2, map_one]
    rw [← map_pow, ← Units.val_pow_eq_pow_val, this, Units.val_one, map_one]
  obtain ⟨Z, σ, hZ⟩ := diag_of_tr M c he hp ht
  refine ⟨χ₀ ∘ σ, Matrix.GeneralLinearGroup.map ι.symm.toRingHom Z, ?_, fun g hg => ?_⟩
  · rw [← Multiset.map_map]
    simp
  · have e1 : ∀ W : GL (Fin n) ℂ, (Matrix.GeneralLinearGroup.map ι.symm.toRingHom W).val.map ι = W.val := fun W => by
      ext i j; simp
    rw [Units.val_mul, Units.val_mul, Matrix.map_mul, Matrix.map_mul, e1, ← map_inv, e1]
    exact (hZ ⟨g, hg⟩).trans (congrArg _ (funext fun j => hc _ _))
end PolarisedDeformation.kc
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {K K' : Fld} [NumberField K] {n : ℕ}

lemma card_sat (gl : BaseChangeAndInduction.Glob) (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) (s : (π.loc v).Sph) :
    (AutomorphicTensorProduct.sat (π.loc v)).card = n := by
  obtain ⟨Z, e1, e2⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl π hn s
  rw [e1, Multiset.card_map, PolarisedDeformation.kb.card_of_supp (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn) Z e2, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]

lemma tr_zero (gl : BaseChangeAndInduction.Glob) (fd' : FiniteDimensional ℚ K') {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} (hn : 0 < n) (h : IsAttachedIntegerExponent π ι e R) {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K}
    (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η) (ht : π.tw η = π) :
    ∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0 := by
  obtain ⟨r, s, f⟩ := isAttachedIntegerExponent_iff.1 h
  have cl : IsClopen (Gal K' : Set G) :=
    ⟨Subgroup.isClosed_of_isOpen _ (isOpen_Gal K'), isOpen_Gal K'⟩
  have c0 : ContinuousOn (fun g => (gen R g).val.trace) (Gal K) := continuous_id.matrix_trace.comp_continuousOn r.2
  have c1 : ContinuousOn (fun g => if g ∈ Gal K' then (gen R g).val.trace else 0) (Gal K) :=
    ContinuousOn.if (fun a ha => by
      have := ha.2; rw [show {a | a ∈ Gal K'} = (Gal K' : Set G) from rfl, cl.frontier_eq] at this
      exact absurd this (Set.notMem_empty _)) (c0.mono Set.inter_subset_left) continuousOn_const
  intro g hg hg'
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob cheb inferInstance c0 c1 (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f s)
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fd')) fun P m hP φ hφ => ?_) hg
  · simpa [hg'] using this
  have fr := hP.1.1.2
  have sp : (π.loc (pt K P m).v).Sph := hP.1.2.2
  by_cases hK : φ⁻¹ ∈ Gal K'
  · simp [hK]
  simp only [hK, if_false]
  have hφK : φ ∉ Gal K' := fun h => hK (inv_mem h)
  have t1 := trace_pow_eq_sum_of_charpoly ι.toRingHom (fr φ hφ) 1
  simp only [pow_one] at t1
  refine ι.toRingHom.injective (t1.trans ?_)
  rw [map_zero]
  have ef := eta_frob fd' hχ a m (fun x hx => hP.2 hx.1) hφ
  have st := BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl π hn η sp (by rw [ht]; exact sp)
  rw [ht] at st
  have st := st.trans (congrArg (fun c : ℂˣ => Multiset.map (fun x => x * (c : ℂ)) (AutomorphicTensorProduct.sat (π.loc (pt K P m).v))) ef)
  have z1 : ((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) ≠ 1 := fun e => hφK ((hχ _).1 (inv_eq_one.1 e))
  have hS : (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)).sum = 0 := by
    have := congrArg Multiset.sum st
    rw [Multiset.sum_map_mul_right, Multiset.map_id'] at this
    have z2 : (((χ ⟨φ, hφ.1⟩)⁻¹ : ℂˣ) : ℂ) ≠ 1 := fun e => z1 (Units.ext e)
    by_contra hne
    exact z2 ((mul_eq_left₀ hne).1 this.symm)
  simp only [tF, m, dite_true, Multiset.map_map, Function.comp_def, pow_one]
  rw [Multiset.sum_map_mul_left, Multiset.map_id', hS, mul_zero]

lemma no_twist {R : Rep n (Ol l)} (hn : 0 < n) (r : IsRep (Gal K) R) (le : K ≤ K') (irr : Irr (Gal K') (gen R))
    {s : G} (hs : s ∈ Gal K) (hs' : s ∉ Gal K') (t : ∀ g ∈ Gal K, g ∉ Gal K' → (gen R g).val.trace = 0) : False := by
  have b := AutomorphyLiftingStatement.burnside hn ((r.1.gen).mono (Gal_anti le)) irr
  have z : ∀ M, ((gen R s).val * M).trace = 0 := fun M => by
    have hM : M ∈ Submodule.span (Ql l) ((fun g => (gen R g).val) '' (Gal K' : Set G)) := b ▸ Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [← Units.val_mul, ← r.1.gen s hs g (Gal_anti le hg)]
      refine t _ (mul_mem hs (Gal_anti le hg)) fun e => hs' ?_
      have := mul_mem e (inv_mem hg)
      rwa [mul_inv_cancel_right] at this
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  have A0 : (gen R s).val = 0 := by
    ext i j
    have := z (Matrix.single j i 1)
    simpa [Matrix.trace_mul_single] using this
  have hu := (gen R s).isUnit
  rw [A0] at hu
  have : Nontrivial (Matrix (Fin n) (Fin n) (Ql l)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  exact not_isUnit_zero hu

end PolarisedDeformation.ka
end
end
