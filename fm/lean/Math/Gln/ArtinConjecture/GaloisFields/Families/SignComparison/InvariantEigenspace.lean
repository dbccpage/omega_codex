import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.ComplexHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
set_option autoImplicit false
open scoped Classical Matrix
open Filter
open ArtinGaloisProofs.ComplexRankBound (dL Bd sub_mem_boundaries_of_chainHomotopic)
open ArtinGaloisProofs.f7_71
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorSign
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat Ql)

structure GaloisOccurrenceProperties {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) : Prop where
  gT : ∀ g, GalK D g → ∀ t t' : bT D c, ActRel g t t' → ∀ n,
    ChainHomotopic (C.d n) (fun i => C.opG n g i * C.opT n (t.at n) i) (fun i => C.opT n (t'.at n) i * C.opG n g i)
  gK : ∀ g ∈ DworkFamily.St.Gal D.K, ∀ n, ChainHomotopic (C.d n) (C.opG n g) 1
  galoisMulHomotopic : ∀ g g', GalK D g → GalK D g' → ∀ n, ChainHomotopic (C.d n) (C.opG n (g * g')) (fun i => C.opG n g i * C.opG n g' i)
  form : ∀ (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p),
    IsOfFinOrder χ.μ → IsForm n χ φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f → y = f.comp (prT D c n) →
    (∀ i < D.β, ¬ C.OccursInDegree i y) ∧ C.OccursInDegree D.β y ∧ C.IsHeckeIrreducibleCohomology y D.β
  isoN : ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), χ.Lev n → IsOfFinOrder χ.μ →
    EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (prT D c n)) →
    ∃ S : RamanujanSelberg.RealIsobaricSum D.K, S.rank = D.N ∧ AlgCen S ∧ SysIs S (fun w j => (f.comp (prT D c n)) (heckeOperatorFamily w j)) ∧
      (S.r = 1 → ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ EvF n χ φ f)

theorem galoisOccurrenceProperties_of_spec (h1 : ComplexGaloisHeckeProperty) (h2 : ComplexGaloisSubgroupProperty) (h3 : ComplexGaloisMulProperty) (h4 : H0_form) (h5 : ComplexIsobaricProperty) {B : Base} {D : Datum B}
    {c : Coef B} {W0 : BasicWeightData D} {C : Cx D c (RamifiedHeckeFunction D c W0)} (hOK : D.SatisfiesStandingConditions) (hS : C.Spec2 W0) : GaloisOccurrenceProperties C :=
  ⟨h1 B D c W0 C hOK hS, h2 B D c W0 C hOK hS, h3 B D c W0 C hOK hS, h4 B D c W0 C hOK hS, h5 B D c W0 C hOK hS⟩

section galois
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {L : Type} [Field L]
variable (C : Cx D c H) (hC : GaloisOccurrenceProperties C) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ)
include hC


theorem g_mul {a b : AbsGaloisRat} (ha : GalK D a) (hb : GalK D b) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n (a * b) i).map g *ᵥ x - (C.opG n a i).map g *ᵥ ((C.opG n b i).map g *ᵥ x) ∈ Bd (dL C n g) i := by
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.galoisMulHomotopic a b ha hb n) x hx
  simpa only [Matrix.map_mul, ← Matrix.mulVec_mulVec] using this

theorem g_one {a : AbsGaloisRat} (ha : a ∈ DworkFamily.St.Gal D.K) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ x - x ∈ Bd (dL C n g) i := by
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.gK a ha n) x hx
  simpa [Matrix.map_one] using this

theorem g_inv {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ ((C.opG n a⁻¹ i).map g *ᵥ x) - x ∈ Bd (dL C n g) i := by
  have h1 := g_mul C hC n g i ha (galK_inv ha) hx
  rw [mul_inv_cancel] at h1
  have := sub_mem (g_one C hC n g i (one_mem _) hx) h1
  convert this using 1
  abel

theorem g_inv' {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a⁻¹ i).map g *ᵥ ((C.opG n a i).map g *ᵥ x) - x ∈ Bd (dL C n g) i := by
  simpa only [inv_inv] using g_inv C hC n g i (galK_inv ha) hx

theorem g_T {a : AbsGaloisRat} (ha : GalK D a) (t : AbstractLevelHeckeAlgebra D c n) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ ((C.opT n t i).map g *ᵥ x) -
      (C.opT n (heckeGaloisAction n ha t) i).map g *ᵥ ((C.opG n a i).map g *ᵥ x) ∈ Bd (dL C n g) i := by
  let τ : bT D c := show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t
  have e : τ.at n = t := Pi.single_eq_same n t
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.gT a ha τ _ (actRel_heckeGaloisAction ha τ) n) x hx
  simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at this
  change _ - (C.opT n (heckeGaloisAction n ha (τ.at n)) i).map g *ᵥ _ ∈ _ at this
  rwa [e] at this

theorem g_ge (φ : AbstractLevelHeckeAlgebra D c n → L) {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ GEn C n g i φ) :
    (C.opG n a i).map g *ᵥ x ∈ GEn C n g i (fun t => φ (heckeGaloisAction n (galK_inv ha) t)) := by
  refine transport C n g i φ _ (C.opGc n a) (fun t' => ⟨_, rfl, fun y hy => ?_⟩) hx
  have hz := chain_ker C n g i (C.opT_isChain n (heckeGaloisAction n (galK_inv ha) t')) hy
  have hay := chain_ker C n g i (C.opGc n a) hy
  have hTay := chain_ker C n g i (C.opT_isChain n t') hay
  have h1 := g_inv C hC n g i ha hTay
  have h2 := chain_bd C n g i (C.opGc n a) (g_T C hC n g i (galK_inv ha) t' hay)
  have h3 := chain_bd C n g i (C.opGc n a) (chain_bd C n g i (C.opT_isChain n (heckeGaloisAction n (galK_inv ha) t'))
    (g_inv' C hC n g i ha hy))
  rw [Matrix.mulVec_sub] at h2
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub] at h3
  convert add_mem (sub_mem h2 h1) h3 using 1
  abel

theorem g_bd {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i)
    (h : (C.opG n a i).map g *ᵥ x ∈ Bd (dL C n g) i) : x ∈ Bd (dL C n g) i := by
  have := sub_mem (chain_bd C n g i (C.opGc n a⁻¹) h) (g_inv' C hC n g i ha hx)
  simpa using this

end galois

theorem occurs_galois_conjugate {B : Base} {D : Datum B} {c : Coef B} {H : Type} {L : Type} [Field L] (C : Cx D c H) (hC : GaloisOccurrenceProperties C)
    {n i : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* L) {a : AbsGaloisRat} (ha : GalK D a)
    (h : C.OccursInDegree i (f.comp (prT D c n))) : C.OccursInDegree i ((f.comp (heckeGaloisAction n (galK_inv ha))).comp (prT D c n)) := by
  obtain ⟨x, hx, hxB⟩ := (occurs_level_iff_exists_genEigenvector C n f).1 h
  refine (occurs_level_iff_exists_genEigenvector C n (f.comp (heckeGaloisAction n (galK_inv ha)))).2 ?_
  rw [g0_act]
  exact ⟨_, g_ge C hC n (g0 n f) i f ha hx, fun h => hxB (g_bd C hC n (g0 n f) i ha hx.1 h)⟩

section point
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (hC : GaloisOccurrenceProperties C)
include hC

theorem point_eq (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f f' : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hμ : IsOfFinOrder χ.μ) (hF : IsForm n χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f)
    (hg : g0 n f' = g0 n f) (ho : C.OccursInDegree D.β (f'.comp (prT D c n)))
    (hae : ∀ᶠ w in cofinite, ∀ (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w), ∀ a, HasSatakeParameters₂ w φ a →
      ∀ i, 0 < i → i ≤ D.N → f' (T D c n ⟨w, hw⟩ i) = evV w a i) : f' = f := by
  have hev : EvS χ n (f'.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) := by
    rw [show f'.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) from hg]
    exact hE.1
  obtain ⟨S, hrk, descentField1, hsys, h1⟩ := hC.isoN n χ f' hF.2.1 hμ hev ho
  let Φ : RamanujanSelberg.Form D.K := ⟨D.N, hN0, φ, hF.1⟩
  have hsat : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a → S.HasIsobaricSatakeParameters w a := by
    filter_upwards [hae, hsys, eventually_not_in_badPlaces n] with w h ⟨b, hb, hb'⟩ hw a ha
    have : a = b := sat_ext w ha.1 (isobaric_satake_card₂ hrk hb) fun i hi hN => by
      rw [← h hw a ⟨φ, mem_sp_self₂ hF.1 hS, hF.1.ne, ha⟩ i hi hN]
      refine Eq.trans ?_ (hb' i hi hN)
      show _ = f' (dite _ _ _)
      rw [dif_pos hw]
    rw [this]
    exact hb
  have hr : S.r = 1 := by
    have h2 : ¬ 2 ≤ S.r := fun h2 => hL D.K Φ S hS (fun j => (descentField1 j).1) h2 hsat
    rcases Nat.eq_zero_or_pos S.r with h0 | h0
    · exfalso
      have : IsEmpty (Fin S.r) := by rw [h0]; infer_instance
      have : S.rank = 0 := Finset.sum_of_isEmpty _
      have := hN0 (D := D)
      omega
    · omega
  obtain ⟨φ2, hF2, hS2, hE2⟩ := h1 hr
  have hboth : ∀ᶠ w in cofinite, ∀ a b, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ2 b → a = b := by
    filter_upwards [hae, eventually_not_in_badPlaces n] with w h hw a b ha hb
    exact sat_ext w ha.1 hb.1 fun i hi hN => by
      rw [← h hw a ⟨φ, mem_sp_self₂ hF.1 hS, hF.1.ne, ha⟩ i hi hN,
        hE2.2 ⟨w, hw⟩ i b hi hN ⟨φ2, mem_sp_self₂ hF2.1 hS2, hF2.1.ne, hb⟩]
      rfl
  have hsp : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ2 := by
    refine le_antisymm (sp_le_of_eventually_satake hS2 ?_) (sp_le_of_eventually_satake hS ?_)
    · filter_upwards [hboth, hS] with w h ⟨a, ha⟩ b hb
      rw [← h a b ha hb]; exact ha
    · filter_upwards [hboth, hS2] with w h ⟨b, hb⟩ a ha
      rw [h a b ha hb]; exact hb
  refine ArtinGaloisProofs.f6_kt3.heckeAlgebra_ringHom_ext₂ f' f hg fun w i hi hN => ?_
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF w
  rw [hE.2 w i a hi hN ha]
  refine hE2.2 w i a hi hN ?_
  obtain ⟨ψ, h1, h2⟩ := ha
  exact ⟨ψ, hsp ▸ h1, h2⟩

theorem act_fix (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hμ : IsOfFinOrder χ.μ) (hF : IsForm n χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) (hI : IsInv φ) {g : AbsGaloisRat}
    (hg : GalK D g) : f.comp (heckeGaloisAction n hg) = f := by
  have ho : C.OccursInDegree D.β ((f.comp (heckeGaloisAction n hg)).comp (prT D c n)) := by
    have := occurs_galois_conjugate C hC f (galK_inv hg) (hC.form n χ φ f _ hμ hF hS hE rfl).2.1
    have e : ∀ a (ha : GalK D a), a = g → heckeGaloisAction (c := c) n ha = heckeGaloisAction n hg := fun a ha e => by subst e; rfl
    rwa [e _ _ (inv_inv g)] at this
  refine point_eq C hC hL hμ hF hS hE (g0_act f hg) ho ?_
  filter_upwards [hI g hg] with w h hw a ha i hi hN
  have h' := h (mvF g w) a (mvF_spec hg w) ha
  rw [RingHom.comp_apply, (act_val hE hg ⟨w, hw⟩ h').2 i hi hN]
  have e : (a.map (·⁻¹)).map (·⁻¹) = a := by simp [Multiset.map_map]
  split_ifs <;> simp only [e]

theorem galois_operator_mem_generalised_eigenspace (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {i : ℕ} {g : AbsGaloisRat} (hg : GalK D g) (hfix : f.comp (heckeGaloisAction n (galK_inv hg)) = f) {x}
    (hx : x ∈ GEs C n f i) : C.galoisMatrixAtPoint (f.comp (prT D c n)) g i *ᵥ x ∈ GEs C n f i := by
  show eP C n f i _ ∈ GEn C n (g0 n f) i f
  rw [eP_gY_mulVec]
  have := g_ge C hC n (g0 n f) i f hg hx
  rwa [show (fun t => f (heckeGaloisAction n (galK_inv hg) t)) = f from funext fun t => RingHom.congr_fun hfix t] at this

end point
end ArtinGaloisProofs.GaloisOperatorSign
