import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.UniquePointOfForm
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.BurnsideSymmetricFunctions
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.CohomologyAtPoint
set_option autoImplicit false
open scoped Classical
open Filter
noncomputable section
namespace ArtinGaloisProofs.f7_71
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def evV (w : RamanujanSelberg.Pl D.K) (a : Multiset ℂ) (i : ℕ) : Ql B.p :=
  B.iC.symm ((Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (D.N - i)) * a.esymm i)

theorem sq_ne (w : RamanujanSelberg.Pl D.K) : (Real.sqrt (RamanujanSelberg.q w) : ℂ) ≠ 0 := by
  have h0 : 0 < RamanujanSelberg.q w := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast (Real.sqrt_pos.2 h0).ne'

theorem sat_ext (w : RamanujanSelberg.Pl D.K) {a b : Multiset ℂ} (ha : a.card = D.N) (hb : b.card = D.N)
    (h : ∀ i, 0 < i → i ≤ D.N → evV w a i = evV w b i) : a = b :=
  esymm_ext ha hb fun i hi hN => mul_left_cancel₀ (pow_ne_zero _ (sq_ne w)) (B.iC.symm.injective (h i hi hN))

theorem isobaric_satake_card₂ {S : RamanujanSelberg.RealIsobaricSum D.K} (hS : S.rank = D.N) {w : RamanujanSelberg.Pl D.K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters w a) :
    a.card = D.N := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [Multiset.card_sum, ← hS]
  exact Finset.sum_congr rfl fun i _ => by simpa using (hb i).1

theorem T_ne (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (w : PlaceOutsideLevel D n) : f (T D c n w D.N) ≠ 0 := by
  intro h
  have e : T D c n w D.N * AbstractLevelHeckeAlgebra.mk D c (MvPolynomial.X (Sum.inr w)) = 1 := by
    rw [← mk_XT_eq, XT_top_degree]
    show Ideal.Quotient.mk (heckeRelationIdeal D c n) _ * Ideal.Quotient.mk (heckeRelationIdeal D c n) _ = Ideal.Quotient.mk (heckeRelationIdeal D c n) 1
    rw [← map_mul, Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨w, rfl⟩
  have := congrArg f e
  rw [map_mul, map_one, h, zero_mul] at this
  exact zero_ne_one this

theorem not_mem_zero {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hE : EvF n χ φ f)
    (w : PlaceOutsideLevel D n) {a : Multiset ℂ} (ha : HasSatakeParameters₂ w.1 φ a) : (0 : ℂ) ∉ a := fun h0 => T_ne n f w (by
  have hc : a.card = D.N := ha.choose_spec.2.2.1
  rw [hE.2 w D.N a hN0 le_rfl ha, esymm_top hc, Multiset.prod_eq_zero h0, mul_zero, map_zero])

theorem act_val {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hE : EvF n χ φ f) {g : AbsGaloisRat}
    (hg : GalK D g) (w : PlaceOutsideLevel D n) {a : Multiset ℂ} (ha : HasSatakeParameters₂ (mvF g w.1) φ a) :
    (if g ∈ DworkFamily.St.Gal B.E then a else a.map (·⁻¹)).card = D.N ∧ ∀ i, 0 < i → i ≤ D.N →
      f (heckeGaloisAction n hg (T D c n w i)) = evV w.1 (if g ∈ DworkFamily.St.Gal B.E then a else a.map (·⁻¹)) i := by
  have hc : a.card = D.N := ha.choose_spec.2.2.1
  refine ⟨by split_ifs <;> simp [hc], fun i hi hN => ?_⟩
  let w' : PlaceOutsideLevel D n := ⟨_, not_in_badPlaces_mvF hg w⟩
  have hq : RamanujanSelberg.q w'.1 = RamanujanSelberg.q w.1 := q_mvF hg w.1
  by_cases hG : g ∈ DworkFamily.St.Gal B.E
  · rw [if_pos hG, (heckeGaloisAction_heckeOperator hg w hi hN).1 hG, hE.2 w' i a hi hN ha, hq]
    rfl
  · rw [if_neg hG]
    have e := congrArg f ((heckeGaloisAction_heckeOperator hg w hi hN).2 hG)
    rw [map_mul] at e
    refine mul_right_cancel₀ (T_ne n f w') (e.trans ?_)
    rw [hE.2 w' D.N a hN0 le_rfl ha, evV, Nat.sub_self, mul_zero, pow_zero, one_mul, esymm_top hc, ← map_mul, mul_assoc]
    rcases Nat.lt_or_ge i D.N with h | h
    · rw [hE.2 w' (D.N - i) a (by omega) (by omega) ha, hq, show D.N - (D.N - i) = i by omega, mul_comm (D.N - i) i,
        esymm_inv a (not_mem_zero hE w' ha) (D.N - i) i (by omega)]
    · obtain rfl : i = D.N := le_antisymm hN h
      rw [Nat.sub_self, mul_zero, pow_zero, one_mul, esymm_inv a (not_mem_zero hE w' ha) 0 D.N (by omega)]
      simp [T, Multiset.esymm]

theorem mem_sp_self₂ {φ : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hS : ArtinGalois.Aut.Sph φ) : φ ∈ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.subset_span ⟨hS, hc, Eventually.of_forall fun _ _ h => h⟩

theorem sp_le_of_eventually_satake {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (hS : ArtinGalois.Aut.Sph φ) (h : ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a) :
    ArtinGalois.Aut.SatakeSpan φ' ≤ ArtinGalois.Aut.SatakeSpan φ :=
  Submodule.span_mono fun ψ hψ => ⟨hS, hψ.2.1, (h.and hψ.2.2).mono fun _ hu a ha => hu.2 a (hu.1 a ha)⟩

variable (C : Cx D c H) (hC : C.FamilyComplexHypotheses)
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
    have := occurs_comp_heckeGaloisAction C hC f (galK_inv hg) (hC.form n χ φ f _ hμ hF hS hE rfl).2.1
    have e : ∀ a (ha : GalK D a), a = g → heckeGaloisAction (c := c) n ha = heckeGaloisAction n hg := fun a ha e => by subst e; rfl
    rwa [e _ _ (inv_inv g)] at this
  refine point_eq C hC hL hμ hF hS hE (g0_act f hg) ho ?_
  filter_upwards [hI g hg] with w h hw a ha i hi hN
  have h' := h (mvF g w) a (mvF_spec hg w) ha
  rw [RingHom.comp_apply, (act_val hE hg ⟨w, hw⟩ h').2 i hi hN]
  have e : (a.map (·⁻¹)).map (·⁻¹) = a := by simp [Multiset.map_map]
  split_ifs <;> simp only [e]

theorem invAt_point (hL : ArtinGalois.CuspidalCohomologyInputs.L1b) {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hμ : IsOfFinOrder χ.μ) (hF : IsForm n χ φ) (hS : ArtinGalois.Aut.Sph φ) (hE : EvF n χ φ f) (hI : IsInv φ) {g : AbsGaloisRat}
    (hg : GalK D g) : InvAt g (f.comp (prT D c n)) := fun t t' h => by
  show f (t'.at n) = f (t.at n)
  rw [eq_heckeGaloisAction_of_actRel hg h n]
  exact RingHom.congr_fun (act_fix C hC hL hμ hF hS hE hI hg) (t.at n)

omit hC in
theorem inv_of_point {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p}
    (hF : IsForm n χ φ) (hE : EvF n χ φ f)
    (h : ∀ g, GalK D g → InvAt g (f.comp (prT D c n))) : IsInv φ := by
  intro g hg
  filter_upwards [eventually_not_in_badPlaces n] with w hw w' a hm ha
  obtain rfl := mv_eq hg hm
  obtain ⟨b, hb⟩ := ArtinGaloisProofs.f6_kt3.exists_satake_of_isForm hF ⟨_, not_in_badPlaces_mvF hg ⟨w, hw⟩⟩
  obtain ⟨hc, hv⟩ := act_val hE hg ⟨w, hw⟩ hb
  have e : a = if g ∈ DworkFamily.St.Gal B.E then b else b.map (·⁻¹) :=
    sat_ext w ha.choose_spec.2.2.1 hc fun i hi hN => by
      rw [← hv i hi hN]
      let τ : bT D c := show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n (T D c n ⟨w, hw⟩ i)
      have et : τ.at n = T D c n ⟨w, hw⟩ i := Pi.single_eq_same n _
      have := h g hg τ _ (actRel_heckeGaloisAction hg τ)
      change f (heckeGaloisAction n hg (τ.at n)) = f (τ.at n) at this
      rw [et] at this
      rw [this]
      exact (hE.2 ⟨w, hw⟩ i a hi hN ha).symm
  have hb' : b = if g ∈ DworkFamily.St.Gal B.E then a else a.map (·⁻¹) := by
    rw [e]; split_ifs <;> simp [Multiset.map_map]
  exact hb' ▸ hb

end ArtinGaloisProofs.f7_71
