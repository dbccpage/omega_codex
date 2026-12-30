import Gln.Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Gln.Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction

set_option autoImplicit false
open NumberField LocalCorrespondence LocalCorrespondence.LF
open SymmetricPowerDeduction.Loc (Unr sat)
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

theorem gMod_holds : WeilDeligneDictionary.LocalModelExistence := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds
theorem gex : WeilDeligneDictionary.GEx := WeilDeligneDictionary.gEx WeilDeligneDictionary.flat WeilDeligneDictionary.pIso gMod_holds (WeilDeligneDictionary.gOne WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes)
theorem globalLocalStatement_holds : WeilDeligneDictionary.GlobalModelLocalCompat :=
  WeilDeligneDictionary.gLoc WeilDeligneDictionary.flat gMod_holds (WeilDeligneDictionary.gOne WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes) gex WeilDeligneDictionary.Fin1.pSum WeilDeligneDictionary.Fin1.parameterTensorCompat_holds WeilDeligneDictionary.Fin1.pSym
    WeilDeligneDictionary.Fin1.parameterTemperedCompat_holds WeilDeligneDictionary.Fin1.pUnr
theorem gInd_holds : WeilDeligneDictionary.GlobalInductionCompat := WeilDeligneDictionary.gInd gMod_holds WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pInd WeilDeligneDictionary.gExt
theorem satake_restriction_holds : WeilDeligneDictionary.GlobalRestrictionCompat := WeilDeligneDictionary.gRes gMod_holds WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes

def UnrAt {x : LF} {n : ℕ} (V : WD x n) (b : Multiset ℂ) : Prop :=
  V.Unr ∧ ∀ Φ, LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = b

theorem cast_sat {P Q : WeilDeligneTheory.Pt} (h : P = Q) (φ : WeilDeligneTheory.Par P) : sat (h ▸ φ) = sat φ := by
  subst h; rfl

section one
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {v : RamanujanSelberg.Pl K} {n : ℕ}
  {V : WD (lf v) n} {φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)}

theorem unrAt_iff (hV : WeilDeligneDictionary.FinPar σ v V φ) (b : Multiset ℂ) (hΦ : ∃ Φ : (lf v).W, LF.deg Φ = -1) :
    UnrAt V b ↔ Unr φ ∧ sat φ = b := by
  obtain ⟨M, p, x⟩ := gMod_holds k K σ v
  have hu : V.Unr ↔ Unr φ := ((globalLocalStatement_holds k K σ v).2.2.2 n V φ hV).2.1
  have hs : V.Unr → ∀ Φ, LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = sat φ := fun u Φ hd => by
    rw [(WeilDeligneDictionary.Fin1.pUnr _ M n V).2 u Φ hd, ← hV M p x, cast_sat]
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨Φ, hd⟩ := hΦ
    exact ⟨hu.1 u, (hs u Φ hd).symm.trans (h Φ hd)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨hu.2 u, hs (hu.2 u)⟩

end one

theorem ex_par {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {m : ℕ}
    (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) m) :
    ∃ φ : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u), (∀ u, SymmetricPowerDeduction.Loc.parameterDim (φ u) = m) ∧ ∀ w, WeilDeligneDictionary.FinPar σ w (V w) (φ (AutomorphicRepresentationsGL.plE σ w)) := by
  have h : ∀ u, ∃ φ : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u), SymmetricPowerDeduction.Loc.parameterDim φ = m ∧
      ∀ w (e : AutomorphicRepresentationsGL.plE σ w = u), WeilDeligneDictionary.FinPar σ w (V w) (Eq.rec (motive := fun z _ => WeilDeligneTheory.Par (WeilDeligneTheory.ptV k z)) φ e.symm) := fun u => by
    obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u
    obtain ⟨φ, hφ⟩ := ((gex k K σ w m).2 (V w)).1
    refine ⟨φ, (((gex k K σ w m).2 (V w)).2 φ hφ).1, fun w' e => ?_⟩
    obtain rfl := (AutomorphicRepresentationsGL.plE σ).injective e
    exact hφ
  choose φ h1 h2 using h
  exact ⟨φ, h1, fun w => h2 _ w rfl⟩

theorem isRes_unique {x y : LF} (hI : ∀ e : Ext x y, ∀ w', ∃ w, e.Im w' w) {e : Ext x y} {n : ℕ} {V : WD x n}
    {U U' : WD y n} (h : WD.IsRes e V U) (h' : WD.IsRes e V U') : U.Iso U' := by
  obtain ⟨X, hN, hr⟩ := h
  obtain ⟨X', hN', hr'⟩ := h'
  have key : ∀ A B C : Mat n, A * X.val = X.val * C → B * X'.val = X'.val * C →
      A * (X * X'⁻¹).val = (X * X'⁻¹).val * B := fun A B C a b => by
    have b' : C * X'⁻¹.val = X'⁻¹.val * B := by
      rw [← Units.mul_right_inj X', ← mul_assoc, ← b, mul_assoc, X'.mul_inv, mul_one, ← mul_assoc, X'.mul_inv, one_mul]
    rw [Units.val_mul, ← mul_assoc, a, mul_assoc, b', mul_assoc]
  suffices U'.Iso U by
    obtain ⟨Y, y1, y2⟩ := this
    refine ⟨Y⁻¹, ?_, fun w => ?_⟩
    · rw [← Units.mul_right_inj Y, ← mul_assoc, ← y1, mul_assoc, Y.mul_inv, mul_one, ← mul_assoc, Y.mul_inv, one_mul]
    · rw [← Units.mul_right_inj Y, ← mul_assoc, ← y2, mul_assoc, Y.mul_inv, mul_one, ← mul_assoc, Y.mul_inv, one_mul]
  refine ⟨X * X'⁻¹, key _ _ _ hN hN', fun w' => ?_⟩
  obtain ⟨w, hw⟩ := hI e w'
  exact key _ _ _ (hr w' w hw) (hr' w' w hw)

section ext
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem sat_ind (hS : LocalCorrespondence.LocalDataNonempty) {m : ℕ} (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) m) (v : RamanujanSelberg.Pl F)
    (U : WD (lf v) (m * Module.finrank F K))
    (H : ∀ [Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}]
      (e : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, Ext (lf v) (lf w.1)), (∀ w, (e w).Over) →
        WD.IsInd e (fun w => V w.1) U)
    (b : RamanujanSelberg.Pl K → Multiset ℂ)
    (hb : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ UnrAt (V w) (b w)) :
    UnrAt U (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v},
      (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))) := by
  obtain ⟨f, k, _, _, h, s, σ, c⟩ := AutomorphicRepComparison.Mod.ext_model F K
  let _ : Algebra f k := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have hi : RamanujanSelberg.Inc f k := fun x => rfl
  have _ : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite v).fintype
  have he : ∀ w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}, ∃ e : Ext (lf v) (lf w.1), e.Over := by
    rintro ⟨w, rfl⟩; exact hS.2.2 F K w
  choose e he using he
  obtain ⟨φ, hd, hφ⟩ := ex_par σ V
  have hdim : SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.indFin h φ (AutomorphicRepresentationsGL.plE s v)) = m * Module.finrank F K :=
    (WeilDeligneDictionary.gDim.2.2 f k F K h s σ c).1 φ m _ hd
  obtain ⟨U', hU'⟩ := (gex f F s v _).1 _ hdim
  have hI := gInd_holds f k F K h s σ c φ v e m _ (fun w => V w.1) U' (fun w => ⟨he w, hφ w.1⟩) hU'
  have hUU : U'.Iso U := WeilDeligneDictionary.induction_unique_of_operations WeilDeligneDictionary.ops (lf v) _ _ e m _ _ _ U' U
    (fun w => ⟨1, by simp, fun z => by simp⟩) hI (H e he)
  have hU := ((((gex f F s v _).2 U').2 _ hU').2.2 U).2 hUU
  have hΦ : ∀ x : LF, ∃ Φ : x.W, LF.deg Φ = -1 := fun x => (hS.1 x).2.2
  rw [unrAt_iff s hU _ (hΦ _)]
  obtain ⟨u1, u2⟩ := RamanujanSelberg.unramifiedParameterInduction_holds f k h hi φ (AutomorphicRepresentationsGL.plE s v) (fun w0 h0 => by
    obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective w0
    have h2 := (AutomorphicRepComparison.SatakeInductionRestriction.place_lies_over s σ c v w).1 h0
    exact ⟨by rw [AutomorphicRepComparison.SatakeInductionRestriction.ramificationIdx_plE s σ c]; exact (hb w h2).1, ((unrAt_iff σ (hφ w) _ (hΦ _)).1 (hb w h2).2).1⟩)
  refine ⟨u1, u2.trans ?_⟩
  refine (finsum_mem_eq_of_bijOn (AutomorphicRepresentationsGL.plE σ) ⟨fun w hw => (AutomorphicRepComparison.SatakeInductionRestriction.place_lies_over s σ c v w).2 hw, (AutomorphicRepresentationsGL.plE σ).injective.injOn,
    fun w0 h0 => ?_⟩ fun w hw => ?_).symm
  · obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective w0
    exact ⟨w, (AutomorphicRepComparison.SatakeInductionRestriction.place_lies_over s σ c v w).1 h0, rfl⟩
  · rw [((unrAt_iff σ (hφ w) _ (hΦ _)).1 (hb w hw).2).2, AutomorphicRepComparison.SatakeInductionRestriction.inertiaDeg_plE s σ c]

theorem sat_res (hS : LocalCorrespondence.LocalDataNonempty) {m : ℕ} (V : ∀ v : RamanujanSelberg.Pl F, WD (lf v) m) (w : RamanujanSelberg.Pl K) (U : WD (lf w) m)
    (H : ∀ e : Ext (lf (w.under (𝓞 F))) (lf w), e.Over → WD.IsRes e (V _) U)
    (a : Multiset ℂ) (ha : UnrAt (V (w.under (𝓞 F))) a) :
    UnrAt U (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) := by
  obtain ⟨f, k, _, _, h, s, σ, c⟩ := AutomorphicRepComparison.Mod.ext_model F K
  let _ : Algebra f k := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have hi : RamanujanSelberg.Inc f k := fun x => rfl
  obtain ⟨e, he⟩ := hS.2.2 F K w
  obtain ⟨φ, hd, hφ⟩ := ex_par s V
  have ov := RamanujanSelberg.UnramifiedParameterRestriction.over_w h hi (AutomorphicRepresentationsGL.plE σ w)
  have h2 := RamanujanSelberg.UnramifiedParameterRestriction.main h hi (AutomorphicRepresentationsGL.plE σ w)
  have hu := AutomorphicRepComparison.SatakeInductionRestriction.plE_under_eq_plE_under s σ c w
  rw [hu] at ov h2
  have hΦ : ∀ x : LF, ∃ Φ : x.W, LF.deg Φ = -1 := fun x => (hS.1 x).2.2
  obtain ⟨g1, g2⟩ := (unrAt_iff s (hφ _) _ (hΦ _)).1 ha
  obtain ⟨r1, r2⟩ := h2 _ g1
  let φ' : ∀ u', WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u') := fun u' =>
    AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f (u'.under (𝓞 f))) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f (u'.under (𝓞 f))) (WeilDeligneTheory.ptV k u'))
      (φ (u'.under (𝓞 f)))
  have hφ' : ∀ u u', AutomorphicRepresentationsGL.PlaceLiesOver₆ h u u' → φ' u' = AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u') (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f u) (WeilDeligneTheory.ptV k u'))
      (φ u) := fun u u' o => by
    obtain rfl : u'.under (𝓞 f) = u := by
      obtain ⟨w', rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u'
      obtain ⟨v', rfl⟩ := (AutomorphicRepresentationsGL.plE s).surjective u
      exact (AutomorphicRepComparison.SatakeInductionRestriction.place_lies_over s σ c v' w').2 ((WeilDeligneDictionary.GlobalInductionFinitePlace.under_iff h s σ c v' w').2 o)
    rfl
  have e' : φ' (AutomorphicRepresentationsGL.plE σ w) = AutomorphicRepresentationsGL.resP (WeilDeligneTheory.ptV f (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ w))
      (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ w))) (φ (AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)))) :=
    hφ' _ _ ov
  have hdim : SymmetricPowerDeduction.Loc.parameterDim (φ' (AutomorphicRepresentationsGL.plE σ w)) = m := by
    rw [e', (WeilDeligneDictionary.gDim.2.2 f k F K h s σ c).2 _ _ _ ov, hd]
  obtain ⟨U', hU'⟩ := (gex k K σ w _).1 _ hdim
  have hR := satake_restriction_holds f k F K h s σ c φ φ' hφ' _ w e m (V _) U' he (hφ _) hU'
  have hUU : U'.Iso U := isRes_unique (fun e' w' => (hS.2.1 _ _ e' w').exists) hR (H e he)
  have hU := ((((gex k K σ w _).2 U').2 _ hU').2.2 U).2 hUU
  rw [unrAt_iff σ hU _ (hΦ _), e']
  refine ⟨r1, r2.trans ?_⟩
  rw [g2, AutomorphicRepComparison.SatakeInductionRestriction.inertiaDeg_plE s σ c]

end ext

theorem sat_sum {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K} (hΦ : ∃ Φ : (lf v).W, LF.deg Φ = -1)
    {r n : ℕ} {d : Fin r → ℕ} {V : ∀ i, WD (lf v) (d i)} {U : WD (lf v) n} (H : WD.IsSum V 0 U) {a : Multiset ℂ}
    (hU : UnrAt U a) : ∃ b : Fin r → Multiset ℂ, (∀ i, UnrAt (V i) (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.Mod.model_ex K
  choose φ hφ using fun i => ((gex k K σ v (d i)).2 (V i)).1
  have h2 : WeilDeligneDictionary.FinPar σ v U (∑ i, SymmetricPowerDeduction.Loc.shift ((fun _ => (0 : ℝ)) i) (φ i)) :=
    ((globalLocalStatement_holds k K σ v).1 _ d V (fun _ => 0) φ n U hφ).2 (by simpa [Pi.zero_def] using H)
  have e0 : ∀ i, SymmetricPowerDeduction.Loc.shift (0 : ℝ) (φ i) = φ i := fun i => by simp [SymmetricPowerDeduction.Loc.shift]
  simp only [e0] at h2
  obtain ⟨u, s⟩ := (unrAt_iff σ h2 a hΦ).1 hU
  refine ⟨fun i => sat (φ i), fun i => (unrAt_iff σ (hφ i) _ hΦ).2 ⟨fun c hc => u c ?_, rfl⟩, ?_⟩
  · exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hc⟩
  · rw [← s]
    exact map_sum (Multiset.mapAddMonoidHom _) _ _

end ArtinGaloisProofs.InducedSatakeParameters
