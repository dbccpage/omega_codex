import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part51

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
theorem pt_holds : ProPGrothendieck.CurveTowers.T.L.LocalDiscPointsLemma := by
  intro p _ Y T v D x ζ O na vc gd dx iso _ _ W t ⟨dk, ur⟩
  have hA := And.intro dk vc
  have ms := dk.sA
  have ht := (abv_eq_one_and_transcendental hA).2
  have := tower_isAlgebraic_adjoin_transcendental T ht
  have hR : ProPGrothendieck.CurveTowers.T.L.LocalDiscRegularFunctions T W = ptR p W.A := Set.ext fun _ => exists_isIntegral_smul_iff_mem hA
  have pn : ∀ z, ProPGrothendieck.CurveTowers.T.L.IsLocalDiscPoint T W z ↔ pointCondition p W.W W.A z := fun z => by simp only [ProPGrothendieck.CurveTowers.T.L.IsLocalDiscPoint, hR]; rfl
  simp only [hR, pn, SetLike.mem_coe]
  have cR := fun c => discSubring_le_discRing (discPoint_cM hA c)
  have fM : ∀ d, ∀ a ∈ ptM p W.A, T.af d a = a := fun d a m => (section12_lemma24 T a).1 (pt_MU (U := (fx (Qb p) T.af ⊤).toSubring) (fun _ m => dk.mL m) (IntermediateField.algebraMap_mem _) m) d
  let a : Y.Q → ptR p W.A →+* ptR p W.A := fun d => (T.af d).toRingHom.restrict _ _ fun _ i => IsIntegral.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun r => (fM d _ r.2).symm) i
  have am : ∀ s u x, a s (a u x) = a (s * u) x := fun s u x => Subtype.ext (show T.af s (T.af u x) = T.af (s * u) x by rw [map_mul]; rfl)
  have a1 : ∀ x, a 1 x = x := fun x => Subtype.ext (show T.af 1 x = x by rw [map_one]; rfl)
  have op : ∀ x, IsOpen {s | a s x = x} := fun x => by simp only [Subtype.ext_iff]; exact T.lin.2 x
  have iM : ∀ y, (∀ s, a s y = y) → y.1 ∈ ptM p W.A := fun y h => discPoint_LM hA ((section12_lemma24 T _).2 fun d => congrArg Subtype.val (h d)) y.2
  have fr : ∀ (φ : ptR p W.A →+* ℂ_[p]) s, (∀ x, φ (a s x) = φ x) → s = 1 := fun φ s h => by
    have : Algebra.IsAlgebraic (Algebra.adjoin (Qb p) {t}) T.KK := isAlgebraic_adjoin_iff_top.1 this
    have : IsPrincipalIdealRing (Algebra.adjoin (Qb p) {t}) := .of_surjective _ (Polynomial.algEquivOfTranscendental _ _ ht).surjective
    obtain e | ⟨V, v1, v2, v3⟩ := pt_fr (B := Algebra.adjoin (Qb p) {t}) (fun w h => isIntegral_of_forall_valuationSubring_mem fun U o => h U fun _ m => mem_valuationSubring_of_isIntegral₆ m U o)
      (fun c => Algebra.adjoin_induction (p := fun y _ => y ∈ ptR p W.A) (fun y (e : y = t) => e ▸ le_discRing₂ ms) cR (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) c.2) φ (T.af s) (fun y => ⟨_, h y⟩) (by
        rw [show (T.af s).symm = T.af s⁻¹ from (map_inv ..).symm]
        exact fun y => ⟨_, (h (a s⁻¹ y)).symm.trans (by rw [am, mul_inv_cancel, a1])⟩)
    · exact T.inj ((RingEquiv.ext e).trans (map_one _).symm)
    · exact ur V s (discPoint_sz hA (SurfaceActionLimitTower.A.place_of_ne_top_of_isAlgClosed v1 fun c => v2 (cR c)) fun _ m => v2 (le_discRing₂ m)) fun w => (v3 w).symm
  have lip := fun z z' n n' a m => lipschitz_norm_point_sub_le_norm_parameter_sub (z := z) (z' := z') (a := a) (s := t) (b := 0) hA n n' ms dk.2.1.2.1 (exists_eq_algebraMap_add_mul_of_mem hA) (one_mem _) (map_one _) (by simp) m
  have dA : ∀ a ∈ W.A, (D t)⁻¹ * D a ∈ W.A := fun a m => by
    obtain ⟨b, o, e⟩ := dk.dA m
    rwa [← e, mul_comm b, inv_mul_cancel_left₀ (dk.d0 gd.1.1 dx)]
  refine ⟨fun y m => mem_ptR_of_forall_sz_mem hA fun V sz => ?_, exists_point_parameter_eq_of_norm_lt_one hA ms lip fun c l => ?_, fun y => ⟨fun m V sz => mem_valuationSubring_of_sz_of_mem_ptR hA sz m, mem_ptR_of_forall_sz_mem hA⟩, fun z n => ⟨fun y m => norm_point_le_abv hA n m fun c l => ?_,
    fun d h => pt_in am a1 op n.h (fr _) _ O.isOpen d fun y o => h _ y.2 ((section12_lemma19 T _ _).2 fun s m => congrArg Subtype.val (o s m)),
    fun z' n' => ⟨fun o y m => by simpa [o, sub_eq_zero] using lip z z' n n' y m, fun h => ?_⟩⟩⟩
  · rw [div_eq_inv_mul]
    refine pt_der (V := V.toSubring) (fun _ => mem_valuationSubring_of_sz_of_mem_ptR hA sz) am a1 op (ptN_vl_of_sz hA sz).h (fr _) (fun y o => (SurfaceActionLimitTower.A.placeValue_inv₃ _ t sz.1 (mem_valuationSubring_of_sz_of_mem_ptR hA sz y.2) o).1) ((D t)⁻¹ • D) (fun y o => ?_) ⟨y, m⟩
    obtain ⟨c, c0, -, o⟩ := iM y o
    have := mem_valuationSubring_of_sz_of_mem_ptR hA sz (mul_mem (cR c⁻¹) (le_discRing₂ (dA _ o)))
    rwa [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul, mul_smul_comm, inv_smul_smul₀ c0] at this
  · obtain ⟨V, sz, o⟩ := dk.2.2.2.2.2.snd.choose_spec.2.2.1 c l
    exact ⟨_, ptN_vl_of_sz hA sz, SurfaceActionLimitTower.A.placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 o⟩
  · obtain ⟨S, k, i⟩ := pt_orb am a1 op ⟨_, mul_mem (cR c) m⟩
    refine pt_lt na vc (discPoint_cM hA) discSubring_le_discRing n.h n.1 (fun _ => norm_point_lt_one_of_abv_lt_one hA n) S (fun y o => ?_) (fun c => iM _ fun d => ?_) ((k _).2 ⟨1, a1 _⟩)
    · obtain ⟨d, rfl⟩ := (k y).1 o
      exact (iso d _).trans_lt l
    · have f : a d ⟨_, cR c⟩ = ⟨_, cR c⟩ := Subtype.ext (T.lin.1 d c)
      simpa [Polynomial.eval_prod, Polynomial.map_prod, f] using congrArg (Polynomial.eval ⟨_, cR c⟩) (i d)
  · obtain ⟨d, m, o⟩ := exists_mem_eq_comp_act_of_eq_on_fixed am a1 op _ O.isOpen n.h n'.h fun y o => h _ y.2 ((section12_lemma19 T _ _).2 fun s m => congrArg Subtype.val (o s m))
    exact ⟨d, m, fun y k => o ⟨y, k⟩⟩
end ProPGrothendieck.CurveTowers.T.L
