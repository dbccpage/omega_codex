import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.SaturatedLogarithmStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.IndexBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.P ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem gr_ad (Y : ClosedProPSurfaceGroup p) : ∃ G : Subgroup (MulAut Y.Q), (∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → k ∈ G) ∧ (∀ k ∈ G, IsFrattiniTrivial p k) ∧ AdK p G ∧ ∀ k ∈ G, ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ := by
  have he := endomorphismsEquicontinuous_of_proP (proP_surfaceGroup Y) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have jt : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meK z.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd)
  have cp : IsCompactOverInner ((⊤ : Subgroup (meM Y.Q)ˣ).map meK) := ⟨by rintro _ ⟨y, rfl⟩; exact ⟨unitOfContinuousMulAut (conj y) (hasMultiplier_conj_one y).1 (continuous_inv_mulAut_of_t2 (hasMultiplier_conj_one y).1), trivial, rfl⟩,
    (meM Y.Q)ˣ, inferInstance, inferInstance, inferInstance, inferInstance, meK, jt, (MonoidHom.range_eq_map _).symm⟩
  have c2 := ((cg_holds p Y).2.2 _ cp).1
  have ag := (((cg_holds p Y).2.2 _ c2).2.1 inf_le_right).1
  exact ⟨(⊤ : Subgroup (meM Y.Q)ˣ).map meK ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}, fun k s => ⟨⟨unitOfContinuousMulAut k s.1 (continuous_inv_mulAut_of_t2 s.1), trivial, rfl⟩, Subgroup.subset_closure s⟩, fun k m => cg_cl.1 m.2, ag _ (ad_k nodalCurveReduction_holds₇), ag _ (log_pow_eq_smul nodalCurveReduction_holds₇)⟩
theorem gr_x {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} : l ∈ adX (1 : U →* ℂ_[p]) ↔ IsZeroExtendedHom U l :=
  ⟨fun h => ⟨h.1, h.2.1, fun a u b v => by simpa using h.2.2 ⟨a, u⟩ ⟨b, v⟩⟩, fun h => ⟨h.1, h.2.1, fun u v => by simpa using h.2.2 _ u.2 _ v.2⟩⟩
theorem gr_c1 (U : Subgroup Y.Q) : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
theorem conj_preserves_open_normal_subgroup {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) (n : O.Normal) (s : Y.Q) : IsOpenInvariant (conj s) O := ⟨o, fun z => ⟨fun a => by simpa [mul_assoc] using n.conj_mem _ a s⁻¹, fun a => n.conj_mem _ a s⟩⟩
theorem gr_hc {O : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (o : IsOpen (O : Set Y.Q)) (n : O.Normal) (h : IsZeroExtendedHom O l) (s : Y.Q) : IsZeroExtendedHom O (l ∘ conj s) := isForm_comp_of_isOpenInvariant h (hasMultiplier_conj_one s).1 (conj_preserves_open_normal_subgroup o n s)
theorem hom_on_subgroup_add {U : Subgroup Y.Q} {l l' : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (h' : IsZeroExtendedHom U l') : IsZeroExtendedHom U (l + l') := Ho_of_mem_span (add_mem (Submodule.subset_span h) (Submodule.subset_span h'))
theorem gr_hs {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (a : ℂ_[p]) (h : IsZeroExtendedHom U l) : IsZeroExtendedHom U (a • l) := Ho_of_mem_span (Submodule.smul_mem _ a (Submodule.subset_span h))
structure grT (T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]) : Prop where
  ho : ∀ {U : Subgroup Y.Q} {l}, IsOpen (U : Set Y.Q) → IsZeroExtendedHom U l → IsZeroExtendedHom U (T l)
  ad : ∀ {U : Subgroup Y.Q} {l l'}, IsOpen (U : Set Y.Q) → IsZeroExtendedHom U l → IsZeroExtendedHom U l' → T (l + l') = T l + T l'
  sm : ∀ {U : Subgroup Y.Q} {l} (a : ℂ_[p]), IsOpen (U : Set Y.Q) → IsZeroExtendedHom U l → T (a • l) = a • T l
  rs : ∀ {U O : Subgroup Y.Q} {l}, IsOpen (O : Set Y.Q) → O ≤ U → IsZeroExtendedHom U l → T (Set.indicator O l) = Set.indicator O (T l)
  cj : ∀ {O : Subgroup Y.Q} {l} (s : Y.Q), IsOpen (O : Set Y.Q) → O.Normal → IsZeroExtendedHom O l → T (l ∘ conj s) = T l ∘ conj s
theorem gr_t1 : grT (Y := Y) id := ⟨fun _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
theorem grT.comp {T T' : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (a : grT T) (b : grT T') : grT fun l => T (T' l) :=
  ⟨fun o h => a.ho o (b.ho o h), fun o h h' => by rw [b.ad o h h', a.ad o (b.ho o h) (b.ho o h')], fun c o h => by rw [b.sm c o h, a.sm c o (b.ho o h)],
    fun o le h => by rw [b.rs o le h, a.rs o le (b.ho (Subgroup.isOpen_mono le o) h)], fun s o n h => by rw [b.cj s o n h, a.cj s o n (b.ho o h)]⟩
theorem grT.add {T T' : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (a : grT T) (b : grT T') : grT fun l => T l + T' l :=
  ⟨fun o h => hom_on_subgroup_add (a.ho o h) (b.ho o h), fun o h h' => by rw [a.ad o h h', b.ad o h h']; abel, fun c o h => by rw [a.sm c o h, b.sm c o h, smul_add],
    fun o le h => by rw [a.rs o le h, b.rs o le h, Set.indicator_add'], fun s o n h => by rw [a.cj s o n h, b.cj s o n h]; rfl⟩
theorem grT.smul {T : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (c : ℂ_[p]) (a : grT T) : grT fun l => c • T l :=
  ⟨fun o h => gr_hs c (a.ho o h), fun o h h' => by rw [a.ad o h h', smul_add], fun d o h => by rw [a.sm d o h, smul_comm],
    fun {_ O _} o le h => by rw [a.rs o le h]; exact funext fun y => by by_cases hy : y ∈ (O : Set Y.Q) <;> simp [hy], fun s o n h => by rw [a.cj s o n h]; rfl⟩
theorem gr_t0 : grT (Y := Y) fun _ => 0 := ⟨fun _ _ => ⟨continuous_const, by simp, by simp⟩, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ _ => rfl⟩
variable {G : Subgroup (MulAut Y.Q)} (H : AdK p G)
include H
theorem growth_property_of_homomorphism {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (o : IsOpen (U : Set Y.Q)) (h : IsZeroExtendedHom U l) : IsPolynomialAlongLayer l := indexOperator_aux_le_of_finiteOrder H o (gr_c1 U) (gr_x.2 h)
theorem natural_operator_log {k} (m : k ∈ G) : grT (lg k) := by
  have ho : ∀ {U : Subgroup Y.Q} {l}, IsOpen (U : Set Y.Q) → IsZeroExtendedHom U l → IsZeroExtendedHom U (lg k l) := fun o h => gr_x.1 (log_mem_of_finiteOrderCharacter H o (gr_c1 _) m (gr_x.2 h))
  refine ⟨ho, fun o h h' => (ad_lin H m (growth_property_of_homomorphism H o h) (growth_property_of_homomorphism H o h') 0).2.1, fun a o h => (ad_lin H m (growth_property_of_homomorphism H o h) (growth_property_of_homomorphism H o h) a).2.2, fun {U O l} o le h => funext fun y => ?_, fun {O l} s o n h => funext fun y => ?_⟩
  · by_cases hy : y ∈ O
    · rw [Set.indicator_of_mem hy]
      exact ad_loc H m o fun n hn => by rw [Set.indicator_of_mem (show n * y ∈ (O : Set Y.Q) from mul_mem hn hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      exact (ho o (Ho_indicator_and_eq_zero_of_restrict h o le).1).2.1 y hy
  · refine tendsto_nhds_unique (ad_tend H m (growth_property_of_homomorphism H o (gr_hc o n h s)) y) ((ad_tend H m (growth_property_of_homomorphism H o h) (conj s y)).congr' ?_)
    filter_upwards [ad_ev H m o s] with j hj
    have e : (k ^ p ^ j) (conj s y) = conj ((k ^ p ^ j) s * s⁻¹) (conj s ((k ^ p ^ j) y)) := by simp [mul_assoc]
    rw [e, Function.comp, Function.comp, show l (conj ((k ^ p ^ j) s * s⁻¹) (conj s ((k ^ p ^ j) y))) = l (conj s ((k ^ p ^ j) y)) from congrFun (form_comp_conj h hj) _]
theorem gr_wd {w : List (MulAut Y.Q)} (m : ∀ k ∈ w, k ∈ G) : grT fun l => w.foldr lg l := by
  induction w with
  | nil => exact gr_t1
  | cons k w i => exact (natural_operator_log H (m k (by simp))).comp (i fun k o => m k (by simp [o]))
theorem natural_operator_sum_words (A : List (MulAut Y.Q) →₀ ℂ_[p]) (m : ∀ w ∈ A.support, ∀ k ∈ w, k ∈ G) : grT fun l => A.sum fun w a => a • w.foldr lg l := by
  unfold Finsupp.sum
  generalize A.support = S at m
  induction S using Finset.cons_induction with
  | empty => simpa using gr_t0
  | cons w S n i =>
    simp only [Finset.sum_cons]
    exact ((gr_wd H (m w (by simp))).smul _).add (i fun w o => m w (by simp [o]))
end ProPGrothendieck.SO.A
