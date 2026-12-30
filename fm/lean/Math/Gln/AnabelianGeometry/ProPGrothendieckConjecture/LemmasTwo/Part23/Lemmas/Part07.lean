import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.StableIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U O P : Subgroup Q}
omit [IsTopologicalGroup Q] in
theorem layer_trans (a : SubgroupPairLayerCondition p U O) (b : SubgroupPairLayerCondition p O P) : SubgroupPairLayerCondition p U P := by
  obtain ⟨⟨a, k, c, d⟩, b, j, e, f⟩ := And.intro a b
  refine ⟨b.trans a, k + j, fun y m => by rw [pow_add, pow_mul]; exact e _ (c y m), fun l o y m => ?_⟩
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  choose g hg using fun y : O => d l o ⟨y, a y.2⟩ y.2
  rw [pow_add, show y = ⟨(⟨y, b m⟩ : O), y.2⟩ from rfl, hg]
  exact mul_dvd_mul_left _ (f (.mk' (fun y => .ofAdd (g y)) fun x y => show g (x * y) = g x + g y from mul_left_cancel₀ p0 ((hg _).symm.trans ((congrArg Multiplicative.toAdd (map_mul l ⟨x, a x.2⟩ ⟨y, a y.2⟩)).trans (by rw [toAdd_mul, hg, hg]; exact (mul_add ..).symm))))
    (((continuous_const_mul ((p : ℤ_[p]) ^ k)).isClosedEmbedding (mul_right_injective₀ p0)).isInducing.continuous_iff.2 ((o.comp (continuous_subtype_val.subtype_mk _)).congr hg)) _ m)
theorem fk_of_mem_iff_forall_ho_eq_zero (o : IsOpen (U : Set Q)) {n : ℕ} (m : ∀ y, y ∈ P ↔ y ∈ U ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom U f → f y = 0) : SubgroupPairLayerCondition p U P := ⟨fun y a => ((m y).1 a).1, n, fun y a => (m _).2 ⟨pow_mem a _, fun f h => by
  have : ∀ i : ℕ, f (y ^ i) = i * f y := fun i => i.rec (by simpa using h.2.2 1 U.one_mem 1 U.one_mem) fun i q => by rw [pow_succ, h.2.2 _ (pow_mem a i) _ a, q]; push_cast; ring
  rw [this, ZMod.natCast_self, zero_mul]⟩, fun l c y a => by
  obtain ⟨f, u, v⟩ := exists_extension_of_additive_on_open o (fun y : U => PadicInt.toZModPow n (l y).toAdd) ((SO.V.isLocallyConstant_toZModPow₇ n).continuous.comp c) fun s t => by rw [map_mul, toAdd_mul, map_add]
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  exact (v y).symm.trans (((m y).1 a).2 f u)⟩
end
def LayersCofinal : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ V : Subgroup Q, IsOpenCharacteristicSubgroup V → ∃ O ≤ V, IsOpenCharacteristicSubgroup O ∧ SubgroupPairLayerCondition p ⊤ O
def I3' : Prop := VirtuallySolubleAction.ForAllLayersUnderHypothesis fun p _ Q _ _ G U₀ => (∀ O' ≤ U₀, IsOpenCharacteristicSubgroup O' → ∃ O ≤ O', IsOpenCharacteristicSubgroup O ∧ ∃ I : Fa p O, VirtuallySolubleAction.IsIdealFamily G I ∧ I ≠ sat TwistedCoboundaries ∧ I ≠ sat ContinuousTwistedCocycles ∧ ∀ k : O →* O, ⇑k ∈ VirtuallySolubleAction.rs (U₀.map MulAut.conj) O → ∀ ψ : Pt p O, Continuous ψ → ∀ c ∈ I ψ, c ∘ k ∈ I (ψ.comp k)) →
  ∃ U₁ ≤ U₀, ∃ (M : ∀ U : Subgroup Q, Fa p U) (m : ℕ), IsOpenCharacteristicSubgroup U₁ ∧ IsPersistentOfRank G U₁ M m ∧ m ≠ 0 ∧ ¬ HoldsOffThinSet fun ψ => M U₁ ψ = ContinuousTwistedCocycles ψ
def H6' : Prop := VirtuallySolubleAction.ForAllNormalisersWithoutFiniteOrbit fun p _ Q _ _ _ G U₀ => (∀ U ≤ U₀, IsOpen (U : Set Q) → A2 (p := p) (U := U) G U₀ ContinuousTwistedCocycles) → ∃ U ≤ U₀, IsOpenCharacteristicSubgroup U ∧ SubgroupPairLayerCondition p ⊤ U ∧ LiesInFrattiniSubgroup p U ∧ ∀ I : Fa p U, VirtuallySolubleAction.IsIdealFamily G I → HoldsOffThinSet (fun ψ => I ψ = TwistedCoboundaries ψ) ∨ HoldsOffThinSet fun ψ => I ψ = ContinuousTwistedCocycles ψ
def G8' : Prop := A7 fun p _ _ _ _ G U c => c → ∃ O, SubgroupPairLayerCondition p U O ∧ IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (cs G) O
theorem layersCofinal_holds : LayersCofinal := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 V v
  have : V.Normal := ⟨fun y m q => v.2 (MulAut.conj q) (IsTopologicalGroup.continuous_conj q) y m⟩
  have := V.quotient_finite_of_isOpen v.1
  have := QuotientGroup.discreteTopology v.1
  obtain ⟨O, ⟨c, f⟩, mn⟩ := (measure fun O : Subgroup Q => Nat.card (O.map (QuotientGroup.mk' V))).wf.has_min {O | IsOpenCharacteristicSubgroup O ∧ SubgroupPairLayerCondition p ⊤ O} ⟨⊤, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, le_rfl, 0, fun _ _ => trivial, fun _ _ _ _ => by simp⟩
  obtain ⟨e, q⟩ := hQ V v.1 ‹_›
  obtain ⟨_ | n, w⟩ := IsPGroup.iff_card.1 ((IsPGroup.of_card (G := Q ⧸ V) q).to_subgroup (O.map (QuotientGroup.mk' V)))
  · exact ⟨O, ((Subgroup.map_eq_bot_iff _).1 (Subgroup.card_eq_one.1 w)).trans (QuotientGroup.ker_mk' V).le, c, f⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O c.1
  obtain ⟨P, m, d, k⟩ := exists_frattini_sublayer (p := p) x c (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv hQ u)) le_rfl
  obtain ⟨M, t⟩ := Sylow.exists_subgroup_card_pow_prime p (n := n) (w ▸ pow_dvd_pow p n.le_succ)
  have i : M.index = p := mul_left_cancel₀ (NeZero.ne (p ^ n)) (by rw [← pow_succ, ← w, ← t, M.card_mul_index])
  have := M.normal_of_index_eq_minFac_card (by rw [i, w, hp.1.pow_minFac n.succ_ne_zero])
  refine (mn P ⟨d, layer_trans f (fk_of_mem_iff_forall_ho_eq_zero c.1 m)⟩ (((Subgroup.card_le_of_le (K := M.map (Subgroup.subtype _)) ?_).trans_eq ((Subgroup.card_map_of_injective (Subgroup.subtype_injective _)).trans t)).trans_lt ((Nat.pow_lt_pow_succ hp.1.one_lt).trans_eq w.symm))).elim
  rintro _ ⟨y, o, rfl⟩
  exact ⟨_, (QuotientGroup.eq_one_iff _).1 (k _ ((QuotientGroup.mk' M).comp ((QuotientGroup.mk' V).subgroupMap O)) i ((IsLocallyConstant.of_discrete (QuotientGroup.mk' M)).comp_continuous ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)) ⟨y, ((m y).1 o).1⟩ o), rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
