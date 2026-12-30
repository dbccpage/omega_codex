import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.ClassLifting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Submodule PowerSeries
variable {O R S K J I : Type} [Group O] [TopologicalSpace O] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Fintype J] [Fintype I]
def s5D (ω : S →+* R⟦X⟧) (η : O →* S) (θ : O →* R) (μ : O → R) (z : J → O) : Prop := (∀ n, Continuous fun f => coeff n (ω f)) ∧ Continuous η ∧
  (∀ x, constantCoeff (ω (η x)) = θ x ∧ coeff 1 (ω (η x)) = μ x * θ x) ∧ ∃ d, cocyclesGivenByRelationValues η z d ∧ cocyclesGivenByRelationValues θ z (fun i => constantCoeff (ω (d i))) ∧ ∃ k, constantCoeff (ω (d k)) ≠ 0
variable (K) in
abbrev powerSeriesBaseChangeHom (ω : S →+* R⟦X⟧) : S →+* K⟦X⟧ := (PowerSeries.map (algebraMap R K)).comp ω
variable {ω : S →+* R⟦X⟧} {η : O →* S} {θ : O →* R} {μ : O → R} {z : J → O} (H : s5D ω η θ μ z)
omit [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [IsFractionRing R K] [TopologicalSpace S] [IsTopologicalRing S] in
theorem s5_cc (f) : constantCoeff (powerSeriesBaseChangeHom K ω f) = algebraMap R K (constantCoeff (ω f)) := rfl
include H
omit [IsTopologicalRing S]
theorem s5_red {w} (m : w ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω)) : (coeff 1 ∘ w, constantCoeff ∘ w) ∈ ExtensionCocycleSpan θ (algebraMap R K) 1 μ := by
  induction m using span_induction with
  | mem _ m =>
    obtain ⟨y, u, rfl⟩ := m
    refine subset_span ⟨fun x => coeff 1 (ω (y x)), fun x => constantCoeff (ω (y x)), ⟨by simpa using (H.1 0).comp' u.1, fun a b => by simp [u.2, H.2.2.1]⟩, (H.1 1).comp u.1, fun a b => ?_, rfl⟩
    simp only [u.2, map_add, map_mul, coeff_one_mul, H.2.2.1, MonoidHom.one_apply]
    ring
  | zero => exact zero_mem _
  | add u v _ _ i j => convert add_mem i j using 1; ext <;> simp
  | smul c u _ i =>
    have := mem_extensionCocycleSpan_iff.1 i
    convert add_mem (smul_mem _ (constantCoeff c) i) (smul_mem _ (coeff 1 c) (s5_y0.2 (mem_cocycleSpan_algebraMap_iff.2 ⟨this.2.1, fun x y => by simpa using (this.2.2 x y).1⟩))) using 1
    ext <;> simp [coeff_one_mul]
    ring
theorem s5_r0 {w} (m : w ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω)) : constantCoeff ∘ w ∈ CocycleSpan θ (algebraMap R K) :=
  let h := mem_extensionCocycleSpan_iff.1 (s5_red H m); mem_cocycleSpan_algebraMap_iff.2 ⟨h.2.1, fun x y => (h.2.2 x y).1⟩
theorem s5_up {b} (m : b ∈ CocycleSpan θ (algebraMap R K)) : ∃ w ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω), constantCoeff ∘ w = b := by
  classical
  obtain ⟨d, h1, h0, k, n⟩ := H.2.2.2
  have u : IsUnit (powerSeriesBaseChangeHom K ω (d k)) := isUnit_iff_constantCoeff.2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 n).isUnit
  obtain ⟨s, hs⟩ := u.exists_right_inv
  obtain ⟨w, w1, w2⟩ := s5_k2 h1 u ((fun i => C (b (z i))) - Pi.single k (s * ∑ i, powerSeriesBaseChangeHom K ω (d i) * C (b (z i)))) (by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← mul_assoc, hs, one_mul, sub_self])
  refine ⟨w, w1, sub_eq_zero.1 ((s5_k1 h0 (sub_mem (s5_r0 H w1) m)).2 fun i => ?_)⟩
  simp only [Pi.sub_apply, Function.comp, w2, Pi.single_apply, apply_ite constantCoeff, map_sub, map_mul, map_sum, s5_cc, constantCoeff_C, (s5_k1 h0 m).1, mul_zero, map_zero, ite_self, sub_zero, sub_self]
theorem s5_lift {c b} (m : (c, b) ∈ ExtensionCocycleSpan θ (algebraMap R K) 1 μ) : ∃ w ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω), constantCoeff ∘ w = b ∧ coeff 1 ∘ w = c := by
  obtain ⟨w, w1, rfl⟩ := s5_up H (mem_cocycleSpan_algebraMap_iff.2 ⟨(mem_extensionCocycleSpan_iff.1 m).2.1, fun x y => ((mem_extensionCocycleSpan_iff.1 m).2.2 x y).1⟩)
  have := sub_mem m (s5_red H w1)
  rw [Prod.mk_sub_mk, sub_self, s5_y0, one_mul] at this
  obtain ⟨v, v1, v2⟩ := s5_up H this
  refine ⟨w + (X : K⟦X⟧) • v, add_mem w1 (smul_mem _ _ v1), funext fun x => by simp, funext fun x => ?_⟩
  simpa [coeff_one_mul, eq_sub_iff_add_eq'] using congrFun v2 x
theorem isBasisWithExtraVector_cocycleSpan_baseChange [IsTopologicalRing S] {B : I → O → K⟦X⟧} (m : ∀ s, B s ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω)) (F : isBasisWithExtraVector (CocycleSpan θ (algebraMap R K)) (fun s => constantCoeff ∘ B s) fun x => algebraMap R K (θ x) - 1) :
    isBasisWithExtraVector (CocycleSpan η (powerSeriesBaseChangeHom K ω)) B fun x => powerSeriesBaseChangeHom K ω (η x) - 1 := by
  obtain ⟨d, h1, h0, k, n⟩ := H.2.2.2
  have u : IsUnit (powerSeriesBaseChangeHom K ω (d k)) := isUnit_iff_constantCoeff.2 ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 n).isUnit
  have b := sub_one_mem_cocycleSpan (a := powerSeriesBaseChangeHom K ω) H.2.1
  rw [show (fun x => algebraMap R K (θ x) - 1) = constantCoeff ∘ fun x => powerSeriesBaseChangeHom K ω (η x) - 1 from funext fun x => by rw [Function.comp, map_sub, s5_cc, (H.2.2.1 x).1, map_one]] at F
  generalize (fun x => powerSeriesBaseChangeHom K ω (η x) - 1) = β at F b ⊢
  have i : ∀ (c : I → K⟦X⟧) (t : K⟦X⟧), ∑ a, c a • B a + t • β ∈ CocycleSpan η (powerSeriesBaseChangeHom K ω) := fun c t => add_mem (sum_mem fun a _ => smul_mem _ _ (m a)) (smul_mem _ _ b)
  refine ⟨fun w => ⟨fun h => ?_, fun ⟨c, t, e⟩ => e ▸ i c t⟩, fun c t e => ?_⟩
  · have : Module.Finite K⟦X⟧ (CocycleSpan η (powerSeriesBaseChangeHom K ω)) := .of_injective (LinearMap.funLeft _ _ z ∘ₗ Submodule.subtype _)
      ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext ((s5_k1 h1 w.2).2 (congrFun e)))
    refine (le_of_le_smul_of_le_jacobson_bot (N := LinearMap.range ((Fintype.linearCombination _ B).coprod (LinearMap.toSpanSingleton _ _ β))) (I := Ideal.span {(X : K⟦X⟧)})
      (Module.Finite.iff_fg.1 this) (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, maximalIdeal_eq_span_X]) (fun w h => ?_) h).elim fun y e => ⟨y.1, y.2, e.symm⟩
    obtain ⟨c, t, e⟩ := (F.1 _).1 (s5_r0 H h)
    have l := sub_mem h (i (C ∘ c) (C t))
    choose v hv using fun x => X_dvd_iff.2 (show constantCoeff ((w - (∑ a, (C ∘ c) a • B a + C t • β)) x) = 0 by simpa [sub_eq_zero] using congrFun e x)
    obtain ⟨y, y1, y2⟩ := s5_k2 h1 u (fun i => v (z i)) (by simpa only [hv, mul_left_comm _ X, ← Finset.mul_sum, mul_eq_zero, X_ne_zero, false_or] using (s5_k1 h1 l).1)
    have := (s5_k1 h1 (sub_mem l (smul_mem _ X y1))).2 fun i => by rw [Pi.sub_apply, hv, Pi.smul_apply, y2]; exact sub_self _
    exact mem_sup.2 ⟨_, ⟨(C ∘ c, C t), rfl⟩, _, smul_mem_smul (Ideal.mem_span_singleton_self X) y1, (sub_eq_iff_eq_add'.1 (sub_eq_zero.1 this)).symm⟩
  · suffices ∀ n, (∀ a, coeff n (c a) = 0) ∧ coeff n t = 0 from ⟨funext fun a => PowerSeries.ext fun n => (this n).1 a, PowerSeries.ext fun n => (this n).2⟩
    have g : ∀ (c : I → K⟦X⟧) (t : K⟦X⟧), ∑ a, c a • B a + t • β = 0 → constantCoeff ∘ c = 0 ∧ constantCoeff t = 0 := fun c t e =>
      F.2 _ _ (funext fun x => by simpa using congrArg constantCoeff (congrFun e x))
    intro n
    induction n generalizing c t with
    | zero => simpa [funext_iff] using g c t e
    | succ n j =>
      choose c' hc using fun a => X_dvd_iff.2 (congrFun (g c t e).1 a)
      obtain ⟨t, rfl⟩ := X_dvd_iff.2 (g c t e).2
      simp only [hc, mul_smul, ← Finset.smul_sum, ← smul_add, smul_eq_zero, X_ne_zero, false_or, coeff_succ_X_mul] at e ⊢
      exact j c' t e
end ProPGrothendieck.MarkedExtensions₂.B
