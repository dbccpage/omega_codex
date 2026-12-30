import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.WeightOneOccurs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem continuous_padicInt_coe_padicComplex : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
theorem injective_padicInt_coe_padicComplex : Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem d2_mul {l : Q → ℂ_[p]} (h : IsZeroExtendedHom ⊤ l) (x y : Q) : l (x * y) = l x + l y := h.2.2 x (Subgroup.mem_top x) y (Subgroup.mem_top y)
theorem d2_one {l : Q → ℂ_[p]} (h : IsZeroExtendedHom ⊤ l) : l 1 = 0 := by
  have := d2_mul h 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this
theorem additive_hom_conj {l : Q → ℂ_[p]} (h : IsZeroExtendedHom ⊤ l) (x y : Q) : l (x * y * x⁻¹) = l y := by
  have e : l x + l x⁻¹ = 0 := by rw [← d2_mul h, mul_inv_cancel, d2_one h]
  rw [d2_mul h, d2_mul h]
  linear_combination e
theorem d2_lin {l : Q → ℂ_[p]} (h : IsZeroExtendedHom ⊤ l) (c : Multiplicative ℤ_[p] →ₜ* Q) (u : ℤ_[p]) : l (c (ofAdd u)) = zC p u * l (c (ofAdd 1)) := by
  refine PadicInt.denseRange_natCast.induction_on u (isClosed_eq ?_ ?_) fun m => ?_
  · exact h.1.comp (c.continuous.comp continuous_ofAdd)
  · exact continuous_padicInt_coe_padicComplex.mul continuous_const
  · induction m with
    | zero => simp [d2_one h]
    | succ m ih => rw [Nat.cast_succ, ofAdd_add, map_mul c, d2_mul h, ih, map_add (zC p), map_one (zC p)]; ring
theorem d2_cc [IsTopologicalGroup Q] [T2Space Q] {x z : Q} (hz : z ∈ Cyc x) : Commute z x :=
  closure_minimal (s := (Subgroup.zpowers x : Set Q)) (t := {g | g * x = x * g}) (by
    rintro _ ⟨m, rfl⟩
    exact (Commute.refl x).zpow_left m) (isClosed_eq (by fun_prop) (by fun_prop)) hz
variable [Pf Q] {g n : ℕ}
theorem cuspGroup_malnormal (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (h2 : 2 ≤ 2 * g + n) (k : Fin (n + 1)) {x : Q} {u : ℤ_[p]} (u0 : u ≠ 0) (h : x * S.c k (ofAdd u) * x⁻¹ ∈ Cyc (S.c k (ofAdd 1))) :
    ∃ t, x = S.c k t := by
  have hy : 2 < 2 * g + (n + 1) := by omega
  obtain ⟨inj, cen, -⟩ := (CuspidalExtension.unitriangular_CU_holds p g (n + 1) Q S hy).2.2 k
  have d1 : S.c k (ofAdd 1) ≠ 1 := fun e => one_ne_zero (α := ℤ_[p]) (ofAdd.injective (inj (e.trans (map_one _).symm)))
  obtain ⟨X, -, cX, mal⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g (n + 1) Q S _ hy d1
  have cm : Commute (S.c k (ofAdd u)) (S.c k (ofAdd 1)) := by
    show S.c k (ofAdd u) * S.c k (ofAdd 1) = S.c k (ofAdd 1) * S.c k (ofAdd u)
    rw [← map_mul (S.c k), ← map_mul (S.c k), mul_comm]
  obtain ⟨s, hs⟩ := (cX _).1 cm
  obtain ⟨t, ht⟩ := (cX _).1 (d2_cc h)
  have s1 : s ≠ 1 := fun e => u0 (ofAdd.injective (inj (by rw [hs, e, map_one]; exact (map_one _).symm)))
  rw [hs] at ht
  obtain ⟨t', h'⟩ := mal x s t s1 ht
  exact cen x ((cX x).2 ⟨t', h'⟩)
theorem d2_ex (S : CuspidalExtension.ProPSurfaceGroup p g n Q) (w : Fin n → ℤ_[p]) (h : ∑ k, w k = 0) : ∃ F : Q → ℂ_[p], IsZeroExtendedHom ⊤ F ∧ ∀ k, F (S.c k (ofAdd 1)) = zC p (w k) := by
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  obtain ⟨l, ⟨-, -, a3⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ Q S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (fun _ => 1) (fun _ => 1) (fun k => ofAdd (w k)) (by
    simp [CuspidalExtension.rel, List.prod_ofFn, ← ofAdd_sum, h])
  exact ⟨fun q => zC p (toAdd (l q)), ⟨continuous_padicInt_coe_padicComplex.comp (continuous_toAdd.comp l.continuous), fun x hx => absurd (Subgroup.mem_top x) hx, fun x _ y _ => by
    simp only [map_mul, toAdd_mul, map_add]⟩, fun k => by
    show zC p (toAdd (l _)) = _
    rw [a3]; rfl⟩
variable {E : Type} [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p}
omit [TopologicalSpace E] [Pf E] in
theorem d2_nz (inj : Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) {e : E} {d : Q} (h : e ∈ AssociatedSubgroup j d) : κ e d ∈ Cyc d := by
  have := (Subgroup.mem_normalizer_iff.1 h (j d)).1 ⟨d, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers d), rfl⟩
  rw [← hκ] at this
  obtain ⟨y, hy, e'⟩ := this
  exact inj e' ▸ hy
theorem continuous_action_of_injective_conj (cj : Continuous j) (inj : Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (e : E) : Continuous (κ e) := by
  rw [(cj.isClosedEmbedding inj).isEmbedding.continuous_iff, show j ∘ κ e = fun q => e * j q * e⁻¹ from funext (hκ e)]
  exact (continuous_const.mul cj).mul continuous_const
omit [Pf Q] in
theorem d2_kill (ax : IsFiniteIndexLocalAction j κ r) (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (mn : SurfaceGroupCondition κ r S) {ψ : Q → ℂ_[p]} (w : SubgroupFunctionCondition κ r ⊤ 0 ψ) (k : Fin (n + 1)) (s : Multiplicative ℤ_[p]) : ψ (S.c k s) = 0 := by
  have z : ψ (S.c k (ofAdd 1)) = 0 := MarkedSurfaceGroups.tate_eq_zero_of_smul_eq_cyclotomic_mul₂ ax.1 r ax.2.2.2.2.1 ax.2.2.2.2.2.1 _ (by
    filter_upwards [mn.2, w.2] with e h1 h2
    obtain ⟨t, ht⟩ := isConj_iff.1 (h1 k)
    have := h2 (S.c k (ofAdd 1))
    rw [← ht, additive_hom_conj w.1, d2_lin w.1, pow_zero, one_mul] at this
    exact this.symm)
  rw [← ofAdd_toAdd s, d2_lin w.1, z, mul_zero]
theorem d2_w1 (hf : SecondStepRelation) (ax : IsFiniteIndexLocalAction j κ r) (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (mn : SurfaceGroupCondition κ r S) {ψ l : Q → ℂ_[p]} (w0 : SubgroupFunctionCondition κ r ⊤ 0 ψ) (w1 : SubgroupFunctionCondition κ r ⊤ 1 l) :
    ∀ᶠ e in 𝓝 (1 : E), (∀ k, r e • l (S.c k (ofAdd 1)) = l (S.c k (ofAdd 1))) ∧ ∀ t : Fin (n + 1) → Q, (∀ k, κ e (S.c k (ofAdd 1)) = t k * S.c k (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * (t k)⁻¹) →
      ∑ k, ψ (t k) * l (S.c k (ofAdd 1)) = ∑ i, (ψ (S.a i) * l (S.b i) - ψ (S.b i) * l (S.a i)) - r e • ∑ i, (ψ (S.a i) * l (S.b i) - ψ (S.b i) * l (S.a i)) := by
  filter_upwards [mn.2, w0.2, w1.2] with e h1 h2 h3
  have x0 : zC p ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) ≠ 0 := (map_ne_zero_iff _ injective_padicInt_coe_padicComplex).2 (Units.ne_zero _)
  refine ⟨fun k => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := isConj_iff.1 (h1 k)
    have := h3 (S.c k (ofAdd 1))
    rw [← ht, additive_hom_conj w1.1, d2_lin w1.1, pow_one] at this
    exact (mul_left_cancel₀ x0 this).symm
  · have H := hf p g n Q S (κ e).toMonoidHom _ t l ψ (continuous_action_of_injective_conj ax.2.2.1 ax.2.2.2.1 ax.2.2.2.2.2.2.2.1 e) ht w1.1 w0.1 fun i => d2_kill ax S mn w0 i _
    simp only [MulEquiv.coe_toMonoidHom, h2, h3, pow_zero, pow_one, one_mul] at H
    have e2 : zC p ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * r e • ∑ i, (ψ (S.a i) * l (S.b i) - ψ (S.b i) * l (S.a i)) =
        zC p ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * (∑ i, (ψ (S.a i) * l (S.b i) - ψ (S.b i) * l (S.a i)) - ∑ k, ψ (t k) * l (S.c k (ofAdd 1))) := by
      rw [← H, padicAbsGalois_smul_def, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [padicAbsGalois_smul_def, map_sub, map_mul]; ring
    linear_combination mul_left_cancel₀ x0 e2
theorem d2_main (hf : SecondStepRelation) (ax : IsFiniteIndexLocalAction j κ r) (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (mn : SurfaceGroupCondition κ r S) (wl : HasWeightsZeroOneKilling κ r ⊤ ∅) {ψ : Q → ℂ_[p]} (w0 : SubgroupFunctionCondition κ r ⊤ 0 ψ) (i i' : Fin (n + 1)) :
    ∃ b : ℂ_[p], ∀ᶠ e in 𝓝 (1 : E), ∀ t : Fin (n + 1) → Q, (∀ k, κ e (S.c k (ofAdd 1)) = t k * S.c k (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) * (t k)⁻¹) →
      ψ (t i) - ψ (t i') = r e • b - b := by
  classical
  let res : (Q → ℂ_[p]) →ₗ[ℂ_[p]] (Fin (n + 1) → ℂ_[p]) := LinearMap.pi fun k => LinearMap.proj (S.c k (ofAdd 1))
  obtain ⟨F, hF, rF⟩ := d2_ex S (Pi.single i 1 - Pi.single i' 1) (by simp [Finset.sum_sub_distrib])
  have vR : res F ∈ Submodule.span ℂ_[p] (res '' {l | SubgroupFunctionCondition κ r ⊤ 1 l}) := by
    have := Submodule.mem_map_of_mem (f := res) (wl F hF fun _ h => h.elim)
    rw [Submodule.map_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨l, ⟨-, m, hm, w⟩, rfl⟩
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · rw [show res l = 0 from funext fun k => d2_kill ax S mn w k _]; exact zero_mem _
    · exact Submodule.subset_span ⟨l, w, rfl⟩
  obtain ⟨B, BR, sB, li⟩ := exists_linearIndependent ℂ_[p] (res '' {l | SubgroupFunctionCondition κ r ⊤ 1 l})
  rw [← sB] at vR
  have := li.finite
  have := Fintype.ofFinite B
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (show res F ∈ Submodule.span ℂ_[p] (Set.range ((↑) : B → Fin (n + 1) → ℂ_[p])) by rwa [Subtype.range_coe])
  choose L hL eL using fun β : B => BR β.2
  have hck : ∀ k, ∑ β, c β * L β (S.c k (ofAdd 1)) = zC p ((Pi.single i 1 - Pi.single i' 1 : Fin (n + 1) → ℤ_[p]) k) := fun k => by
    have := congrFun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← rF k]
    exact (Finset.sum_congr rfl fun β _ => by rw [← eL β]; rfl).trans this
  let W : B → ℂ_[p] := fun β => ∑ a, (ψ (S.a a) * L β (S.b a) - ψ (S.b a) * L β (S.a a))
  refine ⟨-∑ β, c β * W β, ?_⟩
  filter_upwards [eventually_all.2 fun β => d2_w1 hf ax S mn w0 (hL β)] with e he t ht
  have fc : ∀ β, r e • c β = c β := fun β => by
    refine sub_eq_zero.1 (Fintype.linearIndependent_iff.1 li (fun β => r e • c β - c β) (funext fun k => ?_) β)
    have h1 := congrArg (r e • ·) (hck k)
    simp only [padicAbsGalois_smul_def, map_sum, map_mul] at h1
    simp only [← padicAbsGalois_smul_def, (he _).1 k] at h1
    rw [show r e • zC p ((Pi.single i 1 - Pi.single i' 1 : Fin (n + 1) → ℤ_[p]) k) = zC p ((Pi.single i 1 - Pi.single i' 1 : Fin (n + 1) → ℤ_[p]) k) from padicAbsGalois_smul_algebraMap _ _, ← hck k] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact (Finset.sum_congr rfl fun β _ => by rw [← eL β]; rfl).trans (h1.trans (Finset.sum_congr rfl fun β _ => by rw [← eL β]; rfl))
  have s1 : ∑ k, ψ (t k) * zC p ((Pi.single i 1 - Pi.single i' 1 : Fin (n + 1) → ℤ_[p]) k) = ψ (t i) - ψ (t i') := by
    simp [Pi.single_apply, apply_ite (zC p), mul_sub, Finset.sum_sub_distrib]
  have s2 : ∑ k, ψ (t k) * zC p ((Pi.single i 1 - Pi.single i' 1 : Fin (n + 1) → ℤ_[p]) k) =
      ∑ β, c β * (W β - r e • W β) := by
    simp only [W, ← (he _).2 t ht, ← hck, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have key : r e • (-∑ β, c β * W β) = -∑ β, c β * (r e • W β) := by
    rw [padicAbsGalois_smul_def, map_neg, map_sum]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun β _ => by rw [map_mul, ← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def, fc])
  rw [← s1, s2, key]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
end
theorem d2_of (hf : SecondStepRelation) : D2 := by
  intro p _ Q E _ _ _ _ _ _ j κ r ax g n S mn wl ψ i i' w0
  obtain ⟨b, hb⟩ := d2_main hf ax S mn wl w0 i i'
  have inj := ax.2.2.2.1
  have hκ := ax.2.2.2.2.2.2.2.1
  have tf : Tendsto (Prod.fst : E × Q → E) (𝓝 1) (𝓝 1) := continuous_fst.tendsto' _ _ rfl
  refine ⟨b, ?_⟩
  filter_upwards [tf.eventually hb, tf.eventually mn.2] with z h1 h2 m1 m2
  choose t ht using fun k => isConj_iff.1 (h2 k)
  have h := h1 t fun k => (ht k).symm
  obtain ⟨s, hs⟩ := cuspGroup_malnormal S mn.1 i (Units.ne_zero _) (by rw [ht]; exact d2_nz inj hκ m1)
  have kq : κ (j z.2 * z.1) (S.c i' (ofAdd 1)) = z.2 * t i' * S.c i' (ofAdd ((padicCyclotomicChar (r z.1) : ℤ_[p]ˣ) : ℤ_[p])) * (z.2 * t i')⁻¹ := inj (by
    rw [hκ (j z.2 * z.1), show z.2 * t i' * S.c i' (ofAdd ((padicCyclotomicChar (r z.1) : ℤ_[p]ˣ) : ℤ_[p])) * (z.2 * t i')⁻¹ = z.2 * (t i' * S.c i' (ofAdd ((padicCyclotomicChar (r z.1) : ℤ_[p]ˣ) : ℤ_[p])) * (t i')⁻¹) * z.2⁻¹ by group,
      ht i', map_mul j, map_mul j, map_inv j, hκ z.1]
    group)
  obtain ⟨s', hs'⟩ := cuspGroup_malnormal S mn.1 i' (Units.ne_zero _) (by rw [← kq]; exact d2_nz inj hκ m2)
  have a1 : ψ (t i) = 0 := by rw [hs]; exact d2_kill ax S mn w0 _ _
  have a2 : ψ z.2 + ψ (t i') = 0 := by rw [← d2_mul w0.1, hs']; exact d2_kill ax S mn w0 _ _
  rw [← h, a1]
  linear_combination a2
end ProPGrothendieck.MotivicMarkedExtensions.W
