import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.EigenrowBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.FinitelyManyClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ}
def pointCocycleClass (A : Cu X Q) (l : Fin n → Q → ℂ_[p]) (V : A.P) (s : X.Au) (i : Fin n) : ℂ_[p] := l i (A.π (Classical.epsilon fun g => g ∈ A.J ∧ s • V.1 = g • V.1))
theorem pointCocycleClass_eq {A : Cu X Q} (l : Fin n → Q → ℂ_[p]) {V : A.P} {s g : X.Au} (m : g ∈ A.J) (e : s • V.1 = g • V.1) : pointCocycleClass A l V s = fun i => l i (A.π g) :=
  have := Classical.epsilon_spec (p := fun g => g ∈ A.J ∧ s • V.1 = g • V.1) ⟨g, m, e⟩
  funext fun i => congrArg (l i) (k2_pi A this.1 m (this.2.symm.trans e))
theorem padicAbsGaloisGroup_smul_add (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := map_add (galoisExtendCompletion σ) a b
theorem padicAbsGaloisGroup_smul_sub (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a - b) = σ • a - σ • b := map_sub (galoisExtendCompletion σ) a b
theorem padicAbsGaloisGroup_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
variable (X) in
def twistedCoboundaryHom : (Fin n → ℂ_[p]) →+ X.Au → Fin n → ℂ_[p] := .mk' (fun c s i => zC p (X.χ s) * X.res s • c i - c i) fun a b => by
  funext s i
  simp only [Pi.add_apply, padicAbsGaloisGroup_smul_add]
  ring
theorem twistedCoboundaryHom_eq (c : Fin n → ℂ_[p]) (s : X.Au) (i) : twistedCoboundaryHom X c s i = zC p (X.χ s) * X.res s • c i - c i := rfl
def fixingSubgroupOverInertia (D : Set X.Ω) : Subgroup X.Au := X.PointwiseFixingSubgroup D ⊓ (padicInertiaSubgroup p).comap X.res
variable (Δ : Subgroup X.Au) (T : Finset (Fin n → ℂ_[p]))
def closedSpanAddSubgroup : AddSubgroup (Fin n → ℂ_[p]) := (AddSubgroup.closure (T : Set (Fin n → ℂ_[p]))).topologicalClosure
def nearCoboundaries (r : ℕ) : AddSubgroup (X.Au → Fin n → ℂ_[p]) where
  carrier := {F | ∃ c ∈ closedSpanAddSubgroup T, ∀ s ∈ Δ, ‖F s - twistedCoboundaryHom X c s‖ ≤ 1 / (r + 1)}
  zero_mem' := ⟨0, zero_mem _, fun s _ => by simp; positivity⟩
  add_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨_, add_mem a1 b1, fun s m => by
    rw [map_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a2 s m) (b2 s m))⟩
  neg_mem' := fun ⟨a, a1, a2⟩ => ⟨_, neg_mem a1, fun s m => by rw [map_neg, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]; exact a2 s m⟩
def twistedCocycles : AddSubgroup (X.Au → Fin n → ℂ_[p]) where
  carrier := {F | ∀ s ∈ Δ, F s ∈ closedSpanAddSubgroup T ∧ ∀ t ∈ Δ, ∀ i, F (s * t) i = F s i + zC p (X.χ s) * X.res s • F t i}
  zero_mem' := fun s _ => ⟨zero_mem _, fun t _ i => by simp [padicAbsGaloisGroup_smul_zero]⟩
  add_mem' := fun a b s m => ⟨add_mem (a s m).1 (b s m).1, fun t o i => by simp only [Pi.add_apply, (a s m).2 t o, (b s m).2 t o, padicAbsGaloisGroup_smul_add]; ring⟩
  neg_mem' := fun a s m => ⟨neg_mem (a s m).1, fun t o i => by simp only [Pi.neg_apply, (a s m).2 t o, ← zero_sub, padicAbsGaloisGroup_smul_sub, padicAbsGaloisGroup_smul_zero]; ring⟩
theorem nearCoboundaries_anti : Antitone (nearCoboundaries Δ T) := fun _ _ l _ ⟨c, a, b⟩ => ⟨c, a, fun s m => (b s m).trans (Nat.one_div_le_one_div l)⟩
variable {Δ T}
theorem closedSpanAddSubgroup_mono {T' : Finset (Fin n → ℂ_[p])} (h : T ⊆ T') : closedSpanAddSubgroup T ≤ closedSpanAddSubgroup T' := AddSubgroup.topologicalClosure_mono (AddSubgroup.closure_mono h)
theorem closedSpanAddSubgroup_iff {c} : c ∈ closedSpanAddSubgroup T ↔ ∃ a : T → ℤ_[p], ∑ t, zC p (a t) • t.1 = c := by
  refine ⟨exists_padicInt_combination_of_mem_closure T, ?_⟩
  rintro ⟨a, rfl⟩
  refine sum_mem fun t _ => PadicInt.denseRange_intCast.induction_on (a t) ((AddSubgroup.isClosed_topologicalClosure _).preimage
    ((AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous.smul continuous_const)) fun k => ?_
  rw [map_intCast, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure t.2)) k
theorem mem_span_of_mem_closedSpanAddSubgroup {c} (h : c ∈ closedSpanAddSubgroup T) : c ∈ Submodule.span ℚ_[p] (T : Set (Fin n → ℂ_[p])) := by
  obtain ⟨a, rfl⟩ := closedSpanAddSubgroup_iff.1 h
  exact sum_mem fun t _ => (funext fun j => Algebra.smul_def (a t : ℚ_[p]) (t.1 j) : (a t : ℚ_[p]) • t.1 = zC p (a t) • t.1) ▸ Submodule.smul_mem _ _ (Submodule.subset_span t.2)
theorem nearCoboundaries_iff {F} : F ∈ ⨅ r, nearCoboundaries Δ T r ↔ ∃ c ∈ closedSpanAddSubgroup T, ∀ s ∈ Δ, F s = twistedCoboundaryHom X c s := by
  refine ⟨fun h => by_contra fun o => ?_, fun ⟨c, a, b⟩ => AddSubgroup.mem_iInf.2 fun r => ⟨c, a, fun s m => by rw [b s m, sub_self, norm_zero]; positivity⟩⟩
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous
  have k : IsCompact (closedSpanAddSubgroup T : Set (Fin n → ℂ_[p])) := (Set.ext fun c => closedSpanAddSubgroup_iff.symm : Set.range (fun a : T → ℤ_[p] => ∑ t, zC p (a t) • t.1) = closedSpanAddSubgroup T) ▸ isCompact_range
    (continuous_finsetSum _ fun t _ => (cz.comp (continuous_apply t)).smul continuous_const)
  obtain ⟨r, e⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed (k) (fun r : ℕ => ⋂ s ∈ Δ, {c | ‖F s - twistedCoboundaryHom X c s‖ ≤ 1 / (r + 1)}) (fun r => isClosed_biInter fun s _ => isClosed_le
    (continuous_const.sub (continuous_pi fun i => (continuous_const.mul ((galoisExtendCompletion_continuous _).comp (continuous_apply i))).sub (continuous_apply i))).norm continuous_const)
    (Set.eq_empty_of_forall_notMem fun c ⟨a, b⟩ => o ⟨c, a, fun s m => sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
      fun r => Set.mem_iInter₂.1 (Set.mem_iInter.1 b r) s m))⟩) (directed_of_isDirected_le fun i j l => Set.iInter₂_mono fun s _ c u => le_trans (α := ℝ) (a := ‖F s - twistedCoboundaryHom X c s‖) u (Nat.one_div_le_one_div l))
  obtain ⟨c, a, b⟩ := AddSubgroup.mem_iInf.1 h r
  exact Set.eq_empty_iff_forall_notMem.1 e c ⟨a, Set.mem_iInter₂.2 b⟩
theorem res_smul_coe_eq_of_mem_fixedField {a : Qb p} (h : a ∈ Cu.Kf Δ) {s} (m : s ∈ Δ) : X.res s • (a : ℂ_[p]) = a := by rw [padicAbsGalois_smul_coe, mv_kf h m]
theorem mem_iInf_nearCoboundaries_of_relation_on_free_line (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) {D : Set X.Ω} (fD : D.Finite) {a : Fin n → Qb p}
    (ij : ∀ w ∈ Submodule.span ℚ_[p] (T : Set (Fin n → ℂ_[p])), ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0) (aK : ∀ i, a i ∈ Cu.Kf (fixingSubgroupOverInertia D)) {F c} (hF : F ∈ twistedCocycles (fixingSubgroupOverInertia D) T) (hc : c ∈ closedSpanAddSubgroup T)
    (hb : twistedCoboundaryHom X c ∈ twistedCocycles (fixingSubgroupOverInertia D) T) (nr : HoldsNearIdentity₃ X fun s => s ∈ fixingSubgroupOverInertia D → ∑ i, (a i : ℂ_[p]) * F s i = zC p (X.χ s) * X.res s • (∑ i, (a i : ℂ_[p]) * c i) - ∑ i, (a i : ℂ_[p]) * c i) :
    F ∈ ⨅ r, nearCoboundaries (fixingSubgroupOverInertia D) T r := by
  refine nearCoboundaries_iff.2 ⟨c, hc, fun s hs => sub_eq_zero.1 (show (F - twistedCoboundaryHom X c) s = 0 from ?_)⟩
  have y := sub_mem hF hb
  replace nr : HoldsNearIdentity₃ X fun s => s ∈ fixingSubgroupOverInertia D → (F - twistedCoboundaryHom X c) s = 0 := nearOne_mono nr fun s e m => ij _ (mem_span_of_mem_closedSpanAddSubgroup (y s m).1) (by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, e m, twistedCoboundaryHom_eq, galois_smul_sum_mul, res_smul_coe_eq_of_mem_fixedField (aK _) m, Finset.mul_sum, mul_left_comm, sub_self])
  generalize F - twistedCoboundaryHom X c = F at y nr
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and nr (eventually_near_one_conj nr s⁻¹)) (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup D) from ⟨D, fD, fun _ => id⟩)
  obtain ⟨W, hW⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 W hW.1).2.2.2 S fS
  refine funext fun i => eq_zero_of_cyclotomicScalar_mul_smul_eq_tate hp U _ fun σ m m' => ?_
  obtain ⟨u, uS, -, rfl⟩ := hU σ m
  obtain ⟨⟨u1, u2⟩, u3⟩ := hS u uS
  have v : u ∈ fixingSubgroupOverInertia D := ⟨u3, m'⟩
  have w := mul_mem (mul_mem (inv_mem hs) v) (inv_mem (inv_mem hs))
  have e1 := (y u v).2 s hs i
  have e2 := (y s hs).2 _ w i
  rw [u2 w, show s * (s⁻¹ * u * s⁻¹⁻¹) = u * s by group, e1, u1 v, Pi.zero_apply, padicAbsGaloisGroup_smul_zero, mul_zero, zero_add, add_zero] at e2
  exact e2
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂)
include hp tg
theorem exists_values_mem_closedSpanAddSubgroup {l : Fin n → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) : ∃ T, ∀ q, (l · q) ∈ closedSpanAddSubgroup T := by
  classical
  obtain ⟨r, x, -, -, gx⟩ := (j_R.2.2.2.2 p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg).1
  refine ⟨Finset.univ.image fun j i => l i (x j), fun q => ?_⟩
  obtain ⟨d, hd⟩ := gx q trivial
  rw [show (l · q) = ∑ j, zC p (d j) • fun i => l i (x j) from funext fun i => by simp [hd _ (z i)]]
  exact sum_mem fun j _ => closedSpanAddSubgroup_iff.2 ⟨Pi.single ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ (d j), by simp [Pi.single_apply, apply_ite]⟩
theorem exists_subgroup_liesOverRationalPointOutside {S : Set X.Ω} (hS : S ⊆ A.LayerFunctionSet ⊤) (fS : S.Finite) {m : ℕ} (V : Fin m → A.P) : ∃ D₀ : Set X.Ω, D₀.Finite ∧ ∀ D ⊇ D₀, D.Finite →
    ∃ Γ ≤ X.PointwiseFixingSubgroup S, A.IsLayerInertiaGroup ⊤ Γ ∧ (∀ i, A.IsOrbitStablePlace ⊤ Γ (V i)) ∧ fixingSubgroupOverInertia D ≤ Γ ∧ ∀ s ∈ Γ, ∃ g ∈ A.J, g * s ∈ fixingSubgroupOverInertia D := by
  obtain ⟨Γ, a, ⟨⟨S₀, f₀, e₀⟩, g2, -, g4, g5⟩, rt⟩ := kf_of j_R p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg S hS m V fS
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) two_pos
  obtain ⟨T₁, f₁, g₁⟩ := ((galoisActionAndLayers_holds p X hp Q A tg).2.2.1 ⊤).1
  refine ⟨_, (f₀.union f₁).union (Set.toFinite {A.t, X.c r, X.c (X.ζ 1)}), fun D l fD => ?_⟩
  have cj : ∀ s ∈ X.PointwiseFixingSubgroup D, ∀ g ∈ A.J, s * g * s⁻¹ ∈ A.J := fun s hs g hg => let ⟨_, a, _⟩ := g₁ s (pointwiseFixer_antitone (fun _ h => l (.inl (.inr h))) hs); (a.2 g hg).1
  let P : Subgroup X.Au := ⟨⟨⟨{s | ∃ g ∈ A.J, g * s ∈ X.PointwiseFixingSubgroup D}, by
      rintro s s' ⟨g, hg, hu⟩ ⟨g', hg', hu'⟩
      exact ⟨_, mul_mem (cj _ hu g' hg') hg, by convert mul_mem hu hu' using 1; group⟩⟩, 1, one_mem _, by simp⟩, by
      rintro s ⟨g, hg, hu⟩
      exact ⟨_, cj _ (inv_mem hu) _ (inv_mem hg), by convert inv_mem hu using 1; group⟩⟩
  have r1 : ∀ g ∈ A.J, X.res g = 1 := fun g m => res_eq_one_iff_mem_Fx_Cs.2 (A.mp.rc.2.2.1 m)
  have PD : P ≤ X.PointwiseFixingSubgroup {A.t, X.c r, X.c (X.ζ 1)} := fun s ⟨g, hg, hu⟩ => (mul_mem_cancel_left (mem_pointwiseFixer_iff.2 (by
    rintro y (rfl | rfl | rfl)
    exacts [mem_Fx_singleton_iff.1 (A.mp.ft hg), mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 hg) _, mem_Fx_Cs_iff.1 (A.mp.rc.2.2.1 hg) _]))).1 (pointwiseFixer_antitone (fun _ h => l (.inr h)) hu)
  obtain ⟨T', f', e, -⟩ := exists_finite_eq_Fx_union ev_holds₂ hp A.mp.rc.1 (Set.mem_insert _ _) fD (U := P) (fun u hu => ⟨1, one_mem _, by simpa using pointwiseFixer_antitone Set.subset_union_right hu⟩) PD
  have d : ∀ s ∈ P ⊓ (padicInertiaSubgroup p).comap X.res, ∃ g ∈ A.J, g * s ∈ fixingSubgroupOverInertia D := fun s ⟨⟨g, hg, hu⟩, h⟩ => ⟨g, hg, hu, show X.res _ ∈ padicInertiaSubgroup p by rwa [map_mul, r1 g hg, one_mul]⟩
  have le : P ⊓ (padicInertiaSubgroup p).comap X.res ≤ Γ := fun s hs => let ⟨g, hg, hu⟩ := d s hs
    (Γ.mul_mem_cancel_left (g2.ge ⟨hg, trivial⟩).1).1 (e₀ ▸ ⟨pointwiseFixer_antitone (fun _ h => l (.inl (.inl h))) hu.1, hu.2⟩)
  refine ⟨_, le.trans a, ⟨⟨_, (Set.toFinite _).union f', by rw [e]⟩, Set.ext fun s => ⟨fun h => g2.le ⟨le h.1, h.2⟩, fun h => ⟨⟨⟨_, inv_mem h.1, by simp⟩,
    show X.res _ ∈ padicInertiaSubgroup p by rw [r1 s h.1]; exact one_mem _⟩, A.mp.rc.2.2.1 h.1⟩⟩, ?_, fun b h => (kf_mem _ b).2 fun s m => mv_kf (g4 h) (le m), fun s m => g5 s (le m)⟩,
    fun i s m => rt i s (le m), fun s m => ⟨⟨1, one_mem _, by simpa using m.1⟩, m.2⟩, d⟩
  rw [e] at PD ⊢
  exact exists_isDiscretelyValuedFullResidue hp A.mp.rc.1 ((Set.toFinite _).union f') hr fun s hs => ⟨c_injective₂ ((c_res_apply s _).trans (mem_pointwiseFixer_iff.1 (PD hs) _ (by simp))),
    c_injective₂ ((c_res_apply s _).trans (mem_pointwiseFixer_iff.1 (PD hs) _ (by simp)))⟩
end ProPGrothendieck.HyperbolicCurves
