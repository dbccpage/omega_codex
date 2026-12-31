import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Module
theorem span_eq_top_iff_gram_det_ne_zero {K : Type} [Field K] {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) K)} : Submodule.span K S = ⊤ ↔
    ∃ a : Fin (r ^ 2) → Matrix (Fin r) (Fin r) K, (∀ i, a i ∈ S) ∧ (of fun i j => trace (a j * a i)).det ≠ 0 := by
  have t : ∀ a b : Matrix (Fin r) (Fin r) K, LinearMap.trace K _ (toLin' a * toLin' b) = trace (a * b) := fun a b => by
    rw [End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq]
  rw [← Submodule.map_eq_top_iff (e := toLin' (R := K)), Submodule.map_span, span_top_iff_trace_gram_det_ne_zero (r := r) (by simp)]
  constructor
  · rintro ⟨a, h, d⟩
    choose b h e using h
    obtain rfl : a = fun i => toLin' (b i) := funext fun i => (e i).symm
    exact ⟨b, h, by simpa only [t] using d⟩
  · rintro ⟨a, h, d⟩
    exact ⟨fun i => toLin' (a i), fun i => ⟨_, h i, rfl⟩, by simpa only [t] using d⟩

theorem gram_det_map {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) {r n : ℕ} (a : Fin n → Matrix (Fin r) (Fin r) R) :
    (of fun i j => trace ((a j).map f * (a i).map f)).det = f (of fun i j => trace (a j * a i)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  rw [of_apply, ← Matrix.map_mul, ← AddMonoidHom.map_trace f]
  rfl

theorem exists_gram_det_ne_zero_of_irreducible {R K : Type} [CommRing R] [IsDomain R] [Field K] [IsAlgClosed K] (π : R →+* K) {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) R)} (h1 : 1 ∈ S) (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    (H : ∀ W : Submodule K (Fin r → K), (∀ D (t : R), t ≠ 0 → t • D ∈ Submodule.span R S → ∀ v ∈ W, D.map π *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ a : Fin (r ^ 2) → Matrix (Fin r) (Fin r) R, (∀ i, a i ∈ S) ∧ (of fun i j => trace (a j * a i)).det ≠ 0 := by
  have s1 := span_eq_top_of_irreducible_monoid (K := K) (S := toLin' '' {E | ∃ D : Matrix (Fin r) (Fin r) R, (∃ t : R, t ≠ 0 ∧ t • D ∈ Submodule.span R S) ∧ E = D.map π})
    ⟨1, ⟨1, ⟨1, one_ne_zero, Submodule.smul_mem _ _ (Submodule.subset_span h1)⟩, by simp⟩, toLin'_one⟩ (by
      rintro _ ⟨_, ⟨D, ⟨t, t0, m⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨D', ⟨t', t0', m'⟩, rfl⟩, rfl⟩
      refine ⟨_, ⟨D * D', ⟨t * t', mul_ne_zero t0 t0', ?_⟩, rfl⟩, by rw [Matrix.map_mul, toLin'_mul]; rfl⟩
      have := Submodule.mul_mem_mul m m'
      rw [Submodule.span_mul_span, smul_mul_smul_comm] at this
      exact Submodule.span_mono (by rintro _ ⟨a, x, b, y, rfl⟩; exact hm a x b y) this)
    fun W w => H W fun D t t0 m v hv => w _ ⟨_, ⟨D, ⟨t, t0, m⟩, rfl⟩, rfl⟩ v hv
  have s2 := (Submodule.map_eq_top_iff (e := toLin' (R := K))).1 ((Submodule.map_span _ _).trans s1)
  obtain ⟨a, ha, d⟩ := span_eq_top_iff_gram_det_ne_zero.1 s2
  choose D hD e using ha
  obtain rfl : a = fun i => (D i).map π := funext e
  rw [gram_det_map] at d
  let L := FractionRing R
  have i := FaithfulSMul.algebraMap_injective R L
  have s3 : Submodule.span L (Submodule.span L ((·.map (algebraMap R L)) '' S) : Set (Matrix (Fin r) (Fin r) L)) = ⊤ := span_eq_top_iff_gram_det_ne_zero.2 ⟨fun i => (D i).map (algebraMap R L), fun n => ?_, by
    rw [gram_det_map]
    exact fun z => d (by rw [i (z.trans (map_zero _).symm), map_zero])⟩
  · rw [Submodule.span_span] at s3
    obtain ⟨a, ha, d⟩ := span_eq_top_iff_gram_det_ne_zero.1 s3
    choose b hb e using ha
    obtain rfl : a = fun i => (b i).map (algebraMap R L) := funext fun i => (e i).symm
    rw [gram_det_map] at d
    exact ⟨b, hb, fun z => d (by rw [z, map_zero])⟩
  obtain ⟨t, t0, m⟩ := hD n
  have sm : ∀ (t : R) (a : Matrix (Fin r) (Fin r) R), (t • a).map (algebraMap R L) = algebraMap R L t • a.map (algebraMap R L) := fun t a => by
    ext; simp
  refine (Submodule.smul_mem_iff _ (show algebraMap R L t ≠ 0 from fun z => t0 (i (z.trans (map_zero _).symm)))).1 ?_
  rw [← sm]
  generalize t • D n = a at m
  induction m using Submodule.span_induction with
  | mem a h => exact Submodule.subset_span ⟨a, h, rfl⟩
  | zero => rw [Matrix.map_zero _ (map_zero _)]; exact zero_mem _
  | add a b _ _ x y => rw [Matrix.map_add _ (map_add _)]; exact add_mem x y
  | smul c a _ x => rw [sm]; exact Submodule.smul_mem _ _ x

open PowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem continuous_of_continuous_coeff {V K : Type} [TopologicalSpace V] [CommRing K] [TopologicalSpace K] {f : V → K⟦X⟧} (h : ∀ n, Continuous fun y => coeff n (f y)) : Continuous f :=
  continuous_iff_continuousAt.2 fun _ => (WithPiTopology.tendsto_iff_coeff_tendsto K _ _ _).2 fun n => (h n).continuousAt

theorem exists_cocycle_eq_X_smul {V K : Type} [Group V] [TopologicalSpace V] [Field K] [TopologicalSpace K] [IsTopologicalRing K] {Ψ : V →* K⟦X⟧} (c : ContinuousTwistedCocycles Ψ) (h : ∀ y, constantCoeff (c.1 y) = 0) :
    ∃ d : ContinuousTwistedCocycles Ψ, c = (X : K⟦X⟧) • d ∧ ∀ y, constantCoeff (d.1 y) = coeff 1 (c.1 y) := by
  obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 c.2
  have e : ∀ y, c.1 y = X * PowerSeries.mk fun n => coeff (n + 1) (c.1 y) := fun y => by rw [← sub_const_eq_X_mul_shift, h, map_zero, sub_zero]
  refine ⟨⟨fun y => PowerSeries.mk fun n => coeff (n + 1) (c.1 y), mem_Zc_iff_continuous_cocycle.2 ⟨continuous_of_continuous_coeff fun n => ?_, fun u v => mul_left_cancel₀ (X_ne_zero (R := K)) ?_⟩⟩, Subtype.ext (funext e), fun y => by simp⟩
  · simp only [coeff_mk]
    exact (WithPiTopology.continuous_coeff K _).comp c1
  · rw [mul_add, mul_left_comm, ← e, ← e, ← e, c2]

theorem exists_truncation_dualNumber (K : Type) [CommRing K] [TopologicalSpace K] : ∃ τ : K⟦X⟧ →+* DualNumber K, Continuous τ ∧ ∀ f, (τ f).fst = constantCoeff f ∧ (τ f).snd = coeff 1 f := by
  refine ⟨⟨⟨⟨fun f => ⟨constantCoeff f, coeff 1 f⟩, ?_⟩, fun f g => ?_⟩, ?_, fun f g => ?_⟩, (WithPiTopology.continuous_constantCoeff K).prodMk (WithPiTopology.continuous_coeff K 1), fun _ => ⟨rfl, rfl⟩⟩
  · exact TrivSqZeroExt.ext (by simp) (by simp [coeff_one])
  · exact TrivSqZeroExt.ext (map_mul _ f g) (show coeff 1 (f * g) = constantCoeff f * coeff 1 g + coeff 1 f * constantCoeff g by rw [coeff_one_mul]; ring)
  · exact TrivSqZeroExt.ext (by simp) (by simp)
  · exact TrivSqZeroExt.ext (map_add _ f g) (map_add _ f g)

section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {ψ : Pt p V} {l : V → ℂ_[p]} {Ψ : V →* ℂ_[p]⟦X⟧} (cΨ : Continuous Ψ) (h0 : ∀ y, constantCoeff (Ψ y) = ψ y) (h1 : ∀ y, coeff 1 (Ψ y) = l y * ψ y)
  {r : ℕ} (q : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧) (qB : q ⟨_, character_sub_one_mem_Zc cΨ⟩ = 0)
include h0 h1 qB in
theorem j8_key (c : ContinuousTwistedCocycles Ψ) (a : ℂ_[p]) (h : constantCoeff ∘ c.1 = a • (⇑ψ - 1)) : ∃ d : ContinuousTwistedCocycles Ψ, q c = (X : ℂ_[p]⟦X⟧) • q d ∧ constantCoeff ∘ d.1 = coeff 1 ∘ c.1 - a • (l * ψ) := by
  obtain ⟨d, d1, d2⟩ := exists_cocycle_eq_X_smul (c - (C a : ℂ_[p]⟦X⟧) • ⟨_, character_sub_one_mem_Zc cΨ⟩) fun y => by
    have : constantCoeff (c.1 y) = a * (ψ y - 1) := congrFun h y
    simp [this, h0]
  refine ⟨d, by rw [← map_smul, ← d1, map_sub, map_smul, qB, smul_zero, sub_zero], funext fun y => (d2 y).trans ?_⟩
  simp [h1, coeff_one]

include h0 in
theorem constantCoeff_comp_mem_cocycles₂ (c : ContinuousTwistedCocycles Ψ) : constantCoeff ∘ c.1 ∈ ContinuousTwistedCocycles ψ :=
  mem_Zc_iff_continuous_cocycle.2 ⟨(WithPiTopology.continuous_constantCoeff _).comp (mem_Zc_iff_continuous_cocycle.1 c.2).1, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 c.2).2, h0]⟩

include h0 h1 in
theorem sub_coeff_one_comp_mem_cocycles (c : ContinuousTwistedCocycles Ψ) {s} (h : IsCupProductPrimitive₂ 1 ψ l (constantCoeff ∘ c.1) s) : s - coeff 1 ∘ c.1 ∈ ContinuousTwistedCocycles ψ :=
  mem_Zc_iff_continuous_cocycle.2 ⟨h.1.sub ((WithPiTopology.continuous_coeff _ 1).comp (mem_Zc_iff_continuous_cocycle.1 c.2).1), fun u v => by
    simp [(mem_Zc_iff_continuous_cocycle.1 c.2).2, h0, h1, h.2, coeff_one_mul]
    ring⟩

include h0 h1 qB in
theorem eq_bot_or_eq_top_of_saturated_span_stable (qs : Function.Surjective q) {N : Set (V → V)} {S : Set (Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧)} (hN : ∀ k ∈ N, ∃ ρ ∈ S, ∀ c : ContinuousTwistedCocycles Ψ, ∃ d : ContinuousTwistedCocycles Ψ, d.1 = c.1 ∘ k ∧ q d = ρ *ᵥ q c)
    (H : ∀ W, IsStableCocycleSubmodule N ψ W → (∀ b ∈ an N (TwistedCoboundaries ψ) (ContinuousTwistedCocycles ψ), ∀ c ∈ W, ∀ s (a : ℂ_[p]), IsCupProductPrimitive₂ 1 ψ l c s →
      (b.sum fun k t => t • c ∘ k) = a • (⇑ψ - 1) → (b.sum fun k t => t • s ∘ k) - a • (l * ψ) ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) (W : Submodule ℂ_[p] (Fin r → ℂ_[p]))
    (hW : ∀ D (t : ℂ_[p]⟦X⟧), t ≠ 0 → t • D ∈ Submodule.span ℂ_[p]⟦X⟧ S → ∀ v ∈ W, D.map constantCoeff *ᵥ v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  choose! ρ hρ P P1 P2 using hN
  have z : ∀ c : ContinuousTwistedCocycles Ψ, constantCoeff ∘ c.1 ∈ TwistedCoboundaries ψ → constantCoeff ∘ q c = 0 := fun c h => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    obtain ⟨d, e, -⟩ := j8_key cΨ h0 h1 q qB c a ha.symm
    exact funext fun i => by simp [e]
  have mv : ∀ (D : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) v, constantCoeff ∘ (D *ᵥ v) = D.map constantCoeff *ᵥ (constantCoeff ∘ v) := fun D v => funext fun i => RingHom.map_mulVec _ D v i
  let W' : Submodule ℂ_[p] (V → ℂ_[p]) :=
    { carrier := {c | ∃ d : ContinuousTwistedCocycles Ψ, constantCoeff ∘ d.1 = c ∧ constantCoeff ∘ q d ∈ W}
      zero_mem' := ⟨0, funext fun _ => by simp, by convert W.zero_mem; ext; simp⟩
      add_mem' := by
        rintro _ _ ⟨d, rfl, m⟩ ⟨e, rfl, n⟩
        exact ⟨d + e, funext fun _ => by simp, by convert W.add_mem m n; ext; simp⟩
      smul_mem' := by
        rintro a _ ⟨d, rfl, m⟩
        exact ⟨(C a : ℂ_[p]⟦X⟧) • d, funext fun _ => by simp, by convert W.smul_mem a m; ext; simp⟩ }
  have bw : TwistedCoboundaries ψ ≤ W' := Submodule.span_le.2 (by
    rintro _ rfl
    exact ⟨⟨_, character_sub_one_mem_Zc cΨ⟩, funext fun _ => by simp [h0], by rw [qB]; convert W.zero_mem; ext; simp⟩)
  have sv : ∀ v : Fin r → ℂ_[p], ∃ c, constantCoeff ∘ q c = v := fun v => (qs (C ∘ v)).imp fun c e => by rw [e]; ext; simp
  refine (H W' ⟨bw, by rintro _ ⟨d, rfl, -⟩; exact constantCoeff_comp_mem_cocycles₂ h0 d, by
      rintro k hk _ ⟨d, rfl, m⟩
      refine ⟨P k d, by rw [P1 k hk]; rfl, ?_⟩
      rw [P2 k hk, mv]
      exact hW _ 1 one_ne_zero (Submodule.smul_mem _ _ (Submodule.subset_span (hρ k hk))) _ m⟩ ?_).elim (fun e => ?_) fun e => ?_
  rotate_left
  · refine .inl (eq_bot_iff.2 fun v hv => ?_)
    obtain ⟨c, rfl⟩ := sv v
    exact z c (e.le ⟨c, rfl, hv⟩)
  · refine .inr (eq_top_iff.2 fun v _ => ?_)
    obtain ⟨c, rfl⟩ := sv v
    obtain ⟨d, d1, d2⟩ := e.ge (constantCoeff_comp_mem_cocycles₂ h0 c)
    have := z (c - d) (by
      convert zero_mem (TwistedCoboundaries ψ)
      exact funext fun y => by simpa [sub_eq_zero] using (congrFun d1 y).symm)
    convert d2 using 1
    exact funext fun i => by simpa [sub_eq_zero] using congrFun this i
  rintro b ⟨b1, b2⟩ _ ⟨c, rfl, m⟩ s a hs ha
  have E : ∀ c : ContinuousTwistedCocycles Ψ, ∃ e : ContinuousTwistedCocycles Ψ, q e = (∑ k ∈ b.support, (C (b k) : ℂ_[p]⟦X⟧) • ρ k) *ᵥ q c ∧ (constantCoeff ∘ e.1 = b.sum fun k t => t • (constantCoeff ∘ c.1) ∘ k) ∧
      coeff 1 ∘ e.1 = b.sum fun k t => t • (coeff 1 ∘ c.1) ∘ k := fun c => by
    refine ⟨∑ k ∈ b.support, (C (b k) : ℂ_[p]⟦X⟧) • P k c, ?_, funext fun y => ?_, funext fun y => ?_⟩
    · rw [map_sum, Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun k hk => by rw [map_smul, P2 k (b1 hk), Matrix.smul_mulVec]
    all_goals
      simp only [Finsupp.sum, Function.comp, Submodule.coe_sum, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun k hk => by simp [P1 k (b1 hk)]
  have hM : (∑ k ∈ b.support, (C (b k) : ℂ_[p]⟦X⟧) • ρ k) ∈ Submodule.span ℂ_[p]⟦X⟧ S := Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span (hρ k (b1 hk)))
  generalize (∑ k ∈ b.support, (C (b k) : ℂ_[p]⟦X⟧) • ρ k) = M at E hM
  have dv : ∀ i j, X ∣ M i j := fun i j => by
    obtain ⟨c, hc⟩ := qs (Pi.single j 1)
    obtain ⟨e, e1, e2, -⟩ := E c
    have := congrFun (z e (e2 ▸ b2 _ (constantCoeff_comp_mem_cocycles₂ h0 c))) i
    rw [e1, hc] at this
    exact X_dvd_iff.2 (by simpa using this)
  choose D hD using dv
  obtain rfl : M = (X : ℂ_[p]⟦X⟧) • of D := Matrix.ext hD
  obtain ⟨e, e1, e2, e3⟩ := E c
  obtain ⟨d, d1, d2⟩ := j8_key cΨ h0 h1 q qB e a (e2.trans ha)
  have d3 : q d = of D *ᵥ q c := smul_right_injective _ (X_ne_zero (R := ℂ_[p])) (d1.symm.trans (e1.trans (Matrix.smul_mulVec _ _ _)))
  have := W'.add_mem (show _ ∈ W' from ⟨d, d2, by rw [d3, mv]; exact hW _ _ X_ne_zero hM _ m⟩) (bw (b2 _ (sub_coeff_one_comp_mem_cocycles h0 h1 c hs)))
  convert this using 1
  rw [e3]
  ext y
  simp [Finsupp.sum, mul_sub]
end

theorem exists_arc_with_tangent {p : ℕ} [Fact p.Prime] {I : Type} [Finite I] (a b : I → ℂ_[p]) (ha : ∀ i, ‖a i‖ < 1) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]⟦X⟧, Continuous ev ∧ ∀ i, constantCoeff (ev (.X i)) = a i ∧ coeff 1 (ev (.X i)) = b i := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => ‖b i‖).bddAbove
  obtain ⟨t, ht⟩ := NormedField.exists_lt_norm ℂ_[p] (max B 0)
  have t0 : 0 < ‖t‖ := (le_max_right _ _).trans_lt ht
  obtain ⟨ev, c, e, -⟩ := exists_substitution_norm_coeff_le_one (J := Unit) (fun i => PowerSeries.mk fun n => if n = 0 then a i else b i / t) (fun i d => by
    rw [← coeff_def (s := d) rfl, coeff_mk]
    split_ifs
    · exact (ha i).le
    · rw [norm_div, div_le_one t0]
      exact ((hB ⟨i, rfl⟩).trans (le_max_left _ _)).trans ht.le) ha
  refine ⟨(rescale t).comp ev, continuous_of_continuous_coeff fun n => ?_, fun i => ?_⟩
  · simp only [RingHom.comp_apply, coeff_rescale]
    exact continuous_const.mul ((WithPiTopology.continuous_coeff _ n).comp c)
  · rw [RingHom.comp_apply, e, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_rescale]
    simp [mul_div_cancel₀ _ (norm_pos_iff.1 t0)]

theorem j8_of : J8 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 _ O inn cr K hK ψ l cψ ψ1 hl H
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O cr.1
  have cG : ∀ k ∈ κ.range, Continuous k := by rintro _ ⟨e, rfl⟩; exact h6.comp (.prodMk_right e)
  generalize κ.range = G at *
  let G' : Subgroup (MulAut Q) :=
    { carrier := {k | k ∈ G ∧ ∀ t : Q →* Multiplicative ℤ_[p], Continuous t → ∀ y, t (k y) = t y}
      one_mem' := ⟨one_mem _, fun _ _ _ => rfl⟩
      mul_mem' := fun m n => ⟨mul_mem m.1 n.1, fun t c y => (m.2 t c _).trans (n.2 t c y)⟩
      inv_mem' := fun {k} m => ⟨inv_mem m.1, fun t c y => by simpa using (m.2 t c (k⁻¹ y)).symm⟩ }
  have i1 : MulAut.conj.range ≤ G' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨inn ⟨z, rfl⟩, fun t _ y => by simp⟩
  have i2 : ∀ k ∈ G', Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m :=
    fun k m => ⟨cG k m.1, fun s t c d => by simp only [om, Function.comp, m.2 s c, m.2 t d]⟩
  have hT : ∀ k ∈ rs K O, k ∈ HomologyTrivialStabilizer₂ p (cs G') O := by
    rintro k' ⟨k, m, e⟩
    obtain ⟨n, k1, k2⟩ := mem_nn_iff.1 (hK m)
    have w : ∀ t : O →* Multiplicative ℤ_[p], Continuous t → ∀ y, t (k' y) = t y := fun t d y => by
      obtain ⟨l', h', f⟩ := exists_extension_of_additive_on_open cr.1 (fun y : O => zC p (t y).toAdd) (((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp d)) fun _ _ => by simp
      exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (((f (k' y)).symm.trans ((congrArg l' (e y)).trans (congrFun (k2 l' h') y))).trans (f y)))
    refine ⟨⟨_, ⟨k, ⟨n, fun t c y => ?_⟩, rfl⟩, e⟩, w⟩
    have : O.Normal := ⟨fun u hu g => cr.2 (MulAut.conj g) (cG _ (inn ⟨g, rfl⟩)) u hu⟩
    have := O.quotient_finite_of_isOpen cr.1
    have v : t _ = t _ := w (t.comp O.subtype) (c.comp continuous_subtype_val) ⟨_, O.pow_index_mem y⟩
    simp only [Subgroup.subtype_apply, e, map_pow] at v
    exact pow_left_injective O.index_ne_zero_of_finite v
  suffices s : ActsIrreduciblyOnLayer p (cs G') O from s.imp fun φ s => ⟨s.1, s.2.1, fun W w1 w2 w3 => s.2.2 W w1 w2 fun k ⟨⟨c, ⟨d, m, e⟩, f⟩, n⟩ => w3 k ⟨⟨c, ⟨d, m.1, e⟩, f⟩, n⟩⟩
  refine (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g a b G' p2 hQ h3 i1 i2 O h x χ cr u).2 ?_
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a b G' p2 hQ h3 i1 i2 O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G' p2 hQ h3 i1 i2 O h x χ cr u
  obtain ⟨l1, l2⟩ := mem_Zc_iff_continuous_cocycle.1 hl
  let θ : O →* DualNumber ℂ_[p] := ⟨⟨fun y => ⟨ψ y, l y * ψ y⟩, TrivSqZeroExt.ext (map_one ψ) (show l 1 * ψ 1 = 0 by rw [twistedCocycle_one l2, zero_mul])⟩, fun y z => TrivSqZeroExt.ext (map_mul ψ y z) (show l (y * z) * ψ (y * z) = ψ y * (l z * ψ z) + l y * ψ y * ψ z by simp [l2]; ring)⟩
  obtain ⟨e', c', s'⟩ := f3 θ (cψ.prodMk (l1.mul cψ))
  obtain ⟨ev, c, s⟩ := exists_arc_with_tangent (fun i => (e' (.X i)).fst) (fun i => (e' (.X i)).snd)
    (norm_map_X_lt_one (e := (TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp e') (TrivSqZeroExt.continuous_fst.comp c'))
  obtain ⟨τ, τ1, τ2⟩ := exists_truncation_dualNumber ℂ_[p]
  obtain rfl : τ.comp ev = e' := continuous_eval_mvPowerSeries_ext (τ1.comp c) c' fun i => TrivSqZeroExt.ext ((τ2 _).1.trans (s i).1) ((τ2 _).2.trans (s i).2)
  have h0 : ∀ y, constantCoeff (ev.toMonoidHom.comp χ y) = ψ y := fun y => (τ2 _).1.symm.trans (congrArg TrivSqZeroExt.fst (DFunLike.congr_fun s' y))
  have h1 : ∀ y, coeff 1 (ev.toMonoidHom.comp χ y) = l y * ψ y := fun y => (τ2 _).2.symm.trans (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun s' y))
  have un : ∃ i, IsUnit (ev (.X i)) := by
    by_contra! n
    simp only [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at n
    refine ψ1 (MonoidHom.ext fun y => ?_)
    obtain ⟨α, -, w⟩ := f1 y
    rw [← h0]
    show constantCoeff (ev (χ y)) = 1
    rw [sub_eq_iff_eq_add.1 w.symm]
    simp [n]
  have cΨ : Continuous (ev.toMonoidHom.comp χ) := c.comp u.2.2.1
  have J := fun k hk J t δ j => (jm k hk).2 J t δ j _ ev _ c rfl un
  generalize ev.toMonoidHom.comp χ = Ψ at *
  obtain ⟨β⟩ : Nonempty (Basis (Fin (2 * h - 2)) ℂ_[p]⟦X⟧ (IR.TwistedFirstCohomology Ψ)) := by
    obtain ⟨_, _, _, j⟩ := (jm id gi_id).1
    exact (J _ gi_id _ _ _ j).1
  obtain ⟨M, m, d⟩ := exists_gram_det_ne_zero_of_irreducible (constantCoeff (R := ℂ_[p])) (S := {M | ∃ k ∈ HomologyTrivialStabilizer₂ p (cs G') O, ∃ A, IsActionOnCohomology Ψ k A ∧ M = LinearMap.toMatrix β β A}) ⟨id, gi_id, 1, gi_one, by simp⟩ (by
    rintro _ ⟨k, m, A, o, rfl⟩ _ ⟨k', m', A', o', rfl⟩
    exact ⟨_, gi_comp m' m, _, gi_mul o' o, (LinearMap.toMatrix_mul _ _ _).symm⟩)
    (eq_bot_or_eq_top_of_saturated_span_stable cΨ h0 h1 (β.equivFun.toLinearMap ∘ₗ Submodule.mkQ _) ((congrArg β.equivFun ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span rfl))).trans (map_zero _))
      (β.equivFun.surjective.comp (Submodule.mkQ_surjective _)) (fun k hk => by
        obtain ⟨_, _, _, j⟩ := (jm k (hT k hk)).1
        obtain ⟨A, o, -⟩ := (J _ (hT k hk) _ _ _ j).2
        refine ⟨_, ⟨k, hT k hk, A, o, rfl⟩, fun c => (o c).imp fun d e => ⟨e.1, ?_⟩⟩
        exact (congrArg β.equivFun e.2.symm).trans (LinearMap.toMatrix_mulVec_repr β β A _).symm) H)
  choose k hk A o e using m
  choose J' t δ j using fun i j => (jm _ (gi_comp (hk i) (hk j))).1
  refine ⟨k, of t, hk, fun i i' => ⟨_, _, j i i'⟩, fun z => d ?_⟩
  rw [← map_zero ev, ← z, RingHom.map_det]
  congr 1
  ext1 i i'
  obtain ⟨B, o', w, -⟩ := (J _ (gi_comp (hk i) (hk i')) _ _ _ (j i i')).2
  rw [of_apply, e, e, ← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace, gi_uniq (gi_mul (o i) (o i')) o', w]
  rfl
end ProPGrothendieck.VirtuallySolubleAction
