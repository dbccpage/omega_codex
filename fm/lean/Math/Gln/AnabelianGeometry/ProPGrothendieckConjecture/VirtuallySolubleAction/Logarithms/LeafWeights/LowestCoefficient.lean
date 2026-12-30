import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.CompatiblePairs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {C K B B' : Type} [Field C] [Group K] [Ring B] [Algebra C B] [Ring B'] [Algebra C B']
theorem commutator_normalizes_groupSpan {σ : K →* B} {E F : B} (h : ∀ k, E * σ k - σ k * E ∈ groupSpanSubalgebra C σ ∧ F * σ k - σ k * F ∈ groupSpanSubalgebra C σ) (k) : (E * F - F * E) * σ k - σ k * (E * F - F * E) ∈ groupSpanSubalgebra C σ := by
  have ad : ∀ T, (∀ k, T * σ k - σ k * T ∈ groupSpanSubalgebra C σ) → ∀ a ∈ groupSpanSubalgebra C σ, T * a - a * T ∈ groupSpanSubalgebra C σ := fun T t a m => mem_submodule_of_mem_groupSpanSubalgebra (D := (groupSpanSubalgebra C σ).toSubmodule.comap (LinearMap.mulLeft C T - LinearMap.mulRight C T)) t m
  convert sub_mem (ad E (h · |>.1) _ (h k).2) (ad F (h · |>.2) _ (h k).1) using 1; noncomm_ring
theorem commutator_sub_two_smul_pair_mem {P : Subalgebra C (B × B')} {T H : B} {T' H' : B'} {t : C} (a : (T, T') ∈ P) (b : (H, H' - t • 1) ∈ P) : (H * T - T * H - 2 • T, H' * T' - T' * H' - 2 • T') ∈ P := by
  convert sub_mem (sub_mem (mul_mem b a) (mul_mem a b)) (nsmul_mem a 2) using 1
  simp [sub_mul, mul_sub]
end
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] {g : ℕ} (y : Fin g ⊕ Fin g → V) (Ψ : V →* R)
def cocycleValuesOnGenerators : ContinuousTwistedCocycles Ψ →ₗ[R] Fin g ⊕ Fin g → R := LinearMap.funLeft R R y ∘ₗ (ContinuousTwistedCocycles Ψ).subtype
def lfF : Prop := Function.Injective (cocycleValuesOnGenerators y Ψ) ∧ ∀ w, lfM (Ψ ∘ y - 1) w = 0 ↔ ∃ c, cocycleValuesOnGenerators y Ψ c = w
variable {y Ψ} [IsTopologicalRing R] [IsDomain R] (F : lfF y Ψ) (cΨ : Continuous Ψ) {r : ℕ} {i} {ε : Fin r → Fin g ⊕ Fin g} (he : enumeratesComplementOfPair i ε) {κ u : R} {ξ} (κ0 : κ ≠ 0) (hξ : Ψ ∘ y - 1 = κ • ξ) (hu : u * lfM ξ (Pi.single i 1) = 1)
include F κ0 hξ
omit [IsTopologicalRing R] in
theorem intersectionForm_eq_zero_iff_cocycleValues (w) : lfM ξ w = 0 ↔ ∃ c, cocycleValuesOnGenerators y Ψ c = w := by rw [← F.2, hξ]; simp [κ0]
include cΨ he hu
theorem quotientCoordinates_cocycleValues_eq_zero_iff (c : ContinuousTwistedCocycles Ψ) : lfP i ε u ξ (cocycleValuesOnGenerators y Ψ c) = 0 ↔ ∀ a b, c.1 (a * b) = c.1 (b * a) := by
  have q := (continuous_and_cocycle_of_mem_Zc₂ c.2).2
  refine ⟨fun o a b => mul_left_cancel₀ κ0 ?_, fun o => funext fun l => ?_⟩
  · obtain ⟨t, e⟩ : ∃ t : R, cocycleValuesOnGenerators y Ψ c = t • ξ := ⟨_, eq_smul_of_quotientCoordinates_eq_zero he hu ((intersectionForm_eq_zero_iff_cocycleValues F κ0 hξ _).2 ⟨c, rfl⟩) o⟩
    have : κ • c = t • ⟨fun u => Ψ u - 1, Submodule.subset_span ⟨cΨ.sub continuous_const, fun u v => by simp; ring⟩⟩ := F.1 (by rw [map_smul, map_smul, e, smul_comm, ← hξ]; rfl)
    have := congrFun (congrArg Subtype.val this)
    exact (this _).trans (.trans (by simp [mul_comm]) (this _).symm)
  · obtain ⟨s, -, e⟩ := exists_sign_intersectionForm_single i
    have a := o (y (ε l)) (y i.swap)
    have b : ∀ j, Ψ (y j) = κ * ξ j + 1 := fun j => eq_add_of_sub_eq (congrFun hξ j)
    rw [q, q, b, b] at a
    rw [e] at hu
    rw [quotientCoordinates_apply, e]
    refine mul_left_cancel₀ κ0 ?_
    change κ * (c.1 (y _) - s * c.1 (y _) * _) = κ * 0
    linear_combination (-κ * c.1 (y (ε l))) * hu - s * u * a
end
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (K : Subgroup (MulAut Q)) (e f : MulAut Q →₀ ℂ_[p])
def lfW : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (ρ : K →* End ℂ_[p] W) (E F : End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ (∀ k φ, (ρ k φ).1 = φ.1 ∘ ⇑k.1⁻¹) ∧
  (∀ φ, (E φ).1 = lw e φ.1 ∧ (F φ).1 = lw f φ.1) ∧ (∀ k, E * ρ k - ρ k * E ∈ groupSpanSubalgebra ℂ_[p] ρ ∧ F * ρ k - ρ k * F ∈ groupSpanSubalgebra ℂ_[p] ρ) ∧ (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ groupSpanSubalgebra ℂ_[p] ρ
variable {K e f} [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) {ψ : U →* ℂ_[p]} (z : ψ ∈ FiniteOrderCharacters₂ p U)
  {Ψ : U →* ℂ_[p]⟦X⟧} {x : Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (h : ∀ t, Ψ t = ψ t • rescale (x t) (exp ℂ_[p])) {g : ℕ} {y : Fin g ⊕ Fin g → U}
  (F : lfF y Ψ) (cΨ : Continuous Ψ) {r : ℕ} {i} {ε : Fin r → Fin g ⊕ Fin g} (he : enumeratesComplementOfPair i ε) {κ u : ℂ_[p]⟦X⟧} {ξ} (κ0 : κ ≠ 0) (hξ : Ψ ∘ y - 1 = κ • ξ) (hu : u * lfM ξ (Pi.single i 1) = 1)
include F κ0 hξ he hu
def lfT (π : ContinuousTwistedCocycles Ψ → Fin r → ℂ_[p]⟦X⟧) (T : (Q → ℂ_[p]) → Q → ℂ_[p]) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) : Prop := ∀ c, ∃ c' : ContinuousTwistedCocycles Ψ, lec c'.1 0 = T (lec c.1 0) ∧ constantCoeff ∘ π c' = M.map constantCoeff *ᵥ (constantCoeff ∘ π c)
include o cr z hx h cΨ
set_option maxHeartbeats 600000 in
theorem leafWeight_o (b : lfB e f) (w : lfW K e f) (ge : ∀ k ∈ e.support, leG p k) {j : ℕ} (hj : br (lw e) (lw f) x = j • x) (ex : lw e x = 0) (kp : PreservesCharacter K ψ) (kc : ∀ k ∈ K, Continuous k) (kx : ∀ k ∈ K, ∀ y : U, x (k y) = x y)
    (π) (hπ : π = lfP i ε u ξ ∘ₗ cocycleValuesOnGenerators y Ψ) : ∃ (ρ : K →* Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (E H : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), (∀ k c (y' : _ → U), (∀ a, (y' a : Q) = k.1⁻¹ (y a)) → lfP i ε u ξ (c.1 ∘ y') = ρ k *ᵥ π c) ∧
      (∀ c, lfP i ε u ξ (fun a => leL e c.1 (y a)) = E *ᵥ π c) ∧ (∀ k : K, lfT π (· ∘ ⇑k.1⁻¹) (ρ k)) ∧ lfT π (lw e) E ∧ lfT π (br (lw e) (lw f)) H ∧
      (∀ k, E * ρ k - ρ k * E ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) ∧ (∀ k, lfD j H (ρ k) ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) ∧ lfD j H E ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ) := by
  have h0 := le_c0 h
  have n : ∀ c, π c = 0 ↔ ∀ a b, c.1 (a * b) = c.1 (b * a) := fun c => by rw [hπ]; exact quotientCoordinates_cocycleValues_eq_zero_iff F cΨ he κ0 hξ hu c
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ContinuousTwistedCocycles Ψ, ∀ l, π (s l) = Pi.single l 1 := by
    choose s hs using fun l => (intersectionForm_eq_zero_iff_cocycleValues F κ0 hξ (u • lfK i ε ξ l)).1 (by simp [intersectionForm_section_eq_zero])
    exact ⟨s, fun l => by rw [hπ, LinearMap.comp_apply, hs, map_smul, quotientCoordinates_section u ξ he, smul_smul, hu, one_smul]⟩
  have mt : ∀ (T : End ℂ_[p] (ContinuousTwistedCocycles Ψ)) (μ : ℂ_[p]⟦X⟧), (∀ (a : ℂ_[p]⟦X⟧) c, T (a • c) = a • T c - (μ * CompatibilityTheory.PowerSeries.derivative (R := _) a) • c) → (∀ c, π c = 0 → π (T c) = 0) → ∃ M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧, ∀ c, π (T c) = M *ᵥ π c - μ • fun l => CompatibilityTheory.PowerSeries.derivative (R := _) (π c l) := fun T μ a b =>
    ⟨of fun l m => π (T (s m)) l, fun c => by
      have := b (c - ∑ m, π c m • s m) (by ext1 l; simp [hs, Pi.single_apply])
      rw [map_sub, map_sub, sub_eq_zero] at this
      ext1 l; simp [this, a, hs, Pi.single_apply, mulVec, dotProduct, mul_comm]⟩
  have uq : ∀ M M' : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧, (∀ l, M *ᵥ π (s l) = M' *ᵥ π (s l)) → M = M' := fun M M' a => Matrix.ext fun l m => by simpa [hs] using congrFun (a m) l
  obtain ⟨H, H1, H2, H3⟩ := exists_euler_corrected_bracket_on_cocycles o cr z hx h b hj
  obtain ⟨ρ, r1, r2, r3⟩ := exists_cocycle_action_preserving_classFunction h kp kc kx
  obtain ⟨E, E1⟩ := le_op o cr z ge hx h ex
  have E2 : ∀ c (t : U), (E c).1 t = leL e c.1 t := fun c t => PowerSeries.ext fun d => (lex_in _ t).symm.trans ((congrFun (E1 c d) t).trans (by simp [leL]))
  obtain ⟨H', H4⟩ := mt H _ H2 fun c a => (n _).2 (H3 c ((n _).1 a))
  obtain ⟨E', E4⟩ := mt (E.restrictScalars _) 0 (by simp) fun c a => (n _).2 fun u v => (E2 _ _).trans (.trans (PowerSeries.ext fun d => by
    simpa [leL] using (logAction_classFunction_and_coboundary_eq_zero o cr z ge (cocycle_coeff_polynomial o cr z h0 c.2 d)).1 (fun u v => by simp only [← Subgroup.coe_mul, lec, lex_in, (n _).1 a u]) u v) (E2 _ _).symm)
  choose ρ' r4 using fun k => mt ((ρ k).restrictScalars _) 0 (by simp) fun c a => (n _).2 (r3 k c ((n _).1 a))
  simp only [zero_smul, sub_zero, LinearMap.restrictScalars_apply] at E4 r4
  have cc : ∀ (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) v, constantCoeff ∘ (M *ᵥ v) = M.map constantCoeff *ᵥ (constantCoeff ∘ v) := fun M v => funext (RingHom.map_mulVec _ M v)
  have ap : ∀ (T : End ℂ_[p] (ContinuousTwistedCocycles Ψ)) (M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧), (∀ c, π (T c) = M *ᵥ π c) → (∀ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (σ : K →* End ℂ_[p] W) (A B : End ℂ_[p] W), (∀ k, A * σ k - σ k * A ∈ groupSpanSubalgebra ℂ_[p] σ ∧ B * σ k - σ k * B ∈ groupSpanSubalgebra ℂ_[p] σ) →
      B * A - A * B - 2 • A ∈ groupSpanSubalgebra ℂ_[p] σ → ∃ T' ∈ groupSpanSubalgebra ℂ_[p] σ, ∀ (P : Subalgebra ℂ_[p] _) (t : ℂ_[p]), (∀ k, ((ρ k).restrictScalars _, σ k) ∈ P) → (E.restrictScalars _, A) ∈ P → (H, B - t • 1) ∈ P → (T, T') ∈ P) → M ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ') := fun T M t a =>
    krull_mem_of_forall_eq_add_X_pow_smul _ _ fun N => by
      obtain ⟨W, σ, A, B, w1, w2, w3, w4, w5⟩ := w ((Finset.univ ×ˢ Finset.range N).image fun a => lec (s a.1).1 a.2) fun φ m => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
        exact cocycle_coeff_polynomial o cr z h0 (s _).2 _
      obtain ⟨T', m, a⟩ := a W σ A (A * B - B * A) (fun k => ⟨(w4 k).1, commutator_normalizes_groupSpan w4 k⟩) w5
      obtain ⟨α, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
      have : ∀ l (t : U), X ^ N ∣ (T (s l) - ∑ k ∈ α.support, C (α k) • ρ k (s l)).1 t := fun l t => X_pow_dvd_iff.2 fun d n => by
        have p1 : ∀ k, ((ρ k).restrictScalars _, σ k) ∈ lfR (cocycleCoeffLinearMap Ψ d) W.subtype := fun k c φ q => (r2 k c d).trans ((congrArg (· ∘ _) q).trans (w2 k φ).symm)
        have := sub_mem (a (lfR (cocycleCoeffLinearMap Ψ d) W.subtype) (j * d) p1 (fun c φ q => (E1 c d).trans ((congrArg _ q).trans (w3 φ).1.symm)) fun c φ q => (H1 c d).trans (by
          rw [← cocycleCoeffLinearMap_apply, q, br, Submodule.subtype_apply, ← (w3 _).1, ← (w3 _).2, ← (w3 _).1, ← (w3 _).2]; rfl)) (sum_mem fun k (_ : k ∈ α.support) => Subalgebra.smul_mem _ (p1 k) (α k))
          (s l) ⟨_, w1 _ (Finset.mem_image.2 ⟨(l, d), by simpa, rfl⟩)⟩ rfl
        rw [Prod.snd_sub, Prod.snd_sum, Finsupp.sum, Prod.fst_sub, Prod.fst_sum] at this
        simp only [Prod.smul_mk, sub_self, LinearMap.zero_apply, map_zero, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply, ← algebraMap_smul ℂ_[p]⟦X⟧ (α _) (ρ _ _)] at this
        exact (lex_in _ t).symm.trans (congrFun this t)
      choose q hq using this
      refine ⟨∑ k ∈ α.support, C (α k) • ρ' k, sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), of fun l m => lfP i ε u ξ (q m ∘ y) l, uq _ _ fun l => ?_⟩
      have : π (T (s l) - ∑ k ∈ α.support, C (α k) • ρ k (s l)) = (X : ℂ_[p]⟦X⟧) ^ N • lfP i ε u ξ (q l ∘ y) := by
        rw [← map_smul, hπ]; exact congrArg (lfP i ε u ξ) (funext fun a => hq l (y a))
      rw [map_sub, map_sum, t, sub_eq_iff_eq_add'] at this
      rw [this, add_mulVec, sum_mulVec, smul_mulVec]
      simp only [map_smul, r4, smul_mulVec, hs]
      congr 2; ext1; simp
  let D : End ℂ_[p] (Fin r → ℂ_[p]⟦X⟧) := H'.mulVecLin.restrictScalars _ - ((j : ℂ_[p]⟦X⟧) * X) • (CompatibilityTheory.PowerSeries.derivative _).toLinearMap.compLeft _
  have ad : ∀ (T : End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ)) M, (∀ c, π (T c) = M *ᵥ π c) → ∀ c, π ((H * T.restrictScalars ℂ_[p] - T.restrictScalars ℂ_[p] * H - 2 • T.restrictScalars ℂ_[p]) c) = lfD j H' M *ᵥ π c := fun T M t c => by
    refine .trans ?_ (LinearMap.congr_fun (seriesMatrix_differentialOperator_aux (h := D) (fun _ _ => rfl) M) (π c))
    simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply, map_sub, map_nsmul, t, show ∀ c, π (H c) = D (π c) from H4, mulVecLin_apply]
  refine ⟨⟨⟨ρ', uq _ _ fun l => by rw [← r4, map_one, one_mulVec]; rfl⟩, fun k k' => uq _ _ fun l => by rw [← mulVec_mulVec, ← r4, ← r4, ← r4, map_mul]; rfl⟩, E', H', fun k c y' q => .trans ?_ (r4 k c), fun c => .trans ?_ (E4 c),
    fun k c => ⟨_, r2 k c 0, r4 k c ▸ cc _ _⟩, fun c => ⟨_, E1 c 0, E4 c ▸ cc _ _⟩, fun c => ⟨_, by simpa using H1 c 0, by rw [← cc, H4]; ext1; simp⟩,
    fun k => ap (E.restrictScalars _ * (ρ k).restrictScalars _ - (ρ k).restrictScalars _ * E.restrictScalars _) _ (fun c => ?_) fun W σ A B a _ => ⟨_, (a k).1, fun P t a b _ => sub_mem (mul_mem b (a k)) (mul_mem (a k) b)⟩,
    fun k => ap _ _ (ad _ _ (r4 k)) fun W σ A B a _ => ⟨_, sub_mem (a k).2 (nsmul_mem (apply_mem_groupSpanSubalgebra _ σ k) 2), fun P t a _ b => commutator_sub_two_smul_pair_mem (a k) b⟩, ap _ _ (ad _ _ E4) fun W σ A B _ a => ⟨_, a, fun P t _ a b => commutator_sub_two_smul_pair_mem a b⟩⟩
  · rw [hπ]; exact congrArg _ (funext fun a => (r1 k c _ _ (q a)).symm)
  · rw [hπ]; exact congrArg _ (funext fun a => (E2 c _).symm)
  · simp [sub_mulVec, ← mulVec_mulVec, E4, r4]
end ProPGrothendieck.VirtuallySolubleAction
