import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
variable {p : ℕ} [Fact p.Prime]
section
variable {X X' : ClosedCurveField p} {φ : X.Ω ≃ₐ[ℚ_[p]] X'.Ω} {σ : Qb p ≃ₐ[ℚ_[p]] Qb p} {V : X.ValuationRings} {V' : X'.ValuationRings}
theorem valuation_map_le_iff₂ (R : ∀ z, φ z ∈ V' ↔ z ∈ V) {f g : X.Ω} : V'.valuation (φ f) ≤ V'.valuation (φ g) ↔ V.valuation f ≤ V.valuation g := by
  simp only [ValuationSubring.valuation_le_iff, Subtype.exists, exists_prop, φ.surjective.exists (p := fun a => a ∈ V' ∧ _), R, ← map_mul, φ.injective.eq_iff]
theorem valuation_map_lt_iff₂ (R : ∀ z, φ z ∈ V' ↔ z ∈ V) {f g : X.Ω} : V'.valuation (φ f) < V'.valuation (φ g) ↔ V.valuation f < V.valuation g := by
  simp only [← not_le, valuation_map_le_iff₂ R]
theorem valuation_map_lt_one_iff₂ (R : ∀ z, φ z ∈ V' ↔ z ∈ V) {f : X.Ω} : V'.valuation (φ f) < 1 ↔ V.valuation f < 1 := by
  simpa using valuation_map_lt_iff₂ R (f := f) (g := 1)
theorem pl_iff_of_mem_iff (R : ∀ z, φ z ∈ V' ↔ z ∈ V) : IsPlaceTrivialOnConstants ℚ_[p] V' ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by
  have a (z) : IsAlgebraic ℚ_[p] (φ z) ↔ IsAlgebraic ℚ_[p] z := isAlgebraic_algHom_iff φ.toAlgHom φ.injective
  have b : V' = ⊤ ↔ V = ⊤ := by
    simp only [SetLike.ext_iff, ValuationSubring.mem_top, iff_true]
    rw [φ.surjective.forall]; simp only [R]
  unfold IsPlaceTrivialOnConstants
  rw [φ.surjective.forall]; simp only [R, a, Ne, b]
theorem ev_map_eq (c : ∀ a, φ (X.c a) = X'.c (σ a)) (R : ∀ z, φ z ∈ V' ↔ z ∈ V) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f : X.Ω} (m : f ∈ V) : X'.ev V' (φ f) = σ (X.ev V f) :=
  ev_eq_of_valuation_sub_c_lt_one ((pl_iff_of_mem_iff R).2 v) (by rw [← c, ← map_sub, valuation_map_lt_one_iff₂ R]; exact valuation_sub_placeValue_lt_one v m)
theorem mem_pp_map_iff (c : ∀ a, φ (X.c a) = X'.c (σ a)) (R : ∀ z, φ z ∈ V' ↔ z ∈ V) (t : X.Ω) (B : Set (Qb p)) : V' ∈ X'.PP (φ t) (σ '' B)ᶜ ↔ V ∈ X.PP t Bᶜ := by
  simp only [ClosedCurveField.PP, Set.mem_ofPred_eq, pl_iff_of_mem_iff R, R]
  exact and_congr_right fun v => and_congr_right fun m => by rw [ev_map_eq c R v m]; exact not_congr σ.injective.mem_set_image
theorem un_map_iff (R : ∀ z, φ z ∈ V' ↔ z ∈ V) {T T'} (h : ∀ z, φ z ∈ T' ↔ z ∈ T) {u : X.Ω} : IsUniformiserIn X' T' V' (φ u) ↔ IsUniformiserIn X T V u := by
  simp only [IsUniformiserIn, φ.surjective.forall (p := fun w => w ∈ T' → _), h, valuation_map_lt_one_iff₂ R, valuation_map_le_iff₂ R]
theorem map_smul_semilinear (c : ∀ a, φ (X.c a) = X'.c (σ a)) (a : Qb p) (z : X.Ω) : φ (a • z) = σ a • φ z := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]; exact congrArg (· * _) (c a)
theorem symm_apply_const (c : ∀ a, φ (X.c a) = X'.c (σ a)) (a : Qb p) : φ.symm (X'.c a) = X.c (σ.symm a) := by
  rw [φ.symm_apply_eq, c, σ.apply_symm_apply]
theorem exists_derivation_comm_map (c : ∀ a, φ (X.c a) = X'.c (σ a)) (D : Derivation (Qb p) X.Ω X.Ω) : ∃ D' : Derivation (Qb p) X'.Ω X'.Ω, ∀ z, D' (φ z) = φ (D z) :=
  ⟨Derivation.mk' ⟨⟨fun z => φ (D (φ.symm z)), fun a b => by simp⟩, fun a z => by simp [map_smul_semilinear (symm_apply_const c), map_smul_semilinear c]⟩ fun a b => by simp, fun z => by simp⟩
end
variable {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g h : ℕ} {S S' : NodalCurveWithGroup p Q g} {φ : S.X.Ω ≃ₐ[ℚ_[p]] S'.X.Ω} {σ : Qb p ≃ₐ[ℚ_[p]] Qb p}
theorem zr_map (c : ∀ a, φ (S.X.c a) = S'.X.c (σ a)) (ht : φ S.t = S'.t) {v v' V V'} (R : ∀ z, φ z ∈ V' ↔ z ∈ V) (m : ∀ z, φ z ∈ S'.M v' ↔ z ∈ S.M v) (k : S'.IsMarkedPlaceAtVertex v' V' ↔ S.IsMarkedPlaceAtVertex v V)
    {H} (z : DualisingSectionVanishesAt S H v V) : DualisingSectionVanishesAt S' (φ H) v' V' := by
  obtain ⟨a, u, D, b, d, e⟩ := z
  obtain ⟨D', hD⟩ := exists_derivation_comm_map c D
  refine ⟨(pl_iff_of_mem_iff R).2 a, φ u, D', by rw [← ht, hD, b, map_one], (un_map_iff R m).2 d, ?_⟩
  rw [hD]
  convert (valuation_map_lt_iff₂ R).2 e using 2
  rw [map_mul, apply_ite φ, map_one]; simp only [k]
theorem zr_map_iff (c : ∀ a, φ (S.X.c a) = S'.X.c (σ a)) (ht : φ S.t = S'.t) {v v' V V'} (R : ∀ z, φ z ∈ V' ↔ z ∈ V) (m : ∀ z, φ z ∈ S'.M v' ↔ z ∈ S.M v) (k : S'.IsMarkedPlaceAtVertex v' V' ↔ S.IsMarkedPlaceAtVertex v V)
    {H} : DualisingSectionVanishesAt S' (φ H) v' V' ↔ DualisingSectionVanishesAt S H v V :=
  ⟨fun z => by simpa using zr_map (φ := φ.symm) (symm_apply_const c) (by simp [← ht]) (V' := V) (v' := v) (fun z => by simp [← R]) (fun z => by simp [← m]) k.symm z, zr_map c ht R m k⟩
theorem eval_pair_map_comp {J : Type} (F : MvPolynomial (J ⊕ J) (Qb p)) (a b : J → Qb p) : NodalCurveReduction.e2 (map (σ : Qb p →+* Qb p) F) (σ ∘ a) (σ ∘ b) = σ (NodalCurveReduction.e2 F a b) := by
  unfold NodalCurveReduction.e2
  rw [← Sum.comp_elim]
  exact (MvPolynomial.map_eval (σ : Qb p →+* Qb p) _ F).symm
theorem cz_map₂ (c : ∀ a, φ (S.X.c a) = S'.X.c (σ a)) (ht : φ S.t = S'.t) (hB : S'.B = σ '' S.B) {r : Q →* G} (κ : MulAut Q) (κ' : MulAut G) (hr : ∀ q, r (κ q) = κ' (r q))
    (ν : Fin (S.r + 1) ≃ Fin (S'.r + 1)) (hL : ∀ H H', (∀ f v, H' (κ f) (ν v) = φ (H f v)) → (S'.IsLayerDualisingSection r.ker H' ↔ S.IsLayerDualisingSection r.ker H)) (m : ∀ v z, φ z ∈ S'.M (ν v) ↔ z ∈ S.M v)
    (hπ : ∀ v, ∀ γ ∈ S.X.PointwiseFixingSubgroup (S.M v), ∀ γ' : S'.X.Au, (∀ z, γ' (φ z) = φ (γ z)) → S'.π (ν v) γ' = κ (S.π v γ))
    (k : ∀ v V V', (∀ z, φ z ∈ V' ↔ z ∈ V) → (S'.IsMarkedPlaceAtVertex (ν v) V' ↔ S.IsMarkedPlaceAtVertex v V)) {ω : Fin h → Q → _ → _} {ω' : Fin h → Q → _ → _} (hω : ∀ i f v, ω' i (κ f) (ν v) = φ (ω i f v))
    {ρ ρ' : G →* Matrix (Fin h) (Fin h) (Qb p)} (hρ : ∀ q, ρ' (κ' q) = (ρ q).map σ) {F} (z : IsLayerChowData S r ω ρ F) : IsLayerChowData S' r ω' ρ' (map (σ : Qb p →+* Qb p) F) := by
  have sa : Function.Surjective fun a : Fin h → Qb p => σ ∘ a := σ.surjective.comp_left
  have su (a : Fin h → Qb p) (f v) : (∑ i, (σ ∘ a) i • ω' i) (κ f) (ν v) = φ ((∑ i, a i • ω i) f v) := by
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul_semilinear c, hω, Function.comp]
  have me (a : Fin h → Qb p) (f v) {W} (w : W ∈ S.X.PP S.t S.Bᶜ) : (∑ i, a i • ω i) f v ∈ W :=
    (((z.sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, rfl⟩)).1 f v).2.2.1 W w
  refine ⟨Fintype.linearIndependent_iff.2 fun a e i => ?_, fun H => ?_, fun q i f => ?_, ⟨?_, ?_, ?_⟩, fun a b => ?_, fun a f v W n u => ?_⟩
  · obtain ⟨a, rfl⟩ := sa a
    have := Fintype.linearIndependent_iff.1 z.li a (funext₂ fun f v => φ.injective (by rw [← su, e]; simp)) i
    simp [this]
  · rw [hL (fun f v => φ.symm (H (κ f) (ν v))) H (by simp), z.sp, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
    refine Iff.trans (exists_congr fun a => ?_) sa.exists.symm
    refine ⟨fun e => funext₂ fun f v => ?_, fun e => funext₂ fun f v => by rw [φ.eq_symm_apply, ← su, e]⟩
    obtain ⟨f, rfl⟩ := κ.surjective f
    obtain ⟨v, rfl⟩ := ν.surjective v
    rw [su, e, φ.apply_symm_apply]
  · obtain ⟨q, rfl⟩ := κ.surjective q
    obtain ⟨f, rfl⟩ := κ.surjective f
    funext v
    obtain ⟨v, rfl⟩ := ν.surjective v
    rw [← map_inv, ← map_mul, hω, z.ac, hr, hρ]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul_semilinear c, hω, Matrix.map_apply]
  · exact fun e => z.bi.1 (map_injective (σ : Qb p →+* Qb p) σ.injective (by simpa using e))
  · exact fun d e => z.bi.2.1 (fun e' => e (by rw [coeff_map, e', map_zero]))
  · rw [← map_rename, z.bi.2.2]
  · obtain ⟨a, rfl⟩ := sa a
    obtain ⟨b, rfl⟩ := sa b
    rw [eval_pair_map_comp, map_eq_zero, z.ze]
    refine Iff.trans (exists_congr fun f => ?_) κ.surjective.exists.symm
    rw [ν.surjective.exists]
    refine exists_congr fun v => ?_
    simp only [su]
    constructor
    · rintro ⟨W, x, y⟩
      have R (z) : φ z ∈ W.comap (φ.symm : S'.X.Ω →+* S.X.Ω) ↔ z ∈ W := by simp
      exact ⟨_, (zr_map_iff c ht R (m v) (k v _ _ R)).2 x, (zr_map_iff c ht R (m v) (k v _ _ R)).2 y⟩
    · rintro ⟨W, x, y⟩
      have R (z) : φ z ∈ W ↔ z ∈ W.comap (φ : S.X.Ω →+* S'.X.Ω) := Iff.rfl
      exact ⟨_, (zr_map_iff c ht R (m v) (k v _ _ R)).1 x, (zr_map_iff c ht R (m v) (k v _ _ R)).1 y⟩
  · obtain ⟨a, rfl⟩ := sa a
    obtain ⟨f, rfl⟩ := κ.surjective.comp_left f
    obtain ⟨v, rfl⟩ := ν.surjective.comp_left v
    have R (l z) : φ z ∈ W l ↔ z ∈ (W l).comap (φ : S.X.Ω →+* S'.X.Ω) := Iff.rfl
    have P (l) := (mem_pp_map_iff c (R l) S.t S.B).1 (by rw [ht, ← hB]; exact (u l).1)
    have E (a : Fin h → Qb p) (l) : S'.X.ev (W l) ((∑ i, (σ ∘ a) i • ω' i) (κ (f l)) (ν (v l))) =
        σ (S.X.ev ((W l).comap (φ : S.X.Ω →+* S'.X.Ω)) ((∑ i, a i • ω i) (f l) (v l))) := by
      rw [su]; exact ev_map_eq c (R l) (P l).1 (me a _ _ (P l))
    obtain ⟨d, hd⟩ := z.pr a f v (fun l => (W l).comap (φ : S.X.Ω →+* S'.X.Ω)) (fun f v e => n (κ f) (ν v) ((su a f v).trans (by rw [e, map_zero])))
      fun l => ⟨P l, σ.injective (by rw [← E, map_zero]; exact (u l).2.1), fun j e s hs x y => by
        have q (z) : (φ.symm.trans (s.trans φ)) (φ z) = φ (s z) := by simp
        refine (u l).2.2 j (congrArg ν e) (φ.symm.trans (s.trans φ)) (mem_Fx_iff_forall_apply_eq.2 fun w hw => ?_) ?_ (smul_valuationSubring_eq_iff₂.2 fun w => ?_)
        · obtain ⟨w, rfl⟩ := φ.surjective w
          rw [q, mem_Fx_iff_forall_apply_eq.1 hs w ((m _ _).1 hw)]
        · show r (κ (f j)) = r (κ (f l) * S'.π (ν (v l)) _)
          rw [hπ _ s hs _ q, ← map_mul, hr, hr, x]
        · obtain ⟨w, rfl⟩ := φ.surjective w
          rw [q, R, R, smul_valuationSubring_eq_iff₂.1 y]⟩
    refine ⟨σ d, fun b => ?_⟩
    obtain ⟨b, rfl⟩ := sa b
    rw [eval_pair_map_comp, hd, map_mul, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => (E b l).symm)
end ProPGrothendieck.SurfaceActionLimitTower.J
