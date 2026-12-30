import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Steps.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.LeadingTermDual

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.B (dualNumberMapAlgHom fst_dualNumberMapAlgHom snd_dualNumberMapAlgHom matrixOfDualParts map_freeAlgebra_lift_matrix constantCoeffAlgHom powerSeriesVariable commutant_scalar_of_constantCoeff matrixOfDualParts_one_add_smul freeAlgebra_span_pow_induction)
open ProPGrothendieck.SurfaceGroupOuterActions.A (dualMatrixFst dualMatrixSnd dualMatrixSnd_mul dualMatrixSnd_one dualMatrix_ext dualMatrixFst_du dualMatrixSnd_du r1_cl)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem Xc_of_specialisation_mem_span (xc : ExactnessIsOpenCondition) {A C b S T : Type} [CommRing A] [IsDomain A] [Field C] [Fintype b] (φ : A →+* C) (o : Function.Surjective φ) {U : S → b → A} {F : T → b → A} (e : ∀ s t, F t ⬝ᵥ U s = 0)
    (h : ∀ x, (∀ t a (G : (b → C) → C), a ≠ 0 → (∀ u, ∃ g, F t ⬝ᵥ u = a * g ∧ φ g = G (φ ∘ u)) → G x = 0) → x ∈ Submodule.span C {r | ∃ v s, ∃ a : A, a ≠ 0 ∧ U s = a • v ∧ φ ∘ v = r}) : IsExactOverFractionField U F := by
  intro x hx
  obtain ⟨s, s0, m⟩ := (xc A b {v // ∃ s, ∃ a : A, a ≠ 0 ∧ U s = a • v} {v // ∃ s, ∃ a : A, a ≠ 0 ∧ F s = a • v} Subtype.val Subtype.val (fun ⟨u, s, a, a0, k⟩ ⟨v, t, c, c0, l⟩ => by
    simpa [k, l, a0, c0] using e s t)).1 C φ (fun x hx => ⟨1, one_ne_zero, by
      rw [one_smul]
      refine Submodule.span_mono (by rintro r ⟨v, s, a, a0, k, l⟩; exact ⟨⟨v, s, a, a0, k⟩, l⟩) (h x fun t a G a0 k => ?_)
      choose g k l using k
      obtain ⟨u, rfl⟩ := o.comp_left x
      have j : F t = a • fun j => g (Pi.single j 1) := funext fun j => by simpa using k (Pi.single j 1)
      rw [← l, ← hx ⟨_, t, a, a0, j⟩, ← RingHom.map_dotProduct, mul_left_cancel₀ a0 (show a * g u = a * _ from (k u).symm.trans (j ▸ smul_dotProduct ..))]⟩) x fun ⟨v, t, c, c0, l⟩ => by simpa [l, c0] using hx t
  have : ∃ a : A, a ≠ 0 ∧ a • s • x ∈ Submodule.span A (Set.range U) := by
    generalize s • x = z at m
    induction m using Submodule.span_induction with
    | mem _ k => obtain ⟨⟨v, t, a, a0, k⟩, rfl⟩ := k; exact ⟨a, a0, Submodule.subset_span ⟨t, k⟩⟩
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | add u v _ _ k l =>
      obtain ⟨a, a0, k⟩ := k; obtain ⟨c, c0, l⟩ := l
      exact ⟨a * c, mul_ne_zero a0 c0, by rw [smul_add]; exact add_mem (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ k) (by rw [mul_smul]; exact Submodule.smul_mem _ _ l)⟩
    | smul c u _ k => obtain ⟨a, a0, k⟩ := k; exact ⟨a, a0, smul_comm a c u ▸ Submodule.smul_mem _ _ k⟩
  obtain ⟨a, a0, k⟩ := this
  exact ⟨a * s, mul_ne_zero a0 s0, mul_smul a s x ▸ k⟩
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : ℕ}
theorem mem_of_sum_lie_eq_zero_of_mem_span (cy : RegularMatrixCommutant) {C : Type} [Field C] {Y : Fin k → Matrix n n C} (r : HasIndependentPowers (∑ c, Y c)) {W : Submodule C (Fin k → Matrix n n C)} (a : ∀ η, (∀ c, ⁅η c, Y c⁆ = 0) → η ∈ W)
    (b : ∀ m : ℕ, (fun _ => (∑ c, Y c) ^ m) ∈ W) {P : _ → Prop} (d : ∀ η, P η → η ∈ W ∧ ∑ c, ⁅η c, Y c⁆ = 0) {ζ} (z : ∑ c, ⁅ζ c, Y c⁆ = 0)
    (h : ζ ∈ Submodule.span C {η | (∃ Z, ∀ c, ⁅η c - Z, Y c⁆ = 0) ∨ P η}) : ζ ∈ W := by
  let L : (Fin k → Matrix n n C) →ₗ[C] Matrix n n C := ⟨⟨fun η => ∑ c, ⁅η c, Y c⁆, fun _ _ => by simp [Finset.sum_add_distrib]⟩, fun _ _ => by simp [Finset.smul_sum]⟩
  let K : Matrix n n C →ₗ[C] Fin k → Matrix n n C := .pi fun _ => .id
  obtain ⟨η, ⟨u, v⟩, _, ⟨Z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := W ⊓ L.ker ⊔ K.range)).2 (by
    rintro η (⟨Z, e⟩ | e)
    · exact Submodule.mem_sup.2 ⟨η - K Z, ⟨a _ e, show ∑ c, ⁅η c - Z, Y c⁆ = 0 by simp only [e, Finset.sum_const_zero]⟩, _, ⟨Z, rfl⟩, sub_add_cancel _ _⟩
    · exact Submodule.mem_sup_left (d η e)) h)
  obtain ⟨s, s0, e⟩ := ((cy C n _).1 r).1 Z (sub_eq_zero.1 ((lie_sum Finset.univ Y Z).trans (show L (K Z) = 0 by simpa [show L η = 0 from v] using show L (η + K Z) = 0 from z)))
  refine add_mem u ((W.smul_mem_iff s0).1 (map_smul K s Z ▸ (Submodule.span_le (p := W.comap K)).2 ?_ e))
  rintro _ ⟨m, rfl⟩; exact b m
theorem exists_cz_eq_mul_and_map_eq_neg_sum_trace (ck : CornerAlgebra) {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) {τ : A} (t : ψ τ = 0) (s s' : A) {r x x' : Fin k ⊕ Fin k → Matrix n n A} {y U U' : Fin k → Matrix n n A} (u : ∀ i, IsUnit (r i))
    (h : ∀ c, r (.inr c) = 1 ∧ x (.inl c) = ⁅x (.inr c), r (.inl c)⁆ ∧ x' (.inl c) = ⁅x' (.inr c), r (.inl c)⁆) (e : ∀ c, r (.inl c) = 1 + τ • y c ∧ x (.inr c) = s • U c ∧ x' (.inr c) = s' • U' c) :
    ∃ g, cz r x x' = s * s' * τ * g ∧ ψ g = -∑ c, ((y c).map ψ * ⁅(U c).map ψ, (U' c).map ψ⁆).trace := by
  have a : ∀ (s : A) (V : Matrix n n A) c, ⁅s • V, r (.inl c)⁆ = (s * τ) • ⁅V, y c⁆ := fun s V c => by simp [e, Ring.lie_def, mul_add, add_mul, smul_sub, mul_smul, smul_comm τ s]
  refine ⟨∑ c, (⁅U c, y c⁆ * U' c * Ring.inverse (r (.inl c))).trace + τ * cz r (Sum.elim (fun c => ⁅U c, y c⁆) 0) (Sum.elim (fun c => ⁅U' c, y c⁆) 0), ?_, ?_⟩
  · rw [(ck A n k r x x' u).2.2.2.2.2 h, show Sum.elim (x ∘ .inl) 0 = (s * τ) • Sum.elim (fun c => ⁅U c, y c⁆) 0 from funext fun i => by cases i <;> simp [h, (e _).2, ← a],
      show Sum.elim (x' ∘ .inl) 0 = (s' * τ) • Sum.elim (fun c => ⁅U' c, y c⁆) 0 from funext fun i => by cases i <;> simp [h, (e _).2, ← a], (ck A n k r _ 0 u).1.map_smul, (ck A n k r 0 _ u).2.1.map_smul]
    simp only [h, (e _).2, a, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, ← Finset.mul_sum]; ring
  · rw [map_add, map_mul, t, zero_mul, add_zero, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := congrArg ψ.mapMatrix (Ring.mul_inverse_cancel _ (u (.inl c)))
    rw [map_mul, map_one, show ψ.mapMatrix (r (.inl c)) = 1 by rw [(e c).1, map_add, map_one, add_eq_left]; ext; simp [t], one_mul] at this
    rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply]
    simp only [Ring.lie_def, map_mul, map_sub, this, mul_one, RingHom.mapMatrix_apply, sub_mul, mul_sub, trace_sub, neg_sub, mul_assoc, trace_mul_comm ((U c).map ψ)]
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type}
omit [DecidableEq n] in
theorem leibniz_of_derivation_mul {T : X.F → X.F} (o : EvOp T) {ρ D : X.Q → Matrix n n (PS p σ)} (a : ρ ∈ evM X σ n (evS X)) (m : D ∈ evM X σ n (evS X)) (h : ∀ s t, D (s * t) = D s * ρ t + ρ s * D t) (s t) :
    cw T D (s * t) = cw T D s * ρ t + cw T ρ s * D t + (D s * cw T ρ t + ρ s * cw T D t) := by
  have e (A B A' B' : Matrix n n (PS p σ)) (k l I) : (A * B + A' * B') k l I = ∑ j : (n ⊕ n) × Finset.HasAntidiagonal.antidiagonal I, Sum.elim (A k) (A' k) j.1 j.2.1.1 * Sum.elim (B · l) (B' · l) j.1 j.2.1.2 := by
    rw [← kf_co, Fintype.sum_sum_type]; rfl
  refine Matrix.ext fun k l => funext fun I => .trans ?_ (congrArg₂ (· + ·) (e ..) (e ..)).symm
  refine (o.co (κ := (n ⊕ n) × Finset.HasAntidiagonal.antidiagonal I) (u := fun j q => Sum.elim (D q k) (ρ q k) j.1 j.2.1.1) (v := fun j q => Sum.elim (ρ q · l) (D q · l) j.1 j.2.1.2)
    (by rintro ⟨j | j, J⟩; exacts [⟨m .., a ..⟩, ⟨a .., m ..⟩]) (m k l I) (fun x y => by simp only [h]; exact e ..) s t).trans ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (by rintro ⟨j | j, J⟩ _ <;> rfl)
theorem additive_loop_none_eq_neg_sum (M : MarkedLineFrame X) {G : Type} [AddCommGroup G] {h : X.Q → G} (a : ∀ s t, h (s * t) = h s + h t) : h (M.x none) = -∑ c, h (M.z (.inl c)) := by
  let τ : X.Q →* Multiplicative G := MonoidHom.mk' (fun q => .ofAdd (h q)) fun s t => congrArg _ (a s t)
  show (τ _).toAdd = -∑ c, (τ _).toAdd
  simp [loop_none_eq_prod_inv, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
end
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X) {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
theorem freeAlgebra_lift_word_eq_smul (sz : SZ1) (sh : SymbolsHomogeneousScalarInvariant) {i} (v : FreeMagma {c // c ≠ M.o}) (l : i + 1 < v.length) : ∃ (a : ℂ_[p]) (m : ℕ) (w : WordCombination X) (δ : _), a ≠ 0 ∧ i < m ∧ HasOrderWithLeadingTerm w m δ ∧ IsHomogeneousLeadingTerm₂ m δ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ_[p] R] [Algebra ℂ_[p] R] [IsScalarTower ℚ_[p] ℂ_[p] R] (g : X.I → R) c,
      FreeAlgebra.lift ℚ_[p] g (δ (M.e (.inr c))) = a • FreeAlgebra.lift ℂ_[p] (fun d => g (M.e (.inl d))) (sz1 M.o v c) := by
  obtain _ | ⟨u, u'⟩ := v
  · simp [FreeMagma.length] at l
  obtain ⟨a, w, δ, a0, s, e⟩ := (sz p X M).2 u u'
  refine ⟨algebraMap _ _ a, _, w, δ, by simpa using a0, Nat.lt_sub_of_add_lt l, s, ⟨⟨w, s⟩, M.e.surjective.forall.2 ?_⟩, fun R _ _ _ _ g c => ?_⟩
  · rintro (c | c)
    · exact (e c).1 ▸ zero_mem _
    rw [(e c).2, Nat.sub_add_cancel (Nat.le_of_lt (lt_of_le_of_lt (Nat.le_add_left 1 i) l))]
    exact Submodule.smul_mem _ _ (freeAlgebra_span_pow_induction (P := fun m x => FreeAlgebra.lift ℚ_[p] (fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d))) x ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ m)
      (by rw [map_one, pow_zero]; exact Submodule.one_le.1 le_rfl) (by simp) (fun _ _ _ a b => by rw [map_add]; exact add_mem a b) (fun _ _ _ a => by rw [map_smul]; exact Submodule.smul_mem _ _ a)
      (fun _ _ _ a => by rw [map_mul, pow_succ', FreeAlgebra.lift_ι_apply]; exact Submodule.mul_mem_mul (Submodule.subset_span ⟨_, rfl⟩) a) (sh _ _ _ _ c).1)
  · rw [(e c).2, map_smul, algebraMap_smul, ← (sh ℚ_[p] _ _ _ c).2 ℂ_[p], ← AlgHom.comp_apply]
    congr 2; ext; simp
variable {α : X.Q →* Matrix n n (PS p Unit)} (f : IsIntegralFamily₂ α) {y : X.Q → Matrix n n (PS p Unit)} (hy : ∀ q, α q = 1 + powerSeriesVariable p • y q) (h : ∀ c, α (M.z (.inr c)) = 1) (rp : FamiliesFromGenerators₂) (bm : FunctionsLinearOnLine) {ζ D} (d : M.MovesFramesBy α ζ D)
include f hy h rp bm d
omit h in
theorem exists_derivation_eq_param_smul : ∃ E, IsFamilyDerivation α E ∧ IsFamilyDerivation α (powerSeriesVariable p • E) ∧ E ∘ M.z = Sum.elim (fun c => ⁅ζ c, y (M.z (.inl c))⁆) 0 ∧ D (M.x none) = powerSeriesVariable p • E (M.x none) ∧ ∀ w w', M.dF α w w' D = M.dF α w w' (powerSeriesVariable p • E) := by
  obtain ⟨E, ⟨a, b⟩, -⟩ := (rp.2 p X Unit n α f).2.2.2.2.1 (Sum.elim (fun c => ⁅ζ c, y (M.z (.inl c))⁆) 0 ∘ M.e.symm)
  have b' : E ∘ M.z = Sum.elim (fun c => ⁅ζ c, y (M.z (.inl c))⁆) 0 := by rw [← Function.comp_assoc, b, Function.comp_assoc, M.e.symm_comp_self]; rfl
  have c := zero_add (powerSeriesVariable p • E) ▸ ((bm p X Unit n α f M 0 0 0 ⟨fun _ _ _ => continuous_const, by simp⟩).2 E (powerSeriesVariable p) a).1
  have e := fun w w' => (bm p X Unit n α f M w w' D d.1).2 _ (-1) c
  have u := (e 0 0).1
  have g := mem_closed_submonoid_of_generators₂ M.B.pro M.B.fr ⟨⟨{q | (D + (-1 : PS p Unit) • powerSeriesVariable p • E) (M.f q) = 0}, fun {a b} (e : _ = _) (e' : _ = _) => show _ = _ by rw [map_mul, u.2, e, e']; simp⟩, show _ = _ by rw [map_one, derivation_map_one u]⟩
    (r1_cl (fun k l I => (u.1 k l I).comp M.con.2.1) fun _ _ _ => continuous_const) (M.e'.surjective.forall.2 fun c => show _ = _ by
      rw [(M.gen.1 c).1, Pi.add_apply, show D (X.z _) = _ from (d.2 c).2, Pi.smul_apply, Pi.smul_apply, show E (X.z _) = _ from congrFun b' (.inl c), hy]; simp [Ring.lie_def, mul_add, add_mul, smul_sub])
  refine ⟨E, a, c, b', ?_, fun w w' => ?_⟩
  · rw [MarkedLineFrame.x, M.gen.2.2]; exact sub_eq_zero.1 (by simpa [sub_eq_add_neg] using g _)
  · linear_combination (bm p X Unit n α f M w w' _ u).1 ⟨1, 0, one_ne_zero, fun q => by rw [Function.comp_apply, show _ = _ from g q]; simp⟩ - (e w w').2
omit h in
theorem derivation_loop_leading_coeff_eq_neg_sum_lie (a b) : ∃ g, D (M.x none) a b = powerSeriesVariable p * g ∧ constantCoeffAlgHom p g = -(∑ c, ⁅(ζ c).map (constantCoeffAlgHom p), (y (M.z (.inl c))).map (constantCoeffAlgHom p)⁆) a b := by
  obtain ⟨E, u, -, v, e, -⟩ := exists_derivation_eq_param_smul M f hy rp bm d
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  refine ⟨_, congrFun (congrFun e a) b, (additive_loop_none_eq_neg_sum M (h := fun q => constantCoeffAlgHom p (E q a b)) fun s t => by simp [u.2, hy, mul_add, add_mul, t0]).trans ?_⟩
  simp [show ∀ c, E (X.z (M.e (.inl c))) = _ from fun c => congrFun v (.inl c), Ring.lie_def, Matrix.sum_apply, mul_apply]
theorem form_leading_coeff_eq_neg_trace_lie (an : LogarithmConvergenceBounds₂) (sz : SZ1) (ck : CornerAlgebra) {w w' : WordCombination X} {m m' δ δ'} (s : HasOrderWithLeadingTerm w m δ) (k : IsHomogeneousLeadingTerm₂ m δ) (s' : HasOrderWithLeadingTerm w' m' δ') (k' : IsHomogeneousLeadingTerm₂ m' δ') : ∃ (g : _) (η : X.I → Matrix n n (DualNumber ℂ_[p])),
    M.dF α w w' D = powerSeriesVariable p ^ (m + 1) * powerSeriesVariable p ^ (m' + 1) * powerSeriesVariable p * g ∧ (fun c => η (M.e (.inl c))) = du (fun c => (y (M.z (.inl c))).map (constantCoeffAlgHom p)) (fun c => ⁅(ζ c).map (constantCoeffAlgHom p), (y (M.z (.inl c))).map (constantCoeffAlgHom p)⁆) ∧
    constantCoeffAlgHom p g = -(∑ c, (η (M.e (.inl c)) * ⁅FreeAlgebra.lift ℚ_[p] η (δ (M.e (.inr c))), FreeAlgebra.lift ℚ_[p] η (δ' (M.e (.inr c)))⁆).trace).snd := by
  obtain ⟨E, -, u, v, -, e⟩ := exists_derivation_eq_param_smul M f hy rp bm d
  obtain ⟨U, u1, u2⟩ := leadingTerm_dual_eq_lift f hy u rfl s k
  obtain ⟨V, v1, v2⟩ := leadingTerm_dual_eq_lift f hy u rfl s' k'
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have z : ∀ c, (powerSeriesVariable p • E) (M.z (.inr c)) = 0 := fun c => by rw [Pi.smul_apply, show E _ = 0 from congrFun v (.inr c), smul_zero]
  generalize hF : powerSeriesVariable p • E = F at *
  let r : X.Q →* Matrix n n (DualNumber (PS p Unit)) := ⟨⟨du α F, dualMatrix_ext (by rw [dualMatrixFst_du, map_one, map_one]) (by rw [dualMatrixSnd_du, dualMatrixSnd_one, derivation_map_one u])⟩,
    fun x y => dualMatrix_ext (by rw [map_mul]; exact map_mul α x y) (by rw [dualMatrixSnd_mul]; exact u.2 x y)⟩
  have r1 : ∀ c, r (M.z (.inr c)) = 1 := fun c => dualMatrix_ext ((h c).trans (map_one _).symm) ((z c).trans dualMatrixSnd_one.symm)
  have o : ∀ (w : WordCombination X) c, du (cw (ev w) α) (cw (ev w) F) (M.z (.inl c)) = ⁅du (cw (ev w) α) (cw (ev w) F) (M.z (.inr c)), r (M.z (.inl c))⁆ := fun w c => by
    have a : ∀ s t, du (cw (ev w) α) (cw (ev w) F) (s * t) = du (cw (ev w) α) (cw (ev w) F) s * r t + r s * du (cw (ev w) α) (cw (ev w) F) t := fun s t =>
      dualMatrix_ext (by rw [map_add, map_mul, map_mul]; exact ((rp.2 p X Unit n α f).2.1 w).2 s t) (by rw [map_add, dualMatrixSnd_mul, dualMatrixSnd_mul]; exact leibniz_of_derivation_mul (ev_ev an w) (integralFamily_mem_evM rp f).1 ((integralFamily_mem_evM rp f).2 F u) u.2 s t)
    have b : M.z (.inr c) * M.x (some c) = M.z (.inl c) * M.z (.inr c) := by rw [loop_some_eq_conj]; group
    have b1 := congrArg r b
    have b2 := a _ _ ▸ b ▸ a (M.z (.inr c)) (M.x (some c))
    rw [map_mul, map_mul, r1, one_mul, mul_one] at b1
    rw [r1, b1, mul_one, show du (cw (ev w) α) (cw (ev w) F) (M.x (some c)) = 0 from Matrix.ext fun k l => Prod.ext (funext fun I => (sz p X M).1 w _ _ ((integralFamily_mem_evM rp f).1 k l I)) (funext fun I => (sz p X M).1 w _ _ ((integralFamily_mem_evM rp f).2 F u k l I)), mul_zero, add_zero] at b2
    exact eq_sub_of_add_eq b2
  obtain ⟨g, g1, g2⟩ := exists_cz_eq_mul_and_map_eq_neg_sum_trace ck (dualNumberMapAlgHom (constantCoeffAlgHom p)).toRingHom (τ := .inl (powerSeriesVariable p)) (TrivSqZeroExt.ext ((fst_dualNumberMapAlgHom _ _).trans t0) ((snd_dualNumberMapAlgHom _ _).trans (map_zero _))) _ _ (r := r ∘ M.z)
    (x := du (cw (ev w) α) (cw (ev w) F) ∘ M.z) (x' := du (cw (ev w') α) (cw (ev w') F) ∘ M.z) (fun _ => (Group.isUnit _).map r) (fun c => ⟨r1 c, o w c, o w' c⟩)
    fun c => ⟨.trans (by rw [← hy, ← Pi.smul_apply, hF]; rfl) (matrixOfDualParts_one_add_smul _ (y (M.z (.inl c))) (E (M.z (.inl c)))), congrFun u1 _, congrFun v1 _⟩
  refine ⟨g.snd, du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p), (e w w').trans ((congrArg TrivSqZeroExt.snd g1).trans ?_), funext fun c => dualMatrix_ext rfl ?_, ?_⟩
  · rw [mul_assoc, mul_assoc]; simp only [TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul, smul_eq_mul, mul_assoc]
  · rw [dualMatrixSnd_du, dualMatrixSnd_du, show E (X.z _) = _ from congrFun v (.inl c)]; ext; simp [Ring.lie_def, mul_apply]
  · rw [← snd_dualNumberMapAlgHom, ← TrivSqZeroExt.snd_neg]
    refine congrArg _ (g2.trans (congrArg _ (Finset.sum_congr rfl fun c _ => congrArg _ (congrArg₂ _ ?_ (congrArg₂ _ (congrFun u2 _) (congrFun v2 _))))))
    exact Matrix.ext fun k l => TrivSqZeroExt.ext (fst_dualNumberMapAlgHom _ _) (snd_dualNumberMapAlgHom _ _)
end
theorem bracketLeadingTerm_of_lemmas : LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → SZ1 → ExactnessIsOpenCondition → RegularMatrixCommutant → SymbolsHomogeneousScalarInvariant → CornerAlgebra → FunctionsLinearOnLine → GoodInCoordinates → BracketLeadingTerm := by
  intro an rp sz xc cy sh ck bm gy p _ X M n _ _ _ α i Y f h ⟨c1, c2, c3⟩
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have t1 : powerSeriesVariable p ≠ 0 := PowerSeries.X_ne_zero
  have t2 : ∀ c, constantCoeffAlgHom p (MvPowerSeries.C c) = c := PowerSeries.constantCoeff_C
  have h0 := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.mker ((constantCoeffAlgHom p).toRingHom.mapMatrix.toMonoidHom.comp α)) (isClosed_eq (continuous_matrix fun k l => (f k l 0).1) continuous_const)
    (M.e.surjective.forall.2 (by
      rintro (c | c) <;> show (constantCoeffAlgHom p).toRingHom.mapMatrix (α (M.z _)) = 1
      · rw [(h c).2, map_add, map_one, add_eq_left]; ext; simp [show constantCoeffAlgHom p (MvPowerSeries.X ()) = 0 from t0]
      · rw [(h c).1, map_one]))
  choose y0 hy0 using fun q k l => (PowerSeries.X_dvd_iff (φ := (α q - 1) k l)).2 (congrFun (congrFun (show (constantCoeffAlgHom p).toRingHom.mapMatrix (α q - 1) = 0 by rw [map_sub, map_one]; exact sub_eq_zero.2 (h0 q)) k) l)
  obtain ⟨y, hy⟩ : ∃ y : X.Q → Matrix n n (PS p Unit), ∀ q, α q = 1 + powerSeriesVariable p • y q := ⟨fun q => of (y0 q), fun q => sub_eq_iff_eq_add'.1 (Matrix.ext (hy0 q))⟩
  have inj : Function.Injective fun x : Matrix n n (PS p Unit) => powerSeriesVariable p • x := smul_right_injective _ t1
  have y1 : ∀ c, y (M.z (.inl c)) = (Y c).map MvPowerSeries.C := fun c => inj (add_left_cancel ((hy _).symm.trans (h c).2))
  have y2 : ∀ c, (y (M.z (.inl c))).map (constantCoeffAlgHom p) = Y c := fun c => by rw [y1]; exact Matrix.ext fun _ _ => t2 _
  have y3 : (-y (M.x none)).map (constantCoeffAlgHom p) = ∑ c, Y c := by
    rw [Matrix.map_neg _ (map_neg _), additive_loop_none_eq_neg_sum M (h := fun q => (y q).map (constantCoeffAlgHom p)) fun s t => by
      rw [show y (s * t) = y s + y t + powerSeriesVariable p • (y s * y t) from inj (add_left_cancel (a := 1) (by simp only [← hy, map_mul]; simp [hy, mul_add, add_mul, add_assoc]))]; ext; simp [t0]]
    simp only [y2, neg_neg]
  obtain ⟨g1, -, g3⟩ := gy p X Unit n α f M i
  choose D hD using fun j : Fin M.k × n × n => (g1 (Pi.single j.1 (single j.2.1 j.2.2 1))).exists
  obtain ⟨g4, g5, -, g6⟩ := g3 D hD
  have L : ∀ x : Fin M.k × n × n → ℂ_[p], (∀ t a (G : _ → ℂ_[p]), a ≠ 0 → (∀ u, ∃ g, M.DerivationBasisEntry D t ⬝ᵥ u = a * g ∧ constantCoeffAlgHom p g = G (constantCoeffAlgHom p ∘ u)) → G x = 0) → ∑ c, ⁅of fun a b => x (c, a, b), Y c⁆ = 0 :=
    fun x e => Matrix.ext fun a b => neg_eq_zero.1 (e (a, b) _ (fun x => -(∑ c, ⁅of fun a b => x (c, a, b), Y c⁆) a b) t1 fun u => by
      obtain ⟨g, u1, u2⟩ := derivation_loop_leading_coeff_eq_neg_sum_lie M f hy rp bm (g4 u).1 a b
      exact ⟨g, .trans (by simp [MarkedLineFrame.DerivationBasisEntry, dotProduct, Matrix.sum_apply, mul_comm]) u1, by simp only [y2] at u2; exact u2⟩)
  let Φ : (Fin M.k → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] Fin M.k × n × n → ℂ_[p] := ⟨⟨fun u x => u x.1 x.2.1 x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have K := fun (W : Submodule ℂ_[p] (Fin M.k × n × n → ℂ_[p])) (e : ∀ u, M.In α u → constantCoeffAlgHom p ∘ u ∈ W) => @mem_of_sum_lie_eq_zero_of_mem_span _ _ _ _ cy _ _ _ (c2 _ (.inl rfl)) (W.comap Φ)
    (fun η a => show Φ η ∈ W from (funext fun _ => t2 _ : constantCoeffAlgHom p ∘ MvPowerSeries.C ∘ Φ η = Φ η) ▸ e _ ⟨0, .zero_left _, fun c => by
      rw [sub_zero, (h c).2]; exact (Commute.one_right _).add_right ((Commute.map (sub_eq_zero.1 (a c)) (RingHom.mapMatrix MvPowerSeries.C)).smul_right _)⟩)
    fun m => by
      rw [← y3, ← AlgHom.mapMatrix_apply, ← map_pow]
      exact e (fun j => ((-y (M.x none)) ^ m) j.2.1 j.2.2) ⟨(-y (M.x none)) ^ m, by rw [hy]; exact .pow_left (.neg_left ((Commute.one_right _).add_right ((Commute.refl _).smul_right _))) m,
        fun c => by erw [sub_self]; exact .zero_left _⟩
  have o : Function.Surjective (constantCoeffAlgHom p).toRingHom := fun c => ⟨_, t2 c⟩
  have R : ∀ (A : Matrix n n _) (b : PS p Unit), b ≠ 0 → HasIndependentPowers (A.map (constantCoeffAlgHom p)) → HasIndependentPowers (1 + b • A) := fun A b e r => by simpa using ((cy _ n A).1 ((cy _ n A).2 _ (constantCoeffAlgHom p).toRingHom r)).2.1 1 b e
  refine g6 {u // M.In α u} Subtype.val (·.2) (fun Z z => commutant_scalar_of_constantCoeff (Y := fun c => y (M.z (.inl c))) (fun Z e => c1 Z fun c => y2 c ▸ e c) Z fun c => inj ?_) ?_
    ⟨Xc_of_specialisation_mem_span xc _ o ?_ fun x e => ?_, Xc_of_specialisation_mem_span xc _ o ?_ fun x e => ?_⟩
  · simpa [(M.gen.1 c).1, hy, mul_add, add_mul] using z (M.B.z (M.e' c))
  · rintro (_ | c)
    · rw [hy, ← neg_smul_neg]; exact R _ _ (neg_ne_zero.2 t1) (c2 _ (.inl y3))
    · rw [loop_some_eq_conj, map_mul, map_mul, ← ring_inverse_map_eq_map_inv, (h c).1, Ring.inverse_one, one_mul, mul_one, hy]; exact R _ _ t1 (c2 _ (.inr ⟨c, (y2 c).symm⟩))
  · rintro u (t | t); exacts [((g4 _).2.2 u.2).1 t, ((g4 _).2.2 u.2).2 t]
  · have l := L x fun t => e (.inl t)
    refine K _ (fun u a => Submodule.subset_span (by exact ⟨u, ⟨u, a⟩, 1, one_ne_zero, (one_smul _ _).symm, rfl⟩)) (P := fun _ => False) nofun l (Submodule.subset_span (.inl ((c3 _ l).1 ?_)))
    rintro v v' l l' _ rfl
    obtain ⟨a, m, w, δ, a0, -, s, k, b⟩ := freeAlgebra_lift_word_eq_smul M sz sh v l
    obtain ⟨a', m', w', δ', a0', -, s', k', b'⟩ := freeAlgebra_lift_word_eq_smul M sz sh v' l'
    refine (mul_eq_zero.1 (e (.inr (w, w')) _ (fun x => -(a' * a) * (∑ c, (du Y (fun c => ⁅of fun a b => x (c, a, b), Y c⁆) c * ⁅FreeAlgebra.lift ℂ_[p] (du Y fun c => ⁅of fun a b => x (c, a, b), Y c⁆) (sz1 M.o v c),
      FreeAlgebra.lift ℂ_[p] (du Y fun c => ⁅of fun a b => x (c, a, b), Y c⁆) (sz1 M.o v' c)⁆).trace).snd) (mul_ne_zero (mul_ne_zero (pow_ne_zero (m + 1) t1) (pow_ne_zero (m' + 1) t1)) t1) fun u => ?_)).resolve_left (by simp [a0, a0'])
    obtain ⟨g, η, u1, u2, u3⟩ := form_leading_coeff_eq_neg_trace_lie M f hy (h · |>.1) rp bm (g4 u).1 an sz ck s k s' k'
    refine ⟨g, ((g4 u).2.1 _).symm.trans u1, u3.trans ?_⟩
    simp only [b, b', fun c => congrFun u2 c, y2, smul_lie, lie_smul, mul_smul_comm, trace_smul, ← Finset.smul_sum, TrivSqZeroExt.snd_smul, smul_eq_mul, neg_mul, mul_assoc]
    rfl
  · rintro (u | w) t; exacts [((g4 _).2.2 u.2).1 t, g5 t w]
  · refine K _ (fun u a => Submodule.subset_span (by exact ⟨u, .inl ⟨u, a⟩, 1, one_ne_zero, (one_smul _ _).symm, rfl⟩)) ?_ (L x e) (c3 _ (L x e)).2
    rintro _ ⟨v, l, rfl⟩
    obtain ⟨a, m, w, δ, a0, l, s, k, b⟩ := freeAlgebra_lift_word_eq_smul M sz sh v l
    obtain ⟨U, u⟩ := exists_X_pow_mul_leading_constantCoeff α (fun q => ⟨_, hy q⟩) (fun i => hy _) s k.2 .id (fun _ _ => rfl) (D := α) (fun _ _ _ => rfl) fun k l I => (f k l I).1
    refine ⟨(Submodule.smul_mem_iff _ a0).1 (Submodule.subset_span ⟨fun j => U (M.e (.inr j.1)) j.2.1 j.2.2, .inr ⟨w, Sy_zero_of_lt_degree s k.2 l⟩, _, pow_ne_zero (m + 1) t1, funext fun j => ?_, funext fun j => (u ..).2.trans ?_⟩), (genusZero_HZ1_holds _ _ _ _ Y Y v v).1⟩
    · rw [Sum.elim_inr, MarkedLineFrame.WordFrameCoordinate, ← ring_inverse_map_eq_map_inv, (h _).1, Ring.inverse_one, mul_one]; exact (u ..).1
    · exact congrFun (congrFun ((map_freeAlgebra_lift_matrix (constantCoeffAlgHom p) _ _).trans ((b (Matrix n n _) _ j.1).trans (congrArg (a • FreeAlgebra.lift _ · _) (funext y2)))) _) _
end ProPGrothendieck.SurfaceGroupOuterActions.K
