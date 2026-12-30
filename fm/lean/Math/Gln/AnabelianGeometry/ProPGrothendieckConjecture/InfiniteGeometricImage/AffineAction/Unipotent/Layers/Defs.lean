import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.InvariantFormVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.LogarithmConvergence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.OperatorMatrixPairs

noncomputable section
namespace ProPGrothendieck.SO.A.U.G
open Filter Topology Matrix Module Polynomial Submodule ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime]
section
variable {Y : ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q)
def rt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ_[p]) : Multiset ℂ_[p] := (lm p (bc M)).charpoly.roots
def LayerGeneratorWeights (c : ℕ) (T : ℂ_[p] → Prop) : Prop := ∃ L : List ℂ_[p], (∀ κ ∈ L, T κ) ∧ ∀ k ∈ G, ∃ (a : G × G →₀ ℂ_[p]) (b : U →₀ ℂ_[p]), ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ y ∉ U, f y = 0) → (∀ l : List Y.Q, l.length = c → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) →
  L.foldr (fun κ A => br A (lg s) - κ • A) (lg k) f = (a.sum fun z c => c • br (lg z.1.1) (lg z.2.1) f) + b.sum fun q c => c • lg (MulAut.conj q.1) f
def IsLayerAdjointEigenvalue (κ : ℂ_[p]) : Prop := ∃ N ∈ uu U G, ¬ EqOnHomology U N 0 ∧ ∀ l, IsZeroExtendedHom U l → lg s (N l) + κ • N l = N (lg s l)
def IsLayerNormalSubgroup {Z : SurfaceActionWeightCriterion.Ac Y} (D₀ : Subgroup Z.E) : Prop := D₀.Normal ∧ (∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) ∧ ∀ {n} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (P : OpenNormalSubgroup Z.E) (_ : Continuous ρ) (_ : Z.κ.ker ≤ ρ.ker) {D} (_ : D = D₀ ⊓ P.toSubgroup) (_ : ∀ e ∈ D, IsNilpotent (ρ e - 1)),
    ∃ (m : ℕ) (μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : ul ρ D →ₗ[ℂ_[p]] Fin m → ℂ_[p]), S.IsOuterHomologyQuotient D₀ μ ∧ Z.κ.ker ≤ μ.ker ∧ D ≤ μ.ker ∧ Function.Surjective π ∧
    (∀ e A B, B.1 * bc (ρ e) = bc (ρ e) * A.1 → π B = bc (μ e) *ᵥ π A) ∧ (∀ A B : ul ρ D, ⁅A.1, B.1⁆ ∈ ul ρ D) ∧ ∀ A, π A = 0 ↔ A.1 ∈ ul ρ Z.j.range ⊔ .span _ {C | ∃ A B : ul ρ D, C = ⁅A.1, B.1⁆} 
end
theorem unipotentLayer_m {Y : ClosedProPSurfaceGroup p} {Z : SurfaceActionWeightCriterion.Ac Y} {D} (sw : IsLayerNormalSubgroup D) (P : OpenNormalSubgroup Z.E) {n} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} (c : Continuous ρ) (k : Z.κ.ker ≤ ρ.ker)
    (un : ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ D ⊓ P.toSubgroup, IsNilpotent (baseChangeMatrixRep ρ e - 1)) {V} (hV : V = ul ρ (D ⊓ P.toSubgroup)) : ∃ (m : ℕ) (μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : _ →ₗ[ℂ_[p]] Fin m → ℂ_[p]),
    (S.IsOuterHomologyQuotient D μ ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ e - 1)) ∧ (∀ y, ∃ A ∈ V, π A = y) ∧ (∀ e ∈ D, lm p (baseChangeMatrixRep ρ e) ∈ V) ∧ ∀ A ∈ V, (∀ s, ⁅lm p (baseChangeMatrixRep ρ s), A⁆ ∈ V ∧ π ⁅lm p (baseChangeMatrixRep ρ s), A⁆ = lm p (bc (μ s)) *ᵥ π A) ∧
      (π A = 0 → A ∈ ul ρ Z.j.range ⊔ span _ (Set.range fun z : D × D => ⁅lm p (baseChangeMatrixRep ρ z.1), lm p (baseChangeMatrixRep ρ z.2)⁆)) := by
  subst hV
  have := sw.1
  have := P.isNormal'
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  obtain ⟨m, μ, π', a, kμ, -, o, eπ, -, kπ⟩ := sw.2.2 P c k rfl fun e m => isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (un e (Subgroup.mem_sup_right m))
  have sm := sw.2.1
  have cv := fun e => logarithmConverges_baseChangeMatrixRep c k (sm e)
  have su := baseChangeMatrixRep_conj_mem_log_span (D := D ⊓ P.toSubgroup) inferInstance fun e _ => cv e
  have eq : ∀ e (A : ul ρ (D ⊓ P.toSubgroup)), π' ⟨_, su e _ A.2⟩ = baseChangeMatrixRep μ e *ᵥ π' A := fun e A => eπ e A _ (by
    show _ * baseChangeMatrixRep ρ e = _
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]; rfl)
  have pi := fun s => wp_pi _ (cv s) (cv s⁻¹) su (baseChangeMatrixRep μ) (logarithmConverges_baseChangeMatrixRep a.1 kμ (sm s)) π' eq
  obtain ⟨π, rfl⟩ := π'.exists_extend
  refine ⟨m, μ, π, ⟨a, fun e x => isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (wp_nil _ su _ _ o eq (un _ (inv_mem (Subgroup.mem_sup_left x))) (un _ (Subgroup.mem_sup_left x)))⟩, fun y => (o y).elim fun A h => ⟨A, A.2, h⟩, fun e x => ?_,
    fun A x => ⟨fun s => ⟨wp_st _ (cv s) (cv s⁻¹) su A x, pi s ⟨A, x⟩⟩, fun z => SetLike.le_def.1 (sup_le_sup_left (span_le.2 ?_) (ul ρ Z.j.range)) ((kπ ⟨A, x⟩).1 z)⟩⟩
  · rw [← smul_mem_iff _ (Nat.cast_ne_zero.2 P.toSubgroup.index_ne_zero_of_finite : (_ : ℂ_[p]) ≠ 0)]
    exact Set.mem_of_eq_of_mem (((hasPrimePowerDerivative_padicComplexMatrixRep_pow c k (sm e)).pw _).lm.symm.trans (congrArg _ (map_pow (baseChangeMatrixRep ρ) e _).symm)) (subset_span ⟨_, ⟨pow_mem x _, P.toSubgroup.pow_index_mem e⟩, rfl⟩)
  rintro _ ⟨A, B, rfl⟩
  refine (map₂_span_span _ (LieModule.toEnd ℂ_[p] _ _).toLinearMap _ _).trans_le (span_mono ?_) (apply_mem_map₂ _ A.2 B.2)
  rintro _ ⟨_, ⟨a, x, rfl⟩, _, ⟨b, y, rfl⟩, rfl⟩
  exact ⟨(⟨a, x.1⟩, ⟨b, y.1⟩), rfl⟩
set_option maxHeartbeats 400000 in
theorem unipotentLayer_a {Y : ClosedProPSurfaceGroup p} {Z : SurfaceActionWeightCriterion.Ac Y} {D} (sw : IsLayerNormalSubgroup D) {U} (o : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup U) (P : OpenNormalSubgroup Z.E) (pp : ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆ ⊔ D ⊓ P.toSubgroup, ∃ N, IsUnipotentLogarithm U (Z.κ e) N) (r : ℕ)
    (ju : ∀ w : List (Z.κ '' D), w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → w.foldr (lg ·.1) l = 0) {G} (hG : G = D.map Z.κ) : ∃ (n : ℕ → ℕ) (μ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E), (∀ i, S.IsOuterHomologyQuotient D (μ i) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (μ i e - 1)) ∧
  (n 0 = 0 → ∀ t ∈ G, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t l = 0) ∧ ∀ s, (∀ z ∈ rt (μ 0 s), IsLayerAdjointEigenvalue G (Z.κ s) U z) ∧ ∀ c, ∃ i, LayerGeneratorWeights G (Z.κ s) U c (· ∈ rt (μ i s)) := by
  subst hG
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := sw.2.1
  choose n ρ ψ cρ kρ li w ac using fun c => k_sub (Z := Z) (polynomialsSupportedOn U (c + 1)) o (c + 1) fun f m => ⟨m.1, fun e => wp_k (continuous_action_apply₄ e) (action_apply_mem_iff o e) m, fun τ a => ⟨a, fun y n => by simp [m.2 y n]⟩⟩
  have un : ∀ c e, (∃ N, IsUnipotentLogarithm U (Z.κ e⁻¹) N) → IsNilpotent (baseChangeMatrixRep (ρ c) e - 1) := fun c e ⟨_, _, a, _⟩ => (unipotent_on_polynomialsSupportedOn o.1 (continuous_action_apply₄ _) (action_apply_mem_iff o _) a c).imp fun M b => toLin'.injective (LinearMap.ext fun x => eq_zero_of_scalarCombination_eq_zero _ (li c) (by
    rw [toLin'_pow]
    refine (map_pow_apply_of_semiconj (K := ℂ_[p]) (lgF (ψ c)) _ (pb (Z.κ e⁻¹) - 1) (fun x => ?_) M x).trans (b _ (w c ▸ ⟨x, rfl⟩))
    rw [toLin'_apply, sub_mulVec, one_mulVec, map_sub]
    have := (ac c e⁻¹ x).1
    rw [inv_inv] at this
    exact congrArg (· - _) this) |>.trans (by simp))
  choose m μ π a _ b h using fun c => unipotentLayer_m sw P (cρ c) (kρ c) (fun e x => un c e (pp _ (inv_mem x))) rfl
  have cv := fun c e => logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sm e)
  obtain ⟨n', σ, φ, rp, lj, ho, ab⟩ := k_ho (Z := Z) o
  have i : ∀ x : _ → ℂ_[p], lgF φ x = 0 → x = 0 := fun x => eq_zero_of_scalarCombination_eq_zero φ lj
  have lD := fun e x => isNilpotent_and_mem_operatorMatrixPairs_of_lg i ho (fun e x => (ab e x).1.symm) (pp e⁻¹ (inv_mem x)).choose_spec
  obtain ⟨m', ν, τ, a', o', b', h'⟩ := unipotentLayer_m sw P rp.1 rp.2.1 (fun e x => (lD e x).1) rfl
  have R : ∀ e x, lgF φ (lm p (baseChangeMatrixRep σ e) *ᵥ x) = lg (Z.κ e⁻¹) (lgF φ x) := fun e x => by have := (ab e⁻¹ x).2 (sm _); rwa [inv_inv] at this
  refine ⟨fun i => i.casesOn m' m, fun i => i.casesOn ν μ, P.toOpenSubgroup, fun i => i.casesOn a' a, ?_, fun s => ⟨fun z v => ?_, fun c => ⟨c + 1, (rt (μ c s)).toList, fun _ => Multiset.mem_toList.1, ?_⟩⟩⟩
  · rintro (rfl : m' = 0) _ ⟨e, x, rfl⟩ l hl
    obtain ⟨y, rfl⟩ := (ho l).1 hl
    let W := fun i => span ℂ_[p] ((fun w : List D => (w.map fun d : D => lm p (baseChangeMatrixRep σ d)).prod) '' {w | i ≤ w.length})
    have : ∀ j, ∀ e ∈ D, lm p (baseChangeMatrixRep σ e) ∈ W (j + 1) := fun j => by
      induction j with
      | zero => exact fun e x => subset_span ⟨[⟨e, x⟩], le_refl 1, List.prod_singleton⟩
      | succ j t =>
        refine fun e x => (sup_le (span_le.2 ?_) (span_le.2 ?_) : _ ≤ W _) ((h' _ (b' e x)).2 (Subsingleton.elim _ _))
        · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
          obtain ⟨M, a, b⟩ := (((mapClusterPt_one_atTop_pow q).frequently rp.2.2).and_eventually (eventually_ne_atTop 0)).exists
          exact Set.mem_of_eq_of_mem ((hasPrimePowerDerivative_padicComplexMatrixRep_pow rp.1 rp.2.1 (sm _)).fin b (by rw [← map_pow, ← map_pow, ← baseChange_eq_padicComplexMatrixRep, a, ← map_one σ, baseChange_eq_padicComplexMatrixRep, map_one])) (zero_mem _)
        rintro _ ⟨z, rfl⟩
        have k := fun (a b : D) => mul_mem_span_long_words_of_le_add (fun d : D => lm p (baseChangeMatrixRep σ d)) (t _ a.2) (t _ b.2) (k := j + 1 + 1) (by omega)
        exact (W _).sub_mem (k z.1 z.2) (k z.2 z.1)
    suffices h : ∀ A ∈ W (r + 1), lgF φ (A *ᵥ y) = 0 by rw [← inv_inv e, ← R]; exact h _ (this r _ (inv_mem x))
    refine fun A m => LinearMap.eqOn_span (f := lgF φ ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip y) (g := 0) ?_ m
    rintro _ ⟨v, k, rfl⟩
    replace k : r + 1 ≤ v.length := k
    have : ∀ (v : List D) y, lgF φ ((v.map fun d : D => lm p (baseChangeMatrixRep σ d)).prod *ᵥ y) = (v.map fun d : D => (⟨_, _, inv_mem d.2, rfl⟩ : Z.κ '' D)).foldr (lg ·.1) (lgF φ y) := fun v y => by
      induction v with
      | nil => simp
      | cons d v t => rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, R, t]; rfl
    show lgF φ (_ *ᵥ y) = 0
    rw [← v.take_append_drop r, List.map_append, List.prod_append, ← mulVec_mulVec, this]
    exact ju _ (by simp; omega) _ ((ho _).2 ⟨_, rfl⟩)
  · obtain ⟨v, v0, hv⟩ := exists_vecMul_eq_zero_iff.2 ((eval_charpoly ..).symm.trans (isRoot_of_mem_roots v))
    obtain ⟨y, v1⟩ := not_forall.1 (mt dotProduct_eq_zero_iff.1 v0)
    obtain ⟨B, hB, rfl⟩ := o' y
    obtain ⟨A, x, A0, hA⟩ := exists_eigenvector_mem_of_eigenfunctional (LieModule.toEnd ℂ_[p] _ _ (lm p (baseChangeMatrixRep σ s))) _ (dotProductBilin ℂ_[p] ℂ_[p] v ∘ₗ τ) z (fun A x => ⟨((h' A x).1 s).1, (congrArg (v ⬝ᵥ ·) ((h' A x).1 s).2).trans (by
      rw [dotProduct_mulVec]; exact (congrArg (· ⬝ᵥ τ A) (sub_eq_zero.1 ((vecMul_sub ..).symm.trans hv))).symm.trans (by rw [← dotProduct_mulVec]; simp))⟩) hB v1
    obtain ⟨⟨N, _⟩, ⟨u, t⟩, rfl⟩ := (span_le (p := ((operatorMatrixPairs (lgF φ)).toSubmodule ⊓ (uu U (D.map Z.κ)).comap (.fst _ _ _)).map (.snd _ _ _))).2 (by
      rintro _ ⟨d, u, rfl⟩; exact ⟨_, ⟨(lD d (Subgroup.mem_sup_right u)).2, subset_span ⟨_, ⟨_, inv_mem u.1, rfl⟩, (pp d⁻¹ (inv_mem (Subgroup.mem_sup_right u))).choose_spec⟩⟩, rfl⟩) x
    refine ⟨N, t, fun z => A0 ((eo_iff_snd_eq_of_mem_operatorMatrixPairs i ho u (zero_mem _)).1 z), fun l hl => ?_⟩
    obtain ⟨y, rfl⟩ := (ho l).1 hl
    have u' : ∀ x, N (lgF φ x) = _ := u
    rw [← inv_inv s, u', ← R, ← R, u', wp_inv _ (logarithmConverges_baseChangeMatrixRep rp.1 rp.2.1 (sm s)) (logarithmConverges_baseChangeMatrixRep rp.1 rp.2.1 (sm _)), ← map_smul, ← map_add, ← smul_mulVec, ← show _ * _ - _ * _ = z • _ from hA]
    simp [sub_mulVec, neg_mulVec, mulVec_neg]
    abel
  rintro _ ⟨e, x, rfl⟩
  have : ∀ L : List ℂ_[p], ∃ A ∈ _, aeval (LieModule.toEnd ℂ_[p] _ _ (lm p (baseChangeMatrixRep (ρ c) s))) (prodXSubC₄ L) (lm p (baseChangeMatrixRep (ρ c) e⁻¹)) = A ∧ π c A = aeval (lm p (bc (μ c s))) (prodXSubC₄ L) *ᵥ π c (lm p (baseChangeMatrixRep (ρ c) e⁻¹)) := fun L => by
    induction L with
    | nil => exact ⟨_, b c _ (inv_mem x), by simp [prodXSubC₄]⟩
    | cons κ L t => exact t.elim fun A ⟨u, v, t⟩ => ⟨_, sub_mem ((h c A u).1 s).1 (smul_mem _ κ u), by rw [show prodXSubC₄ _ = (X - C κ) * prodXSubC₄ L from rfl, map_mul, End.mul_apply, v]; simp,
        by rw [show prodXSubC₄ _ = (X - C κ) * prodXSubC₄ L from rfl, map_mul, ← mulVec_mulVec, ← t, map_sub, ((h c A u).1 s).2]; simp [sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec]⟩
  obtain ⟨A, u, v, t⟩ := this (rt (μ c s)).toList
  rw [prodXSubC₄, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, rt, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), aeval_self_charpoly, zero_mulVec] at t
  obtain ⟨B, hL, _, y, t⟩ := mem_sup.1 ((h c A u).2 t)
  obtain ⟨a, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 y
  have nU : U.Normal := ⟨fun u x g => o.2 (MulAut.conj g) (show Continuous fun y => g * y * g⁻¹ by fun_prop) u x⟩
  obtain ⟨d, hd⟩ := Y.pro ⟨U, o.1⟩
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_le (p := span ℂ_[p] (Set.range fun q : U => lm p (bc (ρ c (Z.j q)⁻¹))))).2 (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (wp_pow (cv c _) d) (smul_mem _ _ (subset_span ⟨⟨_, inv_mem (U.pow_index_mem q)⟩, congrArg (lm p) ?_⟩))
    rw [← map_pow, ← map_pow, ← map_inv, inv_inv, ← hd]; rfl) hL)
  refine ⟨a.mapDomain fun z => (⟨_, _, inv_mem z.1.2, rfl⟩, ⟨_, _, inv_mem z.2.2, rfl⟩), b, fun f f1 f2 f3 => ?_⟩
  obtain ⟨x, rfl⟩ : f ∈ LinearMap.range (lgF (ψ c)) := w c ▸ ⟨logarithmCondition_mono ⟨f1, f3⟩ le_rfl c.le_succ, f2⟩
  rw [foldr_bracket_sub_smul_apply_eq_aeval (lgF (ψ c)) (fun x => (ac c e x).2 (sm _)) (fun x => wp_inv (baseChangeMatrixRep (ρ c)) (cv c s) (cv c s⁻¹) ▸ (ac c s x).2 (sm _)), show lm p (bc (ρ c e⁻¹)) = lm p (baseChangeMatrixRep (ρ c) e⁻¹) from rfl, v, ← t, ← hb, add_comm, add_mulVec, map_add,
    Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul ..]
  refine congrArg₂ _ ?_ ?_ <;> refine (map_finsuppSum (lgF (ψ c) ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip x) _ _).trans (Finsupp.sum_congr fun q _ => (map_smul ..).trans (congrArg (_ • ·) ?_))
  · simp only [br, ← fun e x => (ac c e x).2 (sm _), inv_inv, mulVec_mulVec, ← map_sub, ← sub_mulVec]; rfl
  exact k_j Z q.1 ▸ (ac c (Z.j q) x).2 (sm _)
end ProPGrothendieck.SO.A.U.G
