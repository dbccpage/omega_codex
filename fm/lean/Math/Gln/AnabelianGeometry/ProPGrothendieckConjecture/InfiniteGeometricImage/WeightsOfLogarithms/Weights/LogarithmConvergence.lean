import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.UnipotentOnPolynomials
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module Polynomial Submodule ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime]
section
variable {n : ℕ} {g h : Matrix (Fin n) (Fin n) ℂ_[p]}
def logarithmConverges (g : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop := Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (g ^ p ^ k - 1)) atTop (𝓝 (lm p g))
theorem wp_p (k : ℕ) : (p : ℂ_[p]) ^ k ≠ 0 := pow_ne_zero _ SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one.1
theorem wp_one (a : logarithmConverges g) : Tendsto (fun k : ℕ => g ^ p ^ k) atTop (𝓝 1) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2).smul a).add_const 1
  simpa only [smul_inv_smul₀ (wp_p _), sub_add_cancel, zero_smul, zero_add] using this
theorem wp_lim (a : logarithmConverges g) (b : logarithmConverges h) (A) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (g ^ p ^ k * A * h ^ p ^ k - A)) atTop (𝓝 (lm p g * A + A * lm p h)) := by
  have := ((Tendsto.mul_const A a).mul (wp_one b)).add (Tendsto.const_mul A b)
  rw [mul_one] at this
  exact this.congr fun k => by simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, one_mul, mul_one, sub_add_sub_cancel]
theorem wp_pow (a : logarithmConverges g) (m : ℕ) : lm p g = ((p : ℂ_[p]) ^ m)⁻¹ • lm p (g ^ p ^ m) := by
  rw [eq_inv_smul_iff₀ (wp_p _)]
  refine (Tendsto.limUnder_eq ((((tendsto_add_atTop_iff_nat m).2 a).const_smul _).congr fun k => ?_)).symm
  rw [smul_smul, ← pow_mul, ← pow_add p, add_comm m, pow_add (p : ℂ_[p]), mul_inv, mul_left_comm, mul_inv_cancel₀ (wp_p _), mul_one]
theorem wp_mem (a : logarithmConverges g) (V : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])) (m : ∀ k, g ^ k - 1 ∈ V) : lm p g ∈ V :=
  V.closed_of_finiteDimensional.mem_of_tendsto a (.of_forall fun _ => V.smul_mem _ (m _))
variable {E : Type} [Group E] (β : E →* Matrix (Fin n) (Fin n) ℂ_[p]) {s : E}
theorem log_conj_of_logarithmConverges (a : logarithmConverges (β s)) (e : E) : lm p (β (e * s * e⁻¹)) = β e * lm p (β s) * β e⁻¹ := Tendsto.limUnder_eq (((Tendsto.const_mul (β e) a).mul_const (β e⁻¹)).congr fun k => by
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_one, ← map_pow, ← map_mul, conj_pow, mul_inv_cancel, map_one])
variable (a : logarithmConverges (β s)) (b : logarithmConverges (β s⁻¹))
include a b
theorem wp_inv : lm p (β s⁻¹) = - lm p (β s) := by
  have := wp_lim a b 1
  simp only [mul_one, one_mul, ← map_pow, ← map_mul, inv_pow, mul_inv_cancel, map_one, sub_self, smul_zero] at this
  exact eq_neg_of_add_eq_zero_right (tendsto_nhds_unique this tendsto_const_nhds)
theorem wp_ad (A) : Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (β (s ^ p ^ k) * A * β (s ^ p ^ k)⁻¹ - A)) atTop (𝓝 ⁅lm p (β s), A⁆) := by
  have := wp_lim a b A
  rwa [wp_inv β a b, mul_neg, ← sub_eq_add_neg, show (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (β s ^ p ^ k * A * β s⁻¹ ^ p ^ k - A)) = _ from funext fun k => by rw [← map_pow, ← map_pow, inv_pow s]] at this
theorem wp_st {V : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])} (c : ∀ e, ∀ A ∈ V, β e * A * β e⁻¹ ∈ V) : ∀ A ∈ V, ⁅lm p (β s), A⁆ ∈ V := fun A m =>
  V.closed_of_finiteDimensional.mem_of_tendsto (wp_ad β a b A) (.of_forall fun _ => V.smul_mem _ (sub_mem (c _ _ m) m))
theorem wp_pi {V : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])} (c : ∀ e, ∀ A ∈ V, β e * A * β e⁻¹ ∈ V) {m : ℕ} (μ : E →* Matrix (Fin m) (Fin m) ℂ_[p]) (d : logarithmConverges (μ s)) (π : V →ₗ[ℂ_[p]] Fin m → ℂ_[p])
    (e : ∀ e (A : V), π ⟨_, c e _ A.2⟩ = μ e *ᵥ π A) (A : V) : π ⟨_, wp_st β a b c _ A.2⟩ = lm p (μ s) *ᵥ π A := by
  refine tendsto_nhds_unique ((π.continuous_of_finiteDimensional.tendsto _).comp (tendsto_subtype_rng.2 (wp_ad β a b A) :
    Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • ((⟨_, c (s ^ p ^ k) _ A.2⟩ : V) - A)) atTop _)) (((((mulVecBilin ℂ_[p] ℂ_[p]).flip (π A)).continuous_of_finiteDimensional.tendsto _).comp d).congr fun k => ?_)
  simp [e, ← map_pow μ, -map_pow]
omit a b in
theorem wp_nil {V : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p])} (c : ∀ e, ∀ A ∈ V, β e * A * β e⁻¹ ∈ V) {m : ℕ} (μ : E →* Matrix (Fin m) (Fin m) ℂ_[p]) (π : V →ₗ[ℂ_[p]] Fin m → ℂ_[p]) (o : Function.Surjective π)
    (e : ∀ e (A : V), π ⟨_, c e _ A.2⟩ = μ e *ᵥ π A) (a : IsNilpotent (β s⁻¹ - 1)) (b : IsNilpotent (β s - 1)) : IsNilpotent (μ s - 1) := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  let T : End ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) := LinearMap.mulRight _ (β s⁻¹) * LinearMap.mulLeft _ (β s)
  let T' : End ℂ_[p] V := T.restrict (c s)
  refine ⟨i + j, toLin'.injective (LinearMap.ext (o.forall.2 fun A => ?_))⟩
  rw [toLin'_pow, ← map_pow_apply_of_semiconj π (T' - 1) _ fun x => by rw [toLin'_apply, sub_mulVec, one_mulVec, ← e]; exact map_sub .., map_zero]
  refine (congrArg π (Subtype.ext ((map_pow_apply_of_semiconj V.subtype (T' - 1) (T - 1) (fun _ => rfl) _ A).trans ((mem_bot ℂ_[p]).1
    (wp_two (LinearMap.commute_mulLeft_right _ _).symm ⊥ (by simp) (by simp) ?_ ?_))))).trans (map_zero π)
  · rw [show LinearMap.mulRight ℂ_[p] (β s⁻¹) - 1 = LinearMap.mulRight _ (β s⁻¹ - 1) from LinearMap.ext fun x => by simp [mul_sub], LinearMap.pow_mulRight, a]; simp
  · rw [show LinearMap.mulLeft ℂ_[p] (β s) - 1 = LinearMap.mulLeft _ (β s - 1) from LinearMap.ext fun x => by simp [sub_mul], LinearMap.pow_mulLeft, b]; simp
end
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)}
theorem continuous_action_apply₄ (e) : Continuous (Z.κ e) := (k_con Z).comp (.prodMk_right e)
theorem action_apply_mem_iff {U : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup U) (e y) : Z.κ e y ∈ U ↔ y ∈ U := ⟨fun u => by simpa using o.2 _ (continuous_action_apply₄ e⁻¹) _ u, o.2 _ (continuous_action_apply₄ e) _⟩
theorem small_of_mem_geometricInertiaClosure (h : ∀ I ∈ 𝓦, ∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (P) : ∀ e ∈ GeometricInertiaClosure 𝓦 P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := by
  have ad : ∀ l, ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) (⊤ : Subgroup Y.Q) 1 l → ∀ a b, l (a * b) = l a + l b := fun l z a b => by simpa using (z.2.2.2 a trivial b trivial).2
  have on : ∀ l, ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) (⊤ : Subgroup Y.Q) 1 l → l 1 = 0 := fun l z => by simpa using ad l z 1 1
  let S : Subgroup Z.E := ⟨⟨⟨{e | ∀ u, ∃ v, ∀ l, ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (Z.κ e u) = l u + p * l v}, fun {e e'} a b u => (b u).elim fun v b => (a (Z.κ e' u)).elim fun v' a => ⟨v * v', fun l z => by
    rw [map_mul, MulAut.mul_apply, a l z, b l z, ad l z]; ring⟩⟩, fun u => ⟨1, fun l z => by simp [on l z]⟩⟩, fun {e} a u => (a (Z.κ e⁻¹ u)).elim fun v a => ⟨v⁻¹, fun l z => by
    have := ad l z v v⁻¹
    have a := a l z
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at a
    rw [mul_inv_cancel, on l z] at this
    linear_combination p * this - a⟩⟩
  have c : IsClosed (S : Set Z.E) := by
    show IsClosed {e : Z.E | ∀ u, ∃ v, ∀ l, ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (Z.κ e u) = l u + p * l v}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun u => ?_
    have := isClosedMap_fst_of_compactSpace {z : Z.E × Y.Q | ∀ l, ProPGrothendieck.PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l (Z.κ z.1 u) = l u + p * l z.2} (by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun l => isClosed_iInter fun z => ?_
      have c := continuousOn_univ.1 z.2.1
      exact isClosed_eq (c.comp ((k_con Z).comp (continuous_fst.prodMk continuous_const))) (by fun_prop))
    convert this using 1
    ext; simp
  exact fun e m => ⟨continuous_action_apply₄ e, by simp, fun u _ => (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le S).2 (by
    rintro e ⟨_, _, I, a, b⟩ u; exact ((h I a e b).2.2 u trivial).imp fun _ => And.right)) c m u).imp fun _ a => ⟨trivial, a⟩⟩
theorem geometricInertiaClosure_normal (h : ∀ I ∈ 𝓦, ∀ e, I.map (MulAut.conj e).toMonoidHom ∈ 𝓦) (P : Subgroup Z.E) [n : P.Normal] : (GeometricInertiaClosure 𝓦 P).Normal := by
  refine @Subgroup.is_normal_topologicalClosure _ _ _ _ _ ⟨fun e m g => ?_⟩
  refine Subgroup.mem_comap (f := (MulAut.conj g).toMonoidHom).1 ((Subgroup.closure_le _).2 ?_ m)
  rintro e ⟨a, b, I, c, d⟩
  exact Subgroup.subset_closure ⟨n.1 e a g, by simp [b], _, h I c g, e, d, rfl⟩
variable {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
abbrev baseChangeMatrixRep : Z.E →* Matrix (Fin n) (Fin n) ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ
variable {ρ}
theorem logarithmConverges_baseChangeMatrixRep (c : Continuous ρ) (k : Z.κ.ker ≤ ρ.ker) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) : logarithmConverges (baseChangeMatrixRep ρ e) := let ⟨_, _, a, t⟩ := k_lm c k s; show logarithmConverges (bc (ρ e)) from by rwa [logarithmConverges, a]
theorem baseChangeMatrixRep_conj_mem_log_span {D : Subgroup Z.E} (n : D.Normal) (c : ∀ e ∈ D, logarithmConverges (baseChangeMatrixRep ρ e)) (e) : ∀ A ∈ ul ρ D, baseChangeMatrixRep ρ e * A * baseChangeMatrixRep ρ e⁻¹ ∈ ul ρ D := fun _ m =>
  (span_le (p := (ul ρ D).comap (LinearMap.mulRight _ (baseChangeMatrixRep ρ e⁻¹) ∘ₗ LinearMap.mulLeft _ (baseChangeMatrixRep ρ e)))).2 (by
    rintro _ ⟨x, m, rfl⟩; exact subset_span ⟨_, n.1 x m e, log_conj_of_logarithmConverges (baseChangeMatrixRep ρ) (c x m) e⟩) m
theorem isNilpotent_baseChangeMatrixRep_sub_one_iff {e} : IsNilpotent (baseChangeMatrixRep ρ e - 1) ↔ IsNilpotent (ρ e - 1) := by
  rw [← IsNilpotent.map_iff (f := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix) (map_injective (algebraMap ℚ_[p] ℂ_[p]).injective), map_sub, map_one]; rfl
theorem exists_map_eq_natCast_of_mem_spectrum {Θ N : Matrix (Fin n) (Fin n) ℂ_[p]} (h : Θ ^ 2 * (Θ - 1) = 0) (φ : ℂ_[p] →+ ℂ_[p]) (r : N.charpoly.roots.map φ = Θ.charpoly.roots) : ∀ κ ∈ spectrum ℂ_[p] (toLin' N), ∃ m : ℕ, φ κ = m := fun κ m => by
  rw [spectrum_toLin', mem_spectrum_iff_isRoot_charpoly, ← mem_roots N.charpoly_monic.ne_zero] at m
  have := Multiset.mem_map_of_mem φ m
  rw [r, mem_roots Θ.charpoly_monic.ne_zero, ← mem_spectrum_iff_isRoot_charpoly] at this
  have := spectrum.subset_polynomial_aeval Θ (X ^ 2 * (X - 1)) ⟨_, this, rfl⟩
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one, h, spectrum.mem_iff, sub_zero] at this
  have e : φ κ = 0 ∨ φ κ - 1 = 0 := by simpa using of_not_not (mt (fun a => (IsUnit.mk0 _ a).map _) this)
  exact e.elim (⟨0, by simpa using ·⟩) fun a => ⟨1, by simpa using sub_eq_zero.1 a⟩
theorem foldr_bracket_sub_smul_apply_eq_aeval (F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) {S A : Matrix (Fin n) (Fin n) ℂ_[p]} {a b : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} (ha : ∀ x, F (A *ᵥ x) = a (F x)) (hb : ∀ x, F ((-S) *ᵥ x) = b (F x)) (L : List ℂ_[p]) :
    ∀ x, L.foldr (fun κ A => br A b - κ • A) a (F x) = F (aeval (LieModule.toEnd ℂ_[p] _ (Matrix (Fin n) (Fin n) ℂ_[p]) S) (prodXSubC₄ L) A *ᵥ x) := by
  induction L with
  | nil => exact fun x => by simpa [prodXSubC₄] using (ha x).symm
  | cons κ L I =>
  intro x
  rw [List.foldr_cons, Pi.sub_apply, Pi.smul_apply, br, ← hb, I, I, ← hb, ← map_smul, ← map_sub, ← map_sub, show prodXSubC₄ (κ :: L) = (X - C κ) * prodXSubC₄ L by simp [prodXSubC₄], map_mul, End.mul_apply]
  generalize aeval (LieModule.toEnd ℂ_[p] _ (Matrix (Fin n) (Fin n) ℂ_[p]) S) (prodXSubC₄ L) A = B
  congr 1
  simp [Ring.lie_def, sub_mulVec, neg_mulVec, mulVec_neg, smul_mulVec, neg_add_eq_sub]
theorem wp_of (sg : InertiaGeneralElement) (gm : LogsModBracketsAndInner) (vu : InertiaLongWordsVanish) : InertiaNormalizedSubgroup := by
  intro p _ Y Z 𝓦 Θ h2 sw so _ I hI U o
  obtain ⟨P, pp, ug⟩ := (vu p Y Z 𝓦 Θ h2 sw so).2 U o
  have sm : ∀ I ∈ 𝓦, ∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun I a e b => ((sw.2.2.1 I a).2.2.2.1 e b).1
  have sd := small_of_mem_geometricInertiaClosure sm P
  have nd := geometricInertiaClosure_normal (fun I a => (sw.2.2.1 I a).2.2.1) P (n := P.isNormal')
  have sj : ∀ e ∈ Z.j.range, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e m => sm I hI e ((sw.2.2.1 I hI).2.1 m)
  have nj : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, (Z.inn g q).1⟩⟩
  choose n ρ ψ cρ kρ li w ac using fun c => k_sub (Z := Z) (polynomialsSupportedOn U (c + 1)) o (c + 1) fun f m => ⟨m.1, fun e => wp_k (continuous_action_apply₄ e) (action_apply_mem_iff o e) m, fun τ a => ⟨a, fun y n => by simp [m.2 y n]⟩⟩
  have un : ∀ c e, (∃ N, IsUnipotentLogarithm U (Z.κ e⁻¹) N) → IsNilpotent (baseChangeMatrixRep (ρ c) e - 1) := fun c e ⟨_, _, a, _⟩ => (unipotent_on_polynomialsSupportedOn o.1 (continuous_action_apply₄ _) (action_apply_mem_iff o _) a c).imp fun M b => toLin'.injective (LinearMap.ext fun x => eq_zero_of_scalarCombination_eq_zero _ (li c) (by
    rw [toLin'_pow]
    refine (map_pow_apply_of_semiconj (K := ℂ_[p]) (lgF (ψ c)) _ (pb (Z.κ e⁻¹) - 1) (fun x => ?_) M x).trans (b _ (w c ▸ ⟨x, rfl⟩))
    rw [toLin'_apply, sub_mulVec, one_mulVec, map_sub]
    have := (ac c e⁻¹ x).1
    rw [inv_inv] at this
    exact congrArg (· - _) this) |>.trans (by simp))
  have ud : ∀ c, ∀ e ∈ GeometricInertiaClosure 𝓦 P, IsNilpotent (baseChangeMatrixRep (ρ c) e - 1) := fun c e m => un c e ((ug 1).2.2.2.1 _ ⟨_, inv_mem m, rfl⟩).2
  choose m μ π rμ dμ sπ tμ eπ uu kπ using fun c => gm p Y Z 𝓦 Θ h2 sw _ (ρ c) P (cρ c) (kρ c) fun e m => isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (ud c e m)
  have cd := fun c e m => logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sd e m)
  have su := fun c => baseChangeMatrixRep_conj_mem_log_span nd (cd c)
  have eq : ∀ c e (A : ul (ρ c) (GeometricInertiaClosure 𝓦 P)), π c ⟨_, su c e _ A.2⟩ = baseChangeMatrixRep (μ c) e *ᵥ π c A := fun c e A => eπ c e A _ (by
    show _ * baseChangeMatrixRep (ρ c) e = _
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]; rfl)
  obtain ⟨s, hs, φ, e, r⟩ := sg p Y Z 𝓦 Θ h2 sw I hI m μ P.toOpenSubgroup fun c => ⟨rμ c, fun I a => (P.isOpen.eventually_mem P.one_mem).mono fun e x y z =>
    dμ c (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, z, I, a, y⟩)), fun e x => isNilpotent_baseChangeMatrixRep_sub_one_iff.1 (wp_nil _ (su c) _ (π c) (sπ c) (eq c) (un c _ (pp _ (inv_mem (inv_mem x)))) (un c _ (pp _ (inv_mem x))))⟩
  refine ⟨s, hs, φ, e, _, ug s, fun c => ?_⟩
  have c1 := logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sm I hI s hs)
  have c2 := logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sm I hI _ (inv_mem hs))
  have cj := fun e m => logarithmConverges_baseChangeMatrixRep (cρ c) (kρ c) (sj e m)
  have st := baseChangeMatrixRep_conj_mem_log_span nj cj
  obtain ⟨eJ, i, hJ⟩ := span_nilpotent_eq_traceFormKernel ((baseChangeMatrixRep (ρ c)).comp (GeometricInertiaClosure 𝓦 P).subtype) (fun e _ => ud c e e.2) rfl
  obtain ⟨L, gL, hL⟩ := wp_fin _ _ _ _ (wp_st _ c1 c2 st) (wp_alg (lm p (baseChangeMatrixRep (ρ c) s)) ((AddMonoidHom.mrange (Nat.castAddMonoidHom ℂ_[p])).comap φ) (ul (ρ c) (GeometricInertiaClosure 𝓦 P)) (ul (ρ c) Z.j.range) _ hJ
    (span_le.2 (by
      rintro _ ⟨e, m, rfl⟩
      refine wp_mem (cd c e m) _ fun k => eJ ▸ subset_span ?_
      rw [← map_pow]
      exact ⟨sub_mem (subset_span ⟨⟨_, pow_mem m k⟩, rfl⟩) (subset_span ⟨1, map_one _⟩), ud c _ (pow_mem m k)⟩))
    (wp_st _ c1 c2 (su c)) (fun a x b y => (span_le (p := (ul (ρ c) Z.j.range).comap (LinearMap.mulRight ℂ_[p] b - LinearMap.mulLeft ℂ_[p] b))).2 (by
      rintro _ ⟨e, m, rfl⟩; exact wp_st _ (cd c e m) (cd c _ (inv_mem m)) st b y) x) (uu c) (π c) (toLin' (lm p (bc (μ c s)))) (fun κ x => (exists_map_eq_natCast_of_mem_spectrum (tμ c) φ (r c) κ x).imp fun _ => Eq.symm)
    (wp_pi _ c1 c2 (su c) (baseChangeMatrixRep (μ c)) (logarithmConverges_baseChangeMatrixRep (rμ c).1 (rμ c).2.1 (sm I hI s hs)) (π c) (eq c)) fun a => (kπ c a).1)
  refine ⟨L, fun κ x => (gL κ x).imp fun _ => Eq.symm, ?_⟩
  rintro _ ⟨e, m, rfl⟩
  have nU : U.Normal := ⟨fun u x g => o.2 (MulAut.conj g) (show Continuous fun y => g * y * g⁻¹ by fun_prop) u x⟩
  obtain ⟨d, hd⟩ := Y.pro ⟨U, o.1⟩
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_le (p := span ℂ_[p] (Set.range fun q : U => lm p (bc (ρ c (Z.j q)⁻¹))))).2 (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (wp_pow (cj _ ⟨q, rfl⟩) d) (smul_mem _ _ (subset_span ⟨⟨_, inv_mem (U.pow_index_mem q)⟩, congrArg (lm p) ?_⟩))
    rw [← map_pow, ← map_pow, ← map_inv, inv_inv, ← hd]; rfl) (hL _ (subset_span ⟨e⁻¹, inv_mem m, rfl⟩)))
  refine ⟨b, fun f f1 f2 f3 => ?_⟩
  obtain ⟨x, rfl⟩ : f ∈ LinearMap.range (lgF (ψ c)) := w c ▸ ⟨logarithmCondition_mono ⟨f1, f3⟩ le_rfl c.le_succ, f2⟩
  rw [foldr_bracket_sub_smul_apply_eq_aeval (lgF (ψ c)) (fun x => (ac c e x).2 (sd _ (inv_mem m))) (fun x => wp_inv (baseChangeMatrixRep (ρ c)) c1 c2 ▸ (ac c s x).2 (sm _ hI _ (inv_mem hs))), ← hb]
  refine (map_finsuppSum (lgF (ψ c) ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip x) b _).trans (Finsupp.sum_congr fun q _ => (map_smul ..).trans (congrArg (_ • ·) ?_))
  exact k_j Z q.1 ▸ (ac c (Z.j q) x).2 (sj _ (inv_mem ⟨_, rfl⟩))
end ProPGrothendieck.SO.F
