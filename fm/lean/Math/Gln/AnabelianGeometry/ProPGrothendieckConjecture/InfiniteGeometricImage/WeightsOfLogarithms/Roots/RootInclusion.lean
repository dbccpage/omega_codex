import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.SO.F
open ProPGrothendieck.IR Module
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O B B' : Subgroup Y.Q} {k : MulAut Y.Q}
def tfE {V : Type} [Group V] [TopologicalSpace V] (ψ : V →* ℂ_[p]) (k' : V → V) (μ : ℂ_[p]) : Prop := ∃ c ∈ ContinuousTwistedCocycles ψ, c ∉ TwistedCoboundaries ψ ∧ ∃ b, ∀ y, c (k' y) = μ * c y + b * (ψ y - 1)
theorem finite_cocycles_of_continuous_character (o : IsOpen (U : Set Y.Q)) {ψ : U →* ℂ_[p]} (c : Continuous ψ) : Module.Finite ℂ_[p] (ContinuousTwistedCocycles ψ) := by
  obtain ⟨g, x, χ, uv⟩ := SO.U.u_as' universalStatement_holds Y U o
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  refine .of_injective (LinearMap.funLeft _ _ x ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun d z => Subtype.ext (funext fun y => ?_))
  obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 d.2
  have d1 : d.1 1 = 0 := by simpa using c2 1 1
  exact SurfaceGroupOuterActions.M.mk_dense (fun N a _ => let ⟨m, e⟩ := Y.pro ⟨N.map U.subtype, o.isOpenMap_subtype_val _ a⟩; ((Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans e))).imp fun _ => And.right) uv.2.1 ⟨⟨⟨{y | d.1 y = 0}, fun {a b} (u : _ = _) (v : _ = _) => show _ = _ by rw [c2, u, v]; simp⟩, d1⟩, fun {a} (u : _ = _) => by simpa [u, d1] using (c2 a⁻¹ a).symm⟩
    (isClosed_eq c1 continuous_const) (by rintro (i | i) <;> exact congrFun z _) y
theorem tfE_iff_exists_eq_apply (o : IsOpen (U : Set Y.Q)) (kb : Kb U k B) {r} {t : Fin r → U} (rt : SO.U.HasRootsOnCharacters U k B t) {k' : U → U} (e : ∀ y, (k' y : Y.Q) = k y) {ψ : U →* ℂ_[p]} (c : Continuous ψ) (n : ψ ≠ 1) (z : B.subgroupOf U ≤ ψ.ker) (μ) : tfE ψ k' μ ↔ ∃ i, μ = ψ (t i) := by
  have := finite_cocycles_of_continuous_character o c
  have f : ∀ y, ψ (k' y) = ψ y := fun y => by
    have : ψ (k' y * y⁻¹) = 1 := z (show (k' y : Y.Q) * y⁻¹ ∈ B from e y ▸ (kb.2 y).2 y.2)
    rw [← one_mul (ψ y), ← this, ← map_mul, inv_mul_cancel_right]
  let R : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (LinearMap.funLeft _ _ k').restrict fun d a => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 a).1.comp (continuous_induced_rng.2 ((kb.1.comp continuous_subtype_val).congr fun y => (e y).symm)), fun u v =>
    (congrArg d (Subtype.ext (by simp [e]) : k' (u * v) = k' u * k' v)).trans (((mem_Zc_iff_continuous_cocycle.1 a).2 _ _).trans (by rw [f]; rfl))⟩
  let N := (TwistedCoboundaries ψ).submoduleOf (ContinuousTwistedCocycles ψ)
  let A : End ℂ_[p] (IR.TwistedFirstCohomology ψ) := N.mapQ N R fun d a => (Submodule.mem_span_singleton.1 a).elim fun s h => Submodule.mem_span_singleton.2 ⟨s, funext fun y => Eq.trans (by simp [f]) (congrFun h (k' y))⟩
  have := rt k' ψ A μ e c n z fun d => ⟨R d, rfl, rfl⟩
  refine Iff.trans ?_ ((LinearMap.det_eq_zero_iff_ker_ne_bot.symm.trans (this ▸ Finset.prod_eq_zero_iff)).trans (by simp [sub_eq_zero]))
  rw [Submodule.ne_bot_iff, N.mkQ_surjective.exists]
  have q : ∀ d : ContinuousTwistedCocycles ψ, N.mkQ d ∈ LinearMap.ker (μ • 1 - A) ↔ ∃ b, ∀ y, d.1 (k' y) = μ * d.1 y + b * (ψ y - 1) := fun d => (sub_eq_zero.trans (eq_comm.trans ((Submodule.Quotient.eq N (x := R d) (y := μ • d)).trans
    Submodule.mem_span_singleton))).trans (exists_congr fun b => funext_iff.trans (forall_congr' fun y => eq_sub_iff_add_eq'.trans eq_comm))
  exact ⟨fun ⟨d, a, b, h⟩ => ⟨⟨d, a⟩, (q _).2 h, mt (Submodule.Quotient.mk_eq_zero N).1 b⟩, fun ⟨d, a, b⟩ => ⟨d, d.2, mt (Submodule.Quotient.mk_eq_zero N).2 b, (q _).1 a⟩⟩
theorem exists_continuous_character_separating_finset₂ (o : IsOpen (U : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) (F : Finset U) : ∃ ψ : U →* ℂ_[p], Continuous ψ ∧ B.subgroupOf U ≤ ψ.ker ∧ ∀ y ∈ F, ψ y = 1 → y.1 ∈ B := by
  let W : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := ⟨⟨⟨{l | IsZeroExtendedHom U l ∧ ∀ b ∈ B, l b = 0}, fun ⟨a, c⟩ ⟨b, d⟩ => ⟨⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, b.2.2 x m y n, add_add_add_comm]⟩,
    fun x m => by simp [c x m, d x m]⟩⟩, ⟨continuous_const, by simp, by simp⟩, by simp⟩, fun t _ ⟨a, c⟩ => ⟨⟨a.1.const_smul t, fun x m => by simp [a.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, mul_add]⟩, fun x m => by simp [c x m]⟩⟩
  obtain ⟨l, ⟨a, b⟩, d⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists W (fun y : {y : F // y.1.1 ∉ B} => LinearMap.proj y.1.1.1) fun y => by_contra fun n =>
    y.2 ((st _).2 ⟨y.1.1.2, fun l a b => by_contra fun c => n ⟨l, ⟨a, b⟩, c⟩⟩)
  obtain ⟨M, m⟩ := isCompact_univ.exists_bound_of_continuousOn a.1.continuousOn
  have M0 : 0 < M + 1 := by linarith [(norm_nonneg _).trans (m 1 trivial)]
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))
  obtain ⟨s, s0, s1⟩ := NormedField.exists_norm_lt ℂ_[p] (div_pos p0 M0)
  have h : ∀ y, ‖s * l y‖ ≤ (p : ℝ)⁻¹ := fun y => by rw [norm_mul]; nlinarith [m y trivial, (lt_div_iff₀ M0).1 s1]
  have e := fun x y => (SenTheoryCharts.ex_holds₂ p ℂ_[p] Y.odd (by simp)).1 _ _ (h x) (h y)
  have l1 : l 1 = 0 := by simpa using a.2.2 1 U.one_mem 1 U.one_mem
  refine ⟨⟨⟨fun y => NormedSpace.exp (s * l y), by simp [l1]⟩, fun x y => (congrArg NormedSpace.exp (by rw [Subgroup.coe_mul, a.2.2 _ x.2 _ y.2, mul_add])).trans ((e x y).2.2 (.all _ _))⟩, continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2
    ((tendsto_iff_norm_sub_tendsto_zero.1 ((continuous_const.mul (a.1.comp continuous_subtype_val)).tendsto x)).congr fun y => (e y x).2.1.symm), fun y u => by simp [b y u], fun y u v => by_contra fun n => d ⟨⟨y, u⟩, n⟩ ?_⟩
  have := (e y 1).2.1
  rw [show NormedSpace.exp (s * l y) = 1 from v, l1] at this
  simpa [norm_pos_iff.1 s0] using this
theorem liesOverRationalPointOutside_inclusion (o : IsOpen (U : Set Y.Q)) (cr : IsOpenCharacteristicSubgroup O) (le : O ≤ U) (lb : B' ≤ B) (kb : Kb U k B) (kb' : Kb O k B') {N} (g : IsUnipotentLogarithm O k N) {r r'} {t : Fin r → U} (rt : SO.U.HasRootsOnCharacters U k B t) {t' : Fin r' → O} (rt' : SO.U.HasRootsOnCharacters O k B' t') (τ : O)
    (h : ∀ i, (t' i).1 * τ.1⁻¹ ∈ B') : SO.U.HasRootsOnCharacters U k B fun _ : Fin r => Subgroup.inclusion le τ := fun k' ψ A a e c n z on => (rt k' ψ A a e c n z on).trans (Finset.prod_congr rfl fun i _ => congrArg _ (by
  obtain ⟨d, d1, d2, b, d3⟩ := (tfE_iff_exists_eq_apply o kb rt e c n z _).2 ⟨i, rfl⟩
  obtain ⟨c1, c2⟩ := mem_Zc_iff_continuous_cocycle.1 d1
  let j := Subgroup.inclusion le
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  let k₀ : O → O := fun y => ⟨_, (kb'.2 y).1.2 y.2⟩
  have jk : ∀ y, d (j (k₀ y)) = ψ (t i) * d (j y) + b * (ψ (j y) - 1) := fun y => (congrArg d (Subtype.ext (e (j y)).symm)).trans (d3 _)
  have bd : ∀ u, ψ u ≠ 1 → ¬ ∀ y, d (u⁻¹ * y⁻¹ * u * y) = 0 := fun u a w => d2 (Submodule.mem_span_singleton.2 ⟨d u / (ψ u - 1), funext fun y => by
    have := c2 (y * u) (u⁻¹ * y⁻¹ * u * y)
    rw [w, show y * u * (u⁻¹ * y⁻¹ * u * y) = u * y by group, c2, c2] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 a)]
    linear_combination -this⟩)
  have cm : ∀ u y : U, ψ (u⁻¹ * y⁻¹ * u * y) = 1 := fun u y => by rw [map_mul, map_mul, map_mul, mul_right_comm (ψ u⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul, ← map_mul, inv_mul_cancel, map_one]
  by_cases w : ψ.comp j = 1
  · have w' : ∀ y, ψ (j y) = 1 := DFunLike.congr_fun w
    obtain ⟨u, a⟩ := DFunLike.ne_iff.1 n
    obtain ⟨y, v⟩ := not_forall.1 (bd u a)
    have := O.quotient_finite_of_isOpen cr.1
    generalize u⁻¹ * y⁻¹ * u * y = x, cm u y = f at v
    obtain ⟨m, m0, -, s⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite x
    have pw : ∀ m : ℕ, d (x ^ m) = m * d x := fun m => by
      induction m with
      | zero => simpa using c2 1 1
      | succ m i => rw [pow_succ', c2, i, f]; push_cast; ring
    rw [w', ← pow_one (ψ _)]
    exact SO.U.eigenvalue_pow_eq_one cr.1 (fun y => (kb'.2 y).1) ((pow_one k).symm ▸ g) (c := d ∘ j) (c1.comp cj) (fun u v => by simp [c2, w']) (fun y => (jk y).trans (by simp [w'])) (y := ⟨_, s⟩)
      ((pw m).trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') v))
  have z' : B'.subgroupOf O ≤ (ψ.comp j).ker := fun y m => z (lb m)
  obtain ⟨u, a⟩ := DFunLike.ne_iff.1 w
  obtain ⟨l, q⟩ := (tfE_iff_exists_eq_apply cr.1 kb' rt' (k' := k₀) (fun _ => rfl) (c.comp cj) w z' _).1 ⟨d ∘ j, mem_Zc_iff_continuous_cocycle.2 ⟨c1.comp cj, fun u v => by simp [c2]⟩, fun m => (Submodule.mem_span_singleton.1 m).elim fun s f => bd (j u) a fun y =>
    (congrFun f (u⁻¹ * ⟨_, cr.2 (MulAut.conj y.1⁻¹) ((continuous_const.mul continuous_id).mul continuous_const) u u.2⟩)).symm.trans (mul_eq_zero_of_right s (sub_eq_zero.2 ((congrArg ψ (Subtype.ext (by simp [j, mul_assoc]))).trans (cm (j u) y)))) ▸ congrArg d (Subtype.ext (by simp [j, mul_assoc])), b, jk⟩
  have : ψ.comp j (t' l * τ⁻¹) = 1 := z' (h l)
  rw [q, ← inv_mul_cancel_right (t' l) τ, map_mul, this, one_mul]; rfl))
end ProPGrothendieck.SO.F
