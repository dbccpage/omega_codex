import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Kronecker Topology
section
variable {R K : Type} [CommRing R] [Field K] {r : ℕ} (q : ℕ)
def b1_D (M : Matrix (Fin r) (Fin r) R) : R := (∑ j ∈ Finset.range q, (M ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) ^ j * ((1 : Matrix (Fin r) (Fin r) R) ⊗ₖ M) ^ (q - 1 - j)).det
theorem b1_map (f : R →+* K) (M : Matrix (Fin r) (Fin r) R) : f (b1_D q M) = b1_D q (M.map f) := by
  have a : f.mapMatrix (M ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) = M.map f ⊗ₖ 1 := by ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.one_apply, apply_ite f]
  have b : f.mapMatrix ((1 : Matrix (Fin r) (Fin r) R) ⊗ₖ M) = 1 ⊗ₖ M.map f := by ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.one_apply, apply_ite f]
  simp only [b1_D, RingHom.map_det, map_sum, map_mul, map_pow, a, b]
theorem b1_pow (A B : Matrix (Fin r) (Fin r) R) : (A ⊗ₖ B) ^ q = (A ^ q) ⊗ₖ (B ^ q) := by
  induction q with
  | zero => simp
  | succ q t => rw [pow_succ, pow_succ, pow_succ, t, Matrix.mul_kronecker_mul]
theorem b1_one [CharZero K] {c : K} (h : c ≠ 0) : b1_D (q + 1) (c • 1 : Matrix (Fin r) (Fin r) K) ≠ 0 := by
  rw [b1_D, Matrix.smul_kronecker, Matrix.kronecker_smul, geom_sum₂_self, Matrix.one_kronecker_one, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, Matrix.det_smul, Matrix.det_pow, Matrix.det_smul, Matrix.det_one]
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 q.succ_ne_zero)) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h) one_ne_zero))
theorem b1_sc {M : Matrix (Fin r) (Fin r) K} {s : K} (h : M ^ q = s • 1) (d : b1_D q M ≠ 0) (i j k) : M i j = (1 : Matrix _ _ K) i j * M k k := by
  have c : Commute (M ⊗ₖ (1 : Matrix (Fin r) (Fin r) K)) (1 ⊗ₖ M) := by
    rw [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  have := c.geom_sum₂_mul q
  rw [b1_pow q, b1_pow q, h, one_pow, Matrix.smul_kronecker, Matrix.kronecker_smul, sub_self, ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit d)).mul_right_eq_zero, sub_eq_zero] at this
  simpa using congrFun (congrFun this (i, k)) (j, k)
theorem b1_con [TopologicalSpace R] [IsTopologicalRing R] : Continuous (b1_D q : Matrix (Fin r) (Fin r) R → R) := by
  refine Continuous.matrix_det (continuous_finsetSum _ fun j _ => (Continuous.pow ?_ _).mul (Continuous.pow ?_ _)) <;>
    exact continuous_matrix fun a b => by simp only [Matrix.kroneckerMap_apply]; fun_prop
theorem b1_alg {T : Type} (L : Subalgebra K (T → K)) [IsDomain L] (a : Matrix (Fin r) (Fin r) L) (h : ∀ t, ∃ s : K, a.map (·.1 t) ^ q = s • 1) {t₀} (d : b1_D q (a.map (·.1 t₀)) ≠ 0) (k t) :
    a.map (·.1 t) = (a k k).1 t • 1 := by
  have e : ∀ t, (b1_D q a).1 t = b1_D q (a.map (·.1 t)) := fun t => b1_map q ((Pi.evalRingHom _ t).comp L.val.toRingHom) a
  ext i j
  have : b1_D q a * (a i j - (1 : Matrix _ _ K) i j • a k k) = 0 := Subtype.ext (funext fun t => by
    change (b1_D q a).1 t * ((a i j).1 t - _ * (a k k).1 t) = 0
    rw [e, mul_eq_zero, or_iff_not_imp_left]
    exact fun n => sub_eq_zero.2 (b1_sc q (h t).choose_spec n i j k))
  have := congrFun (congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left fun z => d (by rw [← e, z]; rfl)))) t
  exact this.trans (mul_comm _ _)
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] {O : Subgroup Q} {h r : ℕ} {x : Ix h → Q} {i : Ix h} {e : Fin r → Ix h} {n : MulAut Q}
  (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e)
include H
omit [IsTopologicalGroup Q] in
theorem b1_inv (t : IsTrivialOnHoms p O n) : IsTrivialOnHoms p O n⁻¹ := ⟨dp_sym t.1, fun l z u m => by
  simpa using (t.2 l z (n⁻¹ u) ((H.ch n t.1 _).1 (by simpa using m))).symm⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem isTrivialOnHoms_pow (t : IsTrivialOnHoms p O n) (q : ℕ) : IsTrivialOnHoms p O (n ^ q) := by
  induction q with
  | zero => exact ⟨continuous_id, fun _ _ _ _ => rfl⟩
  | succ q k => rw [pow_succ]; exact ⟨k.1.comp t.1, fun l z u m => (k.2 l z _ ((H.ch n t.1 u).2 m)).trans (t.2 l z u m)⟩
include en
omit [IsTopologicalGroup Q] in
theorem b1_mp (t : IsTrivialOnHoms p O n) (ψ : CharacterSpace₂ p O) (q : ℕ) : ∃ s : ℂ_[p], my O x i e n ψ.1 ^ (q + 1) = s • my O x i e (n ^ (q + 1)) ψ.1 := by
  induction q with
  | zero => exact ⟨1, by simp⟩
  | succ q k =>
    obtain ⟨s, k⟩ := k
    have := actionMatrix_mul_eq_smul_actionMatrix H.U en H.ch (isTrivialOnHoms_pow H t (q + 1)).1 t.1 (dp_sym t.1) ψ.2.1
    rw [character_comp_eq_of_tv H (isTrivialOnHoms_pow H t _)] at this
    exact ⟨_, by rw [pow_succ, k, smul_mul_assoc, this, smul_smul, ← pow_succ]⟩
omit [IsTopologicalGroup Q] in
theorem actionMatrix_inv_scalar_of_isTrivialOnHoms (t : IsTrivialOnHoms p O n) (sc : ActsByScalars p O n) (ψ : CharacterSpace₂ p O) : ∃ s : ℂ_[p], my O x i e n⁻¹ ψ.1 = s • 1 := by
  obtain ⟨s, k⟩ := sc ψ
  refine ⟨_, Eq.trans ?_ ((congrArg (s • ·) (actionMatrix_one_eq_smul_one H.U en ψ.2.1)).trans (smul_smul _ _ _))⟩
  ext j l
  obtain ⟨b, k⟩ := k _ (H.U.k ψ.2.1 i (e l))
  have f : ∀ a, kc O x i ψ.1 (e l) (n (x a)) = s * kc O x i ψ.1 (e l) (x a) + b * (ψ.1 (x a) - 1) := fun a => eq_add_of_sub_eq' (k _ (H.U.m a))
  rw [Matrix.smul_apply, my_apply, my_apply, character_comp_eq_of_tv H (b1_inv H t)]
  change signedCocycleCoordinates x i e ψ.1 (kc O x i ψ.1 (e l) ∘ n) j = s * signedCocycleCoordinates x i e ψ.1 (kc O x i ψ.1 (e l)) j
  simp only [signedCocycleCoordinates, Function.comp_apply, f]
  ring
theorem b1_main [TotallyDisconnectedSpace Q] (o : IsOpen (O : Set Q)) (r1 : 1 ≤ r) (q : ℕ) : ∃ N : OpenSubgroup Q, ∀ n : MulAut Q, (∀ u, u⁻¹ * n u ∈ N) → IsTrivialOnHoms p O n → ActsByScalars p O (n ^ (q + 1)) → ActsByScalars p O n := by
  have := H.dm
  have ex : ∀ a : Ix h, ∃ k, k ≠ a ∧ k ≠ a.swap := fun a => by
    by_contra! n
    have k := (en.2 _).1 ⟨⟨0, r1⟩, rfl⟩
    by_cases c : i = a
    · exact k.2 (c ▸ n _ (c ▸ k.1))
    · have := n _ c
      subst this
      exact k.1 (n _ (by simpa using k.2))
  obtain ⟨ξ, d⟩ := H.d
  let M : (Ix h → Q) → Matrix (Fin r) (Fin r) ℂ_[p] := fun y j l => symplecticIndexSign (e j) * ((ξ.1 (x i) - 1) * kc O x i ξ.1 (e l) (x (e j).swap * y (e j).swap) - kc O x i ξ.1 (e l) (x i * y i) * (ξ.1 (x (e j).swap) - 1))
  have m : ∀ n, IsTrivialOnHoms p O n → M (fun a => (x a)⁻¹ * n (x a)) = my O x i e n⁻¹ ξ.1 := fun n t => by
    ext j l
    rw [my_apply, character_comp_eq_of_tv H (b1_inv H t)]
    simp only [M, mul_inv_cancel_left]
    rfl
  have c : ∀ l a, ContinuousAt (fun y : Ix h → Q => kc O x i ξ.1 l (x a * y a)) 1 := fun l a =>
    ContinuousAt.comp (f := fun y : Ix h → Q => x a * y a) ((H.U.k ξ.2.1 i l).2.1.continuousAt (o.mem_nhds (by simpa using H.U.m a))) (continuous_const.mul (continuous_apply a)).continuousAt
  have c : ContinuousAt M 1 := continuousAt_pi.2 fun j => continuousAt_pi.2 fun l => continuousAt_const.mul ((continuousAt_const.mul (c _ _)).sub ((c _ _).mul continuousAt_const))
  clear_value M
  have := ((b1_con (q + 1)).continuousAt.comp c).eventually_ne (y := 0) (by
    have := m 1 ⟨continuous_id, fun _ _ _ _ => rfl⟩
    rw [inv_one, actionMatrix_one_eq_smul_one H.U en ξ.2.1, show (fun a => (x a)⁻¹ * (1 : MulAut Q) (x a)) = 1 from funext fun a => inv_mul_cancel _] at this
    rw [Function.comp_apply, this]
    exact b1_one q (pow_ne_zero _ (sub_ne_zero.2 d)))
  rw [nhds_pi] at this
  obtain ⟨I, -, U, u, v⟩ := mem_pi.1 this
  replace v : ∀ y, y ∈ I.pi U → b1_D (q + 1) (M y) ≠ 0 := fun y k => v k
  obtain ⟨V, a, b, w⟩ := mem_nhds_iff.1 (iInter_mem.2 u : ⋂ a, U a ∈ 𝓝 (1 : Q))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b w
  refine ⟨N.toOpenSubgroup, fun n k t s => isContinuousActionFixing_of_scalar_off_wall H ex t fun ψ z => ?_⟩
  have t' := b1_inv H t
  obtain ⟨g, hg⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H t'
  refine ⟨_, fun c y => coboundary_sub_smul_of_actionMatrix_scalar H.U en H.ch t'.1 t.1 (character_comp_eq_of_tv H t' ψ) z ((hg ψ).symm.trans (b1_alg (q + 1) _ g (fun ψ => ?_) (t₀ := ξ) ?_ ⟨0, r1⟩ ψ)) y⟩
  · obtain ⟨f, k⟩ := b1_mp H en t' ψ q
    obtain ⟨f', k'⟩ := actionMatrix_inv_scalar_of_isTrivialOnHoms H en (isTrivialOnHoms_pow H t _) s ψ
    exact ⟨_, by rw [hg, k, inv_pow, k', smul_smul]⟩
  · have := v (fun a => (x a)⁻¹ * n (x a)) fun j _ => Set.mem_iInter.1 (a (hN (k (x j)))) j
    rwa [m n t, ← hg] at this
end
theorem b1_holds : B1 := by
  intro p _ Y S O h x hs ch X A tg _ nb T f k
  by_contra! u
  obtain ⟨r, i, e, r1, en⟩ := exists_en_of_two_le hs.2.choose_spec.2.1
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  obtain ⟨N, hN⟩ := b1_main (analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S O h x hs ch X A i j).1) i) en hs.1 r1 q
  obtain ⟨-, g1, g2, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  obtain ⟨T', f', g⟩ := (g2 N).1
  refine nb ⟨T ∪ T', f.union f', fun s m κ a t => ?_⟩
  obtain ⟨κ', b, c⟩ := g s (mem_fixing_union_iff₂.1 m).2
  obtain rfl := g1 s κ κ' a b
  have := (u κ ⟨s, (mem_fixing_union_iff₂.1 m).1, a⟩ t).2
  rw [hq] at this
  exact hN κ c t this
end ProPGrothendieck.HyperbolicCurves
