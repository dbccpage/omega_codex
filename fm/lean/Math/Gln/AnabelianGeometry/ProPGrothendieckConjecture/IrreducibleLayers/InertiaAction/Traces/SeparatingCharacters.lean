import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Assembly.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Lemmas.ClosedSurfaceCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.PermutationOfCusps

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem exists_interpolation_basis_points {K Y : Type} [Field K] (S : Submodule K (Y → K)) [FiniteDimensional K S] : ∃ (m : ℕ) (s : Fin m → Y → K) (y : Fin m → Y), (∀ i, s i ∈ S) ∧ (∀ i k, s i (y k) = if i = k then 1 else 0) ∧
    ∀ f ∈ S, ∀ x, f x = ∑ i, f (y i) * s i x := by
  let ev : Y → Dual K S := fun y => LinearMap.proj y ∘ₗ S.subtype
  obtain ⟨f, f1, f2, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range ev)
  choose y hy using f1
  let b := Basis.mk f3 (f2.trans (Submodule.span_eq_top_of_ne_zero fun z h => by_contra fun n => h (Subtype.ext (funext fun x => by_contra fun o => n ⟨_, ⟨x, rfl⟩, o⟩)))).ge
  let s := b.dualBasis.map (evalEquiv K S).symm
  have r : ∀ (v : S) i, s.repr v i = v.1 (y i) := fun v i => by simp [s, b, ← hy, ev]
  refine ⟨_, fun i => s i, y, fun i => (s i).2, fun i k => (r (s i) k).symm.trans (by rw [Basis.repr_self, Finsupp.single_apply]), fun v m x => ?_⟩
  simpa [r] using (congrArg (fun w : S => w.1 x) (s.sum_repr ⟨v, m⟩)).symm
theorem exists_continuous_matrix_rep_ker_fixes {p : ℕ} [Fact p.Prime] {E F : Type} [Group E] [TopologicalSpace E] [Pf E] [Group F] [TopologicalSpace F] (κ : E →* MulAut F) (c : ∀ y, Continuous (κ · y)) (S : Submodule ℚ_[p] (F → ℚ_[p]))
    [FiniteDimensional ℚ_[p] S] (a : ∀ f ∈ S, Continuous f) (b : ∀ᶠ e in 𝓝 1, ∀ f ∈ S, f ∘ κ e ∈ S) :
    ∃ (m : ℕ) (U : OpenSubgroup E) (τ : U →* Matrix (Fin m) (Fin m) ℚ_[p]), Continuous τ ∧ ∀ e, τ e = 1 → ∀ f ∈ S, ∀ x, f (κ e x) = f x := by
  obtain ⟨m, s, y, s1, s2, s3⟩ := exists_interpolation_basis_points S
  obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 b
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v2 v3
  refine ⟨m, U.toOpenSubgroup, ⟨⟨fun e => of fun k i => s k (κ e (y i)), Matrix.ext fun k i => by simp [s2, one_apply]⟩, fun e e' => Matrix.ext fun k i => ?_⟩,
    continuous_matrix fun k i => (a _ (s1 k)).comp ((c _).comp continuous_subtype_val), fun e h f o x => ?_⟩
  · simpa [mul_apply] using s3 _ (v1 (u e.2) _ (s1 k)) (κ e' (y i))
  · have k : ∀ k i, s k (κ e (y i)) = s k (y i) := fun k i => (congrFun₂ h k i).trans (by rw [s2, one_apply])
    rw [show f (κ e x) = _ from s3 _ (v1 (u e.2) _ o) x, s3 f o x]
    exact Finset.sum_congr rfl fun i _ => by rw [Function.comp_apply, s3 f o (κ e _), s3 f o (y i)]; simp only [k]
theorem eventually_fixed_pow_of_fixed_pow_succ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : ℕ) (A : End K V) : ∀ᶠ n in atTop, ∀ v, (A ^ p ^ (n + 1)) v = v → (A ^ p ^ n) v = v := by
  obtain ⟨a, h⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian K V) ⟨fun n => LinearMap.eqLocus (A ^ p ^ n) 1, monotone_nat_of_le_succ fun n v (o : _ = v) => show _ = v by
    rw [pow_succ, pow_mul, End.pow_apply]; exact Function.iterate_fixed o p⟩
  exact eventually_atTop.2 ⟨a, fun n o v k => ((h _ (o.trans n.le_succ)).symm.trans (h n o)).le k⟩
theorem eventually_isUnit_rootOfUnity_smul_sub_one {K B ι : Type} [Field K] [CommRing B] [Algebra K B] [Module.Finite K B] [Fintype ι] [DecidableEq ι] (p : ℕ) (r : Matrix ι ι B) :
    ∀ᶠ n in atTop, ∀ ω : K, ω ^ p ^ (n + 1) = 1 → ω ^ p ^ n ≠ 1 → IsUnit (ω • r - 1) := (eventually_fixed_pow_of_fixed_pow_succ p (Algebra.lmul K _ r)).mono fun n h ω a b => by
  obtain ⟨v, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (Algebra.lmul K _ (ω • r - 1))).2 fun v (o : _ * v = 0) => by
    rw [sub_mul, one_mul, sub_eq_zero] at o
    have k : ∀ j : ℕ, ω ^ j • (Algebra.lmul K _ r ^ j) v = v := fun j => by
      rw [← LinearMap.smul_apply, ← _root_.smul_pow, ← map_smul, End.pow_apply]; exact Function.iterate_fixed (f := Algebra.lmul K _ (ω • r)) o j
    have := k (p ^ n)
    rw [h v (by simpa [a] using k (p ^ (n + 1))), ← sub_eq_zero] at this
    nth_rw 2 [← one_smul K v] at this
    exact (smul_eq_zero_iff_right (sub_ne_zero.2 b)).1 ((sub_smul ..).trans this)) 1
  exact .of_mul_eq_one v e
theorem exists_eigenvector_mod_ne_one {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] (T : End K V) {N A : Submodule K V} (n : N ≤ N.comap T) (a : A ≤ A.comap T) {P : K[X]} (s : P.Separable) {f : V} (m : f ∈ A)
    (h : aeval T P f ∈ N) (o : T f - f ∉ N) : ∃ β ≠ (1 : K), ∃ g ∈ A, g ∉ N ∧ T g - β • g ∈ N := by
  have k : ∀ P : K[X], P.eval 1 ≠ 0 → ∀ f ∈ A, f ∉ N → aeval T P f ∈ N → ∃ β ≠ (1 : K), ∃ g ∈ A, g ∉ N ∧ T g - β • g ∈ N := fun P => by
    have hf : P.Splits := IsAlgClosed.splits _
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact fun e f _ o h => (o ((N.smul_mem_iff (by simpa using e)).1 (by simpa using h))).elim
      · exact fun e f m o h => ⟨-a, fun u => e (by simp [← u]), f, m, o, by simpa using h⟩
    | one => exact fun _ f _ o h => (o (by simpa using h)).elim
    | mul P Q _ _ i j =>
      intro e f m o h
      rw [eval_mul] at e
      by_cases c : aeval T Q f ∈ N
      · exact j (right_ne_zero_of_mul e) f m o c
      · exact i (left_ne_zero_of_mul e) _ (aeval_apply_smul_mem_of_le_comap m Q T a) c (by simpa using h)
  have u : ∀ Q : K[X], aeval T Q (T f - f) = aeval T ((X - C 1) * Q) f := fun Q => by rw [mul_comm]; simp
  by_cases e : P.eval 1 = 0
  · obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 e
    exact k Q (fun z => not_isUnit_X_sub_C 1 (s.squarefree _ (mul_dvd_mul_left _ (dvd_iff_isRoot.2 z)))) _ (sub_mem (a m) m) o (u Q ▸ h)
  · exact k P e _ (sub_mem (a m) m) o (by rw [u]; simpa using sub_mem (show T _ ∈ N from n h) h)
theorem trace_eq_of_bases_mod_submodule {B V : Type} [CommRing B] [AddCommGroup V] [Module B V] (N : Submodule B V) (v : V →ₗ[B] V) (n : N ≤ N.comap v) {r r' : ℕ} {c : Fin r → V} {c' : Fin r' → V} {J : Matrix _ _ B} {J' : Matrix _ _ B}
    (a : ∀ i, v (c i) - ∑ k, J k i • c k ∈ N) (a' : ∀ i, v (c' i) - ∑ k, J' k i • c' k ∈ N) (b : ∀ i, ∃ w : _ → B, c' i - ∑ k, w k • c k ∈ N) (b' : ∀ i, ∃ w : _ → B, c i - ∑ k, w k • c' k ∈ N)
    (d : ∀ w : _ → B, ∑ k, w k • c k ∈ N → w = 0) (d' : ∀ w : _ → B, ∑ k, w k • c' k ∈ N → w = 0) : J.trace = J'.trace := by
  choose P b using b
  choose Q b' using b'
  let φ {r} (c : Fin r → V) := N.mkQ ∘ₗ Fintype.linearCombination B c
  have k : ∀ {r r'} {c : Fin r → V} {c' : Fin r' → V} (u : V →ₗ[B] V) (h : N ≤ N.comap u) (A : Matrix _ _ B), (∀ i, u (c' i) - ∑ k, A k i • c k ∈ N) → ∀ w, N.mapQ N u h (φ c' w) = φ c (A *ᵥ w) :=
    fun {r r' c c'} u h A o => LinearMap.congr_fun (f := N.mapQ N u h ∘ₗ φ c') (g := φ c ∘ₗ toLin' A) ((Pi.basisFun B _).ext fun i => (Submodule.Quotient.eq N).2 (by
      simpa [Fintype.linearCombination_apply, Pi.single_apply] using o i))
  have j : ∀ {r} {c : Fin r → V}, (∀ w : _ → B, ∑ k, w k • c k ∈ N → w = 0) → Function.Injective (φ c) := fun h => (injective_iff_map_eq_zero _).2 fun w o => h w ((Submodule.Quotient.mk_eq_zero N).1 o)
  have e1 := k .id le_rfl (of P)ᵀ b
  have e2 := k .id le_rfl (of Q)ᵀ b'
  simp only [Submodule.mapQ_id, LinearMap.id_apply] at e1 e2
  have e3 : (of P)ᵀ * (of Q)ᵀ = 1 := toLin'.injective (LinearMap.ext fun w => j d (by simp only [toLin'_apply, ← mulVec_mulVec, ← e1, ← e2, one_mulVec]))
  have e4 : J' = (of Q)ᵀ * (J * (of P)ᵀ) := toLin'.injective (LinearMap.ext fun w => j d' (by simp only [toLin'_apply, ← mulVec_mulVec]; rw [← e2, ← k v n J a, ← e1, k v n J' a']))
  rw [e4, trace_mul_comm, Matrix.mul_assoc, e3, Matrix.mul_one]
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]
theorem exists_injective_zmod_character_range_roots_of_unity (k : ℕ) : ∃ φ : Multiplicative (ZMod (p ^ k)) →* ℂ_[p], Function.Injective φ ∧ ∀ z, z ^ p ^ k = 1 ↔ z ∈ Set.range φ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero ((p ^ k : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ω, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  refine ⟨(AddChar.zmodChar _ h.1).toMonoidHom, fun a b e => ZMod.val_injective _ (h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e), fun z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨i, -, e⟩ := h.eq_pow_of_pow_eq_one o
    exact ⟨ofAdd i, (AddChar.zmodChar_apply' h.1 i).trans e⟩
  · rintro ⟨a, rfl⟩
    exact (pow_right_comm ..).trans (by rw [h.1, one_pow])
theorem locallyConstant_character_factors_padic_homs {h k : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p h k G) (ψ : G →* ℂ_[p]) (lc : IsLocallyConstant ψ) : (∃ N, ∀ x, ψ x ^ p ^ N = 1) ∧ ∀ x y, (∀ l : G →ₜ* Multiplicative ℤ_[p], l x = l y) → ψ x = ψ y := by
  classical
  obtain ⟨N, hN⟩ := S.pro ⟨ψ.ker, lc {1}⟩
  have a : ∀ x, ψ x ^ p ^ N = 1 := fun x => by rw [← map_pow, ← hN]; exact ψ.ker.pow_index_mem x
  refine ⟨⟨N, a⟩, fun x y o => ?_⟩
  obtain ⟨φ, f1, f2⟩ := exists_injective_zmod_character_range_roots_of_unity (p := p) N
  choose t ht using fun x => (f2 _).1 (a x)
  let t' : G →* Multiplicative (ZMod (p ^ N)) := .mk' t fun x y => f1 (by rw [map_mul, ht, ht, ht, map_mul])
  let π : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ N)) := (PadicInt.toZModPow N).toAddMonoidHom.toMultiplicative
  choose s hs using show Function.Surjective π from ZMod.ringHom_surjective (PadicInt.toZModPow N)
  obtain ⟨δ, d1, d2⟩ : ∃ δ : Fin k → Multiplicative ℤ_[p], ∏ i, s (t (S.c i (ofAdd 1))) * δ i = 1 ∧ ∀ i, π (δ i) = 1 := by
    rcases k with _ | k
    · exact ⟨1, by simp, by simp⟩
    refine ⟨Pi.mulSingle 0 (∏ i, s (t (S.c i (ofAdd 1))))⁻¹, by simp [Finset.prod_mul_distrib], fun i => ?_⟩
    rw [Pi.apply_mulSingle (fun _ => π) fun _ => map_one π, map_inv, map_prod]
    simp only [hs]
    rw [show ∏ i, t (S.c i (ofAdd 1)) = 1 from (OrbifoldSurfaceGroup.map_rel_eq_prod_of_commGroup t' ..).symm.trans (by rw [S.one, map_one])]
    simp
  have := (CuspidalExtension.padicPowersInProPGroups_holds p).1
  obtain ⟨l, ⟨a1, a2, a3⟩, -⟩ := CuspidalExtension.surfaceUniversalProperty_holds p _ _ G S (Multiplicative ℤ_[p]) (CuspidalExtension.padicPowersInProPGroups_holds p).2.1 (fun i => s (t (S.a i))) (fun i => s (t (S.b i))) (fun i => s (t (S.c i (ofAdd 1))) * δ i) ((OrbifoldSurfaceGroup.map_rel_eq_prod_of_commGroup (.id _) ..).trans d1)
  have e := CuspidalExtension.locallyConstant_hom_ext_of_dense_closure S.dense (π.comp l.toMonoidHom) t' ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ N).comp_continuous (continuous_toAdd.comp l.continuous)) (.desc _ φ (by rwa [show φ ∘ t' = ψ from funext ht]) f1) (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [(congrArg π (a1 i)).trans (hs _), (congrArg π (a2 i)).trans (hs _), (congrArg π (a3 i)).trans (by rw [map_mul, hs, d2, mul_one]; rfl)])
  rw [← ht, ← ht]
  exact congrArg φ ((DFunLike.congr_fun e x).symm.trans ((congrArg π (o l)).trans (DFunLike.congr_fun e y)))
omit [TopologicalSpace G] [Pf G] in
theorem norm_eq_one_of_pow_eq_one₄ {k : ℕ} {ψ : G →* ℂ_[p]} (h : ψ ^ p ^ k = 1) (x : G) : ‖ψ x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k hp.out.ne_zero)).1 (by rw [← norm_pow, show ψ x ^ p ^ k = 1 from DFunLike.congr_fun h x, norm_one])
theorem exists_character_combination_vanishing_on (k : ℕ) (q : G) {K : Set G} (c : IsClosed K) (h : ∀ y ∈ K, ∃ ψ : G →* ℂ_[p], (IsLocallyConstant ψ ∧ ψ ^ p ^ k = 1) ∧ ψ q ≠ ψ y) :
    ∃ w ∈ Submodule.span ℂ_[p] ((⇑) '' {ψ : G →* ℂ_[p] | IsLocallyConstant ψ ∧ ψ ^ p ^ k = 1}), w q ≠ 0 ∧ (∀ z, ‖w z‖ ≤ 1) ∧ ∀ z ∈ K, w z = 0 := by
  have o : (1 : G → ℂ_[p]) ∈ Submodule.span ℂ_[p] ((⇑) '' {ψ : G →* ℂ_[p] | IsLocallyConstant ψ ∧ ψ ^ p ^ k = 1}) := Submodule.subset_span ⟨1, ⟨.const _, one_pow _⟩, rfl⟩
  refine c.isCompact.induction_on ⟨1, o, by simp⟩ (fun s t l ⟨w, a, b, c, d⟩ => ⟨w, a, b, c, fun z m => d z (l m)⟩) (fun s t ⟨w, a, b, c, d⟩ ⟨w', a', b', c', d'⟩ => ⟨w * w', ?_, mul_ne_zero b b',
    fun z => (norm_mul ..).trans_le (mul_le_one₀ (c z) (norm_nonneg _) (c' z)), fun z m => mul_eq_zero.2 (m.imp (d z) (d' z))⟩) fun y m => ?_
  · refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_)) (Submodule.mul_mem_mul a a')
    rintro _ ⟨_, ⟨ψ, u, rfl⟩, _, ⟨φ, v, rfl⟩, rfl⟩
    exact ⟨ψ * φ, ⟨u.1.mul v.1, by rw [mul_pow, u.2, v.2, mul_one]⟩, rfl⟩
  · obtain ⟨ψ, u, v⟩ := h y m
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (u.1.eventually_eq y), ψ + -ψ y • 1, add_mem (Submodule.subset_span ⟨ψ, u, rfl⟩) (Submodule.smul_mem _ _ o), by simpa [add_neg_eq_zero] using v,
      fun z => (IsUltrametricDist.norm_add_le_max ..).trans (by simp [norm_eq_one_of_pow_eq_one₄ u.2]), fun z (e : ψ z = ψ y) => by simp [e]⟩
end ProPGrothendieck.IR.J2
