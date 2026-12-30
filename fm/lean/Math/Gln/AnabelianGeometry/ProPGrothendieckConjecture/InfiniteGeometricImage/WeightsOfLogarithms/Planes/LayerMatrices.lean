import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {h : ℕ} {z : Fin h ⊕ Fin h → U}
set_option maxHeartbeats 400000 in
theorem exists_layer_matrices_muBilinForm_skew (cr : IsOpenCharacteristicSubgroup U) (sf : IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)) : ∃ (φ : Fin h ⊕ Fin h → Y.Q → ℚ_[p]) (r A : MulAut Y.Q → Matrix _ _ ℚ_[p]), (∀ v : _ → ℂ_[p], IsZeroExtendedHom U (lgF φ v) ∧ ∀ i, lgF φ v (z i) = v i) ∧
    (∀ l : _ → ℂ_[p], IsZeroExtendedHom U l → lgF φ (fun i => l (z i)) = l) ∧ (∀ k : MulAut Y.Q, Continuous k → (∀ v, lgF φ (bc (r k) *ᵥ v) = lgF φ v ∘ k) ∧ ∀ k' : MulAut Y.Q, r (k * k') = r k' * r k) ∧ r 1 = 1 ∧ ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k →
      (∀ n : ℕ, r (k ^ n) = r k ^ n) ∧ Tendsto (fun n : ℕ => ((p : ℚ_[p]) ^ n)⁻¹ • (r k ^ p ^ n - 1)) atTop (𝓝 (A k)) ∧ (∀ v, lgF φ (bc (A k) *ᵥ v) = lg k (lgF φ v)) ∧
      ∀ q, HasMultiplier₂ k q → ∃ e : ℚ_[p], lm p (zC p q) = algebraMap _ _ e ∧ ∀ u v, muBilinForm _ h (bc (A k) *ᵥ u) v + muBilinForm _ h u (bc (A k) *ᵥ v) = algebraMap _ ℂ_[p] e * muBilinForm _ h u v := by
  obtain ⟨L, l1, l2⟩ := exists_dual_basis_of_isProPSurfaceGroup Y cr.1 sf
  obtain ⟨I, pa⟩ := intersection_numbers_exist p Y
  obtain ⟨i1, -, i3, -, i5⟩ := pa U cr.1
  obtain ⟨ε, i5⟩ := i5 h _ _ sf
  let φ := fun i y => (L i y : ℚ_[p])
  let r := fun k : MulAut Y.Q => of fun i j => φ j (k (z i))
  have zc : ∀ a : ℤ_[p], algebraMap ℚ_[p] ℂ_[p] a = zC p a := fun _ => rfl
  have ap : ∀ (v : _ → ℂ_[p]) y, lgF φ v y = ∑ i, zC p (L i y) * v i := fun v y => by simp only [scalarCombination_apply, φ, zc, mul_comm]
  have f1 : ∀ v : _ → ℂ_[p], IsZeroExtendedHom U (lgF φ v) ∧ ∀ i, lgF φ v (z i) = v i := fun v => ⟨⟨by rw [funext (ap v)]; exact continuous_finsetSum _ fun i _ => (isForm_padicComplex_comp (l1 i).1).1.mul continuous_const, fun y m => by simp [ap, (l1 _).1.2.1 y m],
    fun x a y b => by simp only [ap, (l1 _).1.2.2 x a y b, map_add, add_mul, Finset.sum_add_distrib]⟩, fun i => by simp [ap, show ∀ j, L j (z i) = _ from fun j => (l1 j).2.2 i, apply_ite (zC p), -Fintype.sum_sum_type]⟩
  have f2 : ∀ l : _ → ℂ_[p], IsZeroExtendedHom U l → lgF φ (fun i => l (z i)) = l := fun l a => funext fun y => (ap ..).trans (l2 l a y).symm
  have ke : ∀ k : MulAut Y.Q, Continuous k → IsOpenInvariant k U := fun k c => ⟨cr.1, fun y => ⟨fun m => by simpa using cr.2 k⁻¹ (c.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv)) _ m, cr.2 k c y⟩⟩
  have f3 : ∀ k : MulAut Y.Q, Continuous k → ∀ v, lgF φ (bc (r k) *ᵥ v) = lgF φ v ∘ k := fun k c v => (congrArg (lgF φ) (funext fun i => by simp only [Function.comp, ap, mulVec, dotProduct, map_apply, r, of_apply, φ, zc])).trans (f2 (lgF φ v ∘ k) ⟨(f1 v).1.1.comp c, fun y m => (f1 v).1.2.1 _ (mt ((ke k c).2 y).1 m),
    fun x a y b => (congrArg (lgF φ v) (map_mul k x y)).trans ((f1 v).1.2.2 _ (cr.2 k c x a) _ (cr.2 k c y b))⟩)
  have f4 : ∀ k : MulAut Y.Q, Continuous k → ∀ k' : MulAut Y.Q, r (k * k') = r k' * r k := fun k c k' => ext fun i j => (algebraMap _ ℂ_[p]).injective (by
    have := congrFun (f3 k c (Pi.single j 1)) (k' (z i))
    simpa [scalarCombination_apply, Pi.single_apply, mul_apply, r, mul_comm, -Fintype.sum_sum_type] using this.symm)
  have r1 : r 1 = 1 := ext fun i j => (congrArg Subtype.val ((l1 j).2.2 i)).trans (by by_cases e : j = i <;> simp [one_apply, e, eq_comm (a := i)])
  have pw : ∀ k : MulAut Y.Q, Continuous k → ∀ n : ℕ, r (k ^ n) = r k ^ n := fun k c n => by
    induction n with
    | zero => exact r1
    | succ n i => rw [pow_succ', f4 k c, i, pow_succ]
  let M := SenTheoryCharts.Mx (Fin h ⊕ Fin h) ℚ_[p]
  have : FiniteDimensional ℚ_[p] M := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix _ _ ℚ_[p]))
  have t1 : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → Tendsto (fun n : ℕ => r k ^ p ^ n) atTop (𝓝 1) := fun k s => r1 ▸ (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    ((continuous_subtype_val.comp (l1 j).1.1).tendsto _).comp (tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf s (z i)) : Tendsto (fun n => r (k ^ p ^ n)) _ (𝓝 (r 1))).congr fun n => pw k s.1 _
  choose! A hA using fun k s => exists_log_of_tendsto_pow_one (p := p) (M := M) (t1 k s)
  refine ⟨φ, r, A, f1, f2, fun k c => ⟨f3 k c, f4 k c⟩, r1, fun k s => ?_⟩
  let b := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (m := Fin h ⊕ Fin h)
  have cb : Continuous b := continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])
  have t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (bc (r (k ^ p ^ i)) - 1)) atTop (𝓝 (bc (A k))) := ((cb.tendsto _).comp (hA k s)).congr fun i => by
    show b (((p : ℚ_[p]) ^ i)⁻¹ • (r k ^ p ^ i - (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℚ_[p]))) = _
    rw [map_smul, map_sub, map_one, ← pw k s.1, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl
  have ck : ∀ n : ℕ, Continuous ⇑(k ^ n) := fun n => by
    induction n with
    | zero => exact continuous_id
    | succ n i => rw [pow_succ]; exact i.comp s.1
  refine ⟨pw k s.1, hA k s, fun v => funext fun y => (Tendsto.limUnder_eq (((LinearMap.continuous_of_finiteDimensional (LinearMap.proj y ∘ₗ lgF φ ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip v)).tendsto _).comp t |>.congr fun n => ?_)).symm, fun q H => ?_⟩
  · show lgF φ ((((p : ℂ_[p]) ^ n)⁻¹ • (bc (r (k ^ p ^ n)) - 1)) *ᵥ v) y = _
    rw [smul_mulVec, map_smul, sub_mulVec, one_mulVec, map_sub, f3 _ (ck _)]; rfl
  have s1 : ∀ u v, muBilinForm _ h (bc (r k) *ᵥ u) (bc (r k) *ᵥ v) = zC p q * muBilinForm _ h u v := fun u v => LinearMap.congr_fun₂ (show (muBilinForm _ h).compl₁₂ (bc (r k)).mulVecLin (bc (r k)).mulVecLin = zC p q • muBilinForm _ h from
    LinearMap.ext_basis (Pi.basisFun _ _) (Pi.basisFun _ _) fun i j => by
      obtain ⟨y, -, a⟩ := (i1 _).1 (l1 i).1
      obtain ⟨y', -, a'⟩ := (i1 _).1 (l1 j).1
      obtain ⟨y, rfl⟩ := k.surjective y
      obtain ⟨y', rfl⟩ := k.surjective y'
      have w : ∀ i, Pi.basisFun ℂ_[p] _ i = fun j => zC p (L i (z j)) := fun i => funext fun j => by simp [show L i (z j) = _ from (l1 i).2.2 j, apply_ite (zC p), Pi.single_apply, eq_comm]
      have w' : ∀ i, bc (r k) *ᵥ Pi.basisFun ℂ_[p] _ i = fun j => zC p (L i (k (z j))) := fun i => by rw [Pi.basisFun_apply, mulVec_single_one]; rfl
      show SurfaceGroupOuterActions.mu (bc (r k) *ᵥ Pi.basisFun ℂ_[p] _ i) (bc (r k) *ᵥ Pi.basisFun ℂ_[p] _ j) = zC p q * SurfaceGroupOuterActions.mu (Pi.basisFun ℂ_[p] _ i) (Pi.basisFun ℂ_[p] _ j)
      rw [w', w', w, w, ← a, ← a']
      have e := ε.isUnit.mul_left_cancel ((i5 _ _).symm.trans ((i3 k q H (ke k s.1) y y').trans ((congrArg _ (i5 _ _)).trans (mul_left_comm _ _ _))))
      simp only [SurfaceGroupOuterActions.mu, ← map_mul, ← map_sub, ← map_sum, i3 k q H (ke k s.1) _ (z _), Function.comp] at e ⊢
      rw [e, Finset.mul_sum, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)) u v
  have s2 : ∀ (n : ℕ) u v, muBilinForm _ h (bc (r (k ^ n)) *ᵥ u) (bc (r (k ^ n)) *ᵥ v) = zC p q ^ n * muBilinForm _ h u v := fun n => by
    induction n with
    | zero => simp [r1, bc]
    | succ n i => exact fun u v => by rw [pow_succ', f4 k s.1, bc, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, i, s1, pow_succ, mul_assoc]
  have s3 : ∀ u v, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (zC p q ^ p ^ n - 1) * muBilinForm _ h u v) atTop (𝓝 (muBilinForm _ h (bc (A k) *ᵥ u) v + muBilinForm _ h u (bc (A k) *ᵥ v))) := fun u v => by
    have c : Continuous fun x : Matrix _ _ ℂ_[p] × Matrix _ _ ℂ_[p] => SurfaceGroupOuterActions.mu (g := h) (x.1 *ᵥ u) (x.2 *ᵥ v) + SurfaceGroupOuterActions.mu u (x.1 *ᵥ v) := by unfold SurfaceGroupOuterActions.mu; fun_prop
    have := (c.tendsto _).comp (t.prodMk_nhds ((cb.tendsto _).comp (t1 k s)))
    rw [map_one, one_mulVec] at this
    refine this.congr fun n => ?_
    show muBilinForm _ h ((((p : ℂ_[p]) ^ n)⁻¹ • (bc (r (k ^ p ^ n)) - 1)) *ᵥ u) (bc (r k ^ p ^ n) *ᵥ v) + muBilinForm _ h u ((((p : ℂ_[p]) ^ n)⁻¹ • (bc (r (k ^ p ^ n)) - 1)) *ᵥ v) = _
    rw [← pw k s.1]
    simp only [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, s2, smul_eq_mul]
    ring
  let i : Fin h := ⟨0, zero_lt_two.trans_le sf.1⟩
  have s4 := s3 (Pi.single (.inl i) 1) (Pi.single (.inr i) 1)
  rw [show muBilinForm ℂ_[p] h (Pi.single (.inl i) 1) (Pi.single (.inr i) 1) = 1 by simp [muBilinForm, SurfaceGroupOuterActions.mu, Pi.single_apply], show muBilinForm ℂ_[p] h (bc (A k) *ᵥ Pi.single (.inl i) 1) (Pi.single (.inr i) 1) + muBilinForm ℂ_[p] h (Pi.single (.inl i) 1) (bc (A k) *ᵥ Pi.single (.inr i) 1) = algebraMap _ ℂ_[p] (A k (.inl i) (.inl i) + A k (.inr i) (.inr i)) by simp [muBilinForm, SurfaceGroupOuterActions.mu, Pi.single_apply]; rfl] at s4
  simp only [mul_one] at s4
  exact ⟨_, s4.limUnder_eq, fun u v => tendsto_nhds_unique (s3 u v) (s4.mul_const _)⟩
set_option maxHeartbeats 800000 in
theorem exists_layer_matrix_fixed_vector : ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) (S : Set (MulAut Y.Q)), ∀ s ∈ G, ∀ q e (φ : ℂ_[p] →+ ℂ_[p]), IsCompactOverInner G → S ⊆ G → (∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → (∀ k ∈ S, HasMultiplier₂ k 1) → HasMultiplier₂ s q → e = lm p (zC p q) → φ e = 1 → LongLogWordsVanish S → F.W1 S s e → OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} → ∀ U, IsOpenCharacteristicSubgroup U → ∀ D ≤ G, IsNormalizedPowerSubgroup S s U D → ¬ OnlyWeightsMoveOn S s e {1} U → ∀ h (z : Fin h ⊕ Fin h → U) (χ : U →* IR.SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ →
  ∃ (Φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (T N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) (N' : Module.End ℂ_[p] (Y.Q → ℂ_[p])) (a : Fin h ⊕ Fin h → ℂ_[p]) (m : ℕ) (x : Y.Q → ℚ_[p]),
  (∀ v, IsZeroExtendedHom U (Φ v) ∧ (∀ i, Φ v (z i) = v i) ∧ lg s (Φ v) = e • Φ (T *ᵥ v) ∧ N' (Φ v) = Φ (N *ᵥ v)) ∧ (∀ l, IsZeroExtendedHom U l → Φ (fun i => l (z i)) = l) ∧ N' ∈ uu U D ∧
  (∀ u v, muBilinForm _ h (T *ᵥ u) v + muBilinForm _ h u (T *ᵥ v) = muBilinForm _ h u v) ∧ (∀ u v, muBilinForm _ h (N *ᵥ u) v + muBilinForm _ h u (N *ᵥ v) = 0) ∧ N * T - T * N = N ∧
  (T - (0 : ℂ_[p]) • 1) ^ m *ᵥ a = 0 ∧ N *ᵥ a ≠ 0 ∧ (∀ i : ℕ, N *ᵥ (T - (0 : ℂ_[p]) • 1) ^ (i + 1) *ᵥ a = 0) ∧ Φ (N *ᵥ a) = algebraMap ℚ_[p] ℂ_[p] ∘ x ∧ ∀ k ∈ D, x ∘ k = x := by
  rintro p _ Y G S s sG q e ψ - SG sm h1 hq he e1 ju w1 mv U cr D DG ⟨-, ns, u3, u4, u5⟩ no h z χ uv
  obtain ⟨φ, r, A, f1, f2, f3, r1, f5⟩ := exists_layer_matrices_muBilinForm_skew cr uv.2.1
  obtain ⟨e, rfl, ts⟩ : ∃ c, e = algebraMap ℚ_[p] _ c ∧ _ := he ▸ (f5 s (sm s sG)).2.2.2 q hq
  have e0 : algebraMap _ ℂ_[p] e ≠ 0 := fun o => by simp [o] at e1
  let b := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (m := Fin h ⊕ Fin h)
  have inj : Function.Injective (lgF (C := ℂ_[p]) φ) := fun u v o => funext fun i => by rw [← (f1 u).2, o, (f1 v).2]
  have ex : ∀ {X X' : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]}, (∀ v, lgF φ (X *ᵥ v) = lgF φ (X' *ᵥ v)) → X = X' := fun o => toLin'.injective (LinearMap.ext fun v => inj (o v))
  obtain ⟨T, hT, bT⟩ : ∃ T, T = b (e⁻¹ • A s) ∧ bc (A s) = algebraMap _ ℂ_[p] e • T := ⟨_, rfl, by rw [map_smul, algebraMap_smul, smul_inv_smul₀ ((map_ne_zero _).1 e0)]; rfl⟩
  have ls : ∀ v, lg s (lgF φ v) = algebraMap _ ℂ_[p] e • lgF φ (T *ᵥ v) := fun v => by rw [← (f5 s (sm s sG)).2.2.1, bT, smul_mulVec, map_smul]
  replace ts : ∀ u v, muBilinForm _ h (T *ᵥ u) v + muBilinForm _ h u (T *ᵥ v) = muBilinForm _ h u v := fun u v => mul_left_cancel₀ e0 (by rw [← ts, bT]; simp only [smul_mulVec, mul_add, map_smul, LinearMap.smul_apply, smul_eq_mul])
  let M := fun k : S => bc (A k)
  have lk : ∀ (k : S) v, lg k.1 (lgF φ v) = lgF φ (M k *ᵥ v) := fun k v => ((f5 k (sm k (SG k.2))).2.2.1 v).symm
  have wd : ∀ (w : List S) v, w.foldr (lg ·.1) (lgF φ v) = lgF φ ((w.map M).prod *ᵥ v) := fun w v => by
    induction w with
    | nil => simp
    | cons k w i => rw [List.foldr_cons, i, lk, mulVec_mulVec, List.map_cons, List.prod_cons]
  obtain ⟨n, ju⟩ := ju U cr
  have bt := t4_bot (K := ℂ_[p]) fun w o => ex fun v => (wd w v).symm.trans ((ju w o _ (f1 v).1).trans (by simp))
  have ad : ∀ k, M k * T - T * M k - M k ∈ longWordSpan ℂ_[p] M 2 := fun k => by
    obtain ⟨c, c1, c2⟩ := w1 U cr k k.2
    refine (Submodule.smul_mem_iff _ e0).1 (Set.mem_of_eq_of_mem (ex fun v => ?_) (Submodule.sum_mem _ (t := c.support) fun w o => Submodule.smul_mem _ (c w) (t4_w (c1 w o))))
    have := c2 _ (f1 v).1
    rw [br, ls, ← map_smul, lk, lk, ls, ← sub_eq_iff_eq_add'] at this
    simp only [smul_mulVec, sub_mulVec, map_smul, map_sub, ← mulVec_mulVec, smul_sub, sum_mulVec, map_sum, ← wd, mulVec_smul] at this ⊢
    exact this
  have p1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have lgD : ∀ k ∈ D, ∃ m, (b (r k) - 1) ^ m = 0 ∧ b (A k) = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (b (r k) - 1) ^ (i + 1) ∧ ∃ N ∈ uu U D, ∀ v, N (lgF φ v) = lgF φ (b (A k) *ᵥ v) := fun k o => by
    obtain ⟨N, m, a, c⟩ := (u4 k o).2
    have it : ∀ (i : ℕ) v, ((SO.pb k - 1) ^ i) (lgF φ v) = lgF φ ((b (r k) - 1) ^ i *ᵥ v) := fun i v => by
      induction i with
      | zero => simp
      | succ i j => rw [pow_succ', pow_succ', Module.End.mul_apply, j, ← mulVec_mulVec, sub_mulVec, map_sub, one_mulVec, show lgF φ (b (r k) *ᵥ _) = _ from (f3 k (u4 k o).1.1).1 _]; rfl
    have z : (b (r k) - 1) ^ m = 0 := ex fun v => (it m v).symm.trans ((a _ (f1 v).1).trans (by simp))
    have y : b (A k) = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (b (r k) - 1) ^ (i + 1) := by
      rw [tendsto_nhds_unique (f5 k (sm k (DG o))).2.1 (t4_log (m := m) (NeZero.ne p) p1 (map_injective (algebraMap _ ℂ_[p]).injective (show b _ = b 0 by rw [map_pow, map_sub, map_one, z, map_zero]))), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_pow, map_sub, map_one, ← algebraMap_smul ℂ_[p]]; simp
    exact ⟨m, z, y, N, Submodule.subset_span ⟨k, o, m, a, c⟩, fun v => by simp only [c, y, LinearMap.sum_apply, LinearMap.smul_apply, it, sum_mulVec, smul_mulVec, map_sum, map_smul]⟩
  let V := Submodule.span ℚ_[p] (A '' D)
  have iv : ∀ t ∈ G, r t * r t⁻¹ = 1 := fun t o => by rw [← (f3 _ (sm _ (inv_mem o)).1).2, inv_mul_cancel, r1]
  have cj : ∀ t ∈ G, t ∈ Subgroup.normalizer (D : Set _) → ∀ X ∈ V, r t * X * r t⁻¹ ∈ V := fun t o m X a => (Submodule.span_le (p := V.comap (LinearMap.mulRight _ (r t⁻¹) ∘ₗ LinearMap.mulLeft _ (r t)))).2 (by
    rintro _ ⟨k, c, rfl⟩
    have d : t⁻¹ * k * t⁻¹⁻¹ ∈ D := (inv_mem m k).1 c
    refine Submodule.subset_span ⟨_, d, tendsto_nhds_unique (f5 _ (sm _ (DG d))).2.1 ((((f5 k (sm k (DG c))).2.1.const_mul (r t)).mul_const (r t⁻¹)).congr fun n => ?_)⟩
    rw [← (f5 _ (sm _ (DG d))).1, ← (f5 _ (sm _ (DG c))).1, conj_pow, inv_inv, mul_assoc t⁻¹, (f3 _ (sm _ (inv_mem o)).1).2, (f3 _ (sm _ (pow_mem (DG c) _)).1).2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, iv t o]) a
  let sp : Submodule ℚ_[p] (Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) := ⟨⟨⟨{N | ∀ u v, muBilinForm _ h (N *ᵥ u) v + muBilinForm _ h u (N *ᵥ v) = 0}, fun a c u v => by
    simp only [add_mulVec, map_add, LinearMap.add_apply]; linear_combination a u v + c u v⟩, by simp⟩, fun t _ a u v => by
    rw [← algebraMap_smul ℂ_[p]]; simp only [smul_mulVec, map_smul, LinearMap.smul_apply, ← smul_add, a u v, smul_zero]⟩
  choose N n1 n2 n3 using fun k : S => t4_one ad bt (u := V.map b.toLinearMap ⊓ sp) (k := k) (by
    rintro _ ⟨⟨X, a, rfl⟩, c⟩
    refine ⟨⟨_, V.smul_mem e⁻¹ (commutator_mem_of_conj_mem_of_tendsto (u := fun n => r s ^ p ^ n) (v := fun n => r s⁻¹ ^ p ^ n) (fun n => pow_ne_zero n (NeZero.ne _)) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1) (fun n => ?_) (f5 s (sm s sG)).2.1 (f5 _ (sm _ (inv_mem sG))).2.1 V a fun n => ?_), by simp [hT, smul_sub]⟩, fun u v => ?_⟩
    iterate 2 rw [← (f5 s (sm s sG)).1, ← (f5 _ (sm _ (inv_mem sG))).1, inv_pow]; first | exact iv _ (pow_mem sG _) | exact cj _ (pow_mem sG _) (pow_mem ns _) X a
    simp only [sub_mulVec, ← mulVec_mulVec, map_sub, LinearMap.sub_apply]
    linear_combination c (T *ᵥ u) v + c u (T *ᵥ v) - ts (b.toLinearMap X *ᵥ u) v - ts u (b.toLinearMap X *ᵥ v) - c u v) (by
    obtain ⟨m, m0, a⟩ := u3 k k.2
    obtain ⟨c, c1, c2⟩ := (f5 k (sm k (SG k.2))).2.2.2 1 (h1 k k.2)
    refine ⟨⟨A k, (V.smul_mem_iff (Nat.cast_ne_zero.2 m0 : (m : ℚ_[p]) ≠ 0)).1 (Submodule.subset_span ⟨_, a, tendsto_nhds_unique (f5 _ (sm _ (DG a))).2.1 ?_⟩), rfl⟩, fun u v => (c2 u v).trans (by rw [← c1, show lm p (zC p (1 : ℤ_[p]ˣ)) = 0 from Tendsto.limUnder_eq (by simp), zero_mul])⟩
    rw [(f5 k (sm k (SG k.2))).1]
    rw [Nat.cast_smul_eq_nsmul]
    exact isLog_pow (M := SenTheoryCharts.Mx _ ℚ_[p]) (f5 k (sm k (SG k.2))).2.1 m)
  have gw : ∀ (a : ℂ_[p]) (m : ℕ) v, (fun f => lg s f - (a * algebraMap _ ℂ_[p] e) • f)^[m] (lgF φ v) = algebraMap _ ℂ_[p] e ^ m • lgF φ ((T - a • 1) ^ m *ᵥ v) := fun a m v => by
    induction m with
    | zero => simp
    | succ m i => rw [Function.iterate_succ_apply', i, ← map_smul, ls, pow_succ' (T - _), ← mulVec_mulVec]; simp only [mulVec_smul, map_smul, sub_mulVec, smul_mulVec, one_mulVec, map_sub]; module
  let an (v : _ → ℂ_[p]) : Ideal (Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℂ_[p]) := ⟨⟨⟨{X | X *ᵥ v = 0}, fun a c => (add_mulVec ..).trans (by rw [a, c, add_zero])⟩, zero_mulVec v⟩, fun t _ a => (mulVec_mulVec ..).symm.trans (by rw [a, mulVec_zero])⟩
  obtain ⟨k, v, m, v1, v2⟩ : ∃ (k v : _) (m : ℕ), (T - (0 : ℂ_[p]) • 1) ^ m *ᵥ v = 0 ∧ N k *ᵥ v ≠ 0 := by_contra fun c => no fun k a β l o g d => by
    obtain ⟨v, rfl⟩ : ∃ v, lgF φ v = l := ⟨_, f2 l o⟩
    obtain ⟨t, t1, rfl⟩ := mv U cr k a β _ o g d
    obtain ⟨m, g⟩ := g
    replace g := inj ((smul_eq_zero_iff_right (pow_ne_zero m e0)).1 ((gw _ m v).symm.trans g) |>.trans (map_zero _).symm)
    obtain ⟨j, y⟩ : ∃ j, N j *ᵥ v ≠ 0 := by_contra fun y => d ((lk ⟨k, a⟩ v).trans (by rw [show _ *ᵥ v = 0 from t4_kill bt (an v) (fun j => ⟨_, not_not.1 (not_exists.1 y j), n3 j⟩) _, map_zero]))
    obtain rfl | rfl | rfl := t1
    exacts [(c ⟨j, v, m, by simpa using g, y⟩).elim, ⟨1, rfl, rfl⟩, (c ⟨j, t4_two ts (n1 j).2 (n2 j) (by simpa using g) y⟩).elim]
  obtain ⟨⟨X, x1, x2⟩, x3⟩ := n1 k
  have n2 := n2 k
  generalize N k = N at *
  obtain rfl : b X = N := x2
  have ra : ∀ (τ : Module.Dual ℚ_[p] ℂ_[p]) X v, b X *ᵥ (algebraMap _ _ ∘ τ ∘ v) = algebraMap _ _ ∘ τ ∘ (b X *ᵥ v) := fun τ X v => funext fun i => by simp [b, mulVec, dotProduct, dual_apply_algebraMap_mul, Algebra.ofId_apply, -Fintype.sum_sum_type]
  obtain ⟨i, y⟩ := Function.ne_iff.1 v2
  obtain ⟨τ, y⟩ := Module.Projective.exists_dual_ne_zero ℚ_[p] y
  have w1 : (T - (0 : ℂ_[p]) • 1) ^ m *ᵥ (algebraMap _ _ ∘ τ ∘ v) = 0 := by
    rw [zero_smul, sub_zero, hT, ← map_pow] at v1 ⊢
    rw [ra, v1]; exact funext fun _ => by simp
  obtain ⟨j, j1, j2⟩ := t4_top n2 w1 fun o => y (by simpa using congrFun ((ra τ X v).symm.trans o) i)
  obtain ⟨N', a, c⟩ : ∃ N ∈ uu U D, ∀ v, N (lgF φ v) = lgF φ (b X *ᵥ v) := by
    clear * - x1 lgD
    induction x1 using Submodule.span_induction with
    | mem _ o => obtain ⟨k, o, rfl⟩ := o; exact (lgD k o).elim fun _ a => a.2.2
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a c => exact let ⟨N, a1, a2⟩ := a; let ⟨N', c1, c2⟩ := c; ⟨_, add_mem a1 c1, fun v => by rw [map_add, add_mulVec, map_add, ← a2, ← c2]; rfl⟩
    | smul t _ _ a => exact let ⟨N, a1, a2⟩ := a; ⟨_, Submodule.smul_mem _ (algebraMap _ ℂ_[p] t) a1, fun v => by rw [map_smul, ← algebraMap_smul ℂ_[p] t (b _), smul_mulVec, map_smul, ← a2]; rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, lgF φ (b X *ᵥ T ^ j *ᵥ (algebraMap _ _ ∘ τ ∘ v)) = algebraMap ℚ_[p] ℂ_[p] ∘ x := by
    rw [hT, ← map_pow, ra, ra]
    exact ⟨fun y => ∑ i, τ _ * φ i y, funext fun y => (scalarCombination_apply ..).trans (by simp only [Function.comp, map_sum, map_mul]; rfl)⟩
  refine ⟨lgF φ, T, b X, N', _, m, x, fun v => ⟨(f1 v).1, (f1 v).2, ls v, c v⟩, f2, a, ts, x3, n2, ?_, j1, j2, hx, fun k o => funext fun y => (algebraMap _ ℂ_[p]).injective ?_⟩
  · rw [zero_smul, sub_zero] at w1 ⊢
    rw [mulVec_mulVec, pow_mul_comm, ← mulVec_mulVec, w1, mulVec_zero]
  have j3 := j2 0
  generalize T ^ j *ᵥ (algebraMap _ _ ∘ τ ∘ v) = w at j3 hx
  have fx : ∀ k ∈ Subgroup.closure (S ∩ D), ∀ y, lgF φ (b X *ᵥ w) (k y) = lgF φ (b X *ᵥ w) y := fun k o => by
    induction o using Subgroup.closure_induction with
    | mem k o =>
      obtain ⟨m, z, l, -⟩ := lgD k o.2
      have : _ *ᵥ _ = 0 := t4_fix z (an (b X *ᵥ w)) (Set.mem_of_eq_of_mem l.symm <| inj ((lk ⟨k, o.1⟩ _).symm.trans ((by_contra fun d => by
        obtain ⟨t, t1, t2⟩ := mv U cr k o.1 (-1 * _) _ (f1 _).1 ⟨1, (gw _ 1 _).trans (by rw [mulVec_mulVec, t4_cm n2, neg_add_cancel, ← mulVec_mulVec, show _ *ᵥ _ = 0 from j3, map_zero, smul_zero])⟩ d
        have : t = -1 := by exact_mod_cast (mul_right_cancel₀ e0 t2).symm
        simp [this] at t1 : lg k (lgF φ (b X *ᵥ w)) = 0).trans (map_zero _).symm)))
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at this
      exact congrFun (((f3 k (u4 k o.2).1.1).1 _).symm.trans (congrArg _ this))
    | one => exact fun _ => rfl
    | mul _ _ _ _ a c => exact fun y => (a _).trans (c y)
    | inv k _ a => exact fun y => (a _).symm.trans (congrArg _ (k.apply_symm_apply y))
  refine (congrFun hx (k y)).symm.trans (Eq.trans (by_contra fun d => ?_) (congrFun hx y))
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne_fun ((f1 (b X *ᵥ w)).1.1.comp (continuous_const_mul (k y))) continuous_const) (show lgF φ _ (k y * 1) ≠ _ by rwa [mul_one])
  obtain ⟨k', a, c⟩ := u5 k o W.toOpenSubgroup
  exact hW (c y) ((congrArg _ (mul_inv_cancel_left ..)).trans (fx k' a y))
end ProPGrothendieck.SO.F
