import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime]
theorem exists_uniform_norm_bound_homs (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {ε : ℝ} (e0 : 0 < ε) : ∃ N : OpenSubgroup Y.Q, N.toSubgroup ≤ O ∧
    ∀ y ∈ N, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ B, (∀ v, ‖l v‖ ≤ B) → ‖l y‖ ≤ ε * B := by
  classical
  obtain ⟨n, x, hx⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨-, -, -, a3⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 n x hx
  obtain ⟨-, z, xz, s⟩ := hx
  replace a3 : ∀ u ∈ O, ∃ v : _ → ℤ_[p], ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l u = ∑ i, zC p (v i) * l (z i) := fun u m => (a3 u m).imp fun v h l k => by
    simpa only [xz] using h l ⟨continuousOn_const, k.1.continuousOn, rfl, fun a u b v => ⟨by simp, by simpa using k.2.2 a u b v⟩⟩
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose t zt ht using fun i => exists_extension_of_additive_on_open o (fun u => zC p (l i u).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp (cl i))) (by simp)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.inter (isOpen_iInter_of_finite fun i => isOpen_lt (zt i).1.norm (continuous_const (y := ε))))
    ⟨O.one_mem, Set.mem_iInter.2 fun i => by simpa [show t i 1 = _ from ht i 1] using e0⟩
  refine ⟨N.toOpenSubgroup, fun y m => (hN m).1, fun y m f hf B b => ?_⟩
  obtain ⟨v, hv⟩ := a3 y (hN m).1
  have b0 := (norm_nonneg _).trans (b 1)
  rw [hv f hf]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  have := hv _ (zt i)
  simp only [ht, hl, apply_ite (zC p), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  rw [norm_mul, ← this]
  exact mul_le_mul (Set.mem_iInter.1 (hN m).2 i).le (b _) (norm_nonneg _) e0.le
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem z1_ho {l : Q → ℂ_[p]} (h : IsZeroExtendedHom O l) {c : MulAut Q} (k : Continuous c) (e : ∀ y, c y ∈ O ↔ y ∈ O) : IsZeroExtendedHom O (l ∘ c) :=
  ⟨h.1.comp k, fun x m => h.2.1 _ (mt (e x).1 m), fun x m y n => (congrArg l (map_mul c x y)).trans (h.2.2 _ ((e x).2 m) _ ((e y).2 n))⟩
theorem torsionFree_on_homology_near_one [CompactSpace Q] {N : Subgroup Q} (le : N ≤ O) (H : ∀ y ∈ N, ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → ∀ B, (∀ v, ‖l v‖ ≤ B) → ‖l y‖ ≤ ‖(p : ℂ_[p])‖ / 2 * B) (n : ℕ) :
    n ≠ 0 → ∀ c : MulAut Q, Continuous c → (∀ q, (c q)⁻¹ * q ∈ N) → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ ⇑(c ^ n) = l) → ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ c = l := by
  have hp : p.Prime := Fact.out
  have pw : ∀ c : MulAut Q, (∀ q, (c q)⁻¹ * q ∈ N) → ∀ (i : ℕ) q, ((c ^ i) q)⁻¹ * q ∈ N := fun c a i q => by
    induction i with
    | zero => simp
    | succ i ih => simpa [pow_succ', mul_assoc] using mul_mem (a ((c ^ i) q)) ih
  have io : ∀ c : MulAut Q, (∀ q, (c q)⁻¹ * q ∈ N) → ∀ y, c y ∈ O ↔ y ∈ O := fun c a y =>
    ⟨fun m => by simpa using mul_mem m (le (a y)), fun m => by simpa using mul_mem m (inv_mem (le (a y)))⟩
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | mul a b ha hb =>
    exact fun z c k s f => ha (left_ne_zero_of_mul z) c k s (hb (right_ne_zero_of_mul z) _ (by
      clear * - k
      induction a with
      | zero => exact continuous_id
      | succ a i => rw [pow_succ]; exact i.comp k) (pw c s a) (by rwa [← pow_mul]))
  | prime q hq =>
    intro _ c k s f l h
    have h' := z1_ho h k (io c s)
    have w : IsZeroExtendedHom O (l ∘ c - l) := ⟨h'.1.sub h.1, fun x m => by simp [h.2.1 x m, show l (c x) = 0 from h'.2.1 x m], fun x m y n => by
      simp only [Pi.sub_apply, h.2.2 x m y n, h'.2.2 x m y n]; ring⟩
    obtain ⟨y, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty w.1.norm.continuousOn
    suffices ‖(l ∘ c - l) y‖ ≤ 0 from sub_eq_zero.1 (funext fun v => norm_le_zero_iff.1 ((mx trivial).trans this))
    by_cases m : y ∈ O
    swap
    · simp only [w.2.1 y m, norm_zero, le_refl]
    have t : ∑ i ∈ Finset.range q, (l ∘ c - l) ((c ^ i) y) = 0 := by
      have := Finset.sum_range_sub (fun i => l ((c ^ i) y)) q
      simpa [pow_succ', show l ((c ^ q) y) = l y from congrFun (f l h) y] using this
    have u : (q : ℂ_[p]) * (l ∘ c - l) y = ∑ i ∈ Finset.range q, (l ∘ c - l) (((c ^ i) y)⁻¹ * y) := by
      rw [← zero_add (Finset.sum _ _), ← t, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => (w.2.2 _ ((io _ (pw c s i) y).2 m) _ (le (pw c s i y))).symm]
      simp [mul_sub]
    have v := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range q) (by positivity) fun i _ => H _ (pw c s i y) _ w _ fun v => mx (Set.mem_univ v)
    have r : ‖(p : ℂ_[p])‖ ≤ ‖(q : ℂ_[p])‖ := by
      obtain rfl | d := eq_or_ne p q
      · rfl
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) q, norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp hq).2 d)]
      exact SurfaceActionWeightCriterion.norm_p_padicComplex_lt_one.le
    have r0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
    rw [← u, norm_mul] at v
    nlinarith [norm_nonneg ((l ∘ c - l) y)]
end
theorem z1_of (zf : CentralizerFiniteOrderOnHomology) (zs : CentralizerDescentStep) (vs : IrreducibleLayerChain) : Z1 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0 gl
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  obtain ⟨L, hL, bot⟩ := vs p Q g a b G hp pp sf inn hG E κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0 gl
  replace zf := zf p Q g a b G hp pp sf inn hG E κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0 gl
  obtain ⟨N, le, hN⟩ := exists_uniform_norm_bound_homs Y (hL 0).1.1 (half_pos (norm_pos_iff.2 (Nat.cast_ne_zero (R := ℂ_[p]).2 (Fact.out : p.Prime).ne_zero)))
  refine ⟨N, fun c ce s => ?_⟩
  have cj (q : Q) : Continuous (MulAut.conj q) := show Continuous fun y => q * y * q⁻¹ by fun_prop
  have nm : (MulAut.conj : Q →* _).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ k; exact ⟨k q, MulEquiv.ext fun y => by simp⟩⟩
  have cc (u : Q) : CentralizesModuloInner G (c * MulAut.conj u) := ⟨ce.1.comp (cj u), fun k m => by
    convert mul_mem (nm.conj_mem _ (mul_mem ⟨u, rfl⟩ (nm.conj_mem _ (inv_mem ⟨u, rfl⟩) k)) c) (ce.2 k m) using 1
    group⟩
  have st (n : ℕ) : ∃ u, ∀ l : Q → ℂ_[p], IsZeroExtendedHom (L n) l → l ∘ ⇑(c * MulAut.conj u : MulAut Q) = l := by
    induction n with
    | zero =>
      obtain ⟨n, n0, f⟩ := zf c _ ce (hL 0).1
      exact ⟨1, by simpa only [map_one, mul_one] using torsionFree_on_homology_near_one le hN n n0 c ce.1 s f⟩
    | succ n ih =>
      obtain ⟨u, f⟩ := ih
      obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG (L n) (hL n).1.1
      obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) G (L n)
      obtain ⟨v, -, k⟩ := zs p Q g a b G hp pp sf inn hG E κ M _ _ h x χ ck eG (hL n).1 (hL n).1 le_rfl uv hM (hL n).2.1 _ (cc u) f (fun U => zf _ U (cc u)) _ (hL n).2.2.1 (hL _).1 (hL n).2.2.2
      exact ⟨u * v⁻¹, fun l o => funext fun y => by simpa [mul_assoc] using k l o (v⁻¹ * y * v)⟩
  have cl (n : ℕ) : IsClosed {u : Q | ∀ q, c (u * q * u⁻¹) * q⁻¹ ∈ L n} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun q => ((L n).isClosed_of_isOpen (hL n).1.1).preimage ((ce.1.comp (by fun_prop)).mul continuous_const)
  refine (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {u : Q | ∀ q, c (u * q * u⁻¹) * q⁻¹ ∈ L n})
    (fun n u m q => (hL n).2.2.1 (m q)) (fun n => (st n).imp fun u f q => ?_) (cl 0).isCompact cl).elim fun u hu => ?_
  swap
  · refine ⟨u⁻¹, MulEquiv.ext fun q => ?_⟩
    have := bot.le (Subgroup.mem_iInf.2 fun n => Set.mem_iInter.1 hu n (u⁻¹ * q * u))
    rw [Subgroup.mem_bot, mul_inv_eq_one] at this
    simpa [mul_assoc] using this.symm
  · have : (L n).Normal := ⟨fun y m q => (hL n).1.2 _ (cj q) y m⟩
    refine i2_mem Y (hL n).1.1 _ fun l cl y => ?_
    obtain ⟨t, ht, e⟩ := exists_extension_of_additive_on_open (hL n).1.1 (fun u => zC p (l u).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp cl)) (by simp)
    refine ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective : Function.Injective (zC p)) ((e _).symm.trans (.trans ?_ (e y)))
    have e1 := congrFun (f _ (z1_ho ht (cj q) fun y => ⟨fun m => by simpa [mul_assoc] using this.conj_mem _ m q⁻¹, fun m => this.conj_mem _ m q⟩)) ((c * MulAut.conj u)⁻¹ (q⁻¹ * y * q))
    have e2 := congrFun (f _ ht) (MulAut.conj q ((c * MulAut.conj u)⁻¹ (q⁻¹ * y * q)))
    generalize hd : c * MulAut.conj u = d at e1 e2
    rw [show c (u * q * u⁻¹) = d q from DFunLike.congr_fun hd q]
    simpa [mul_assoc] using e2.trans e1.symm
end ProPGrothendieck.IR
