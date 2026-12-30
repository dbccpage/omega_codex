import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.ConjugationByPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.Part01

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Kronecker
theorem xn_nil {K V : Type} [Field K] [AddCommGroup V] [Module K V] {d n : End K V} (c : Commute d n) (h : IsNilpotent n) (S : Submodule K V) (a : ∀ v ∈ S, d v ∈ S ∧ n v ∈ S)
    (b : ∀ v ∈ S, n v = 0 → ∃ k : ℕ, (d ^ k) v = 0) : ∀ v ∈ S, ∃ k : ℕ, (d ^ k) v = 0 := by
  obtain ⟨m, h⟩ := h
  have s : ∀ k : ℕ, ∀ v ∈ S, (d ^ k) v ∈ S := fun k => by induction k with
    | zero => simp
    | succ k i => exact fun v o => by rw [pow_succ, End.mul_apply]; exact i _ (a v o).1
  suffices ∀ m : ℕ, ∀ v ∈ S, (n ^ m) v = 0 → ∃ k : ℕ, (d ^ k) v = 0 from fun v o => this m v o (by simp [h])
  intro m
  induction m with
  | zero => exact fun v _ e => ⟨0, e⟩
  | succ m i =>
    intro v o e
    obtain ⟨k, f⟩ := i _ (a v o).2 (by rwa [pow_succ, End.mul_apply] at e)
    obtain ⟨j, g⟩ := b _ (s k v o) (by rw [← End.mul_apply, ← (c.pow_left k).eq, End.mul_apply, f])
    exact ⟨j + k, by rw [pow_add, End.mul_apply, g]⟩
theorem xn_eq {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V] {s t n m : End K V} (a : s.IsSemisimple) (b : t.IsSemisimple) (c : Commute s t) (d : Commute (s - t) n) (e : Commute (s - t) m)
    (f : Commute n m) (g : IsNilpotent n) (h : IsNilpotent m) (i : ∀ v, n v = 0 → m v = 0 → s v = t v) : s = t :=
  sub_eq_zero.1 (End.eq_zero_of_isNilpotent_isSemisimple (End.isNilpotent_iff_of_finite.2 fun v => xn_nil d g ⊤ (by simp) (fun v _ o => xn_nil e h (LinearMap.ker n)
    (fun w u => ⟨by rw [LinearMap.mem_ker, ← End.mul_apply, ← d.eq, End.mul_apply, u, map_zero], by rw [LinearMap.mem_ker, ← End.mul_apply, f.eq, End.mul_apply, u, map_zero]⟩)
    (fun w u x => ⟨1, by simp [i w u x]⟩) v o) v trivial) (a.sub_of_commute c b))
variable {p : ℕ} [Fact p.Prime] {N E ι κ : Type} [Group N] [TopologicalSpace N] [Pf N] [Group E] [TopologicalSpace E] [Pf E] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {ξ : (E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {q : N →ₜ* E} {c : Multiplicative ℤ_[p] →ₜ* N} {η : N →* ℤ_[p]ˣ} {J : Subgroup N} {ρ : N →* Matrix ι ι ℚ_[p]} {ρ' : N →* Matrix κ κ ℚ_[p]}
variable (ρ ρ') in
def isLocallyIntertwining (i : (ι → ℂ_[p]) →ₗ[ℂ_[p]] κ → ℂ_[p]) : Prop := ∀ᶠ x in 𝓝 1, ∀ w, i (li (ρ x) w) = li (ρ' x) (i w)
variable (q ρ) in
def isLocallyFixedByKernel (w : ι → ℂ_[p]) : Prop := ∀ᶠ x in 𝓝 1, q x = 1 → li (ρ x) w = w
variable (ζ q c η J) in
def isPadicKernelExtension : Prop := IsSemisimplePoint ζ ∧ Function.Surjective q ∧ (∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ (∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (η x * s))) ∧ (q x = 1 → x ∈ J) ∧ (x ∈ J → η x = 1)) ∧ (∃ x, ¬ IsOfFinOrder (η x)) ∧ Continuous η ∧ ζ (ch η) = 1
omit [Pf N] in
theorem xn_z (z : IsSemisimplePoint ζ) {i} (h : isLocallyIntertwining ρ ρ' i) (w) : i (toLin' (mz ζ ρ) w) = toLin' (mz ζ ρ') (i w) := funext fun k =>
  ((xn_ex ρ (LinearMap.proj k ∘ₗ i ∘ₗ LinearMap.applyₗ w)).2.symm.trans (point_apply_eq_of_eventuallyEq z (h.mono fun _ o => congrFun (o w) k))).trans (xn_ex ρ' (LinearMap.proj k ∘ₗ LinearMap.applyₗ (i w))).2
omit [Pf N] [Pf E] in
theorem xn_cm (z : IsSemisimplePoint ζ) {s B : End ℂ_[p] (ι → ℂ_[p])} (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) (b : isLocallyIntertwining ρ ρ B) : Commute B s :=
  h.2.2.2.1 B (Eventually.mono b fun _ o _ => LinearMap.ext fun w => by rw [End.mul_apply, End.mul_apply, o]) (LinearMap.ext fun w => by rw [End.mul_apply, End.mul_apply, xn_z z b])
variable (k1 : K1) (k2 : K2) (H : isPadicKernelExtension ζ q c η J) (r : Continuous ρ)
include H r
omit [Pf E] in
theorem xn_k : ∀ᶠ k : ℕ in atTop, IsNilpotent (li (ρ (c (ofAdd (p ^ k)))) - 1) ∧ ∀ w, (li (ρ (c (ofAdd (p ^ k)))) - 1) w = 0 → isLocallyFixedByKernel q ρ w := by
  obtain ⟨-, -, a, ⟨x, o⟩, -⟩ := H
  filter_upwards [eventually_unipotent_of_conj_pow (xn_gm r) c o fun x => (a x).2.1] with k n
  refine ⟨n, fun w e => ?_⟩
  have f : ∀ s : ℤ_[p], li (ρ (c (ofAdd (s * p ^ k)))) w = w := fun s => sub_eq_zero.1 (sub_mem_submodule_of_nat_mul_dense (a := fun s => li (ρ (c (ofAdd s)))) (fun l w => (continuous_dual_matrix_action l w).comp (r.comp (c.continuous.comp continuous_ofAdd))) ⊥ w w _ (fun m => by
    rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow, map_pow, End.pow_apply, Function.iterate_fixed (sub_eq_zero.1 e), sub_self]; rfl) s)
  let T := {s : ℤ_[p] | li (ρ (c (ofAdd s))) w ≠ w}
  have t : IsClosed T := isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun s m => ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _, fun u v => by
    obtain ⟨y, g⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (u - s) k).1 (by rw [← dist_eq_norm]; exact le_of_lt v))
    simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at m ⊢
    rw [← add_sub_cancel s u, ← g, ofAdd_add, map_mul, map_mul, map_mul, End.mul_apply, f, m]⟩)
  filter_upwards [(t.isCompact.image (c.continuous.comp continuous_ofAdd)).isClosed.isOpen_compl.mem_nhds (x := 1) (by rintro ⟨s, m, g⟩; exact m (by rw [show c (ofAdd s) = 1 from g]; simp))] with y m u
  obtain ⟨s, rfl⟩ := (a y).1.1 u
  exact not_not.1 fun g => m ⟨s.toAdd, g, rfl⟩
omit [Pf E] in
theorem xn_m {s t} (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) (a : t.IsSemisimple) (b : CommutesNearIdentity J ρ t) (d : Commute t (toLin' (mz ζ ρ))) (e : ∀ w, isLocallyFixedByKernel q ρ w → s w = t w) : s = t := by
  have o : Tendsto (fun k : ℕ => c (ofAdd (p ^ k))) atTop (𝓝 1) := ((c.continuous.comp continuous_ofAdd).tendsto' 0 1 (map_one c)).comp
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl))
  obtain ⟨k, ⟨f, g⟩, u, v⟩ := ((xn_k H r).and ((o.eventually h.2.2.1).and (o.eventually b))).exists
  have j := (H.2.2.1 _).2.2.1 ((H.2.2.1 _).1.2 ⟨ofAdd (p ^ k), rfl⟩)
  have := ((u j).sub_left (v j)).sub_right (Commute.one_right _)
  exact xn_eq h.1 a (h.2.2.2.1 t b d).symm this this rfl f f fun w x _ => e w (g w x)
include k1 k2
theorem xn_h {w} (f : isLocallyFixedByKernel q ρ w) (l : Dual ℂ_[p] (ι → ℂ_[p])) : ∃ h ∈ MatrixCoefficientGerms p E, (fun x => l (li (ρ x) w)) =ᶠ[𝓝 1] h ∘ q :=
  ((k1 p N).2.2.2 E q.toMonoidHom q.continuous).2.2 H.2.1 _ (xn_co k2 H.1 r (l ∘ₗ LinearMap.applyₗ w)) ((continuous_snd.tendsto' (1 : N × N) 1 rfl).eventually f |>.mono fun x o m => by
    simp only [map_mul, End.mul_apply, o m])
theorem remainder_natural_of_split {s s' i j} (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) (h' : IsRemainderAtPoint J ρ' q ξ (toLin' (mz ζ ρ')) s') (a : isLocallyIntertwining ρ ρ' i) (b : isLocallyIntertwining ρ' ρ j) (e : ∀ w, j (i w) = w) (w) : s' (i w) = i (s w) := by
  have f : ∀ w, i ((j ∘ₗ s' ∘ₗ i) w) = s' (i w) := fun w => by
    have := LinearMap.congr_fun (xn_cm H.1 h' (B := i ∘ₗ j) ((a.and b).mono fun _ o w => by simp [o.1, o.2])).eq (i w)
    simpa [e] using this
  rw [xn_m H r h (isSemisimple_of_injective_intertwiner i (Function.LeftInverse.injective e) f h'.1) ((a.and (b.and h'.2.2.1)).mono fun x o m => LinearMap.ext fun w => by
      simp only [End.mul_apply, LinearMap.comp_apply, o.1, ← o.2.1]; rw [← End.mul_apply, (o.2.2 m).eq, End.mul_apply])
    (LinearMap.ext fun w => by simp only [End.mul_apply, LinearMap.comp_apply, xn_z H.1 a, ← xn_z H.1 b]; rw [← End.mul_apply, h'.2.1.eq, End.mul_apply]) fun w g => funext fun k => ?_, f]
  obtain ⟨u, -, v⟩ := xn_h k1 k2 H r g (LinearMap.proj k)
  exact (h.2.2.2.2 _ w u g v).trans (h'.2.2.2.2 (LinearMap.proj k ∘ₗ j) (i w) u ((a.and g).mono fun x o m => by rw [← o.1, o.2 m]) (.trans (b.mono fun x o => by simp [o, e]) v)).symm
theorem remainder_conj_eq_of_commutesModuloSubgroup [J.Normal] {s} (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) {G G'} (a : CommutesModuloSubgroup ζ G J) (b : CommutesModuloSubgroup ξ G' ⊥) {e} (m : e ∈ G) (m' : q e ∈ G') : li (ρ e) * s * li (ρ e⁻¹) = s := by
  have u : ∀ x y, li (ρ x) * li (ρ y) = li (ρ (x * y)) := fun x y => by simp
  have u' : ∀ x y w, li (ρ x) (li (ρ y) w) = li (ρ (x * y)) w := fun x y w => by simp
  have o : ∀ e : N, Tendsto (fun x => e * x * e⁻¹) (𝓝 1) (𝓝 1) := fun e => Continuous.tendsto' (by fun_prop) 1 1 (by simp)
  have j : CommutesNearIdentity J ρ (li (ρ e) * s * li (ρ e⁻¹)) := ((o e⁻¹).eventually h.2.2.1).mono fun x y z => LinearMap.ext fun w => by
    have := congrArg (li (ρ e)) (LinearMap.congr_fun (y (Subgroup.Normal.conj_mem ‹_› _ z _)).eq (li (ρ e⁻¹) w))
    simp only [End.mul_apply, u'] at this ⊢
    simpa only [mul_assoc, mul_inv_cancel_left, inv_inv, mul_inv_cancel, mul_one] using this
  obtain ⟨Z, z, -, y⟩ := xn_ad k1 k2 H.1 r
  refine (xn_m H r h (isSemisimple_of_injective_intertwiner (li (ρ e⁻¹)) (Function.LeftInverse.injective (g := li (ρ e)) fun w => by simp [u']) (fun w => by simp only [End.mul_apply, u']; simp) h.1) j ?_ fun w g => funext fun k => ?_).symm
  · have t : Z * (li (ρ e) * s * li (ρ e⁻¹)) * Z.inv = li (ρ e) * s * li (ρ e⁻¹) := sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
      rw [map_sub, ← (y l _).2, ← a _ (y l _).1 (((continuous_snd.tendsto' (1 : N × N) 1 rfl).eventually j).mono fun x v n => by
        beta_reduce; rw [← u x.1, mul_assoc (li (ρ x.1)), ← (v n).eq, ← mul_assoc, mul_assoc _ (li (ρ x.2)), u]; simp) e m, sub_eq_zero]
      have := (y (l ∘ₗ LinearMap.mulLeftRight _ (li (ρ e), li (ρ e⁻¹))) s).2
      rw [(z ▸ h.2.1 : Commute s Z.1).symm.eq, mul_assoc, Z.val_inv, mul_one] at this
      refine .trans (congrArg ζ (funext fun x => congrArg l (LinearMap.ext fun w => ?_))) this
      simp only [LinearMap.mulLeftRight_apply, End.mul_apply, u']; simp [mul_assoc])
    rw [← z, Commute, SemiconjBy]
    conv_lhs => rw [← t, mul_assoc, Z.inv_val, mul_one]
  · obtain ⟨f, t, v⟩ := xn_h k1 k2 H r g (LinearMap.proj k)
    refine ((h.2.2.2.2 _ w f g v).trans (b f t (.of_forall fun x n => by rw [Subgroup.mem_bot.1 n, mul_one]) _ m').symm).trans (h.2.2.2.2 (LinearMap.proj k ∘ₗ li (ρ e)) (li (ρ e⁻¹) w) _
      (((o e).eventually g).mono fun x y n => ?_) (((o e).eventually v).mono fun x y => ?_)).symm
    · conv_rhs => rw [← y (by simp [n])]
      simp only [u']; simp [mul_assoc]
    · simpa using y
theorem remainder_natural_of_isLocallyIntertwining {s s' i} (r' : Continuous ρ') (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) (h' : IsRemainderAtPoint J ρ' q ξ (toLin' (mz ζ ρ')) s')
    (x : ∀ σ : N →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ_[p], Continuous σ → ∃ t, IsRemainderAtPoint J σ q ξ (toLin' (mz ζ σ)) t) (a : isLocallyIntertwining ρ ρ' i) (w) : i (s w) = s' (i w) := by
  let σ : N →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ_[p] := ⟨⟨fun e => fromBlocks (ρ e) 0 0 (ρ' e), by simp⟩, fun e f => by simp [fromBlocks_multiply]⟩
  obtain ⟨t, g⟩ := x σ (r.matrix_fromBlocks continuous_const continuous_const r')
  have e : ∀ y v, li (σ y) v = Sum.elim (li (ρ y) (v ∘ .inl)) (li (ρ' y) (v ∘ .inr)) := fun y v => by simp [li, σ, toLinAlgEquiv'_apply, fromBlocks_map, fromBlocks_mulVec]
  let S := (LinearEquiv.sumArrowLequivProdArrow ι κ ℂ_[p] ℂ_[p]).symm.toLinearMap
  have a1 : isLocallyIntertwining ρ σ (S ∘ₗ .inl _ _ _) := .of_forall fun y v => by rw [e]; exact congrArg₂ Sum.elim rfl (map_zero _).symm
  have a2 : isLocallyIntertwining ρ' σ (S ∘ₗ .inr _ _ _) := .of_forall fun y v => by rw [e]; exact congrArg₂ Sum.elim (map_zero _).symm rfl
  have b1 : isLocallyIntertwining σ ρ (.funLeft _ _ .inl) := .of_forall fun y v => by rw [e]; rfl
  have b2 : isLocallyIntertwining σ ρ' (.funLeft _ _ .inr) := .of_forall fun y v => by rw [e]; rfl
  have := LinearMap.congr_fun (xn_cm H.1 g (B := (S ∘ₗ .inr _ _ _) ∘ₗ i ∘ₗ .funLeft _ _ .inl) ((a2.and (a.and b1)).mono fun y o v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply i, o.2.2, o.2.1, o.1]; rfl)).eq ((S ∘ₗ .inl _ _ _) w)
  rw [End.mul_apply, End.mul_apply, remainder_natural_of_split k1 k2 H r h g a1 b1 fun _ => rfl, LinearMap.comp_apply _ _ ((S ∘ₗ .inl _ _ _) w), remainder_natural_of_split k1 k2 H r' h' g a2 b2 fun _ => rfl] at this
  exact congrArg (· ∘ Sum.inr) this
omit [Pf E] in
theorem xn_n {k : ℕ} {n} (e : n = li (ρ (c (ofAdd (p ^ k)))) - 1) (h : IsNilpotent n) : (∀ x ∈ J, Commute n (li (ρ x))) ∧ Commute n (toLin' (mz ζ ρ)) := by
  obtain ⟨Z, z, -, y⟩ := xn_ad k1 k2 H.1 r
  have u : ∀ x, li (ρ x) * li (ρ (c (ofAdd (p ^ k)))) * li (ρ x⁻¹) = li (ρ (c (ofAdd (η x * p ^ k)))) := fun x => by rw [← (H.2.2.1 x).2.1]; simp
  subst e
  refine ⟨fun x m => .sub_left (((Commute.symm (mul_inv_eq_iff_eq_mul.1 (by simpa [(H.2.2.1 x).2.2.2 m] using (H.2.2.1 x).2.1 (p ^ k)))).map ρ).map li) (.one_left _), .sub_left ?_ (.one_left _)⟩
  have t : Z.1 * li (ρ (c (ofAdd (p ^ k)))) * Z.inv = li (ρ (c (ofAdd (p ^ k)))) := LinearMap.ext fun w => funext fun i => by
    have := (y (LinearMap.proj i ∘ₗ LinearMap.applyₗ w) (li (ρ (c (ofAdd (p ^ k)))))).2
    simp only [u] at this
    refine this.symm.trans ((point_cocycle_eq_of_unipotent k1 H.1 H.2.2.2.2.1 H.2.2.2.2.2 (a := fun s => li (ρ (c (ofAdd (s * p ^ k))))) (d := fun s => li (ρ (c (ofAdd (s * p ^ k)))) w) (w := li (ρ (c (ofAdd (p ^ k)))) w - w)
      (fun s => by simp [add_mul, ofAdd_add]) (by simpa using h) (LinearMap.proj i) ((continuous_dual_matrix_action _ w).comp (r.comp (c.continuous.comp (continuous_ofAdd.comp (continuous_mul_const _)))))).trans (by simp))
  rw [← z, Commute, SemiconjBy]
  conv_lhs => rw [← t, mul_assoc, Z.inv_val, mul_one]
theorem remainder_kronecker {s s' t} (r' : Continuous ρ') (h : IsRemainderAtPoint J ρ q ξ (toLin' (mz ζ ρ)) s) (h' : IsRemainderAtPoint J ρ' q ξ (toLin' (mz ζ ρ')) s') {σ : N →* Matrix (ι × κ) (ι × κ) ℚ_[p]} (e : ∀ x, σ x = ρ x ⊗ₖ ρ' x)
    (g : IsRemainderAtPoint J σ q ξ (toLin' (mz ζ σ)) t) (z : IsSemisimplePoint ξ) : t = toLin' (LinearMap.toMatrix' s ⊗ₖ LinearMap.toMatrix' s') := by
  let φ : End ℂ_[p] (ι → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (κ → ℂ_[p]) →ₗ[ℂ_[p]] End ℂ_[p] (ι × κ → ℂ_[p]) := (kroneckerBilinear.compl₁₂ LinearMap.toMatrix'.toLinearMap LinearMap.toMatrix'.toLinearMap).compr₂ toLin'.toLinearMap
  have f : ∀ a b, φ a b = toLin' (LinearMap.toMatrix' a ⊗ₖ LinearMap.toMatrix' b) := fun _ _ => rfl
  have m : ∀ a b a' b', φ (a * a') (b * b') = φ a b * φ a' b' := fun _ _ _ _ => by simp only [f, LinearMap.toMatrix'_mul, mul_kronecker_mul, toLin'_mul]; rfl
  have o : φ 1 1 = 1 := by simp [f, End.one_eq_id]
  have cm : ∀ {a b a' b'}, Commute a a' → Commute b b' → Commute (φ a b) (φ a' b') := fun x y => by rw [Commute, SemiconjBy, ← m, ← m, x.eq, y.eq]
  have v : ∀ a b (w : ι × κ → ℂ_[p]) i, φ a b w i = a (fun j => b (fun k => w (j, k)) i.2) i.1 := fun a b w i => by
    conv_rhs => rw [← toLin'_toMatrix' a, ← toLin'_toMatrix' b]
    simp only [f, toLin'_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.mul_sum, mul_assoc]
  have L : ∀ x, li (σ x) = φ (li (ρ x)) (li (ρ' x)) := fun x => by
    rw [f]; exact congrArg toLin' (by ext i j; simp [e, li, toLinAlgEquiv'_apply])
  have Z : toLin' (mz ζ σ) = φ (toLin' (mz ζ ρ)) (toLin' (mz ζ ρ')) := by
    rw [f, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin']
    exact congrArg toLin' (Matrix.ext fun i j => .trans (congrArg ζ (funext fun x => by simp [e])) (H.1.2.2.1 _ ((k2 p N ζ ι ρ H.1 (xn_gm r)).1 i.1 j.1) _ ((k2 p N ζ κ ρ' H.1 (xn_gm r')).1 i.2 j.2)))
  let α := AlgHom.ofLinearMap (φ.flip 1) o fun a b => by simpa using m a 1 b 1
  let β := AlgHom.ofLinearMap (φ 1) o fun a b => by simpa using m 1 a 1 b
  have ss : (φ s s').IsSemisimple := by
    have := End.IsSemisimple.mul_of_commute (f := α s) (g := β s') (cm (.one_right _) (.one_left _))
      (End.isSemisimple_of_squarefree_aeval_eq_zero h.1.minpoly_squarefree (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))
      (End.isSemisimple_of_squarefree_aeval_eq_zero h'.1.minpoly_squarefree (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))
    rwa [show α s * β s' = φ s s' from (m s 1 1 s').symm.trans (by rw [mul_one, one_mul])] at this
  obtain ⟨k, ⟨a, b⟩, a', b'⟩ := ((xn_k H r).and (xn_k H r')).exists
  obtain ⟨d, u⟩ := xn_n k1 k2 H r rfl a
  obtain ⟨d', u'⟩ := xn_n k1 k2 H r' rfl a'
  generalize li (ρ _) - 1 = n, li (ρ' _) - 1 = n' at a b a' b' d u d' u'
  refine xn_eq (n := φ n 1) (m := φ 1 n') g.1 ss (g.2.2.2.1 _ ((h.2.2.1.and h'.2.2.1).mono fun x y j => L x ▸ cm (y.1 j) (y.2 j)) (Z ▸ cm h.2.1 h'.2.1)).symm
    ((g.2.2.2.1 _ (.of_forall fun x j => L x ▸ cm (d x j) (.one_left _)) (Z ▸ cm u (.one_left _))).symm.sub_left (cm (h.2.2.2.1 _ (.of_forall d) u).symm (.one_right _)))
    ((g.2.2.2.1 _ (.of_forall fun x j => L x ▸ cm (.one_left _) (d' x j)) (Z ▸ cm (.one_left _) u')).symm.sub_left (cm (.one_right _) (h'.2.2.2.1 _ (.of_forall d') u').symm))
    (cm (.one_right _) (.one_left _)) (a.map α) (a'.map β) fun w x y => ?_
  obtain ⟨P, j⟩ := (LinearMap.ker n').subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have T : ∀ a b (w : ι → ℂ_[p]) (w' : κ → ℂ_[p]), φ a b (fun i => w i.1 * w' i.2) = fun i => a w i.1 * b w' i.2 := fun a b w w' => funext fun i => by
    rw [v, show (fun j => b (fun k => w j * w' k) i.2) = b w' i.2 • w from funext fun j => (congrFun (map_smul b (w j) w') _).trans (mul_comm _ _), map_smul, mul_comm]; rfl
  have D : w = ∑ k, fun i => w (i.1, k) * (P (Pi.single k 1)).1 i.2 := funext fun i => by
    have := congrArg (·.1 i.2) (LinearMap.congr_fun j ⟨fun k => w (i.1, k), funext fun k => (v 1 n' w (i.1, k)).symm.trans (congrFun y _)⟩)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    rw [← this, pi_eq_sum_univ' fun k => w (i.1, k)]
    simp
  rw [D, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => .trans (funext fun i => ?_) (T s s' (fun j => w (j, k)) _).symm
  have F := b (fun j => w (j, k)) (funext fun j => (v n 1 w (j, k)).symm.trans (congrFun x _))
  have F' := b' _ (P (Pi.single k 1)).2
  obtain ⟨l, c1, e1⟩ := xn_h k1 k2 H r F (LinearMap.proj i.1)
  obtain ⟨l', c2, e2⟩ := xn_h k1 k2 H r' F' (LinearMap.proj i.2)
  refine (g.2.2.2.2 (LinearMap.proj i) _ (l * l') ((F.and F').mono fun x y j => by rw [L, T _ _ fun j => w (j, k), y.1 j, y.2 j]) ((e1.and e2).mono fun x y => ?_)).trans
    ((z.2.2.1 _ c1 _ c2).trans (congrArg₂ _ (h.2.2.2.2 _ _ _ F e1).symm (h'.2.2.2.2 _ _ _ F' e2).symm))
  beta_reduce
  rw [L, T _ _ fun j => w (j, k)]
  exact congrArg₂ (· * ·) y.1 y.2
omit H r in
theorem xn_of (fn : NaturalFamilyIsPoint) (x1 : X1) (x2 : X2) (xa : ConjugationByPointStatement) : CyclicExtensionStatement := by
  classical
  rintro p _ g n X O o N _ _ _ q c D ζ J ⟨b, i⟩ gm s e rfl z cf h iv
  have z₂ := ((k1 p N).2.2.2 X.E q.toMonoidHom q.continuous).2.1 ζ z
  obtain ⟨ξ, lk, bs⟩ := x1 p g n X O o _ ℂ_[p] z₂ cf
  have i2 := x2 p g n X O o _ ℂ_[p] z₂ ξ D lk (commutesModuloSubgroup_funLeft_of_comap k1 q.continuous s iv fun x m => by rw [j_range_eq_pi_ker]; exact m)
  choose S hS using xa p g n X O o N q c ζ ξ ⟨b, i⟩ s e z cf h lk
  have H : isPadicKernelExtension ζ q c (X.χ.comp (X.M.π.comp q).toMonoidHom) (X.M.π.comp q).toMonoidHom.ker := ⟨z, s, fun x => ⟨(e x).1, (e x).2, fun m => show X.M.π (q x) = 1 by rw [m, map_one],
    fun m => (congrArg X.χ m).trans (map_one _)⟩, ((X.M.surj.comp s) b).imp fun x m => by rwa [← m] at i, X.ct.comp (X.M.π.comp q).continuous, h⟩
  obtain ⟨ζ', z', m⟩ := fn p N (fun ι _ _ ρ => if r : Continuous ρ then LinearMap.toMatrix' (S ι ρ r) else 0) fun ι κ _ _ _ _ ρ ρ' r r' => by
    have c1 : Continuous (1 : N →* Matrix ι ι ℚ_[p]) := continuous_const
    refine ⟨by simpa [r] using (hS ι ρ r).1, ?_, fun A a => ?_, fun σ t => ?_⟩
    · rw [dif_pos c1, ← LinearMap.toMatrix'_id]
      refine congrArg _ (LinearMap.ext fun w => funext fun k => ((hS ι 1 c1).2.2.2.2 (LinearMap.proj k) w (w k • 1) (.of_forall (by simp)) (.of_forall (by simp))).trans ?_)
      rw [map_smul, lk.1.1]; simp
    · rw [dif_pos r, dif_pos r']
      refine toLin'.injective (LinearMap.ext fun w => ?_)
      rw [toLin'_mul, toLin'_mul, toLin'_toMatrix', toLin'_toMatrix']
      refine remainder_natural_of_isLocallyIntertwining k1 k2 H r (i := toLin' (SurfaceGroupOuterActions.bc A)) r' (hS ι ρ r) (hS κ ρ' r') (fun σ u => ⟨_, hS _ σ u⟩) (a.mono fun x y v => ?_) w
      simp [li, toLinAlgEquiv'_apply, ← Matrix.map_mul, y]
    · have u : Continuous σ := continuous_matrix fun i j => by simp only [t, kroneckerMap_apply]; exact (r.matrix_elem _ _).mul (r'.matrix_elem _ _)
      rw [dif_pos r, dif_pos r', dif_pos u, remainder_kronecker k1 k2 H r r' (hS ι ρ r) (hS κ ρ' r') t (hS _ σ u) lk.1, LinearMap.toMatrix'_toLin']
  have E : ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℚ_[p]) i j, algebraMap ℚ_[p] ℂ_[p] (A i j) = li A (Pi.single j 1) i := fun k A i j => by simp [li, toLinAlgEquiv'_apply]
  have V : ∀ (k : ℕ) (ρ : N →* Matrix (Fin k) (Fin k) ℚ_[p]) r (l : Dual ℂ_[p] _), (ζ' fun x => l (li (ρ x))) = l (S _ ρ r) := fun k ρ r l => by rw [(xn_ex ρ l).2, m _ ρ r, dif_pos r, toLin'_toMatrix']
  refine ⟨ζ', z', fun f a t y u => ?_, fun f a t => ?_⟩
  · refine (Submodule.span_le (p := LinearMap.eqLocus (ζ' ∘ₗ LinearMap.funLeft _ _ fun x => y * x * y⁻¹) ζ')).2 ?_ ((k1 p N).2.1 ⊥ inferInstance f a t)
    rintro f ⟨k, ρ, i, j, r, -, v⟩
    refine (point_apply_eq_of_eventuallyEq z' ((Continuous.tendsto' (f := fun x => y * x * y⁻¹) (by fun_prop) 1 1 (by simp)).eventually v)).trans (.trans ?_ (point_apply_eq_of_eventuallyEq z' v).symm)
    simp only [E, map_mul]
    refine (V k ρ r ((LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single j 1)) ∘ₗ LinearMap.mulLeftRight _ (li (ρ y), li (ρ y⁻¹)))).trans (.trans ?_ (V k ρ r (LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single j 1))).symm)
    rw [LinearMap.comp_apply, LinearMap.mulLeftRight_apply, remainder_conj_eq_of_commutesModuloSubgroup k1 k2 H r (hS _ ρ r) iv i2 u u]
  · refine (Submodule.span_le (p := LinearMap.eqLocus ζ' ζ)).2 ?_ ((k1 p N).2.1 _ inferInstance f a t)
    rintro f ⟨k, ρ, i, j, r, u, v⟩
    have F : isLocallyFixedByKernel q ρ (Pi.single j 1) := u.mono fun x y w => by rw [y ((H.2.2.1 x).2.2.1 w), map_one, End.one_apply]
    obtain ⟨l, c1, e1⟩ := xn_h k1 k2 H r F (LinearMap.proj i)
    simp only [E] at v
    refine (point_apply_eq_of_eventuallyEq z' v).trans ((V k ρ r (LinearMap.proj i ∘ₗ LinearMap.applyₗ (Pi.single j 1))).trans (((hS _ ρ r).2.2.2.2 _ _ _ F e1).trans ((bs l c1 ?_).trans (point_apply_eq_of_eventuallyEq z (v.trans e1)).symm)))
    have w := q.toMonoidHom.isOpenMap_of_sigmaCompact s q.continuous
    have := (w.prodMap w).map_nhds_eq (x := 1) (q.continuous.prodMap q.continuous).continuousAt
    rw [IsLocallyInvariantUnder, show (1 : X.E × X.E) = Prod.map q.toMonoidHom q.toMonoidHom 1 by simp [Prod.ext_iff], ← this, eventually_map, j_range_eq_pi_ker]
    filter_upwards [(continuous_mul.tendsto' (1 : N × N) 1 (by simp)).eventually e1, (continuous_fst.tendsto' (1 : N × N) 1 rfl).eventually e1, (continuous_snd.tendsto' (1 : N × N) 1 rfl).eventually u] with x a1 a2 a3 a4
    refine .trans (.trans (congrArg l (map_mul q _ _).symm) a1.symm) (.trans ?_ a2)
    simp only [map_mul ρ, a3 a4, mul_one]
end ProPGrothendieck.IR.J2
