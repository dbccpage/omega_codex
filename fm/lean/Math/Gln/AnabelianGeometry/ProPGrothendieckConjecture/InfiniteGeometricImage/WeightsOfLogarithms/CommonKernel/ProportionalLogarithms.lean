import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.UnipotentFixesLine

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (W2 UnipotentRoots)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : SurfaceGroupOuterActions.Fam p Z.E} {O O₁ : Subgroup Y.Q} {k k' : MulAut Y.Q} {l l₁ : Y.Q → ℂ_[p]} {γ : ℂ_[p]}
variable (k k' γ) in
def f1S : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l = γ • lg k l
theorem baseChange_matrix_smul {n : ℕ} (c : ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) : bc (c • A) = algebraMap ℚ_[p] ℂ_[p] c • bc A := by ext i j; simp
theorem f1_cm {n : ℕ} {g A B : Matrix (Fin n) (Fin n) ℚ_[p]} {μ : ℚ_[p]} (z : μ ≠ 0) (h : bc A = γ • bc B) (c : Commute g (μ • B)) : Commute g A := by
  replace c : g * B = B * g := by simpa [smul_smul, inv_mul_cancel₀ z] using (c.smul_right μ⁻¹).eq
  refine map_injective (algebraMap ℚ_[p] ℂ_[p]).injective ?_
  have := congrArg bc c
  simp only [bc, Matrix.map_mul] at this h ⊢
  rw [h, mul_smul_comm, smul_mul_assoc, this]
theorem log_baseChange_eq_smul_of_proportional {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ} (K : layerInCoordinates O ρ φ) (o : IsOpenCharacteristicSubgroup O) {J : Subgroup Z.E} (hJ : ∀ e ∈ J, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) {e e'} (m : e ∈ J) (m' : e' ∈ J) (h : f1S (Z.κ e) (Z.κ e') γ) :
    lm p (bc (ρ e'⁻¹)) = γ • lm p (bc (ρ e⁻¹)) := sub_eq_zero.1 (K.z fun x => by
  rw [sub_mulVec, smul_mulVec, map_sub, map_smul, ← K.logarithm_eq_matrix_mulVec hJ m, ← K.logarithm_eq_matrix_mulVec hJ m', h O o _ ((K.2.2.1 _).2 ⟨x, rfl⟩), sub_self])
theorem f1_q {J : Subgroup Z.E} (hJ : ∀ e ∈ J, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) {e e'} (m : e ∈ J) (m' : e' ∈ J) (o : IsOpenCharacteristicSubgroup O) (a : IsZeroExtendedHom O l) (z : lg (Z.κ e) l ≠ 0) (h : f1S (Z.κ e) (Z.κ e') γ) : ∃ μ : ℚ_[p], γ = algebraMap _ _ μ := by
  obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
  replace K : layerInCoordinates O ρ φ := K
  obtain ⟨A, -, b, -⟩ := K.la (hJ _ (inv_mem m))
  obtain ⟨A', -, b', -⟩ := K.la (hJ _ (inv_mem m'))
  have q := log_baseChange_eq_smul_of_proportional K o hJ m m' h
  rw [b, b'] at q
  obtain ⟨i, j, u⟩ : ∃ i j, bc A i j ≠ 0 := by
    by_contra! u
    obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 a
    exact z (by rw [K.logarithm_eq_matrix_mulVec hJ m, b, show bc A = 0 from Matrix.ext u, zero_mulVec, map_zero])
  exact ⟨A' i j / A i j, by rw [map_div₀]; exact eq_div_of_mul_eq u (congrFun (congrFun q i) j).symm⟩
variable (sw : IsInertiaFamily 𝓦 Θ)
include sw
theorem f1_ho (m : k ∈ GeometricInertiaUnion 𝓦) (o : IsOpenCharacteristicSubgroup O) (h : IsZeroExtendedHom O l) : IsZeroExtendedHom O (lg k l) ∧ (∀ a : ℂ_[p], lg k (a • l) = a • lg k l) ∧ ∀ r : ℕ, lg (k ^ r) l = (r : ℂ_[p]) • lg k l ∧ ∀ N, IsUnipotentLogarithm O (k ^ r) N → N l = (r : ℂ_[p]) • lg k l := by
  obtain ⟨I, hI, e, he, -, rfl⟩ := m
  obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
  replace K : layerInCoordinates O ρ φ := K
  have hJ := fun e m => ((sw.2.2.1 I hI).2.2.2.1 e m).1
  exact ⟨K.ho hJ he h, K.sm hJ he h, fun r => ⟨K.np hJ he h r, fun N g => K.Lgv hJ he g h⟩⟩
theorem exists_proportional_logarithms (hW : ∀ W, ¬ W2 (GeometricInertiaUnion 𝓦) W) (ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) s O G) (m : k ∈ GeometricInertiaUnion 𝓦) (o₁ : IsOpenCharacteristicSubgroup O₁) (h₁ : IsZeroExtendedHom O₁ l₁) (z : lg k l₁ ≠ 0) (m' : k' ∈ GeometricInertiaUnion 𝓦) : ∃ γ, f1S k k' γ := by
  have c := continuous_of_mem_Sd k m
  have c' := continuous_of_mem_Sd k' m'
  have ab : ∀ O, IsOpenCharacteristicSubgroup O → O ≤ O₁ → ∃ γ : ℂ_[p], ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l = γ • lg k l := fun O o le => by_contra fun no => by
    obtain ⟨s, G, u⟩ := ug O o
    obtain ⟨r, r0, a⟩ := u.2.2.1 k m
    obtain ⟨r', r0', a'⟩ := u.2.2.1 k' m'
    obtain ⟨-, N, g⟩ := u.2.2.2.1 (k ^ (r * r')) (by rw [pow_mul]; exact pow_mem a _)
    obtain ⟨-, N', g'⟩ := u.2.2.2.1 (k' ^ (r * r')) (by rw [pow_mul']; exact pow_mem a' _)
    refine hW O ⟨o, k, m, k', m', _, N, N', g, g', fun a b E => ?_⟩
    have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → a • lg k l + b • lg k' l = 0 := fun l h => by
      have : a • N l + b • N' l = 0 := E l h
      rw [((f1_ho sw m o h).2.2 _).2 N g, ((f1_ho sw m' o h).2.2 _).2 N' g', smul_comm a, smul_comm b, ← smul_add] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (mul_ne_zero r0 r0'))
    obtain rfl : b = 0 := by_contra fun b0 => no ⟨b⁻¹ * -a, fun l h => by rw [mul_smul, neg_smul, neg_eq_of_add_eq_zero_right (q l h), inv_smul_smul₀ b0]⟩
    refine ⟨by_contra fun a0 => z (f1_inj o.1 (f1_ho sw m o₁ h₁).1 fun y my => ?_), rfl⟩
    have := q _ (isForm_indicator_of_le o.1 le h₁)
    rw [zero_smul, add_zero] at this
    rw [← log_indicator_apply_of_mem o c l₁ my, (smul_eq_zero.1 this).resolve_left a0]; rfl
  have dn : ∀ O O', IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → ∀ γ : ℂ_[p], (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O' l → lg k' l = γ • lg k l) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l = γ • lg k l := fun O O' o o' le γ h l a =>
    sub_eq_zero.1 (f1_inj o'.1 (f1_hs (f1_ho sw m' o a).1 (f1_ho sw m o a).1 γ) fun y my => by
      show lg k' l y - γ * lg k l y = 0
      rw [← log_indicator_apply_of_mem o' c' l my, ← log_indicator_apply_of_mem o' c l my, h _ (isForm_indicator_of_le o'.1 le a)]; simp)
  obtain ⟨γ, h⟩ := ab O₁ o₁ le_rfl
  refine ⟨γ, fun O o => ?_⟩
  have o' : IsOpenCharacteristicSubgroup (O ⊓ O₁) := ⟨o.1.inter o₁.1, fun g cg u a => ⟨o.2 g cg u a.1, o₁.2 g cg u a.2⟩⟩
  obtain ⟨γ', h'⟩ := ab _ o' inf_le_right
  obtain rfl : γ = γ' := smul_left_injective ℂ_[p] z ((h _ h₁).symm.trans (dn _ _ o₁ o' inf_le_right _ h' _ h₁))
  exact dn _ _ o o' inf_le_left _ h'
theorem f1_w1 (m : k ∈ GeometricInertiaUnion 𝓦) (h : ∀ k' ∈ GeometricInertiaUnion 𝓦, ∃ γ, f1S k k' γ) {s e} (w : W1 (GeometricInertiaUnion 𝓦) s e) : W1 {k} s e := by
  classical
  intro O o k₀ hk
  replace hk : k = k₀ := Eq.symm hk
  subst hk
  obtain ⟨c, c1, c2⟩ := w O o _ m
  choose g hg using h
  let R : List (GeometricInertiaUnion 𝓦) → List ({k} : Set (MulAut Y.Q)) := List.map fun _ => ⟨k, rfl⟩
  let Λ : List (GeometricInertiaUnion 𝓦) → ℂ_[p] := fun w => (w.map fun x => g x.1 x.2).prod
  have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ w : List (GeometricInertiaUnion 𝓦), IsZeroExtendedHom O ((R w).foldr (lg ·.1) l) ∧ w.foldr (lg ·.1) l = Λ w • (R w).foldr (lg ·.1) l := fun l a w => by
    induction w with
    | nil => exact ⟨a, (one_smul _ _).symm⟩
    | cons x w i =>
      refine ⟨(f1_ho sw m o i.1).1, ?_⟩
      show lg x.1 (w.foldr (lg ·.1) l) = (g x.1 x.2 * Λ w) • lg k ((R w).foldr (lg ·.1) l)
      rw [i.2, (f1_ho sw x.2 o i.1).2.1, hg x.1 x.2 O o _ i.1, smul_smul, mul_comm]
  refine ⟨c.sum fun w a => .single (R w) (a * Λ w), fun w u => ?_, fun l a => ?_⟩
  · obtain ⟨v, v1, v2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum u)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset v2), List.length_map]
    exact c1 v v1
  · rw [c2 l a, Finsupp.sum_sum_index (h := fun (w : List ({k} : Set (MulAut Y.Q))) (a : ℂ_[p]) => a • w.foldr (lg ·.1) l) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _]
    refine congrArg _ (Finsupp.sum_congr fun w _ => ?_)
    rw [Finsupp.sum_single_index (h := fun (w : List ({k} : Set (MulAut Y.Q))) (a : ℂ_[p]) => a • w.foldr (lg ·.1) l) (zero_smul _ _), (q l a w).2, smul_smul]
theorem pow_congr_conj_of_log_eq_integral_smul (lf : LF) (hi : InnerOverFieldAtAllDepths) {I} (hI : I ∈ 𝓦) {ε ε' : Z.E} (m : ε ∈ I) (pe : Z.pr ε = 1) (m' : ε' ∈ I) (pe' : Z.pr ε' = 1) (h : ∀ k' ∈ GeometricInertiaUnion 𝓦, ∃ γ, f1S (Z.κ ε) k' γ) {μ : ℤ_[p]} (z : (μ : ℚ_[p]) ≠ 0)
    (S : f1S (Z.κ ε) (Z.κ ε') (algebraMap ℚ_[p] ℂ_[p] μ)) : ∃ (a : ℕ → ℕ) (c : Y.Q), ∀ N : OpenSubgroup Y.Q, ∀ᶠ n in atTop, ∀ y, (Z.κ ε' y)⁻¹ * (c * (Z.κ ε ^ a n) y * c⁻¹) ∈ N := by
  have hJ := fun e m => ((sw.2.2.1 I hI).2.2.2.1 e m).1
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ω, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (u.map fun i => ε ^ μ.appr i) (by simp)
  replace t : Tendsto (fun i => ε ^ μ.appr i) u (𝓝 ω) := t
  have mω : ω ∈ I := (sw.2.2.1 I hI).1.mem_of_tendsto t (.of_forall fun i => pow_mem m _)
  have pω : Z.pr ω = 1 := tendsto_nhds_unique ((Z.con.2.2.tendsto ω).comp t) (tendsto_const_nhds.congr fun i => by simp [pe])
  have mτ : ε' * ω⁻¹ ∈ I := mul_mem m' (inv_mem mω)
  have fo := lf p Y (Z.κ (ε' * ω⁻¹)) (continuous_kappa Z _) fun O o => by
    obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
    replace K : layerInCoordinates O ρ φ := K
    let r : Z.E →* SenTheoryCharts.Mx (Fin n) ℚ_[p] := ρ
    have cr : Continuous r := K.1.1
    obtain ⟨A, a, b, -⟩ := K.la (hJ _ (inv_mem m))
    obtain ⟨A', a', b', -⟩ := K.la (hJ _ (inv_mem m'))
    obtain ⟨B, a'', -⟩ := K.la (hJ _ (inv_mem mω))
    obtain rfl : B = (μ : ℚ_[p]) • A := f1_lim (r := r) cr (t.inv.congr fun i => (inv_pow _ _).symm) ((f1_ap μ).mono_left ul) a a''
    obtain rfl : A' = (μ : ℚ_[p]) • A := map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (b'.symm.trans ((log_baseChange_eq_smul_of_proportional K o hJ m m' S).trans ((congrArg _ b).trans (baseChange_matrix_smul _ A).symm)))
    obtain ⟨d, d0, hd⟩ := f1_tor (r := r) cr (G := I ⊓ Z.pr.ker) ⟨I.inv_mem mω, Z.pr.ker.inv_mem pω⟩ ⟨I.inv_mem m', Z.pr.ker.inv_mem pe'⟩ a'' a' fun e me => by
      obtain ⟨γ, q⟩ := h _ ⟨I, hI, e⁻¹, I.inv_mem me.1, Z.pr.ker.inv_mem me.2, rfl⟩
      obtain ⟨D, x, y, -⟩ := K.la (hJ _ me.1)
      have := log_baseChange_eq_smul_of_proportional K o hJ m (I.inv_mem me.1) q
      rw [inv_inv, y, b] at this
      exact ⟨D, x, fun g w => f1_cm z this w⟩
    refine ⟨d, d0, fun l hl => ?_⟩
    obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 hl
    rw [← map_pow, K.isMatrixOfOperator_pullback, ← inv_pow, map_pow, _root_.mul_inv_rev, show ρ (ω⁻¹⁻¹ * ε'⁻¹) ^ d = 1 from hd]
    simp
  obtain ⟨c, hc⟩ : Z.κ (ε' * ω⁻¹) ∈ In Y := by
    rw [← inv_mem_iff, ← map_inv]
    exact hi p Y _ (hJ _ (inv_mem mτ)) fun c => let ⟨_, _, q⟩ := c6_lev Z c; q.2.2.1 _ (hJ _ mτ) fo
  refine ⟨μ.appr, c, fun N => ?_⟩
  obtain ⟨O, o, le⟩ := exists_Cr_subset_of_isOpen Y N.isOpen N.one_mem
  let H : Subgroup Z.E := ⟨⟨⟨{e | ∀ y, y⁻¹ * Z.κ e y ∈ O}, fun {a b} x x' y => by simpa [mul_assoc] using mul_mem (x' y) (x (Z.κ b y))⟩, fun y => by simp⟩, fun {a} x y => by simpa using inv_mem (x (Z.κ a⁻¹ y))⟩
  have := O.quotient_finite_of_isOpen o.1
  obtain ⟨i, hi⟩ := (eventually_all.2 fun r : Y.Q ⧸ O => ((tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf (hJ _ m) r.out).const_mul r.out⁻¹).eventually_mem (o.1.mem_nhds (by simp))).exists
  have mi : ε ^ p ^ i ∈ H := fun y => by
    obtain ⟨v, q⟩ := QuotientGroup.mk_out_eq_mul O y
    have := mul_mem (mul_mem v.2 (hi y)) (inv_mem (o.2 _ (continuous_kappa Z (ε ^ p ^ i)) _ v.2))
    rw [q] at this
    simpa [mul_assoc] using this
  refine (eventually_ge_atTop i).mono fun n hn y => le ?_
  have mh : (ε ^ μ.appr n)⁻¹ * ω ∈ H := fun y => (O.isClosed_of_isOpen o.1).mem_of_tendsto (((((k_con Z).comp (.prodMk_left y)).tendsto _).comp (t.const_mul (ε ^ μ.appr n)⁻¹)).const_mul y⁻¹)
    (((eventually_ge_atTop n).filter_mono ul).mono fun j hj => by
      obtain ⟨d, hd⟩ := (pow_dvd_pow p hn).trans (PadicInt.dvd_appr_sub_appr μ n j hj)
      have : (ε ^ μ.appr n)⁻¹ * ε ^ μ.appr j ∈ H := by
        rw [← Nat.add_sub_cancel' (PadicInt.appr_mono μ hj), pow_add, inv_mul_cancel_left, hd, pow_mul]; exact pow_mem mi d
      exact this y)
  have e : Z.κ ε' y = c * Z.κ ω y * c⁻¹ := by simpa using (congrArg (· (Z.κ ω y)) hc).symm
  have := (normal_of_Cr o).conj_mem _ (o.2 _ (continuous_kappa Z ω) _ (H.inv_mem mh y)) c
  rw [e]
  simpa [mul_assoc] using this
theorem node_zpowers_of_proportional (ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) s O G) (m : k ∈ GeometricInertiaUnion 𝓦) (m' : k' ∈ GeometricInertiaUnion 𝓦) (S : f1S k k' γ) {x} (h : HoldsForPowersOnAllLayers p (.zpowers k) x) : HoldsForPowersOnAllLayers p (.zpowers k') x := ⟨h.1, fun O n o mx => by
  obtain ⟨P, -, i, H⟩ := h.2 O n o mx
  generalize x ^ n = t at H
  obtain ⟨r, r0, -, mr, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero i (Subgroup.mem_zpowers k)
  obtain ⟨s, G, u⟩ := ug O o
  obtain ⟨r', r0', N, g⟩ := exists_Lg_pow_of_mem_zpowers u m (k ^ r) (Subgroup.npow_mem_zpowers k r)
  have c := continuous_coe_pow (continuous_coe_pow (continuous_of_mem_Sd k m) r) r'
  have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l t = 0 := fun l a => by
    have := log_apply_eq_zero_of_forms_fixed o c (form_fixed_of_unipotent_of_keeps_line o c g (H _ (pow_mem mr r')).2) a
    rw [← pow_mul, ((f1_ho sw m o a).2.2 _).1] at this
    rw [S O o l a]
    exact mul_eq_zero_of_right γ ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (mul_ne_zero r0.ne' r0')))
  obtain ⟨I, hI, e, he, -, rfl⟩ := m'
  obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
  obtain ⟨d, d0, hd⟩ := layerInCoordinates.fx K (fun e m => ((sw.2.2.1 I hI).2.2.2.1 e m).1) he q
  let T : Subgroup (MulAut Y.Q) := ⟨⟨⟨{g | Continuous g ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l (g t) = l t}, fun {a b} x y => ⟨x.1.comp y.1, fun l w => (y.2 _ (isForm_comp_of_isOpenInvariant w x.1 (Ke_of_Cr o x.1))).trans (x.2 l w)⟩⟩, continuous_id, fun _ _ => rfl⟩,
    fun {a} x => ⟨continuous_inv_mulAut_of_t2 x.1, fun l w => by simpa using (x.2 _ (isForm_comp_of_isOpenInvariant w (continuous_inv_mulAut_of_t2 x.1) (Ke_of_Cr o (continuous_inv_mulAut_of_t2 x.1)))).symm⟩⟩
  refine ⟨T ⊓ .zpowers (Z.κ e), inf_le_right, relIndex_zpowers_ne_zero_of_pow_mem d0 ⟨⟨continuous_coe_pow (continuous_kappa Z e) d, hd⟩, Subgroup.npow_mem_zpowers _ d⟩, fun g w => ⟨(Ke_of_Cr o w.1.1).2, fun l l' a a' => ?_⟩⟩
  rw [zC_injective (w.1.2 _ (isForm_padicComplex_comp a)), zC_injective (w.1.2 _ (isForm_padicComplex_comp a'))]⟩
omit sw
theorem f1_of (lf : LF) (hi : InnerOverFieldAtAllDepths) (_ : UnipotentRoots) (vu : InertiaLongWordsVanish) (wa : InertiaLogWeight) (wc : InertiaWeightOne) (c6 : C6) (tf : PositiveWeightTower) (uf : U.IsotropicTowerHasNode) : F1 := fun p _ Y Z 𝓦 Θ h2 sw so mo hW => by
  obtain ⟨ju, vu⟩ := vu p Y Z 𝓦 Θ h2 sw so
  have ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) s O G := fun O o => let ⟨_, _, u⟩ := vu O o; ⟨_, _, u 1⟩
  obtain ⟨k, m, ni⟩ := c6 p Y Z 𝓦 Θ h2 sw so mo
  obtain ⟨I, hI, ε, he, pe, rfl⟩ := id m
  have hJ := fun e m => ((sw.2.2.1 I hI).2.2.2.1 e m).1
  obtain ⟨O, o, l, a, z⟩ : ∃ O, IsOpenCharacteristicSubgroup O ∧ ∃ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ∧ lg (Z.κ ε) l ≠ 0 := by
    by_contra! no
    obtain ⟨n, n0, q⟩ := lf p Y _ (continuous_kappa Z ε) fun O o => let ⟨_, _, _, K⟩ := k_ho (Z := Z) o; layerInCoordinates.fin K hJ he (no O o)
    exact ni n n0 q
  have h := fun k' (m' : k' ∈ GeometricInertiaUnion 𝓦) => exists_proportional_logarithms sw hW ug m o a z m'
  obtain ⟨σ, mσ, fσ, μ, μ0, S⟩ : ∃ σ ∈ I, ¬ IsOfFinOrder (ch σ) ∧ ∃ μ : ℤ_[p], (μ : ℚ_[p]) ≠ 0 ∧ f1S (Z.κ ε) (Z.κ (σ * ε * σ⁻¹)) (algebraMap ℚ_[p] ℂ_[p] μ) := by
    obtain ⟨t, ht, w⟩ := (mem_nhds_subtype _ _ _).1 (sw.2.2.1 I hI).2.2.2.2
    obtain ⟨g, g1, g2, g3⟩ := IR.exists_inertia_not_isOfFinOrder_cyclotomicChar Y.odd ht
    obtain ⟨σ, mσ, rfl⟩ : g ∈ I.map Z.pr := w (a := ⟨g, g2⟩) g1
    have q : ∀ σ ∈ I, ∃ μ : ℚ_[p], f1S (Z.κ ε) (Z.κ (σ * ε * σ⁻¹)) (algebraMap ℚ_[p] ℂ_[p] μ) := fun σ mσ => by
      have w := mul_mem (mul_mem mσ he) (inv_mem mσ)
      obtain ⟨γ, S⟩ := h _ ⟨I, hI, _, w, by simp [pe], rfl⟩
      obtain ⟨μ, rfl⟩ := f1_q hJ he w o a z S
      exact ⟨μ, S⟩
    obtain ⟨μ, S⟩ := q σ mσ
    obtain ⟨μ', S'⟩ := q σ⁻¹ (inv_mem mσ)
    have e : μ' * μ = 1 := (algebraMap ℚ_[p] ℂ_[p]).injective (smul_left_injective ℂ_[p] z (by
      have x := S O o l a
      have y := S' O o _ (isForm_comp_of_isOpenInvariant a (continuous_kappa Z σ) (Ke_of_Cr o (continuous_kappa Z σ)))
      rw [map_mul, map_mul, map_inv, ← inv_inv (Z.κ σ), inv_inv (Z.κ σ)⁻¹, log_inv_mul_mul_eq_comp, inv_inv] at x
      rw [inv_inv, map_mul, map_mul, map_inv, log_inv_mul_mul_eq_comp, show (l ∘ Z.κ σ) ∘ ⇑(Z.κ σ)⁻¹ = l from funext fun _ => by simp] at y
      simp only [map_mul, map_one, one_smul, mul_smul, ← x]
      funext v
      simpa using (congrFun y ((Z.κ σ)⁻¹ v)).symm))
    rcases le_total ‖μ‖ 1 with b | b
    · exact ⟨σ, mσ, g3, ⟨μ, b⟩, right_ne_zero_of_mul_eq_one e, S⟩
    · refine ⟨σ⁻¹, inv_mem mσ, by simpa [ch] using g3, ⟨μ', ?_⟩, left_ne_zero_of_mul_eq_one e, S'⟩
      rw [eq_inv_of_mul_eq_one_left e, norm_inv]; exact inv_le_one_of_one_le₀ b
  obtain ⟨α, c, R⟩ := pow_congr_conj_of_log_eq_integral_smul sw lf hi hI he pe (mul_mem (mul_mem mσ he) (inv_mem mσ)) (by simp [pe]) h μ0 S
  obtain ⟨X, x1, x2, x3, x4⟩ := tf p Y (Z.κ σ) (Z.κ ε) (ch σ) _ α c (hJ _ mσ) (hJ _ he) (Hm_kappa_ch h2 σ) fσ (Hm_one_of_mem_Sd h2 _ m) rfl
    (fun O o => (ju O o).imp fun r q w e l a => by simpa [List.foldr_map] using q (w.map fun x => ⟨x.1, Set.mem_of_eq_of_mem x.2 m⟩) (by simpa using e) l a)
    (f1_w1 sw m h (wa p Y Z 𝓦 Θ h2 sw so mo I hI σ mσ)) (fun O o k' e => wc p Y Z 𝓦 Θ h2 sw so mo I hI σ mσ fσ O o k' (Set.mem_of_eq_of_mem e m)) (by simpa using ni 1 one_ne_zero)
    fun N => (R N).mono fun n q y => by simpa using q (Z.κ σ y)
  obtain ⟨x, hx⟩ := uf p Y X {Z.κ ε} ⟨x1, by
    rintro _ rfl
    exact ⟨fun k' m' O o => let ⟨_, _, u⟩ := ug O o; exists_Lg_pow_of_mem_zpowers u m k' m', Hm_one_of_mem_Sd h2 _ m, x2, x3⟩, _, rfl, ni⟩ x4
  exact ⟨x, fun k' m' => let ⟨_, S⟩ := h k' m'; node_zpowers_of_proportional sw ug m m' S (node_of_le le_sup_left (hx _ rfl))⟩
end ProPGrothendieck.SO.F
