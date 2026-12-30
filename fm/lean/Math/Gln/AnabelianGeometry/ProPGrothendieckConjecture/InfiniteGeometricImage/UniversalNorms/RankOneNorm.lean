import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.IndexDivisibility
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.U
open Filter Polynomial ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V : Subgroup Y.Q} {k : MulAut Y.Q}
theorem eqOnHomology_unipotent_of_pow (c : Continuous k) (cr : IsOpenCharacteristicSubgroup V) {n m : ℕ} (n0 : n ≠ 0) (h : EqOnHomology V ((pb (k ^ n) - 1) ^ m) 0)
    (f : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ k = f) : ∃ m, EqOnHomology V ((pb k - 1) ^ m) 0 := by
  classical
  obtain ⟨g, x, l, -, B⟩ := exists_surface_generators_dual_basis Y cr.1
  have e := Ke_of_Cr cr c
  have h1 := (Eo_aeval_pb_iff_aeval_matrix B (continuous_coe_pow c n) (e.pow n) ((X - 1) ^ m)).1 (by simpa using h)
  rw [B.pow c e, map_pow (zC p).mapMatrix] at h1
  have on := fun β => m0_ev (β := β) (m0_on B f)
  have k1 := Eo_aeval_pb_iff_aeval_matrix B c e
  generalize (zC p).mapMatrix (mx l (Subtype.val ∘ x) k) = A at h1 on k1
  have r : ∀ β ∈ A.charpoly.roots, β = 1 := fun β o => by
    have u := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots o)
    have : Nontrivial (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ_[p]) := not_subsingleton_iff_nontrivial.1 fun _ => by simp at u
    have v := spectrum.subset_polynomial_aeval _ ((X - 1) ^ m) ⟨_, spectrum.pow_mem_pow A n u, rfl⟩
    rw [h1, spectrum.zero_eq] at v
    have w : β ^ n = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero (n := m) (by simpa only [eval_pow, eval_sub, eval_X, eval_one] using Set.mem_singleton_iff.1 v))
    exact HyperbolicCurves.pow_injective_of_norm_sub_one_le Y.odd (on β u) (by simp) n0 (by simpa using w)
  refine ⟨A.charpoly.roots.card, ?_⟩
  have := (k1 A.charpoly).2 A.aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic, Multiset.eq_replicate_card.2 r] at this
  simpa using this
theorem r1_rk (c : Continuous k) (cr : IsOpenCharacteristicSubgroup V) {m : ℕ} (h : EqOnHomology V ((pb k - 1) ^ m) 0)
    (H : ∀ N, IsUnipotentLogarithm V k N → ∀ l : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom V (l i)) → ¬ LinearIndependent ℂ_[p] (N ∘ l))
    {l l' : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V l) (b : IsZeroExtendedHom V l') : ∃ α β : ℂ_[p], (α ≠ 0 ∨ β ≠ 0) ∧ α • (pb k - 1) l + β • (pb k - 1) l' = 0 := by
  have h' : EqOnHomology V ((pb k - 1) ^ (m + 1)) 0 := fun l a => by rw [pow_succ', Module.End.mul_apply, h l a]; simp
  let g : ℂ_[p][X] := ∑ i ∈ Finset.range (m + 1), C ((-1) ^ i / (i + 1) : ℂ_[p]) * X ^ i
  obtain ⟨u, v, e⟩ : IsCoprime (X ^ (m + 1)) g := (irreducible_X.coprime_iff_not_dvd.2 (by
    rw [X_dvd_iff]; simp [g, Finset.sum_range_succ', -map_div₀])).pow_left
  have n : ∑ i ∈ Finset.range (m + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ (i + 1) = aeval (pb k - 1) (X * g) := by
    simp only [g, Finset.mul_sum, map_sum, map_mul, map_pow (aeval _), aeval_X, aeval_C, ← Algebra.smul_def, mul_smul_comm, pow_succ']
  have w : ∀ l, IsZeroExtendedHom V l → IsZeroExtendedHom V (aeval (pb k - 1) v l) ∧ aeval (pb k - 1) (X * g) (aeval (pb k - 1) v l) = (pb k - 1) l := fun l a => ⟨by
    have := Ho_aeval_pb c (Ke_of_Cr cr c) (v.comp (X - 1)) a
    rwa [aeval_comp, map_sub, aeval_X, map_one] at this, by
    have : X * g * v = X - X * u * X ^ (m + 1) := by linear_combination X * e
    rw [← Module.End.mul_apply, ← map_mul, this, map_sub, map_mul, map_pow, aeval_X, LinearMap.sub_apply, Module.End.mul_apply, h' l a]
    simp⟩
  obtain ⟨γ, s, i, o⟩ := Fintype.not_linearIndependent_iff.1 (H _ ⟨m + 1, h', rfl⟩ ![aeval (pb k - 1) v l, aeval (pb k - 1) v l'] (Fin.forall_fin_two.2 ⟨(w l a).1, (w l' b).1⟩))
  rw [n, Fin.sum_univ_two] at s
  refine ⟨γ 0, γ 1, by fin_cases i; exacts [.inl o, .inr o], ?_⟩
  rw [← (w l a).2, ← (w l' b).2]
  exact s
theorem r1_sq (c : Continuous k) (cr : IsOpenCharacteristicSubgroup V) {m : ℕ} (h : EqOnHomology V ((pb k - 1) ^ m) 0)
    (H : ∀ N, IsUnipotentLogarithm V k N → ∀ l : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom V (l i)) → ¬ LinearIndependent ℂ_[p] (N ∘ l))
    {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V l) (n : ℕ) : (pb (k ^ n) - 1) l = (n : ℂ_[p]) • (pb k - 1) l := by
  have s : (pb k - 1) ((pb k - 1) l) = 0 := by
    obtain ⟨α, β, o, e⟩ := r1_rk c cr h H a (l' := (pb k - 1) l) (by
      have := Ho_aeval_pb c (Ke_of_Cr cr c) (X - 1) a
      rwa [map_sub, aeval_X, map_one] at this)
    by_cases a0 : α = 0
    · simpa [a0, o.resolve_left (not_not.2 a0), -LinearMap.sub_apply] using e
    have : ∀ j : ℕ, α ^ j • (pb k - 1) l = (-β) ^ j • ((pb k - 1) ^ (j + 1)) l := fun j => by
      induction j with
      | zero => simp
      | succ j i =>
        rw [pow_succ' α, mul_smul, smul_comm, eq_neg_of_add_eq_zero_left e, ← neg_smul, smul_comm, ← map_smul, i, map_smul, smul_smul, ← pow_succ',
          ← Module.End.mul_apply, ← pow_succ']
    have t := this m
    rw [pow_succ', Module.End.mul_apply, h l a, LinearMap.zero_apply, map_zero, smul_zero] at t
    rw [(smul_eq_zero.1 t).resolve_left (pow_ne_zero _ a0), map_zero]
  rw [← pb_pow₂]
  induction n with
  | zero => simp
  | succ n i =>
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add] at i s
    rw [pow_succ', LinearMap.sub_apply, Module.End.mul_apply, i, map_add, map_smul, s]
    simp only [Module.End.one_apply, zero_add, Nat.cast_succ, add_smul, one_smul, LinearMap.sub_apply]
    abel
theorem r1_key {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (hI : IsIntersectionPairingFamily I) {U O : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q)) (co : IsOpenCharacteristicSubgroup O) (OU : O ≤ U) (h1 : HasMultiplier₂ k 1)
    (tr : ∀ y, y⁻¹ * k y ∈ O) (rk : ∀ y ∈ O, ∀ y' ∈ O, ∀ z z', (I O y (k z) - I O y z) * (I O y' (k z') - I O y' z') = (I O y (k z') - I O y z') * (I O y' (k z) - I O y' z))
    {y z} (hy : y ∈ O) (hz : z ∈ O) : (O.relIndex U : ℤ_[p]) ∣ I U y (k z) - I U y z := by
  classical
  have no := normal_of_Cr co
  have := O.quotient_finite_of_isOpen co.1
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have b (g : Y.Q) {w} (o : w ∈ O) : g⁻¹ * w * g ∈ O := by simpa using no.conj_mem w o g⁻¹
  have kk : ∀ y ∈ O, ∀ g z, I O y (k (g⁻¹ * z * g)) = I O y (g⁻¹ * k z * g) := fun y o g z => by
    rw [← congrFun (form_comp_conj (u_ho hI co.1 o) (tr g))]
    simp [mul_assoc]
  have sm : ∀ y ∈ O, I U y (k z) - I U y z = ∑ g : U ⧸ O.subgroupOf U, (I O y (k (g.out.1⁻¹ * z * g.out)) - I O y (g.out.1⁻¹ * z * g.out)) := fun y o => by
    obtain ⟨-, -, c2⟩ := (hI U oU).2.2.2.1 O OU co.1 y o
    rw [c2 z fun g _ => b g hz, c2 _ fun g _ => b g (co.2 k h1.1 z hz), AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
    simp only [kk y o]
  by_cases s0 : I U y (k z) - I U y z = 0
  · rw [s0]; exact dvd_zero _
  have r1 : ∀ y' ∈ O, ∀ z', (I U y (k z) - I U y z) * (I O y' (k z') - I O y' z') = (I O y (k z') - I O y z') * (I U y' (k z) - I U y' z) := fun y' o z' => by
    rw [sm y hy, sm y' o, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => rk y hy y' o _ _
  have iv : ∀ g ∈ U, ∀ w ∈ O, I U (conj g y) w = I U y w := fun g o w m => by
    rw [(hI U oU).2.1, (hI U oU).2.1 y]
    exact congrArg _ (congrFun (form_comp_conj (u_ho hI oU (OU m)) o) y)
  refine ⟨I O y (k z) - I O y z, ?_⟩
  rw [sm y hy, Finset.sum_congr rfl fun g _ => show _ = I O y (k z) - I O y z from ?_, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  · rfl
  have j := (hI O co.1).2.2.1 _ _ (hasMultiplier_conj_one g.out.1) (Ke_of_Cr co (hasMultiplier_conj_one g.out.1).1) y
  have e : ∀ w, I O y (g.out.1⁻¹ * w * g.out) = I O (conj g.out.1 y) w := fun w => by
    have := j (g.out.1⁻¹ * w * g.out)
    rw [Units.val_one, one_mul] at this
    rw [← this]
    simp [mul_assoc]
  rw [kk y hy, e, e]
  refine mul_left_cancel₀ s0 ?_
  rw [r1 (conj g.out.1 y) (no.conj_mem y hy _), r1 y hy, iv _ g.out.2 _ hz, iv _ g.out.2 _ (co.2 k h1.1 z hz)]
theorem r1_of (_ : U.DualsAreNorms) : R1 := by
  classical
  intro p hp Y k hk vu H U cr
  by_contra! ne
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨N, -, cN, hN⟩ := exists_lefschetz_ne_zero_near_one (Y := Y) (U := ⊤) isOpen_univ
  have := normal_of_Cr cN
  obtain ⟨n₀, n0, h0, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cN hk.1)
  have pp := (hN _ (continuous_coe_pow hk.1 n₀) h0).1
  obtain ⟨c, dp⟩ := dp_of p Y.Q U (proP_surfaceGroup Y) finite_forms_zmod cr
  have un : ∀ V, IsOpenCharacteristicSubgroup V → ∀ e : ℕ, (∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ ⇑(k ^ e) = f) → ∃ m, EqOnHomology V ((pb (k ^ e) - 1) ^ m) 0 := fun V cV e f => by
    obtain ⟨n, a, _, m, b, -⟩ := vu (k ^ e) (Subgroup.npow_mem_zpowers k e) V cV
    exact eqOnHomology_unipotent_of_pow (continuous_coe_pow hk.1 e) cV a b f
  obtain ⟨-, u0⟩ := dp _ pp 0 U (by simp)
  rw [← pow_mul, zero_add] at u0
  obtain ⟨m₀, u0⟩ := un U cr _ u0
  obtain ⟨g, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y cr.1
  obtain ⟨y₀, y0, z₀, z0, b0⟩ : ∃ y ∈ U, ∃ z ∈ U, I U y ((k ^ (n₀ * p ^ c)) z) - I U y z ≠ 0 := by
    by_contra! q
    refine ne _ (mul_ne_zero n0 (pow_ne_zero c hp.1.ne_zero)) fun m a => funext fun z => ?_
    change m ((k ^ (n₀ * p ^ c)) z) = m z
    by_cases o : z ∈ U
    · rw [B.2 m a, B.2 m a z]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨y, u, e⟩ := ((hI U cr.1).1 _).1 (B.1 i).1
      rw [← e, sub_eq_zero.1 (q y u z o)]
    · rw [a.2.1 z o, a.2.1 _ (mt ((Ke_of_Cr cr (continuous_coe_pow hk.1 _)).2 z).1 o)]
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 b0) p1
  have z {V} {f : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom V f) : f 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
  let O : Subgroup Y.Q := ⟨⟨⟨{y | y ∈ U ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y}, fun a b => ⟨mul_mem a.1 b.1, fun l o => o.2.2 _ a.1 _ b.1 ▸ (a.2 l o).add (b.2 l o)⟩⟩, one_mem _, fun l o => z o ▸ dvd_zero _⟩,
    fun {y} a => ⟨inv_mem a.1, fun l o => by rw [eq_neg_of_add_eq_zero_left ((o.2.2 _ (inv_mem a.1) _ a.1).symm.trans ((congrArg l (inv_mul_cancel y)).trans (z o)))]; exact (a.2 l o).neg_right⟩⟩
  have OU : O ≤ U := fun _ a => a.1
  have co : IsOpenCharacteristicSubgroup O := ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [cr.1.mem_nhds U.one_mem, eventually_all.2 fun i => (B.1 i).1.1.continuousAt.eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.1.pos : (0 : ℝ) < p) (-n : ℤ)))] with y a b
    refine ⟨a, fun f o => ?_⟩
    rw [B.z o y]
    exact Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (by simpa [z (B.1 i).1] using b i))).mul_right _),
    fun k ck y a => ⟨cr.2 k ck y a.1, fun f o => a.2 _ (isForm_comp_of_isOpenInvariant o ck (Ke_of_Cr cr ck))⟩⟩
  have pO y (a : y ∈ U) : y ^ p ^ n ∈ O := ⟨pow_mem a _, fun f o => by rw [Ho_apply_pow o a]; exact ⟨_, by push_cast; rfl⟩⟩
  obtain ⟨u1, u2⟩ := dp _ pp n O fun _ => .rfl
  rw [← pow_mul] at u1 u2
  obtain ⟨m, u2⟩ := un O co _ u2
  have d := r1_key hI cr.1 co OU (by simpa using hasMultiplier_pow hk _) u1 (fun y a y' b z z' => by
    obtain ⟨α, β, o, e⟩ := r1_rk (continuous_coe_pow hk.1 _) co u2 (H O co _) (isForm_padicComplex_comp (u_ho hI co.1 a)) (isForm_padicComplex_comp (u_ho hI co.1 b))
    have e1 := congrFun e z
    have e2 := congrFun e z'
    simp only [Pi.add_apply, Pi.smul_apply, LinearMap.sub_apply, Pi.sub_apply, LinearMap.funLeft_apply, Module.End.one_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply] at e1 e2
    refine zC_injective ?_
    simp only [map_mul, map_sub]
    rcases o with o | o <;> refine mul_left_cancel₀ o ?_
    · linear_combination (zC p (I O y' ((k ^ (n₀ * p ^ (n + c))) z')) - zC p (I O y' z')) * e1 - (zC p (I O y' ((k ^ (n₀ * p ^ (n + c))) z)) - zC p (I O y' z)) * e2
    · linear_combination (zC p (I O y ((k ^ (n₀ * p ^ (n + c))) z)) - zC p (I O y z)) * e2 - (zC p (I O y ((k ^ (n₀ * p ^ (n + c))) z')) - zC p (I O y z')) * e1) (pO _ y0) (pO _ z0)
  have e := congrFun (r1_sq (continuous_coe_pow hk.1 _) cr u0 (H U cr _) (isForm_padicComplex_comp (u_ho hI cr.1 y0)) (p ^ n)) z₀
  rw [← pow_mul, mul_assoc, ← pow_add, add_comm c] at e
  replace e : I U y₀ ((k ^ (n₀ * p ^ (n + c))) z₀) - I U y₀ z₀ = (p ^ n : ℕ) * (I U y₀ ((k ^ (n₀ * p ^ c)) z₀) - I U y₀ z₀) := zC_injective (by
    rw [map_mul, map_sub, map_sub, map_natCast]; exact e)
  rw [map_pow, intersectionPairing_pow_pow hI cr.1 y0 (cr.2 _ (continuous_coe_pow hk.1 _) _ z0), intersectionPairing_pow_pow hI cr.1 y0 z0, ← mul_sub, e] at d
  obtain ⟨r, hr⟩ := ((Nat.cast_dvd_cast (pow_card_dvd_relIndex_of_dual_basis B (O := O) (n := n) fun y a i => a.2 _ (B.1 i).1)).trans d)
  have k4 := congrArg norm hr
  simp only [norm_mul, Nat.cast_pow, norm_pow, PadicInt.norm_p, Fintype.card_sum, Fintype.card_fin] at k4
  have g2 : 2 ≤ g := sf.1
  refine hn.not_ge (le_of_mul_le_mul_left (a := ((p : ℝ)⁻¹ ^ n) ^ 3) ?_ (by positivity))
  calc _ = _ := by ring
    _ = _ := k4
    _ ≤ ((p : ℝ)⁻¹ ^ n) ^ (g + g) := mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    _ ≤ ((p : ℝ)⁻¹ ^ n) ^ 4 := pow_le_pow_of_le_one (by positivity) (pow_le_one₀ p0.le p1.le) (by omega)
    _ = _ := by ring
end ProPGrothendieck.SO.U
