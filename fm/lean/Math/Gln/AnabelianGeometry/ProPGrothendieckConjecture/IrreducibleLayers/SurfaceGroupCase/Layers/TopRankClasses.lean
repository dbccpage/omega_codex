import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.OrderPCharacters

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup isZeroExtendedHom_pow)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E}
theorem go_min (gl : IrreducibleOnCofinalLayers p (ka G)) {d : X.Q} {j k₀ : ℕ} {O₀ O : Subgroup X.Q} (s₀ : IsOpenActionStableSubgroup O₀) (m₀ : d ^ p ^ k₀ ∈ O₀) (r : HasOrbitOfRank G O₀ (d ^ p ^ k₀) j)
    (H : ¬ ∃ (O : Subgroup X.Q) (k : ℕ), IsOpenCharacteristicSubgroup O ∧ d ^ p ^ k ∈ O ∧ HasOrbitOfRank G O (d ^ p ^ k) (j + 1)) (s : IsOpenActionStableSubgroup O) (l : O ≤ O₀) {e} (he : e ∈ G) (t : IsTrivialOnHomology O e) (k : ℕ) : LogKillsPowerClasses (d ^ p ^ k) e := by
  intro U m g sU a
  rw [← pow_mul, ← pow_add]
  by_cases z : d ^ p ^ (k + m) ∈ U
  swap
  · exact go_zero _ _ _ fun n => (a.2.1 _ fun b => z (go_out sU _ b)).trans (a.2.1 _ z).symm
  obtain ⟨u, f, hf, hd⟩ := r
  obtain ⟨V, lV, cV, -⟩ := exists_irreducible_layer_le gl (U ⊓ O) (sU.1.inter s.1)
  have sV := St_of_Cr cV
  obtain ⟨n, w⟩ := exists_pow_prime_pow_add_mem cV.1 (normal_of_stable_layer sV) d (k + m + k₀)
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  by_contra ne
  refine H ⟨V, _, cV, w, Fin.cons ⟨e, he⟩ u, Fin.cons (Set.indicator V g) fun i => Set.indicator V (f i),
    Fin.cases (go_res cV.1 (lV.trans inf_le_left) a) fun i => go_res cV.1 ((lV.trans inf_le_right).trans l) (hf i), ?_⟩
  have e0 : ∀ i, ActionLogarithm e (f i) (d ^ p ^ (k + m + k₀ + n)) = 0 := fun i => by
    rw [← go_cg s e _ (lV w).2]
    refine go_zero _ _ _ fun c => ?_
    generalize d ^ p ^ (k + m + k₀ + n) = y
    induction c with
    | zero => simp
    | succ c b => rw [pow_succ', map_mul, MulAut.mul_apply, ← b]; exact congrFun (t _ (go_res s.1 l (hf i))) _
  have e1 : ActionLogarithm e g (d ^ p ^ (k + m + k₀ + n)) = (p ^ (k₀ + n) : ℕ) * ActionLogarithm e g (d ^ p ^ (k + m)) := by
    rw [← go_pow sU e a z, ← pow_mul, ← pow_add, add_assoc (k + m)]
  have e2 : (of fun i c => ActionLogarithm (u i).1 (f c) (d ^ p ^ (k + m + k₀ + n))) = ((p ^ (k + m + n) : ℕ) : ℂ_[p]) • of fun i c => ActionLogarithm (u i).1 (f c) (d ^ p ^ k₀) := by
    ext i c
    rw [Matrix.smul_apply, of_apply, of_apply, smul_eq_mul, ← go_pow s₀ _ (hf c) m₀, ← pow_mul, ← pow_add]
    congr 3; omega
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, go_cg sV _ _ w, e0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  refine mul_ne_zero (by simp [e1, p0, ne]) ?_
  refine ne_of_eq_of_ne (congrArg det (Eq.trans ?_ e2)) (by rw [det_smul]; simp [p0, hd])
  ext i c
  simp [go_cg sV _ _ w]
theorem go_of (uv : UV) (kl : SurfaceDirectionsInSeriesRing) (tt : TT) (pd : LayerProjectionFormula) (js : FixedClassGivesDirection) : PowerOrbitsOfUnboundedRank := by
  intro p _ X G cl hj hk gl d n j
  induction j with
  | zero => exact ⟨⊤, 0, ⟨isOpen_univ, fun _ _ _ _ => trivial⟩, trivial, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
  obtain ⟨O₀, k₀, c₀, m₀, r⟩ := ih
  by_contra H
  obtain ⟨U, m, oU, dU, hm, md⟩ := exists_open_character_ne_zero d n
  obtain ⟨h', x', χ', u'⟩ := exists_Uv_of_UV_of_isOpen uv U oU
  obtain ⟨V, oV, lV, hV⟩ := go_phi u'
  obtain ⟨O, lO, cO, ir⟩ := exists_irreducible_layer_le gl (V ⊓ O₀) (oV.inter c₀.1)
  have s := St_of_Cr cO
  have lU : O ≤ U := (lO.trans inf_le_left).trans lV
  obtain ⟨h, x, χ, u⟩ := exists_Uv_of_UV_of_isOpen uv O cO.1
  obtain ⟨k, w⟩ := exists_pow_prime_pow_add_mem cO.1 (normal_of_stable_layer s) d 0
  generalize 0 + k = k at w
  have my : m (d ^ p ^ k) ≠ 0 := by
    rw [isZeroExtendedHom_pow hm dU]
    simp [md, (Fact.out : p.Prime).ne_zero]
  have cy : χ ⟨_, w⟩ ≠ 1 := fun e => my (by
    obtain ⟨c, a, b⟩ := go_exp u
    have := b _ (go_res cO.1 lU hm) _ w
    rwa [Set.indicator_of_mem (show _ ∈ (O : Set X.Q) from w), Finset.sum_eq_zero fun i _ => by rw [(a i).2.2 ⟨_, w⟩ e, zero_mul]] at this)
  obtain ⟨c, c1, P⟩ := exists_Du_finsum_conj_eq_mul pd u u' lU (normal_of_stable_layer s)
  obtain ⟨⟨l, dl, -⟩, P⟩ := P _ w
  obtain ⟨l', dl'⟩ := exists_isIntersectionNumberWith u' _ (lU w)
  have K := fun l => layer_statement_on_frame kl hj hk cO u ⟨_, w⟩ l cy
  have k1 := (K l (go_res cO.1 le_rfl dl.1)).1.1 (js p X G cl hj hk O h x χ ⟨_, w⟩ l cO u dl fun e he t e' he' _ => go_fz
    (go_min gl (St_of_Cr c₀) m₀ r H s (lO.trans inf_le_right) (mul_mem (mul_mem (inv_mem he') he) he') (isTrivialOnHomology_conj s t) k))
  have k2 := fun g : X.Q => (K _ (go_res cO.1 le_rfl (go_cmp s dl.1 (X.j g)))).2.1.1 ((K l (go_res cO.1 le_rfl dl.1)).2.2 _ ⟨_, hj ⟨g, rfl⟩, rfl⟩ k1)
  have := OpenImageReduction.compactSpace_open_subgroup oU
  have : Finite (U ⧸ O.subgroupOf U) := Subgroup.quotient_finite_of_isOpen _ (cO.1.preimage continuous_subtype_val)
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have z := as_tt tt hj hk O U l' cO ir lU (fun f a y b => hV f a y (lO b).1) dl'.1 ((K l' (go_res cO.1 lU dl'.1)).2.1.2 fun a b J t δ γ e A B => by
    refine (mul_eq_zero.1 ?_).resolve_left (norm_ne_zero_iff.1 (c1 ▸ one_ne_zero) : c ≠ 0)
    simp only [Finset.mul_sum, ← mul_assoc, ← P l l' dl dl' _ (x _).2, finsum_eq_sum_of_fintype, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    simpa only [Function.comp, (X.inn 1 _).2.1, MulAut.conj_apply, Subgroup.coe_inv] using k2 g.out a b J t δ γ e A B)
  exact my (by simpa [z, mu] using (dl'.2 m hm).symm)
end ProPGrothendieck.IR
