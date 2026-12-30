import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative Polynomial FinitelyGeneratedFields Topology
theorem l3_div {E : Type} [Group E] (H : Subgroup E) {x : E} {f : ℕ} (f0 : 0 < f) (m : x ^ f ∈ H) (h : ∀ r < f, x ^ r ∈ H → r = 0) (i : ℕ) : x ^ i ∈ H ↔ f ∣ i := by
  refine ⟨fun o => Nat.dvd_of_mod_eq_zero (h _ (Nat.mod_lt _ f0) ?_), ?_⟩
  · rwa [← Nat.div_add_mod i f, pow_add, pow_mul, H.mul_mem_cancel_left (H.pow_mem m _)] at o
  · rintro ⟨j, rfl⟩
    exact pow_mul x f j ▸ H.pow_mem m j
theorem l3_th {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (N : Subgroup E) [N.Normal] (o : IsOpen (N : Set E)) (φ : E) (n : ℕ)
    (h1 : ∀ g, ∃ j : ℕ, g⁻¹ * φ ^ j ∈ N) (h2 : ∀ i : ℕ, φ ^ i ∈ N ↔ n ∣ i) : ∃ θ : E →* Multiplicative (ZMod n), IsLocallyConstant θ ∧ θ φ = ofAdd 1 ∧ N ≤ θ.ker := by
  have a : ∀ x : E ⧸ N, x ∈ zpowers (φ : E ⧸ N) := by
    rintro ⟨g⟩
    obtain ⟨j, e⟩ := h1 g
    exact ⟨j, (zpow_natCast _ j).trans (QuotientGroup.eq.2 e).symm⟩
  have c : ∀ i, orderOf (φ : E ⧸ N) ∣ i ↔ n ∣ i := fun i => orderOf_dvd_iff_pow_eq_one.trans ((QuotientGroup.eq_one_iff (φ ^ i)).trans (h2 i))
  have b : Nat.card (E ⧸ N) = n := (orderOf_eq_card_of_forall_mem_zpowers a).symm.trans (Nat.dvd_antisymm ((c n).2 dvd_rfl) ((c _).1 dvd_rfl))
  refine ⟨(zmodMulEquivOfGenerator a b).symm.toMonoidHom.comp (QuotientGroup.mk' N), (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, zmodMulEquivOfGenerator_symm_apply_generator a b,
    fun g m => (congrArg (zmodMulEquivOfGenerator a b).symm ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one _)⟩
  filter_upwards [(o.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x ∈ _ by simp)] with y m
  exact congrArg (zmodMulEquivOfGenerator a b).symm (QuotientGroup.eq.2 m).symm
variable {p : ℕ} [hp : Fact p.Prime]
theorem l3_end {k : Type} [CommRing k] [IsDomain k] [CharP k p] (f : k →+* k) {x : k} {m : ℕ} (m0 : 0 < m) (h : x ^ p ^ m = x) : ∃ i, f x = x ^ p ^ i := by
  let P : k[X] := ∏ i ∈ Finset.range m, (X - C (x ^ p ^ i))
  have a : P.map (frobenius k p) = P := by
    refine mul_right_cancel₀ (X_sub_C_ne_zero x) ?_
    have := (Finset.prod_range_succ' (fun i => X - C (x ^ p ^ i)) m).symm.trans (Finset.prod_range_succ _ m)
    rw [h, pow_zero, pow_one] at this
    rw [← this, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, pow_succ, pow_mul]
  have b : P.map f = P := Polynomial.ext fun i => by
    have e : P.coeff i ^ p = P.coeff i := (coeff_map (frobenius k p) i).symm.trans (congrArg (coeff · i) a)
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p (FractionRing k)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap k _ (P.coeff i))).2 (by rw [← map_pow, e]))
    rw [← map_intCast (algebraMap k (FractionRing k))] at hn
    rw [coeff_map, ← IsFractionRing.injective k _ hn, map_intCast]
  have c : P.eval (f x) = 0 := by
    rw [← b, eval_map_apply, eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 m0) (by simp), map_zero]
  rw [eval_prod, Finset.prod_eq_zero_iff] at c
  obtain ⟨i, -, e⟩ := c
  exact ⟨i, by simpa [sub_eq_zero] using e⟩
theorem norm_eq_one_of_pow_eq_one₃ {z : Qb p} {n : ℕ} (d : ¬ p ∣ n) (h : z ^ n = 1) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg z) fun o : n = 0 => d (o ▸ dvd_zero p)).1 (by rw [← norm_pow, h, norm_one])
theorem l3_pos {m : ℕ} (m0 : 0 < m) : p ^ m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow m0.ne' hp.out.one_lt)
theorem not_dvd_pow_sub_one₂ {m : ℕ} (m0 : 0 < m) : ¬ p ∣ p ^ m - 1 := fun o =>
  hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.out.pos) (dvd_pow_self p m0.ne')).1 o))
theorem l3_mu {n : ℕ} (n0 : n ≠ 0) : ∃ ζ : Qb p, IsPrimitiveRoot ζ n ∧ ∀ g, g ∈ RootsOfUnityFixer p n ↔ g ζ = ζ := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  refine ⟨ζ, h, fun g => (mem_fixingSubgroup_iff _).trans ⟨fun o => o ζ h.pow_eq_one, fun o z e => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one e
  exact (map_pow g ζ i).trans (by rw [o])
theorem l3_op {n : ℕ} (n0 : n ≠ 0) : IsOpen (RootsOfUnityFixer p n : Set (G0 p)) := by
  obtain ⟨ζ, -, h⟩ := l3_mu (p := p) n0
  exact Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ ζ) (fun g => (h g).2) (stabilizer_isOpen_of_isIntegral ζ)
theorem l3_le {n m : ℕ} (h : n ∣ m) : RootsOfUnityFixer p m ≤ RootsOfUnityFixer p n := fixingSubgroup_antitone _ _ fun z (e : z ^ n = 1) => by
  obtain ⟨c, rfl⟩ := h
  exact (pow_mul z n c).trans (by rw [e, one_pow])
theorem l3_in {m : ℕ} (m0 : 0 < m) : PadicInertiaSubgroup₂ p ≤ RootsOfUnityFixer p (p ^ m - 1) := fixingSubgroup_antitone _ _ fun _ e => ⟨_, not_dvd_pow_sub_one₂ m0, e⟩
theorem exists_rootsOfUnityFixer_subset {U : Set (G0 p)} (o : IsOpen U) (h : (PadicInertiaSubgroup₂ p : Set (G0 p)) ⊆ U) : ∃ m > 0, (RootsOfUnityFixer p (p ^ m - 1) : Set (G0 p)) ⊆ U := by
  refine (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun k : ℕ => (RootsOfUnityFixer p (p ^ k.factorial - 1) : Set (G0 p))) (U := U)
    (Antitone.directed_ge fun a b l => l3_le (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.factorial_dvd_factorial l)))
    (fun k => Subgroup.isClosed_of_isOpen _ (l3_op (l3_pos k.factorial_pos))) fun g m => o.mem_nhds (h ((mem_fixingSubgroup_iff _).2 ?_))).elim fun k e => ⟨_, k.factorial_pos, e⟩
  rintro z ⟨n, d, e⟩
  have t := Nat.totient_pos.2 (Nat.pos_of_ne_zero fun o : n = 0 => d (o ▸ dvd_zero p))
  refine (mem_fixingSubgroup_iff _).1 (l3_le (((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp.out).2 d)).symm).trans
    (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.dvd_factorial t le_rfl))) (Set.mem_iInter.1 m n.totient)) z e
section
variable (l : L1)
include l
theorem l3_eq {z : Qb p} {n : ℕ} (d : ¬ p ∣ n) (h : z ^ n = 1) {g : G0 p} {i : ℕ} (e : ‖g z - z ^ i‖ < 1) : g z = z ^ i :=
  have a : g z ^ n = 1 := by rw [← map_pow, h, map_one]
  ((l p).2.1 (g z) (norm_eq_one_of_pow_eq_one₃ d a)).unique ⟨⟨n, d, a⟩, by simp⟩ ⟨⟨n, d, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩, e⟩
variable {σ : G0 p} (s : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ p‖ < 1) {m : ℕ} (m0 : 0 < m)
include s m0
theorem l3_A (i : ℕ) : σ ^ i ∈ RootsOfUnityFixer p (p ^ m - 1) ↔ m ∣ i := by
  obtain ⟨ζ, z, h⟩ := l3_mu (p := p) (l3_pos (p := p) m0)
  have a : ∀ r, σ ^ r ∈ RootsOfUnityFixer p (p ^ m - 1) ↔ p ^ m - 1 ∣ p ^ r - 1 := fun r => by
    rw [h, l3_eq l (not_dvd_pow_sub_one₂ m0) z.pow_eq_one (norm_frobenius_pow_sub_lt_one p σ s r ζ (norm_eq_one_of_pow_eq_one₃ (not_dvd_pow_sub_one₂ m0) z.pow_eq_one).le), ← z.pow_eq_one_iff_dvd,
      ← pow_sub_one_mul (pow_pos hp.out.pos r).ne' ζ, mul_eq_right₀ (z.ne_zero (l3_pos m0))]
  refine l3_div _ m0 ((a m).2 dvd_rfl) (fun r o e => by_contra fun r0 => l3_pos (p := p) (Nat.pos_of_ne_zero r0) ?_) i
  exact Nat.eq_zero_of_dvd_of_lt ((a r).1 e) (Nat.sub_lt_sub_right (Nat.one_le_pow _ _ hp.out.pos) (Nat.pow_lt_pow_right hp.out.one_lt o))
theorem l3_B (g : G0 p) : ∃ i : ℕ, g⁻¹ * σ ^ i ∈ RootsOfUnityFixer p (p ^ m - 1) := by
  obtain ⟨ζ, z, h⟩ := l3_mu (p := p) (l3_pos (p := p) m0)
  have u := (norm_eq_one_of_pow_eq_one₃ (not_dvd_pow_sub_one₂ m0) z.pow_eq_one).le
  obtain ⟨i, e⟩ := l3_end (p := p) (Ideal.quotientMap (padicAlgClOpenUnitBall p) (MulSemiringAction.toRingHom _ (padicAlgClUnitBall p) g) (I := padicAlgClOpenUnitBall p) fun y o => (norm_algEquiv_padicAlgCl p g y.1).trans_lt o)
    (x := Ideal.Quotient.mk _ ⟨ζ, u⟩) m0 (by
      rw [← map_pow]
      refine congrArg _ (Subtype.ext ?_)
      show ζ ^ p ^ m = ζ
      rw [← pow_sub_one_mul (pow_pos hp.out.pos m).ne' ζ, z.pow_eq_one, one_mul])
  replace e : ‖g ζ - ζ ^ p ^ i‖ < 1 := Ideal.Quotient.eq.1 (e.trans (map_pow _ _ _).symm)
  refine ⟨i, (h _).2 ?_⟩
  rw [AlgEquiv.mul_apply, l3_eq l (not_dvd_pow_sub_one₂ m0) z.pow_eq_one (norm_frobenius_pow_sub_lt_one p σ s i ζ u), ← l3_eq l (not_dvd_pow_sub_one₂ m0) z.pow_eq_one (g := g) e]
  exact g.symm_apply_apply ζ
end
theorem l3_of (l : L1) : L3 := by
  classical
  intro p hp G o
  obtain ⟨σ, s⟩ := exists_frobenius_padicAlgCl p
  have nI : (PadicInertiaSubgroup₂ p).Normal := ((l p).2.2.2.2 _ (by simp)).1
  have nM : ∀ n, (RootsOfUnityFixer p n).Normal := fun n => ((l p).2.2.2.2 _ (.inr ⟨n, rfl⟩)).1
  obtain ⟨m, m0, hm⟩ := exists_rootsOfUnityFixer_subset (Subgroup.isOpen_mono (H₂ := PadicInertiaSubgroup₂ p ⊔ G) le_sup_right o) fun _ => mem_sup_left
  have ex : ∃ f, 0 < f ∧ σ ^ f ∈ PadicInertiaSubgroup₂ p ⊔ G := ⟨m, m0, hm ((l3_A l s m0 m).2 dvd_rfl)⟩
  obtain ⟨f, ⟨f0, hf⟩, mn⟩ : ∃ f, (0 < f ∧ σ ^ f ∈ PadicInertiaSubgroup₂ p ⊔ G) ∧ ∀ r < f, σ ^ r ∈ PadicInertiaSubgroup₂ p ⊔ G → r = 0 :=
    ⟨_, Nat.find_spec ex, fun r a b => by_contra fun c => Nat.find_min ex a ⟨Nat.pos_of_ne_zero c, b⟩⟩
  obtain ⟨y, hy, φ, hφ, e⟩ := mem_sup_of_normal_left.1 hf
  have a : ∀ j : ℕ, (σ ^ (f * j))⁻¹ * φ ^ j ∈ PadicInertiaSubgroup₂ p := fun j => QuotientGroup.eq.1 (by
    rw [pow_mul, ← e, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).2 hy, one_mul])
  have b : ∀ g ∈ G, ∀ k > 0, ∃ j : ℕ, g⁻¹ * φ ^ j ∈ RootsOfUnityFixer p (p ^ k - 1) := fun g hg k k0 => by
    obtain ⟨i, hi⟩ := l3_B l s (Nat.mul_pos k0 m0) g
    obtain ⟨j, rfl⟩ := (l3_div _ f0 hf mn i).1 (((PadicInertiaSubgroup₂ p ⊔ G).mul_mem_cancel_left (inv_mem (mem_sup_right hg))).1
      (hm (l3_le (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_left m k)) hi)))
    exact ⟨j, by simpa [mul_assoc] using mul_mem (l3_le (Nat.pow_sub_one_dvd_pow_sub_one _ (dvd_mul_right k m)) hi) (l3_in k0 (a j))⟩
  have cl : (G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ).topologicalClosure ≤ G := topologicalClosure_minimal _ (sup_le inf_le_left (zpowers_le.2 hφ)) (G.isClosed_of_isOpen o)
  refine ⟨⟨φ, hφ⟩, ⟨hφ, ⟨f, f0, fun z u => ?_⟩, le_antisymm (fun g hg => by_contra fun n => ?_) cl⟩, fun n n0 => ?_⟩
  · have c := norm_frobenius_pow_sub_lt_one p σ s f z u
    have d := ((l p).1 y).1 hy (φ z) ((norm_algEquiv_padicAlgCl p φ z).trans_le u)
    rw [← e, AlgEquiv.mul_apply] at c
    rw [norm_sub_rev] at d
    show ‖φ z - _‖ < 1
    rw [← sub_add_sub_cancel _ (y (φ z))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt d c)
  · obtain ⟨k, k0, hk⟩ := exists_rootsOfUnityFixer_subset (((isClosed_topologicalClosure (G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ)).preimage (continuous_const_mul g)).isOpen_compl) fun x hx c =>
      n (((G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ).topologicalClosure.mul_mem_cancel_right (le_topologicalClosure _ (mem_sup_left ⟨(G.mul_mem_cancel_left hg).1 (cl c), hx⟩))).1 c)
    obtain ⟨j, hj⟩ := b g hg k k0
    refine hk hj (le_topologicalClosure _ (mem_sup_right ?_))
    simp
  · have k0 := Nat.mul_pos f0 (Nat.pos_of_ne_zero n0)
    obtain ⟨θ, c, d, t⟩ := l3_th ((RootsOfUnityFixer p (p ^ (f * n) - 1)).subgroupOf G) ((l3_op (l3_pos k0)).preimage continuous_subtype_val) ⟨φ, hφ⟩ n (fun g => b g g.2 _ k0) fun i => by
      rw [← Nat.mul_dvd_mul_iff_left f0, ← l3_A l s k0, ← (RootsOfUnityFixer p _).mul_mem_cancel_right (l3_in k0 (a i)), mul_inv_cancel_left]
      rfl
    exact ⟨θ, c, d, fun g u => t (l3_in k0 u)⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
