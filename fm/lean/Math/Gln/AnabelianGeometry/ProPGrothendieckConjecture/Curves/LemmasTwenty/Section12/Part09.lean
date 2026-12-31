import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (eventually_pow_dvd_nhds_zero)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {ζ ϱ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {W : ResidueDisc₂ T.KK} {U : Subgroup Y.Q} {E : Y.Q → ℤ_[p]}
theorem mem_levelSubgroup_iff_pow_dvd {k : ℕ} {d : Y.Q} : d ∈ CyclicTowerLevel₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem ok_antitone {k b : ℕ} (h : k ≤ b) : CyclicTowerLevel₂ τ b ≤ CyclicTowerLevel₂ τ k := fun _ a => mem_levelSubgroup_iff_pow_dvd.2 ((pow_dvd_pow _ h).trans (mem_levelSubgroup_iff_pow_dvd.1 a))
theorem mem_ok_of_map_eq_one {k : ℕ} {d : Y.Q} (h : τ d = 1) : d ∈ CyclicTowerLevel₂ τ k := mem_levelSubgroup_iff_pow_dvd.2 (by simp [h])
theorem isOpen_levelSubgroup₅ (h : Continuous τ) (k : ℕ) : IsOpen (CyclicTowerLevel₂ τ k : Set Y.Q) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) ((((continuous_toAdd.comp h).tendsto' 1 0 (by simp)).eventually (eventually_pow_dvd_nhds_zero k)).mono fun _ => mem_levelSubgroup_iff_pow_dvd.2)
theorem additiveOn_map_one_eq_zero (h : LocalSubgroupMapCondition U E) : E 1 = 0 := by simpa using h.2 1 U.one_mem 1 U.one_mem
theorem ad_mono_subgroup {V : Subgroup Y.Q} (l : V ≤ U) (h : LocalSubgroupMapCondition U E) : LocalSubgroupMapCondition V E := ⟨h.1.mono l, fun a x b y => h.2 a (l x) b (l y)⟩
theorem eventually_prime_pow_dvd_of_localSubgroupMap (o : IsOpen (U : Set Y.Q)) (h : LocalSubgroupMapCondition U E) (k : ℕ) : ∀ᶠ d in 𝓝 1, (p : ℤ_[p]) ^ k ∣ E d :=
  (additiveOn_map_one_eq_zero h ▸ (h.1.continuousAt (o.mem_nhds U.one_mem)).tendsto).eventually (eventually_pow_dvd_nhds_zero k)
theorem exists_openNormalSubgroup_of_eventually {R : Y.Q → Prop} (h : ∀ᶠ d in 𝓝 1, R d) : ∃ P : OpenNormalSubgroup Y.Q, ∀ d ∈ P, R d := by
  obtain ⟨s, a, b, c⟩ := mem_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
  exact ⟨N, fun d hd => a (hN hd)⟩
theorem exists_pow_prime_pow_mem_open_normal (N : Subgroup Y.Q) [N.Normal] (o : IsOpen (N : Set Y.Q)) : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ N := by
  obtain ⟨e, he⟩ := Y.pro ⟨N, o⟩
  exact ⟨e, fun d => he ▸ Subgroup.pow_index_mem N d⟩
theorem exists_cocycle_not_dvd_conj_sub {𝓖 : ℕ → AddSubgroup (Y.Q → ℤ_[p])} (mo : Monotone 𝓖) (H : OpenSubgroup Y.Q)
    (g9 : ∀ γ ∉ H, τ γ = 1 → ∃ k, ∃ G ∈ 𝓖 k, ∃ a ∈ H.toSubgroup.normalCore, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ k) G ∧ τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a) (c : Continuous τ) : ∃ V ∈ 𝓝 (1 : Y.Q), ∀ᶠ b in atTop, ∀ γ, τ γ = 1 → γ ∉ H →
    ∃ (E : _) (k : ℕ) (o : _), E ∈ 𝓖 b ∧ τ o = 1 ∧ LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) E ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o ∧ ∀ d ∈ V, (p : ℤ_[p]) ^ k ∣ E d := by
  have : Finite (Y.Q ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  have a : ∀ q : Y.Q ⧸ H.toSubgroup, ∃ (b : ℕ) (E : _) (k : ℕ) (o : _), LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) E ∧ ∀ γ : Y.Q, (γ⁻¹ : Y.Q) = q → τ γ = 1 → γ ∉ H →
      E ∈ 𝓖 b ∧ τ o = 1 ∧ o ∈ H.toSubgroup.normalCore ∧ ¬ (p : ℤ_[p]) ^ k ∣ E (γ * o * γ⁻¹) - E o := fun q => by
    by_cases! h : ∃ γ : Y.Q, (γ⁻¹ : Y.Q) = q ∧ τ γ = 1 ∧ γ ∉ H
    swap
    · exact ⟨0, 0, 0, 1, ⟨continuousOn_const, by simp⟩, fun γ a b c => (c (h γ a b)).elim⟩
    obtain ⟨γ, rfl, a, b⟩ := h
    obtain ⟨k, E, e2, o, e4, e1, e3, e5⟩ := g9 γ b a
    refine ⟨k, E, (E (γ * o * γ⁻¹) - E o).valuation + 1, o, e1, fun γ' x y _ => ⟨e2, e3, e4, fun z => ?_⟩⟩
    have u : γ' * γ⁻¹ ∈ H.toSubgroup ⊓ CyclicTowerLevel₂ τ k := ⟨by simpa using QuotientGroup.eq.1 x, mem_ok_of_map_eq_one (by simp [a, y])⟩
    have w : γ * o * γ⁻¹ ∈ H.toSubgroup ⊓ CyclicTowerLevel₂ τ k := ⟨e4 γ, mem_ok_of_map_eq_one (by simp [e3])⟩
    have s := e1.2 _ u _ (inv_mem u)
    rw [mul_inv_cancel, additiveOn_map_one_eq_zero e1] at s
    rw [show γ' * o * γ'⁻¹ = γ' * γ⁻¹ * (γ * o * γ⁻¹) * (γ' * γ⁻¹)⁻¹ by group, e1.2 _ (mul_mem u w) _ (inv_mem u), e1.2 _ u _ w, add_right_comm, ← s, zero_add] at z
    have := (PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.2 e5) _).1 (Ideal.mem_span_singleton.2 z)
    omega
  choose b E k o a1 a2 using a
  refine ⟨_, eventually_all.2 fun q => eventually_prime_pow_dvd_of_localSubgroupMap (H.isOpen.inter (isOpen_levelSubgroup₅ c (b q))) (a1 q) (k q), (eventually_all.2 fun q => eventually_ge_atTop (b q)).mono fun b' hb γ x y => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := a2 _ γ rfl x y
  exact ⟨_, _, _, mo (hb _) f1, f2, ad_mono_subgroup (inf_le_inf_left _ (ok_antitone (hb _))) (a1 _), f3, f4, fun d hd => hd _⟩
theorem exists_level_approx_mem_ker_inf_ker {t : Y.Q →* Y.Q} (ht : Continuous t) (c : Continuous τ) {T₀ : Y.Q} (a : t T₀ = 1) (b : τ T₀ = ofAdd 1) (P : OpenNormalSubgroup Y.Q) :
    ∃ k ≥ 2, ∀ d ∈ t.ker ⊓ CyclicTowerLevel₂ τ k, ∃ d', t d' = 1 ∧ τ d' = 1 ∧ d⁻¹ * d' ∈ P := by
  obtain ⟨r, hr⟩ := exists_pow_prime_pow_mem_open_normal P.toSubgroup P.isOpen
  have cl : IsClosed (τ '' ({d | t d = 1} ∩ P)) := (((isClosed_eq ht continuous_const).inter P.isClosed).isCompact.image c).isClosed
  have k : ∀ z : ℤ_[p], ofAdd (p ^ r * z) ∈ τ '' ({d | t d = 1} ∩ P) := fun z =>
    PadicInt.denseRange_natCast.induction_on z (cl.preimage (by fun_prop)) fun n => ⟨(T₀ ^ p ^ r) ^ n, ⟨by simp [a], pow_mem (hr _) n⟩, by
      rw [← pow_mul, map_pow, b, ← ofAdd_nsmul]; simp⟩
  refine ⟨r + 2, by omega, fun d hd => ?_⟩
  obtain ⟨z, hz⟩ := mem_levelSubgroup_iff_pow_dvd.1 (ok_antitone (show r ≤ r + 2 by omega) hd.2)
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := k z
  exact ⟨d * u⁻¹, by rw [map_mul, map_inv, u1, hd.1]; simp, by rw [map_mul, map_inv, u3, ← hz]; simp, by simpa using inv_mem u2⟩
theorem exists_additive_extension_quotient_zmod {I J P : Subgroup Y.Q} [P.Normal] (h : ∀ d ∈ J, ∃ d' ∈ I, d⁻¹ * d' ∈ P) (ε : Y.Q → ZMod p) (e : ∀ d ∈ I, (d ∈ P → ε d = 0) ∧ ∀ d' ∈ I, ε (d * d') = ε d + ε d') :
    ∃ f : Y.Q ⧸ P → ZMod p, (∀ d ∈ I, f d = ε d) ∧ ∀ a ∈ J, (a ∈ P → f a = 0) ∧ ∀ b ∈ J, f (a * b : Y.Q) = f a + f b := by
  classical
  have k : ∀ q : Y.Q ⧸ P, ∃ c, ∀ d ∈ I, d = q → c = ε d := fun q => by
    by_cases! a : ∃ d ∈ I, d = q
    · obtain ⟨d, a, rfl⟩ := a
      refine ⟨ε d, fun d' a' b => ?_⟩
      have m := mul_mem (inv_mem a') a
      simpa [(e _ m).1 (QuotientGroup.eq.1 b)] using (e _ a').2 _ m
    · exact ⟨0, fun d x y => (a d x y).elim⟩
  choose f hf using k
  refine ⟨f, fun d x => hf _ d x rfl, fun a x => ⟨fun y => ?_, fun b y => ?_⟩⟩
  · rw [hf _ 1 I.one_mem (QuotientGroup.eq.2 (by simpa using y)), (e 1 I.one_mem).1 P.one_mem]
  · obtain ⟨a', a1, a2⟩ := h a x
    obtain ⟨b', b1, b2⟩ := h b y
    rw [QuotientGroup.mk_mul, QuotientGroup.eq.2 a2, QuotientGroup.eq.2 b2, hf _ _ a1 rfl, hf _ _ b1 rfl, hf _ _ (mul_mem a1 b1) (QuotientGroup.mk_mul _ _ _), (e _ a1).2 _ b1]
theorem fixed_of_mem_level_of_root_of_unity {j b : ℕ} {u : T.KK} (hζ : ζ j ^ p ^ j = 1) (o : ϱ j ≠ 0) (h : IsLocalLevelParameter T ζ ϱ τ W j u) (l : j ≤ b) {d : Y.Q} (hd : d ∈ LocalLevelSet T v τ b) : T.af d u = u := by
  have := h.2.1.2 ⟨d, trivial⟩
  rw [pow_appr_eq_pow_of_toZModPow_eq (a := 0) hζ (by rw [Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow]; exact ok_antitone l hd.2), pow_zero, one_smul, Algebra.smul_def, map_add, map_one, map_mul, T.lin.1, map_sub, map_one] at this
  simpa [o] using this
theorem nr_of_pc_of_apply_eq {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w : Qb p} (h : PointNearnessCondition T v W n u η z w) (h' : IsPointOverUnramifiedTower T v W z') (e : z' u = z u) : PointNearnessCondition T v W n u η z' w :=
  ⟨h', fun ρ a => h.2 ρ (by unfold IsLocalCoordinateRoot at a ⊢; rwa [← e])⟩
theorem nr_of_mv_of_fixed {n : ℕ} {u : T.KK} {η : ℝ} {z z' : T.KK → ℂ_[p]} {w w' : Qb p} {σ : RingAut T.KK} (h : PointNearnessCondition T v W n u η z w) (h' : IsPointOverUnramifiedTower T v W z') (m : MovesLocalPointTo T W σ z z') (hu : u ∈ LocalDiscRegularFunctions T W) (e : σ u = u)
    (e' : σ (algebraMap _ _ w) = algebraMap _ _ w') : PointNearnessCondition T v W n u η z' w' := by
  obtain ⟨g, g1, g2⟩ := m
  obtain rfl : g w = w' := (algebraMap (Qb p) T.KK).injective ((g1 w).symm.trans e')
  refine ⟨h', fun ρ a => ?_⟩
  obtain ⟨ρ, rfl⟩ := g.surjective ρ
  have := g2 u hu
  rw [IsLocalCoordinateRoot, ← e, this, ← galoisExtendCompletion_coe, padicAbsGalois_smul_def, ← map_pow, ← map_one (galoisExtendCompletion g), ← map_sub, ← map_sub, galoisExtendCompletion_norm] at a
  rw [ValuationAtLeast₂, ← map_sub, isom_bar]
  exact h.2 ρ a
variable (U) in
def additiveMapsOnSubgroup : AddSubgroup (Y.Q → ℤ_[p]) where
  carrier := {E | LocalSubgroupMapCondition U E}
  add_mem' a b := ⟨a.1.add b.1, fun x m y n => by simp only [Pi.add_apply, a.2 x m y n, b.2 x m y n]; ring⟩
  zero_mem' := ⟨continuousOn_const, by simp⟩
  neg_mem' a := ⟨a.1.neg, fun x m y n => by simp only [Pi.neg_apply, a.2 x m y n]; ring⟩
theorem aeval_cj_mem_of_pow_mem {T₀ : Y.Q} (𝓐 : AddSubgroup (Y.Q → ℤ_[p])) (h : ∀ a, (cj T₀ ^ a) E ∈ 𝓐) (P : ℤ[X]) : aeval (cj T₀) P E ∈ 𝓐 := by
  rw [aeval_endomorphism]
  exact sum_mem fun n _ => zsmul_mem (h n) _
theorem cj_pow_mem_additiveMapsOnSubgroup {k : ℕ} (T₀ : Y.Q) (h : LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) E) (a : ℕ) : (cj T₀ ^ a) E ∈ additiveMapsOnSubgroup (CyclicTowerLevel₂ τ k) := by
  have n : (CyclicTowerLevel₂ τ k).Normal := Subgroup.Normal.comap inferInstance τ
  induction a with
  | zero => exact h
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    refine ⟨ih.1.comp (f := fun d => T₀⁻¹ * d * T₀) (by fun_prop) fun d hd => n.conj_mem' d hd T₀, fun a x b y => Eq.trans ?_ (ih.2 _ (n.conj_mem' a x T₀) _ (n.conj_mem' b y T₀))⟩
    exact congrArg _ (show T₀⁻¹ * (a * b) * T₀ = T₀⁻¹ * a * T₀ * (T₀⁻¹ * b * T₀) by group)
theorem exists_continuous_hom_of_additiveOn (h : LocalSubgroupMapCondition U E) : ∃ l : U →* Multiplicative ℤ_[p], Continuous l ∧ ∀ d, (l d).toAdd = E d :=
  ⟨.mk' (fun d => ofAdd (E d)) fun a b => h.2 a a.2 b b.2, continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 h.1), fun _ => rfl⟩
theorem ve_sub_one_pow_div {z y : Qb p} {m₀ e j h J N L : ℕ} (j0 : j ≠ 0) (l : j < h) (hz : IsPrimitiveRoot z (p ^ h)) (m : m₀ * (p ^ (j - 1) * (p - 1)) = e) (e0 : e ≠ 0) (n : N + L * p ^ (h - j) = m₀ * J) (hy : HasValuationEq y (L / e)) :
    HasValuationEq ((z - 1) ^ J / y) (N / (e * p ^ (h - j))) := by
  convert ve_div_of_ve (ve_pow_of_ve (ve_sub_one_of_isPrimitiveRoot (by omega) hz) J) hy using 1
  have := hp.out.ne_zero
  rw [show h - 1 = h - j + (j - 1) by omega, pow_add, mul_assoc, show (N : ℝ) = m₀ * J - L * p ^ (h - j) by rw [eq_sub_iff_add_eq]; exact_mod_cast n]
  subst m
  generalize p ^ (j - 1) * (p - 1) = f at e0
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 e0
  push_cast
  field_simp
theorem ve_pow_div_div_sq {x y z : Qb p} {m₀ r₀ e j h b J N L A I : ℕ} (l : j < h) (l' : h < b) (e0 : e ≠ 0) (n : N + L * p ^ (h - j) = m₀ * J) (a : A + 2 * r₀ = m₀ * I) (hy : HasValuationEq y (L / e))
    (hx : HasValuationEq (x ^ p ^ 0) ((p ^ 0 * m₀ : ℕ) / (e * p ^ (b - j) : ℕ))) (hz : HasValuationEq (z ^ p ^ 0) ((p ^ 0 * r₀ : ℕ) / (e * p ^ (b - j) : ℕ))) :
    HasValuationEq (x ^ (J * p ^ (b - h) + I) / y / z ^ 2) ((N * p ^ (b - h) + A : ℕ) / (e * p ^ (b - j) : ℕ)) := by
  rw [pow_zero, pow_one, one_mul] at hx hz
  convert ve_div_of_ve (ve_div_of_ve (ve_pow_of_ve hx _) hy) (ve_pow_of_ve hz 2) using 1
  have := hp.out.ne_zero
  push_cast
  rw [show b - j = h - j + (b - h) by omega, pow_add, show (N : ℝ) = m₀ * J - L * p ^ (h - j) by rw [eq_sub_iff_add_eq]; exact_mod_cast n, show (A : ℝ) = m₀ * I - 2 * r₀ by rw [eq_sub_iff_add_eq]; exact_mod_cast a]
  field_simp
  ring
end ProPGrothendieck.CurveTowers.T.L
