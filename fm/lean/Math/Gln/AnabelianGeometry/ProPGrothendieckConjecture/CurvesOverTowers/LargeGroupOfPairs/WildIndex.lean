import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.ForallProSigmaSurfaceQuotients NormedSpace IntermediateField
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem n2_a (p2 : p ≠ 2) {ζ} (z : IsCompatibleRootsOfUnity₃ p ζ) {N S : Subgroup (padicAbsGaloisGroup p)} {k} {x : Fin k → ℂ_[p]} {η} (η0 : η ≠ 0) (hS : (S : Set (padicAbsGaloisGroup p)) = {σ | ∀ i, σ • x i = x i}) (hI : S.relIndex (WildInertia₂ p) = 0) (K : ∀ σ ∈ N, ∀ v ∈ ClosedSubfieldGeneratedBy x, KummerExponentsMatch ζ ζ (σ, 1) (η * v) 0) :
    ∃ (η₀ : SenTheoryCharts.Qb p) (ρ κ : ℝ), η₀ ≠ 0 ∧ (∀ σ ∈ WildInertia₂ p, σ η₀ = η₀) ∧ 0 < ρ ∧ ρ ^ (p - 1) = ‖(p : SenTheoryCharts.Qb p)‖ ∧ 0 < κ ∧ κ < 1 ∧ ∀ u, (∀ σ ∈ S, σ u = u) → κ * (‖η₀‖ * ‖u‖) < ρ ^ p → ‖η₀ * u‖ < 1 ∧
      ∀ Y, Y ^ p = 1 + η₀ * u → ∀ σ ∈ N, σ (ζ 1) = ζ 1 → σ (Y ^ p) = Y ^ p → σ Y = Y := by
  have ne := ne_E (S := S) (by rw [hS]; exact (kummerClosedFieldProperty_holds p p2 _ x).1 x) le_rfl hI
  have ec : ∀ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) → (u : ℂ_[p]) ∈ ClosedSubfieldGeneratedBy x := fun u h => (kummerClosedFieldProperty_holds p p2 _ x).2 u fun σ o => h σ (hS.ge o)
  have P0 := norm_prime_algClosure_pos (p := p)
  have P1 := norm_natCast_p_lt_one (p := p)
  let ι := algebraMap (SenTheoryCharts.Qb p) ℂ_[p]
  have nι : ∀ a, ‖ι a‖ = ‖a‖ := PadicComplex.norm_extends p
  obtain ⟨η', ⟨u₀, su, rfl⟩, η₀, b, s, db, eb, fP, near⟩ : ∃ η' ∈ {w | ∃ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) ∧ w = η * ι u}, ∃ (η₀ : SenTheoryCharts.Qb p) (b : ℕ) (s : ℤ), ¬ p ∣ b ∧
      ‖η₀‖ ^ b = ‖(p : SenTheoryCharts.Qb p)‖ ^ s ∧ (∀ σ ∈ WildInertia₂ p, σ η₀ = η₀) ∧ ‖η' - ι η₀‖ < ‖η₀‖ := by
    obtain ⟨η₁, h1⟩ := (UniformSpace.Completion.denseRange_coe (α := SenTheoryCharts.Qb p)).exists_dist_lt η (norm_pos_iff.2 η0)
    replace h1 : ‖η - ι η₁‖ < ‖η‖ := by rwa [dist_eq_norm] at h1
    have h2 : ‖η₁‖ = ‖η‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := η) (y := -(η - ι η₁)) (by rw [norm_neg]; exact h1.ne')
      rwa [norm_neg, max_eq_left h1.le, neg_sub, add_sub_cancel, nι] at this
    have e0 : η₁ ≠ 0 := norm_pos_iff.1 (h2 ▸ norm_pos_iff.2 η0)
    obtain ⟨d, d0, j, e⟩ := l1_val e0
    obtain ⟨c, b, db, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd d0 p hp.out.ne_one
    obtain ⟨-, π, r, m, sπ, -, -, eπ, -, l⟩ := ne (p ^ c)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.pow_lt_pow_iff_right hp.out.one_lt).1 l).le
    obtain ⟨α, β, hα⟩ : IsCoprime ((p : ℤ) ^ c) b := (Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 db)).pow_left
    have π0 : π ≠ 0 := fun o => P0.ne' (by rw [← eπ, o, norm_zero, zero_pow (fun o => P1.ne (by rw [← eπ, o, pow_zero]))])
    obtain ⟨u, su, u0, eu⟩ : ∃ u : SenTheoryCharts.Qb p, (∀ σ ∈ S, σ u = u) ∧ u ≠ 0 ∧ ‖u‖ ^ p ^ c = ‖(p : SenTheoryCharts.Qb p)‖ ^ (-j * β) := ⟨(π ^ (p ^ r * m)) ^ (-j * β), fun σ o => by rw [map_zpow₀, map_pow, sπ σ o],
      zpow_ne_zero _ (pow_ne_zero _ π0), by rw [norm_zpow, ← zpow_natCast, ← zpow_mul, mul_comm (-j * β), zpow_mul, zpow_natCast, norm_pow, ← pow_mul, ← eπ]; congr 2; ring⟩
    have e1 : ‖η₁ * u‖ ^ b = ‖(p : SenTheoryCharts.Qb p)‖ ^ (j * α) := (pow_left_inj₀ (by positivity) (by positivity) (pow_ne_zero c hp.out.ne_zero)).1 (by
      rw [← pow_mul, mul_comm b, norm_mul, mul_pow, e, pow_mul, eu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ P0.ne']
      congr 1
      push_cast
      linear_combination -j * hα)
    obtain ⟨y, y1, y2, y3, -⟩ := ne_tame (mul_ne_zero e0 u0) db e1
    refine ⟨_, ⟨u, su, rfl⟩, y, b, _, db, y2 ▸ e1, y3, ?_⟩
    rw [y2, show η * ι u - ι y = (η - ι η₁) * ι u + ι (η₁ * u - y) by rw [map_sub, map_mul]; ring]
    exact ne_lt (by rw [norm_mul, norm_mul, nι, h2]; exact mul_lt_mul_of_pos_right h1 (norm_pos_iff.2 u0)) (by rwa [nι])
  have n0 := (norm_nonneg _).trans_lt near
  obtain ⟨y₀, hy⟩ := IsAlgClosed.exists_pow_nat_eq (p : SenTheoryCharts.Qb p) (Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨ρ, rp, r0, r1⟩ : ∃ ρ : ℝ, ρ ^ (p - 1) = ‖(p : SenTheoryCharts.Qb p)‖ ∧ 0 < ρ ∧ ρ < 1 := ⟨‖y₀‖, by rw [← norm_pow, hy], norm_pos_iff.2 (ne_zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne' (hy ▸ l1_p0)),
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.sub_pos_of_lt hp.out.one_lt).ne').1 (by rwa [← norm_pow, hy])⟩
  have pp : ρ ^ p = ‖(p : SenTheoryCharts.Qb p)‖ * ρ := by rw [← rp, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]
  obtain ⟨κ, k1, k2, k3, k4⟩ : ∃ κ < (1 : ℝ), ρ ≤ κ ∧ ‖(p : SenTheoryCharts.Qb p)‖ ≤ κ ∧ ‖η * ι u₀ - ι η₀‖ ≤ κ * ‖η₀‖ :=
    ⟨max (max ρ _) (_ / ‖η₀‖), max_lt (max_lt r1 P1) ((div_lt_one n0).2 near), le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), (div_le_iff₀ n0).1 (le_max_right _ _)⟩
  have k0 := r0.trans_le k2
  have q : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  exact ⟨η₀, ρ, κ, norm_pos_iff.1 n0, fP, r0, rp, k0, k1, fun u sπ a1 => have a3 : ‖η₀ * u‖ ≤ ‖(p : SenTheoryCharts.Qb p)‖ := by rw [norm_mul]; nlinarith [mul_nonneg n0.le (norm_nonneg u)]
   ⟨a3.trans_lt P1, fun Y hY σ o fz fc => ι.injective ((padicAbsGalois_smul_coe _ _).symm.trans (by
    let w := η * ι (u₀ * u)
    have b1 : ‖w - ι (η₀ * u)‖ < ρ ^ p := by
      rw [show w - ι (η₀ * u) = (η * ι u₀ - ι η₀) * ι (u) by simp only [w, map_mul]; ring, norm_mul, nι]
      exact lt_of_le_of_lt (by rw [← mul_assoc]; gcongr) a1
    have b2 : ‖w‖ ≤ ‖η₀ * u‖ := by
      rw [show w = (η * ι u₀ - ι η₀ + ι η₀) * ι (u) by simp only [w, map_mul]; ring, norm_mul, norm_mul, nι]
      gcongr
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le near.le (nι _).le)
    have b3 : ‖w‖ ≤ (p : ℝ)⁻¹ := b2.trans (norm_prime_algClosure_eq_inv (p := p) ▸ a3)
    have b4 := ex_key p2 (1 : ℂ_[p]) b3 (y := 0) (by simp)
    simp only [one_mul, exp_zero, zero_mul, sub_zero] at b4
    have b5 : ‖exp w‖ = 1 := by
      have := exp_norm ex_holds₂ p2 norm_one.le b3
      have l : ‖exp w - 1‖ < 1 := this ▸ b3.trans_lt (norm_prime_algClosure_eq_inv (p := p) ▸ P1)
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℂ_[p])) (y := exp w - 1) (by rw [norm_one]; exact l.ne')
      rwa [norm_one, max_eq_left l.le, add_sub_cancel] at this
    have e0 : exp w ≠ 0 := norm_pos_iff.1 (b5 ▸ one_pos)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (exp w) hp.out.pos
    have kl := K σ o _ (ec (u₀ * u) fun τ o => by rw [map_mul, su τ o, sπ τ o])
    have fy : galoisExtendCompletion σ y = y := ne_kl p2 z kl b3 hy
    have y0 : y ≠ 0 := ne_zero_pow hp.out.ne_zero (hy ▸ e0)
    have g : ∀ c, σ c = c → galoisExtendCompletion σ (ι c) = ι c := fun c o => (padicAbsGalois_smul_coe _ _).trans (congrArg _ o)
    have := ne_root r0.le r1 (K := ℂ_[p]) (by rw [rp, ← nι, map_natCast]) (q.map_of_injective ι.injective) (galoisExtendCompletion σ) (galoisExtendCompletion_norm _) (g _ fz) (z := ι Y / y)
      (by rw [div_pow, map_div₀, ← map_pow, g _ fc, map_pow _ y, fy]) (by
        rw [div_pow, hy, div_sub_one e0, norm_div, b5, div_one, ← map_pow, hY, map_add, map_one, show 1 + ι (η₀ * u) - exp w = -(w - ι (η₀ * u)) + -(exp w - 1 - w) by ring]
        refine ne_lt (by rwa [norm_neg]) (by
          rw [norm_neg]
          refine (b4.trans ?_).trans_lt a1
          rw [← norm_prime_algClosure_eq_inv, ← norm_mul]
          gcongr))
    rw [map_div₀, fy, div_left_inj' y0] at this
    exact this))⟩⟩
theorem iterate_induction_of_forall {α : Type} {f : α → α} (P : α → Prop) (h : ∀ a, P a → P (f a)) {a} (k : P a) (n : ℕ) : P (f^[n] a) := n.rec k fun n i => Function.iterate_succ_apply' f n a ▸ h _ i
theorem n2_w {σ : padicAbsGaloisGroup p} : IsWildElement σ ↔ σ ∈ WildInertia₂ p := ⟨fun h => (_root_.mem_fixingSubgroup_iff _).2 fun y ⟨n, a, b⟩ => h n y a b, fun h n y a b => (_root_.mem_fixingSubgroup_iff _).1 h y ⟨n, a, b⟩⟩
theorem n2_cl {S : Subgroup (padicAbsGaloisGroup p)} (c : IsClosed (S : Set (padicAbsGaloisGroup p))) {σ : padicAbsGaloisGroup p} (h : ∀ a, (∀ τ ∈ S, τ a = a) → σ a = a) : σ ∈ S :=
  (InfiniteGalois.fixingSubgroup_fixedField ⟨S, c⟩).le fun a => h a.1 ((mem_fixedField_iff _ _).1 a.2)
theorem exists_pow_prime_pow_mem_of_relIndex_wild {S : Subgroup (padicAbsGaloisGroup p)} (c : IsClosed (S : Set (padicAbsGaloisGroup p))) (i : S.relIndex (WildInertia₂ p) ≠ 0) : ∃ t, ∀ γ ∈ WildInertia₂ p, γ ^ p ^ t ∈ S := by
  obtain ⟨t, m, d, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (S.relIndex (WildInertia₂ p)).factorial_ne_zero p hp.out.ne_one
  exact ⟨t, fun γ g => n2_cl c fun a h => apply_eq_of_wild_pow_apply_eq (pow_mem g _) d (h _ (pow_mul γ _ _ ▸ e ▸ (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd i g fun _ => Nat.dvd_factorial).1))⟩
theorem n2_ad (n : ℕ) : ∀ B : Subgroup (padicAbsGaloisGroup p), Birational₂.IsSubnormalUpToFiniteIndex n B → ∃ V : OpenNormalSubgroup (padicAbsGaloisGroup p), ∀ γ ∈ B, ∀ h ∈ V, ∀ m, (fun h => γ * h * γ⁻¹ * h⁻¹)^[m + n] h ∈ B := by
  have st {B : Subgroup (padicAbsGaloisGroup p)} {γ h n} (g : γ ∈ B) (a : (fun h => γ * h * γ⁻¹ * h⁻¹)^[n] h ∈ B) (m) : (fun h => γ * h * γ⁻¹ * h⁻¹)^[m + n] h ∈ B := by
    rw [Function.iterate_add_apply]; exact iterate_induction_of_forall (· ∈ B) (fun _ k => mul_mem (mul_mem (mul_mem g k) (inv_mem g)) (inv_mem k)) a m
  induction n with
  | zero => rintro _ rfl; exact ⟨⟨⊤, Subgroup.normal_top⟩, fun _ _ _ _ _ => trivial⟩
  | succ n ih =>
    rintro B ⟨c, A, l, i | i, s⟩ <;> obtain ⟨V, hV⟩ := ih A s
    · have : (B.subgroupOf A).FiniteIndex := ⟨i⟩
      obtain ⟨O, o, e⟩ := isOpen_induced_iff.1 ((B.subgroupOf A).isOpen_of_isClosed_of_finiteIndex (c.preimage continuous_subtype_val))
      obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (e.ge (one_mem (B.subgroupOf A)))
      exact ⟨V ⊓ U, fun γ g h k => st g ((Set.ext_iff.1 e ⟨_, (add_comm 1 n ▸ hV γ (l g) h k.1 1 :)⟩).1 (u (iterate_induction_of_forall (· ∈ U) (fun _ k => mul_mem (U.2.conj_mem _ k γ) (inv_mem k)) k.2 _)))⟩
    · refine ⟨V, fun γ g h k => st g ?_⟩
      rw [Function.iterate_succ_apply', mul_assoc, mul_assoc, ← mul_assoc _ γ⁻¹]
      exact mul_mem g (i.conj_mem ⟨γ⁻¹, l (inv_mem g)⟩ (inv_mem g) ⟨_, zero_add n ▸ hV γ (l g) h k 0⟩)
theorem smul_div_eq_of_iterate_commutator_smul_eq (p2 : p ≠ 2) {O : Subgroup (padicAbsGaloisGroup p)} {γ : padicAbsGaloisGroup p} (c : ∀ σ ∈ O, γ * σ * γ⁻¹ ∈ O) (f : ∀ ω : SenTheoryCharts.Qb p, ω ^ p = 1 → γ ω = ω ∧ ∀ σ ∈ O, σ ω = ω) {Y : (SenTheoryCharts.Qb p)ˣ} (y : ∀ σ ∈ O, σ • Y ^ p = Y ^ p) {h} (o : h ∈ O) (k : ℕ)
    (e : (fun h => γ * h * γ⁻¹ * h⁻¹)^[p ^ k] h • Y = Y) : h • (γ⁻¹ ^ p ^ k • Y / Y) = γ⁻¹ ^ p ^ k • Y / Y := by
  let M : Subgroup (SenTheoryCharts.Qb p)ˣ := ⟨⟨⟨{Y | ∀ σ ∈ O, σ • Y ^ p = Y ^ p}, fun a b σ s => by rw [mul_pow, smul_mul', a σ s, b σ s]⟩, by simp⟩, fun a σ s => by rw [inv_pow, smul_inv', a σ s]⟩
  have m (Y : M) : γ⁻¹ • Y.1 ∈ M := fun σ s => by rw [← smul_pow', eq_inv_smul_iff, ← mul_smul, ← mul_smul, Y.2 _ (c σ s)]
  let δ : Module.End ℤ (Additive M) := (MonoidHom.toAdditive (((MulDistribMulAction.toMonoidHom _ γ⁻¹).comp M.subtype).codRestrict M m)).toIntLinearMap
  have om (Y : M) {σ} (s : σ ∈ O) : γ • (σ • Y.1 / Y.1) = σ • Y.1 / Y.1 ∧ σ • (σ • Y.1 / Y.1) = σ • Y.1 / Y.1 :=
    (f (σ • Y.1 / Y.1).1 (congrArg Units.val (by rw [div_pow, ← smul_pow', Y.2 σ s, div_self'] : (σ • Y.1 / Y.1) ^ p = 1))).imp Units.ext fun a => Units.ext (a σ s)
  have it (j : ℕ) (Y : Additive M) (e : (fun h => γ * h * γ⁻¹ * h⁻¹)^[j] h • Y.toMul.1 = Y.toMul.1) : h • (((δ - 1) ^ j) Y).toMul.1 = (((δ - 1) ^ j) Y).toMul.1 := by
    induction j generalizing Y with
    | zero => exact e
    | succ j ih =>
      rw [Function.iterate_succ_apply'] at e
      have s := iterate_induction_of_forall (f := fun h => γ * h * γ⁻¹ * h⁻¹) (· ∈ O) (fun _ k => mul_mem (c _ k) (inv_mem k)) o j
      refine pow_succ (δ - 1) j ▸ ih ((δ - 1) Y) ?_
      generalize (fun h => γ * h * γ⁻¹ * h⁻¹)^[j] h = g at e s
      have a := om Y.toMul s
      show g • (γ⁻¹ • Y.toMul.1 / Y.toMul.1) = γ⁻¹ • Y.toMul.1 / Y.toMul.1
      generalize Y.toMul.1 = Y at e a
      obtain ⟨ω, q⟩ : ∃ ω, g • Y = ω * Y := ⟨_, (div_mul_cancel _ _).symm⟩
      rw [q, mul_div_cancel_right] at a
      rw [mul_smul, show g⁻¹ • Y = Y / ω from inv_smul_eq_iff.2 (by rw [smul_div', q, a.2, mul_div_cancel_left]), mul_smul, mul_smul, smul_div', inv_smul_eq_iff.2 a.1.symm, smul_div', a.2, ← eq_inv_smul_iff, div_eq_iff_eq_mul'] at e
      rw [smul_div', e, q, mul_div_mul_left_eq_div]
  have dp (j : ℕ) (Y : Additive M) : ((δ ^ j) Y).toMul.1 = γ⁻¹ ^ j • Y.toMul.1 := j.rec (one_smul _ _).symm fun j i => by rw [pow_succ', pow_succ', mul_smul, ← i]; rfl
  obtain ⟨r, q⟩ := (Commute.neg_one_right δ).exists_add_pow_prime_pow_eq hp.out k
  have := it _ (.ofMul ⟨Y, y⟩) e
  rw [sub_eq_add_neg, q, ((hp.out.odd_of_ne_two p2).pow).neg_one_pow, mul_assoc, mul_assoc, ← nsmul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply, toMul_add, toMul_nsmul, Subgroup.coe_mul, Subgroup.coe_pow, smul_mul', Subtype.prop (_ : M) h o, mul_left_inj,
    ← sub_eq_add_neg, LinearMap.sub_apply, toMul_sub, Subgroup.coe_div, dp] at this
  exact this
theorem exponentNonzeroSubnormal_of_fixedUnitClasses (fk : FixedUnitClasses) (mk : DifferenceSizesOffPowers) : ExponentNonzeroSubnormal := by
  classical
  intro p hp p2 ζ n N B k x η z sn ⟨K, li, cm⟩ ⟨_, lg⟩ η0
  by_contra! H
  obtain ⟨S, hS⟩ : ∃ S : Subgroup (padicAbsGaloisGroup p), (S : Set (padicAbsGaloisGroup p)) = {σ | ∀ i, σ • x i = x i} := ⟨MulAction.stabilizer _ x, Set.ext fun _ => funext_iff⟩
  have cS : IsClosed (S : Set (padicAbsGaloisGroup p)) := hS ▸ (kummerClosedFieldProperty_holds p p2 _ x).1 x
  simp only [show ∀ σ, (∀ i, σ • x i = x i) ↔ σ ∈ S from fun σ => (Set.ext_iff.1 hS σ).symm, n2_w] at lg
  obtain ⟨η₀, ρ, κ, e0, fP, r0, rp, k0, k1, A⟩ := n2_a p2 z η0 hS (by_contra fun i => (exists_pow_prime_pow_mem_of_relIndex_wild cS i).elim fun t h => (lg t).elim fun γ g => g.2.2.2 (h γ g.2.1)) H
  obtain ⟨V, hV⟩ := n2_ad n B sn
  obtain ⟨D, hD⟩ := li.2.2 V.1.1 ((smallGroupProperties_holds p p2).1 ⊤ _ (smallGroupProperties_holds p p2).2.2.1 (relIndex_ne_zero_of_isOpen_galois V.1.isOpen _)) V.1.isClosed
  obtain ⟨a, t, M⟩ := mk p p2 η₀ (ρ ^ p) (ρ ^ p / κ) e0 (fun σ w => fP σ (n2_w.1 w)) (by positivity) (by rw [lt_div_iff₀ k0]; exact mul_lt_of_lt_one_right (by positivity) k1)
  have fd {s : Set (SenTheoryCharts.Qb p)} (f : s.Finite) : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] s) := have := f.to_subtype; finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  set T := adjoin ℚ_[p] {η₀, ζ 1}
  have := fd (Set.toFinite {η₀, ζ 1})
  set d := Module.finrank ℚ_[p] T
  obtain ⟨γ, gB, gW, gS, gp⟩ := lg (n + (t + 2 * a * d * (D + 2)))
  obtain ⟨b, bS, bp⟩ : ∃ b, (∀ τ ∈ S, τ b = b) ∧ (γ ^ p ^ (n + (t + 2 * a * d * (D + 2)))) b ≠ b := by by_contra! q; exact gp (n2_cl cS q)
  set E := adjoin ℚ_[p] {y ∈ (minpoly ℚ_[p] b).rootSet (SenTheoryCharts.Qb p) | ∀ τ ∈ S, τ y = y}
  have : FiniteDimensional ℚ_[p] E := fd ((Polynomial.rootSet_finite _ _).sep _)
  have bE : b ∈ E := subset_adjoin _ _ ⟨(Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral b))).2 (minpoly.aeval _ _), bS⟩
  have me {F : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)} [FiniteDimensional ℚ_[p] F] {g : padicAbsGaloisGroup p} (l : F.map g.toAlgHom ≤ F) : F.map g.toAlgHom = F := eq_of_le_of_finrank_eq l (F.equivMap g.toAlgHom).toLinearEquiv.finrank_eq.symm
  have eE : E.map γ.toAlgHom = E := me (by
    rw [adjoin_map]; refine adjoin.mono _ _ _ ?_
    rintro _ ⟨y, ⟨u, v⟩, rfl⟩
    exact ⟨Polynomial.rootSet_mapsTo _ u, fun τ s => γ.symm_apply_eq.1 (v (γ⁻¹ * τ * γ) ((gS _).1 (by simpa [mul_assoc])))⟩)
  have q : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have wT σ (w : σ ∈ WildInertia₂ p) : σ ∈ T.fixingSubgroup := (mem_fixingSubgroup_adjoin_iff _ _).2 (by rintro _ (rfl | rfl); exacts [fP σ w, (_root_.mem_fixingSubgroup_iff _).1 (l1_mu w) _ q.pow_eq_one])
  set F := E ⊔ T
  have eF : F.map γ.toAlgHom = F := me (by rw [IntermediateField.map_sup, eE]; exact sup_le_sup_left (by rintro _ ⟨y, u, rfl⟩; exact Set.mem_of_eq_of_mem (wT γ gW ⟨y, u⟩) u) _)
  let g : F ≃ₐ[ℚ_[p]] F := (F.equivMap γ.toAlgHom).trans (equivOfEq eF)
  have gi (j : ℕ) (y : F) : ((g⁻¹ ^ j) y : SenTheoryCharts.Qb p) = (γ⁻¹ ^ j) y := j.rec rfl fun j i => by
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← i]; exact γ.eq_symm_apply.2 (congrArg Subtype.val (g.apply_symm_apply _))
  let O : OpenSubgroup (padicAbsGaloisGroup p) := ⟨F.fixingSubgroup, F.fixingSubgroup_isOpen⟩
  have cO σ (s : σ ∈ O) : γ * σ * γ⁻¹ ∈ O := fun y => γ.eq_symm_apply.1 (by simpa [show (g.symm y : SenTheoryCharts.Qb p) = γ.symm y from gi 1 y] using s (g⁻¹ y))
  have zO σ (s : σ ∈ O) : σ (ζ 1) = ζ 1 := s ⟨_, le_sup_right (a := E) (subset_adjoin _ _ (by simp))⟩
  obtain ⟨R, cR, hR⟩ := M E γ ‹_› (n2_w.2 gW) (fun s => bp (by rw [add_left_comm, pow_add, pow_mul]; exact pow_mem s _ ⟨b, bE⟩)) eE
  replace A u (m : u ∈ R) := A u.1 (fun σ s => (mem_fixingSubgroup_adjoin_iff _ σ).2 (fun y v => v.2 σ s) u) (by rw [← norm_mul, ← lt_div_iff₀' k0]; exact (hR u m).1)
  have n1 u (m : u ∈ R) : ‖1 + η₀ * u‖ = 1 := HyperbolicCurves.s0_one (by simpa using (A u m).1)
  have cF (u : E) : 1 + η₀ * u ∈ F := add_mem (one_mem _) (mul_mem (le_sup_right (a := E) (subset_adjoin _ _ (by simp))) (le_sup_left (b := T) u.2))
  have ex (u : R) : ∃ (Y : (SenTheoryCharts.Qb p)ˣ) (c : Fˣ), Y.1 ^ p = c.1 ∧ c.1.1 = 1 + η₀ * u := by
    have n := norm_ne_zero_iff.1 ((n1 _ u.2).trans_ne one_ne_zero)
    obtain ⟨Y, e⟩ := IsAlgClosed.exists_pow_nat_eq (1 + η₀ * u) hp.out.pos
    exact ⟨.mk0 Y (ne_zero_pow hp.out.ne_zero (e ▸ n)), .mk0 ⟨_, cF u⟩ fun z => n (congrArg Subtype.val z), e, rfl⟩
  choose Y c hY hc using ex
  have zp u : (γ⁻¹ ^ p ^ n • Y u / Y u).1 ^ p = ((g⁻¹ ^ p ^ n) (c u) / c u : F) := by
    rw [Units.val_div_eq_div_val, div_pow, hY, IntermediateField.coe_div, gi, ← hY, map_pow]; rfl
  choose φ f1 f2 f3 using fun u => exists_continuous_kummer_character O q zO (γ⁻¹ ^ p ^ n • Y u / Y u).ne_zero fun σ s => zp u ▸ s _
  have ki u (σ : O) (s : σ.1 ∈ V.1.1 ⊓ K) : φ u σ = 1 := f2 u σ (congrArg Units.val (smul_div_eq_of_iterate_commutator_smul_eq p2 cO (fun ω e => by
      obtain ⟨j, -, rfl⟩ := q.eq_pow_of_pow_eq_one e
      exact ⟨(_root_.mem_fixingSubgroup_iff _).1 (l1_mu gW) _ e, fun σ s => by rw [map_pow, zO σ s]⟩) (fun τ s => Units.ext (show τ (_ ^ p) = _ ^ p from hY u ▸ s _)) σ.2 n (Units.ext (by
    have o := iterate_induction_of_forall (f := fun h => γ * h * γ⁻¹ * h⁻¹) (· ∈ O) (fun _ k => mul_mem (cO _ k) (inv_mem k)) σ.2 (p ^ n)
    have o' := iterate_induction_of_forall (f := fun h => γ * h * γ⁻¹ * h⁻¹) (· ∈ K) (fun _ k => mul_mem (li.1.conj_mem _ k γ) (inv_mem k)) s.2 (p ^ n)
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_lt (Nat.lt_pow_self hp.out.one_lt : n < p ^ n)
    refine (A _ u.2).2 _ ((hY u).trans (hc u)) _ ?_ (zO _ o) (hY u ▸ o _)
    rw [e, Function.iterate_succ_apply'] at o' ⊢
    exact cm γ gB _ (add_comm m n ▸ hV γ gB _ s.1 m) o'))))
  have fi := Set.finite_of_encard_le_coe (hD O)
  obtain ⟨ψ, -, mx⟩ := fi.toFinset.exists_max_image (fun ψ => (Finset.univ.filter (φ · = ψ)).card) ⟨1, fi.mem_toFinset.2 ⟨continuous_const, fun _ _ => rfl⟩⟩
  have l1 : R.card ≤ (Finset.univ.filter (φ · = ψ)).card * D := (Fintype.card_coe R).ge.trans ((Finset.card_le_mul_card_image_of_maps_to (fun u _ => fi.mem_toFinset.2 ⟨f1 u, ki u⟩) _ mx).trans
    (Nat.mul_le_mul_left _ (by exact_mod_cast fi.encard_eq_coe_toFinset_card.ge.trans (hD O))))
  have di u v (y : Fˣ) (e : c u = c v * y ^ p) : u = v := by_contra fun ne => by
    obtain ⟨l, w⟩ := (hR _ u.2).2 _ v.2 fun e => ne (Subtype.ext e)
    have e : ‖(y.1 : SenTheoryCharts.Qb p) ^ p - 1‖ = ‖η₀ * (u - v)‖ := by
      rw [← one_mul ‖_ - 1‖, ← n1 _ v.2, ← norm_mul, mul_sub η₀, ← add_sub_add_left_eq_sub (η₀ * _) _ 1, ← hc, ← hc, e, mul_sub_one]; rfl
    refine w (y.1 - 1) (fun σ s t => ?_) ((norm_sub_one_pow_eq_norm_pow_sub_one r0.le rp (e ▸ l) (by rw [e, mul_sub, sub_eq_add_neg]; exact ne_lt (A _ u.2).1 ((norm_neg _).trans_lt (A _ v.2).1))).trans e)
    rw [map_sub, map_one, show σ y.1 = y.1 from (IntermediateField.fixingSubgroup_sup.ge ⟨s, wT σ (n2_w.1 t)⟩ : σ ∈ F.fixingSubgroup) _]
  have l2 : (Finset.univ.filter (φ · = ψ)).card ^ orderOf (g⁻¹ ^ p ^ n) ≤ p ^ (2 * Module.finrank ℚ_[p] F + 2 * orderOf (g⁻¹ ^ p ^ n)) := by
    rcases (Finset.univ.filter (φ · = ψ)).eq_empty_or_nonempty with e | ⟨v, hv⟩
    · rw [e, Finset.card_empty, zero_pow (orderOf_pos _).ne']; exact Nat.zero_le _
    rw [← Finset.card_image_of_injective _ (f := fun u => c u / c v) fun u w e => di u w 1 (by simpa using e)]
    refine fk p p2 F _ _ inferInstance (Finset.forall_mem_image.2 fun u hu => ⟨⟨⟨_, mem_of_fixed_by_fixingSubgroup F (y := (γ⁻¹ ^ p ^ n • Y u / Y u).1 / (γ⁻¹ ^ p ^ n • Y v / Y v).1) fun σ s => ?_⟩, Subtype.ext ?_⟩, Finset.forall_mem_image.2 fun w _ y e => by
      rw [di u w y (by rwa [div_mul_eq_mul_div, div_left_inj] at e)]⟩)
    · rw [map_div₀, f3 u ⟨σ, s⟩, f3 v ⟨σ, s⟩, (Finset.mem_filter.1 hu).2, (Finset.mem_filter.1 hv).2, mul_div_mul_left _ _ (pow_ne_zero _ (q.ne_zero hp.out.ne_zero))]
    · rw [IntermediateField.coe_mul, IntermediateField.coe_pow, div_pow, zp, zp, ← IntermediateField.coe_div, ← IntermediateField.coe_mul, Units.val_div_eq_div_val, map_div₀]
      congr 1; field_simp
  have o1 : orderOf (g⁻¹ ^ p ^ n) ≤ Module.finrank ℚ_[p] F := orderOf_le_card_univ.trans AlgEquiv.card_le
  have o2 : 2 * a * d * (D + 2) < orderOf (g⁻¹ ^ p ^ n) := by
    obtain ⟨j, hj⟩ := exists_pow_prime_pow_mem_of_relIndex_wild O.isClosed (relIndex_ne_zero_of_isOpen_galois O.isOpen _)
    obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one (x := g⁻¹ ^ p ^ n) (n := p ^ j) (by
      rw [← pow_mul]; exact AlgEquiv.ext fun y => Subtype.ext ((gi _ y).trans (pow_mul γ⁻¹ _ _ ▸ hj _ (pow_mem (inv_mem gW) _) y))))
    refine e ▸ (not_le.1 fun l => bp ?_).trans (Nat.lt_pow_self hp.out.one_lt)
    have := gi (p ^ (n + (t + 2 * a * d * (D + 2)))) ⟨b, le_sup_left (b := T) bE⟩
    rw [pow_add, pow_mul g⁻¹, orderOf_dvd_iff_pow_eq_one.1 (e ▸ pow_dvd_pow p (l.trans (Nat.le_add_left _ _))), ← pow_add, inv_pow] at this
    exact (AlgEquiv.eq_symm_apply _).1 this
  have o3 : Module.finrank ℚ_[p] F ≤ Module.finrank ℚ_[p] E * d := finrank_sup_le E T
  generalize orderOf (g⁻¹ ^ p ^ n) = o at *
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 (show p ^ (Module.finrank ℚ_[p] E * o) ≤ p ^ ((2 * Module.finrank ℚ_[p] F + 2 * o + D * o) * a) by
    rw [pow_mul, pow_mul, pow_add _ (_ + _), pow_mul p D]
    exact (Nat.pow_le_pow_left cR o).trans ((pow_right_comm _ _ _).trans_le (Nat.pow_le_pow_left ((Nat.pow_le_pow_left l1 o).trans ((mul_pow _ _ _).trans_le (Nat.mul_le_mul l2 (Nat.pow_le_pow_left (Nat.lt_pow_self hp.out.one_lt).le o)))) a)))
  generalize Module.finrank ℚ_[p] F = f at *
  generalize Module.finrank ℚ_[p] E = e at *
  have h1 : 2 * a * (D + 2) < e := lt_of_mul_lt_mul_right (a := d) (by nlinarith) (Nat.zero_le _)
  nlinarith [Nat.mul_le_mul_right o h1, Nat.mul_le_mul_left e o2, Nat.mul_le_mul_left a o3, Nat.zero_le (e * a * d * D)]
end ProPGrothendieck.CurvesOverTowers
