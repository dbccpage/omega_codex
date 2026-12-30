import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Lemmas

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R Multiplicative ProPGrothendieck.CurveTowers.T Topology
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield Kv CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open ProPGrothendieck.CurveTowers.T.B (IsClassKillingSubgroup InertialCentralizer InertialCentralizerPResidual IsUnbranchedOverDisc ForAllTowersWithSubfield)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
open ProPGrothendieck.CurveTowers.U (valuation_lt_one_iff_eq_zero_or_inv_notMem₈ isPlace_comap_ringEquiv place_constant_unique mem_place_of_valuation_sub_lt_one)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {W : ResidueDisc₂ F} {s x : F}
theorem valuation_lt_one_of_point_of_abv_lt_one {W : ValuationSubring F} (pt : IsSpecialFibrePoint₂ p v W) {a : F} (h : v a < 1) : W.valuation a < 1 :=
  valuation_lt_one_iff_eq_zero_or_inv_notMem₈.2 (or_iff_not_imp_left.2 fun a0 m => absurd (pt.1 _ m) (not_le.2 (by rw [map_inv₀]; exact (one_lt_inv₀ (v.pos a0)).2 h)))
theorem Sm_disc_coordinate (p2 : p ≠ 2) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (sm : IsSmoothWithCoordinate v D L x) (dk : IsDiscParameter₂ v D L W s) : IsSmoothWithCoordinate v D L s ∧ v (D s) = v (D x) ∧ v s = 1 := by
  obtain ⟨pt, un, -, aW, -, hs, φ, φs, h, -⟩ := dk
  have vs : v s = 1 := le_antisymm (pt.1 _ (aW _ hs)) ((h ⟨s, hs⟩).2.1.2 ⟨1, by simp [φs]⟩)
  have s0 : s ≠ 0 := fun o => by simp [o] at vs
  have rd : CurveTowers.F.ResidueNotPthPower v L s := ⟨un.1, vs.le, fun b bL => not_lt.1 fun c => by
    have k : W.W.valuation (s - b ^ p) < W.W.valuation s := by
      have := valuation_lt_one_of_point_of_abv_lt_one pt (a := (s - b ^ p) / s) (by rwa [map_div₀, vs, div_one])
      rw [map_div₀] at this
      exact (div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0))).1 this
    have e : W.W.valuation (b ^ p) = W.W.valuation s := by
      have := Valuation.map_sub_eq_of_lt_right _ k
      rwa [sub_sub_cancel_left, Valuation.map_neg] at this
    rw [map_pow] at e
    have b1 : W.W.valuation b < 1 := (pow_lt_one_iff_of_nonneg zero_le hp.out.ne_zero).1 (e ▸ un.2.1)
    exact absurd (e ▸ pow_le_pow_left₀ zero_le (un.2.2 b bL b1) p) (not_le.2 (pow_lt_self_of_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 s0)) un.2.1 hp.out.one_lt))⟩
  have k := ((CurveTowers.F.s0_holds p F v D L p2 na vc x sm).2 s un.1).2
  exact ⟨k.2 rd, (k.1 vs.le).1 rd, vs⟩
omit [Algebra (Qb p) F] in
theorem abv_pow_sub_one_pow_prime_pow_sub_lt_one (na : IsNonarchimedean v) (p2 : p ≠ 2) (h : v p < 1) {X : F} (x1 : v X ≤ 1) (n A : ℕ) : v ((X ^ n - 1) ^ p ^ A - (X ^ (n * p ^ A) - 1)) < 1 := by
  have := et_frob na h A (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) x1 : v (X ^ n) ≤ 1) (by simp : v (-1 : F) ≤ 1)
  rwa [(hp.out.odd_of_ne_two p2).pow.neg_one_pow, ← sub_eq_add_neg, ← sub_eq_add_neg, ← pow_mul] at this
end
theorem exists_coprime_mul_prime_pow_eq {p : ℕ} (hp : p.Prime) {a u r e : ℕ} (e0 : e ≠ 0) (h : p ^ a ≡ 1 [MOD ordCompl[p] (e * (p - 1))]) :
    ∃ n j, p ^ (a + u) + (p ^ a - 1) * r = n * p ^ j ∧ n.Coprime (p * e) ∧ n.Coprime (p - 1) ∧ n ≠ 0 := by
  have E0 : e * (p - 1) ≠ 0 := mul_ne_zero e0 (Nat.sub_ne_zero_of_lt hp.one_lt)
  have N0 : p ^ (a + u) + (p ^ a - 1) * r ≠ 0 := (Nat.add_pos_left (pow_pos hp.pos _) _).ne'
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 h.symm
  have c1 : (ordCompl[p] (p ^ (a + u) + (p ^ a - 1) * r)).Coprime (ordCompl[p] (e * (p - 1))) :=
    Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd _ _) (by rw [hk, mul_assoc, Nat.coprime_add_mul_left_left]; exact (Nat.coprime_ordCompl hp E0).pow_left _)
  have c2 := (Nat.coprime_ordCompl hp N0).symm
  have c3 : (ordCompl[p] (p ^ (a + u) + (p ^ a - 1) * r)).Coprime (e * (p - 1)) := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self (e * (p - 1)) p]; exact (c2.pow_right _).mul_right c1
  exact ⟨_, _, (Nat.ordProj_mul_ordCompl_eq_self _ p).symm.trans (mul_comm _ _), c2.mul_right (c3.coprime_dvd_right (dvd_mul_right _ _)), c3.coprime_dvd_right (dvd_mul_left _ _), (Nat.ordCompl_pos _ N0).ne'⟩
theorem exists_isCoprime_pow_eq_zpow {p n C j i j' Cm M : ℕ} {y ρ : ℝ} (p1 : 1 < p) (cp : n.Coprime p) (n0 : n ≠ 0) (hM : M = p ^ C * (n * p ^ j)) (h1 : y ^ (M * p ^ i) * ρ ^ p ^ Cm = 1) (h2 : ρ ^ ((p - 1) * p ^ j') = (p : ℝ) ^ ((p - 1) * n - 1)) :
    ∃ x : ℤ, IsCoprime x n ∧ y ^ (n * (p ^ (C + j + i + j') * (p - 1))) = (p : ℝ) ^ x := by
  refine ⟨-(((p - 1) * n - 1) * p ^ Cm : ℕ), ?_, ?_⟩
  · rw [IsCoprime.neg_left_iff, Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.mul_left ?_ (cp.symm.pow_left _)
    have : (p - 1) * n - 1 + 1 = (p - 1) * n := Nat.sub_add_cancel (Nat.mul_pos (Nat.sub_pos_of_lt p1) (Nat.pos_of_ne_zero n0))
    exact Nat.Coprime.coprime_dvd_right (this.symm ▸ dvd_mul_left _ _ : n ∣ (p - 1) * n - 1 + 1) (Nat.coprime_self_add_right.2 (Nat.coprime_one_right _))
  · have := congrArg (· ^ ((p - 1) * p ^ j')) h1
    simp only [mul_pow, one_pow] at this
    rw [← pow_mul, ← pow_mul ρ, mul_comm (p ^ Cm), pow_mul ρ, h2, ← pow_mul] at this
    rw [zpow_neg, zpow_natCast, ← eq_inv_of_mul_eq_one_left this, hM]
    congr 1; ring
theorem eventually_of_pow_mul_eq_one_nhdsLT_one {R : ℝ → Prop} (h : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), R ρ) {M p : ℕ} (M0 : M ≠ 0) (p1 : 1 < p) {B : ℝ} (B1 : 1 < B) : ∀ᶠ i in atTop, ∀ y : ℝ, 0 ≤ y → y ^ (M * p ^ i) * B = 1 → R y := by
  obtain ⟨l, l1, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 h
  have t : Tendsto (fun i => M * p ^ i) atTop atTop := tendsto_atTop_mono (fun i => (Nat.lt_pow_self p1).le.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero M0))) tendsto_id
  have l0 : 0 ≤ max l 0 := le_max_right _ _
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one l0 (max_lt l1 one_pos)).comp t).eventually (gt_mem_nhds (inv_pos.2 (one_pos.trans B1)))] with i hi y y0 e
  have k0 : M * p ^ i ≠ 0 := mul_ne_zero M0 (pow_ne_zero _ (Nat.ne_zero_of_lt p1))
  have e' := eq_inv_of_mul_eq_one_left e
  exact hl ⟨(le_max_left _ _).trans_lt (lt_of_pow_lt_pow_left₀ _ y0 (e' ▸ hi)), (pow_lt_one_iff_of_nonneg y0 k0).1 (e' ▸ inv_lt_one_of_one_lt₀ B1)⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q)
theorem cuspidalMarkPowerSubgroup_normal (a : ℕ) : (CuspidalMarkPowerSubgroup S a).Normal := Subgroup.is_normal_topologicalClosure _
theorem isClosed_Kn₃ (a : ℕ) : IsClosed (CuspidalMarkPowerSubgroup S a : Set Y.Q) := Subgroup.isClosed_topologicalClosure _
theorem cuspidalMarkPowerSubgroup_le_zero (a : ℕ) : CuspidalMarkPowerSubgroup S a ≤ CuspidalMarkPowerSubgroup S 0 := Subgroup.topologicalClosure_minimal _ ((Subgroup.normalClosure_le_normal (by
  rintro _ ⟨i, rfl⟩
  exact pow_mem (show S.c i.succ (ofAdd 1) ∈ Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1) ^ p ^ 0) from Subgroup.subset_normalClosure ⟨i, by simp⟩) _)).trans (Subgroup.le_topologicalClosure _)) (isClosed_Kn₃ S 0)
theorem mellinBound_dp (l : Lw Y) (a : ℕ) (h : l.K = CuspidalMarkPowerSubgroup S a) : l.IsGeneratedByDeepCusps S a := by
  unfold Lw.IsGeneratedByDeepCusps
  rw [h]
  refine Subgroup.topologicalClosure_minimal _ (le_trans ?_ (Subgroup.le_topologicalClosure _)) (Subgroup.isClosed_topologicalClosure _)
  refine Subgroup.closure_mono fun g hg => ?_
  obtain ⟨_, ⟨i, rfl⟩, c⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨o, rfl⟩ := isConj_iff.1 c
  exact ⟨Subgroup.le_topologicalClosure _ (Subgroup.conjugatesOfSet_subset_normalClosure hg), i.succ, o, ofAdd 1, conj_pow ..⟩
variable {S} {τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]}
theorem hom_eq_one_on_cusps_and_markPowerSubgroup (c : Continuous τ) (h : ∀ i q (d : (⊤ : Subgroup Y.Q)), d = cu S i q → τ d = 1) :
    (∀ i q z (d : (⊤ : Subgroup Y.Q)), d.1 = q * S.c i z * q⁻¹ → τ d = 1) ∧ ∀ a (d : (⊤ : Subgroup Y.Q)), d.1 ∈ CuspidalMarkPowerSubgroup S a → τ d = 1 := by
  have cm : Continuous fun d : Y.Q => τ ⟨d, trivial⟩ := c.comp (continuous_id.subtype_mk _)
  refine ⟨fun i q z d e => ?_, fun a d m => ?_⟩
  · obtain rfl : d = ⟨q * S.c i (ofAdd (toAdd z)) * q⁻¹, trivial⟩ := Subtype.ext e
    refine PadicInt.denseRange_natCast.induction_on (p := fun z => τ ⟨q * S.c i (ofAdd z) * q⁻¹, trivial⟩ = 1) (toAdd z) (isClosed_eq (cm.comp (by fun_prop)) continuous_const) fun j => ?_
    have : (⟨q * S.c i (ofAdd (j : ℤ_[p])) * q⁻¹, trivial⟩ : (⊤ : Subgroup Y.Q)) = ⟨cu S i q, trivial⟩ ^ j := Subtype.ext (by
      rw [Subgroup.coe_pow]; simp only [cu]; rw [conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one])
    rw [this, map_pow, h i q _ rfl, one_pow]
  · let G : Subgroup Y.Q := (τ.comp (Subgroup.topEquiv (G := Y.Q)).symm.toMonoidHom).ker
    have : CuspidalMarkPowerSubgroup S a ≤ G := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      exact pow_mem (show S.c i.succ (ofAdd 1) ∈ G from h i.succ 1 _ (by simp [cu])) _)) (isClosed_singleton.preimage cm)
    exact this m
theorem exists_mem_map_eq_ofAdd_one (c : Continuous τ) (sj : Function.Surjective τ) {I H : Subgroup Y.Q} (cl : IsClosed (I : Set Y.Q)) (on : ∀ b, SubgroupPairCondition₂ I (H ⊓ B.CharacterLevelSubgroup₂ τ b) ⊤) : ∃ d : (⊤ : Subgroup Y.Q), d.1 ∈ I ∧ τ d = ofAdd 1 := by
  obtain ⟨u, hu⟩ := sj (ofAdd 1)
  have cm : Continuous fun d : Y.Q => toAdd (τ ⟨d, trivial⟩) := continuous_toAdd.comp (c.comp (continuous_id.subtype_mk _))
  have : (1 : ℤ_[p]) ∈ closure ((fun d : Y.Q => toAdd (τ ⟨d, trivial⟩)) '' I) := Metric.mem_closure_iff.2 fun ε e0 => by
    obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one e0 (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt) : ((p : ℝ))⁻¹ < 1)
    obtain ⟨d, dI, -, k, hk, e⟩ := on b u.1 trivial
    refine ⟨_, ⟨d, dI, rfl⟩, lt_of_le_of_lt ?_ hb⟩
    have e2 : k = u * (⟨d, trivial⟩ : (⊤ : Subgroup Y.Q))⁻¹ := Subtype.ext e
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ b).2 (show toAdd (τ k) ∈ Ideal.span {(p : ℤ_[p]) ^ b} from hk)
    rwa [e2, map_mul, map_inv, hu, toAdd_mul, toAdd_inv, toAdd_ofAdd, ← sub_eq_add_neg, zpow_neg, zpow_natCast, ← inv_pow, ← dist_eq_norm] at this
  rw [(cl.isCompact.image cm).isClosed.closure_eq] at this
  obtain ⟨d, dI, e⟩ := this
  exact ⟨⟨d, trivial⟩, dI, e⟩
theorem exists_continuousHom_toAdd_eq {V : OpenSubgroup Y.Q} {K : Subgroup Y.Q} {E : Y.Q → ℤ_[p]} (h : IsClassKillingSubgroup K (B.CharacterLevelSubgroup₂ τ 0 ⊓ V) E) : ∃ e' : V.toSubgroup →* Multiplicative ℤ_[p], Continuous e' ∧ ∀ d, toAdd (e' d) = E d := by
  have le : V.toSubgroup ≤ B.CharacterLevelSubgroup₂ τ 0 ⊓ V := le_inf (fun d _ => ⟨⟨d, trivial⟩, by simp [Ideal.span_singleton_one], rfl⟩) le_rfl
  exact ⟨MonoidHom.mk' (fun d => ofAdd (E d)) fun a b => by rw [← ofAdd_add, ← h.2.1.2 _ (le a.2) _ (le b.2)]; rfl, continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 (h.2.1.1.mono le)), fun _ => rfl⟩
end
end ProPGrothendieck.CurveTowers.W
