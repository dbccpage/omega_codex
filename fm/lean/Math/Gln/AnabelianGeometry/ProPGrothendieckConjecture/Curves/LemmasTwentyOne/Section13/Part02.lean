import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.M
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {x : F}
omit hp in
theorem abv_eq_of_abv_sub_lt (hv : IsNonarchimedean v) {a b : F} (h : v (a - b) < v a) : v b = v a := by
  refine le_antisymm (by simpa using (s0_sub hv a (a - b)).trans (max_le le_rfl h.le)) (not_lt.1 fun o => ?_)
  simpa using (hv (a - b) b).trans_lt (max_lt h o)
section
variable {k κ : Type} [Field k] [Field κ] [Algebra k κ] [Algebra (unitBallValuationSubring₂ p) k] [Algebra (unitBallValuationSubring₂ p) κ] [IsScalarTower (unitBallValuationSubring₂ p) k κ]
  {Γ : Subalgebra (unitBallValuationSubring₂ p) (F × κ)} {x' : κ} (S : cmS k v Γ) (hx : (x, x') ∈ Γ) (t : Transcendental k x') (N : Subfield (Qb p))
include S hx t
theorem exists_aeval_eq_smul_abv_eq_one (g : (Qb p)[X]) (h : ∀ i, g.coeff i ∈ N) : ∃ c ∈ N, ∃ a : (unitBallValuationSubring₂ p)[X], (∀ i, (a.coeff i).1 ∈ N) ∧
    aeval x g = c • aeval x a ∧ v (aeval x a) = 1 := by
  classical
  by_cases o : g.coeffs.Nonempty
  swap
  · simp only [Finset.not_nonempty_iff_eq_empty, coeffs_empty_iff] at o
    exact ⟨0, zero_mem _, 1, fun i => by rw [coeff_one]; split_ifs <;> simp, by simp [o]⟩
  obtain ⟨c, c1, c2⟩ := Finset.exists_max_image _ norm o
  obtain ⟨i, j, g3⟩ := mem_coeffs_iff.1 c1
  have c0 : c ≠ 0 := g3 ▸ mem_support_iff.1 j
  have cN : c ∈ N := g3 ▸ h i
  obtain ⟨a, e⟩ := (lifts_iff_coeff_lifts (f := algebraMap (unitBallValuationSubring₂ p) (Qb p)) (C c⁻¹ * g)).2 fun j => ⟨⟨(C c⁻¹ * g).coeff j, mem_unitBallValuationSubring_iff.2 (by
    rw [coeff_C_mul, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 c0)]
    by_cases z : g.coeff j = 0
    · simp [z]
    · exact c2 _ (coeff_mem_coeffs z))⟩, rfl⟩
  have e' : ∀ j, (a.coeff j).1 = c⁻¹ * g.coeff j := fun j => by simpa using congrArg (coeff · j) e
  refine ⟨c, cN, a, fun j => e' j ▸ mul_mem (inv_mem cN) (h j), ?_, (cm_one S (cm_ev k hx a)).1 fun z => ?_⟩
  · rw [← aeval_map_algebraMap (Qb p) x a, show a.map _ = _ from e, ← map_smul, smul_eq_C_mul, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]
  · have := congrArg (coeff · i) (transcendental_iff.1 t _ z)
    simp [show a.coeff i = 1 from Subtype.ext (by rw [e', ← g3, inv_mul_cancel₀ c0]; rfl)] at this
theorem exists_norm_eq_and_residue_mem_of_mem_adjoin {z : F} (h : z ∈ N⟮x⟯) : ∃ c ∈ N, v z = ‖c‖ ∧ ∀ (M : Subfield κ) z', x' ∈ M → (∀ c : unitBallValuationSubring₂ p, c.1 ∈ N → algebraMap _ κ c ∈ M) → (z, z') ∈ Γ → z' ∈ M := by
  obtain ⟨α, γ, -, g0, e⟩ := cm_frac h
  obtain ⟨c, c1, a, c2, c3, c5⟩ := exists_aeval_eq_smul_abv_eq_one S hx t N (α.map (algebraMap _ _)) fun i => by rw [coeff_map]; exact (α.coeff i).2
  obtain ⟨c', d1, d, d2, d3, d5⟩ := exists_aeval_eq_smul_abv_eq_one S hx t N (γ.map (algebraMap _ _)) fun i => by rw [coeff_map]; exact (γ.coeff i).2
  rw [aeval_map_algebraMap] at c3 d3
  have c0 : c' ≠ 0 := fun o => g0 (by simp [d3, o])
  have e' : z * aeval x d = (c'⁻¹ * c) • aeval x a := by rw [mul_smul, eq_inv_smul_iff₀ c0, ← mul_smul_comm, ← d3, e, c3]
  have c4 := congrArg v e'
  rw [Algebra.smul_def, map_mul, v.map_mul, d5, c5, mul_one, mul_one, S.hc] at c4
  refine ⟨_, mul_mem (inv_mem d1) c1, c4, fun M z' m1 cM o => ?_⟩
  have pM : ∀ g : (unitBallValuationSubring₂ p)[X], (∀ i, (g.coeff i).1 ∈ N) → aeval x' (g.map (algebraMap _ k)) ∈ M := fun g h => by
    rw [aeval_map_algebraMap, aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (cM _ (h i)) (pow_mem m1 _)
  have g := cm_ev k hx d
  let u : unitBallValuationSubring₂ p := ⟨c'⁻¹ * c, mem_unitBallValuationSubring_iff.2 (c4 ▸ S.le o)⟩
  rw [eq_div_of_mul_eq ((cm_one S g).2 d5) ((cm_eq S (cm_mul o g) (cm_mul (cm_c u) (cm_ev k hx a))).2 (by rw [e', Algebra.smul_def, sub_self]; simp))]
  exact div_mem (mul_mem (cM u (mul_mem (inv_mem d1) c1)) (pM _ c2)) (pM _ d2)
end
theorem sm_adjoin_of_dense_rational_field (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (hG : ∀ c : Qb p, v (x - algebraMap _ F c) = max 1 ‖c‖) {D : Derivation (Qb p) F F} {t : Set F} (xt : x ∈ t)
    (c₀ : Finset (Qb p)) (dn : ∀ N : Subfield (Qb p), (c₀ : Set (Qb p)) ⊆ N → ∀ a ∈ adjoin N t, ∀ ε > 0, ∃ b ∈ N⟮x⟯, v (a - b) < ε) (d0 : D x ≠ 0)
    (dr : ∀ a ∈ adjoin (Qb p) t, D a ∈ adjoin (Qb p) t ∧ v (D a) ≤ v a * v (D x)) : IsSmoothWithCoordinate v D (adjoin (Qb p) t) x := by
  classical
  obtain ⟨k, κ, _, _, _, _, _, _, _, _, _, Γ, S⟩ := cm_res hv hc
  have v1 : v x = 1 := by simpa using hG 0
  obtain ⟨x', hx⟩ := S.ex v1.le
  have tr : Transcendental k x' := fun h => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k x' (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
    obtain ⟨c, rfl⟩ := S.rs c
    have := (cm_eq S hx (cm_c c)).1 (e.symm.trans (IsScalarTower.algebraMap_apply _ _ _ c).symm)
    rw [hG] at this; simp at this
  have rp : ∀ N : Subfield (Qb p), (c₀ : Set (Qb p)) ⊆ N → ∀ a ∈ adjoin N t, (a ≠ 0 → ∃ c ∈ N, v a = ‖c‖) ∧
      ∀ (M : Subfield κ) z', x' ∈ M → (∀ c : unitBallValuationSubring₂ p, c.1 ∈ N → algebraMap _ κ c ∈ M) → (a, z') ∈ Γ → z' ∈ M := fun N n a m => by
    refine ⟨fun a0 => ?_, fun M z' m1 m2 o => ?_⟩
    · obtain ⟨b, b1, b2⟩ := dn N n a m _ (v.pos a0)
      exact (exists_norm_eq_and_residue_mem_of_mem_adjoin S hx tr N b1).imp fun c h => ⟨h.1, abv_eq_of_abv_sub_lt hv b2 ▸ h.2.1⟩
    · obtain ⟨b, b1, b2⟩ := dn N n a m 1 one_pos
      obtain ⟨_, -, -, h⟩ := exists_norm_eq_and_residue_mem_of_mem_adjoin S hx tr N b1
      exact h M z' m1 m2 (by simpa using sub_mem o (cm_zero S b2))
  have xL : x ∈ adjoin (Qb p) t := subset_adjoin _ _ xt
  have pw : ∀ a b (q : ℕ), q ≠ 0 → v a ≤ 1 → v (a - b ^ q) < 1 → v b ≤ 1 := fun a b q q0 l m => (pow_le_one_iff_of_nonneg (v.nonneg _) q0).1 (by
    simpa using (s0_sub S.hv a (a - b ^ q)).trans (max_le l m.le))
  refine ⟨⟨xL, v1.le, fun b m => not_lt.1 fun l => ?_⟩, fun A => ?_, fun a l h => ?_, d0, dr⟩
  · have b1 := pw _ _ _ hp.out.ne_zero v1.le l
    have h1 := (dr _ (sub_mem xL (pow_mem m p))).2.trans_lt (mul_lt_of_lt_one_left (v.pos d0) l)
    rw [map_sub] at h1
    have h2 := abv_eq_of_abv_sub_lt hv h1
    have h3 : v (p : F) < 1 := by rw [← map_natCast (algebraMap (Qb p) F), hc]; exact norm_prime_lt_one_algClosure
    rw [D.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_pow] at h2
    have h4 : v b ^ (p - 1) * v (D b) ≤ 1 * (1 * v (D x)) :=
      mul_le_mul (pow_le_one₀ (v.nonneg _) b1) ((dr b m).2.trans (by gcongr)) (v.nonneg _) one_pos.le
    nlinarith [v.pos d0, v.nonneg (p : F)]
  · choose c hc' using fun a : adjoin (Qb p) t => exists_finset_mem_adjoin_subfield₂ a.2
    obtain ⟨N, ϖ, n1, n2, n3⟩ := cm_fin (c₀ ∪ A.biUnion c)
    rw [Finset.coe_union, Set.union_subset_iff] at n1
    refine ⟨(adjoin N t).toSubfield, ϖ, (adjoin_le_iff (T := (adjoin (Qb p) t).restrictScalars N)).2 (subset_adjoin _ _), fun a m => hc' a N (.trans (Finset.subset_biUnion_of_mem c m) n1.2),
      (adjoin N t).algebraMap_mem ⟨ϖ, n2⟩, fun a m => ⟨fun o => ?_, fun l => ?_⟩⟩
    · obtain ⟨c, c1, c4⟩ := (rp N n1.1 a m).1 o
      exact c4 ▸ (n3 c c1).1 fun z => o (by simpa [z] using c4)
    let N' : Subfield κ :=
      { (Γ.toSubring ⊓ (adjoin N t).toSubring.comap (.fst _ _)).map (.snd _ _) with
        inv_mem' := by
          rintro _ ⟨⟨a, b⟩, h, rfl⟩
          by_cases o : b = 0
          · exact ⟨0, ⟨Γ.zero_mem, (adjoin N t).zero_mem⟩, by simp [o]⟩
          · exact ⟨_, ⟨cm_inv S h.1 o, inv_mem (show a ∈ adjoin N t from h.2)⟩, rfl⟩ }
    have nm : ∀ {a b}, (a, b) ∈ Γ → a ∈ adjoin N t → b ∈ N' := fun h m => ⟨_, ⟨h, m⟩, rfl⟩
    obtain ⟨M, m1, m2, m3⟩ := cm_exp (p := p) N' (nm hx (subset_adjoin _ _ xt))
    have cM : ∀ c : unitBallValuationSubring₂ p, c.1 ∈ N → algebraMap _ κ c ∈ M := fun c h => by
      obtain ⟨i, j, lt, e⟩ := (n3 _ h).2 c.2
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt lt
      have g : (algebraMap _ F c.1, algebraMap _ κ c) ∈ Γ := Γ.algebraMap_mem c
      rw [← S.hc, map_sub, map_pow, map_pow] at e
      have := (cm_eq S (pow_mem_reductionGraph g _) (pow_mem_reductionGraph g _)).2 e
      have := m2 _ (pow_mem (nm g ((adjoin N t).algebraMap_mem ⟨_, h⟩)) (p ^ l))
      rwa [show (algebraMap _ κ c ^ p ^ l) ^ p = algebraMap _ κ c from (iterateFrobenius κ p i).injective (by
        simp only [iterateFrobenius_def, ← pow_mul, ← pow_succ, ← pow_add]; rw [add_comm, ← add_assoc]; exact Eq.symm ‹_›)] at this
    obtain ⟨a', o⟩ := S.ex l
    obtain ⟨b, rfl⟩ := m3 a' ((rp N n1.1 a m).2 M a' m1 cM o)
    choose z z1 z2 using fun i => (b i).2
    refine ⟨fun i => ⟨(z i).1, (z1 i).2⟩, (cm_eq S o ?_).1 rfl⟩
    convert sum_mem (t := Finset.univ) fun (i : Fin p) _ => mul_mem (pow_mem hx i.1) (pow_mem (show z i ∈ Γ from (z1 i).1) p) using 1
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, ← z2])
  · obtain ⟨a', o⟩ := S.ex l
    obtain ⟨c, e⟩ := cm_pow hp.out tr (r := a') fun j => by
      obtain ⟨b, m, e⟩ := h j
      obtain ⟨b', o'⟩ := S.ex (pw _ _ _ (pow_ne_zero _ hp.out.ne_zero) l e)
      obtain ⟨c, m'⟩ := exists_finset_mem_adjoin_subfield₂ m
      exact ⟨b', (rp ⊤ (by simp) b (m' ⊤ (by simp))).2 k⟮x'⟯.toSubfield b' (mem_adjoin_simple_self k x')
        (fun c _ => IsScalarTower.algebraMap_apply _ k κ c ▸ k⟮x'⟯.algebraMap_mem _) o', (cm_eq S o (pow_mem_reductionGraph o' _)).2 e⟩
    obtain ⟨c, rfl⟩ := S.rs c
    exact ⟨c, (cm_eq S o (cm_c c)).1 (e.trans (IsScalarTower.algebraMap_apply _ _ _ c).symm)⟩
end ProPGrothendieck.CurveTowers.U
