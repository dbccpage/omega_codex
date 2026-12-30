import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part28
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open Filter IntermediateField ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial Topology
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition co_m norm_pow_sub_le_inv_and_valuation_pow co_M co_ap dvd_appr_one_of_dvd characterValueIs exists_teichmuller_norm_sub_pow_lt_one)
open ProPGrothendieck.CurveTowers.T.R (NegativePowerCoeff HasInverseSquareLead)
open AbsoluteGrothendieck.L0 (Qb)
theorem genusOneCoreLemma_of_local_lemmas : AllLocalLayersSmooth → LocalKummerFormExists → LocalDiscPointsLemma → LocalSheetsOfOneRadius → LocalPoleRemovalLemma → LocalKummerRootsExist → LocalDiscEquivariance → C2 → C3 → T.R.NonPowerAuxiliaryStatement → T.R.C2 → LocalDiscAuxiliaryStatement → GenusOneLevelParameterLemma → D5 → D6 → C7 → D8 → CharacterReadAtRoot₂ → LocalSheetsToOrbit → GenusOneCoreLemma := by
  rintro _ _ _ _ _ _ eq _ c3 cl c2 ss uq c5 c6 c7 c8 ch eg p hp Y T v D x ζ O₀ hv hc sm dx hd hi hζ ϱ τ T₀ _ ϱ1 ϱ2 ϱ3 mf m1 ld hT S e w rfl ci N B W₀ c₀ H E n₀ A₀ C₀ 𝓖 hz cz hW mg E0 wg gc hn
  classical
  have r1 := r1_holds
  have r2 := r2_of r1
  have x1 := C.x1_of r1 r2
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have n0 : n₀ ≠ 0 := fun h => hz.1 (h ▸ dvd_zero _)
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  obtain ⟨J, hJ, J1⟩ : ∃ J : Finset (Qb p), J.card = n₀ ∧ ∀ ω, ω ∈ J ↔ ω ^ n₀ = 1 := by
    have : NeZero n₀ := ⟨n0⟩
    obtain ⟨o, ho⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n₀
    exact ⟨_, ho.card_nthRootsFinset, fun ω => mem_nthRootsFinset (by omega) _⟩
  replace hJ : Nat.card J = n₀ := by simpa using hJ
  have J2 := fun ω : J => (J1 _).1 ω.2
  let w₉ : J := ⟨1, (J1 _).2 (one_pow _)⟩
  have : Nonempty J := ⟨w₉⟩
  let W : J → _ := fun ω => W₀ ω
  let s : J → T.KK := fun ω => S - algebraMap _ _ ω.1
  have co : ∀ ω, IsUnbranchedDiscParameter₂ T v D (W ω) (s ω) := fun ω => (hW _ (J2 ω)).2.1
  have wv : ∀ ω, (W ω).valuation (D S / D (s ω)) = 1 := fun ω => by
    rw [map_sub, D.map_algebraMap, sub_zero, div_self (fun z => by simp [z] at m1), map_one]
  have au : ∀ {R}, ForAllCyclicTowers R → R p Y T v D ζ ϱ τ T₀ (D S) := fun h => h p Y T v D x ζ O₀ hv hc sm dx hd hi hζ ϱ τ T₀ _ ϱ1 ϱ2 ϱ3 mf m1 ld hT
  replace c3 := fun ω => au c3 _ _ (co ω) (wv ω)
  replace ss := fun ω => au ss _ _ (co ω) (wv ω)
  replace c6 := fun ω => au c6 _ _ (co ω) (wv ω) N
  replace c7 := fun ω => au c7 _ _ (co ω) (wv ω)
  replace ch := fun ω => au ch _ _ (co ω) (wv ω) N
  replace uq := fun ω : J => au uq S e w rfl ci _ ω.1 (co ω)
  replace c5 := fun ω : J => au c5 S e w rfl ci (W ω) ω.1 c₀ (s ω) H E n₀ A₀ C₀
  replace c8 := au c8 S e w rfl ci 2
  replace eg := au eg N H
  have ϱ4 : ∀ k, ϱ k ^ p ^ k = ϱ 0 := fun k => by
    induction k with
    | zero => simp
    | succ k i => rw [pow_succ', pow_mul, (ϱ3 k).1, i]
  have ϱ5 : ‖(p : Qb p)‖ ≤ ‖ϱ 0‖ := by rw [norm_prime_eq_rpow_neg_one₂, Real.rpow_neg_one]; exact ϱ2.trans (pow_le_of_le_one (norm_nonneg _) ϱ1 (pow_ne_zero _ hp.out.ne_zero))
  have pz : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have ϱ0 : ∀ k, ϱ k ≠ 0 := fun k z => pz (norm_le_zero_iff.1 (by rwa [← ϱ4 k, z, zero_pow (pow_ne_zero _ hp.out.ne_zero), norm_zero] at ϱ5))
  have c0 : c₀ ≠ 0 := fun z => hz.2.2.1.not_gt (by simp [z, hp.out.pos])
  have aE : LocalSubgroupMapCondition H.toSubgroup E := by
    obtain ⟨_, _, ⟨l, a, b, -⟩, -⟩ := hz.2.2.2
    exact ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp b).congr a), fun x m y n => by rw [← a ⟨x, m⟩, ← a ⟨y, n⟩, ← toAdd_mul, ← map_mul]; exact (a (⟨x, m⟩ * ⟨y, n⟩)).symm⟩
  have aw : ∀ k (Q : ℤ[X]), LocalSubgroupMapCondition (CyclicTowerLevel₂ τ k) (aeval (cj T₀) Q (w k)) := fun k => aeval_cj_mem_of_pow_mem _ (cj_pow_mem_additiveMapsOnSubgroup T₀ (ci.2.2.2.2.2.2 k).1)
  obtain ⟨F, F1, F2, F3⟩ : ∃ F : Fin 2 → Y.Q → ℤ_[p], (∀ r, F r = ((cj T₀ - 1) ^ r.1) (w 2)) ∧ (∀ r, LocalSubgroupMapCondition (CyclicTowerLevel₂ τ 2) (F r)) ∧ ∀ r, F r ∈ 𝓖 2 :=
    ⟨fun r => aeval (cj T₀) ((X - 1 : ℤ[X]) ^ r.1) (w 2), fun r => by simp, fun r => aw 2 _, fun r => aeval_cj_mem_of_pow_mem _ (wg 2) _⟩
  obtain ⟨A₂, hA⟩ : ∃ A, ∀ q : Y.Q, q ^ p ^ A ∈ H := by
    obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually (R := (· ∈ H)) H.mem_nhds_one
    exact (exists_pow_prime_pow_mem_open_normal P.toSubgroup P.isOpen).imp fun _ h q => hP _ (h q)
  obtain ⟨V, V1, V2⟩ := exists_cocycle_not_dvd_conj_sub mg H gc cτ
  obtain ⟨P, hP⟩ := exists_openNormalSubgroup_of_eventually (R := fun d => d ∈ H ∧ d ∈ V ∧ ∀ ι, (p : ℤ_[p]) ^ (A₂ + 2) ∣ F ι d)
    (Eventually.and H.mem_nhds_one (Eventually.and V1 (eventually_all.2 fun ι => eventually_prime_pow_dvd_of_localSubgroupMap (isOpen_levelSubgroup₅ cτ 2) (F2 ι) _)))
  have ik : ∀ b d, d ∈ LocalLevelSet T v τ b ↔ d ∈ CyclicTowerLevel₂ τ b := fun b d => and_iff_right (hi d)
  obtain ⟨k, k2, hk⟩ := exists_level_approx_mem_ker_inf_ker (t := 1) continuous_const cτ rfl hT P
  replace hk : ∀ d ∈ CyclicTowerLevel₂ τ k, ∃ d', τ d' = 1 ∧ d⁻¹ * d' ∈ P := fun d h => (hk d ⟨rfl, h⟩).imp fun _ h => h.2
  obtain ⟨n, n1, n2⟩ := ((eventually_all.2 fun ω => ss ω P).and (eventually_gt_atTop (p ^ (k + 1)))).exists
  obtain ⟨j, j1, j2⟩ : ∃ j, k + 3 ≤ j ∧ (n + 3) * p ^ 2 < p ^ j := ⟨k + 3 + (n + 3) * p ^ 2, by omega, lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.out.one_lt)⟩
  choose u hu using fun ω => uq ω j (by omega)
  choose ω' o1 o2 using fun ω => exists_rootOfUnity_pow_prime_pow_eq hz.1 (J2 ω) j
  choose c₈ c81 c82 using fun r : Fin 2 => c8 j r le_rfl (by omega) (by omega)
  have : Finite (Y.Q ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
  let I := {f : Y.Q ⧸ P.toSubgroup → ZMod p // (∀ a ∈ CyclicTowerLevel₂ τ k, (a ∈ P.toSubgroup → f a = 0) ∧ ∀ b ∈ CyclicTowerLevel₂ τ k, f (a * b : Y.Q) = f a + f b) ∧ ∃ a, τ a = 1 ∧ f a ≠ 0}
  let ε : I ⊕ Fin 2 → Y.Q → ℕ := Sum.elim (fun f d => (f.1 d).val) fun ι d => (F ι d).appr 1
  have εP : ∀ ι, ∀ d ∈ LocalLevelSet T v τ k, d ∈ P → p ∣ ε ι d := by
    rintro (f | ι) d a b
    · simp [ε, (f.2.1 d a.2).1 b]
    · exact dvd_appr_one_of_dvd ((dvd_pow_self _ (by omega)).trans ((hP d b).2.2 ι))
  have AS : ∀ ω ι, ∃ y g a c n', IsLocalArtinSchreierCovering T v ζ τ (W ω) j (u ω) (ε ι) y g a c ∧ ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j) ∧ ¬ p ∣ n' ∧ ‖a n' / c‖ = 1 ∧
      ∀ r, ι = .inr r → c = c₈ r ∧ ∀ i : ℕ, ‖(i + 1) * (a (i + 1) / c) - NegativePowerCoeff (ω' ω) (r + 1 + 1) i‖ < 1 := by
    rintro ω (f | r)
    · obtain ⟨a, a2, a3⟩ := f.2.2
      obtain ⟨y, g, a, n', b1, b2, b3⟩ := c7 ω P k j (u ω) (ε (.inl f)) j1 (hu ω).1 (fun a x => ⟨εP _ a x, fun b y => (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        simpa [ε] using (f.2.1 a x.2).2 b y.2)⟩) ⟨a, hi _, a2, fun h => a3 (by simpa [ε] using (ZMod.natCast_eq_zero_iff _ _).2 h)⟩
      exact ⟨y, g, a, _, n', b1, b3, b2, by rw [div_self (norm_pos_iff.1 (one_pos.trans b1.2.2.1)), norm_one], by simp⟩
    · obtain ⟨y, g, a, b1, b2⟩ := c82 r (W ω) (ω' ω) (s ω) (u ω) (by rw [o2]) (r2_n1 n0 (o1 ω)) (co ω) (hu ω)
      have b3 : ‖NegativePowerCoeff (ω' ω) (r + 2) 0‖ = 1 := by simp [NegativePowerCoeff, r2_n1 n0 (o1 ω)]
      refine ⟨y, g, a, c₈ r, 1, by simpa only [ε, Sum.elim_inr, F1] using b1, (c81 r).trans (Real.rpow_le_rpow_of_exponent_le p1.le (by gcongr; exact p1.le)), by simpa using hp.out.ne_one,
        (c2_eq (by simpa [b3] using b2 0)).trans b3, ?_⟩
      rintro _ ⟨⟩
      exact ⟨rfl, fun i => by rw [← mul_div_assoc]; exact b2 i⟩
  choose y g a c n' s1 s2 s3 s4 s5 using AS
  choose K₅ k1 δ δ0 k3 using fun ω => c5 ω j (u ω) rfl (co ω) (J2 ω) hz (hu ω)
  have := fun ω ι => (s1 ω ι).2.2.2.2.2.1
  have : ∀ c : Qb p, FiniteDimensional ℚ_[p] ℚ_[p]⟮c⟯ := fun c => adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  obtain ⟨K₁, k4, e₁, c4⟩ := cz ((Set.finite_range u).union (Set.finite_range (Function.uncurry y))).toFinset
    ((ℚ_[p]⟮ζ j - 1⟯ ⊔ (ℚ_[p]⟮ϱ j⟯ ⊔ ℚ_[p]⟮p * c₀ / ϱ 0⟯)) ⊔ ⨆ ω, K₅ ω ⊔ ⨆ ι, adjoin ℚ_[p] (Set.range (g ω ι) ∪ Set.range (a ω ι)) ⊔ ℚ_[p]⟮c ω ι⟯) inferInstance
  simp only [ge_iff_le, sup_le_iff, iSup_le_iff, adjoin_le_iff, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe] at k4
  obtain ⟨⟨k5, k6, k7⟩, k4⟩ := k4
  obtain ⟨_, _, _, _, ro, -⟩ := c4 0
  have e0 : e₁ ≠ 0 := fun h => ro.2.1.2.1 (by simp [h])
  obtain ⟨m₀, m2, m3⟩ : ∃ m₀ : ℕ, m₀ * (p ^ (j - 1) * (p - 1)) = e₁ ∧ HasValuationEq (ζ j - 1) (m₀ / e₁) := by
    obtain ⟨z, hz⟩ := (ro.2.2.2 _ k5).1 ((hζ j).1.sub_one_ne_zero (Nat.one_lt_pow (by omega) hp.out.one_lt))
    exact co_m (by omega) (hζ j).1 e0 hz
  have m0 : m₀ ≠ 0 := by rintro rfl; simp at m2; omega
  obtain ⟨r₀, m4⟩ := exists_nat_ve_div_of_ro ro k6 (ϱ0 j) ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero j hp.out.ne_zero)).1 (by rwa [← norm_pow, ϱ4]))
  obtain ⟨L, m5⟩ := exists_nat_ve_div_of_ro ro k7 (div_ne_zero (mul_ne_zero pz c0) (ϱ0 0)) (by rw [norm_div]; exact div_le_one_of_le₀ (r2_mul ϱ5 hz.2.1) (norm_nonneg _))
  have hM : ∀ ω ι, ∃ M : ℕ, M ≠ 0 ∧ M ≤ e₁ ∧ HasValuationEq (c ω ι) (-(M / e₁)) ∧ M * p ^ j < n * e₁ := fun ω ι => by
    obtain ⟨o, M, a1, a2, a3, a4, -⟩ := co_M ro ((k4 ω).2 ι).2 (s1 ω ι).2.2.1 (s2 ω ι) (by omega) n2
    exact ⟨_, mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) fun h : M = 0 => a1 (h ▸ dvd_zero _), a2, a3, a4⟩
  clear ro
  choose M M0 M1 M2 M3 using hM
  choose A' hA' using fun ω ι => cl p (fun m => a ω ι m / c ω ι) (ω' ω) (M ω ι) (n' ω ι) (fun m => by
    rw [norm_div]; exact div_le_one_of_le₀ ((s1 ω ι).2.2.2.1 m).1 (norm_nonneg _)) (s4 ω ι) (s3 ω ι) (M0 ω ι)
  obtain ⟨A₁, A1⟩ := Finite.exists_le (Function.uncurry A')
  obtain ⟨i₀, i0⟩ : ∃ i, n + 7 + A₁ + 2 * r₀ < p ^ i := ⟨_, Nat.lt_pow_self hp.out.one_lt⟩
  obtain ⟨A, A2, A3⟩ : ∃ A, A + 2 * r₀ = m₀ * ((p - 1) * 1 * p ^ i₀) ∧ A₁ < A := by
    have : p ^ i₀ ≤ m₀ * ((p - 1) * 1 * p ^ i₀) := (Nat.le_mul_of_pos_left _ (by have := hp.out.one_lt; omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨m₀ * ((p - 1) * 1 * p ^ i₀) - 2 * r₀, by omega, by omega⟩
  obtain ⟨i, i1, i2⟩ := ((eventually_all.2 fun ω => eventually_all.2 fun ι => hA' ω ι A ((A1 (ω, ι)).trans_lt A3).ne' (by omega)).and (eventually_ge_atTop (2 * e₁ + 2 * A))).exists
  replace i2 := i2.trans_lt (Nat.lt_pow_self hp.out.one_lt)
  clear hA'
  choose k' cl using i1
  obtain ⟨X₁, X1⟩ := Finite.exists_le (Function.uncurry k')
  obtain ⟨ω₀, δ1⟩ := Finite.exists_min δ
  obtain ⟨h, J₀, N₀, h1, h2, h3, h4, h5, h6⟩ := exists_parameters_forall_bq (p := p) (A := A) j L A₀ C₀ (X₁ + 8 * p ^ i + 1) i m0 e0 (δ0 ω₀)
  obtain ⟨Q, hQ⟩ := exists_eq_mul_left_of_dvd ((sub_one_dvd_pow_sub_one (X : ℤ[X]) (p ^ i₀)).pow (show (p - 1) * 1 ≠ 0 by have := hp.out.one_lt; omega))
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4, b5⟩ := ((h6.and V2).and ((eventually_all.2 n1).and (eventually_all.2 fun ω => k3 ω K₁ (k4 ω).1 i₀ 1 h J₀ n _ Q one_ne_zero (by omega) j2 h2 (by omega) hQ.symm
    (by rw [← div_div_eq_mul_div]; exact ve_sub_one_pow_div (by omega) h1 (hζ h).1 m2 e0 h4 m5) (by positivity) (h5.trans (δ1 ω))))).exists
  clear k3 h6
  obtain ⟨q, hq⟩ : ∃ q, q = b + A₀ - C₀ := ⟨_, rfl⟩
  have d0 := Nat.div_mul_cancel (Nat.gcd_dvd_right (N₀ * p ^ (b - h) + A) (p ^ q - 1))
  obtain ⟨d2, d3, d4, d5, d6, d7⟩ := b2 _ _ _ q (by omega) rfl rfl d0
  obtain ⟨K, ϖ, Z, ρ, ro, zp, hZ⟩ := c4 (b - j)
  simp only [Set.Finite.mem_toFinset, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall, Function.uncurry_apply_pair] at hZ
  obtain ⟨z1, z2, ⟨z3, z4⟩, z5, z6⟩ := hZ
  replace z5 := fun σ (ω : J) => z5 σ (W ω) ⟨_, J2 ω, rfl⟩
  obtain ⟨β₁, β1, β2⟩ := (ro.2.2.2 _ k5).2
  obtain ⟨ϱ₁, β3, β4⟩ := (ro.2.2.2 _ k6).2
  have β5 := ve_pow_div_div_sq h1 (by omega) e0 h4 A2 m5 (norm_pow_sub_le_inv_and_valuation_pow 0 m3 β2).2 (norm_pow_sub_le_inv_and_valuation_pow 0 m4 β4).2
  have β6 := div_mem (div_mem (pow_mem β1 (J₀ * p ^ (b - h) + (p - 1) * 1 * p ^ i₀)) (ro.1 k7)) (pow_mem β3 2)
  rw [div_div_eq_mul_div, div_div] at β5 β6
  have ba := ro.2.1
  have β7 := exists_vg_div_pow_mul_sub_one_of_ba (k := N₀ * p ^ (b - h - i)) (i := i) (A := A) ba β6 (by rwa [mul_assoc N₀, ← pow_add, Nat.sub_add_cancel (by omega)])
  choose ω₁ o3 o4 using fun ω => exists_rootOfUnity_pow_prime_pow_eq hz.1 (o1 ω) (b - j)
  have o5 := fun ω => padicElementCondition_of_pow_eq_one hz.1 (o3 ω)
  have o6 := fun ω => r2_n1 n0 (o3 ω)
  have o7 : ∀ ω, ω₁ ω ≠ 0 := fun ω z => by simpa [z] using o6 ω
  have jb : j ≤ b := by omega
  have o8 : ∀ ω, ω₁ ω ^ p ^ b = ω := fun ω => by rw [← Nat.sub_add_cancel jb, pow_add, pow_mul, o4, o2]
  have G1 := add_mem (mg b.zero_le E0) (nsmul_mem (aeval_cj_mem_of_pow_mem _ (wg b) ((X ^ p ^ (b - h) - 1) ^ J₀ * Q)) (p ^ (b - 1)))
  obtain ⟨l, lc, l1⟩ := exists_continuous_hom_of_additiveOn (add_mem (s := additiveMapsOnSubgroup (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b)) (ad_mono_subgroup inf_le_left aE) (nsmul_mem (ad_mono_subgroup inf_le_right (aw b ((X ^ p ^ (b - h) - 1) ^ J₀ * Q))) (p ^ (b - 1))))
  refine ⟨b, _, G1, l, l1, ?_⟩
  choose Ψ t₅ q1 q2 q3 q6 using fun ω => b5 ω K e₁ ϖ β₁ ϱ₁ (ω₁ ω) _ _ l ro (norm_pow_sub_le_inv_and_valuation_pow 0 m3 β2).1 (norm_pow_sub_le_inv_and_valuation_pow 0 m4 β4).1 (o5 ω) (o8 ω) rfl β5 fun d => by
    rw [l1, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
  have eE : (e₁ * p ^ (b - j) : ℝ) = (e₁ * p ^ (b - j) : ℕ) := by push_cast; rfl
  rw [← hq] at q3 q6
  rw [eE] at q3
  clear G1 l1 b5 b2
  generalize β₁ ^ (J₀ * p ^ (b - h) + (p - 1) * 1 * p ^ i₀) * ϱ 0 / (p * c₀ * ϱ₁ ^ 2) = β at β5 β6 β7 q6
  generalize (p ^ q - 1) / (N₀ * p ^ (b - h) + A).gcd (p ^ q - 1) = d at d0 d4 d7
  generalize N₀ * p ^ (b - h) + A = μ at d0 d2 d3 d5 d6 d7 β5 q3 q6
  generalize e₁ * p ^ (b - j) = E' at d2 d5 d6 d7 β5 β7 ba q3 q6 eE
  choose U hU using fun ω => ((c3 ω).2 b (by omega)).1
  choose r hr using fun ω => b4 ω _ N (hU ω)
  have γ0 : (0 : ℝ) < 1 / E' := by have := Nat.pos_of_ne_zero ba.2.1; positivity
  have mq : ∀ ω, HasInverseSquareLead K ϖ β (ω₁ ω) (Ψ ω) A i (μ / E' / p ^ q) (1 / E') := fun ω => ⟨o5 ω, o7 ω, ⟨_, q1 ω, q2 ω, fun m => (q3 ω m).2.2⟩, β7⟩
  have ps := fun ω => norm_coeff_zero_one_eq_one_of_mq ba.1 (mq ω) ((le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.le_add_left 1 _)).trans d6) γ0
  obtain ⟨R, mo⟩ : ∃ R : J → Set (Qb p), ∀ ω, IsModelPolynomialWithSmallRoots K E' q μ d β X (Ψ ω) (R ω) := ⟨_, fun ω => ⟨by omega, fun o => ⟨by rw [coeff_X]; split_ifs <;> simp,
    (q3 ω o).1, by rw [coeff_X]; split_ifs <;> simp, (q3 ω o).2.1⟩, by simp, by simp, (ps ω).1, (ps ω).2, β6, β5, d2, d3, d0, d4, rfl⟩⟩
  let O : OpenSubgroup Y.Q := ⟨H.toSubgroup ⊓ CyclicTowerLevel₂ τ b, H.isOpen.inter (isOpen_levelSubgroup₅ cτ b)⟩
  replace c6 := fun ω => c6 ω P.toOpenSubgroup O l j b q n μ d E' (u ω) (U ω) (r ω) K ϖ β c₀ _ _ _ lc (fun d h => ⟨(hP d h.1).1, h.2⟩) jb c0
    (hu ω).1 (hU ω) (hr ω) ba (mo ω) (d5.trans_le (by exact_mod_cast (by omega : 1 ≤ n))) j2 (q6 ω) rfl
  replace r1 := fun ω => r1 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω)
  replace r2 := fun ω => r2 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω)
  replace x1 := fun ω ω' => x1 p K E' ϖ _ q μ d _ _ _ _ ba zp (mo ω) _ _ _ (mo ω')
  have kb : ∀ d ∈ LocalLevelSet T v τ b, d ∈ LocalLevelSet T v τ k := fun d h => ⟨h.1, ok_antitone (by omega) h.2⟩
  have p2 : 1 < p ^ q := Nat.one_lt_pow (by omega) hp.out.one_lt
  have two : ∀ w w₀, ∃ w₁ ∈ R w, w₁ ≠ w₀ := fun w => Set.exists_ne_of_one_lt_ncard ((r1 w).1 ▸ p2)
  have nk : ∀ w z w₀, PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ → ∀ κ ∈ LocalLevelSet T v τ b, PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) (z ∘ T.af κ) w₀ := fun w z w₀ h κ hκ =>
    nr_of_pc_of_apply_eq h (((((c3 w).1 z h.1.1).2 h.1) κ).2 hκ.1) (congrArg z (fixed_of_mem_level_of_root_of_unity (hζ j).1.1 (ϱ0 j) (hu w).1 jb hκ))
  have CH' : ∀ w ι (M : ℕ), HasValuationEq (c w ι) (-(M / e₁)) → M * p ^ j < n * e₁ → ∃ (A : (Qb p)[X]) (t : ℕ → Qb p), (∀ m, A.coeff m ∈ K ∧ PadicElementCondition (t m) ∧ ValuationAtLeast₂ (ϖ ^ M * A.coeff m - t m) (1 / E') ∧
      (m * (μ / E' / p ^ q : ℝ) ≤ 1 → ‖t m ^ p ^ (b - j) - ϖ ^ (M * p ^ (b - j)) * c w ι * (a w ι m / c w ι)‖ < 1)) ∧ (∀ m, ‖ϖ ^ M * A.coeff m‖ ≤ 1) ∧
      ∀ (σ : Z) z w₀ κ, w₀ ∈ R w → ρ σ w₀ = w₀ → PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ → PointRelationCondition T v τ (W w) (r w) b σ z κ → characterValueIs (ρ σ) (A.eval w₀) (ε ι κ) := fun w ι M x y => by
    obtain ⟨A, t, a1, a2⟩ := ch w P.toSubgroup j b n e₁ _ _ _ _ K₁ K ϖ _ _ _ _ _ _ jb (hu w).1 (hU w) (hr w) ro (s1 w ι) (fun d h => εP ι d (kb d h))
      (fun i => ⟨((k4 w).2 ι).1.1 i, ((k4 w).2 ι).1.2 i⟩) x y j2 (div_pos (c2_num ba (mo w)).1 (pow_pos (one_pos.trans p1) q))
    rw [eE] at a1
    exact ⟨A, t, fun m => by rw [mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.1 (one_pos.trans (s1 w ι).2.2.1))]; exact a1 m,
      fun m => by simpa using r2_add ((a1 m).2.2.1.trans (c2_r1.2 γ0).le) (c2_t1 (a1 m).2.1), fun σ z w₀ κ x₁ x₂ x₃ x₄ Y' =>
      a2 σ (z1 σ) (ρ σ) z w₀ κ Y' (z6 σ) (z3 σ w) (z4 σ w ι) ((r1 w).2.1 w₀ x₁).1.le x₃ x₂ x₄⟩
  have sep : ∀ w ι, ∀ w₀ ∈ R w, ∀ w₁ ∈ R w, w₁ ≠ w₀ → ∃ σ : Z, (∀ y ∈ R w, ρ σ y = y) ∧ ∀ z z' κ κ', PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z w₀ →
      PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b) z' w₁ → PointRelationCondition T v τ (W w) (r w) b σ z κ → PointRelationCondition T v τ (W w) (r w) b σ z' κ' → ¬ (p : ℤ) ∣ ε ι κ' - ε ι κ := fun w ι w₀ x₀ w₁ x₁ x₂ => by
    obtain ⟨A, t, ap, a6, a7⟩ := CH' w ι _ (M2 w ι) (M3 w ι)
    have bq := d7 (k' w ι) ((X1 (w, ι)).trans (by omega)) _ (M1 w ι) (M0 w ι)
    obtain ⟨_, ⟨σ, rfl⟩, a8, a9⟩ := exists_fixing_coX_not_dvd_sub ba (mo w) bq a6 x₀ x₁ (cl w ι K E' ϖ _ q μ d β _ _ (b - j) _ _ _ A t _ ba zp (mo w) rfl (mq w) bq (o4 w) (norm_pow_mul_eq_one_of_ro_of_ve ro (M2 w ι)) ap w₀ x₀ w₁ x₁ x₂)
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ => a9 _ _ (a7 σ z _ κ x₀ (a8 _ x₀) y₀ y₂) (a7 σ z' _ κ' x₁ (a8 _ x₁) y₁ y₃)⟩
  refine eg P b A₂ (p ^ q) J l W s U _ r Z ((MulAction.toPermHom _ (Qb p)).comp ρ) R
    (fun w => PointNearnessCondition T v (W w) (b - j) (u w) ((n + 1) / p ^ b)) (Set.range F) (𝓖 b) B (Set.range_subset_iff.2 fun ι => mg (by omega : 2 ≤ b) (F3 ι)) (fun ω => (hW _ (J2 ω)).1) lc (fun d h => (hP d h).1)
    (fun q => ⟨1, one_mem _, hi _⟩) (fun d h => (hk d (kb d h).2).imp fun d' h => ⟨hi _, h⟩) hA ?_ (fun w w' => ?_) p2
    (Set.forall_mem_range.2 fun ι => ⟨ad_mono_subgroup (ok_antitone (by omega)) (F2 ι), fun d h _ => (hP d h).2.2 ι⟩) ?_
    (fun γ _ x y => ?_) fun w => ⟨co w, wv w, hU w, hr w, (r1 w).1, fun σ => ⟨z1 σ, z2 σ, z5 σ w, fun w' h w₀ x => ?_⟩, fun w₀ x₀ => ⟨((c6 w).2 w₀ x₀).1, fun w₁ => ⟨fun x₁ => ?_, ?_⟩,
      fun z hz => ⟨hz.1, fun w₁ x₁ z' hz' => ⟨fun h => (((c6 w).2 w₀ x₀).2 z hz).2.1 z' (h ▸ hz'), ?_⟩, nk w z w₀ hz, fun σ z' x y => nr_of_mv_of_fixed hz x y (hu w).1.2.2.1 (z3 σ w) (z6 σ w₀),
        (((c6 w).2 w₀ x₀).2 z hz).2.2⟩, fun ε' x y w₁ x₁ x₂ => ?_, fun w' ne y₀ x₁ hst => ?_⟩⟩
  · have h : Y.nn (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) * p ^ C₀ = n₀ * p ^ A₀ * (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b).index := hn O fun d h => h.1
    rw [hJ, show p ^ b = p ^ C₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, show p ^ q = p ^ A₀ * p ^ (b - C₀) by rw [← pow_add]; congr 1; omega, ← mul_assoc, h]
    ring
  · obtain ⟨w₀, x₀, -⟩ := two w 0
    obtain ⟨z, a1⟩ := ((c6 w).2 w₀ x₀).1
    obtain ⟨z, -, a1, a2, -⟩ := (((c6 w).2 w₀ x₀).2 z a1).2.2
    obtain ⟨Φ, f1, f2, g, f3⟩ := (hW _ (J2 w)).2.2 _ (J2 w')
    obtain ⟨⟨z', f4, f5⟩, f6⟩ := (eq p Y T v D x ζ O hv hc sm dx hd hi hζ N (W w) (s w) g Φ f1 (co w) f3).2 (W w') (s w') z (co w') f2 a1.1.1
    have f7 := (f6 z' f5 f4.1).2.1 l lc a2
    obtain ⟨o, f8⟩ := ((c3 w').1 z' f4).1
    obtain ⟨w₁, x₁, f9⟩ := (c6 w').1 z' (by
      convert (((c3 w').1 _ f8.1).2 f8 o⁻¹).2 (hi _) using 1
      exact funext fun a => congrArg z' (by rw [map_inv]; exact ((T.af o).apply_symm_apply a).symm)) f7
    exact ⟨Φ, f1, f2, z, z', w₀, x₀, w₁, x₁, 1, one_mem _, a1, f9, a2, f7, by rw [map_one]; exact f5⟩
  · obtain ⟨w₀, x₀, -⟩ := two w₉ 0
    obtain ⟨w₁, x₁, x₂⟩ := two w₉ w₀
    obtain ⟨σ, a5, a6⟩ := sep w₉ (.inr 0) w₀ x₀ w₁ x₁ x₂
    have kp : ∀ w₀ ∈ R w₉, ∃ z κ, PointNearnessCondition T v (W w₉) (b - j) (u w₉) ((n + 1) / p ^ b) z w₀ ∧ PointRelationCondition T v τ (W w₉) (r w₉) b σ z κ := fun w₀ x₀ => by
      obtain ⟨z, hz⟩ := ((c6 w₉).2 w₀ x₀).1
      obtain ⟨z', x, y⟩ := (z5 σ w₉).2 z hz.1
      obtain ⟨κ, x', y'⟩ := (((c6 w₉).2 w₀ x₀).2 z hz).2.1 z' (nr_of_mv_of_fixed hz x y (hu w₉).1.2.2.1 (z3 σ w₉) (by rw [z6, a5 _ x₀]))
      exact ⟨z, κ, hz, x', z', x, y, y'⟩
    obtain ⟨z, κ, y₀, y₁⟩ := kp w₀ x₀
    obtain ⟨z', κ', y₂, y₃⟩ := kp w₁ x₁
    by_contra! h
    exact a6 z z' κ κ' y₀ y₂ y₁ y₃ (dvd_sub (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₃.1))) (Int.natCast_dvd_natCast.2 (dvd_appr_one_of_dvd (h _ ⟨_, rfl⟩ _ y₁.1))))
  · obtain ⟨G, k', o, a1, a2, a3, a4, a5, a6⟩ := b3 γ x y
    exact ⟨G, a1, k', o, ⟨hi _, mem_ok_of_map_eq_one a2⟩, a3, a4, a5, fun d h _ => a6 d (hP d h).2.1⟩
  · exact (congrArg (· w₀) (map_pow ρ σ p)).trans ((x1 w w').1 (ρ σ) h w₀ x)
  · obtain ⟨_, ⟨σ, rfl⟩, h⟩ := (r2 w w₀ x₀).1 w₁ x₁
    exact ⟨σ, h⟩
  · rintro ⟨σ, rfl⟩
    exact c2_orb (mo w) (ρ σ) x₀
  · rintro ⟨κ, a1, a2⟩
    obtain ⟨z₁, a3, a4, a5, -⟩ := (((c6 w).2 w₀ x₀).2 _ (nk w z w₀ hz κ a1)).2.2
    obtain ⟨z₂, -, a6, -, a7⟩ := (((c6 w).2 w₁ x₁).2 _ hz').2.2
    obtain ⟨d, a8, a9⟩ := ((((c3 w).2 b (by omega)).2 _ (hU w)).2.2.2.2.1 z₁ z₂ a4.1 a6.1).2 (a7 z₁ (((hr w z' hz'.1).2.2.2.2 _ a2).2.2.1 _ a3) a5)
    exact (((c6 w).2 w₀ x₀).2 z₂ (nr_of_pc_of_apply_eq (nk w z₁ w₀ a4 d a8) a6.1 (a9 _ (hu w).1.2.2.1))).1 w₁ x₁ a6
  · simp only [ik] at x y
    obtain ⟨f, a1, a2⟩ := exists_additive_extension_quotient_zmod (I := CyclicTowerLevel₂ τ b) (P := P.toSubgroup) (J := CyclicTowerLevel₂ τ k) (fun d h => (hk d h).imp fun d' h => ⟨mem_ok_of_map_eq_one h.1, h.2⟩) ε' x
    obtain ⟨d, a3, a4⟩ := y
    obtain ⟨d', a6, a7⟩ := hk d (ok_antitone (by omega) a3)
    obtain ⟨σ, a8, a9⟩ := sep w (.inl ⟨f, a2, d', a6, by rwa [← QuotientGroup.eq.2 a7, a1 d a3]⟩) w₀ x₀ w₁ x₁ x₂
    exact ⟨σ, a8, fun z z' κ κ' y₀ y₁ y₂ y₃ h => a9 z z' κ κ' y₀ y₁ y₂ y₃ (by
      show (p : ℤ) ∣ ((f κ').val : ℕ) - ((f κ).val : ℕ)
      rw [a1 _ y₂.1.2, a1 _ y₃.1.2, h, sub_self]
      exact dvd_zero _)⟩
  obtain ⟨w₁, x₂, x₃⟩ := two w w₀
  obtain ⟨_, ⟨σ₀, rfl⟩, rfl⟩ := (r2 w w₀ x₀).1 w₁ x₂
  have x₄ := c2_orb (mo w') (ρ σ₀) x₁
  have x₅ : ρ σ₀ y₀ ≠ y₀ := mt (hst σ₀).2 x₃
  have v2 := ((r1 w).2.1 w₀ x₀).2.2 _ x₂ x₃
  have v3 := (((r1 w').2.1 y₀ x₁).2.2 _ x₄ x₅).trans v2.symm
  by_contra h
  refine ne (Subtype.ext ((o8 w').symm.trans ((congrArg (· ^ p ^ b) (CurveTowers.A.P.eq_of_pow_eq_one_of_norm_sub_lt_one hz.1 (o3 w) (o3 w') (norm_sub_lt_one_of_div_pow_norm_ne (o6 w) (o6 w') (sub_ne_zero.2 x₃) v3 fun κ ve => h ?_)).symm).trans (o8 w))))
  obtain ⟨a1, a2⟩ := s5 w _ κ rfl
  obtain ⟨a3, a4⟩ := s5 w' _ κ rfl
  have a0 := a3.trans a1.symm
  obtain ⟨A₃, t, ap, a5, a6⟩ := CH' w (.inr κ) _ (M2 w _) (M3 w _)
  obtain ⟨A₄, t', ap', a7, a8⟩ := CH' w' (.inr κ) _ (a0 ▸ M2 w _) (M3 w _)
  have un := norm_pow_mul_eq_one_of_ro_of_ve ro (M2 w (.inr κ))
  obtain ⟨t₀, t1, -, -, t2⟩ := exists_teichmuller_norm_sub_pow_lt_one un.le (b - j)
  have bq := d7 (8 * p ^ i) (by omega) _ (M1 w (.inr κ)) (M0 w _)
  rw [← o4] at a2 a4
  obtain ⟨_, ⟨σ, rfl⟩, g6, g7⟩ := not_dvd_exponent_difference ba (mo w) (mo w') bq a5 a7 x₀ x₂ x₁ x₄ (c2 p K E' ϖ _ q μ d β _ _ _ ba zp (mo w) A i _ (κ + 1) _ _ _ t₀ A₃ _ _ A₄ rfl (mo w') (mq w) (mq w') bq
    (fun o => by
      have := Nat.le_of_dvd (by have := M0 w (.inr κ); omega) o
      have := M1 w (.inr κ)
      have := Nat.mul_le_mul_right A (show κ.1 + 1 ≤ 2 by omega)
      omega) t1 (fun z => by rw [z, zero_pow (pow_ne_zero _ hp.out.ne_zero), sub_zero, un] at t2; exact t2.false)
    (aq_of_coeff_congruences ba (o5 w) (o7 w) t1 un t2 ap a2) (aq_of_coeff_congruences ba (o5 w') (o7 w') t1 (a0 ▸ un) (a0 ▸ t2) ap' a4) w₀ x₀ _ x₂ y₀ x₁ _ x₄
    ((x1 w w').2 _ x₀ _ x₁ (by rintro _ ⟨σ, rfl⟩; exact hst σ)) x₃ x₅ (ve.trans v2))
  exact ⟨_, ⟨κ, rfl⟩, σ₀, σ, g6, fun z κ hz dv => g7 _ _ _ _ (a6 σ _ _ _ x₂ (g6 _ (.inl x₂)) (hz 0).1 (hz 0).2) (a6 σ _ _ _ x₀ (g6 _ (.inl x₀)) (hz 1).1 (hz 1).2)
    (a8 σ _ _ _ x₄ (g6 _ (.inr x₄)) (hz 2).1 (hz 2).2) (a8 σ _ _ _ x₁ (g6 _ (.inr x₁)) (hz 3).1 (hz 3).2) (co_ap dv)⟩
end ProPGrothendieck.CurveTowers.T.L
