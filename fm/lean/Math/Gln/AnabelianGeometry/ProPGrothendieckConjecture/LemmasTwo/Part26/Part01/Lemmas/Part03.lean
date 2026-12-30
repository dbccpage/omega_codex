import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Lemmas.Part13
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition RotatesByRootOfOrder IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP E0)
open ProPGrothendieck.MotivicMarkedExtensions.T1.G (HasOrderPrimeToP StabilisesSubgroupJointly IsTameStep IsInjectiveModPOn IsInertiaFrame)
open ProPGrothendieck.MotivicMarkedExtensions.T1.H (NormalizedValueCondition LiesOverDiscBoundary comapRingAut)
open AbsoluteGrothendieck.L0 (Qb)
open Topology
theorem lemmas_lemma1 (sm : H.InertiaFieldSmooth) (pp : T1.G.PP) (tg : InertiaProPTameLayersGood) (th : TameGeneratorStatement) (d1 : D.D1) (td : D.DiscUnderAllSteps) (ly : GoodReductionTowerFrames.LayerLevelsStatement) (tl : GoodReductionTowerFrames.LayersOverTameLayer) (rl : GoodReductionTowerFrames.RestrictionOfForms) (ff : GoodReductionTowerFrames.NormsInFreeQuotient) (gf : GoodReductionTowerFrames.FramesStatement) (mb : GoodReductionTowerFrames.MB') (r3 : GoodReductionTowerFrames.R3) (n9 : GoodReductionTowerFrames.N9) (p1 : P1) (tu : SizesAndRootsOfUnity) (kf : LargerConstantFields)
    (nh : SeedsAsFunctions) (u2 : U2) (av : AV) (si : NumericalInequalityStatement) (se : KilledTowerForSystem) (fr : FrameStatement) (e1 : E1') (sc : SectionsWithoutCommonZero) : ME' := by
  intro p hp X ζ hζ k _ ρ K N₁ N Λ M u₀ rc hu pM kk md le la vl
  classical
  obtain ⟨N₀, W, s, n₀, 𝓃, τ, m, g, t, m₁, γ₀, γ1, fq, kd, on, sA, pt, un, wA, ds, cw, gt, dg, pn, mL, wm, tw, V, pV, dV, ev⟩ := e1 p X ζ hζ k ρ K N₁ N Λ _ rfl rc kk md le la vl
  let T : OpenNormalSubgroup X.P := ⟨⊤, Subgroup.normal_top⟩
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hζ 1).1
  have pT : ¬ p ∣ T.toSubgroup.index := by rw [show T.toSubgroup = ⊤ from rfl, Subgroup.index_top]; exact hp.out.not_dvd_one
  have p2 : 2 < p := hp.out.two_le.lt_of_ne' X.odd
  have g2 := Z.two_le_genus₂ (X := X)
  obtain ⟨G, hM⟩ : ∃ G, G = 2 * X.g - 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = V.toSubgroup.index := ⟨_, rfl⟩
  rw [← hM] at ev
  have nd := @Nat.Prime.not_dvd_mul p
  have M2 : 1 < M := Nat.le_of_dvd (Nat.pos_of_ne_zero fun e => pM (e ▸ dvd_zero p)) ((((Nat.coprime_primes Nat.prime_two hp.out).2 p2.ne).pow_right u₀).dvd_of_dvd_mul_right (hu ▸ ⟨X.g - 1, by omega⟩))
  have pν : ¬ p ∣ ν := hν ▸ pV
  have n0 : ∀ {n}, ¬ p ∣ n → n ≠ 0 := fun o e => o (e ▸ dvd_zero p)
  have P0 : (0 : ℝ) < p := one_pos.trans one_lt_prime_cast_real₆
  have lt := fun i => (gt i).1.1
  let Lo : _ → ℕ → OpenSubgroup X.P := fun i j => ⟨LevelSubgroupAt (τ i) j, H.isOpen_level₃ (lt i).1 j⟩
  obtain ⟨U₀, u0⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₄ ((eventually_nhds_one_mem_of_isOpen (ly p X ⊤ p _ hp.out.ne_zero rfl).1).and (eventually_all.2 fun i => (eventually_all_finset (M * ν).primeFactors).2 fun q o => eventually_nhds_one_mem_of_isOpen (ly p X (Lo i 1) q _ (Nat.pos_of_mem_primeFactors o).ne' rfl).1))
  obtain ⟨N', nn, md', hB, kf⟩ := kf p X N {s, algebraMap _ _ (ζ 1)} U₀ md (by simpa using un.1)
  have zN := hB _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨θ, c, hθ⟩ := th p X N' md'
  replace kf := fun d => u0 _ (kf θ c hθ d)
  have pq := (pp p X N' θ c md' hθ.1).1
  have fc : ∀ f : X.P →* Multiplicative (ZMod p), Continuous f → ∀ d, f (c d) = f d := fun f o d => by
    obtain ⟨y, a, b⟩ := (kf d).1
    have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 a (f.comp (Subgroup.subtype _))) ((IsLocallyConstant.iff_continuous _).2 (o.comp continuous_subtype_val))
    rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, b, map_mul, map_inv, mul_inv_eq_one] at this
  have ck : ∀ {c : MulAut X.P} {H : Subgroup X.P}, (∀ d, c d * d⁻¹ ∈ H) → ∀ d ∈ H, c d ∈ H := fun o d i => by simpa using mul_mem (o d) i
  have c1 := p1 p X c pq fc
  have k0 : ProPQuotientKernel p ⊤ ≤ N₀ := proPKernel_le_of_top_le_subgroupOf fq.2.2.1
  have cτ : ∀ i d, τ i (c d) = τ i d := fun i d => by
    have := (gt i).1.2.2.2.2.2.1 (k0 (c1 d))
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  obtain ⟨t1, t2, t3, e, pe, pe', t4⟩ := tu p X ζ hζ N' θ c md' hθ zN
  have t5 : ∀ (b : Qb p) n (t : ℝ) (u : ℤ) (i : ℕ), ¬ p ∣ n → IsCoprime u n → ‖b‖ = (p : ℝ) ^ (-t) → t * (n * e * p ^ i) = u → RotatesByRootOfOrder X θ b n := fun b n t u i a1 a2 a3 a4 =>
    (t4 b n (norm_pos_iff.1 (a3 ▸ by positivity)) a1).2 ⟨i, -u, a2.neg_left, by rw [a3, prime_rpow_pow_eq_rpow_mul, ← Real.rpow_intCast]; push_cast; rw [neg_mul, a4]⟩
  obtain ⟨n, pn', Mn, qn, x, s1, s2⟩ := si p M ν e hp.out p2 (nd hp.out (nd hp.out pM pν) pe) pe'
  let l : Fin (n₀ + 1) → ℕ := fun i => Nat.nth Nat.Prime (2 * p * n + i)
  have lp : ∀ i, (l i).Prime := fun i => Nat.prime_nth_prime _
  have ln : ∀ i, ¬ l i ∣ 2 * p * n := fun i o => (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (by omega) (n0 pn'))) o).not_gt (lt_of_lt_of_le (by omega) (Nat.add_two_le_nth_prime _))
  choose k O S z Nn sy using fun i => se p X ζ hζ N' θ c md' hθ zN (τ i) (m i) (l i) n (lt i) (lp i) (ln i) pn' (M2.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (n0 pn')) Mn)) (cτ i) fun q a b d =>
    (kf d).2 i q (Nat.mem_primeFactors.2 ⟨a, qn q a b, n0 (nd hp.out pM pν)⟩)
  choose γs γ2 as ka φ lm h hn tl' rg cl using fun i => nh p X ζ hζ N' θ c md' hθ zN (τ i) (m i) (z i) n (k i) (O i ⊓ Lo i (k i)) (S i) (Nn i) (lt i) pn' (cτ i) (sy i).2.2.2.2.2.2.2.1 (sy i).2.2.2.2.2.2.2.2
  obtain ⟨i₁, hi⟩ := Finite.exists_max γs
  obtain ⟨γ, γ3, γ4, γ5, γ6⟩ : ∃ γ < (1 : ℝ), 0 < γ ∧ γ₀ ≤ γ ∧ ∀ i, γs i ≤ γ := ⟨max (1 / 2) (max γ₀ (γs i₁)), max_lt (by norm_num) (max_lt γ1 (γ2 _)), by positivity, by simp, fun i => (hi i).trans (by simp)⟩
  obtain ⟨a₀, a0⟩ := Finite.exists_le as
  obtain ⟨δ, δ1, u2⟩ := u2 p
  obtain ⟨η, η0, η1⟩ := exists_pos_forall_lt_prime_rpow_neg (p := p) δ1
  have η2 : 0 < min η (1 / (8 * p)) := by positivity
  obtain ⟨B, B1, B2, sc⟩ := ((Nat.frequently_modEq (Nat.sub_ne_zero_of_lt hp.out.one_lt) 1).and_eventually ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (-x : ℝ)).and
    (sc p X ζ hζ _ N₀ τ m h g φ (fun i => O i ⊓ Lo i (k i)) lm γ a₀ x V γ3 pV cw fun i => ⟨layerField_gt (gt i).1 γ5, normsHaveLeadingTerm_mono (hn i) (γ6 i) (a0 i), rg i, by
      obtain ⟨-, -, _, _, _, -, -, f⟩ := hn i
      obtain ⟨j, u, a, b⟩ := (t4 _ n (norm_pos_iff.1 ((X.v.nonneg _).trans_lt (f _ le_rfl).2.2)) pn').1 (tl' i)
      obtain ⟨f, y, o⟩ := s1 (-u) j a.neg_left
      refine ⟨f, y, ?_⟩
      rw [eq_rpow_div_of_pow_eq_rpow (norm_nonneg _) (mul_ne_zero (n0 (nd hp.out pn' pe)) (NeZero.ne _)) (b.trans (Real.rpow_intCast _ _).symm), prime_rpow_pow_eq_rpow_mul]
      have := congrArg (Rat.cast : ℚ → ℝ) o
      push_cast at this ⊢
      rw [← this]; congr 1; ring⟩))).exists
  have x0 : (0 : ℝ) ≤ x + p * B / (p - 1) := by
    have : (B : ℝ) ≤ p * B / (p - 1) := by rw [le_div_iff₀ (sub_pos.2 one_lt_prime_cast_real₆)]; nlinarith [Nat.cast_nonneg (α := ℝ) B]
    linarith
  obtain ⟨a, sc, aa, a2⟩ := (sc.and ((eventually_ge_atTop a₀).and (eventually_div_prime_pow_lt (p := p) (x + p * B / (p - 1)) η2))).exists
  obtain ⟨κ, hκ⟩ := exists_norm_eq_prime_rpow_neg_rat (p := p) ((x + p * B / (p - 1)) / p ^ a)
  push_cast at hκ
  obtain ⟨S₀, σ1, σ2, sc⟩ := sc κ (by rw [hκ, prime_rpow_pow_eq_rpow_mul]; push_cast; rw [neg_mul, div_mul_cancel₀ _ (by positivity)])
  obtain ⟨j, n9, χ, y, χ1, χ2, χ3, χ4⟩ := ((n9 p X _ V z1 pV a S₀ σ1 σ2).and ((tendsto_atTop_mono (f := id) (g := fun j => a + j + 1) (fun j => by simp only [id]; omega) tendsto_id).eventually ev)).exists
  obtain ⟨r, σ, b, b1, b2⟩ := n9 y χ3
  obtain ⟨V', V1, Λ', pV', dV', la', ΛΛ, mb⟩ := mb p X _ V z1 pV ζ K N₁ _ (Set.finite_range (Function.uncurry b)).toFinset (a + j) kk hζ rfl (rl p X _ V z1 pV K N₁ T le_top Λ la) (by simpa using fun _ i i' o => o ▸ b1 i i')
  obtain ⟨N₂, q1, q2, q3, q4, q5, q6⟩ := gf p X _ V' z1 pV' K N₁ ⊤ N₀ le_top Λ Λ' θ c kk le_top fq kd la' (fun E o => ΛΛ _ ⟨E, o, rfl⟩) ⟨⟨N', le.trans nn, md', hθ.1⟩, hθ.1.1 _ zN, fun a => (hθ.2 a).1⟩ (ck fun d => k0 (c1 d))
  obtain ⟨q0, q1⟩ := le_inf_iff.1 q1
  obtain ⟨B', mb⟩ := (mb N₂ q1 q4 q5 (mk_on q6 Set.inter_subset_left le_rfl q1)).exists
  obtain ⟨a', ⟨κ', hκ', mb⟩, a3⟩ := (((tendsto_add_atTop_nat 1).eventually mb).and (eventually_div_prime_pow_lt (p := p) B' η2)).exists
  rw [norm_primitiveRoot_sub_one_pow_eq_rpow (hζ _).1] at hκ'
  choose Wb ξ w1 w2 w3 w4 using fun i i' => exists_openSubgroup_Cl_pow_sub_smul_lt hζ (mb (b i i') (by simp))
  obtain ⟨U₁, u1⟩ := exists_openNormalSubgroup_of_eventually_nhds_one₄ ((eventually_all.2 fun i => eventually_all.2 fun i' => eventually_nhds_one_mem_of_isOpen (Wb i i').isOpen).and ((eventually_all.2 fun i => (eventually_nhds_one_mem_of_isOpen (Lo i a).isOpen).and (eventually_nhds_one_mem_of_isOpen (O i).isOpen)).and (eventually_nhds_one_mem_of_isOpen V'.isOpen)))
  obtain ⟨y₀, gs⟩ := mk_g1 (X := X)
  obtain ⟨I, hI, cI, -, de, -⟩ := sm p X _ _ gs
  have hJ : ((I ⊓ K : Subgroup X.P) : Set X.P) = X.TowerInertiaSet X.v ∩ K := by rw [← hI]; rfl
  have κ0 : 0 < ‖κ'‖ := hκ' ▸ by positivity
  obtain ⟨g₁, g1, S', U, N₃, fm, UV, kn, Nτ, fv, fr⟩ := fr p X ζ hζ N' θ c md' hθ zN K N₂ (I ⊓ K) V'.toOpenSubgroup ⟨N₂ ⊔ U₁.toSubgroup, Subgroup.isOpen_mono le_sup_right U₁.isOpen⟩ _ τ m z l k n a O S Nn Λ 0 _ (lt_min γ4 κ0) kk
    (fun d o => ⟨ck (fun d => kk.2.2.1 (c1 d)) d o, fun s _ => kk.1.conj_mem d o s⟩) hJ ⟨⟨pq, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, fun d o => ⟨ck (fun d => t2 V' d pV') d o, fun s _ => V'.isNormal'.conj_mem d o s⟩, le_top, by rwa [Subgroup.relIndex_top_right]⟩,
      fun d o => ⟨q3 d o, fun s _ => q2.conj_mem ⟨d, trivial⟩ o ⟨s, trivial⟩⟩, freeProPQuotient_of_subgroupOf ff q1 q4, ⟨le_rfl, fun _ _ => ⟨1, one_mem _, trivial⟩⟩, hJ ▸ q6⟩ le_sup_left
    (fun i i' o => Fin.ext (by simpa using Nat.nth_injective Nat.infinite_setOfPred_prime o)) la.1.1 (r3 p X _ T z1 pT _ ρ rc Λ la.1.1 vl) (fun E o d i => ((kd E).1 o).2 d (q0 i))
    fun i => ⟨lt i, q0.trans (gt i).1.2.2.2.2.2.1, cτ i, (ka i).trans ((a0 i).trans aa), lp i, fun o => ln i (mul_assoc 2 p n ▸ o.mul_left 2), sy i⟩
  have hΘ := t1 g₁ g1 fm.1.1
  have : Finite (S'.toSubgroup ⧸ U.toSubgroup.subgroupOf S'.toSubgroup) := Nat.finite_of_card_ne_zero (n0 fm.1.2.2.2.2)
  let sj : S'.toSubgroup ⧸ U.toSubgroup.subgroupOf S'.toSubgroup → X.P := fun q => (q.out⁻¹).1
  have fv' : FrameAtConjugatePlaces X sj N₃ U.toSubgroup := ⟨fv.1, fv.2.1, fv.2.2.1, fv.2.2.2.1, fun q => fv.2.2.2.2 q.out⁻¹⟩
  replace fr := fun ξ (r c' : ℝ) (o : X.v ξ ≤ r) a b => (let ⟨e, u, v⟩ := fr ξ (c' * r) a b; ⟨U, e, fv.2.1, le_rfl, u, fun q => ⟨(v _).1.trans_le o, (v _).2⟩⟩ : ξ ∈ KillingClassForms X.T (cv X ∘ sj) X.D ζ (fun _ => r) N₃ N₃ U.toSubgroup c')
  have γ7 : ∀ x : ℝ, γ ≤ γ * max 1 x := fun x => le_mul_of_one_le_right γ4.le (le_max_left _ _)
  have lv : ∀ i, ∀ j ≤ a, LevelSubgroupAt (τ i) a ≤ LevelSubgroupAt (τ i) j := fun i j o d u => (H.mem_level_iff_pow_dvd₂ _ _ _).2 ((pow_dvd_pow _ o).trans ((H.mem_level_iff_pow_dvd₂ _ _ _).1 u))
  have lk : ∀ i j, (τ i).ker ≤ LevelSubgroupAt (τ i) j := fun i j d u => (H.mem_level_iff_pow_dvd₂ _ _ _).2 (by rw [show τ i d = 1 from u]; exact dvd_zero _)
  have mt := fun i => (tower_mem_fixedField_iff X.T _ _).1 (lt i).2.2.1.1
  replace sc := sc _ sj N₃ U fv' fun i => ⟨fr _ _ _ (le_max_right _ _) ((min_le_left _ _).trans (γ7 _)) (.inl ⟨⊤, le_top, isFormOfClassKillingN_mono (cl_of_le (gt i).1.2.2.2.2.2.2.1 q0) (γ5.trans (γ7 _))⟩), fun i' o d u => ⟨fr _ _ _ (le_max_right _ _) ((min_le_left _ _).trans (γ7 _))
    (.inl ⟨Lo i i', (sup_le (q0.trans ((gt i).1.2.2.2.2.2.1.trans (lk _ _))) fun d u => lv i i' o ((u1 d u).2.1 i).1 : N₂ ⊔ U₁.toSubgroup ≤ _), isFormOfClassKillingN_mono (cl_of_le ((gt i).1.2.2.2.2.2.2.2 i' d) q0) (γ5.trans (γ7 _))⟩), fun o' u' => by
      obtain ⟨f1, f, f2, f3⟩ := cl i i' ((a0 i).trans o') _ rfl
      obtain ⟨-, -, _, _, _, -, -, f4⟩ := hn i
      exact fr _ _ _ (le_max_right _ _) ((min_le_left _ _).trans (γ7 _)) (.inr ⟨i, d, u, i', o, m i * φ i i', u', by rw [map_mul, mt i d trivial], mul_mem (D.fx_antitone_subgroup le_top (lt i).2.2.1.1) f1, f, f2, leafData_mono_radius f3 (by
        rw [map_mul, (lt i).2.1, one_mul, (f4 _ ((a0 i).trans o')).2.1]; exact mul_le_mul (γ6 i) (le_max_right _ _) (X.v.nonneg _) γ4.le)⟩)⟩⟩
  have oV : ∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → SetSubgroupPairCondition (X.DecompositionSet₂ X.v) V.toSubgroup ⊤ := fun V o => ⟨le_top, fun u _ => ((tg p X).2 V o).2 u⟩
  have oN : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) N₂ ⊤ := ⟨le_top, fun u _ => by
    obtain ⟨d, f1, f2⟩ := (oV V' pV').2 u trivial
    obtain ⟨d', f3, f4⟩ := q6.2 _ f2
    exact ⟨d' * d, fun a => by rw [towerAction_mul_apply, de f3.1, f1], by rwa [mul_inv_rev, ← mul_assoc]⟩⟩
  obtain ⟨κ₂, k2⟩ := IsAlgClosed.exists_pow_nat_eq (κ * κ' ^ (p - 1)) hp.out.pos
  obtain ⟨sq, sq1⟩ : ∃ sq : ℚ, sq * p = (x + p * B / (p - 1)) / p ^ a + B' / p ^ a' := ⟨_, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hp.out.ne_zero)⟩
  obtain ⟨⟨u, i₂, s3, s4⟩, s5⟩ := s2 B B' a a' sq B1 sq1
  have sq2 := congrArg (Rat.cast : ℚ → ℝ) sq1
  push_cast at sq2
  have P1 := sub_pos.2 (one_lt_prime_cast_real₆ (p := p))
  have k3 : ‖κ₂‖ = (p : ℝ) ^ (-(sq : ℝ)) := (eq_rpow_div_of_pow_eq_rpow (p := p) (t := -(sq * p)) (norm_nonneg _) hp.out.ne_zero (by
    rw [← norm_pow, k2, norm_mul, norm_pow, hκ, hκ', prime_rpow_pow_eq_rpow_mul, ← Real.rpow_add P0, sq2, Nat.cast_pred hp.out.pos, neg_add_neg_div_mul_mul_eq P1])).trans (by rw [neg_div, mul_div_cancel_right₀ _ P0.ne'])
  have sq0 : (0 : ℝ) ≤ sq := nonneg_of_mul_nonneg_left (sq2 ▸ by positivity) P0
  have sq3 : (sq : ℝ) < min η (1 / (8 * p)) := by
    have : (2 : ℝ) < p := by exact_mod_cast p2
    nlinarith
  have r1 : ∀ t : ℝ, 0 ≤ t → (p : ℝ) ^ (-t) ≤ 1 := fun t o => Real.rpow_le_one_of_one_le_of_nonpos one_lt_prime_cast_real₆.le (neg_nonpos.2 o)
  have VV : fx (Qb p) X.T.af V.toSubgroup ≤ fx (Qb p) X.T.af V'.toSubgroup := D.fx_antitone_subgroup V1
  have xm := Xm_of_cv_sub_lt_one (h' := y) (u2 p X ζ hζ rfl _ sj N₃ U κ κ' κ₂ (a + j) r (fun i => (σ i).1 ^ p ^ j) b fv' (hκ ▸ r1 _ (by positivity)) (hκ' ▸ r1 _ (by positivity)) (k3 ▸ η1 _ (sq3.le.trans (min_le_left _ _))) k2
    fun i => ⟨sc _ (σ i).2 j, fun i' => ⟨ξ i i', fr _ _ _ (w3 i i') ((min_le_right _ _).trans (one_mul _).ge) (.inl ⟨Wb i i', (sup_le (w2 i i').2.choose_spec.1.1 fun d u => (u1 d u).1 i i' : N₂ ⊔ U₁.toSubgroup ≤ _), (one_mul ‖κ'‖).symm ▸ w2 i i'⟩),
      fun q => (conjValuation_eq_of_mem_fixedField oN (sub_mem (pow_mem (D.fx_antitone_subgroup (w2 i i').2.choose_spec.1.1 (w2 i i').1) _) (smul_mem _ (D.fx_antitone_subgroup q1 (VV (b1 i i').1)))) _).trans_lt (w4 i i')⟩⟩) fun q =>
    (conjValuation_eq_of_mem_fixedField (oV V pV) (sub_mem (sum_mem fun i _ => mul_mem (pow_mem (σ1 _ (σ i).2).1 _) (prod_mem fun i' _ => (b1 i i').1)) χ3.1) _).trans_lt (X.v.map_sub _ _ ▸ b2)
  obtain ⟨sm₀, dk₀, kb, iv⟩ := d1 p X N' W _ s sA md' rfl pt un wA
  have vs : X.v s = 1 := sm₀.1.2.1.antisymm (by simpa [hp.out.ne_zero] using sm₀.1.2.2 0 (zero_mem _))
  have vd : X.v ((s ^ G * X.D s) ^ p ^ (a + j + 1)) = 1 := by simp [vs, ds]
  have vy : X.v y = 1 := by simpa only [map_div₀, vd, div_one] using D.abs_eq_one_of_valuation_eq_one pt χ4
  have s6 := congrArg (Rat.cast : ℚ → ℝ) s4
  push_cast at s6
  obtain ⟨g₂, H', E, ξ', pq₂, NH, fE, ⟨e₀, e1, e2⟩, hx, oH⟩ := av p X ζ hζ N' _ _ md' hΘ zN (I ⊓ K) S' U N₃ χ y _ sj κ₂ _ (cI.inter kk.2.1) (hJ ▸ Set.inter_subset_left) fm
    (fun i => by rw [RingAut.mul_apply, t3 _ (.inr ⟨i, rfl⟩), X.T.lin.1]) (χ1 ▸ le_trans UV V1) (χ1 ▸ pV) vy χ2 (fun d o => ⟨(⟨d, o⟩⁻¹ : S'.toSubgroup), by
      simpa [sj, Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (Quotient.out_eq (s := QuotientGroup.leftRel (U.toSubgroup.subgroupOf S'.toSubgroup)) (QuotientGroup.mk (⟨d, o⟩⁻¹ : S'.toSubgroup))).symm⟩) xm
    (by rw [tower_condition_mul_left_iff, χ1, ← hν]; exact t5 _ _ _ u i₂ pν s3 k3 s6)
  rw [χ1] at oH
  have ac := (pp p X N' _ _ md' hΘ.1).2 g₂ pq₂
  have c2 := p1 p X _ pq₂ fun f o d => by simp [fc f o]
  have cn : ∀ H : Subgroup X.P, H.Normal → (∀ d ∈ H, c d ∈ H) → ∀ d ∈ H, (MulAut.conj g₂ * (MulAut.conj g₁ * c)) d ∈ H := fun H o f d u => o.conj_mem _ (o.conj_mem _ (f d u) g₁) g₂
  let O' : _ → OpenNormalSubgroup X.P := fun i => ⟨O i, ⟨fun d o s => ((sy i).2.1 d o).2 s trivial⟩⟩
  let H₀ : OpenSubgroup X.P := ⟨V'.toSubgroup ⊓ ⨅ i, (O i).toSubgroup, Subgroup.isOpen_mono (fun d o => ⟨(u1 d o).2.2, Subgroup.mem_iInf.2 fun i => ((u1 d o).2.1 i).2⟩) U₁.isOpen⟩
  obtain ⟨U₂, W₂, UV', du, lo⟩ := td p X ζ N' W s V'.toOpenSubgroup H₀ _ O' τ m hζ md' sm₀ dk₀ kb V'.isNormal' pV' ⟨_, dV' 1 dV⟩ rfl fun i => ⟨(sy i).2.2.1, (sy i).2.2.2.1.elim fun _ o f =>
    nd hp.out (fun o => ln i (((Nat.prime_dvd_prime_iff_eq hp.out (lp i)).1 o).symm ▸ (dvd_mul_left p 2).mul_right n)) pn' (hp.out.dvd_of_dvd_pow (f.trans o.1)), (sy i).2.2.2.1.imp fun _ o => o.2, (gt i).2.1, ds, (gt i).2.2⟩
  obtain ⟨WW, WA⟩ := W₂
  obtain rfl : WW = W.W := lo.1
  have sU := du.2.2.2.1
  obtain ⟨κ₁, k4, h₁, h1, h2, h3⟩ := ProPGrothendieck.CurveTowers.V.exists_eq_smul_principalUnit X.gd.2.1 du.2.2.2.2.1 (div_mem (D.fx_antitone_subgroup UV' (VV χ3.1)) (pow_mem (mul_mem (pow_mem sU.1.1 G) (sU.2.2.2.2 s sU.1.1).1) _)) χ4
  rw [div_eq_iff (X.v.ne_zero_iff.1 (vd ▸ one_ne_zero))] at h3
  have vξ : X.v ξ' = (p : ℝ) ^ (-(sq : ℝ)) := by
    have f : X.v (κ₂ ^ p ^ (a + j + 1) • y) = ‖κ₂‖ ^ p ^ (a + j + 1) := by rw [abv_smul_eq_norm_mul_of_Nv tower_value_normalized, vy, mul_one, norm_pow]
    have := CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt X.gd.1 (f ▸ hx)
    rwa [sub_add_cancel, f, map_pow, pow_left_inj₀ (X.v.nonneg _) (norm_nonneg _) (NeZero.ne _), k3] at this
  have m0 : m 0 ≠ 0 := X.v.ne_zero_iff.1 ((lt 0).2.1 ▸ one_ne_zero)
  have wl : ∀ {a}, W.valuation a ≤ 1 → a ∈ W.W := (W.W.valuation_le_one_iff _).1
  refine ⟨N', nn, _, _, ⟨md', ac, fun a o => by rw [RingAut.mul_apply, RingAut.mul_apply, t3 a (.inl o), X.T.lin.1, X.T.lin.1], c2⟩, fun n o o' => ?_, fun S₁ KS oS => ?_⟩
  · obtain ⟨b, f⟩ := exists_norm_eq_prime_rpow_neg_rat (p := p) (1 / (n * e))
    exact ⟨b, (tower_condition_mul_left_iff _).2 ((tower_condition_mul_left_iff _).2 (t5 b n _ 1 0 o' isCoprime_one_left f (by have := n0 pe; push_cast; field_simp)))⟩
  have cS := ck fun d => KS (kk.2.2.1 (c2 d))
  refine ⟨H' ⊓ S₁, inf_le_right, fun d o => ⟨(fE.2 d o.1).1, cS d o.2⟩, H₀, U₂, V.toOpenSubgroup, _, s, τ 0, t, ![m 0, m₁, m 0 * g 0 0], 𝓃, le_inf ((proPKernel_mono (Subgroup.normalCore_le _)).trans (kn.trans NH)) ((proPKernel_mono le_top).trans (kk.2.2.1.trans KS)),
    fun d o => V1 o.1, fun d o => ⟨cn _ V'.isNormal' (ck fun d => t2 V' d pV') d o.1, Subgroup.mem_iInf.2 fun i => cn _ (O' i).isNormal' (fun d o => ((sy i).2.1 d o).1) d (Subgroup.mem_iInf.1 o.2 i)⟩, du, hB _ (Finset.mem_insert_self _ _),
    ⟨W, dk₀, lo.2.1, iv _ ac.1 fun a o u => ?_⟩, nd hp.out (nd hp.out pV pM) pn, V.isNormal', cn _ V.isNormal' (ck fun d => t2 V d pV), fun i => ⟨fun d o => (oH _ i (lt 0).1 Nτ).1 ⟨o.1.1, o.2⟩, fun u o => ?_⟩, fun i => ?_, (gt 0).2.1, (gt 0).2.2, wm,
    by simpa [m0] using dg, E, ξ', a + j + 1, κ₂ ^ p ^ (a + j + 1) * κ₁, h₁, h1, ⟨fE.1.mono inf_le_left, fun d o => ⟨⟨(fE.2 d o.1).1, cS d o.2⟩, (fE.2 d o.1).2.1, fun d' o' => (fE.2 d o.1).2.2 d' o'.1⟩⟩,
    ⟨e₀.comp (Subgroup.inclusion inf_le_left), fun d => e1 _, leafData_restrict_open_subgroup hζ H'.isOpen sm gs (H' ⊓ S₁).isOpen (fun d => ⟨d.2.1, rfl⟩) (by rwa [vξ, ← k3])⟩, vξ ▸ r1 _ sq0, ?_, h2, ?_, fun ρ' o => ?_⟩
  · have : ∀ d, X.T.af d (θ a) = θ a := fun d => by rw [← c.apply_symm_apply d, ← RingAut.mul_apply, ← hθ.1.2.2.1, RingAut.mul_apply, (tower_mem_fixedField_iff X.T _ _).1 o _ trivial]
    rw [RingAut.mul_apply, RingAut.mul_apply, this, this]
    exact (hθ.2 a).1 u
  · obtain ⟨d, f1, f2⟩ := oS.2 u trivial
    obtain ⟨d', f3, f4⟩ := (oH _ i (lt 0).1 Nτ).2 _ (mul_mem o (inv_mem ((tl p X _ V z1 pV).1 f1)))
    exact ⟨d' * d, hI.le (mul_mem f3.1 (hI.ge f1)), by rw [mul_inv_rev, ← mul_assoc]; exact ⟨⟨f4.1, S₁.toSubgroup.mul_mem f2 (S₁.toSubgroup.inv_mem (KS f3.2))⟩, f4.2⟩⟩
  · fin_cases i
    exacts [⟨(lt 0).2.2.1.1, wl (gt 0).2.2.le, tw _ (by simp)⟩, ⟨mL, wl (wm.trans_le (pow_le_one' un.2.1.le _)), tw _ (by simp)⟩, ⟨(gt 0).1.2.2.2.2.1.1, pow_one (X.D s) ▸ (gt 0).1.2.2.2.2.1.2 _ s pt un, tw _ (by simp)⟩]
  · rw [vξ, prime_rpow_pow_eq_rpow_mul, ← Real.rpow_neg_one]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_prime_cast_real₆ ?_
    have := (lt_div_iff₀ (by positivity)).1 (sq3.trans_le (min_le_right _ _))
    push_cast
    linarith
  · rwa [← hM, mul_smul, ← smul_mul_assoc κ₁, ← h3, norm_mul, k4, mul_one, norm_pow]
  have v0 : 0 < X.v ξ' := vξ ▸ by positivity
  obtain ⟨ε, ε0, ε1⟩ := exists_pos_forall_lt_prime_rpow_neg (p := p) ((div_lt_one v0).2 o)
  obtain ⟨i, f1, J, f2, f3⟩ := s5 (by exact_mod_cast sq0) ε ε0
  obtain ⟨f4, f5, u', i', f6, f7⟩ := f3 _ rfl
  replace f4 := (Rat.cast_pos (K := ℝ)).2 f4
  replace f7 := congrArg (Rat.cast : ℚ → ℝ) f7
  push_cast at f4 f5 f7
  generalize ht : (J : ℝ) / ((p - 1) * p ^ i) - sq = t' at f4 f5 f7
  have f8 : ‖ζ (i + 1) - 1‖ ^ J = (p : ℝ) ^ (-t') * X.v ξ' := by rw [norm_primitiveRoot_sub_one_pow_eq_rpow (hζ _).1, vξ, ← Real.rpow_add P0, ← ht]; congr 1; ring
  refine ⟨i + 1, by omega, J, f2, f8 ▸ (div_lt_iff₀ v0).1 (ε1 _ f5.le), f8 ▸ mul_lt_of_lt_one_left v0 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_prime_cast_real₆ (neg_lt_zero.2 f4)), fun b f => ?_⟩
  rw [f8, mul_left_inj' v0.ne', hu] at f
  rw [tower_condition_mul_left_iff, tower_condition_mul_left_iff, ← hν]
  exact t5 b _ (t' / (M * p ^ u₀ : ℕ)) u' (i' + u₀) (nd hp.out pν pM) (by exact_mod_cast f6) (by rw [eq_rpow_div_of_pow_eq_rpow (norm_nonneg _) (mul_ne_zero (n0 pM) (NeZero.ne _)) f, neg_div]) (by have := n0 pM; rw [← f7, pow_add]; push_cast; field_simp)
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
