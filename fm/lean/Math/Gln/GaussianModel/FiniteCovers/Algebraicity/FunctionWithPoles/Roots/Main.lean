import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.TamePolynomials
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.SuitablePrimes

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Carrier Filter Index Model

variable {I : Index} {X : Primes} {T : Theory I X} {ε c W : I.K}

namespace Setting
variable (L : Setting T ε)

theorem exists_data (s : PrimeSet I) (h : ∀ p ∈ s, ∃ N A₀ A₁, (N ≠ 0 ∧ A₀ ≠ 0) ∧ L.Kills p N ∧ L.IsResidue p 1 1 A₀ A₁) :
    ∃ N A₀ A₁ : I.P → I.Z, Internal N ∧ Internal A₀ ∧ Internal A₁ ∧
      ∀ p ∈ s, (N p ≠ 0 ∧ A₀ p ≠ 0) ∧ L.Kills p (N p) ∧ L.IsResidue p 1 1 (A₀ p) (A₁ p) := by
  obtain ⟨t, mem, -⟩ := Z.exists_family (t := L.ℓ ^ 2 * L.P) (by linarith [L.sizes]) (lt_add_one _)
  have := s.family.choice (t.prod (t.prod t)) (fun _ y => y.1 ≠ 0 ∧ y.2.1 ≠ 0) (fun p y => max
    (max (y.1.size - L.ℓ * L.P)
      (Fintype.card X.G * (T.marking₂ p none (L.x / L.w).log).gap (y.1 • T.loc.β (L.w + 5 * L.P ^ 3)) (T.hat L.K₂) - ε * L.μ))
    (max (2 * L.d.val * y.2.1.size - L.x / L.ℓ ^ 4) (max (y.2.2.size - L.ℓ ^ 2 * L.P) ((T.marking₂ p (some 1) (L.x / L.w).log).gap
      ((T.hat (L.graph.V (2 * L.ℓ * L.P) 0 20⁻¹)).map (y.2.1 • Pairs.y 1 - y.2.2 • Pairs.z)) (T.hat L.K₂) - 10 * ε * L.μ)))) ?_
  · simp only [max_le_iff, sub_nonpos, PrimeSet.mem_family] at this
    obtain ⟨k, hk, h⟩ := this
    exact ⟨_, _, _, hk.fst, hk.snd.fst, hk.snd.snd, fun p m => (h p m).2⟩
  · simp only [max_le_iff, sub_nonpos, PrimeSet.mem_family, Family.mem_prod]
    intro p m
    obtain ⟨N, A₀, A₁, k⟩ := h p m
    exact ⟨(N, A₀, A₁), ⟨mem _ (k.2.1.1.trans (by linarith [L.sizes])), mem _ (L.size_le k.2.2), mem _ k.2.2.2.1⟩, k⟩

theorem exists_killing {K Z} (res : L.HasResidues) (split : L.big.family.Most c (·.Has X.Split)) (lt : c < 1)
    (wide : L.Wide W K Z) (le : L.w ≤ W) (ht : T.Ht 0 (L.chains (Pairs.y 1)) (L.μ * W / L.w)) :
    ∃ F B, Fits L.d B F ∧ B.size ≤ W ∧ (∀ᶠ i in I.𝒰, F i ≠ 0) ∧
      T.rk.gap ((L.chains (Pairs.y 1)).map (form L.d (coeffs F))) K ≤ 25 * (ε * L.μ) := by
  have := L.ℓ_pos; have := L.P_pos; have := L.w_pos; have := L.x_pos
  have pos : 0 < W := by linarith
  have μ_pos : 0 < L.μ := by linarith [L.errors]
  set m := L.ℓ ^ 2 * (W / L.x) with hm
  have one : 1 ≤ m := one_le_mul_of_one_le_of_one_le (one_le_pow₀ L.large_ℓ.one_le)
    ((one_le_div L.x_pos).2 (by linarith [L.x_le_P, L.sizes]))
  obtain ⟨s, few, card, mem⟩ := L.big.exists_subset L.not_few_big
    (split.and (res.and (L.ae_kills.and (L.ae_models.and (L.ae_value wide pos.le))))) (by simpa)
    (Index.K.ceil_pos (one_pos.trans_le one))
  obtain ⟨N, A₀, A₁, hN, h₀, h₁, data⟩ := L.exists_data s fun p k =>
    let ⟨_, split, res, ⟨N, ne, kill⟩, _⟩ := mem p k
    let ⟨A₀, A, ne', res⟩ := res split
    ⟨N, A₀, _, ⟨ne, ne'⟩, kill, res 1 1⟩
  obtain ⟨e, k, he, -, e_mem, -, inv, -⟩ := s.exists_list few
  obtain ⟨F, B, fits, size, ne, dvd⟩ := exists_vanishing (d := L.d) s.card (hN.comp he) (h₀.comp he) (h₁.comp he)
    (fun j _ => ⟨(data _ (e_mem j)).1.1, (data _ (e_mem j)).2.1.1⟩) pos.le <| by
      calc _ ≤ 2 * m * (L.ℓ * L.P) := by rw [card]; gcongr; linarith [Index.K.ceil_lt_add_one (zero_le_one.trans one)]
        _ = 2 * L.ℓ ^ 3 * L.P / L.x * W := by rw [hm]; ring
        _ < _ := by gcongr; linarith [(div_le_iff₀ L.x_pos).2 L.le_d]
  refine ⟨F, B, fits, size, ne, ?_⟩
  set f := form L.d (coeffs F)
  have total := ht.liouville (c := L.x / L.w * m) (δ := (L.x / L.w).log) (s := s) f wide.spans.ht (by
    rw [zero_add, Index.K.log_mul (by positivity) (by linarith), s.logCard_eq few, card]
    exact add_le_add le_rfl (Index.K.log_le_log (by linarith) m.le_ceil))
  obtain ⟨p, hp, loss⟩ := s.family.exists_le_mean (fun p => T.loss p none (L.x / L.w).log f (L.chains (Pairs.y 1)) K)
    (by unfold Pretheory.loss; fun_prop)
  rw [PrimeSet.mem_family] at hp
  have small : T.loss p (some 1) (L.x / L.w).log f (L.chains (Pairs.y 1)) K ≤ ε * L.μ := calc
    _ ≤ _ := (T.loss_le_none ..).trans
      (mul_le_mul_of_nonneg_left (loss.trans ((le_div_iff₀' (by positivity)).2 total)) card_pos.le)
    _ = (9 * Fintype.card X.G : ℕ) / L.ℓ ^ 2 * L.μ := by rw [hm]; push_cast; field_simp; ring
    _ ≤ L.ℓ / L.ℓ ^ 2 * L.μ := by gcongr; exact L.large _
    _ ≤ _ := by gcongr; exact L.le_ε.trans_eq' (by field_simp)
  obtain ⟨-, -, -, -, models, val⟩ := mem p hp
  obtain ⟨⟨ne, ne'⟩, kill, res⟩ := data p hp
  obtain ⟨Q, eq, h⟩ := models ne kill ne' res res
  have zero := Q.image_of_dvd (L.marking₂ p (some 1) L.x) (by simpa only [(inv p hp).2, ← eq] using dvd _ (inv p hp).1 :
    Q.N ∣ value L.d (coeffs F) (A₀ p) (A₁ p))
  rw [T.loss_eq_gap] at small
  linarith [(abs_le.1 (val h fits.internal fun k => (fits.size k).trans size)).2]

theorem exists_roots (res : L.HasResidues) (split : L.big.family.Most c fun p => p.Has X.Split ∧ L.Primary p 1) (lt : c < 1) :
    ∃ Q, RootsAt L.d (Fintype.card X.G) Q ∧ ∀ᶠ p in L.big.family.ae, L.Primary p 1 → p.Has X.Split → Q p := by
  have e := L.errors
  obtain ⟨H, ht⟩ := L.exists_ht (Pairs.y 1)
  obtain ⟨W, le, le'⟩ := exists_ge_ge L.w (H * L.w / L.μ)
  have pos := L.w_pos.le.trans le
  obtain ⟨K, Z, wide⟩ := L.exists_wide le
  obtain ⟨F, B, fits, size, ne, small⟩ := L.exists_killing res (split.mono fun _ _ h => h.1) lt wide le
    (ht.mono ((le_div_iff₀ L.w_pos).2 ((div_le_iff₀' (by linarith)).1 le')))
  obtain ⟨f, D, hf, f_le, D_ne, factor, roots⟩ := fits.exists_factors ne L.d_pos X.G
  have hf' (j) : Internal (f j) := hf.comp₂ (internal_const j) internal_id
  have hform : Internal fun j => form L.d (f j) := Internal.hom_sum (internal_const _) (hf.hom_smul (by fun_prop))
  have typ := L.big.family.ae_forall (L.d + 1) (F := fun _ j => T.rk.gap ((L.chains (Pairs.y 1)).map (form L.d (f j))) K)
    (G := fun p j => (T.marking₂ p (some 1) (L.x / L.w).log).gap ((T.hat (L.chains (Pairs.y 1))).map (form L.d (f j))) (T.hat K))
    (fun j _ => (gap_eq ((L.typical ht L.x).map _) (L.typical wide.spans.ht L.x)).mono fun _ h => (h _).ge)
    (.gap (.noise_internal_map₂ (internal_const _) (hform.comp internal_id.snd)) (internal_const _))
    (.internal_mrk_gap internal_id.fst (internal_const _) (.noise_internal_map₂ (internal_const _) (hform.comp internal_id.snd)) (internal_const _))
  have good : ∀ᶠ p in L.big.family.ae, ¬p.val ∣ D ∧ (p.Has X.Split → ∃ (A₀ : I.Z) (A : X.G → I.Z), A₀ ≠ 0 ∧
      ∀ γ γ', ∃ Q, L.Models p γ⁻¹ (γ' * γ⁻¹) A₀ (A γ) (A γ') Q) := by
    filter_upwards [L.big.ae_not_dvd L.two_mul_logU_le_logCard D_ne, res, L.ae_kills, L.ae_models] with p nd res ⟨N, ne, kill⟩ models
    refine ⟨nd, fun split => ?_⟩
    obtain ⟨A₀, A, ne', res⟩ := res split
    exact ⟨A₀, A, ne', fun γ γ' => (models ne kill ne' (res γ⁻¹ 1) (res γ⁻¹ (γ' * γ⁻¹))).imp fun _ h => by simpa using h.2⟩
  obtain ⟨j, rank⟩ : ∃ j, T.rk.gap ((L.chains (Pairs.y 1)).map (form L.d (f j))) K ≤ L.μ / 5 := by
    obtain ⟨p, -, ⟨split, primary⟩, ⟨nd, good⟩, typ, val⟩ := (split.and (good.and (typ.and (L.ae_value wide pos)))).exists (by simpa)
    obtain ⟨A₀, A, ne, models⟩ := good split
    obtain ⟨Q, h⟩ := models 1 1
    rw [inv_one] at h
    obtain ⟨j, lt, dvd⟩ := factor (A 1) nd (p.isPow_pow 1) ne
    exact ⟨j, by linarith [typ j lt, Q.image_le_add (L.marking₂ p (some 1) L.x) dvd, h.primary primary,
      (abs_le.1 (val h (hf' j) fun k => (f_le j k).trans size)).2,
      (abs_le.1 (val h fits.internal fun k => (fits.size k).trans size)).1,
      (T.gap_map_hat_le p (some 1) (L.x / L.w).log ..).trans small]⟩
  refine ⟨_, Nat.card_eq_fintype_card (α := X.G) ▸ roots j, ?_⟩
  filter_upwards [good, L.ae_value wide pos, eventually_all.2 fun σ => eventually_all.2 (L.ae_differ (σ := σ))]
    with p ⟨nd, good⟩ val differ primary split
  obtain ⟨A₀, A, ne, models⟩ := good split
  have key {γ σ A₁ A₂ Q v} (h : L.Models p γ σ A₀ A₁ A₂ Q) (k : L.μ / 2 ≤ Q.image (L.marking₂ p γ L.x) v) :
      ¬(value L.d (f j) A₀ A₁).gcd (p.pow 1) ∣ v := fun dvd => by
    linarith [Q.image_le_add (L.marking₂ p γ L.x) dvd, h.primary primary, (abs_le.1 (val h (hf' j) fun k => (f_le j k).trans size)).1,
      (T.gap_map_hat_le p γ (L.x / L.w).log ..).trans rank]
  refine ⟨nd, _, A₀, A, p.isPow_pow 1, ne, fun γ => ⟨?_, fun γ' diff => ?_⟩⟩
  · obtain ⟨Q, h⟩ := models γ γ
    exact key h (by linarith [h.onto'])
  · obtain ⟨Q, h⟩ := models γ γ'
    exact key h (differ _ (mt mul_inv_eq_one.1 diff.symm) h)

end Setting

theorem Fine.exists_setting (L : Fine T ε) (graph : GraphTheorem) (residue : ResidueTheorem) (seesaw : T.HasSeesaw)
    (split : L.big.family.Most c fun p => p.Has X.Split ∧ L.Primary p (L.P ^ 2)) (lt : c < 1) :
    ∃ L : Setting T ε, L.HasResidues := by
  have s := L.sizes
  have := L.ℓ_pos; have := L.P_pos; have := L.w_pos
  obtain ⟨G⟩ := graph T L.toMarkedPrimeParameters {q | L.Pole q} c seesaw L.toEfficient lt <| split.mp <| by
    filter_upwards [L.onto (x := L.P ^ 3 / L.ℓ) (by positivity) (div_le_self (by positivity) L.large_ℓ.one_le),
      L.narrow_at (L.P ^ 3 / L.ℓ) (w := L.W) ⟨by linarith, by linarith⟩,
      L.smul_narrow (L.P ^ 3 / L.ℓ) (w := L.w + 5 * L.P ^ 3) ⟨by linarith, by linarith⟩] with p a b c h using ⟨⟨h.2, a, b, c⟩, h.1⟩
  obtain ⟨η, D, slight, mild, res⟩ := residue L.toLeg G ⟨L.le_ε, by linarith [L.ε_le]⟩
  have := mild.pos
  have hE := mild.add (L.mild_ℓ.pow 9)
  have hd := ((MarkedPrimeParameters.Mild.ofNat 2).mul (L.mild_ℓ.pow 3)).mul hE
  obtain ⟨d, le, hd⟩ : ∃ d : I.N, 2 * L.ℓ ^ 3 * (D + L.ℓ ^ 9) ≤ d.val ∧ L.Mild d.val :=
    ⟨_, K.le_ceil _, (hd.add (.ofNat 2)).mono (hd.pos.trans_le (K.le_ceil _)) (by linarith [K.ceil_lt_add_one hd.pos.le])⟩
  refine ⟨⟨L, G, L.P / (D + L.ℓ ^ 9), d, by positivity, by gcongr; linarith, ?_,
    ((hd.mul_slight G.slight).lt_inv (L.mild_ℓ.pow 5)).le⟩, res.mono fun p h split => ?_⟩
  · exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq' (by field_simp)
  obtain ⟨A₀, A, ne, size, size', h⟩ := h split
  refine ⟨A₀, A, ne, fun γ σ => ⟨?_, size' _, (T.image_mono _ _ _ _ ?_).trans (h γ σ)⟩⟩
  · have := hd.pos
    calc 2 * d.val * A₀.size ≤ 2 * d.val * η * L.P := by rw [mul_assoc _ η]; gcongr
      _ ≤ ((D + L.ℓ ^ 9) * L.ℓ ^ 4)⁻¹ * L.P := mul_le_mul_of_nonneg_right
        ((((MarkedPrimeParameters.Mild.ofNat 2).mul hd).mul_slight slight).lt_inv (hE.mul (L.mild_ℓ.pow 4))).le L.P_pos.le
      _ = _ := by dsimp only; field_simp
  · dsimp only
    rw [div_div]; gcongr; exact le_add_of_nonneg_right (by positivity)

end Roots

open Index Roots in
theorem rootsTheorem (legs : DivisibilityMarkingTheorem) (graph : GraphTheorem) (residue : ResidueTheorem) : RootsTheorem := by
  classical
  intro X A seesaw κ one
  obtain ⟨c, pos, share⟩ := X.share
  obtain ⟨n, le, lt⟩ := ((Filter.eventually_ge_atTop 1000).and ((tendsto_const_div_atTop_nhds_zero_nat
    (10 * Fintype.card X.G : ℝ)).eventually_lt_const (lt_min pos (inv_pos.2 (one_pos.trans_le one))))).exists
  obtain ⟨I, ⟨L⟩⟩ := legs X A n (by omega)
  have small {a} (h : min c κ⁻¹ ≤ a) : 10 * Fintype.card X.G * (n : I.K)⁻¹ < I.real a := by
    simpa [div_eq_mul_inv, map_ofNat] using (real_lt (I := I)).2 (lt.trans_le h)
  have most (L : Fine (A.theory I) (n : I.K)⁻¹) {θ} (h) := (PrimeSet.most_has L.large_P share).and (L.most_primary (θ := θ) h)
  have lt : 1 - I.real c + 10 * Fintype.card X.G * (n : I.K)⁻¹ < 1 := by linarith [small (min_le_left ..)]
  have le : (1000 : I.K) ≤ n := mod_cast le
  obtain ⟨L, res⟩ := Fine.exists_setting ⟨L, inv_anti₀ (by linarith) (L.large n), inv_anti₀ (by simp) le⟩ graph residue (seesaw I)
    (most _ (.inr rfl)) lt
  obtain ⟨Q, roots, ae⟩ := L.exists_roots res (most _ (.inl rfl)) lt
  refine roots.real one (by simpa using L.slight_logU_div.large_inv) ?_ (small (min_le_right ..)) ((L.most_primary (.inl rfl)).mp ae)
  have := L.graph.le_θ.trans (pow_le_of_le_one L.graph.slight.pos.le L.graph.slight.lt_one.le (by simp))
  exact (div_le_one L.P_pos).1 <| (div_eq_mul_inv ..).trans_le <| (mul_le_mul_of_nonneg_left this L.d.val_nonneg).trans <|
    L.d_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ L.large_ℓ.one_le))

end FiniteCoverTheory.DivisibilityMarkings
