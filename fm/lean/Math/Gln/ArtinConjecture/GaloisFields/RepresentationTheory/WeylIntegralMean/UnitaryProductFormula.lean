import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylIntegralMean.TorusContinuity
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchedMeanOne
open ArtinGalois.AW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.Lc

def NegLogOneSub (z : ℂ) : ℂ := -log (1 - z)

theorem L_hasSum {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun k : ℕ+ => z ^ (k : ℕ) / (k : ℕ)) (NegLogOneSub z) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← PNat.coe_injective.hasSum_iff (fun x hx => ?_)] at h
  · exact h
  · have : x = 0 := by
      by_contra h0
      exact hx ⟨⟨x, Nat.pos_of_ne_zero h0⟩, rfl⟩
    subst this; simp

theorem exp_logSeries_eq_inv_one_sub {z : ℂ} (hz : ‖z‖ < 1) : exp (NegLogOneSub z) = (1 - z)⁻¹ := by
  have h1 : 1 - z ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this, norm_one] at hz; exact lt_irrefl _ hz
  rw [NegLogOneSub, exp_neg, exp_log h1]

theorem tsum_sides {sp : Prop} (f : PlaceSide sp × ℕ+ → ℂ) (hf : Summable f) (g : PlaceSide sp → ℂ)
    (hg : ∀ s, HasSum (fun k => f (s, k)) (g s)) : ∑' sk, f sk = ∑ s, g s :=
  ((hf.hasSum.prod_fiberwise hg).unique (hasSum_fintype g))

def sF {sp : Prop} : PlaceSide sp := ⟨false, fun h => absurd h (by simp)⟩

theorem sum_sides_true {sp : Prop} (hsp : sp) (G : PlaceSide sp → ℂ) :
    ∑ s, G s = G sF + G ⟨true, fun _ => hsp⟩ := by
  have e : (Finset.univ : Finset (PlaceSide sp)) = {sF, ⟨true, fun _ => hsp⟩} := by
    ext ⟨s, hs⟩; cases s <;> simp [sF]
  rw [e, Finset.sum_pair]
  intro h; have := congrArg Subtype.val h; simp [sF] at this

theorem sum_sides_false {sp : Prop} (hsp : ¬ sp) (G : PlaceSide sp → ℂ) : ∑ s, G s = G sF := by
  have e : (Finset.univ : Finset (PlaceSide sp)) = {sF} := by
    ext ⟨s, hs⟩; cases s
    · simp [sF]
    · exact absurd (hs rfl) hsp
  rw [e, Finset.sum_singleton]

theorem pad (n : ℕ) (m : Multiset ℂ) (hm : m.card ≤ n) : ∃ y : Fin n → ℂ, (∀ i, y i ∈ m ∨ y i = 0) ∧
    ∀ k : ℕ, 1 ≤ k → (m.map (· ^ k)).sum = ∑ i, y i ^ k := by
  set M := m + Multiset.replicate (n - m.card) 0 with hM
  have hc : M.card = n := by simp [hM]; omega
  set l := M.toList with hl
  have hll : l.length = n := by rw [hl, Multiset.length_toList, hc]
  refine ⟨fun i => l.get (i.cast hll.symm), fun i => ?_, fun k hk => ?_⟩
  · have : l.get (i.cast hll.symm) ∈ M := by
      rw [← Multiset.mem_toList, ← hl]; exact List.get_mem _ _
    rw [hM, Multiset.mem_add] at this
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Multiset.eq_of_mem_replicate h)
  · have e1 : (Finset.univ.val.map fun i : Fin n => l.get (i.cast hll.symm)) = M := by
      rw [Fin.univ_val_map]
      have : List.ofFn (fun i : Fin n => l.get (i.cast hll.symm)) = l := by
        apply List.ext_get (by simp [hll])
        intro j h1 h2; simp
      rw [this, hl, Multiset.coe_toList]
    have e2 : ∑ i : Fin n, (l.get (i.cast hll.symm)) ^ k =
        ((Finset.univ.val.map fun i : Fin n => l.get (i.cast hll.symm)).map (· ^ k)).sum := by
      rw [Multiset.map_map]; rfl
    rw [e2, e1, hM, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate]
    simp [zero_pow (by omega : k ≠ 0)]

def cR {sp : Prop} (r : PlaceSide sp → Multiset ℂ) (s : PlaceSide sp) (k : ℕ+) : ℂ :=
  ((r s).map (· ^ (k : ℕ))).sum / (Real.sqrt (k : ℕ) : ℂ)

theorem tsum_sides' {sp : Prop} (f : PlaceSide sp × ℕ+ → ℂ) (g : PlaceSide sp → ℂ)
    (hg : ∀ s, HasSum (fun k => f (s, k)) (g s)) : ∑' sk, f sk = ∑ s, g s := by
  have hf : Summable f := by
    refine summable_norm_iff.mp ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun s => ?_, Summable.of_finite⟩)
    exact summable_norm_iff.mpr (hg s).summable
  exact tsum_sides f hf g hg

theorem sqrt_mul_sqrt_k (k : ℕ) : (Real.sqrt k : ℂ) * (Real.sqrt k : ℂ) = k := by
  rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]; simp

theorem conj_one {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have := conj_zpow_of_norm hz 1
  simpa using this

theorem pow_sum_mul (k : ℕ) {m m' : ℕ} (y : Fin m → ℂ) (c : ℂ) (t : Fin m' → ℂ) :
    (∑ i, y i ^ k) * (c ^ k * ∑ a, t a ^ k) = ∑ a, ∑ i, (t a * (c * y i)) ^ k := by
  rw [Finset.mul_sum (s := Finset.univ) (a := c ^ k), Finset.sum_mul_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring

theorem hasSum_double {m m' : ℕ} (w : Fin m' → Fin m → ℂ) (hw : ∀ a i, ‖w a i‖ < 1) :
    HasSum (fun k : ℕ+ => (∑ a, ∑ i, w a i ^ (k : ℕ)) / (k : ℕ)) (∑ a, ∑ i, NegLogOneSub (w a i)) := by
  have e : (fun k : ℕ+ => (∑ a, ∑ i, w a i ^ (k : ℕ)) / (k : ℕ)) =
      fun k : ℕ+ => ∑ a, ∑ i, w a i ^ (k : ℕ) / (k : ℕ) := by
    funext k; simp only [Finset.sum_div]
  rw [e]
  exact hasSum_sum fun a _ => hasSum_sum (f := fun i (k : ℕ+) => w a i ^ (k : ℕ) / (k : ℕ)) fun i _ => L_hasSum (hw a i)

theorem exp_double {m m' : ℕ} (w : Fin m' → Fin m → ℂ) (hw : ∀ a i, ‖w a i‖ < 1) :
    exp (∑ a, ∑ i, NegLogOneSub (w a i)) = (∏ a, ∏ i, (1 - w a i))⁻¹ := by
  rw [exp_sum]
  simp only [exp_sum, fun a i => exp_logSeries_eq_inv_one_sub (hw a i), Finset.prod_inv_distrib]

theorem fin_eq (a b d : ℂ) : a⁻¹ * b⁻¹ / d⁻¹ = d / (a * b) := by
  rw [div_inv_eq_mul, div_eq_mul_inv, mul_inv]; ring

theorem unitary_torus_product_formula {n : ℕ} {sp : Prop} (hsp : sp) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (r : PlaceSide sp → Multiset ℂ) (y0 y1 : Fin n → ℂ)
    (h0 : ∀ k : ℕ, 1 ≤ k → ((r sF).map (· ^ k)).sum = ∑ i, y0 i ^ k)
    (h1 : ∀ k : ℕ, 1 ≤ k → ((r ⟨true, fun _ => hsp⟩).map (· ^ k)).sum = ∑ i, y1 i ^ k)
    (hy0 : ∀ i, ‖y0 i‖ < 1) (hy1 : ∀ i, ‖y1 i‖ < 1) (θ : Fin (2 * n) → ℝ) :
    LocalFactorOnLocalGroup n sp (ζ : ℂ) (cR r) (ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ)))) =
      (∏ i, ∏ j, (1 - ((ζ : ℂ) * y0 i) * (conj (ζ : ℂ) * y1 j))) /
        ((∏ a, ∏ i, (1 - ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a * ((ζ : ℂ) * y0 i))) *
          ∏ a, ∏ i, (1 - (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) a)⁻¹ * (conj (ζ : ℂ) * y1 i))) := by
  set t := ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ) with ht
  have hg := val_mk_diagonal_snocInvProd (n := n) hsp θ
  set sT : PlaceSide sp := ⟨true, fun _ => hsp⟩ with hsT
  have htr : ∀ k : ℕ, (((ζ : ℂ) • (ArtinGalois.PW.mkG n sp (diagonal t)).val.val) ^ k).trace = (ζ : ℂ) ^ k * ∑ a, t a ^ k := by
    intro k
    rw [hg, smul_pow, trace_smul, diagonal_pow, trace_diagonal, smul_eq_mul]
    rfl
  have hconj : ∀ k : ℕ, conj ((ζ : ℂ) ^ k * ∑ a, t a ^ k) = conj (ζ : ℂ) ^ k * ∑ a, (t a)⁻¹ ^ k := by
    intro k
    rw [map_mul, map_pow, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_pow, conj_one (norm_snocInvProd_torusExp θ a)]
  have hwF : ∀ a i, ‖t a * ((ζ : ℂ) * y0 i)‖ < 1 := fun a i => by
    rw [norm_mul, norm_mul, norm_snocInvProd_torusExp θ a, hζ]; simpa using hy0 i
  have hwT : ∀ a i, ‖(t a)⁻¹ * (conj (ζ : ℂ) * y1 i)‖ < 1 := fun a i => by
    rw [norm_mul, norm_mul, norm_inv, norm_snocInvProd_torusExp θ a, Complex.norm_conj, hζ]; simpa using hy1 i
  have hwQ : ∀ i j, ‖y0 i * y1 j‖ < 1 := fun i j => by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hy1 j).le) (hy0 i)
  have S1 : ∑' sk : PlaceSide sp × ℕ+, cR r sk.1 sk.2 * LocalSideVariable n sp (ζ : ℂ) sk.1 sk.2 (ArtinGalois.PW.mkG n sp (diagonal t)) =
      ∑ a, ∑ i, NegLogOneSub (t a * ((ζ : ℂ) * y0 i)) + ∑ a, ∑ i, NegLogOneSub ((t a)⁻¹ * (conj (ζ : ℂ) * y1 i)) := by
    rw [tsum_sides' _ (fun s => if s = sF then ∑ a, ∑ i, NegLogOneSub (t a * ((ζ : ℂ) * y0 i))
      else ∑ a, ∑ i, NegLogOneSub ((t a)⁻¹ * (conj (ζ : ℂ) * y1 i))) fun s => ?_]
    · rw [sum_sides_true hsp]
      simp [sF]
    · by_cases hs : s = sF
      · subst hs
        rw [if_pos rfl]
        have e : ∀ k : ℕ+, cR r sF k * LocalSideVariable n sp (ζ : ℂ) sF k (ArtinGalois.PW.mkG n sp (diagonal t)) =
            (∑ a, ∑ i, (t a * ((ζ : ℂ) * y0 i)) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          have hno : ¬ (¬sp ∧ Odd (k : ℕ)) := fun h => h.1 hsp
          have hsF : (sF : PlaceSide sp).1 = false := rfl
          unfold cR LocalSideVariable
          rw [if_pos hsp, if_neg hno, sub_zero, hsF]
          simp only [Bool.false_eq_true, if_false]
          rw [htr, h0 k k.pos, div_mul_div_comm, sqrt_mul_sqrt_k, pow_sum_mul]
        simp only [e]
        exact hasSum_double _ hwF
      · rw [if_neg hs]
        obtain ⟨b, hb⟩ := s
        cases b
        · exact absurd (Subtype.ext rfl) hs
        have e : ∀ k : ℕ+, cR r ⟨true, hb⟩ k * LocalSideVariable n sp (ζ : ℂ) ⟨true, hb⟩ k (ArtinGalois.PW.mkG n sp (diagonal t)) =
            (∑ a, ∑ i, ((t a)⁻¹ * (conj (ζ : ℂ) * y1 i)) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          have hno : ¬ (¬sp ∧ Odd (k : ℕ)) := fun h => h.1 hsp
          unfold cR LocalSideVariable
          rw [if_pos hsp, if_neg hno, sub_zero]
          simp only [if_true]
          rw [htr, hconj, show (⟨true, hb⟩ : PlaceSide sp) = sT from rfl, h1 k k.pos, div_mul_div_comm,
            sqrt_mul_sqrt_k, pow_sum_mul]
        simp only [e]
        exact hasSum_double _ hwT
  have S2 : ∑' sk : PlaceSide sp × ℕ+, cR r sk.1 sk.2 * cR r (ConjugateSide sk.1) sk.2 =
      ∑ i, ∑ j, NegLogOneSub (y0 i * y1 j) + ∑ i, ∑ j, NegLogOneSub (y1 i * y0 j) := by
    have hpb1 : ConjugateSide (sF : PlaceSide sp) = sT := by
      unfold ConjugateSide; rw [dif_pos hsp]; rfl
    have hpb2 : ConjugateSide sT = (sF : PlaceSide sp) := by
      unfold ConjugateSide; rw [dif_pos hsp]; rfl
    have hmul : ∀ (k : ℕ+) (u v : Fin n → ℂ), (∑ i, u i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ) *
        ((∑ i, v i ^ (k : ℕ)) / (Real.sqrt (k : ℕ) : ℂ)) = (∑ i, ∑ j, (u i * v j) ^ (k : ℕ)) / (k : ℕ) := by
      intro k u v
      rw [div_mul_div_comm, sqrt_mul_sqrt_k, Finset.sum_mul_sum]
      simp only [mul_pow]
    have hwQ' : ∀ i j, ‖y1 i * y0 j‖ < 1 := fun i j => by rw [mul_comm]; exact hwQ j i
    rw [tsum_sides' _ (fun s => if s = sF then ∑ i, ∑ j, NegLogOneSub (y0 i * y1 j) else ∑ i, ∑ j, NegLogOneSub (y1 i * y0 j))
      fun s => ?_]
    · rw [sum_sides_true hsp]
      simp [sF]
    · by_cases hs : s = sF
      · subst hs
        rw [if_pos rfl]
        have e : ∀ k : ℕ+, cR r sF k * cR r (ConjugateSide sF) k = (∑ i, ∑ j, (y0 i * y1 j) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          rw [hpb1]; unfold cR
          rw [h0 k k.pos, h1 k k.pos, hmul]
        simp only [e]
        exact hasSum_double (fun i j => y0 i * y1 j) hwQ
      · rw [if_neg hs]
        obtain ⟨b, hb⟩ := s
        cases b
        · exact absurd (Subtype.ext rfl) hs
        have e : ∀ k : ℕ+, cR r ⟨true, hb⟩ k * cR r (ConjugateSide ⟨true, hb⟩) k =
            (∑ i, ∑ j, (y1 i * y0 j) ^ (k : ℕ)) / (k : ℕ) := by
          intro k
          rw [show (⟨true, hb⟩ : PlaceSide sp) = sT from rfl, hpb2]; unfold cR
          rw [h0 k k.pos, h1 k k.pos, hmul]
        simp only [e]
        exact hasSum_double (fun i j => y1 i * y0 j) hwQ'
  have hsym : ∑ i, ∑ j, NegLogOneSub (y1 i * y0 j) = ∑ i, ∑ j, NegLogOneSub (y0 i * y1 j) := by
    rw [Finset.sum_comm]; simp only [mul_comm]
  have hzz : ∀ i j, ((ζ : ℂ) * y0 i) * (conj (ζ : ℂ) * y1 j) = y0 i * y1 j := by
    intro i j
    have : (ζ : ℂ) * conj (ζ : ℂ) = 1 := by rw [mul_conj, normSq_eq_norm_sq, hζ]; simp
    linear_combination (y0 i * y1 j) * this
  unfold LocalFactorOnLocalGroup
  rw [S1, S2, hsym]
  have hexp : ∑ a, ∑ i, NegLogOneSub (t a * ((ζ : ℂ) * y0 i)) + ∑ a, ∑ i, NegLogOneSub ((t a)⁻¹ * (conj (ζ : ℂ) * y1 i)) -
      (∑ i, ∑ j, NegLogOneSub (y0 i * y1 j) + ∑ i, ∑ j, NegLogOneSub (y0 i * y1 j)) / 2 =
      ∑ a, ∑ i, NegLogOneSub (t a * ((ζ : ℂ) * y0 i)) + ∑ a, ∑ i, NegLogOneSub ((t a)⁻¹ * (conj (ζ : ℂ) * y1 i)) -
      ∑ i, ∑ j, NegLogOneSub (y0 i * y1 j) := by ring
  rw [hexp, exp_sub, exp_add, exp_double _ hwF, exp_double _ hwT, exp_double _ hwQ]
  simp only [hzz]
  exact fin_eq _ _ _

end ArtinGaloisProofs.MatchedMeanOne
