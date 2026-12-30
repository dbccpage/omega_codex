import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ToralDimension.CongruenceSubgroups
set_option autoImplicit false
open Matrix LocalCorrespondence Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

def uN (N : Matrix (Fin n) (Fin n) x.K) (h : N * N = 0) : x.G n :=
  ⟨1 + N, 1 - N, by simp [mul_sub, add_mul, h], by simp [mul_add, sub_mul, h]⟩

theorem uN_mem_Kg {γ} (hγ : γ ≤ 1) {N : Matrix (Fin n) (Fin n) x.K} (h : N * N = 0) (hN : EntriesValuationLe γ N) :
    uN N h ∈ CongruenceSubgroupOfDepth₂ x n γ := by
  have h1 : EntriesValuationLe 1 N := fun i j => (hN i j).trans hγ
  refine ⟨EntriesValuationLe.one.add h1, ?_, ?_⟩
  · show EntriesValuationLe 1 (1 - N)
    rw [sub_eq_add_neg]; exact EntriesValuationLe.one.add h1.neg
  · show EntriesValuationLe γ (1 + N - 1)
    rwa [add_sub_cancel_left]

theorem conj_unipotent_mem_principalCongruenceSubgroup {t : Fin n → x.Kˣ} {N : Matrix (Fin n) (Fin n) x.K} (h : N * N = 0) (g : x.G n)
    (hg : g.val = Matrix.diagonal fun i => (t i : x.K)) (hgi : g⁻¹.val = Matrix.diagonal fun i => ((t i)⁻¹ : x.Kˣ).val)
    (m : ℕ) (hb : ∀ i j, ‖((t i)⁻¹ : x.Kˣ).val * N i j * (t j : x.K)‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ m) :
    g⁻¹ * uN N h * g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) m := by
  have e1 : (g⁻¹ * uN N h * g).val = 1 + g⁻¹.val * N * g.val := by
    show g⁻¹.val * (1 + N) * g.val = _
    rw [mul_add, mul_one, add_mul, Units.inv_mul]
  have e2 : (g⁻¹ * uN N h * g)⁻¹.val = 1 + -(g⁻¹.val * N * g.val) := by
    have : (g⁻¹ * uN N h * g)⁻¹ = g⁻¹ * (uN N h)⁻¹ * g := by group
    rw [this]
    show g⁻¹.val * (1 - N) * g.val = _
    rw [mul_sub, mul_one, sub_mul, Units.inv_mul, sub_eq_add_neg]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [e1, add_sub_cancel_left, hgi, hg, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hb i j
  · rw [e2, add_sub_cancel_left, Matrix.neg_apply, norm_neg, hgi, hg, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact hb i j

theorem fac_ne (C : Fin n → (x.Kˣ →* ℂˣ)) {t : x.G n} (ht : t ∈ BorelSubgroup₃) : fac C t ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k _ => mul_ne_zero ?_ ?_
  · unfold ArtinGalois.PrincipalSeriesJacquet.cK
    rw [dif_pos (diag_ne ht k)]
    exact Units.ne_zero _
  · rw [Ne, Complex.cpow_eq_zero_iff]
    simp [diag_ne ht k]

theorem ker_fix {C : Fin n → (x.Kˣ →* ℂˣ)} {γ : WithZero (Multiplicative ℤ)} (hγ : γ < 1)
    (L : Lvl C (CongruenceSubgroupOfDepth₂ x n γ)) (W : Submodule ℂ (x.G n → ℂ)) (hW : W ≤ ArtinGalois.PrincipalSeriesJacquet.PS C) (hst : ArtinGalois.PrincipalSeriesJacquet.Stab W) (hne : W ≠ ⊥) :
    ∃ f ∈ W, f ∈ PrincipalSeriesFixedVectors₂ C (CongruenceSubgroupOfDepth₂ x n γ) ∧ f ≠ 0 := by
  obtain ⟨f0, hf0, hf0'⟩ := W.ne_bot_iff.1 hne
  obtain ⟨g0, hg0⟩ : ∃ g, f0 g ≠ 0 := Function.ne_iff.1 hf0'
  set f := ArtinGalois.PrincipalSeriesJacquet.rr g0 f0 with hfdef
  have hfW : f ∈ W := hst g0 _ hf0
  have hf1 : f 1 ≠ 0 := by show f0 (1 * g0) ≠ 0; rwa [one_mul]
  have hf : f ∈ PSs C := principalSeries_eq C ▸ hW hfW
  obtain ⟨m, hm⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (hf.1.mem_nhds (show (1 : x.G n) ∈ {k : x.G n | ∀ g, f (g * k) = f g} from
    fun g => by rw [mul_one]))
  let t : Fin n → x.Kˣ := fun i => SymplecticTransfer.unif x.v ^ (-((m : ℤ) * (i.val : ℤ)))
  let T : x.G n := ⟨Matrix.diagonal fun i => (t i : x.K), Matrix.diagonal fun i => ((t i)⁻¹ : x.Kˣ).val,
    by rw [Matrix.diagonal_mul_diagonal]; simp, by rw [Matrix.diagonal_mul_diagonal]; simp⟩
  have hT : T ∈ BorelSubgroup₃ := Matrix.blockTriangular_diagonal _
  have step : ∀ (N : Matrix (Fin n) (Fin n) x.K) (hN2 : N * N = 0), EntriesValuationLe 1 N → (∀ i j, i ≤ j → N i j = 0) →
      ∀ g, f (g * uN N hN2 * T) = f (g * T) := by
    intro N hN2 hN hlow g
    have hb : ∀ i j, ‖((t i)⁻¹ : x.Kˣ).val * N i j * (t j : x.K)‖ ≤ (SymplecticTransfer.qv x.v)⁻¹ ^ m := fun i j => by
      by_cases hij : i ≤ j
      · rw [hlow i j hij, mul_zero, zero_mul, norm_zero]
        exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ x.v).le) _
      · have hij' : (j : ℕ) + 1 ≤ i := by simp only [Fin.le_def, not_le] at hij; omega
        have hn : ‖N i j‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.2 (hN i j)
        have hu : ((t i)⁻¹ : x.Kˣ) = SymplecticTransfer.unif x.v ^ ((m : ℤ) * (i.val : ℤ)) := by
          show (SymplecticTransfer.unif x.v ^ (-((m : ℤ) * (i.val : ℤ))))⁻¹ = _
          rw [_root_.zpow_neg, inv_inv]
        rw [norm_mul, norm_mul, hu, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow]
        refine le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le _) hn)
          (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ x.v).le _)) ?_
        rw [← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ x.v), inv_pow, ← zpow_natCast (SymplecticTransfer.qv x.v) m, ← _root_.zpow_neg]
        refine zpow_le_zpow_right₀ (SymplecticTransfer.one_lt_residueCard₇ x.v).le ?_
        nlinarith [(Int.ofNat_le.2 hij' : ((j.val + 1 : ℕ) : ℤ) ≤ (i.val : ℤ)), Int.natCast_nonneg m]
    have hs := hm _ (conj_unipotent_mem_principalCongruenceSubgroup hN2 T rfl rfl m hb) (g * T)
    rwa [show g * T * (T⁻¹ * uN N hN2 * T) = g * uN N hN2 * T by group] at hs
  have red : ∀ j : ℕ, ∀ k ∈ CongruenceSubgroupOfDepth₂ x n γ, (∀ p q : Fin n, j ≤ p.val → q < p → k.val p q = 0) → f (k * T) = f T := by
    intro j
    induction j with
    | zero =>
      intro k hk h
      have hb : k ∈ BorelSubgroup₃ := fun p q hpq => h p q (Nat.zero_le _) hpq
      rw [hf.2 k T hb, L.one k hk hb, one_mul]
    | succ j ih =>
      intro k hk h
      by_cases hj : n ≤ j
      · exact ih k hk fun p q hp _ => absurd p.2 (by omega)
      let r : Fin n := ⟨j, by omega⟩
      have hd : Valued.v (k.val r r) = 1 := by
        have h1 : Valued.v (k.val r r - 1) < 1 := (by simpa using hk.2.2 r r : Valued.v (k.val r r - 1) ≤ γ).trans_lt hγ
        rw [show k.val r r = 1 + (k.val r r - 1) by ring]
        exact Valuation.map_one_add_of_lt _ h1
      let N : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b => if a = r ∧ b < r then -(k.val r b / k.val r r) else 0
      have hN : EntriesValuationLe γ N := fun a b => by
        simp only [N, Matrix.of_apply]
        split_ifs with hab
        · rw [Valuation.map_neg, map_div₀, hd, div_one]
          have := hk.2.2 r b
          rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab.2), sub_zero] at this
          exact this
        · rw [map_zero]; exact zero_le
      have hlow : ∀ a b, a ≤ b → N a b = 0 := fun a b hab => by
        simp only [N, Matrix.of_apply]
        rw [if_neg]
        rintro ⟨rfl, h2⟩; exact absurd h2 (not_lt.2 hab)
      have hmul : ∀ (A : Matrix (Fin n) (Fin n) x.K) p q, (A * N) p q = A p r * N r q := fun A p q => by
        rw [Matrix.mul_apply, Finset.sum_eq_single r]
        · intro b _ hb
          simp [N, hb]
        · simp
      have hN2 : N * N = 0 := Matrix.ext fun p q => by
        rw [hmul, Matrix.zero_apply, show N p r = 0 by simp [N], zero_mul]
      have hk' := mul_mem hk (uN_mem_Kg hγ.le hN2 hN)
      have := ih (k * uN N hN2) hk' fun p q hp hq => by
        show (k.val * (1 + N)) p q = 0
        rw [mul_add, mul_one, Matrix.add_apply, hmul]
        rcases Nat.lt_or_ge j p.val with hjp | hjp
        · rw [h p q hjp hq, h p r hjp hjp, zero_mul, add_zero]
        · obtain rfl : p = r := Fin.ext (show p.val = j by omega)
          simp only [N, Matrix.of_apply]
          rw [if_pos ⟨trivial, hq⟩]
          have h0 : k.val r r ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hd]; exact one_ne_zero)
          field_simp
          ring
      rw [← this]
      exact (step N hN2 (fun a b => (hN a b).trans hγ.le) hlow k).symm
  have hft : f T ≠ 0 := by
    rw [← mul_one T, hf.2 T 1 hT]
    exact mul_ne_zero (fac_ne C hT) hf1
  obtain ⟨a, ha, s, w, hs, hw, rfl⟩ := avg L (stab C T _ (hW hfW))
  refine ⟨_, W.sum_mem fun g _ => W.smul_mem _ (hst g _ (hst T _ hfW)), ha, fun h => hft ?_⟩
  have h1 := congrFun h 1
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1
  calc f T = ∑ g ∈ s, w g * f T := by rw [← Finset.sum_mul, hw, one_mul]
    _ = ∑ g ∈ s, w g * ArtinGalois.PrincipalSeriesJacquet.rr g (ArtinGalois.PrincipalSeriesJacquet.rr T f) 1 := Finset.sum_congr rfl fun g hg => by
        show _ = w g * f (1 * g * T)
        rw [one_mul, red n g (hs g hg) fun p q hp _ => absurd p.2 (by omega)]
    _ = 0 := h1

end ArtinGaloisProofs.PrincipalSeriesFixedDimension
