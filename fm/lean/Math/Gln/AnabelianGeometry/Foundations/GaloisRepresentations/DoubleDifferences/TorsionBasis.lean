import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Defs
noncomputable section
open Classical Filter Matrix Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem exists_padic_limit_norm_sub_le_pow {l : ℕ} [Fact l.Prime] (a : ℕ → ℚ_[l]) (h : ∀ n, ‖a (n + 1) - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n) :
    ∃ L, ∀ n, ‖L - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
  have hl1 : ‖(l : ℚ_[l])‖ < 1 := (Padic.norm_p_lt_one (p := l))
  have hl0 : 0 ≤ ‖(l : ℚ_[l])‖ := norm_nonneg _
  have hb : ∀ n m, n ≤ m → ‖a m - a n‖ ≤ ‖(l : ℚ_[l])‖ ^ n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have e : a (m + 1) - a n = (a (m + 1) - a m) + (a m - a n) := by ring
      rw [e]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ ih)
      exact (h m).trans (pow_le_pow_of_le_one hl0 hl1.le hnm)
  have hc : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hl1
    exact ⟨N, fun n hn => by rw [dist_eq_norm]; exact (hb N n hn).trans_lt hN⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun n => ?_⟩
  exact le_of_tendsto ((hL.sub_const (a n)).norm) (eventually_atTop.2 ⟨n, fun m hm => hb n m hm⟩)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem levelZeroKernelFromTorsionBasis_holds (hD2 : D2) : LevelZeroKernelFromTorsionBasis := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E _Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hGc' hN hRs' hne hdis hcom hsup hψ hLa
  intro z hz
  have hsy : ∀ n, l • S'.at z (n + 1) = S'.at z n := by
    intro n
    have h := z.2
    unfold CompatibleDivisionSequences at h
    rw [AddMonoidHom.mem_ker] at h
    have h' := congrArg (fun w : ℕ → S'.C.toCe.G 1 => (w n : S'.C.toCe.Q)) h
    have h'' : l • ((z.1 (n + 1) : S'.C.toCe.G 1) : S'.C.toCe.Q) = z.1 n := by simpa [sub_eq_zero] using h'
    exact h''
  have htor : ∀ n, l ^ n • S'.at z n = 0 := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ, ← smul_smul, hsy n, ih]
  obtain ⟨hD2a, -, -⟩ := hD2 l Ω κ F' b M' k r' S'.D S'.K τ' S'.C X'
  have hex : ∀ n, ∃ x : M'.SameDiscClasses, X'.io x = S'.at z n := fun n => by
    obtain ⟨δ, -, hδ⟩ := hD2a n
    exact (hδ _ (z.1 n).2 (htor n)).2
  choose pp hpp using hex
  have hinj := X'.cls.1
  have hstep : ∀ n, l • (pp (n + 1)).1 = (pp n).1 := fun n => by
    have : l • pp (n + 1) = pp n := hinj (by rw [map_nsmul, hpp, hpp, hsy])
    exact congrArg Subtype.val this
  have hpt : ∀ n, l ^ n • (pp n).1 = 0 := fun n => by
    have : l ^ n • pp n = 0 := hinj (by rw [map_nsmul, hpp, htor, map_zero])
    exact congrArg Subtype.val this
  choose vv hvv using fun n => T'.rng (pp n).1 n (hpt n)
  have hl0 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hker : ∀ n i, ‖(l : ℚ_[l]) * vv (n + 1) i - vv n i‖ ≤ 1 := fun n => by
    have h0 : T'.b (l • vv (n + 1) - vv n) = 0 := by rw [map_sub, map_nsmul, hvv, hvv, hstep, sub_self]
    intro i
    have := (T'.ker _).1 h0 i
    simpa [nsmul_eq_mul] using this
  have hlim : ∀ i, ∃ L : ℚ_[l], ∀ n, ‖L - (l : ℚ_[l]) ^ n * vv n i‖ ≤ ‖(l : ℚ_[l])‖ ^ n := fun i =>
    exists_padic_limit_norm_sub_le_pow _ fun n => by
      have e : (l : ℚ_[l]) ^ (n + 1) * vv (n + 1) i - (l : ℚ_[l]) ^ n * vv n i =
          (l : ℚ_[l]) ^ n * ((l : ℚ_[l]) * vv (n + 1) i - vv n i) := by ring
      rw [e, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hker n i)
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  have hb : T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L) = (pp n).1 := by
    have hk : T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L - vv n) = 0 := (T'.ker _).2 fun i => by
      have e : (((l : ℚ_[l]) ^ n)⁻¹ • L - vv n) i = ((l : ℚ_[l]) ^ n)⁻¹ * (L i - (l : ℚ_[l]) ^ n * vv n i) := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [e, norm_mul, norm_inv, norm_pow]
      have hpos : 0 < ‖(l : ℚ_[l])‖ ^ n := pow_pos (norm_pos_iff.2 hl0) n
      rw [inv_mul_le_iff₀ hpos, mul_one]
      exact hL i n
    rw [map_sub, sub_eq_zero] at hk
    rw [hk, hvv]
  refine ⟨by show T'.b (((l : ℚ_[l]) ^ n)⁻¹ • L) ∈ M'.SameDiscClasses; rw [hb]; exact (pp n).2, ?_⟩
  rw [← hpp n]
  congr 1
  exact Subtype.ext hb.symm
end PadicSections.G.LocalCurveModels
