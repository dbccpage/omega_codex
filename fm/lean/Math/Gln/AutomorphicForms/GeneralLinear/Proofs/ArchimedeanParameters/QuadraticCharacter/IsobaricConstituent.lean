import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticCharacter.InducedTrivialSystem

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

open GeneralLinearForms.Proofs₂.ParameterBaseChange (ind_eq ev_of)

theorem sq_of {F : Type} [Field F] [NumberField F] (S : Finset (Pl F)) (a : Sys F) (κ : Pl F → ℂ) (ha : ∀ v ∉ S, a v = {1, κ v})
    (hκ : ∀ v, κ v = 1 ∨ κ v = -1) (h1 : RankinSelbergSquareSummable S (SatakeSystemBackground.one : Sys F)) : RankinSelbergSquareSummable S a := by
  intro s hs
  have hQ : ∀ p : PlaceExponentPair F, 0 ≤ Qp p ^ (-s) := fun p => Real.rpow_nonneg (by unfold Qp q; positivity) _
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (norm_nonneg _) (hQ p)) (fun p => ?_) ((h1 s hs).mul_left 4)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hQ p)
  unfold SatakeSystemBackground.lw
  split_ifs with hp
  · simp
  have e1 : ps 1 (SatakeSystemBackground.one : Sys F) p = 1 := by simp [ps, SatakeSystemBackground.one]
  have e2 : ‖ps 1 a p‖ ≤ 2 := by
    have : ps 1 a p = 1 + κ p.1 ^ (p.2 : ℕ) := by simp [ps, ha _ hp]
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have hk : ‖κ p.1‖ = 1 := by rcases hκ p.1 with h | h <;> simp [h]
    rw [norm_pow, hk]; norm_num
  simp only [e1, norm_mul, Complex.norm_conj, map_one, norm_one, mul_one, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  nlinarith [norm_nonneg (ps 1 a p)]

theorem fin (htr : GammaMultiplicativity.St_triv) (hG3 : RankinSelbergIntegrals.St_G3) (hcL : WhittakerExponentBound.St_cL) (hno : GodementJacquet.CuspidalSumHasNoShift) (hsq : GodementJacquet.St_sq) (htw : TwistedFormSatakeParameters)
    (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (S : Finset (Pl F)) (S' : Finset (Pl K)) (hOv : Over S S')
    (κ : Pl F → ℂ) (hκ : ∀ v, κ v = 1 ∨ κ v = -1) (hind : ∀ v ∉ S, ind K (SatakeSystemBackground.one : Sys K) v = {1, κ v})
    (r : ℕ) (f : Fin r → Form F) (x : Fin r → ℝ) (hY : ∀ v ∉ S, (⟨r, f, x⟩ : RealIsobaricSum F).HasIsobaricSatakeParameters v {1, κ v}) :
    ∃ η : Form F, η.n = 1 ∧ Par η S (SatakeSystemBackground.ch κ) := by
  have hY' : ∀ v ∉ S, ∃ b : Fin r → Multiset ℂ, (∀ i, Sat v (f i).φ (b i)) ∧
      ({1, κ v} : Multiset ℂ) = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-x i) : ℝ) := hY
  choose! b hb1 hb2 using hY'
  obtain ⟨oF, -, hoF, -⟩ := htr F
  have hx : ∀ i, x i = 0 := by
    let m : Multiset (ℝ × Sys F) := Finset.univ.val.map fun i => (-x i, fun v => b v i)
    have hev : ∀ v ∉ S, IsobaricUniqueness.ev m v = {1, κ v} := fun v hv => by
      rw [hb2 v hv]
      simp only [IsobaricUniqueness.ev, m, Multiset.bind_map]
      rfl
    have h := hno F S m (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      exact ⟨f i, fun v hv => hb1 v hv i⟩) (sq_of S _ κ hev hκ (hsq F S SatakeSystemBackground.one ⟨oF, fun v _ => hoF v⟩)) (fun v hv => by
      rw [hev v hv]
      rcases hκ v with h | h <;> simp [h])
    intro i
    have := h (-x i, fun v => b v i) (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
    simpa using this
  have hb3 : ∀ v ∉ S, ({1, κ v} : Multiset ℂ) = ∑ i, b v i := fun v hv => by
    rw [hb2 v hv]
    exact Finset.sum_congr rfl fun i _ => by simp [hx i]
  obtain ⟨v0, hv0⟩ := exists_off hG3 htr F S
  have hrk : ∑ i, (f i).n = 2 := by
    have h := congrArg Multiset.card (hb3 v0 hv0)
    rw [Multiset.card_sum] at h
    rw [Finset.sum_congr rfl fun i _ => ((hb1 v0 hv0 i).1).symm, ← h]
    rfl
  have hr : r ≤ 2 := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (f i).n) 1 (fun i _ => (f i).pos)
    simp at this
    omega
  rcases r with _ | _ | _ | r
  · simp at hrk
  · exfalso
    have ha : ∀ v ∉ S, b v 0 = {1, κ v} := fun v hv => by rw [hb3 v hv, Fin.sum_univ_one]
    obtain ⟨HF, hdF, -, hF⟩ := hG3 F (f 0) oF S (fun v => b v 0) SatakeSystemBackground.one (fun v hv => hb1 v hv 0) (fun v _ => hoF v)
    rcases hF with ⟨u, hu, -⟩ | ⟨-, hEF⟩
    · have := congrArg Multiset.card (hu v0 hv0)
      simp [SatakeSystemBackground.one, ha v0 hv0] at this
    · obtain ⟨HK, u, hdK, hneK, hEK⟩ := zeta_pole hG3 htr K S'
      refine no_pole HK HF u hdK hdF hneK fun s hs => ?_
      have h1 : GammaMultiplicativity.LR S' (SatakeSystemBackground.one : Sys K) (characterBaseChange K fun _ : Pl F => (1 : ℂ)) s (HK s / (s - 1 - u * I)) := by
        have := hEK s hs
        unfold GammaMultiplicativity.LR
        simpa [characterBaseChange, SatakeSystemBackground.one] using this
      have h2 := hcL F K S S' SatakeSystemBackground.one (fun _ => 1) s _ hOv h1
      refine HasProd.unique ?_ h2
      have h3 := hEF s hs
      have e : (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (b v.1 0) ((SatakeSystemBackground.one v.1 : Multiset ℂ).map (·⁻¹))) (qs v.1 s))⁻¹) =
          fun u : {u // u ∉ S} => (eulerFactorPolynomial (ind K (SatakeSystemBackground.one : Sys K) u.1) (1 * qs u.1 s))⁻¹ := by
        funext v
        rw [hind v.1 v.2, ha v.1 v.2]
        simp [ten, SatakeSystemBackground.one]
      rw [e] at h3
      exact h3
  · rw [Fin.sum_univ_two] at hrk
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    have h0n : (f 0).n = 1 := by omega
    have h1n : (f 1).n = 1 := by omega
    obtain ⟨g, hgn, hg⟩ := htw F (f 0) (f 1) h1n
    refine ⟨g, hgn.trans h0n, fun v hv => ?_⟩
    obtain ⟨e0, he0⟩ := Multiset.card_eq_one.1 ((hb1 v hv 0).1.trans h0n)
    obtain ⟨e1, he1⟩ := Multiset.card_eq_one.1 ((hb1 v hv 1).1.trans h1n)
    have h := hg v _ e1 (hb1 v hv 0) (he1 ▸ hb1 v hv 1)
    rw [he0] at h
    have hp := congrArg Multiset.prod (hb3 v hv)
    rw [Fin.sum_univ_two, he0, he1] at hp
    simp at hp
    show Sat v g.φ {κ v}
    rw [hp]
    simpa using h
  · omega

end GeneralLinearForms.Proofs₂.QuadraticCharacterExistence
