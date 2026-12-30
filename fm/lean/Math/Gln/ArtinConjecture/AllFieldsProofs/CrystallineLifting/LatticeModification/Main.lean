import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.InvariantLattice
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Limit
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.QuadraticField

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} {s₁ : Γ p}

theorem eq_one {B : M2 (ArtinSoluble.P.BdRScalarExtension p)} (hK : ∀ i j, ∃ x, J K x = B i j) {g : Γ p} (hg : g ∈ K.fixingSubgroup)
    {W R : M2 (Qp p)}
    (h : W.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * B.map (ga g) = B * R.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))) :
    W.map al * (B.map (cp 1)).map (σD g) = B.map (cp 1) * R.map al := by
  have b1 : ∀ M : M2 (Qp p), (M.map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))).map (cp 1) = M.map al := fun M => by
    ext i j; simp only [Matrix.map_apply, component_algebraMap]
  have b2 : (B.map (ga g)).map (cp 1) = (B.map (cp 1)).map (σD g) := by
    ext i j
    obtain ⟨x, hx⟩ := hK i j
    simp only [Matrix.map_apply, component_galoisAction, one_mul, ← hx]
    have := co_mul K hg 1 x
    rwa [mul_one] at this
  simpa only [Matrix.map_mul, b1, b2] using congrArg (fun Z : M2 (ArtinSoluble.P.BdRScalarExtension p) => Z.map (cp 1)) h

theorem move (q : Quad K s₁) (k : ℤ) (hk : 0 ≤ k)
    (η : ℕ → Γ p → (Qp p)ˣ) (ηi : Γ p → (Qp p)ˣ) (c : ℕ → Γ p → Qp p) (ci : Γ p → Qp p)
    (Y : ℕ → BdR p) (Yi : BdR p)
    (hηK : ∀ n, ∀ g ∈ K.fixingSubgroup, (η n g : Qp p) ∈ K) (hcK : ∀ n, ∀ g ∈ K.fixingSubgroup, c n g ∈ K)
    (hη1 : ∀ n, ∀ g ∈ K.fixingSubgroup, ‖(η n g : Qp p)‖ ≤ 1) (hηi1 : ∀ g ∈ K.fixingSubgroup, ‖(ηi g : Qp p)‖ ≤ 1)
    (hc1 : ∀ n, ∀ g ∈ K.fixingSubgroup, ‖c n g‖ ≤ 1) (hci1 : ∀ g ∈ K.fixingSubgroup, ‖ci g‖ ≤ 1)
    (hηlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ K.fixingSubgroup, ‖(η n g : Qp p) - ηi g‖ < ε)
    (hclim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ K.fixingSubgroup, ‖c n g - ci g‖ < ε)
    (hinv : ∀ n, ∀ g ∈ K.fixingSubgroup,
      al (η n g : Qp p) * σD (s₁ * g * s₁⁻¹) (Y n) - Y n - al (c n g) ∈ Fil p (4 * k))
    (hY : ∀ m : ℕ, ∀ᶠ n in atTop, ∃ (a : Ainf p) (d : BdR p), d ∈ Fil p (4 * k) ∧
      Y n - Yi = (p : BdR p) ^ m * ai a + d)
    (hl1 : ∀ m β : ℕ, 1 ≤ m → ∃ c : ℕ, ∀ (P P' η : M2 (K ⊗[ℤ_[p]] BdR p)) (j : ℕ),
      (∀ i l, P i l ∈ F K 0 ∧ P' i l ∈ F K 0 ∧ η i l ∈ F K 0) →
      P' * P = tk K m • (1 : M2 (K ⊗[ℤ_[p]] BdR p)) →
      (∀ i l, (p : K ⊗[ℤ_[p]] BdR p) ^ β * P i l ∈ IntegralPlusFiltrationSubmodule K (3 * m) ∧
        (p : K ⊗[ℤ_[p]] BdR p) ^ β * P' i l ∈ IntegralPlusFiltrationSubmodule K (3 * m)) →
      c < j → (∀ i l, ∃ y ∈ IntegralPlusFiltrationSubmodule K (3 * m), η i l = (p : K ⊗[ℤ_[p]] BdR p) ^ j * y) →
      ∃ X : M2 (K ⊗[ℤ_[p]] BdR p),
        (∀ i l, ∃ y ∈ BB K, X i l = (p : K ⊗[ℤ_[p]] BdR p) ^ (j - c) * y) ∧
        (∀ i l, (1 + tk K (-(m : ℤ)) • X) i l ∈ BeTensorSubmodule K) ∧
        (∃ A', (∀ i l, A' i l ∈ BeTensorSubmodule K) ∧ (1 + tk K (-(m : ℤ)) • X) * A' = 1) ∧
        (∀ i l, (tk K (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tk K (-(m : ℤ)) • X))) i l ∈ F K 0) ∧
        ∃ Q' : M2 (K ⊗[ℤ_[p]] BdR p), (∀ i l, Q' i l ∈ F K 0) ∧
          tk K (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tk K (-(m : ℤ)) • X)) * Q' = 1)
    (Binf : M2 (ArtinSoluble.P.BdRScalarExtension p)) (hee : ∀ i j, Binf i j ∈ ee p)
    (hBinv : ∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ Binf * B' = 1)
    (hK : ∀ i j, ∃ x, J K x = Binf i j)
    (h0 : (∀ i j, Binf.map (cp 1) i j ∈ Fil p 0) ∧
      ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ Binf.map (cp 1) * M' = 1)
    (h1 : ∃ V : M2 (BdR p), ((∀ i j, V i j ∈ Fil p 0) ∧
      ∃ V' : M2 (BdR p), (∀ i j, V' i j ∈ Fil p 0) ∧ V * V' = 1) ∧
      Binf.map (cp s₁) = !![tt p k, -(tt p (-k) * Yi); 0, tt p (-k)] * V)
    (Rinf : Γ p → M2 (Qp p))
    (hI : ∀ g ∈ K.fixingSubgroup,
      (!![(ηi g : Qp p), ci g; 0, 1] : M2 (Qp p)).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * Binf.map (ga g) =
        Binf * (Rinf g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))) :
    ∃ (n₀ : ℕ) (B : ℕ → M2 (ArtinSoluble.P.BdRScalarExtension p)) (R : ℕ → Γ p → M2 (Qp p)),
      (∀ n, n₀ ≤ n →
        ((∀ i j, B n i j ∈ ee p) ∧ ∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ B n * B' = 1) ∧
        (∀ i j, ∃ x, J K x = B n i j) ∧
        (((∀ i j, (B n).map (cp 1) i j ∈ Fil p 0) ∧
          ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ (B n).map (cp 1) * M' = 1) ∧
        ∃ V : M2 (BdR p), ((∀ i j, V i j ∈ Fil p 0) ∧
          ∃ V' : M2 (BdR p), (∀ i j, V' i j ∈ Fil p 0) ∧ V * V' = 1) ∧
          (B n).map (cp s₁) = !![tt p k, -(tt p (-k) * Y n); 0, tt p (-k)] * V) ∧
        ∀ g ∈ K.fixingSubgroup,
          (!![(η n g : Qp p), c n g; 0, 1] : M2 (Qp p)).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * (B n).map (ga g) =
            B n * (R n g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ g ∈ K.fixingSubgroup, ∀ i j, ‖R n g i j - Rinf g i j‖ < ε := by
  classical
  obtain ⟨U, ⟨hU, U', hU', hUU⟩, hL⟩ := h1
  obtain ⟨c₀, C, hC, hb⟩ := build q k hk Yi hl1 Binf hee hBinv hK h0.2 h0.1 U hU U' hU' hUU hL
  let Pm := fun n m : ℕ => ∃ (a : Ainf p) (d : BdR p), d ∈ Fil p (4 * k) ∧ Y n - Yi = (p : BdR p) ^ m * ai a + d
  let jn := fun n => Nat.findGreatest (Pm n) n
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 (hY (c₀ + 1))
  let n₀ := max n₁ (c₀ + 1)
  have hj : ∀ n, n₀ ≤ n → c₀ < jn n ∧ Pm n (jn n) := fun n hn =>
    ⟨Nat.le_findGreatest (le_trans (le_max_right _ _) hn) (hn₁ n (le_trans (le_max_left _ _) hn)),
      Nat.findGreatest_spec (le_trans (le_max_right _ _) hn) (hn₁ n (le_trans (le_max_left _ _) hn))⟩
  have hex : ∀ n, ∃ BD : M2 (ArtinSoluble.P.BdRScalarExtension p) × M2 (BdR p), n₀ ≤ n →
      ((∀ i j, BD.1 i j ∈ ee p) ∧ ∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ BD.1 * B' = 1) ∧
      (∀ i j, ∃ x, J K x = BD.1 i j) ∧
      (((∀ i j, BD.1.map (cp 1) i j ∈ Fil p 0) ∧
        ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ BD.1.map (cp 1) * M' = 1) ∧
      ∃ V : M2 (BdR p), ((∀ i j, V i j ∈ Fil p 0) ∧
        ∃ V' : M2 (BdR p), (∀ i j, V' i j ∈ Fil p 0) ∧ V * V' = 1) ∧
        BD.1.map (cp s₁) = !![tt p k, -(tt p (-k) * Y n); 0, tt p (-k)] * V) ∧
      (∀ i j, BD.2 i j ∈ Fil p 0) ∧ BD.1.map (cp 1) = Binf.map (cp 1) * (1 + BD.2) ∧
        ∀ i l Ω, HasLeadingTerm₂ 0 (BD.2 i l) Ω → ‖Ω‖ ≤ C * ‖(p : ℂ_[p])‖ ^ jn n := fun n => by
    by_cases hn : n₀ ≤ n
    · obtain ⟨B, a1, a2, a3, a4, a5, D, a6, a7, a8⟩ := hb (Y n) (jn n) (hj n hn).1 (hj n hn).2
      exact ⟨(B, D), fun _ => ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6, a7, a8⟩⟩
    · exact ⟨(1, 1), fun h => absurd h hn⟩
  choose BD hBD using hex
  have hRex : ∀ n, ∃ R : Γ p → M2 (Qp p), n₀ ≤ n → ∀ g ∈ K.fixingSubgroup,
      (!![(η n g : Qp p), c n g; 0, 1] : M2 (Qp p)).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) * (BD n).1.map (ga g) =
        (BD n).1 * (R g).map (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p)) := fun n => by
    by_cases hn : n₀ ≤ n
    · obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, -⟩ := hBD n hn
      obtain ⟨R, hR⟩ := inv_basis q k hk (η n) (c n) (Y n) (hηK n) (hcK n) (hinv n) a1 a2 a3 a4 a5
      exact ⟨R, fun _ => hR⟩
    · exact ⟨fun _ => 0, fun h => absurd h hn⟩
  choose R hR using hRex
  refine ⟨n₀, fun n => (BD n).1, R, fun n hn =>
    ⟨(hBD n hn).1, (hBD n hn).2.1, (hBD n hn).2.2.1, hR n hn⟩, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hlim⟩ := limit h0.1 h0.2 hε
  have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast ArtinSoluble.P.toPadicComplex₂, ArtinSoluble.P.norm_toCp_eq]; exact ArtinSoluble.P.Log.norm_p_lt
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (C + 1) by positivity) hp1
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop m, hY m, hηlim δ hδ, hclim δ hδ]
    with n hn hnm hPm hηn hcn
  intro g hg i j
  obtain ⟨-, hKn, -, hD, hBn, hΩ⟩ := hBD n hn
  have hjm : m ≤ jn n := Nat.le_findGreatest hnm hPm
  have hsmall : C * ‖(p : ℂ_[p])‖ ^ jn n ≤ δ := by
    have h3 : ‖(p : ℂ_[p])‖ ^ jn n ≤ δ / (C + 1) :=
      (pow_le_pow_of_le_one (norm_nonneg _) hp1.le hjm).trans hm.le
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith [pow_nonneg (norm_nonneg (p : ℂ_[p])) (jn n)]
  refine hlim (BD n).2 g (!![(η n g : Qp p), c n g; 0, 1]) (!![(ηi g : Qp p), ci g; 0, 1]) (R n g) (Rinf g)
    ?_ ?_ ?_ hD (fun i l Ω h => (hΩ i l Ω h).trans hsmall) ?_ (eq_one hK hg (hI g hg)) i j
  · intro i l; fin_cases i <;> fin_cases l <;> simp [hη1 n g hg, hc1 n g hg]
  · intro i l; fin_cases i <;> fin_cases l <;> simp [hηi1 g hg, hci1 g hg]
  · intro i l; fin_cases i <;> fin_cases l <;> simp [(hηn g hg).le, (hcn g hg).le, hδ.le]
  · rw [← hBn]; exact eq_one hKn hg (hR n hn g hg)

end ArtinAllFieldsProofs.LatticeModification
