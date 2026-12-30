import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Bounds

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime]

theorem norm_rep {H : Subgroup (Γ p)} (hH : IsClosed (H : Set (Γ p))) {χ : Γ p → (Qp p)ˣ}
    (h : IsRepL H (dgL fun _ : Fin 1 => χ)) {g : Γ p} (hg : g ∈ H) : ‖(χ g : Qp p)‖ = 1 := by
  obtain ⟨-, hm, hc⟩ := h
  have e : ∀ a, (dgL (fun _ : Fin 1 => χ) a).val 0 0 = (χ a : Qp p) := fun a => by simp [dgL]
  have mul : ∀ a ∈ H, ∀ b ∈ H, (χ (a * b) : Qp p) = χ a * χ b := fun a ha b hb => by
    rw [← e, hm a ha b hb, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, e, e]
  have cont : ContinuousOn (fun a => (χ a : Qp p)) H := by
    simp only [← e]
    exact (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn hc
  obtain ⟨C, hC⟩ := hH.isCompact.exists_bound_of_continuousOn cont
  have one : (χ 1 : Qp p) = 1 := by
    have := mul 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_right₀ (χ 1).ne_zero).1 this.symm
  have le : ∀ a ∈ H, ‖(χ a : Qp p)‖ ≤ 1 := fun a ha => not_lt.1 fun l => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C l
    have : ∀ n : ℕ, (χ (a ^ n) : Qp p) = (χ a : Qp p) ^ n := fun n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, pow_succ, mul _ (pow_mem ha n) a ha, ih]
    have hb := hC (a ^ n) (pow_mem ha n)
    rw [this, norm_pow] at hb
    linarith
  refine le_antisymm (le g hg) ?_
  have hi := congrArg norm (mul g hg g⁻¹ (inv_mem hg))
  rw [mul_inv_cancel, one, norm_one, norm_mul] at hi
  nlinarith [le g⁻¹ (inv_mem hg), norm_nonneg (χ g : Qp p)]

def LeadingMatrix (A : Matrix (Fin 2) (Fin 2) (BdR p)) (a : Matrix (Fin 2) (Fin 2) ℂ_[p]) : Prop :=
  ∀ i l, HasLeadingTerm₂ 0 (A i l) (a i l)

variable {A B : Matrix (Fin 2) (Fin 2) (BdR p)} {a b : Matrix (Fin 2) (Fin 2) ℂ_[p]}

theorem LeadingMatrix.mul (h : LeadingMatrix A a) (h' : LeadingMatrix B b) : LeadingMatrix (A * B) (a * b) := fun i l => by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have := fun v => (h i v).mul (h' v l)
  simp only [add_zero] at this
  exact (this 0).add (this 1)

theorem LeadingMatrix.add (h : LeadingMatrix A a) (h' : LeadingMatrix B b) : LeadingMatrix (A + B) (a + b) := fun i l => (h i l).add (h' i l)

theorem LeadingMatrix.unique (h : LeadingMatrix A a) (h' : LeadingMatrix A b) : a = b := Matrix.ext fun i l => (h i l).unique (h' i l)

theorem LeadingMatrix.one : LeadingMatrix (1 : Matrix (Fin 2) (Fin 2) (BdR p)) 1 := fun i l => by
  simp only [Matrix.one_apply]; split_ifs
  · simpa using leadingTerm_tt_one (p := p) 0
  · exact hasLeadingTerm_zero

theorem LeadingMatrix.σ (h : LeadingMatrix A a) (g : Γ p) : LeadingMatrix (A.map (σD g)) (a.map (σC g)) := fun i l => by
  simpa using (h i l).σ g

theorem LeadingMatrix.al (c : Matrix (Fin 2) (Fin 2) (Qp p)) : LeadingMatrix (c.map (ArtinSoluble.P.DeRhamPeriods₂.al)) (c.map ArtinSoluble.P.toPadicComplex₂) := fun _ _ => leadingTerm_zero_al _

theorem LeadingMatrix.exists (h : ∀ i l, A i l ∈ Fil p 0) : ∃ a, LeadingMatrix A a :=
  ⟨Matrix.of fun i l => (h i l).choose, fun i l => (h i l).choose_spec⟩

section Norm
attribute [local instance] Matrix.linftyOpNormedRing

theorem entry_le (M : Matrix (Fin 2) (Fin 2) ℂ_[p]) (i l : Fin 2) : ‖M i l‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (Finset.single_le_sum (f := fun l => ‖M i l‖₊) (fun _ _ => zero_le) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun i => ∑ l, ‖M i l‖₊) (Finset.mem_univ i))

theorem norm_le_two {M : Matrix (Fin 2) (Fin 2) ℂ_[p]} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i l, ‖M i l‖ ≤ C) : ‖M‖ ≤ 2 * C := by
  obtain ⟨C, rfl⟩ : ∃ D : NNReal, (D : ℝ) = C := ⟨⟨C, hC⟩, rfl⟩
  rw [Matrix.linfty_opNorm_def, show (2 : ℝ) * C = ((2 * C : NNReal) : ℝ) by push_cast; ring, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (h i 0) (h i 1)

theorem norm_map_σ (M : Matrix (Fin 2) (Fin 2) ℂ_[p]) (g : Γ p) : ‖M.map (σC g)‖ = ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => NNReal.eq ?_
  exact norm_σC g _

theorem limit {Binf : Matrix (Fin 2) (Fin 2) (BdR p)} (hB : ∀ i l, Binf i l ∈ Fil p 0)
    (hB' : ∃ M' : Matrix (Fin 2) (Fin 2) (BdR p), (∀ i l, M' i l ∈ Fil p 0) ∧ Binf * M' = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D : Matrix (Fin 2) (Fin 2) (BdR p)) (g : Γ p) (W Winf R Rinf : Matrix (Fin 2) (Fin 2) (Qp p)),
      (∀ i l, ‖W i l‖ ≤ 1) → (∀ i l, ‖Winf i l‖ ≤ 1) → (∀ i l, ‖W i l - Winf i l‖ ≤ δ) →
      (∀ i l, D i l ∈ Fil p 0) → (∀ i l Ω, HasLeadingTerm₂ 0 (D i l) Ω → ‖Ω‖ ≤ δ) →
      W.map al * (Binf * (1 + D)).map (σD g) = (Binf * (1 + D)) * R.map al →
      Winf.map al * Binf.map (σD g) = Binf * Rinf.map al →
      ∀ i l, ‖R i l - Rinf i l‖ < ε := by
  obtain ⟨B', hB', e⟩ := hB'
  obtain ⟨b, hb⟩ := LeadingMatrix.exists hB
  obtain ⟨b', hb'⟩ := LeadingMatrix.exists hB'
  have hbb : b' * b = 1 := mul_eq_one_comm.1 ((hb.mul hb').unique (e ▸ LeadingMatrix.one))
  let Z := ‖b'‖ * ‖b‖
  have hZ : 0 ≤ Z := by positivity
  refine ⟨min (1 / 4) (ε / (24 * Z + 1)), by positivity, fun D g W Winf R Rinf hW hWi hWW hD hΩ h hi i l => ?_⟩
  set δ := min (1 / 4) (ε / (24 * Z + 1))
  have hδ0 : 0 < δ := by positivity
  obtain ⟨d, hd⟩ := LeadingMatrix.exists hD
  have hnd : ‖d‖ ≤ 2 * δ := norm_le_two hδ0.le fun i l => hΩ i l _ (hd i l)
  have hdσ : ‖(d.map (σC g))‖ ≤ 2 * δ := (norm_map_σ d g).trans_le hnd
  let w := W.map ArtinSoluble.P.toPadicComplex₂
  let wi := Winf.map ArtinSoluble.P.toPadicComplex₂
  let r := R.map ArtinSoluble.P.toPadicComplex₂
  let ri := Rinf.map ArtinSoluble.P.toPadicComplex₂
  let sb := b.map (σC g)
  have hw : ‖w‖ ≤ 2 := (norm_le_two (M := w) zero_le_one fun i l => (ArtinSoluble.P.norm_toCp_eq _).trans_le (hW i l)).trans_eq (mul_one 2)
  have hwi : ‖wi‖ ≤ 2 := (norm_le_two (M := wi) zero_le_one fun i l => (ArtinSoluble.P.norm_toCp_eq _).trans_le (hWi i l)).trans_eq (mul_one 2)
  have hww : ‖w - wi‖ ≤ 2 * δ := norm_le_two hδ0.le fun i l => by
    simpa [w, wi, ← map_sub, ArtinSoluble.P.norm_toCp_eq] using hWW i l
  have hsb : ‖sb‖ = ‖b‖ := norm_map_σ b g
  have h1 : w * (sb * (1 + d.map (σC g))) = b * (1 + d) * r := by
    have := ((LeadingMatrix.al W).mul ((hb.mul (LeadingMatrix.one.add hd)).σ g)).unique (h ▸ (hb.mul (LeadingMatrix.one.add hd)).mul (LeadingMatrix.al R))
    simpa only [Matrix.map_mul, Matrix.map_add _ (map_add (σC g)), Matrix.map_one _ (map_zero (σC g)) (map_one (σC g))] using this
  have h2 : wi * sb = b * ri := ((LeadingMatrix.al Winf).mul (hb.σ g)).unique (hi ▸ hb.mul (LeadingMatrix.al Rinf))
  have er : r + d * r = b' * (w * (sb * (1 + d.map (σC g)))) := by
    rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbb, Matrix.one_mul, Matrix.add_mul, Matrix.one_mul]
  have ei : ri = b' * (wi * sb) := by rw [h2, ← Matrix.mul_assoc, hbb, Matrix.one_mul]
  have key : r - ri = b' * ((w - wi) * sb) + b' * (w * (sb * d.map (σC g))) - d * r := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, er, ei]; noncomm_ring
  have nri : ‖ri‖ ≤ 2 * Z := by
    rw [ei]
    calc ‖b' * (wi * sb)‖ ≤ ‖b'‖ * (‖wi‖ * ‖sb‖) := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖b'‖ * (2 * ‖b‖) := by rw [hsb]; gcongr
      _ = 2 * Z := by ring
  have n1 : ‖b' * ((w - wi) * sb)‖ ≤ 2 * δ * Z := by
    calc _ ≤ ‖b'‖ * (‖w - wi‖ * ‖sb‖) := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ ‖b'‖ * (2 * δ * ‖b‖) := by rw [hsb]; gcongr
      _ = 2 * δ * Z := by ring
  have n2 : ‖b' * (w * (sb * d.map (σC g)))‖ ≤ 4 * δ * Z := by
    calc _ ≤ ‖b'‖ * (‖w‖ * (‖sb‖ * ‖d.map (σC g)‖)) := (norm_mul_le _ _).trans (by
          gcongr; exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _))
      _ ≤ ‖b'‖ * (2 * (‖b‖ * (2 * δ))) := by rw [hsb]; gcongr
      _ = 4 * δ * Z := by ring
  have n3 : ‖d * r‖ ≤ 2 * δ * (‖r - ri‖ + 2 * Z) := by
    refine (norm_mul_le _ _).trans (mul_le_mul hnd ?_ (norm_nonneg _) (by positivity))
    calc ‖r‖ = ‖(r - ri) + ri‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hΔ : ‖r - ri‖ ≤ 2 * δ * Z + 4 * δ * Z + 2 * δ * (‖r - ri‖ + 2 * Z) := by
    conv_lhs => rw [key]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)
  have hq : δ ≤ 1 / 4 := min_le_left _ _
  have : δ * (24 * Z + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hfin : ‖r - ri‖ < ε := by nlinarith [norm_nonneg (r - ri)]
  refine lt_of_eq_of_lt ?_ ((entry_le (r - ri) i l).trans_lt hfin)
  simp [r, ri, ← map_sub]

end Norm
end ArtinAllFieldsProofs.LatticeModification
