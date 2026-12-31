import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.EigenformLifting.LocalLemmas
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.FiniteComponents
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EigenformLifting
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section alg
variable {p : ℕ} [Fact p.Prime] {G V β : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ}

theorem sum_lt {ι : Type} (s : Finset ι) (a : ι → AutomorphyLiftingStatement.Ql p) {C : ℝ} (hC : 0 < C) (h : ∀ x ∈ s, ‖a x‖ < C) :
    ‖∑ x ∈ s, a x‖ < C :=
  Finset.sum_induction a (fun x => ‖x‖ < C) (fun _ _ hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy))
    (by simpa using hC) h

theorem elim (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (Φ : V →+ (G → Fin d → AutomorphyLiftingStatement.Ql p))
    (hΦ : ∀ (a : ℂ) y, Φ (a • y) = ι.symm a • Φ y) (H : β → V →ₗ[ℂ] V)
    (T : β → (G → Fin d → AutomorphyLiftingStatement.Ql p) → G → Fin d → AutomorphyLiftingStatement.Ql p) (s c : β → AutomorphyLiftingStatement.Ql p)
    (hT : ∀ b y, T b (Φ y) = s b • Φ (H b y))
    (hTsub : ∀ b (D : AutomorphyLiftingStatement.Ql p) (u v : G → Fin d → AutomorphyLiftingStatement.Ql p), T b (u - D • v) = T b u - D • T b v)
    (hcon : ∀ b (h : G → Fin d → AutomorphyLiftingStatement.Ql p) (C : ℝ), 0 < C → (∀ g r, ‖h g r‖ < C) → ∀ g r, ‖T b h g r‖ < C)
    (hc : ∀ b, ‖c b‖ ≤ 1) (f : G → Fin d → AutomorphyLiftingStatement.Ql p) (hf1 : ∃ g r, ‖f g r‖ = 1)
    (happ : ∀ b g r, ‖T b f g r - c b * f g r‖ < 1)
    (S₀ : Set V) (y₀ : V) (hy₀ : Φ y₀ = f) (hmem : y₀ ∈ Submodule.span ℂ S₀)
    (heig : ∀ y ∈ S₀, ∀ b, ∃ μ : ℂ, H b y = μ • y) :
    ∃ y ∈ S₀, y ≠ 0 ∧ ∀ b (μ : ℂ), H b y = μ • y → ‖c b - s b * ι.symm μ‖ < 1 := by
  by_contra hno
  push Not at hno
  obtain ⟨S, hS, hyS⟩ := Submodule.mem_span_finite_of_mem_span hmem
  suffices key : ∀ S : Finset V, (S : Set V) ⊆ S₀ → ∀ y ∈ Submodule.span ℂ (S : Set V), ∀ D : AutomorphyLiftingStatement.Ql p,
      (∀ g r, ‖Φ y g r - D * f g r‖ < ‖D‖) → False from
    key S hS y₀ hyS 1 fun g r => by simp [hy₀]
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ y hy D hD
    obtain ⟨g, r, hgr⟩ := hf1
    have h0 : y = 0 := by simpa using hy
    have := hD g r
    rw [h0, map_zero] at this
    simp [hgr] at this
  | insert a S ha IH =>
    intro hS y hy D hD
    rw [Finset.coe_insert, Set.insert_subset_iff] at hS
    rw [Finset.coe_insert] at hy
    by_cases a0 : a = 0
    · exact IH hS.2 y (by rwa [a0, Submodule.span_insert_zero] at hy) D hD
    obtain ⟨b, μ, hμ, norms_le_uniformBound⟩ := hno a hS.1 a0
    set l : AutomorphyLiftingStatement.Ql p := s b * ι.symm μ with hl
    let L : V →ₗ[ℂ] V := ι (s b) • (H b - μ • LinearMap.id)
    have hL : L y ∈ Submodule.span ℂ (S : Set V) := by
      show y ∈ (Submodule.span ℂ (S : Set V)).comap L
      refine Submodule.span_le.2 ?_ hy
      rintro x (rfl | hx)
      · simp [L, hμ]
      · obtain ⟨ν, hν⟩ := heig x (hS.2 hx) b
        simp only [SetLike.mem_coe, Submodule.mem_comap, L, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq,
          hν, ← sub_smul, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have hPL : Φ (L y) = T b (Φ y) - l • Φ y := by
      simp only [L, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_coe, id_eq, hΦ, map_sub, RingEquiv.symm_apply_apply,
        smul_sub, hT, smul_smul, map_mul, hl]
    refine IH hS.2 (L y) hL ((c b - l) * D) fun g r => ?_
    have hmax := norm_sub_max (hc b) norms_le_uniformBound
    have hD0 : 0 < ‖D‖ := (norm_nonneg _).trans_lt (hD g r)
    have hDD : ‖D‖ ≤ ‖(c b - l) * D‖ := by
      rw [norm_mul]; exact le_mul_of_one_le_left (norm_nonneg _) norms_le_uniformBound
    have h1 : ‖T b (Φ y - D • f) g r‖ < ‖D‖ := hcon b _ _ hD0 (fun g r => hD g r) g r
    have h2 : ‖D * (T b f g r - c b * f g r)‖ < ‖D‖ := by
      rw [norm_mul]; exact mul_lt_of_lt_one_right hD0 (happ b g r)
    have h3 : ‖l * (Φ y g r - D * f g r)‖ < ‖(c b - l) * D‖ := by
      rw [norm_mul l, norm_mul (c b - l)]
      rcases eq_or_lt_of_le (norm_nonneg l) with h | h
      · rw [← h, zero_mul]; exact mul_pos (zero_lt_one.trans_le norms_le_uniformBound) hD0
      · exact (mul_lt_mul_of_pos_left (hD g r) h).trans_le
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax) hD0.le)
    have e : Φ (L y) g r - (c b - l) * D * f g r =
        T b (Φ y - D • f) g r + (D * (T b f g r - c b * f g r) + -(l * (Φ y g r - D * f g r))) := by
      simp only [hPL, hTsub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1.trans_le hDD) ?_)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h2.trans_le hDD) (by rwa [norm_neg]))

theorem esymm_zero {R : Type} [CommSemiring R] {t : Multiset R} {j : ℕ} (h : Multiset.card t < j) : t.esymm j = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem ev_nat {k : Type} [Field k] [NumberField k] (w : Pl k) {n j : ℕ} (hj : j ≤ 2 * n + 1) :
    ∃ m, j * (2 * n + 1 - j) = 2 * m ∧
      ∀ t, UnitaryTraceFormula.ev w (2 * n + 1) j t = ((Ideal.absNorm w.asIdeal ^ m : ℕ) : ℂ) * t.esymm j := by
  have he : Even (j * (2 * n + 1 - j)) := by
    rw [Nat.even_mul]
    rcases Nat.even_or_odd j with h | h
    · exact Or.inl h
    · refine Or.inr ((Nat.even_sub hj).2 ⟨fun h2 => absurd h2 ?_, fun h2 => absurd h2 (Nat.not_even_iff_odd.2 h)⟩)
      exact Nat.not_even_iff_odd.2 ⟨n, rfl⟩
  obtain ⟨m, hm⟩ := he
  refine ⟨m, by omega, fun t => ?_⟩
  unfold UnitaryTraceFormula.ev SymplecticTransfer.qv
  rw [hm]
  congr 1
  rw [show (((m + m : ℕ) : ℂ) / 2) = (m : ℂ) by push_cast; ring, Complex.cpow_natCast]
  push_cast
  rfl

end alg

section trans
variable {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) {K : Type} [Fintype K] [DecidableEq K] {d : ℕ} (e : Fin d ≃ K)
  (Y : GL K ℂ)

def fw (v : Fin d → AutomorphyLiftingStatement.Ql p) : K → ℂ := Y.val *ᵥ fun s => ι (v (e.symm s))
def bk (V : K → ℂ) : Fin d → AutomorphyLiftingStatement.Ql p := fun r => ι.symm (((Y⁻¹).val *ᵥ V) (e r))

theorem bk_fw_cancel (v : Fin d → AutomorphyLiftingStatement.Ql p) : bk ι e Y (fw ι e Y v) = v := by
  funext r
  simp [bk, fw, Matrix.mulVec_mulVec]

theorem backwardTransport_add (V W : K → ℂ) : bk ι e Y (V + W) = bk ι e Y V + bk ι e Y W := by
  funext r; simp [bk, Matrix.mulVec_add]

theorem bk_smul_eq_symm_smul (a : ℂ) (V : K → ℂ) : bk ι e Y (a • V) = ι.symm a • bk ι e Y V := by
  funext r; simp [bk, Matrix.mulVec_smul]

theorem forwardTransport_mulVec (A : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p)) (R : Matrix K K ℂ) (h : Y.val * Matrix.reindex e e (A.map ι) = R * Y.val)
    (v : Fin d → AutomorphyLiftingStatement.Ql p) : fw ι e Y (A *ᵥ v) = R *ᵥ fw ι e Y v := by
  unfold fw
  rw [Matrix.mulVec_mulVec, ← h, ← Matrix.mulVec_mulVec]
  congr 1
  funext s
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply]
  exact Fintype.sum_equiv e _ _ fun x => by simp

end trans

theorem smooth_of_pull {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
    [StarModule k 𝔅] [FiniteDimensional k 𝔅] (Z : Fr k n 𝔅) {w : Pl k} (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w))
    (h : SymplecticTransfer.Smooth (Z.pull hw σ).π) : SymplecticTransfer.Smooth σ.π := fun v => by
  have := (h v).preimage (UnitaryBaseChange.LatticeDatumFiniteComponent.glE Z hw).symm.continuous
  convert this using 1
  ext x
  show _ = v ↔ σ.π (Z.gl hw ((UnitaryBaseChange.LatticeDatumFiniteComponent.glE Z hw).symm x)) v = v
  rw [UnitaryBaseChange.LatticeDatumFiniteComponent.gl_eq, ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
theorem lift_of (hD : SplitPlaceDecomposition) (hH : HeckeD) (hS : ConstituentSpanning) : LiftP := by
  intro k _ _ n unr so p _ ι κ l M i w₁ W₀ h₁ E dξ ξ e Y f hn hi hM hκ hp hwt hw₁ hw₁W hcw₁W hW₀ hC hf hfint hf1 hev
  set Z := UnitaryBaseChange.DefiniteFrameBoxes.conjTransposeFrame n unr so with hZ
  have hB : ∀ w : Pl k, w ∉ Z.SB := fun w => Finset.notMem_empty w
  have hs₁ : cP w₁ ≠ w₁ := (hp w₁ hw₁).1
  have hKm1 : ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2, x ∈ SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) :=
    fun x hx => ArtinGaloisProofs.UnitaryCountDimensionReduction.Km_le_Kw w₁ (2 * n + 1) 2 hx
  have hcK : ∀ (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (w : Pl k), prW w g.1 ∈ Z.K w → prW (cP w) g.1 ∈ Z.K (cP w) := fun g w hg => by
    have h := Z.K_star w g.1 hg
    have e1 : prW (cP w) (star g.1) * prW (cP w) g.1 = 1 := by
      rw [← map_mul, show star g.1 * g.1 = 1 from g.2, map_one]
    rw [eq_inv_of_mul_eq_one_right e1]
    exact inv_mem h
  have jwLev : ∀ w (x : GLv (Fin (2 * n + 1)) w), cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)) →
      IsInUnitaryLevel Z w₁ h₁ (unitaryElementAtSplitPlace Z w (hB w) x) := fun w x hw h1 h2 hx => by
    obtain ⟨dgl, doff, -, dK, -, -, -⟩ := hD k n unr so w (hB w) hn hw
    refine ⟨fun u _ _ => ?_, ?_⟩
    · by_cases e1 : u = w
      · subst e1; exact (dK x).2 hx
      by_cases e2 : u = cP w
      · subst e2; exact hcK _ _ ((dK x).2 hx)
      rw [doff x u e1 e2]; exact one_mem _
    · have h3 : w₁ ≠ cP w := fun e3 => h2 (by rw [e3]; exact (AutomorphyLiftingStatement.cPl_cPl w).symm)
      rw [doff x w₁ (Ne.symm h1) h3, map_one]; exact one_mem _
  let Φ : M.Y →+ (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → AutomorphyLiftingStatement.Ql p) := AddMonoidHom.mk' (fun y g => ξ g⁻¹ *ᵥ bk ι e Y (i y g))
    fun y z => by funext g; simp [backwardTransport_add, Matrix.mulVec_add]
  have hΦ : ∀ (a : ℂ) y, Φ (a • y) = ι.symm a • Φ y := fun a y => by
    funext g; simp [Φ, bk_smul_eq_symm_smul, Matrix.mulVec_smul]
  let F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → (∀ j, Fin (l.d j)) → ℂ := fun g => fw ι e Y (ξ g *ᵥ f g)
  have hFu : ∀ u, IsInUnitaryLevel Z w₁ h₁ u → ∀ g, F (g * u) = F g := fun u hu g => by
    show fw ι e Y _ = fw ι e Y _
    rw [hf.2 u hu g, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel_right]
  have hFr : F ∈ LinearMap.range i := by
    refine (hi.2.1 F).2 ⟨fun γ g => ?_, ?_⟩
    · show fw ι e Y _ = _
      rw [hf.1 γ g, map_mul, ← Matrix.mulVec_mulVec]
      exact forwardTransport_mulVec ι e Y _ _ (hC.rat γ) _
    · let U : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :=
        { carrier := {u | (∀ w, prW w u.1 ∈ Z.K w) ∧ Z.gl h₁ (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2}
          one_mem' := ⟨fun w => by simp, by simp⟩
          mul_mem' := fun hx hy => ⟨fun w => by simpa using mul_mem (hx.1 w) (hy.1 w), by simpa using mul_mem hx.2 hy.2⟩
          inv_mem' := fun {x} hx => ⟨fun w => by simpa using inv_mem (hx.1 w), by simpa using inv_mem hx.2⟩ }
      refine ⟨U, ?_, fun u hu g => hFu u ⟨fun w _ _ => hu.1 w, hu.2⟩ g⟩
      refine IsOpen.inter ?_ ?_
      · exact ((Z.lev Z.K (fun w => ⟨Z.K_open w, le_rfl⟩) (Filter.Eventually.of_forall fun _ => rfl)).1).preimage
          continuous_subtype_val
      · exact (ArtinGaloisProofs.UnitaryCountDimensionReduction.isOpen_congruenceSubgroup₇ w₁ (2 * n + 1) 2).preimage
          (((UnitaryBaseChange.LatticeDatumFiniteComponent.gl_cont h₁).comp (Z.cont w₁)).comp continuous_subtype_val)
  obtain ⟨y₀, hy₀⟩ := hFr
  have hy₀Φ : Φ y₀ = f := by
    funext g
    show ξ g⁻¹ *ᵥ bk ι e Y (i y₀ g) = f g
    rw [hy₀, show F g = fw ι e Y (ξ g *ᵥ f g) from rfl, bk_fw_cancel, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
      Matrix.one_mulVec]
  have hy₀T : y₀ ∈ LevelCharacterVectors Z M w₁ h₁ 2 (fun _ => 1) ⊤ := by
    refine ⟨Submodule.mem_top, fun u hu hu1 => ?_⟩
    rw [one_smul]
    refine hi.1 (funext fun g => ?_)
    rw [hi.2.2 u y₀ g, hy₀]
    exact hFu u ⟨hu, hu1⟩ g
  have hsp := hS k n unr so l M i w₁ hs₁ h₁ 2 (fun _ => 1) hn hi hM (fun g _ h _ => (mul_one 1).symm)
    ⟨0, fun g _ => rfl⟩ hy₀T
  have hJ : ∀ b : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b}, ∃ J, IsHeckeCosetRepresentatives W₀ b.1.1 b.1.2 J := fun b =>
    ArtinGaloisProofs.UnitaryCountDimensionReduction.reps_ex (ArtinGaloisProofs.UnitaryCountDimensionReduction.isCompact_integralSubgroup b.1.1 (2 * n + 1)) (ArtinGaloisProofs.UnitaryCountDimensionReduction.isOpen_integralSubgroup b.1.1 (2 * n + 1)) _
  choose J hJR using hJ
  choose c hc1 hc2 hc3 using fun b : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b} => hev b.1 (hB _) (J b) b.2 (hJR b)
  let s : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b} → AutomorphyLiftingStatement.Ql p := fun b => if b.1.1 ∈ W₀ then
    (Ideal.absNorm b.1.1.asIdeal : AutomorphyLiftingStatement.Ql p) ^ ((κ - 1) * b.1.2 * (2 * n + 1 - b.1.2) / 2) else 1
  have hint : ∀ b, ∀ x ∈ J b, ∀ r t, ‖s b * ξ (unitaryElementAtSplitPlace Z b.1.1 (hB _) x) r t‖ ≤ 1 := by
    intro b x hx r t
    obtain ⟨hbs, -, -, hbN, hb⟩ := b.2
    obtain ⟨u, hu, v, hv, ex⟩ := (hJR b).1 x hx
    by_cases hw : b.1.1 ∈ W₀
    · rw [if_pos hw] at ex
      simp only [s, if_pos hw]
      rw [ex]
      exact norm_le_one_of_mem_integers₃ (hC.w0 _ hw (hB _) _ hbN u hu v hv r t)
    · simp only [s, if_neg hw, one_mul]
      have hbp : (p : 𝓞 k) ∉ b.1.1.asIdeal := hb.resolve_right hw
      obtain ⟨-, doff, -, -, -, -, -⟩ := hD k n unr so b.1.1 (hB _) hn hbs
      rw [hC.coefficientTrivialAwayFromP _ fun w hwp => doff x w (fun e1 => hbp (e1 ▸ hwp)) (fun e1 => hbp ((prime_mem_conjPlace_iff p _).1 (e1 ▸ hwp)))]
      by_cases hrt : r = t
      · subst hrt; rw [Matrix.one_apply_eq, norm_one]
      · rw [Matrix.one_apply_ne hrt, norm_zero]; exact zero_le_one
  let H : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b} → M.Y →ₗ[ℂ] M.Y := fun b =>
    ∑ x ∈ J b, M.π (unitaryElementAtSplitPlace Z b.1.1 (hB _) x)
  have hHc : ∀ b y, H b y = HcD Z M b.1.1 (hB _) (J b) y := fun b y => by simp [H, HcD]
  have hT : ∀ b y, PadicHeckeOperator₂ Z κ W₀ ξ b.1 (hB _) (J b) (Φ y) = s b • Φ (H b y) := by
    intro b y
    funext g
    simp only [PadicHeckeOperator₂, H, LinearMap.sum_apply, map_sum, Finset.sum_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    show s b • _ = s b • (ξ g⁻¹ *ᵥ bk ι e Y (i (M.π (unitaryElementAtSplitPlace Z b.1.1 (hB _) x) y) g))
    congr 1
    show ξ _ *ᵥ (ξ _ *ᵥ _) = _
    rw [hi.2.2, Matrix.mulVec_mulVec, ← map_mul]
    congr 2
    group
  have heig : ∀ y ∈ ⋃ N ∈ {N : Submodule ℂ M.Y | ∃ σ, IsConstituentWithLocalComponents Z M N σ ∧ IsSphericalAtNonsplitPlaces Z M N}, LevelCharacterVectors Z M w₁ h₁ 2 (fun _ => 1) N,
      ∀ b, ∃ μ : ℂ, H b y = μ • y := by
    intro y hy b
    obtain ⟨N, ⟨σ, hσ, -⟩, hyN, hfix⟩ := Set.mem_iUnion₂.1 hy
    by_cases y0 : y = 0
    · exact ⟨0, by simp [y0]⟩
    obtain ⟨hbs, hb1, hb2, hbN, -⟩ := b.2
    have fixw : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup b.1.1 (Fin (2 * n + 1)), M.π (unitaryElementAtSplitPlace Z b.1.1 (hB _) x) y = y := fun x hx => by
      have h := jwLev _ x hbs hb1 hb2 hx
      rw [hfix _ h.1 h.2, one_smul]
    obtain ⟨-, -, hj⟩ := hH k n unr so l M i N σ b.1.1 (hB _) hn hi hM hσ hbs ⟨y, hyN, y0, fixw⟩
    have hj' := hj y hyN fixw b.1.2 hbN (J b)
    have hR := hJR b
    unfold IsHeckeCosetRepresentatives at hR
    rw [hHc]
    by_cases hw : b.1.1 ∈ W₀
    · rw [if_pos hw] at hR; exact ⟨_, hj'.2 hR⟩
    · rw [if_neg hw] at hR; exact ⟨_, hj'.1 hR⟩
  have hcn : ∀ b, ‖c b‖ ≤ 1 := fun b => by
    by_cases hw : b.1.1 ∈ W₀
    · exact (hc2 b hw).le
    · rw [hc1 b hw]; exact nat_norm_le _
  obtain ⟨y, hy, y0, hgood⟩ := elim ι Φ hΦ H (fun b h => PadicHeckeOperator₂ Z κ W₀ ξ b.1 (hB _) (J b) h) s c hT
    (fun b D u v => by
      funext g r
      simp only [PadicHeckeOperator₂, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring)
    (fun b h C hC0 hh g r => by
      simp only [PadicHeckeOperator₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine sum_lt _ _ hC0 fun x hx => sum_lt _ _ hC0 fun t _ => ?_
      rw [← mul_assoc, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hint b x hx r t)).trans_lt (hh _ t))
    hcn f hf1 hc3 _ y₀ hy₀Φ hsp heig
  obtain ⟨N, ⟨σ, hσ, hσA⟩, hyN, hfix⟩ := Set.mem_iUnion₂.1 hy
  have fixw : ∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1)),
      M.π (unitaryElementAtSplitPlace Z w (hB _) x) y = y := fun w hw h1 h2 x hx => by
    have h := jwLev _ x hw h1 h2 hx
    rw [hfix _ h.1 h.2, one_smul]
  have hK : ∀ w, cP w ≠ w → w ≠ w₁ → w ≠ cP w₁ → _ := fun w hw h1 h2 =>
    hH k n unr so l M i N σ w (hB _) hn hi hM hσ hw ⟨y, hyN, y0, fixw w hw h1 h2⟩
  obtain ⟨dgl, doff, dmul, -, ddec, dcomm, -⟩ := hD k n unr so w₁ h₁ hn hs₁
  have hFix : AutomorphicRepresentationsGL.Fixes (σ w₁) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2) := by
    obtain ⟨hsm, -, j, hj0, hjN, hjeq⟩ := hσ.2 w₁ h₁ hs₁
    have hjw : ∀ x v, j ((σ w₁).π x v) = M.π (unitaryElementAtSplitPlace Z w₁ h₁ x) (j v) := fun x v => by
      have h := hjeq (unitaryElementAtSplitPlace Z w₁ h₁ x) (fun u a b => doff x u a b) v
      rw [← h]
      show _ = j ((σ w₁).π (Z.gl h₁ (prW w₁ (unitaryElementAtSplitPlace Z w₁ h₁ x).1)) v)
      rw [dgl]
    let T : Set ((σ w₁).Y →ₗ[ℂ] M.Y) := {t | ∃ h : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), prW w₁ h.1 = 1 ∧ prW (cP w₁) h.1 = 1 ∧
      t = (M.π h).comp j}
    let W : Submodule ℂ M.Y := Submodule.span ℂ {z | ∃ t ∈ T, ∃ v, z = t v}
    have hWN : W = N := by
      obtain ⟨-, hNst, hNmin⟩ := hσ.1
      refine (hNmin W ?_ ?_).resolve_left fun hbot => hj0 (LinearMap.ext fun v => ?_)
      · refine Submodule.span_le.2 ?_
        rintro z ⟨t, ⟨h, -, -, rfl⟩, v, rfl⟩
        exact hNst h _ (hjN v)
      · intro g z hz
        show z ∈ W.comap (M.π g)
        refine Submodule.span_le.2 ?_ hz
        rintro z ⟨t, ⟨h, ha, hb, rfl⟩, v, rfl⟩
        obtain ⟨h', ha', hb', eg⟩ := ddec g
        refine Submodule.subset_span ⟨(M.π (h' * h)).comp j, ⟨h' * h, by simp [ha, ha'], by simp [hb, hb'], rfl⟩,
          (σ w₁).π (Z.gl h₁ (prW w₁ g.1)) v, ?_⟩
        simp only [LinearMap.comp_apply, hjw, ← Module.End.mul_apply, ← map_mul]
        conv_lhs => rw [eg]
        rw [mul_assoc, dcomm _ (h' * h) (by simp [ha, ha']) (by simp [hb, hb'])]
      · have hm : j v ∈ W := Submodule.subset_span ⟨(M.π 1).comp j, ⟨1, by simp, by simp, rfl⟩, v, by simp⟩
        simpa [hbot] using hm
    obtain ⟨v, v0, hv⟩ := fix_comp M.π (σ w₁).π
      (show SymplecticTransfer.Smooth (σ w₁).π from smooth_of_pull Z h₁ (σ w₁) hsm) (unitaryElementAtSplitPlace Z w₁ h₁) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) 2)
      (ArtinGaloisProofs.UnitaryCountDimensionReduction.isCompact_congruenceSubgroup w₁ (2 * n + 1) 2) y0
      (fun x hx => by
        rw [hfix _ (fun w a b => by rw [doff x w a b]; exact one_mem _) (by rw [dgl]; exact hx), one_smul])
      T (by
        rintro t ⟨h, ha, hb, rfl⟩ x _ v
        simp only [LinearMap.comp_apply, hjw, ← Module.End.mul_apply, ← map_mul]
        rw [dcomm x h ha hb])
      (show y ∈ W by rw [hWN]; exact hyN)
    exact ⟨v, v0, hv⟩
  refine ⟨N, σ, hσ, hσA, ⟨hFix, fun w hw h1 h2 => (hK w hw h1 h2).1⟩, ?_, fun w hw hwp j => ?_, fun w hw f' hq j j0 jN => ?_⟩
  · exact fun h₁' => ⟨y, hyN, y0, fun u hu hu1 => by rw [hfix u hu hu1, one_smul]⟩
  · have h1 : w ≠ w₁ := fun e1 => hwp (e1 ▸ hw₁)
    have h2 : w ≠ cP w₁ := fun e1 => hwp (e1 ▸ (prime_mem_conjPlace_iff p w₁).2 hw₁)
    obtain ⟨-, hcard, hj⟩ := hK w hw h1 h2
    by_cases hjN : j ≤ 2 * n + 1
    · let b : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b} := ⟨(w, j), hw, h1, h2, hjN, Or.inl hwp⟩
      have hwW : w ∉ W₀ := fun h => hwp (hW₀ w h).1
      have hR : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j) (J b) := by
        have := hJR b; unfold IsHeckeCosetRepresentatives at this; rwa [if_neg hwW] at this
      have hg := hgood b _ (((hHc b y).trans ((hj y hyN (fixw w hw h1 h2) j hjN (J b)).1 hR)))
      obtain ⟨m, -, hev'⟩ := ev_nat w hjN
      have hcard' : c b = ι.symm (UnitaryTraceFormula.ev w (2 * n + 1) j (trivialSatakeParameters n w)) := by
        rw [← card_reps w hjN hR, map_natCast]; exact hc1 b hwW
      have hs' : s b = 1 := if_neg hwW
      rw [hcard', hs', one_mul, norm_sub_rev, ← map_sub, hev', hev', ← mul_sub, map_mul, map_natCast, norm_mul,
        nat_norm_one (fun hd => hwp (mem_of_dvd w ((Fact.out : p.Prime).dvd_of_dvd_pow hd))), one_mul] at hg
      exact hg
    · push Not at hjN
      rw [esymm_zero (by rw [hcard]; exact hjN), esymm_zero (by simpa [trivialSatakeParameters] using hjN)]
      simp
  · have h1 : w ≠ w₁ := fun e1 => hw₁W (e1 ▸ hw)
    have h2 : w ≠ cP w₁ := fun e1 => hcw₁W (e1 ▸ hw)
    have hws : cP w ≠ w := (hp w (hW₀ w hw).1).1
    obtain ⟨-, -, hj⟩ := hK w hws h1 h2
    let b : {b : Pl k × ℕ // OkD (n := n) p W₀ w₁ b} := ⟨(w, j), hws, h1, h2, jN.le, Or.inr hw⟩
    have hR : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) (UnitaryTraceFormula.tk w (2 * n + 1) j)⁻¹ (J b) := by
      have := hJR b; unfold IsHeckeCosetRepresentatives at this; rwa [if_pos hw] at this
    have hg := hgood b _ ((hHc b y).trans ((hj y hyN (fixw w hws h1 h2) j jN.le (J b)).2 hR))
    have hc := hc2 b hw
    obtain ⟨m, hm, hev'⟩ := ev_nat w jN.le
    have hqn : Ideal.absNorm w.asIdeal = p ^ f' := by
      have : ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) = ((p ^ f' : ℕ) : ℝ) := by push_cast; exact hq
      exact_mod_cast this
    have hs' : s b = (p : AutomorphyLiftingStatement.Ql p) ^ (f' * ((κ - 1) * m)) := by
      show (if w ∈ W₀ then _ else _) = _
      rw [if_pos hw, hqn, Nat.cast_pow, ← pow_mul]
      congr 2
      rw [mul_assoc, hm, ← mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hs', hev', hqn, map_mul, map_natCast, ← mul_assoc, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← pow_add] at hg
    have e3 : f' * ((κ - 1) * m) + f' * m = f' * (κ * j * (2 * n + 1 - j) / 2) := by
      rw [mul_assoc κ j, hm, show κ * (2 * m) = 2 * (κ * m) by ring, Nat.mul_div_cancel_left _ two_pos]
      obtain ⟨κ', rfl⟩ : ∃ κ', κ = κ' + 1 := ⟨κ - 1, by omega⟩
      simp; ring
    rw [e3] at hg
    rw [norm_sub_rev] at hg
    rw [← sub_add_cancel ((p : AutomorphyLiftingStatement.Ql p) ^ _ * _) (c b),
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hc]; exact hg.ne), hc, max_eq_right hg.le]

end ArtinAllFieldsProofs.EigenformLifting
