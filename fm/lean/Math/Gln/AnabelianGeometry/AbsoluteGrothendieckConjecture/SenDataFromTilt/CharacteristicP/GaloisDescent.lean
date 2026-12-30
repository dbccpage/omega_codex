import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.AlmostSurjectiveTrace.Tilt

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂ Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_lift_inf_cyclotomicCharKer (H1 : Subgroup (baseGaloisGroup p)) (hH1 : IsOpen (H1 : Set (baseGaloisGroup p)))
    (K : Subgroup ↥(H1 ⊓ cyclotomicCharKer p)) (hK : IsOpen (K : Set ↥(H1 ⊓ cyclotomicCharKer p))) :
    ∃ K'' : Subgroup (baseGaloisGroup p), IsOpen (K'' : Set (baseGaloisGroup p)) ∧ K'' ≤ H1 ∧
      ∀ (x : baseGaloisGroup p) (hx : x ∈ H1 ⊓ cyclotomicCharKer p),
        x ∈ K'' ↔ (⟨x, hx⟩ : ↥(H1 ⊓ cyclotomicCharKer p)) ∈ K := by
  let M : Subgroup (baseGaloisGroup p) := H1 ⊓ cyclotomicCharKer p
  obtain ⟨t, ht, htK⟩ := isOpen_induced_iff.mp hK
  have h1t : (1 : baseGaloisGroup p) ∈ t := by
    have h : (1 : M) ∈ (K : Set M) := K.one_mem
    rw [← htK] at h
    exact h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht h1t
  set N' : Subgroup (baseGaloisGroup p) := N.toSubgroup with hN'
  have hNn : N'.Normal := N.isNormal'
  have hNt : ∀ x, x ∈ N' → x ∈ t := fun x hx => hN hx
  have hNo : IsOpen (N' : Set (baseGaloisGroup p)) := N.toOpenSubgroup.isOpen
  let K'' : Subgroup (baseGaloisGroup p) :=
    { carrier := {x | x ∈ H1 ∧ ∃ k : M, k ∈ K ∧ (k : baseGaloisGroup p)⁻¹ * x ∈ N'}
      mul_mem' := by
        rintro x y ⟨hx, k, hk, hkx⟩ ⟨hy, l, hl, hly⟩
        refine ⟨H1.mul_mem hx hy, k * l, K.mul_mem hk hl, ?_⟩
        have e : ((k * l : M) : baseGaloisGroup p)⁻¹ * (x * y) =
            ((l : baseGaloisGroup p)⁻¹ * ((k : baseGaloisGroup p)⁻¹ * x) * ((l : baseGaloisGroup p)⁻¹)⁻¹) *
              ((l : baseGaloisGroup p)⁻¹ * y) := by
          rw [Subgroup.coe_mul]; group
        rw [e]
        exact N'.mul_mem (hNn.conj_mem _ hkx _) hly
      one_mem' := ⟨H1.one_mem, 1, K.one_mem, by simpa using N'.one_mem⟩
      inv_mem' := by
        rintro x ⟨hx, k, hk, hkx⟩
        refine ⟨H1.inv_mem hx, k⁻¹, K.inv_mem hk, ?_⟩
        have e : ((k⁻¹ : M) : baseGaloisGroup p)⁻¹ * x⁻¹ =
            (k : baseGaloisGroup p) * ((k : baseGaloisGroup p)⁻¹ * x)⁻¹ * (k : baseGaloisGroup p)⁻¹ := by
          rw [Subgroup.coe_inv]; group
        rw [e]
        exact hNn.conj_mem _ (N'.inv_mem hkx) _ }
  have hle : N' ⊓ H1 ≤ K'' := fun x hx =>
    ⟨(Subgroup.mem_inf.mp hx).2, 1, K.one_mem, by simpa using (Subgroup.mem_inf.mp hx).1⟩
  have hopen : IsOpen ((N' ⊓ H1 : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) := by
    rw [Subgroup.coe_inf]; exact hNo.inter hH1
  refine ⟨K'', Subgroup.isOpen_mono hle hopen, fun x hx => hx.1, fun x hx => ⟨?_, ?_⟩⟩
  · rintro ⟨-, k, hk, hkx⟩
    have hy : (k⁻¹ * ⟨x, hx⟩ : M) ∈ K := by
      have h : (k⁻¹ * ⟨x, hx⟩ : M) ∈ Subtype.val ⁻¹' t := by
        show ((k⁻¹ * ⟨x, hx⟩ : M) : baseGaloisGroup p) ∈ t
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        exact hNt _ hkx
      rw [htK] at h
      exact h
    have e : (⟨x, hx⟩ : M) = k * (k⁻¹ * ⟨x, hx⟩) := by group
    rw [e]
    exact K.mul_mem hk hy
  · intro h
    exact ⟨(Subgroup.mem_inf.mp hx).1, ⟨x, hx⟩, h, by simpa using N'.one_mem⟩

theorem isClosed_inf_cyclotomicCharKer (H1 : Subgroup (baseGaloisGroup p)) (hH1 : IsOpen (H1 : Set (baseGaloisGroup p))) :
    IsClosed ((H1 ⊓ cyclotomicCharKer p : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) := by
  have hK : ((cyclotomicCharKer p : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p)) =
      (fun σ : baseGaloisGroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) ⁻¹' {1} := by
    ext σ
    simp [cyclotomicCharKer, MonoidHom.mem_ker, Units.val_eq_one]
  rw [Subgroup.coe_inf, hK]
  exact (Subgroup.isClosed_of_isOpen H1 hH1).inter (isClosed_singleton.preimage inertiaCyclotomicChar_cont)

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem tilt_exists_trace_eq_one_inf_cyclotomicCharKer (TD : CyclotomicTiltData p Cb) (H1 : Subgroup (baseGaloisGroup p))
    (hH1 : IsOpen (H1 : Set (baseGaloisGroup p))) (K : Subgroup ↥(H1 ⊓ cyclotomicCharKer p))
    (hK : IsOpen (K : Set ↥(H1 ⊓ cyclotomicCharKer p))) :
    ∃ α : Cb, (∀ h ∈ K, h • α = α) ∧ ‖α‖ ≤ (p : ℝ) ∧
      ∃ Q : Finset ↥(H1 ⊓ cyclotomicCharKer p),
        (∀ g : ↥(H1 ⊓ cyclotomicCharKer p), ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ K) ∧ ∑ q ∈ Q, q • α = 1 := by
  classical
  let M : Subgroup (baseGaloisGroup p) := H1 ⊓ cyclotomicCharKer p
  obtain ⟨K'', hK''o, hK''le, hK''⟩ := exists_open_subgroup_lift_inf_cyclotomicCharKer H1 hH1 K hK
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨α, hα, hαn, Q, hQ, hu, hsum⟩ := T1b_B p TD (p : ℝ) hp1 K'' H1 hK''o hK''le
  refine ⟨α, fun h hh => ?_, hαn, Q.subtype (· ∈ M), fun g => ?_, ?_⟩
  · show (h : baseGaloisGroup p) • α = α
    exact hα _ (Subgroup.mem_inf.mpr ⟨(hK'' h.1 h.2).mpr hh, (Subgroup.mem_inf.mp h.2).2⟩)
  · obtain ⟨q0, ⟨hq0, hq0g⟩, huq⟩ := hu g.1 g.2
    have hq0M : q0 ∈ M := hQ q0 hq0
    refine ⟨⟨q0, hq0M⟩, ⟨Finset.mem_subtype.mpr hq0, ?_⟩, ?_⟩
    · have hm : ((⟨q0, hq0M⟩ : M)⁻¹ * g : M) = ⟨q0⁻¹ * g.1, M.mul_mem (M.inv_mem hq0M) g.2⟩ := by
        apply Subtype.ext; simp
      rw [hm]
      exact (hK'' _ _).mp hq0g
    · rintro q ⟨hq, hqg⟩
      apply Subtype.ext
      apply huq
      refine ⟨Finset.mem_subtype.mp hq, ?_⟩
      have hm : (q⁻¹ * g : M) = ⟨(q : baseGaloisGroup p)⁻¹ * g.1, M.mul_mem (M.inv_mem q.2) g.2⟩ := by
        apply Subtype.ext; simp
      rw [hm] at hqg
      exact (hK'' _ _).mpr hqg
  · rw [← hsum]
    exact Finset.sum_subtype_of_mem (fun q : baseGaloisGroup p => q • α) (fun q hq => hQ q hq)

theorem tiltAlmostEtaleDescent_holds (TD : CyclotomicTiltData p Cb) : tiltAlmostEtaleDescent p TD := by
  intro I _ H1 U β hH1 hcoc hβ0 hpβ hU
  set M := H1 ⊓ cyclotomicCharKer p with hM
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isClosed_inf_cyclotomicCharKer H1 hH1).isCompact
  let _ : MulSemiringAction (baseGaloisGroup p) (nullColMatrix Cb I) := nullColMatrixAction (baseGaloisGroup p) TD.isom
  have hH1M : ∀ x : M, (x : baseGaloisGroup p) ∈ H1 := fun x => (Subgroup.mem_inf.mp x.2).1
  let Um : ∀ x : baseGaloisGroup p, x ∈ H1 → nullColMatrix Cb I := fun x hx => ⟨U x, (hcoc.1 x hx).1⟩
  have hUm1 : ∀ x hx, ‖Um x hx‖ ≤ 1 := fun x hx =>
    nullColMatrix_norm_le_of_forall_le _ 1 zero_le_one (fun i j => (hcoc.1 x hx).2 i j)
  have hUmc : ∀ x hx y hy, Um (x * y) (H1.mul_mem hx hy) = Um x hx * (x • Um y hy) := fun x hx y hy =>
    Subtype.ext (hcoc.2.1 x hx y hy)
  have hcont : ∀ σ₀ : M, ∀ δ > 0, ∀ᶠ σ in 𝓝 σ₀, matrixSupNorm (U σ.1 - U σ₀.1) < δ := by
    intro σ₀ δ hδ
    have h1 : ∀ᶠ τ in 𝓝[(H1 : Set (baseGaloisGroup p))] 1, matrixSupNorm (U τ - infiniteIdentityMatrix) < δ :=
      hcoc.2.2.eventually (gt_mem_nhds hδ)
    have hv : Tendsto (fun σ : M => (σ : baseGaloisGroup p)) (𝓝 1) (𝓝[(H1 : Set (baseGaloisGroup p))] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto' 1 1 rfl,
        Eventually.of_forall fun x => hH1M x⟩
    have hmul : Tendsto (fun σ : M => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
      have h := (continuous_mul_left σ₀⁻¹).tendsto σ₀
      rwa [inv_mul_cancel] at h
    filter_upwards [hmul.eventually (hv.eventually h1)] with σ hσ
    set τ : M := σ₀⁻¹ * σ with hτ
    have hστ : (σ : baseGaloisGroup p) = (σ₀ : baseGaloisGroup p) * (τ : baseGaloisGroup p) := by
      rw [hτ, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have e0 : Um σ (hH1M σ) = Um ((σ₀ : baseGaloisGroup p) * τ) (H1.mul_mem (hH1M σ₀) (hH1M τ)) :=
      Subtype.ext (by show U σ = U _; rw [hστ])
    have e1 : Um σ (hH1M σ) = Um σ₀ (hH1M σ₀) * ((σ₀ : baseGaloisGroup p) • Um τ (hH1M τ)) :=
      e0.trans (hUmc _ (hH1M σ₀) _ (hH1M τ))
    have e2 : Um σ (hH1M σ) - Um σ₀ (hH1M σ₀) =
        Um σ₀ (hH1M σ₀) * ((σ₀ : baseGaloisGroup p) • (Um τ (hH1M τ) - 1)) := by
      rw [e1, smul_sub, smul_one, mul_sub, mul_one]
    have hn : matrixSupNorm (U σ.1 - U σ₀.1) = ‖Um σ (hH1M σ) - Um σ₀ (hH1M σ₀)‖ := rfl
    have hn2 : ‖(σ₀ : baseGaloisGroup p) • (Um τ (hH1M τ) - 1)‖ = matrixSupNorm (U τ.1 - infiniteIdentityMatrix) :=
      nullColMatrixMap_norm _ _ _
    rw [hn, e2]
    calc ‖Um σ₀ (hH1M σ₀) * ((σ₀ : baseGaloisGroup p) • (Um τ (hH1M τ) - 1))‖
        ≤ ‖Um σ₀ (hH1M σ₀)‖ * ‖(σ₀ : baseGaloisGroup p) • (Um τ (hH1M τ) - 1)‖ := norm_mul_le _ _
      _ = ‖Um σ₀ (hH1M σ₀)‖ * matrixSupNorm (U τ.1 - infiniteIdentityMatrix) := by rw [hn2]
      _ ≤ 1 * matrixSupNorm (U τ.1 - infiniteIdentityMatrix) :=
          mul_le_mul_of_nonneg_right (hUm1 _ (hH1M σ₀)) (matrixSupNorm_nonneg _)
      _ < δ := by rw [one_mul]; exact hσ
  obtain ⟨B, B', hB, hB', hBB', hB'B, hBn, hUB⟩ := nullColNearOneCocycleCoboundary_thm M Cb I (p : ℝ) β
    (fun σ => U σ.1) (fun g x => TD.isom g.1 x) (fun K hK _ => tilt_exists_trace_eq_one_inf_cyclotomicCharKer TD H1 hH1 K hK)
    (fun σ => (hcoc.1 σ.1 (hH1M σ)).1) hcont
    (fun σ τ => hcoc.2.1 σ.1 (hH1M σ) τ.1 (hH1M τ))
    (fun σ => hU σ.1 (hH1M σ)) hβ0 hpβ
  refine ⟨B, B', hB, hB', hBB', hB'B, hBn, fun τ hτ => ?_⟩
  let Bm : nullColMatrix Cb I := ⟨B, hB⟩
  let B'm : nullColMatrix Cb I := ⟨B', hB'⟩
  have hτ1 : τ ∈ H1 := (Subgroup.mem_inf.mp hτ).1
  have hUτ : Um τ hτ1 = Bm * (τ • B'm) := Subtype.ext (hUB ⟨τ, hτ⟩)
  have hBB : B'm * Bm = 1 := Subtype.ext hB'B
  have key : Um τ hτ1 * (τ • Bm) = Bm := by
    rw [hUτ, mul_assoc, ← smul_mul', hBB, smul_one, mul_one]
  exact congrArg Subtype.val key

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
