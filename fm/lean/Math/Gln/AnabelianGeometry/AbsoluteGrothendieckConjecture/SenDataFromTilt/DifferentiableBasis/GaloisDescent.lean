import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.GramBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.GaloisDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.ColumnMatrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.SenDataFromTilt.CharP Filter
  Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def mulNormalSubgroup (S N : Subgroup (baseGaloisGroup p)) (hN : N.Normal) : Subgroup (baseGaloisGroup p) where
  carrier := {x | ∃ s ∈ S, s⁻¹ * x ∈ N}
  mul_mem' := by
    rintro x y ⟨s, hs, hsx⟩ ⟨t, ht, hty⟩
    refine ⟨s * t, S.mul_mem hs ht, ?_⟩
    have e : (s * t)⁻¹ * (x * y) = (t⁻¹ * (s⁻¹ * x) * t⁻¹⁻¹) * (t⁻¹ * y) := by group
    rw [e]
    exact N.mul_mem (hN.conj_mem _ hsx _) hty
  one_mem' := ⟨1, S.one_mem, by simpa using N.one_mem⟩
  inv_mem' := by
    rintro x ⟨s, hs, hsx⟩
    refine ⟨s⁻¹, S.inv_mem hs, ?_⟩
    have e : s⁻¹⁻¹ * x⁻¹ = s * (s⁻¹ * x)⁻¹ * s⁻¹ := by group
    rw [e]
    exact hN.conj_mem _ (N.inv_mem hsx) _

theorem mulNormalSubgroup_mem {S N : Subgroup (baseGaloisGroup p)} {hN : N.Normal} {x : baseGaloisGroup p} :
    x ∈ mulNormalSubgroup S N hN ↔ ∃ s ∈ S, s⁻¹ * x ∈ N := Iff.rfl

theorem le_mulN (S N : Subgroup (baseGaloisGroup p)) (hN : N.Normal) : N ≤ mulNormalSubgroup S N hN :=
  fun x hx => ⟨1, S.one_mem, by simpa using hx⟩

theorem exists_trace_eq_one_inf_cyclotomicCharKer_Cp (hT1C : tateSenTraceCp p) (c1 : ℝ) (hc1 : 0 < c1) (G' : Subgroup (baseGaloisGroup p))
    (hG' : IsOpen (G' : Set (baseGaloisGroup p))) (K : Subgroup ↥(G' ⊓ cyclotomicCharKer p))
    (hK : IsOpen (K : Set ↥(G' ⊓ cyclotomicCharKer p))) (hKn : K.Normal) :
    ∃ α : ℂ_[p], (∀ h ∈ K, h • α = α) ∧ ‖α‖ ≤ (p : ℝ) ^ c1 ∧
      ∃ Q : Finset ↥(G' ⊓ cyclotomicCharKer p),
        (∀ g : ↥(G' ⊓ cyclotomicCharKer p), ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ K) ∧ ∑ q ∈ Q, q • α = 1 := by
  classical
  let M : Subgroup (baseGaloisGroup p) := G' ⊓ cyclotomicCharKer p
  obtain ⟨t, ht, htK⟩ := isOpen_induced_iff.mp hK
  have h1t : (1 : baseGaloisGroup p) ∈ t := by
    have h : (1 : M) ∈ (K : Set M) := K.one_mem
    rw [← htK] at h
    exact h
  obtain ⟨N0, hN0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ht.inter hG') ⟨h1t, G'.one_mem⟩
  set N : Subgroup (baseGaloisGroup p) := N0.toSubgroup with hNdef
  have hNn : N.Normal := N0.isNormal'
  have hNo : IsOpen (N : Set (baseGaloisGroup p)) := N0.toOpenSubgroup.isOpen
  have hNt : ∀ x, x ∈ N → x ∈ t := fun x hx => (hN0 hx).1
  have hNG : ∀ x, x ∈ N → x ∈ G' := fun x hx => (hN0 hx).2
  let Km : Subgroup (baseGaloisGroup p) := K.map M.subtype
  have hKmM : ∀ x, x ∈ Km → x ∈ M := by
    rintro x ⟨k, -, rfl⟩; exact k.2
  have hNMK : ∀ x (hx : x ∈ M), x ∈ N → (⟨x, hx⟩ : M) ∈ K := by
    intro x hx hxN
    have h : (⟨x, hx⟩ : M) ∈ Subtype.val ⁻¹' t := hNt x hxN
    rw [htK] at h; exact h
  let H1 := mulNormalSubgroup Km N hNn
  let H2 := mulNormalSubgroup M N hNn
  have hH1o : IsOpen (H1 : Set (baseGaloisGroup p)) := Subgroup.isOpen_mono (le_mulN _ _ _) hNo
  have h12 : H1 ≤ H2 := by
    rintro x ⟨s, hs, hsx⟩; exact ⟨s, hKmM s hs, hsx⟩
  have hnorm : ∀ g ∈ H2, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1 := by
    rintro g ⟨m, hm, hmg⟩ h ⟨k, hk, hkh⟩
    obtain ⟨k0, hk0, rfl⟩ := hk
    have hs : (⟨m, hm⟩ : M) * k0 * (⟨m, hm⟩ : M)⁻¹ ∈ K := hKn.conj_mem _ hk0 _
    refine ⟨m * (k0 : baseGaloisGroup p) * m⁻¹, ⟨_, hs, by simp⟩, ?_⟩
    set n := m⁻¹ * g with hn
    set n' := (k0 : baseGaloisGroup p)⁻¹ * h with hn'
    have hg : g = m * n := by rw [hn]; group
    have hh : h = (k0 : baseGaloisGroup p) * n' := by rw [hn']; group
    have e : (m * (k0 : baseGaloisGroup p) * m⁻¹)⁻¹ * (g * h * g⁻¹) =
        m * (((k0 : baseGaloisGroup p)⁻¹ * n * (k0 : baseGaloisGroup p)) * n' * n⁻¹) * m⁻¹ := by
      rw [hg, hh]; group
    rw [e]
    refine hNn.conj_mem _ ?_ m
    refine N.mul_mem (N.mul_mem ?_ hkh) (N.inv_mem hmg)
    have := hNn.conj_mem _ hmg ((k0 : baseGaloisGroup p)⁻¹)
    simpa [mul_assoc] using this
  obtain ⟨α, hα, hαn, Q, hQ, hu, hsum⟩ := hT1C c1 hc1 H1 H2 hH1o h12 hnorm
  have hH1K : ∀ x (hx : x ∈ M), x ∈ H1 ↔ (⟨x, hx⟩ : M) ∈ K := by
    intro x hx
    constructor
    · rintro ⟨s, ⟨k, hk, rfl⟩, hsx⟩
      have hxM : (k : baseGaloisGroup p)⁻¹ * x ∈ M := M.mul_mem (M.inv_mem k.2) hx
      have h2 : (⟨(k : baseGaloisGroup p)⁻¹ * x, hxM⟩ : M) ∈ K := hNMK _ hxM hsx
      have e : (⟨x, hx⟩ : M) = k * ⟨(k : baseGaloisGroup p)⁻¹ * x, hxM⟩ := by
        apply Subtype.ext; simp
      rw [e]; exact K.mul_mem hk h2
    · intro h; exact ⟨x, ⟨⟨x, hx⟩, h, rfl⟩, by simpa using N.one_mem⟩
  have hH2M : ∀ x, x ∈ cyclotomicCharKer p → x ∈ H2 → x ∈ M := by
    rintro x hx0 ⟨m, hm, hmx⟩
    have hn0 : m⁻¹ * x ∈ cyclotomicCharKer p := (cyclotomicCharKer p).mul_mem
      ((cyclotomicCharKer p).inv_mem (Subgroup.mem_inf.mp hm).2) hx0
    have hnM : m⁻¹ * x ∈ M := Subgroup.mem_inf.mpr ⟨hNG _ hmx, hn0⟩
    have e : x = m * (m⁻¹ * x) := by group
    rw [e]; exact M.mul_mem hm hnM
  have hMH2 : ∀ x, x ∈ M → x ∈ H2 := fun x hx => ⟨x, hx, by simpa using N.one_mem⟩
  refine ⟨α, fun h hh => ?_, hαn, Q.subtype (· ∈ M), fun g => ?_, ?_⟩
  · show (h : baseGaloisGroup p) • α = α
    exact hα _ (Subgroup.mem_inf.mpr ⟨(hH1K h.1 h.2).mpr hh, (Subgroup.mem_inf.mp h.2).2⟩)
  · have hgH2 : (g : baseGaloisGroup p) ∈ H2 ⊓ cyclotomicCharKer p :=
      Subgroup.mem_inf.mpr ⟨hMH2 _ g.2, (Subgroup.mem_inf.mp g.2).2⟩
    obtain ⟨q0, ⟨hq0, hq0g⟩, huq⟩ := hu g.1 hgH2
    have hq0M : q0 ∈ M := hH2M q0 (Subgroup.mem_inf.mp (hQ q0 hq0)).2
      (Subgroup.mem_inf.mp (hQ q0 hq0)).1
    refine ⟨⟨q0, hq0M⟩, ⟨Finset.mem_subtype.mpr hq0, ?_⟩, ?_⟩
    · have hm : ((⟨q0, hq0M⟩ : M)⁻¹ * g : M) = ⟨q0⁻¹ * g.1, M.mul_mem (M.inv_mem hq0M) g.2⟩ := by
        apply Subtype.ext; simp
      rw [hm]
      exact (hH1K _ _).mp hq0g
    · rintro q ⟨hq, hqg⟩
      apply Subtype.ext
      apply huq
      refine ⟨Finset.mem_subtype.mp hq, ?_⟩
      have hm : (q⁻¹ * g : M) = ⟨(q : baseGaloisGroup p)⁻¹ * g.1, M.mul_mem (M.inv_mem q.2) g.2⟩ := by
        apply Subtype.ext; simp
      rw [hm] at hqg
      exact (hH1K _ _).mpr hqg
  · rw [← hsum]
    exact Finset.sum_subtype_of_mem (fun q : baseGaloisGroup p => q • α)
      (fun q hq => hH2M q (Subgroup.mem_inf.mp (hQ q hq)).2 (Subgroup.mem_inf.mp (hQ q hq)).1)

theorem almostEtaleDescentCp_holds : almostEtaleDescentCp p := by
  intro hT1C I _ G' V ε c1 hG' hmat hcoc hlim hVε hε0 hc1 hpε
  set M := G' ⊓ cyclotomicCharKer p with hM
  have : CompactSpace M := isCompact_iff_compactSpace.mp (isClosed_inf_cyclotomicCharKer G' hG').isCompact
  have hp1 : (1 : ℝ) < (p : ℝ) ^ c1 :=
    Real.one_lt_rpow (by exact_mod_cast (Fact.out : p.Prime).one_lt) hc1
  have hε1 : ε ≤ 1 := by
    by_contra h; push_neg at h; nlinarith
  let Um : ∀ x : baseGaloisGroup p, x ∈ M → nullColMatrix ℂ_[p] I := fun x hx => ⟨V x, hmat x hx⟩
  have hUm1 : ∀ x hx, ‖Um x hx‖ ≤ 1 := by
    intro x hx
    have h1 : ‖Um x hx - 1‖ ≤ 1 := (hVε x hx).trans hε1
    have := IsUltrametricDist.norm_add_le_max (Um x hx - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h1 le_rfl)
  have hUmc : ∀ x hx y hy, Um (x * y) (M.mul_mem hx hy) = Um x hx * (czeroMatrixGaloisHom x (Um y hy)) :=
    fun x hx y hy => Subtype.ext (hcoc x hx y hy)
  have hcont : ∀ σ₀ : M, ∀ δ > 0, ∀ᶠ σ in 𝓝 σ₀, matrixSupNorm (V σ.1 - V σ₀.1) < δ := by
    intro σ₀ δ hδ
    have h1 : ∀ᶠ τ in 𝓝[(M : Set (baseGaloisGroup p))] 1, matrixSupNorm (V τ - infiniteIdentityMatrix) < δ :=
      hlim.eventually (gt_mem_nhds hδ)
    have hv : Tendsto (fun σ : M => (σ : baseGaloisGroup p)) (𝓝 1) (𝓝[(M : Set (baseGaloisGroup p))] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto' 1 1 rfl,
        Eventually.of_forall fun x => x.2⟩
    have hmul : Tendsto (fun σ : M => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
      have h := (continuous_mul_left σ₀⁻¹).tendsto σ₀
      rwa [inv_mul_cancel] at h
    filter_upwards [hmul.eventually (hv.eventually h1)] with σ hσ
    set τ : M := σ₀⁻¹ * σ with hτ
    have hστ : (σ : baseGaloisGroup p) = (σ₀ : baseGaloisGroup p) * (τ : baseGaloisGroup p) := by
      rw [hτ, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have e0 : Um σ σ.2 = Um ((σ₀ : baseGaloisGroup p) * τ) (M.mul_mem σ₀.2 τ.2) :=
      Subtype.ext (by show V σ = V _; rw [hστ])
    have e1 : Um σ σ.2 = Um σ₀ σ₀.2 * (czeroMatrixGaloisHom (σ₀ : baseGaloisGroup p) (Um τ τ.2)) :=
      e0.trans (hUmc _ σ₀.2 _ τ.2)
    have e2 : Um σ σ.2 - Um σ₀ σ₀.2 =
        Um σ₀ σ₀.2 * (czeroMatrixGaloisHom (σ₀ : baseGaloisGroup p) (Um τ τ.2 - 1)) := by
      rw [e1, map_sub, map_one, mul_sub, mul_one]
    have hn : matrixSupNorm (V σ.1 - V σ₀.1) = ‖Um σ σ.2 - Um σ₀ σ₀.2‖ := rfl
    have hn2 : ‖czeroMatrixGaloisHom (σ₀ : baseGaloisGroup p) (Um τ τ.2 - 1)‖ = matrixSupNorm (V τ.1 - infiniteIdentityMatrix) :=
      czeroMatrixGaloisHom_norm _ _
    rw [hn, e2]
    calc ‖Um σ₀ σ₀.2 * (czeroMatrixGaloisHom (σ₀ : baseGaloisGroup p) (Um τ τ.2 - 1))‖
        ≤ ‖Um σ₀ σ₀.2‖ * ‖czeroMatrixGaloisHom (σ₀ : baseGaloisGroup p) (Um τ τ.2 - 1)‖ := norm_mul_le _ _
      _ = ‖Um σ₀ σ₀.2‖ * matrixSupNorm (V τ.1 - infiniteIdentityMatrix) := by rw [hn2]
      _ ≤ 1 * matrixSupNorm (V τ.1 - infiniteIdentityMatrix) :=
          mul_le_mul_of_nonneg_right (hUm1 _ σ₀.2) (matrixSupNorm_nonneg _)
      _ < δ := by rw [one_mul]; exact hσ
  obtain ⟨B, B', hB, hB', hBB', hB'B, hBn, hUB⟩ := nullColNearOneCocycleCoboundary_thm M ℂ_[p] I ((p : ℝ) ^ c1) ε
    (fun σ => V σ.1) (fun g x => norm_baseGaloisGroup_smul p g.1 x)
    (fun K hK hKn => exists_trace_eq_one_inf_cyclotomicCharKer_Cp hT1C c1 hc1 G' hG' K hK hKn)
    (fun σ => hmat σ.1 σ.2) hcont
    (fun σ τ => hcoc σ.1 σ.2 τ.1 τ.2)
    (fun σ => hVε σ.1 σ.2) hε0 hpε
  exact ⟨B, B', hB, hB', hBB', hB'B, hBn, fun σ hσ => hUB ⟨σ, hσ⟩⟩

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
