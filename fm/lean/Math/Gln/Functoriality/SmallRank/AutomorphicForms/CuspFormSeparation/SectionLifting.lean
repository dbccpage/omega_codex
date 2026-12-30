import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.ConstantZetaIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalProperties
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SymmetricSquareGammaFactor
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E1
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem fixed_lift (hΛ : 𝔣.Jac ψ Λ) {z W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) {m : ℕ}
    (hs : ∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt a W = W) : ∃ ξ ∈ 𝔣.InducedFamilySpace z, (∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt a ξ = ξ) ∧
      ∀ a, Λ z (rt a ξ) = W a := by
  obtain ⟨η, hη, rfl⟩ := (LF.mem_whittakerModel_iff hΛ).1 hW
  have : CompactSpace (PrincipalCongruenceSubgroupGL v (Fin n) m) := isCompact_iff_compactSpace.1 (principalCongruenceSubgroupGL_compact m)
  obtain ⟨k, t, ht⟩ := LF.avg (PrincipalCongruenceSubgroupGL v (Fin n) m) (Fam.smooth_of_mem_inducedFamilySpace hη)
  have h0 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  refine ⟨(k + 1 : ℂ)⁻¹ • ∑ i, rt (t i).1 η, Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i _ => 𝔣.isRightInvariantSpace_inducedFamilySpace z _ η hη), fun a ha => by rw [rightTranslate_smul, ht a ha], fun a => ?_⟩
  have h3 : ∀ i, Λ z (rt (a * (t i).1) η) = Λ z (rt a η) := fun i => congrFun (hs _ (t i).2) a
  simp only [rightTranslate_sum, map_sum, rightTranslate_smul, map_smul, rightTranslate_rightTranslate, smul_eq_mul, h3, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [inv_mul_cancel_left₀ h0]
theorem unif_Φ {p : M.K' → Prop} (hp : ∀ᶠ k in 𝓝 1, p k) : ∃ m,
    (∀ k ∈ Kvc n v m, ∃ h : k ∈ M.K', p ⟨k, h⟩) ∧ ∀ κ ∈ Kv n v, ∃ Φ : SchwartzBruhatSpace n v,
      (∀ k : M.K', k.1 ∈ Kvc n v m → M.ω (M.s k) Φ = Φ) ∧ θ M Φ (M.lift κ) ≠ 0 := by
  obtain ⟨m₀, h₀⟩ := exists_lev M (M.ω_smooth (oS n v)) (by simp)
  obtain ⟨T, hT, hc⟩ := cover_cosets (Kvc_open (n := n) (v := v) m₀) isCompact_integralSp
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.1 (hp.and ((T.eventually_all (l := 𝓝 (1 : M.K'))).2
    fun t _ => ev_ω M (M.ω (M.lift t)⁻¹ (oS n v))))
  obtain ⟨m, hm⟩ := exists_lev M ho h1
  refine ⟨m, fun k hk => (hm k hk).imp fun _ h => (hU h).1, fun κ hκ => ?_⟩
  obtain ⟨t, ht, hj⟩ := hc κ hκ
  refine ⟨_, fun k hk => by obtain ⟨_, h⟩ := hm k.1 hk; exact (hU h).2 t ht, ?_⟩
  obtain ⟨h', e⟩ := h₀ _ (Kvc_conj (hT t ht) hj)
  have key : θ M (M.ω (M.lift t)⁻¹ (oS n v)) (M.s ⟨_, h'⟩ * M.lift t) = 1 := by
    rw [θ, ← ω_mul, mul_inv_cancel_right, e, oS_apply_zero, map_one]
  rcases M.eq_or_eq_central_mul_of_proj_eq (x := M.lift κ) (y := M.s ⟨_, h'⟩ * M.lift t)
    (by rw [map_mul, M.projSection, M.proj_lift₂, M.proj_lift₂]; group) with h | h
  · rw [h, key]; exact one_ne_zero
  · rw [h, theta_central_mul, key]; simp
def Cell (m : ℕ) (κ g : Sp n (Fv F v)) : Prop :=
  ∃ a b, ∃ κ' ∈ {κ' | κ⁻¹ * κ' ∈ Kvc n v m}, g = mS a * nS b * κ'
theorem cell_P {m} {κ g : Sp n (Fv F v)} (a b) (h : Cell m κ g) : Cell m κ (mS a * nS b * g) := by
  obtain ⟨a', b', κ', hκ, rfl⟩ := h
  obtain ⟨c, hc⟩ := P_mul a a' b b'
  exact ⟨_, c, κ', hκ, by rw [← hc]; group⟩
theorem cell_P' {m} {κ g : Sp n (Fv F v)} (a b) : Cell m κ (mS a * nS b * g) ↔ Cell m κ g :=
  ⟨fun h => by
    obtain ⟨c, hc⟩ := P_inv a b
    have := cell_P a⁻¹ c h
    rwa [← hc, inv_mul_cancel_left] at this, cell_P a b⟩
theorem cell_K {m} {κ g k : Sp n (Fv F v)} (hk : k ∈ Kvc n v m) (h : Cell m κ g) : Cell m κ (g * k) := by
  obtain ⟨a', b', κ', hκ, rfl⟩ := h
  exact ⟨a', b', κ' * k, by rw [Set.mem_ofPred_eq, ← mul_assoc]; exact mul_mem hκ hk, mul_assoc _ _ _⟩
theorem cell_K' {m} {κ g k : Sp n (Fv F v)} (hk : k ∈ Kvc n v m) : Cell m κ (g * k) ↔ Cell m κ g :=
  ⟨fun h => by simpa using cell_K (inv_mem hk) h, cell_K hk⟩
theorem lift_cell (hΛ : 𝔣.Jac ψ Λ) {z G} (hG : IsSec M (𝔣.FamilyWhittakerModel ψ z) 0 G) {m : ℕ}
    (hm : ∀ k ∈ Kvc n v m, ∃ h : k ∈ M.K', ∀ x, G (x * M.s ⟨k, h⟩) = G x) {κ} (hκ : κ ∈ Kv n v) {Φ : SchwartzBruhatSpace n v}
    (hΦ : ∀ k : M.K', k.1 ∈ Kvc n v m → M.ω (M.s k) Φ = Φ) (h0 : θ M Φ (M.lift κ) ≠ 0) :
    ∃ f : M.G → 𝔣.Fn, (∀ x, f x ∈ 𝔣.InducedFamilySpace z) ∧ (∀ x, f (M.zz * x) = -f x) ∧
      (∀ a b x, f (M.mt a * M.nt b * x) =
        (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (((n : ℂ) + 1) / 2)) • rt a (f x)) ∧
      (∀ k : M.K', k.1 ∈ Kvc n v m → ∀ x, f (x * M.s k) = f x) ∧
      ∀ x, Cell m κ (M.pr x) → ∀ a, Λ z (rt a (f x)) = G x a := by
  obtain ⟨g1, g2, g3, -⟩ := hG
  have loc : ∀ x, κ⁻¹ * M.pr x ∈ Kvc n v m → θ M Φ x ≠ 0 ∧
      (θ M Φ x)⁻¹ • G x = (θ M Φ (M.lift κ))⁻¹ • G (M.lift κ) := fun x hx => by
    obtain ⟨h, e⟩ := hm _ hx
    have e' := θ_s M Φ (M.lift κ) (hΦ ⟨_, h⟩ hx)
    rcases M.eq_or_eq_central_mul_of_proj_eq (x := x) (y := M.lift κ * M.s ⟨_, h⟩)
      (by rw [map_mul, M.projSection, M.proj_lift₂]; simp) with h | h
    · rw [h, e, e']; exact ⟨h0, rfl⟩
    · rw [h, theta_central_mul, g2, e, e']; exact ⟨neg_ne_zero.2 h0, by simp⟩
  obtain ⟨ξ, hξ, fx, hv⟩ := fixed_lift hΛ (Submodule.smul_mem _ (θ M Φ (M.lift κ))⁻¹ (g1 (M.lift κ)))
    (m := m) fun a ha => by
      have hd := norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m ha)
      have := (loc (M.mt a * M.nt 0 * M.lift κ) (by
        rw [pr_mt_mul_nt_mul, M.proj_lift₂, siegelUnipotent_zero₂, mul_one, ← mul_assoc]
        simpa using Kvc_conj (inv_mem hκ) (siegelLevi_mem_congruenceSubgroup ha))).2
      rw [θ_P, g3, hd] at this
      rw [rightTranslate_smul, ← this, smul_smul]
      have := γ_ne M a
      congr 1
      simp only [Complex.ofReal_one, Complex.one_cpow, mul_one]
      field_simp
  obtain ⟨f, h1, h2, h3, h4, -, h6⟩ := exists_sec M false 0 ξ {κ' | κ⁻¹ * κ' ∈ Kvc n v m} (PrincipalCongruenceSubgroupGL v _ m)
    (fun a ha => ⟨norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m ha), fx a ha⟩)
    (fun k hk k' hk' a b e => levi_c (b := b) (by
      have : mS a * nS b = κ * (κ⁻¹ * k' * (κ⁻¹ * k)⁻¹) * κ⁻¹ := by rw [e]; group
      rw [this]; exact Kvc_conj hκ (mul_mem hk' (inv_mem hk))))
    (Kvc n v m) (fun k hk j hj => ⟨1, one_mem _, 0, k * j, by
      rw [Set.mem_ofPred_eq, ← mul_assoc]; exact mul_mem hk hj, by simp⟩) Φ
  have h2' : ∀ a b x, f (M.mt a * M.nt b * x) =
      (M.γψ a.val.det * (‖a.val.det‖ : ℂ) ^ (((n : ℂ) + 1) / 2)) • rt a (f x) := by
    simpa [tw] using h2
  refine ⟨f, h6 _ (𝔣.isRightInvariantSpace_inducedFamilySpace z) hξ, h1, h2', fun k hk => h3 k hk (hΦ k hk), fun x ⟨a, b, k, hk, e⟩ c => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, x = M.mt a * M.nt b * y := ⟨(M.mt a * M.nt b)⁻¹ * x, by group⟩
  rw [pr_mt_mul_nt_mul, mul_right_inj] at e
  rw [← e] at hk
  obtain ⟨l0, l1⟩ := loc y hk
  rw [h2', g3, h4 y hk]
  rw [← l1] at hv
  simp only [rightTranslate_smul, rightTranslate_rightTranslate, map_smul, hv, Pi.smul_apply, rightTranslate_apply₂, smul_eq_mul, zero_add]
  rw [mul_inv_cancel_left₀ l0]
theorem lift_sec (iw : SymplecticIwasawaDecomposition n v) (hΛ : 𝔣.Jac ψ Λ) {z G} (hG : IsSec M (𝔣.FamilyWhittakerModel ψ z) 0 G) :
    ∃ f, FlatSec M 𝔣 false f ∧ wh M 𝔣 Λ false z (f z) = G := by
  obtain ⟨m, hm, hΦ⟩ := unif_Φ M (ev_f M hG.2.2.2)
  choose! Φ h1 h2 using hΦ
  choose! f f1 f2 f3 f4 f5 using fun κ hκ => lift_cell M hΛ hG hm hκ (h1 κ hκ) (h2 κ hκ)
  let r : Sp n (Fv F v) → Sp n (Fv F v) := fun g => Classical.epsilon fun κ => κ ∈ Kv n v ∧ Cell m κ g
  have hr : ∀ g, r g ∈ Kv n v ∧ Cell m (r g) g := fun g => by
    obtain ⟨a, b, k, hk, e⟩ := iw g
    exact Classical.epsilon_spec (p := fun κ => κ ∈ Kv n v ∧ Cell m κ g) ⟨k, hk, a, b, k, by simp, e⟩
  have hv : IsInducedSection M 𝔣 false z fun x => f (r (M.pr x)) x := by
    refine ⟨fun x => f1 _ (hr _).1 x, fun x => ?_, fun a b x => ?_,
      open_of_nhds M (fun x => f (r (M.pr x)) x) ?_⟩
    · simp only [map_mul, M.metaplectic_pr_zz_eq_one, one_mul, f2 _ (hr _).1]
    · have : r (mS a * nS b * M.pr x) = r (M.pr x) := by simp only [r, cell_P']
      simp only [pr_mt_mul_nt_mul, this, f3 _ (hr _).1]; rfl
    · filter_upwards [ev_K M ((Kvc_open m).mem_nhds (one_mem _))] with k hk x
      have : r (M.pr x * k.1) = r (M.pr x) := by simp only [r, cell_K' hk]
      simp only [map_mul, M.projSection, this, f4 _ (hr _).1 k hk]
  refine ⟨_, flatSec_fext iw M hv, ?_⟩
  rw [fext_apply_basePoint]
  exact funext fun x => funext (f5 _ (hr _).1 x (hr _).2)
end SymplecticTransfer.E1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E1
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem exists_zeta_eq_const_invariant_subspace (iw : SymplecticIwasawaDecomposition n v) (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1)
    {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} (hW : IsWhittakerModel₂ ψ 𝒲) (hΛ : 𝔣.Jac ψ Λ) (du : Bool) (z₀ : 𝔣.Z)
    (Q : Submodule ℂ 𝔣.Fn) (hQ : IsRightInvariantSpace Q) (hQ' : Q ≤ 𝔣.InducedFamilySpace z₀)
    (hK : ∀ J : Subgroup (GL (Fin n) (Fv F v)), IsOpen (J : Set (GL (Fin n) (Fv F v))) → J ≤ IntegralGLSubgroup v _ →
      (∀ u ∈ J, UniT u → ψ (supA u.val) = 1) → ∃ ξ ∈ Q, ∀ p : GL (Fin n) (Fv F v),
      eA n _ ᵥ* p.val = eA n _ → (p ∈ J → Λ z₀ (rt (signedDualTwist du p) ξ) = 1) ∧
        (Λ z₀ (rt (signedDualTwist du p) ξ) ≠ 0 → ∃ u, UniT u ∧ u⁻¹ * p ∈ J)) :
    ∃ W ∈ 𝒲, ∃ Φ f c, FlatSec M 𝔣 du f ∧ (∀ x, f z₀ x ∈ Q) ∧ c ≠ 0 ∧
      ∀ s : ℂ, VectorSectionZeta M 𝔣 Λ du W Φ f (fun i => z₀ i + s) = c := by
  obtain ⟨W', hW', hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW.1.2.1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  obtain ⟨W, hWm, hW1⟩ : ∃ W ∈ 𝒲, W 1 ≠ 0 := ⟨_, hW.1.1 g₀ _ hW', by simpa using hg₀⟩
  obtain ⟨m₀, hm₀⟩ := exists_Kvc (IsOpen.mem_nhds (hW.1.2.2.1 W hWm) (rightTranslate_one₃ W))
  obtain ⟨c, hcψ, -⟩ := exists_conductor ψ hc hψ
  obtain ⟨j₀, hj₀⟩ := exists_principalCongruenceSubgroupGL (ι := Fin n) (v := v)
    (U := (fun u => supA u.val) ⁻¹' {x | ‖x‖ ≤ qv v ^ c})
    (((isClopen_ball v _ (zpow_pos (residueCard_pos₃ v) c).ne').isOpen.preimage
      (continuous_superdiagonalSum.comp Units.continuous_val)).mem_nhds (by simpa using (zpow_pos (residueCard_pos₃ v) c).le))
  obtain ⟨ξ, hξQ, hk⟩ := hK (PrincipalCongruenceSubgroupGL v _ (max m₀ j₀)) (principalCongruenceSubgroupGL_open _) (principalCongruenceSubgroupGL_le₄ _)
    fun u hu _ => hcψ _ (hj₀ u (principalCongruenceSubgroupGL_anti (le_max_right _ _) hu))
  have hξ := hQ' hξQ
  obtain ⟨l, hl, hfix⟩ := exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace hξ) (max m₀ j₀ + 1)
  let Φ : SchwartzBruhatSpace n v := closedBallIndicator (eA n _) ((qv v)⁻¹ ^ l) (pow_pos (inv_residueCard_pos₂ v) l)
  obtain ⟨m₁, hm₁⟩ := exists_lev M ((M.ω_smooth Φ).inter (M.ω_smooth (oS n v))) (by simp)
  obtain ⟨f₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_section_supported_on_congruence_cell M du 0 ξ (max m₁ l)
    fun a ha => hfix a (principalCongruenceSubgroupGL_anti (le_max_right _ _) ha)
  have hv : IsInducedSection M 𝔣 du z₀ f₀ := ⟨h7 _ (𝔣.isRightInvariantSpace_inducedFamilySpace _) hξ, h1, by simpa using h2, h4⟩
  let S : Set (Sp n (Fv F v)) := {x | ∃ y ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ p ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀),
    eA n _ ᵥ* p.val = eA n _ ∧ ∃ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l, ∃ k ∈ Kvc n v (max m₁ l), x = y * (mS (p * κ) * k)}
  have So : IsOpen S := isOpen_iff_mem_nhds.2 fun x ⟨y, hy, p, hp, e, κ, hκ, k, hk, ex⟩ => by
    filter_upwards [((Kvc_open (max m₁ l)).preimage (continuous_const_mul x⁻¹)).mem_nhds
      (by simp : x ∈ _)] with x' hx'
    exact ⟨y, hy, p, hp, e, κ, hκ, k * (x⁻¹ * x'), mul_mem hk hx', by
      rw [← mul_assoc _ k, ← mul_assoc y, ← ex]; simp⟩
  have S1 : (1 : Sp n (Fv F v)) ∈ S :=
    ⟨1, one_mem _, 1, one_mem _, by simp, 1, one_mem _, 1, one_mem _, by simp⟩
  have hpk : ∀ p ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀), ∀ κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) l,
      p * κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) (max m₀ j₀) := fun p hp κ hκ => mul_mem hp (principalCongruenceSubgroupGL_anti (by omega) hκ)
  have hS : ∀ μ, ∀ k ∈ Kv n v, mS (tμ n v μ) * k ∈ S → μ = 0 := by
    rintro μ k hk ⟨y, hy, p, hp, -, κ, hκ, k', hk', e⟩
    obtain ⟨u, b, hu, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hy
    have := levi_rel (a := tμ n v μ) (b := 0) hk
      (mul_mem (siegelLevi_mem_Kv_iff.2 (principalCongruenceSubgroupGL_le₄ _ (hpk p hp κ hκ))) (Kvc_le _ hk')) (by simpa using e)
    exact iwasawa_unique UniT.one hu (one_mem _) this (by simp)
  refine ⟨W, hWm, Φ, _, (normalizedHaar (Kv n v) Set.univ).real (Subtype.val ⁻¹' S) • W 1, flatSec_fext iw M hv,
    by rw [fext_apply_basePoint]; exact h7 _ hQ hξQ, smul_ne_zero (ENNReal.toReal_ne_zero.2 ⟨((So.preimage continuous_subtype_val).measure_pos _
      ⟨1, S1⟩).ne', measure_ne_top _ _⟩) hW1, fun s => ?_⟩
  set z : 𝔣.Z := fun i => z₀ i + s with hz
  have hvz := (flatSec_fext iw M hv).1 z
  set g := wh M 𝔣 Λ du z (flatExtension iw M du z₀ f₀ z) with hg
  obtain ⟨-, -, s3, s4⟩ := sectionIntegrandEquivariance_holds M ⊤ 0 g Φ (isSec_wh_of_vSec M Λ hvz)
  replace s4 := s4 fun x u a hu => functional_rt_twd_uniT_mul hΛ du (hvz.1 x) hu a
  have IN : ∀ y ∈ unipotentRadicalSp (wtB n) (Fv F v), ∀ x, W (y * x) * wPhi M Φ g (y * x) = W x * wPhi M Φ g x := by
    intro y hy x
    rw [hW.2 W hWm y hy, s4 y hy]
    have := Circle.coe_ne_zero (ψ (genericCharacterArg 2⁻¹ y))
    field_simp
  have IA : ∀ a, ∀ k ∈ Kvc n v (max m₁ l), W (mS a * k) * wPhi M Φ g (mS a * k) = W (mS a) *
      ((‖a.val.det‖ : ℂ) ^ (0 + 1 + (n : ℂ) / 2) * Φ.1 (eA n _ ᵥ* a.val) *
        ((‖(signedDualTwist du a).val.det‖ : ℂ) ^ s * Λ z₀ (rt (signedDualTwist du a) ξ))) := by
    intro a k hk
    obtain ⟨hk', e1, e2⟩ := hm₁ k (Kvc_anti (le_max_left _ _) hk)
    have e3 := h3 ⟨k, hk'⟩ hk e2 1
    rw [one_mul, h5] at e3
    have e4 := s3 a (M.s ⟨k, hk'⟩)
    rw [M.projSection, e1] at e4
    rw [← rightTranslate_apply₂ k W, hm₀ k (Kvc_anti (by omega) hk), e4]
    congr 2
    rw [← hΛ.2.2 z₀ s _ (𝔣.isRightInvariantSpace_inducedFamilySpace _ (signedDualTwist du a) _ hξ), ← smul_eq_mul, ← map_smul]
    simp only [hg, wh]
    congr 1
    ext1 x
    have : z - z₀ = fun _ => s := by ext; simp [hz]
    simp only [rightTranslate_apply₂, flatExtension, M.projSection, iwasawaBlockExponent_of_mem_maximalCompact iw _ du (Kvc_le _ hk), e3, this, monomial_blockExponent_const, cpow_det_mul,
      Pi.smul_apply, smul_smul, mul_comm]
  rw [VectorSectionZeta, Zeta]
  refine iwasawaIntegral_ind (I := fun x => W x * wPhi M Φ g x) So hS ?_ fun x hx => ?_
  · rintro _ ⟨y, hy, p, hp, e, κ, hκ, k, hk', rfl⟩
    have hK := hpk p hp κ hκ
    have e1 := congrFun (hm₀ _ (siegelLevi_mem_congruenceSubgroup (principalCongruenceSubgroupGL_anti (le_max_left _ _) hK))) 1
    rw [rightTranslate_apply₂, one_mul] at e1
    rw [IN y hy, IA _ k hk', e1, norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ _ hK), norm_det_integralGLSubgroup (twd_mem_integralGL₂ du (principalCongruenceSubgroupGL_le₄ _ hK)),
      signedDualTwist_mul, rightTranslate_mul₂, hfix _ (tw_c du hκ), (hk p e).1 hp, Units.val_mul, ← vecMul_vecMul, e, closedBallIndicator_apply,
      if_pos (row_c hκ)]
    simp
  · obtain ⟨a, b, k, hk', e⟩ := h6 (M.lift x) fun h => hx (by
      have : flatExtension iw M du z₀ f₀ z (M.lift x) = 0 := funext fun g => by simp [flatExtension, h]
      simp [wPhi, hg, wh, this])
    rw [M.proj_lift₂, siegelLevi_mul_siegelUnipotent, mul_assoc] at e
    rw [e, IN _ (siegelUnipotent_mem_unipotentRadical_wtB _), IA a k hk'] at hx
    simp only [ne_eq, mul_eq_zero, not_or] at hx
    obtain ⟨-, ⟨-, hΦ⟩, -, hL⟩ := hx
    obtain ⟨κ, hκ, eκ⟩ := exists_row hn (by omega : 0 < l) (r := eA n _ ᵥ* a.val) (by
      by_contra h; exact hΦ (if_neg h))
    have ep : eA n _ ᵥ* (a * κ⁻¹).val = eA n _ := by
      rw [Units.val_mul, ← vecMul_vecMul, ← eκ, vecMul_vecMul]; simp
    obtain ⟨u, hu, hp⟩ := (hk _ ep).2 (by
      rwa [← hfix _ (tw_c du hκ), ← rightTranslate_mul₂, ← signedDualTwist_mul, inv_mul_cancel_right])
    refine ⟨_, mul_mem (siegelUnipotent_mem_unipotentRadical_wtB (symCongruence a.val b)) (siegelLevi_mem_unipotentRadical_wtB_iff.2 hu), _, hp, ?_, κ, hκ, k, hk', ?_⟩
    · rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul hu.inv, ep]
    · rw [e, mul_assoc, ← mul_assoc (mS u), ← siegelLevi_mul]; simp [mul_assoc]
def whL (Λ : 𝔣.Lam) (z : 𝔣.Z) : 𝔣.Fn →ₗ[ℂ] (GL (Fin n) (Fv F v) → ℂ) where
  toFun ξ a := Λ z (rt a ξ)
  map_add' _ _ := by funext a; simp [rightTranslate_add]
  map_smul' _ _ := by funext a; simp [rightTranslate_smul]
theorem exists_flat_section_zeta_eq_const (iw : SymplecticIwasawaDecomposition n v) (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1) (hK : KirillovRestrictionOnto n ψ)
    {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} (hW : IsWhittakerModel₂ ψ 𝒲) (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z)
    {P} (hP : P ≤ 𝔣.FamilyWhittakerModel ψ z) (h0 : P ≠ ⊥) (hR : IsRightInvariantSpace P) : ∃ W ∈ 𝒲, ∃ Φ f c, FlatSec M 𝔣 false f ∧
    (∀ x, wh M 𝔣 Λ false z (f z) x ∈ P) ∧ c ≠ 0 ∧
      ∀ s : ℂ, VectorSectionZeta M 𝔣 Λ false W Φ f (fun i => z i + s) = c := by
  obtain ⟨W, h1, Φ, f, c, h2, h3, h4⟩ := exists_zeta_eq_const_invariant_subspace M iw hn hc hψ hW hΛ false z (𝔣.InducedFamilySpace z ⊓ P.comap (whL Λ z))
    (fun a ξ hξ => ⟨𝔣.isRightInvariantSpace_inducedFamilySpace z a ξ hξ.1, by
      have : whL Λ z (rt a ξ) = rt a (whL Λ z ξ) := funext fun b => congrArg (Λ z) (rightTranslate_rightTranslate b a ξ)
      rw [SetLike.mem_coe, Submodule.mem_comap, this]; exact hR a _ hξ.2⟩) inf_le_left
    fun J a b d => by
      obtain ⟨W, hW, h⟩ := hK P h0 hR (fun W hW => Fam.fSmooth_of_mem_whittakerModel (hP hW))
        (fun W hW => Fam.isWhittakerFunctionGL_of_mem_WM (hP hW)) J a b d
      obtain ⟨ξ, hξ, rfl⟩ := (LF.mem_whittakerModel_iff hΛ).1 (hP hW)
      exact ⟨ξ, ⟨hξ, hW⟩, h⟩
  exact ⟨W, h1, Φ, f, c, h2, fun x => (h3 x).2, h4⟩
end SymplecticTransfer.E1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E1
open AdelicSymplecticBasics
open LA LocalZetaIntegrals LocalFactorsTheory
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 𝔤 : Fam n v} {Λ : 𝔣.Lam} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {θ : ℝ}
theorem flat_lin (iw : SymplecticIwasawaDecomposition n v) (hΛ : 𝔣.Jac ψ Λ) {du f} (hf : FlatSec M 𝔣 du f) (z : 𝔣.Z) (s : ℂ) (x a) :
    Λ (fun i => z i + s) (rt a (f (fun i => z i + s) x)) =
      (‖(a * tw du (aI iw (M.pr x))).val.det‖ : ℂ) ^ s * Λ z (rt a (f z x)) := by
  rw [← hΛ.2.2 z s _ (𝔣.isRightInvariantSpace_inducedFamilySpace _ a _ ((hf.1 z).1 x)), ← smul_eq_mul, ← map_smul]
  congr 1
  ext1 g
  have e : (fun i => z i + s) - z = fun _ => s := by ext; simp
  have := congrFun (congrFun (congrFun (flatSec_eq iw M hf z) fun i => z i + s) x) (g * a)
  rw [rightTranslate_apply₂, this]
  simp only [flatExtension, IwasawaBlockExponent, e, monomial_blockExponent_const, Pi.smul_apply, rightTranslate_apply₂, smul_smul]
  rw [mul_assoc, cpow_det_mul, mul_comm]
theorem far {σ : Type} [Fintype σ] (z : σ → ℂ) (Y : ℝ) : ∃ X : ℝ, ∀ s : ℂ,
    (X < 1 * s.re → ∀ i, Y < (z i + s).re) ∧ (X < -1 * s.re → ∀ i, Y < (-(z i + s)).re) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => |(z i).re|).bddAbove
  refine ⟨C + Y, fun s => ⟨fun h i => ?_, fun h i => ?_⟩⟩ <;>
  · have := abs_le.1 (hC ⟨i, rfl⟩)
    simp only [Complex.add_re, Complex.neg_re]
    linarith [this.1, this.2]
theorem cancel1 {A f g : ℂ → ℂ} (hA : Differentiable ℂ A) (h0 : ∃ s, A s ≠ 0) (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ s, A s * f s = A s * g s) (s) : f s = g s := by
  by_contra hs
  exact LF.mul_ne hA (hf.sub hg) h0 ⟨s, sub_ne_zero.2 hs⟩ (funext fun s => by simp [mul_sub, h])
theorem pqM (C : Ctx M 𝒲 Λ θ) {κ : Type} (s : Finset κ) {ρ : κ → 𝔣.Z → ℂ} {g : κ → _}
    (h : ∀ l, Laurent (qv v) (ρ l) ∧ FlatSec M 𝔣 true (g l)) {W} (hW : W ∈ 𝒲) (Φ) :
    ∃ P Q, Laurent (qv v) P ∧ Laurent (qv v) Q ∧ ∀ z, -z ∈ shiftedOrthantTubeDomain _ θ → Q z ≠ 0 ∧
      (∑ l ∈ s, ρ l z * VectorSectionZeta M 𝔣 Λ true W Φ (g l) z) * Q z = P z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, _, Laurent.const 0, Laurent.const 1, fun _ _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨P, Q, hP, hQ, e⟩ := ih
    obtain ⟨-, -, P', Q', hP', hQ', e'⟩ := C.za true W hW Φ _ (h i).2
    have hq := one_lt_residueCard₇ v
    refine ⟨_, _, (((h i).1.mul (LC.laurent_comp_neg₂ hq hP')).mul hQ).add (hP.mul (LC.laurent_comp_neg₂ hq hQ')),
      hQ.mul (LC.laurent_comp_neg₂ hq hQ'), fun z hz => ⟨mul_ne_zero (e z hz).1 (e' _ hz).1, ?_⟩⟩
    rw [Finset.sum_insert hi, ← (e z hz).2, ← (e' _ hz).2]
    simp only [sgn, if_true, neg_neg]; ring
theorem gamma_line (C : Ctx M 𝒲 Λ θ) {a b} (hG : IsGamma M 𝔣 𝒲 Λ a b) {f D m} {ρ : Fin m → 𝔣.Z → ℂ} {g}
    (hf : FlatSec M 𝔣 false f) (hM : IsIntertwiningExpansion M 𝔣 Λ false f D ρ g) {W} (hW : W ∈ 𝒲) (Φ) {z : 𝔣.Z} {c}
    (hc : ∀ s : ℂ, VectorSectionZeta M 𝔣 Λ false W Φ f (fun i => z i + s) = c) : ∃ X : ℝ, ∀ s : ℂ, X < -1 * s.re →
      b (fun i => z i + s) * Zeta M W Φ (fun x y => WhittakerLinearCombination Λ ρ g (fun i => z i + s) x (signedDualTwist true y)) =
        a (fun i => z i + s) * D (fun i => z i + s) * c := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨la, lb, -, -, η, hη, fe⟩ := hG
  obtain ⟨-, -, P, Q, lP, lQ, E⟩ := C.za false W hW Φ f hf
  obtain ⟨R, S, lR, lS, E'⟩ := pqM C Finset.univ hM.2.2.1 hW Φ
  have key := laurent_eq_of_eqOn_open hq ((lb.mul lR).mul lQ) (((la.mul hM.1).mul lP).mul lS) (strip_open _)
    (strip_ne (lt_min hη (by linarith [C.lt] : 0 < 1 / 2 - θ))) fun w hw => by
      have h2 := strip_eq (σ := Fin 𝔣.β.r) θ ▸ strip_mono (min_le_right _ _) hw
      have h3 := fe W hW Φ f D m ρ g hf hM w (strip_mono (min_le_left _ _) hw)
      have h4 : VectorSectionZeta M 𝔣 Λ false W Φ f w * Q w = P w := (E w h2.1).2
      rw [← h4, ← (E' w h2.2).2]
      linear_combination S w * Q w * h3
  obtain ⟨X, hX⟩ := far z (-1 / 2 + θ)
  have pq := LF.eq_of_half (ldiff hq lP z) ((ldiff hq lQ z).const_mul c) 1 X one_ne_zero fun s hs => by
    rw [← hc s]; exact (E _ ((hX s).1 hs)).2.symm
  have k2 := cancel1 (ldiff hq lQ z) ⟨(X + 1 : ℝ), (E _ ((hX _).1 (by simp))).1⟩ (ldiff hq (lb.mul lR) z)
    (ldiff hq (((la.mul hM.1).mul (Laurent.const c)).mul lS) z) fun s => by
      have h1 := key fun i => z i + s
      rw [congrFun pq s] at h1
      linear_combination h1
  refine ⟨X, fun s hs => ?_⟩
  have ht : -(fun i => z i + s) ∈ shiftedOrthantTubeDomain _ θ := (hX s).2 hs
  rw [whittakerLinearCombination_eq_sum, Zeta_sum C.h21 C.wm hW Φ _ fun l => by
    have := (C.fl.2.2.2.2.2.2 Λ C.jac).1 true _ _ ((hM.2.2.1 l).2.1 fun i => z i + s)
    exact ⟨this.1, this.2, fun W hW Φ => (C.za true W hW Φ _ (hM.2.2.1 l).2).1 _ ht⟩]
  refine mul_right_cancel₀ (E' _ ht).1 ?_
  rw [← k2 s, ← (E' _ ht).2, mul_assoc]; rfl
theorem line_eq (iw : SymplecticIwasawaDecomposition n v) (hn : 1 ≤ n) (hc : Continuous ψ) (hψ : ψ ≠ 1) (hK : KirillovRestrictionOnto n ψ)
    {Λ' : 𝔤.Lam} {θ'} (C : Ctx M 𝒲 Λ θ) (C' : Ctx M 𝒲 Λ' θ') {z z'} (h0 : 𝔣.FamilyWhittakerModel ψ z ⊓ 𝔤.FamilyWhittakerModel ψ z' ≠ ⊥)
    {a b a' b'} (hG : IsGamma M 𝔣 𝒲 Λ a b) (hG' : IsGamma M 𝔤 𝒲 Λ' a' b') (s : ℂ) :
    a (fun i => z i + s) * b' (fun i => z' i + s) = a' (fun i => z' i + s) * b (fun i => z i + s) := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨W, hW, Φ, f, c, hf, hP, c0, hZ⟩ := exists_flat_section_zeta_eq_const M iw hn hc hψ hK C.wm C.jac z inf_le_left h0
    fun x ξ hξ => ⟨𝔣.rInv_whittakerModel z x ξ hξ.1, 𝔤.rInv_whittakerModel z' x ξ hξ.2⟩
  obtain ⟨f', hf', e⟩ := lift_sec M iw C'.jac (z := z') (G := wh M 𝔣 Λ false z (f z))
    ⟨fun x => (hP x).2, (isSec_wh_of_vSec M Λ (hf.1 z)).2⟩
  have ln : ∀ (s : ℂ) x y, Λ' (fun i => z' i + s) (rt y (f' (fun i => z' i + s) x)) =
      Λ (fun i => z i + s) (rt y (f (fun i => z i + s) x)) := fun s x y => by
    rw [flat_lin iw C.jac hf, flat_lin iw C'.jac hf']
    exact congrArg _ (congrFun (congrFun e x) y)
  have hZ' : ∀ s : ℂ, VectorSectionZeta M 𝔤 Λ' false W Φ f' (fun i => z' i + s) = c := fun s => by
    rw [← hZ s, VectorSectionZeta, VectorSectionZeta]
    exact congrArg _ (funext fun x => funext fun y => ln s x y)
  obtain ⟨D, hD⟩ := C.rat Λ C.jac false
  obtain ⟨m, ρ, g, hM⟩ := hD f hf
  obtain ⟨D', hD'⟩ := C'.rat Λ' C'.jac false
  obtain ⟨m', ρ', g', hM'⟩ := hD' f' hf'
  obtain ⟨l, Y, hY⟩ := C.isG hM
  obtain ⟨l', Y', hY'⟩ := C'.isG hM'
  obtain ⟨X, hX⟩ := far z Y
  obtain ⟨X', hX'⟩ := far z' Y'
  have dD := ldiff hq hM.1 z
  have dD' := ldiff hq hM'.1 z'
  have gm : ∀ x y, _ := fun x y => LF.eq_of_half (dD'.mul (ldiff hq (l x y) z))
    (dD.mul (ldiff hq (l' x y) z')) 1 (max X X') one_ne_zero fun s hs => by
      have e1 := (hY (fun i => z i + s) (fun i => by
        simpa using (hX s).1 ((le_max_left _ _).trans_lt hs) i) x y).2
      have e2 := (hY' (fun i => z' i + s) (fun i => by
        simpa using (hX' s).1 ((le_max_right _ _).trans_lt hs) i) x y).2
      simp only [ln] at e2
      simp only [Pi.mul_apply]
      rw [← e1, ← e2]; ring
  obtain ⟨T, hT⟩ := gamma_line C hG hf hM hW Φ hZ
  obtain ⟨T', hT'⟩ := gamma_line C' hG' hf' hM' hW Φ hZ'
  have dL := (ldiff hq hG.1 z).mul (ldiff hq hG'.2.1 z')
  have dR := (ldiff hq hG'.1 z').mul (ldiff hq hG.2.1 z)
  refine cancel1 dD (hM.2.1 z) dL dR (cancel1 dD' (hM'.2.1 z') (dD.mul dL) (dD.mul dR) (congrFun
    (LF.eq_of_half (dD'.mul (dD.mul dL)) (dD'.mul (dD.mul dR)) (-1) (max T T') (by norm_num)
      fun s hs => ?_))) s
  have e1 := hT s ((le_max_left _ _).trans_lt hs)
  have e2 := hT' s ((le_max_right _ _).trans_lt hs)
  have e3 : D' (fun i => z' i + s) • (fun x y => WhittakerLinearCombination Λ ρ g (fun i => z i + s) x (signedDualTwist true y)) =
      D (fun i => z i + s) • fun x y => WhittakerLinearCombination Λ' ρ' g' (fun i => z' i + s) x (signedDualTwist true y) :=
    funext fun x => funext fun y => congrFun (gm x _) s
  have e4 := congrArg (Zeta M W Φ) e3
  rw [Zeta_smul, Zeta_smul] at e4
  simp only [Pi.mul_apply]
  refine mul_right_cancel₀ c0 ?_
  linear_combination b (fun i => z i + s) * D (fun i => z i + s) * e2 -
    b' (fun i => z' i + s) * D' (fun i => z' i + s) * e1 +
    b (fun i => z i + s) * b' (fun i => z' i + s) * e4
end SymplecticTransfer.E1
end
end
