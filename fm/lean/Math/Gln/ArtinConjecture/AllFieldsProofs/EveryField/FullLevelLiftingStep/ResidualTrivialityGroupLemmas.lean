import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DefectSmooth
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MatrixCongruences
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder
open Topology Filter

section UnitPowers
theorem isUnit_one_add_of_mem_maximalIdeal {R : Type} [CommRing R] [IsLocalRing R] {m : R}
    (h : m ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 + m) := by
  have := IsLocalRing.isUnit_or_isUnit_one_sub_self (-m)
  rw [sub_neg_eq_add, IsUnit.neg_iff] at this
  exact this.resolve_left ((IsLocalRing.mem_maximalIdeal m).1 h)
end UnitPowers

variable {p : ℕ} [Fact p.Prime]

def cyclotomicModPow (p : ℕ) [Fact p.Prime] (m : ℕ) : 𝔾 p →* (ZMod (p ^ m))ˣ :=
  (Units.map (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)).toMonoidHom).comp (eps p).toMonoidHom

theorem cyclotomicModPow_val (m : ℕ) (g : 𝔾 p) :
    ((cyclotomicModPow p m g : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) = PadicInt.toZModPow m ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) := rfl

theorem toZModPow_eq_one_iff_dvd_sub_one₂ (m : ℕ) (u : ℤ_[p]) :
    PadicInt.toZModPow m u = 1 ↔ (p : ℤ_[p]) ^ m ∣ u - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]

theorem mem_ker_iff_pow_dvd_eps_sub_one (m : ℕ) (g : 𝔾 p) :
    g ∈ (cyclotomicModPow p m).ker ↔ (p : ℤ_[p]) ^ m ∣ ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, cyclotomicModPow_val, Units.val_one, toZModPow_eq_one_iff_dvd_sub_one₂]

theorem isOpen_ker_eps_mod_pow (m : ℕ) : IsOpen ((cyclotomicModPow p m).ker : Set (𝔾 p)) := by
  let I : AddSubgroup ℤ_[p] := (Ideal.span {(p : ℤ_[p]) ^ m}).toAddSubgroup
  have hI : IsOpen (I : Set ℤ_[p]) := by
    refine AddSubgroup.isOpen_of_mem_nhds I (g := 0) ?_
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-(m : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℤ_[p]) hpos) fun v hv => ?_
    rw [mem_ball_zero_iff] at hv
    exact (PadicInt.norm_le_pow_iff_mem_span_pow v m).1 hv.le
  have hc : Continuous fun g : 𝔾 p => ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) - 1 :=
    (Units.continuous_val.comp (eps p).continuous).sub continuous_const
  have e : ((cyclotomicModPow p m).ker : Set (𝔾 p)) = (fun g : 𝔾 p => ((eps p g : ℤ_[p]ˣ) : ℤ_[p]) - 1) ⁻¹' (I : Set ℤ_[p]) := by
    ext g
    simp only [SetLike.mem_coe, mem_ker_iff_pow_dvd_eps_sub_one, Set.mem_preimage, I, Submodule.mem_toAddSubgroup,
      Ideal.mem_span_singleton]
  rw [e]
  exact hI.preimage hc

def cyclotomicModPowKer (p : ℕ) [Fact p.Prime] (m : ℕ) : OpenSubgroup (𝔾 p) := ⟨(cyclotomicModPow p m).ker, isOpen_ker_eps_mod_pow m⟩

theorem mem_baseSubgroup_of_mem_levelZero (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.L₀) : g ∈ D.k := ⟨D.galois.le hg, D.L₀_le_E hg⟩

theorem isClosed_setting_gamma (D : Setting p) : IsClosed (D.Γ : Set (𝔾 p)) := by
  have h2 : IsClosed ((epsKer p : Subgroup (𝔾 p)) : Set (𝔾 p)) := by
    change IsClosed ((eps p) ⁻¹' {1})
    exact isClosed_singleton.preimage (eps p).continuous
  exact (D.L₀.isClosed).inter h2

variable {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.mem_maximalIdeal_smul_of_mem_smul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {f : Mat n R} (hf : f ∈ 𝔟 • 𝒜.toSubmodule) :
    f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
  Submodule.smul_mono_left H.b_le hf

theorem Hyp.exists_solution_one_eq_one_add (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : ∃ f ∈ 𝔟 • 𝒜.toSubmodule, x 1 = 1 + f := by
  obtain ⟨f, hf, h1⟩ := H.hx.mul 1 (one_mem _) 1 (one_mem _)
  have hu := H.det_x (one_mem D.k)
  have h2 : (1 + f) * x 1 = 1 := by
    have := congrArg (· * (x 1)⁻¹) h1
    simp only [mul_one] at this
    rw [Matrix.mul_nonsing_inv _ hu, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] at this
    exact this.symm
  have hx1 : x 1 ∈ 𝒜 := H.hx.memΓ 1 (one_mem _)
  refine ⟨-(f * x 1), neg_mem (mul_mem_smul_left hf hx1), ?_⟩
  have : x 1 = 1 - f * x 1 := by rw [← h2]; noncomm_ring
  rw [sub_eq_add_neg] at this
  exact this

theorem Hyp.exists_solution_pow_eq_one_add_mul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) (m : ℕ) :
    ∃ f ∈ 𝔟 • 𝒜.toSubmodule, x (g ^ m) = (1 + f) * x g ^ m := by
  induction m with
  | zero =>
    obtain ⟨f, hf, h⟩ := H.exists_solution_one_eq_one_add
    exact ⟨f, hf, by rw [pow_zero, pow_zero, mul_one, h]⟩
  | succ m ih =>
    obtain ⟨f, hf, h⟩ := ih
    obtain ⟨f', hf', h'⟩ := H.hx.mul (g ^ m) (pow_mem hg m) g hg
    refine ⟨f' + f + f' * f, add_mem (add_mem hf' hf) (mul_mem_smul_left hf' (mem_A_of_smul hf)), ?_⟩
    rw [pow_succ, h', h, pow_succ]
    noncomm_ring

theorem Hyp.exists_solution_sub_mem_maximalIdeal_pow (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (N : ℕ) :
    ∃ T₁ : ℕ, ∀ T ≥ T₁, ∀ h ∈ D.L₀, h ∈ (cyclotomicModPow p (D.a + T)).ker →
      ∃ z ∈ 𝒜, x h - z ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) := by
  obtain ⟨U, hU⟩ := H.x_unif N
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hU
  let V : ℕ → Set (𝔾 p) := fun T => (D.L₀ : Set (𝔾 p)) ∩ ((cyclotomicModPow p (D.a + T)).ker : Set (𝔾 p))
  have hanti : ∀ T T', T ≤ T' → V T' ⊆ V T := by
    intro T T' hTT' h hh
    refine ⟨hh.1, (mem_ker_iff_pow_dvd_eps_sub_one _ h).2 ?_⟩
    exact (pow_dvd_pow _ (by omega)).trans ((mem_ker_iff_pow_dvd_eps_sub_one _ h).1 hh.2)
  have hclosed : ∀ T, IsClosed (V T) := fun T =>
    (D.L₀.isClosed).inter (Subgroup.isClosed_of_isOpen _ (isOpen_ker_eps_mod_pow _))
  have hdir : Directed (fun s t : Set (𝔾 p) => s ⊇ t) V := fun T T' =>
    ⟨max T T', hanti T _ (le_max_left _ _), hanti T' _ (le_max_right _ _)⟩
  let O : Set (𝔾 p) := {h | h ∈ D.k → ∃ z ∈ 𝒜, x h - z ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R))}
  have hO : ∀ γ ∈ ⋂ T, V T, O ∈ 𝓝 γ := by
    intro γ hγ
    rw [Set.mem_iInter] at hγ
    have hγL : γ ∈ D.L₀ := (hγ 0).1
    have hγe : ((eps p γ : ℤ_[p]ˣ) : ℤ_[p]) - 1 = 0 :=
      EllipticTateModule.PointMapAdditivity.eq0 _ fun m => (pow_dvd_pow _ (Nat.le_add_left m D.a)).trans ((mem_ker_iff_pow_dvd_eps_sub_one _ γ).1 (hγ m).2)
    have hγΓ : γ ∈ D.Γ := ⟨hγL, by
      change eps p γ = 1
      exact Units.ext (sub_eq_zero.1 hγe)⟩
    have hγk : γ ∈ D.k := mem_baseSubgroup_of_mem_levelZero D hγL
    refine Filter.mem_of_superset ((isOpenMap_mul_left γ _ U.isOpen).mem_nhds ⟨1, one_mem U, mul_one γ⟩) ?_
    rintro _ ⟨u, hu, rfl⟩ hk
    have huk : u ∈ D.k := by simpa using mul_mem (inv_mem hγk) hk
    exact ⟨x γ, H.hx.memΓ γ hγΓ, hU ⟨γ, hγk⟩ ⟨u, huk⟩ hu⟩
  obtain ⟨T₁, hT₁⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' hdir (fun T => (hclosed T).isCompact) hclosed hO
  refine ⟨T₁, fun T hT h hL hker => ?_⟩
  exact hT₁ (hanti T₁ T hT ⟨hL, hker⟩) (mem_baseSubgroup_of_mem_levelZero D hL)

end ArtinAllFieldsProofs.OrderLiftingStep
