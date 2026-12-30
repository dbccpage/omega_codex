import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.TwistDensity
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.ImaginaryQuadraticLevel
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.RayClassFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

noncomputable section
open Filter Topology NumberField
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTwistDensity
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_uniform {F : G → ℂ_[p]} (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : OpenSubgroup G, ∀ u ∈ U, ∀ x, ‖F (x * u) - F x‖ ≤ δ := by
  have hc : Continuous fun z : G × G => ‖F (z.2 * z.1) - F z.2‖ :=
    ((hF.comp (continuous_snd.mul continuous_fst)).sub (hF.comp continuous_snd)).norm
  have h : ∀ᶠ u in 𝓝 (1 : G), ∀ x ∈ (Set.univ : Set G), ‖F (x * u) - F x‖ ≤ δ := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    exact (hc.tendsto (1, x)).eventually (eventually_le_nhds (by simpa using hδ))
  obtain ⟨U, hU⟩ := ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂.exists_open_le h
  exact ⟨U, fun u hu x => hU hu x (Set.mem_univ x)⟩

theorem eq_zero_of_twists (T : (G → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hT : ∀ F : G → ℂ_[p], Continuous F → ∀ r : ℝ, (∀ x, ‖F x‖ ≤ r) → ‖T F‖ ≤ r)
    {lam : G →* ℂ_[p]ˣ} (hl : ArtinAllFieldsProofs.Z.Cont lam)
    (h0 : ∀ ε : G →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont ε → (∃ n : ℕ, 0 < n ∧ ∀ g, ε g ^ n = 1) →
      T (fun x => ((lam * ε) x : ℂ_[p])) = 0)
    {F : G → ℂ_[p]} (hF : Continuous F) : T F = 0 := by
  suffices key : ∀ r : ℝ, 0 < r → ‖T F‖ ≤ r from
    norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => by simpa using key r hr)
  intro r hr
  let F₀ : G → ℂ_[p] := fun x => F x * ((lam x⁻¹ : ℂ_[p]ˣ) : ℂ_[p])
  have hF₀ : Continuous F₀ := hF.mul (hl.comp continuous_inv)
  obtain ⟨U, hU⟩ := exists_uniform hF₀ hr
  have : Finite (G ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : Fintype (G ⧸ U.toSubgroup) := Fintype.ofFinite _
  obtain ⟨s, hs, ortho⟩ := ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂.exists_card_ortho (p := p) (G ⧸ U.toSubgroup)
  let F₁ : G → ℂ_[p] := fun x => (lam x : ℂ_[p]) * F₀ (x : G ⧸ U.toSubgroup).out
  have N0 : (s.card : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  have e1 : F₁ = (s.card : ℂ_[p])⁻¹ • ∑ d : G ⧸ U.toSubgroup, ∑ e ∈ s,
      (F₀ d.out * (e d⁻¹ : ℂ_[p])) • fun x => ((lam * e.comp (QuotientGroup.mk' U.toSubgroup)) x : ℂ_[p]) := by
    funext x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ N0]
    calc (s.card : ℂ_[p]) * ((lam x : ℂ_[p]) * F₀ (x : G ⧸ U.toSubgroup).out)
        = ∑ d : G ⧸ U.toSubgroup, (lam x : ℂ_[p]) * F₀ d.out *
            ((s.card : ℂ_[p]) * if (x : G ⧸ U.toSubgroup) = d then 1 else 0) := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          ring
      _ = _ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Eq.trans (congrArg (fun t => (lam x : ℂ_[p]) * F₀ d.out * t)
            (Eq.trans (by congr) (ortho d (x : G ⧸ U.toSubgroup)))) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply, Units.val_mul]
          ring
  have h1 : T F₁ = 0 := by
    rw [e1, map_smul, map_sum]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
    rw [map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [map_smul, h0 _ (ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂.cont_level e) ⟨Nat.card (G ⧸ U.toSubgroup), Nat.card_pos, fun g => by
      rw [MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]⟩, smul_zero]
  have hc1 : Continuous F₁ := by
    have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact hl.mul ((continuous_of_discreteTopology (f := fun q : G ⧸ U.toSubgroup => F₀ q.out)).comp
      QuotientGroup.continuous_mk)
  have h2 : ‖T (F - F₁)‖ ≤ r := hT _ (hF.sub hc1) r fun x => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
    have e : F x = (lam x : ℂ_[p]) * F₀ x := by
      show F x = (lam x : ℂ_[p]) * (F x * ((lam x⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
      rw [map_inv, mul_left_comm, Units.mul_inv, mul_one]
    show ‖F x - F₁ x‖ ≤ r
    rw [e, ← mul_sub, norm_mul, ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂.norm_char hl, one_mul, norm_sub_rev, hu]
    exact hU u u.2 x
  rwa [map_sub, h1, sub_zero] at h2

end ArtinAllFieldsLemmas.FiniteOrderTwistDensity

open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G ArtinAllFieldsLemmas.FiniteOrderTwistDensity in
theorem ArtinAllFieldsProofs.Z.G.criticalCharsDetermineAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CriticalCharsDetermineAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.CriticalCharsDetermineAllPrimes
  intro p _ B hstd π S htriv hle hmod _ h
  letI := algOf B h
  intro rec hrec θ θ' hθ hθ' hagree f hf
  obtain ⟨lam, hlc, hlam⟩ := exists_lam_crit B (K := π.K) hmod
  obtain ⟨hcomp, -, htd⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds π.K (levelOf π.K S)
  let T : (ArtinAllFieldsProofs.Z.Gal π.K (levelOf π.K S) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := (θ - θ').comp (ext rec)
  have hb : ∀ φ : GQ → ℂ_[p], IsFn π.G S φ → ∀ r : ℝ, (∀ g ∈ π.G, ‖φ g‖ ≤ r) → ‖(θ - θ') φ‖ ≤ r :=
    fun φ hφ r hr => by
      rw [LinearMap.sub_apply, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hθ φ hφ r hr) (by rw [norm_neg]; exact hθ' φ hφ r hr))
  have hT : T (pull rec f) = 0 := by
    refine eq_zero_of_twists T (fun F hF r hr => ?_) hlc (fun ε hε hfin => ?_) (continuous_pull rec hrec.1 hf)
    · refine hb _ (isFn_ext rec hmod.finS hrec.2.1 hF) r fun g hg => ?_
      rw [show g = ((⟨g, hg⟩ : π.K.fixingSubgroup) : GQ) from rfl, ext_apply]
      exact hr _
    · have hc : ArtinAllFieldsProofs.Z.Cont (lam * ε) := Continuous.mul hlc hε
      exact sub_eq_zero.2 (hagree _ (lam * ε) (isChar_ext rec hmod.finS hrec.2.1 hc)
        (fun g => (congrFun (pull_ext rec fun x => ((lam * ε) x : ℂ_[p])) g).symm) (hlam ε hε hfin))
  have hd : IsFn π.G S (f - ext rec (pull rec f)) := by
    have h' := isFn_ext rec hmod.finS hrec.2.1 (continuous_pull rec hrec.1 hf)
    exact ⟨hf.cont.sub h'.cont,
      fun g hg a ha b hb => by simp only [Pi.sub_apply, hf.comm g hg a ha b hb, h'.comm g hg a ha b hb],
      fun v hv g hg i hi hiv => by simp only [Pi.sub_apply, hf.unr v hv g hg i hi hiv, h'.unr v hv g hg i hi hiv]⟩
  have h0 := hb _ hd 0 fun g hg => by
    rw [Pi.sub_apply, ext_pull rec hf hg, sub_self, norm_zero]
  rw [norm_le_zero_iff, map_sub, sub_eq_zero] at h0
  exact sub_eq_zero.1 ((LinearMap.sub_apply θ θ' f).symm.trans (h0.trans hT))
