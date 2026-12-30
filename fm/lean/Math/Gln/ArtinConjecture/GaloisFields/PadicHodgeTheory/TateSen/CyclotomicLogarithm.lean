import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.TateSen.SmallTwistVanishing
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicCharacter.WeightsOfProducts
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamCharacters.Weight

set_option autoImplicit false

open PadicHodge hiding io ep
open WeilDeligneTheory.S ClassFieldsTheory.LA Filter Topology
open ArtinSoluble.P (logEps)
open PhiModuleTheory.T PhiModuleTheory.T.SenRestriction PhiModuleTheory.T.SenOperatorIntertwining PhiModuleTheory.Y.TateTwistVanishing

namespace ArtinGaloisProofs.it1
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chC_eq_io_ep (g : Γ p) : chC g = io (ep g) := rfl

theorem coefficientEmbedding_smul (r : ℚ_[p]) (a : Qp p) : io (r • a) = io (algebraMap ℚ_[p] (Qp p) r) * io a := by
  rw [Algebra.smul_def, map_mul]

theorem lgE {g : Γ p} (h : Nr (chC g)) : io (algebraMap ℚ_[p] (Qp p) (logEps g)) = lg (chC g) :=
  ArtinGaloisProofs.expr.io_algebraMap_plog_eq_lg h

theorem logEps_mul (g h : Γ p) : logEps (g * h) = logEps g + logEps h :=
  (algebraMap ℚ_[p] (Qp p)).injective (by
    rw [map_add, ArtinGaloisProofs.p82.logEps_eq, ArtinGaloisProofs.p82.logEps_eq, ArtinGaloisProofs.p82.logEps_eq, PadicHodge.cyclotomicCharacter_map_mul, Units.val_mul,
      ArtinGaloisProofs.p82.padicLog_mul₄ (ArtinGaloisProofs.p82.epsL_norm g) (ArtinGaloisProofs.p82.epsL_norm h)])

theorem galois_fixes_lg_chC {g : Γ p} (h : Nr (chC g)) (σ : Γ p) : σC σ (lg (chC g)) = lg (chC g) := by
  rw [sigmaC_lg_eq_lg_sigmaC h, galois_cyclotomicComplex]

theorem continuousOn_log_chC {V : Subgroup (Γ p)} (hN : ∀ g ∈ V, Nr (chC g)) :
    ContinuousOn (fun g : Γ p => lg (chC g)) V := by
  intro g hg
  have hc : Continuous (fun g : Γ p => chC g) :=
    (UniformSpace.Completion.continuous_coe (Qp p)).comp continuous_padicCyclotomicChar₂
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  filter_upwards [Metric.continuousWithinAt_iff'.1 (hc.continuousWithinAt (s := (V : Set (Γ p))) (x := g)) ε hε,
    self_mem_nhdsWithin] with x hx hxV
  rw [dist_eq_norm] at hx ⊢
  rwa [norm_padicLog_sub_padicLog₂ (hN x hxV) (hN g hg)]

theorem tw_one (H : Subgroup (Γ p)) : IsFixedMultiplicativeTwist H (fun _ => (1 : ℂ_[p])) :=
  ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ _ _ => map_one _⟩

set_option maxHeartbeats 800000 in
theorem h1_small {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p))) (hN : ∀ g ∈ V, Nr (chC g))
    {c : Γ p → ℂ_[p]} (hc : Cyc V (fun _ => 1) c) (hcont : ContinuousOn c V) :
    ∃ V' : Subgroup (Γ p), IsOpen (V' : Set (Γ p)) ∧ V' ≤ V ∧ ∃ (a : Qp p) (y : ℂ_[p]),
      ∀ g ∈ V', c g = lg (chC g) * io a + (σC g y - y) := by
  obtain ⟨b0, hb0⟩ := PhiModuleTheory.T.additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC V c (isSemilinearAction_padicComplex p) hV
    (hcont.mono fun g hg => inf_mem hg) (fun g hg h hh => by
      rw [hc g (inf_mem hg) h (inf_mem hh), one_mul])
  set w1 : Γ p → ℂ_[p] := fun g => c g - cb (fun _ => 1) b0 g with hw1d
  have hw1 : Cyc V (fun _ => 1) w1 := cocycle_sub_coboundary (tw_one V) hc b0
  have h1 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w1 h = 0 := fun h hh => by
    rw [hw1d]; simp only [cb, hb0 h hh, one_mul, sub_self]
  obtain ⟨C, hC1, hTS⟩ := normalisedTracesExist_holds p
  obtain ⟨m₀, hm₀⟩ := hTS V hV
  obtain ⟨γ, R, hT⟩ := hm₀ (max m₀ 2) (le_max_left _ _)
  set m := max m₀ 2 with hm
  have hγV : γ ∈ V := CyclotomicGenerator.Hmm_le V m hT.mem
  have hinf' : ∀ {x : ℂ_[p]}, Fxd σC (Hmm V m) x → Fxd σC (CyclotomicKernelSubgroup₃ V) x :=
    fun hx g hg => hx g (CyclotomicGenerator.cyclotomicKernelSubgroup_le_level V m hg)
  have hone : ∀ h ∈ CyclotomicKernelSubgroup₃ V, (fun _ : Γ p => (1 : ℂ_[p])) h = 1 := fun _ _ => rfl
  have hx : Fxd σC (CyclotomicKernelSubgroup₃ V) (w1 γ) := cocycle_value_fixed hone hw1 h1 γ hγV
  have hRx : Fxd σC (Hmm V m) (R (w1 γ)) := hT.fix _ hx
  have hX : Fxd σC (CyclotomicKernelSubgroup₃ V) (w1 γ - R (w1 γ)) := fixed_padicComplex_sub hx (hinf' hRx)
  have hRX : R (w1 γ - R (w1 γ)) = 0 := by
    have hn' : Fxd σC (Hmm V m) (-R (w1 γ)) := fun g hg => by rw [map_neg, hRx g hg]
    rw [sub_eq_add_neg, hT.add _ _ hx (hinf' hn'), hT.id _ hn', add_neg_cancel]
  obtain ⟨Y, hY, -, hYe⟩ := hT.surj _ hX hRX
  set w2 : Γ p → ℂ_[p] := fun g => w1 g - cb (fun _ => 1) Y g with hw2d
  have hw2 : Cyc V (fun _ => 1) w2 := cocycle_sub_coboundary (tw_one V) hw1 Y
  have h2 : ∀ h ∈ CyclotomicKernelSubgroup₃ V, w2 h = 0 := fun h hh => by
    rw [hw2d]; simp only [cb, h1 h hh, one_mul, hY h hh, sub_self]
  have hγ2 : w2 γ = R (w1 γ) := by rw [hw2d]; simp only [cb, one_mul, hYe]; ring
  have hfix : ∀ g ∈ Hmm V m, Fxd σC (Hmm V m) (w2 g) := fun g hg => by
    have hgV := CyclotomicGenerator.Hmm_le V m hg
    have hu := cocycle_value_fixed hone hw2 h2 g hgV
    have e := cocycle_comm hw2 h2 hγV hgV
    rw [hγ2, one_mul, one_mul, hRx g hg] at e
    have e' : σC γ (w2 g) = w2 g := by linear_combination e
    have k := hT.inj _ hu
    rw [e', sub_self, norm_zero, mul_zero] at k
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 k)]
    exact hT.fix _ hu
  have hγn : Nr (chC γ) := hN γ hγV
  have l0 : lg (chC γ) ≠ 0 := by
    intro e
    have := norm_padicLog₃ hγn
    rw [e, norm_zero, norm_cyclotomicComplex_sub_one, hT.gen] at this
    exact (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne this
  obtain ⟨a, ha⟩ := alg_of (c := R (w1 γ) / lg (chC γ))
    (((CyclotomicGenerator.Hmm_open hV m).mem_nhds (one_mem _) |> Filter.eventually_of_mem) fun g hg => by
      rw [map_div₀, hRx g hg, galois_fixes_lg_chC hγn])
  set D : Γ p → ℂ_[p] := fun g => w2 g - lg (chC g) * io a with hD
  have Dmul : ∀ g ∈ Hmm V m, ∀ h ∈ Hmm V m, D (g * h) = D g + D h := fun g hg h hh => by
    rw [hD]
    simp only [hw2 g (CyclotomicGenerator.Hmm_le V m hg) h (CyclotomicGenerator.Hmm_le V m hh), one_mul, hfix h hh g hg, cyclotomicComplex_mul,
      padicLog_mul₃ (hN g (CyclotomicGenerator.Hmm_le V m hg)) (hN h (CyclotomicGenerator.Hmm_le V m hh))]
    ring
  have Dγ : D γ = 0 := by rw [hD]; simp only [hγ2, ha]; field_simp; ring
  have Dinf : ∀ h ∈ CyclotomicKernelSubgroup₃ V, D h = 0 := fun h hh => by
    rw [hD]; simp only [h2 h hh, PhiModuleTheory.Y.TateTwistCocycles.cyclotomicCharacter_eq_one_of_mem_kernel₂ hh, padicLog_one₄, zero_mul, sub_self]
  have Dpow : ∀ n : ℕ, D (γ ^ n) = 0 := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact Dinf 1 (one_mem _)
    | succ n ih => rw [pow_succ, Dmul _ (pow_mem hT.mem n) _ hT.mem, ih, Dγ, add_zero]
  have Dcont : ContinuousOn D (Hmm V m : Set (Γ p)) := by
    refine ContinuousOn.mono ?_ (fun g hg => CyclotomicGenerator.Hmm_le V m hg : (Hmm V m : Set (Γ p)) ⊆ V)
    refine ContinuousOn.sub ?_ ((continuousOn_log_chC hN).mul continuousOn_const)
    simp only [hw2d, hw1d, cb, one_mul]
    exact (hcont.sub (((GaloisActionContinuity.cont_σC b0).sub continuous_const).continuousOn)).sub
      (((GaloisActionContinuity.cont_σC Y).sub continuous_const).continuousOn)
  refine ⟨Hmm V m, CyclotomicGenerator.Hmm_open hV m, CyclotomicGenerator.Hmm_le V m, a, b0 + Y, fun g hg => ?_⟩
  have h0 : chi γ ≠ 1 := fun e => by
    have := hT.gen
    rw [e, sub_self, norm_zero] at this
    exact (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne this
  have hp : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖ := by
    rw [hT.gen, PadicInt.norm_p, ← _root_.zpow_neg_one]
    exact zpow_lt_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by omega)
  obtain ⟨𝓕, k, h, hh, lim⟩ := CharacterPowerDensity.dense_pts (CyclotomicGenerator.Hmm_open hV m) hT.mem h0 hp
    (fun x hx => hx.2.trans hT.gen.ge) hg
  have hhV : h ∈ CyclotomicKernelSubgroup₃ V := CyclotomicGenerator.Hinf_le_Hinf_of_le (CyclotomicGenerator.Hmm_le V m) hh
  have hhm : h ∈ Hmm V m := CyclotomicGenerator.cyclotomicKernelSubgroup_le_level V m hhV
  have z : D g = 0 := tendsto_nhds_unique ((Dcont g hg).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall fun r => mul_mem (pow_mem hT.mem _) hhm⟩))
    (tendsto_const_nhds.congr fun r => by
      simp only [Function.comp, Dmul _ (pow_mem hT.mem _) _ hhm, Dpow, Dinf h hhV, add_zero])
  simp only [hD, hw2d, hw1d, cb, one_mul] at z
  rw [map_add]; linear_combination z

theorem h1_log {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {c : Γ p → ℂ_[p]}
    (hc : Cyc H (fun _ => 1) c) (hcont : ContinuousOn c H) :
    ∃ (a : Qp p) (y : ℂ_[p]), (∀ g ∈ H, g a = a) ∧ ∀ g ∈ H, c g = io (logEps g • a) + σC g y - y := by
  obtain ⟨U, hU, hUn⟩ := ex_open (eventually_near_one_padicCyclotomicChar (p := p))
  obtain ⟨V, hV, hVle, a, y, e⟩ := h1_small (V := H ⊓ U) (hH.inter hU)
    (fun g hg => hUn g hg.2) (hc.mono inf_le_left) (hcont.mono fun g hg => hg.1)
  have hVH : V ≤ H := hVle.trans inf_le_left
  have hNV : ∀ g ∈ V, Nr (chC g) := fun g hg => hUn g (hVle hg).2
  have afix : ∀ h ∈ H, h a = a := fun h hh => by
    have c1 : c 1 = 0 := by
      have := hc 1 H.one_mem 1 H.one_mem
      rw [one_mul, σC_one, one_mul] at this
      linear_combination -this
    have key : Cob fun k => io (a - h a) * lg (io (ep k)) := by
      refine ⟨σC h (y + c h⁻¹) - y, ?_⟩
      have t : Tendsto (fun k : Γ p => h⁻¹ * k * h) (𝓝 1) (𝓝 1) :=
        (((continuous_const (y := h⁻¹)).mul continuous_id).mul continuous_const).tendsto' 1 1 (by simp)
      filter_upwards [hV.mem_nhds V.one_mem, t.eventually (hV.mem_nhds V.one_mem)] with k hk hg
      set g := h⁻¹ * k * h with hgd
      have hk' : k = h * g * h⁻¹ := by rw [hgd]; group
      have chk : chC k = chC g := by
        rw [hgd, cyclotomicComplex_mul, cyclotomicComplex_mul]
        have : chC h⁻¹ * chC h = 1 := by rw [← cyclotomicComplex_mul, inv_mul_cancel]; exact PhiModuleTheory.Y.TateTwistCocycles.cyclotomicCharacter_eq_one_of_mem_kernel₂ (one_mem (CyclotomicKernelSubgroup₃ (⊤ : Subgroup (Γ p))))
        linear_combination -(chC k) * this
      have e1 : c k = c h + σC h (c g) + σC h (σC g (c h⁻¹)) := by
        rw [hk', hc (h * g) (H.mul_mem hh (hVH hg)) h⁻¹ (H.inv_mem hh), hc h hh g (hVH hg), σC_mul]; ring
      have e2 : c h + σC h (c h⁻¹) = 0 := by
        have := hc h hh h⁻¹ (H.inv_mem hh)
        rw [mul_inv_cancel, c1, one_mul] at this
        exact this.symm
      have e3 : ∀ w, σC h (σC g w) = σC k (σC h w) := fun w => by
        rw [← σC_mul, ← σC_mul, hk', inv_mul_cancel_right]
      rw [e k hk, e g hg, chk] at e1
      simp only [map_add, map_sub, map_mul, galois_fixes_lg_chC (hNV g hg), galois_action_embedding_comm, e3] at e1
      simp only [map_add, map_sub]
      rw [← chC_eq_io_ep, chk]
      linear_combination e1 + e2
    exact (sub_eq_zero.1 (not_cob key)).symm
  have hD : Cyc H (fun _ => 1) fun g => c g - io (logEps g • a) := fun g hg h hh => by
    have e : g (logEps h • a) = logEps h • a := (g.toLinearMap.map_smul _ _).trans (congrArg (logEps h • ·) (afix g hg))
    simp only [hc g hg h hh, logEps_mul, add_smul, map_add, map_sub, one_mul, galois_action_embedding_comm, e]
    ring
  obtain ⟨z, hz⟩ := descend hH hV hVH (tw_one H) hD (y := y) fun g hg => by
    rw [coefficientEmbedding_smul, lgE (hNV g hg), e g hg]; simp only [cb, one_mul]; ring
  refine ⟨a, z, afix, fun g hg => ?_⟩
  have := hz g hg
  simp only [cb, one_mul] at this
  linear_combination this

end
end ArtinGaloisProofs.it1
