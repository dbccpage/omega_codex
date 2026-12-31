import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.SatakeTransport
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyGood
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor
variable {x : Pt} {n : ℕ}

theorem weil0 : T.Weil := LocalCoefficients.Loc.WeilGroupRankOne.weil

theorem mem_inv (V : WeilDeligneRep₂ x.k x.P ℂ n) (u : Fin n → ℂ) :
    u ∈ V.inv ↔ ∀ σ : x.W, (σ : G) ∈ LocalInertiaGroup x.k x.P → V.ρ σ *ᵥ u = u := by
  simp only [WeilDeligneRep₂.inv, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun σ => forall_congr' fun _ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

theorem log_q_ne (x : Pt) : Complex.log (x.q : ℂ) ≠ 0 := by
  have q1 : 1 < x.q := (weil0.phi x).2.2.1
  rw [← Complex.natCast_log]
  exact_mod_cast (Real.log_pos (by exact_mod_cast q1)).ne'

theorem ex_s (x : Pt) {c : ℂ} (c0 : c ≠ 0) : ∃ s : ℂ, (x.q : ℂ) ^ (-s) = c := by
  have q1 : 1 < x.q := (weil0.phi x).2.2.1
  refine ⟨-(Complex.log c / Complex.log (x.q : ℂ)), ?_⟩
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (by omega : x.q ≠ 0)), neg_neg,
    mul_div_cancel₀ _ (log_q_ne x), Complex.exp_log c0]

theorem invN_eq_bot_of_Linv_eq_one (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : ∀ s, V.InverseLFactor₂ s = 1) : V.invN = ⊥ := by
  by_contra hne
  have Φm : Phi x.k x.P ∈ x.W := (weil0.phi x).1
  have st : ∀ s : ℂ, ∀ u ∈ V.invN, (1 - (x.q : ℂ) ^ (-s) • V.Fr).mulVecLin u ∈ V.invN := fun s => by
    by_contra hn
    have := h s
    rw [WeilDeligneRep₂.InverseLFactor₂, detOn, dif_neg hn] at this
    exact zero_ne_one this
  have stF : ∀ u ∈ V.invN, V.Fr.mulVecLin u ∈ V.invN := fun u hu => by
    have a := V.invN.sub_mem hu (st 0 u hu)
    have e : u - (1 - (x.q : ℂ) ^ (-(0 : ℂ)) • V.Fr).mulVecLin u = V.Fr.mulVecLin u := by
      simp
    rwa [e] at a
  have : Nontrivial V.invN := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (V.Fr.mulVecLin.restrict stF)
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have eu : V.Fr *ᵥ (u : Fin n → ℂ) = μ • (u : Fin n → ℂ) := congrArg Subtype.val hu.apply_eq_smul
  have u0 : (u : Fin n → ℂ) ≠ 0 := fun z => hu.2 (Subtype.ext z)
  have hF : V.Fr = V.ρ ⟨_, Φm⟩ := subgroupExtendByZero_of_mem₂ _ Φm
  have μ0 : μ ≠ 0 := fun z => u0 (by
    have e1 : V.ρ (⟨_, Φm⟩ : x.W)⁻¹ * V.ρ ⟨_, Φm⟩ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have e2 := congrArg (V.ρ (⟨_, Φm⟩ : x.W)⁻¹ *ᵥ ·) eu
    simp only [hF, z, zero_smul, Matrix.mulVec_mulVec, e1, Matrix.one_mulVec, Matrix.mulVec_zero] at e2
    exact e2)
  obtain ⟨s, hs⟩ := ex_s x (inv_ne_zero μ0)
  have d1 := h s
  rw [WeilDeligneRep₂.InverseLFactor₂, detOn, dif_pos (st s)] at d1
  have inj := (LinearMap.equivOfDetNeZero _ (by rw [d1]; exact one_ne_zero)).injective
  refine hu.2 (inj ?_)
  refine Subtype.ext ?_
  show (1 - (x.q : ℂ) ^ (-s) • V.Fr) *ᵥ (u : Fin n → ℂ) = (1 - (x.q : ℂ) ^ (-s) • V.Fr) *ᵥ (0 : Fin n → ℂ)
  rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, eu, hs, smul_smul,
    inv_mul_cancel₀ μ0, one_smul, sub_self]

theorem inv_bot (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : ∀ s, V.InverseLFactor₂ s = 1) : V.inv = ⊥ := by
  have b := invN_eq_bot_of_Linv_eq_one V h
  have stN : ∀ u ∈ V.inv, V.N *ᵥ u ∈ V.inv := fun u hu => (mem_inv V _).2 fun σ hσ => by
    have d : deg x.k x.P σ = 0 := ((weil0.ker x _ σ.2).1).2 hσ
    have r := V.rel σ
    rw [d, zpow_zero, one_smul] at r
    rw [Matrix.mulVec_mulVec, r, ← Matrix.mulVec_mulVec, (mem_inv V u).1 hu σ hσ]
  have key : ∀ m : ℕ, ∀ u ∈ V.inv, (V.N ^ m) *ᵥ u = 0 → u = 0 := fun m => by
    induction m with
    | zero => intro u _ h0; simpa using h0
    | succ m ih =>
      intro u hu h0
      rw [pow_succ, ← Matrix.mulVec_mulVec] at h0
      have z := ih _ (stN u hu) h0
      have : u ∈ V.invN := ⟨hu, by simpa [Matrix.mulVecLin_apply] using z⟩
      rw [b] at this
      exact this
  obtain ⟨m, hm⟩ := V.nil
  exact (Submodule.eq_bot_iff _).2 fun u hu => key m u hu (by simp [hm])

theorem detOn_bot (A : Mat n ℂ) : detOn A (⊥ : Submodule ℂ (Fin n → ℂ)) = 1 := by
  rw [detOn, dif_pos (fun v hv => by rw [(Submodule.mem_bot ℂ).1 hv]; simp)]
  exact LinearMap.det_eq_one_of_subsingleton _

theorem eps_of_inv (V : WeilDeligneRep₂ x.k x.P ℂ n) (hi : V.inv = ⊥) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps x ψ s = deligneEpsilon x ψ (sd x ψ) (ch V.ρ * nrm x.k x.P s) := by
  have hN : V.invN = ⊥ := by rw [WeilDeligneRep₂.invN, hi, bot_inf_eq]
  rw [WeilDeligneRep₂.eps, hi, hN, detOn_bot, div_one, mul_one]

theorem fin_idx {K : Fld} (fK : FiniteDimensional ℚ K) : (Gal K).FiniteIndex := by
  have : Finite (G ⧸ Gal K) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal K)
  exact Subgroup.finiteIndex_of_finite_quotient

theorem pow_mem_gal {K : Fld} (fK : FiniteDimensional ℚ K) (h : G) : ∃ t : ℕ, t ≠ 0 ∧ h ^ t ∈ Gal K := by
  have := fin_idx fK
  obtain ⟨t, t0, -, ht⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Gal K)) h
  exact ⟨t, t0.ne', ht⟩

theorem rho_one (V : WeilDeligneRep₂ x.k x.P ℂ 2) {N : Fld}
    (hF : ∀ g ∈ LocalInertiaGroup x.k x.P, ∀ h ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, ch V.ρ (g * h) = ch V.ρ g) (w : x.W)
    (hw : (w : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N) : V.ρ w = 1 := by
  have t1 : ch V.ρ 1 = 2 := by
    rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem x.W)]
    show (V.ρ 1).trace = 2
    rw [map_one]; simp
  have tA : (V.ρ w).trace = 2 := by
    have := hF 1 (one_mem _) _ hw
    rwa [one_mul, t1, ch, subgroupExtendByZero_coe] at this
  have tA2 : (V.ρ w * V.ρ w).trace = 2 := by
    have := hF _ hw.1 _ hw
    rw [ch, ← Subgroup.coe_mul, subgroupExtendByZero_coe, subgroupExtendByZero_coe, tA, map_mul] at this
    exact this
  set A := V.ρ w with hA
  have dA : A.det = 1 := by rw [TotallyRealModularity.TateModuleCompatibility.det_fin_two_eq_trace, tA, tA2]; norm_num
  have nil : IsNilpotent (A - 1) := ⟨2, by
    have := TotallyRealModularity.TateModuleCompatibility.ch2 A
    rw [tA, dA, one_smul] at this
    rw [pow_two]
    have e : (A - 1) * (A - 1) = A * A - (2 : ℂ) • A + 1 := by
      rw [two_smul]; noncomm_ring
    rw [e, this]; abel⟩
  obtain ⟨N', fN', hN'⟩ := V.smooth
  obtain ⟨t, t0, ht⟩ := pow_mem_gal fN' (w : G)
  have : A ^ t = 1 := by
    rw [hA, ← map_pow]
    exact hN' _ (by rw [Subgroup.coe_pow]; exact pow_mem hw.1 t) (by rwa [Subgroup.coe_pow])
  exact unip_fin nil t0 this

theorem sum_zero (V : WeilDeligneRep₂ x.k x.P ℂ n) (hi : V.inv = ⊥) {N : Fld} (fN : FiniteDimensional ℚ N)
    (h1 : ∀ w : x.W, (w : G) ∈ LocalInertiaGroup x.k x.P ⊓ Gal N → V.ρ w = 1) : ∑ᶠ g : InertiaQuotientGroup x N, ch V.ρ g.out = 0 := by
  have := fin_idx fN
  have : Finite (InertiaQuotientGroup x N) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (InertiaQuotientGroup x N) := Fintype.ofFinite _
  let r : LocalInertiaGroup x.k x.P →* Mat n ℂ := V.ρ.comp (Subgroup.inclusion (weil0.le x).1)
  have rc : ∀ g : LocalInertiaGroup x.k x.P, ch V.ρ g = (r g).trace := fun g => by
    rw [ch, subgroupExtendByZero_of_mem₂ _ ((weil0.le x).1 g.2)]; rfl
  have rH : ∀ h : (Gal N).subgroupOf (LocalInertiaGroup x.k x.P), r h = 1 := fun h =>
    h1 ⟨_, (weil0.le x).1 h.1.2⟩ ⟨h.1.2, Subgroup.mem_subgroupOf.1 h.2⟩
  have ro : ∀ a : LocalInertiaGroup x.k x.P, r ((a : InertiaQuotientGroup x N).out) = r a := fun a => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul ((Gal N).subgroupOf (LocalInertiaGroup x.k x.P)) a
    rw [e, map_mul, rH, mul_one]
  set S : Mat n ℂ := ∑ g : InertiaQuotientGroup x N, r g.out with hS
  have inv : ∀ σ : LocalInertiaGroup x.k x.P, r σ * S = S := fun σ => by
    rw [hS, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp (MulAction.toPerm σ)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : ((σ * g.out : LocalInertiaGroup x.k x.P) : InertiaQuotientGroup x N) = MulAction.toPerm σ g := by
      conv_rhs => rw [← QuotientGroup.out_eq' g]
      rfl
    rw [← map_mul, ← ro (σ * g.out), e]
  have S0 : S = 0 := by
    refine Matrix.mulVec_injective (funext fun u => ?_)
    have : S *ᵥ u ∈ V.inv := (mem_inv V _).2 fun σ hσ => by
      have := inv ⟨σ, hσ⟩
      rw [Matrix.mulVec_mulVec]
      exact congrArg (· *ᵥ u) this
    rw [hi] at this
    simpa using this
  rw [finsum_eq_sum_of_fintype]
  simp only [rc]
  rw [← Matrix.trace_sum, ← hS, S0, Matrix.trace_zero]

end TotallyRealModularity.EllipticConductor.WeilDeligneConductor.WeilDeligneTrivialLFactor
