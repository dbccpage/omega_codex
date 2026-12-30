import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.DenseTwists
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Division
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix PowerSeries TensorProduct ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinSoluble.L.Blk
open ArtinSoluble.P (padicLogarithm)
open Companions₂.RigidExponentials (AffinoidBanachRing)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p}
  {𝔈 : L.Loc.Curve p} {m k : Emb p K → ℤ} {T : Finset (Emb p K)} {S ν ι : Type} [CommRing S] [Algebra C S] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
attribute [local instance] Companions₂.RigidExponentials.AffinoidBanachRing.i₆
variable {U : Set (Chars 𝒯.G C)} (γ : Companions₂.Path 𝒯 t C m)

variable (C) in
abbrev dlog (d : Companions₂.Dir 𝒯 t) (g : 𝒯.G) : C := algebraMap ℂ_[p] C (padicLogarithm (d.κ g).1)

theorem dlog_unit {d : Companions₂.Dir 𝒯 t} (ty : OfType (d.κ.comp 𝒯.S.π) k) {u : Kˣ} (h : ‖(u : K)‖ = 1) : dlog C d (𝒯.S.π u) = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) • (k σ : C) := by
  have := alog_eq_sum_padicLog_smul_wt p (d.κ.comp 𝒯.S.π) h
  rw [algebraLog_eq_padicLog] at this
  refine (congrArg _ this).trans ?_
  simp only [map_sum, ty.wt_eq, Algebra.smul_def, map_mul, map_intCast, ← IsScalarTower.algebraMap_apply]

theorem ev_alg (B : AffinoidBanachRing p U) (χ a) : B.ev χ (algebraMap C _ a) = a := by rw [B.up_eq, B.ev_up]

open BoundedContinuousFunction in
theorem lift_family (B : AffinoidBanachRing p U) {Γ : Type} [TopologicalSpace Γ] {z : _ → Γ →ᵇ (ι → C)} (h : Chars.Approx U z) (i) :
    ∃ y : Γ → B.R, Continuous y ∧ ∀ χ ∈ U, ∀ g, B.ev χ (y g) = z χ g i := by
  choose y hy using fun g => B.surj (z · g i) ((h.unif.map (evalCLM C g)).map (ContinuousLinearMap.proj (R := C) (φ := fun _ => C) i)).approx
  refine ⟨y, continuous_of_uniform_approx_of_continuous fun s hs => ?_, fun χ m g => hy g χ m⟩
  obtain ⟨ε, pos, sub⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 hs
  obtain ⟨a, le⟩ := h ε pos
  have := B.cont
  refine ⟨fun g => ∑ x ∈ a.support, (B.ψ x : B.R) * B.up (a x g i), by fun_prop, fun g => sub ((dist_eq_norm ..).trans_le (B.norm_le _ _ fun χ m => ?_))⟩
  simpa [hy g χ m, B.ev_up, B.ev_ψ χ m, Chars.poly, Finsupp.sum] using (norm_le_pi_norm _ i).trans ((norm_coe_le_norm _ g).trans (le χ m))

theorem cont_dlog : Continuous (dlog C γ.toDir) := (continuous_algebraMap ℂ_[p] C).comp (Chars.continuous_padicLog_char p γ.κ)
theorem dlog_mul (a b) : dlog C γ.toDir (a * b) = dlog C γ.toDir a + dlog C γ.toDir b := by rw [dlog, Chars.padicLog_char_apply_mul p, RingHom.map_add]

open An An.Runge in
theorem series_unif {d : 𝒯.G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b) (k : ∀ᶠ x : C in 𝓝 0, expChar (x • d) ∈ U) :
    ∃ s ∈ 𝓝 (0 : C), ∀ f, HolOn U f → ∃ a : ℕ → C, ∀ x ∈ s, HasSum (fun n => x ^ n • a n) (f (expChar (x • d))) := by
  have af := (Chars.affinoid_ball (p := p) (G := 𝒯.G) (C := C) one_half_lt_one).mono (Set.inter_subset_right (s := U))
  obtain ⟨j, H⟩ := exists_disc p (k.and (ev_exp hc hd one_half_pos))
  have t0 := pow_ne_zero j (Runge.p_ne p C)
  generalize (p : C) ^ j = t at H t0
  refine ⟨_, ((continuous_id.div_const t).norm.tendsto 0).eventually_lt_const (u := 1) (by simp), fun f h => ?_⟩
  obtain ⟨F, M, u, bd⟩ := exists_seq (h _ Set.inter_subset_left af) af
  have m (x le) := Set.mem_inter (H x le).1 (H x le).2.1
  obtain ⟨φ, s⟩ : ∃ φ : ℕ → 𝒯.G → C, ∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => x ^ n • φ n) (fn (expChar ((x * t) • d))) := ⟨_, fun x le => hasSum_exp (H x le).2.2⟩
  have c (L : (𝒯.G → C) →L[C] C) {M : ℝ} (le : ∀ χ ∈ U ∩ Chars.ball C .univ (1 / 2), ‖L (fn χ)‖ ≤ M) : ∀ n, ‖L (φ n)‖ ≤ M :=
    cauchy p (fun x e => by simpa only [map_smul] using L.hasSum (s (algebraMap _ C x) (by simp [e]))) (C := C) fun x e => le _ (m (algebraMap _ C x) (by simp [e]))
  have ex (n : ℕ) : ∃ a, Tendsto (fun j => F j (φ n)) atTop (𝓝 a) := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.2 fun ε e => by
    refine (Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn _ (half_pos e)).imp fun N h i a j b => ?_
    simp only [dist_eq_norm] at h ⊢
    exact (c (F i - F j) (fun χ m => (h i a j b χ m).le) n).trans_lt (half_lt_self e)
  choose a ha using ex
  refine ⟨fun n => (t ^ n)⁻¹ • a n, fun x (lt : ‖x / t‖ < 1) => ?_⟩
  have sm := (summable_geometric_of_lt_one (norm_nonneg _) lt).mul_right M
  have le (j n) : ‖(x / t) ^ n • F j (φ n)‖ ≤ ‖x / t‖ ^ n * M := by rw [norm_smul, norm_pow]; gcongr; exact c _ (bd j) n
  have li (n) := (ha n).const_smul ((x / t) ^ n)
  have := tendsto_tsum_of_dominated_convergence sm li (.of_forall le)
  simp only [← map_smul, fun j => ((F j).hasSum (s _ lt.le)).tsum_eq] at this
  have := (sm.of_norm_bounded fun n => le_of_tendsto' (li n).norm (le · n)).hasSum_iff.2 (tendsto_nhds_unique this (u.tendsto_at (m _ lt.le)))
  rw [div_mul_cancel₀ _ t0] at this
  simpa only [smul_smul, ← div_eq_mul_inv, div_pow] using this

theorem exists_jet (B : AffinoidBanachRing p U) (ev : ∀ᶠ x in 𝓝 0, γ.pt x ∈ U) : ∃ j : B.R →ₐ[C] C⟦X⟧, (∀ n, Continuous fun a => (j a).coeff n) ∧
    (∀ a, (j a).constantCoeff = B.ev γ.χ a) ∧ ∀ a f, (∀ᶠ x in 𝓝 0, B.ev (γ.pt x) a = f (γ.pt x)) → j a = γ.jet f := by
  obtain ⟨Δ, disc, ser⟩ := series_unif (U := {χ | γ.χ * χ.comp (.id _) ∈ U}) (cont_dlog γ) (dlog_mul γ) ev
  have (a : B.R) : ∃ s : C⟦X⟧, ∀ x ∈ Δ, HasSum (fun n => x ^ n • s.coeff n) (B.ev (γ.pt x) a) := by
    obtain ⟨c, h⟩ := ser _ (An.HolOn.affine (X := U) (fun _ h _ => (B.approx a).mono h) γ.χ (.id _))
    exact ⟨.mk c, by simp only [PowerSeries.coeff_mk]; exact h⟩
  choose j unif using this
  have sum (a) := eventually_of_mem disc (unif a)
  have jet (a) (f : _ → C) (e : ∀ᶠ x in 𝓝 0, B.ev (γ.pt x) a = f (γ.pt x)) : j a = γ.jet f := (γ.jet_eq ((e.and (sum a)).mono fun x h => h.1 ▸ h.2)).symm
  have self (a) := jet a (B.ev · a) (.of_forall fun _ => rfl)
  have cst (a) : j (algebraMap C _ a) = .C a := (jet _ (fun _ => a) (.of_forall fun _ => ev_alg ..)).trans (γ.jet_const a)
  have add (a b) : j (a + b) = j a + j b := (self _).trans <| γ.jet_eq <| ((sum a).and (sum b)).mono fun x h => by simpa only [map_add, smul_add] using h.1.add h.2
  have mul (a b) : j (a * b) = j a * j b := (self _).trans <| γ.jet_eq <| ((sum a).and (sum b)).mono fun x h => by
    have : NonarchimedeanRing C := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
    have key {f g : ℕ → C} {a b} (h : HasSum f a) (k : HasSum g b) : HasSum (fun n : ℕ => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f x.1 * g x.2) (a * b) := by
      have s := (h.mul_of_nonarchimedean k).summable
      rw [← h.tsum_eq, ← k.tsum_eq, h.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal k.summable s]; exact (summable_sum_mul_antidiagonal_of_summable_mul s).hasSum
    rw [RingHom.map_mul]
    refine (key h.1 h.2).congr_fun fun n => ?_
    simp only [PowerSeries.coeff_mul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x m => by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; ring
  refine ⟨⟨.mk' ⟨⟨j, by simpa using cst 1⟩, mul⟩ add, cst⟩, fun n => ?_, fun a => ?_, jet⟩
  · obtain ⟨e, he⟩ := An.Runge.exists_disc p (ev.and disc)
    refine AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (fun a => (j a).coeff n) (by simp [add])) ‖((p : C) ^ e) ^ n‖⁻¹ fun a => ?_
    have := An.Runge.p_ne p C
    rw [le_inv_mul_iff₀ (norm_pos_iff.2 (pow_ne_zero n (pow_ne_zero e this))), ← norm_mul]
    exact An.Runge.cauchy p (C := C) (a := fun n => ((p : C) ^ e) ^ n * (j a).coeff n) (f := fun x => B.ev (γ.pt (algebraMap _ C x * p ^ e)) a)
      (fun x h => by simpa only [smul_eq_mul, mul_pow, mul_assoc] using unif a _ (he (algebraMap _ C x) (by simp [h])).2) (fun _ _ => B.le ..) n
  · show (j a).constantCoeff = _
    rw [← γ.pt_zero, (sum a).self_of_nhds.unique (hasSum_single 0 (by simp +contextual))]; simp

theorem exists_germ {Q : Chars 𝒯.G C → Prop} (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, Q y.2) (ty : OfType (γ.κ.comp 𝒯.S.π) k) (hT : T ≠ .univ) (sub : cmType K t ⊆ T)
    (hk : ∀ σ ∈ T, k σ = 0) : ∃ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U ∧ γ.χ ∈ U ∧ ∃ (B : AffinoidBanachRing p U) (G : LocalAtP.Germ K C t) (q : B.R →ₐ[C] G.R), Continuous q ∧
      (∀ u, (G.χ u : G.R) = q ((γ.χ (𝒯.S.π u) : C)⁻¹ • (B.ψ (𝒯.S.π u) : B.R))) ∧ (∀ σ ∈ T, L.wt G.χ σ = 0) ∧
      (∀ a f, (∀ χ ∈ U, B.ev χ a = f χ) → G.jet (q a) = γ.jet f) ∧ (∀ a, G.centre (q a) = B.ev γ.χ a) ∧
      ∀ f ∈ G.far, ∃ χ ∈ U, Q χ ∧ ∀ a, f (q a) = B.ev χ a := by
  obtain ⟨U, le, aff, H⟩ := far_dense h hT sub ((Chars.affinoid_ball (p := p) one_half_lt_one).affine γ.χ (.id _))
  have ev := (An.Runge.ev_exp (p := p) (cont_dlog γ) (dlog_mul γ) one_half_pos).mono fun x h =>
    H (γ.pt x) ⟨_, h.1, rfl⟩ <| An.Runge.hyp_shift (fun σ _ => γ.centre.wt_eq σ) fun σ s => (wt_eq_of_units _ (x * k ·) fun u e => by
      rw [algebraLog_eq_padicLog]; exact (h.2 _).2.trans (by simp [dlog_unit ty e, Finset.mul_sum])).trans (by simp [hk σ s])
  have mem : γ.χ ∈ U := γ.pt_zero ▸ ev.self_of_nhds.1
  obtain ⟨B⟩ := Companions₂.RigidExponentials.nonempty_banach_ring_of_affinoid p aff ⟨_, mem⟩
  obtain ⟨j, cont, zero, jet⟩ := exists_jet γ B (ev.mono fun _ h => h.1)
  let Z := {χ // χ ∈ U ∧ Q χ ∧ IsFar (χ.comp 𝒯.S.π)}
  obtain ⟨I, hI⟩ : ∃ I : Ideal B.R, ∀ a, a ∈ I ↔ ∀ χ : Z, B.ev χ a = 0 := ⟨⨅ χ : Z, RingHom.ker (B.ev χ), fun _ => Ideal.mem_iInf⟩
  have ker (a) (h : a ∈ I) : j a = 0 := by
    rw [jet a (fun _ => 0) (ev.mono fun _ k => k.2 _ (B.approx a) fun χ m f => (hI a).1 h ⟨χ, m, f⟩), γ.jet_const, map_zero]
  have : IsClosed (I : Set B.R) := by
    rw [show (I : Set B.R) = ⋂ χ : Z, {a | B.ev χ a = 0} by ext; simp [hI]]; exact isClosed_iInter fun χ => isClosed_eq (B.hom_ev _).cont continuous_const
  have bd (x : B.R ⧸ I) (r : ℝ) (h : ∀ a, Ideal.Quotient.mk I a = x → r ≤ ‖a‖) : r ≤ ‖x‖ := le_of_forall_pos_lt_add fun ε e =>
    (Ideal.Quotient.norm_mk_lt x e).elim fun a k => (h a k.1).trans_lt k.2
  have := (Ideal.Quotient.liftₐ I j ker).toRingHom.domain_nontrivial
  have : NormOneClass (B.R ⧸ I) := ⟨((Ideal.Quotient.norm_mk_le I 1).trans norm_one.le).antisymm (one_le_norm_one _)⟩
  have : IsUltrametricDist (B.R ⧸ I) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => le_of_forall_pos_lt_add fun ε e => by
    obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.norm_mk_lt x e
    obtain ⟨b, rfl, hb⟩ := Ideal.Quotient.norm_mk_lt y e
    rw [← max_add_add_right]
    exact ((Ideal.Quotient.norm_mk_le I (a + b)).trans (IsUltrametricDist.norm_add_le_max a b)).trans_lt (max_lt_max ha hb)
  have : IsScalarTower (PadicAlgCl p) C B.R := .of_algebraMap_eq fun a => by rw [B.up_eq, B.lin]
  have (χ : Z) : ∃ f : B.R ⧸ I →A[C] C, ∀ a, f (Ideal.Quotient.mk I a) = B.ev χ a :=
    ⟨⟨Ideal.Quotient.liftₐ I ⟨B.ev χ, ev_alg B χ⟩ fun a h => (hI a).1 h χ, continuous_coinduced_dom.2 (B.hom_ev χ).cont⟩, fun _ => rfl⟩
  choose f hf using this
  have lin : IsLin p (Ideal.Quotient.mk I) := fun _ => rfl
  obtain ⟨χ, sp⟩ : ∃ χ, Spec (Ideal.Quotient.mk I) (B.char (γ.χ.comp 𝒯.S.π)⁻¹) χ := ⟨_, (lin.isHom continuous_quot_mk).spec _⟩
  have w (σ) (s : σ ∈ T) : L.wt χ σ = 0 := by
    rw [sp.wt_eq lin, B.ext (L.wt _ σ) 0 fun χ m => by rw [← (B.spec _ m).wt_eq (B.lin_ev χ), L.wt_mul, L.wt_inv, γ.centre.wt_eq, le m σ s]; simp, map_zero]
  refine ⟨U, fun χ m σ s => le m σ (sub s), aff, mem, B,
    { R := B.R ⧸ I, χ, rigid := fun σ s => w σ (sub s), jet := Ideal.Quotient.liftₐ I j ker, cont := fun n => continuous_coinduced_dom.2 (cont n),
      one := fun u => ?_, far := .range f, bdd := ?_, isFar := ?_, dense := ?_ }, Ideal.Quotient.mkₐ C I, continuous_quot_mk,
    fun u => (sp.eq u).symm.trans (congrArg (Ideal.Quotient.mk I) ?_), w, fun a g e => jet a g (ev.mono fun _ h => e _ h.1), zero, ?_⟩
  · rw [← sp.eq]; exact (zero _).trans (((B.spec _ mem).eq u).trans (by simp))
  · rintro _ ⟨χ, rfl⟩ x; exact bd x _ fun a e => by rw [← e, hf]; exact B.le ..
  · rintro _ ⟨ψ, rfl⟩ δ n ty
    have : push (f ψ).toRingHom (f ψ).continuous χ = (γ.χ.comp 𝒯.S.π)⁻¹ * ψ.1.comp 𝒯.S.π := Chars.ext_val fun u => by
      rw [← (B.spec _ ψ.2.1).eq, ← hf, sp.eq]; rfl
    rw [this, ← mul_assoc]; exact ψ.2.2.2 _ _ (LinearDevissage.ofType_mul ty (LinearDevissage.ofType_inv γ.centre))
  · exact Ideal.Quotient.mk_surjective.forall.2 fun a h => Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).2 fun χ => (hf χ a).symm.trans (h _ ⟨χ, rfl⟩))
  · rw [Algebra.smul_def, B.up_eq, ← Units.val_inv_eq_inv_val]; rfl
  · rintro _ ⟨χ, rfl⟩; exact ⟨χ, χ.2.1, χ.2.2.1, hf χ⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
