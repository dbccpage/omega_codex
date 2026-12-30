import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
noncomputable section
namespace ArtinSoluble.P
open Filter Topology ClassFieldsTheory.LA Log
open PadicHodge hiding io
variable {p : ℕ} [hp : Fact p.Prime] {H H' : Subgroup (Γ p)} {l l' : Γ p → Qp p}
  {μ ν : Γ p → (Qp p)ˣ} {s g : Γ p} {a b : Qp p}

abbrev logOf (μ : Γ p → (Qp p)ˣ) (g : Γ p) : Qp p := padicLogarithm (μ g : Qp p)

namespace PadicPeriodWeights

theorem compactSpace (ho : IsOpen (H : Set (Γ p))) : CompactSpace H :=
  isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen ho).isCompact

def hom (h : IsChar H μ) : H →ₜ* (Qp p)ˣ :=
  let f : H →* (Qp p)ˣ := MonoidHom.mk' (fun g => μ g) fun a b => h.1 a a.2 b b.2
  ⟨f, Continuous.of_coeHom_comp (f := f) h.2.restrict⟩

theorem norm_eq (h : IsChar H μ) (ho : IsOpen (H : Set (Γ p))) (hg : g ∈ H) : ‖(μ g : Qp p)‖ = 1 :=
  have := compactSpace ho; Log.norm_char (hom h) ⟨g, hg⟩

theorem isHom_log (h : IsChar H μ) (ho : IsOpen (H : Set (Γ p))) : IsHom H (logOf μ) :=
  have := compactSpace ho
  ⟨fun a ha b hb => padicLog_char_mul (hom h) ⟨a, ha⟩ ⟨b, hb⟩,
    continuousOn_iff_continuous_restrict.2 (continuous_padicLog_char₂ (hom h))⟩

theorem isChar_eps : IsChar H epsL := ⟨fun a ha b hb => Units.ext (Ch_holds_ep.mul a ha b hb), continuous_padicCyclotomicChar₂.continuousOn⟩

theorem logEps_eq (g : Γ p) : algebraMap _ (Qp p) (logEps g) = logOf epsL g :=
  (padicLog_algebraMap (PadicInt.isUnit_iff.1 (Units.isUnit _))).symm

theorem gal_logEps (s g : Γ p) : s (logOf epsL g) = logOf epsL g := by rw [← logEps_eq, s.commutes]

theorem hasWt_iff : HasWt l s a ↔ Cob fun g => toPadicComplex₂ (s⁻¹ (l g) - logOf epsL g * s⁻¹ a) := by
  simp only [HasWt, Algebra.smul_def, logEps_eq, map_sub s⁻¹, map_mul s⁻¹, gal_logEps]; rfl

theorem exists_exp (h : IsHom H l) (ho : IsOpen (H : Set (Γ p))) : ∃ U ≤ H, IsOpen (U : Set (Γ p)) ∧
    ∃ φ, Ch U φ ∧ ∀ g ∈ U, Nr (toPadicComplex₂ (φ g)) ∧ padicLogarithm (φ g) = l g := by
  have l1 : l 1 = 0 := by simpa using h.1 1 H.one_mem 1 H.one_mem
  obtain ⟨U, o, hU⟩ := ex_open ((ev_open ho).and ((h.2.continuousAt (ev_open ho)).norm.tendsto.eventually_lt_const
    (u := ‖(p : ℂ_[p])‖) (by rw [l1, norm_zero]; exact ClassFieldsTheory.LA.p_pos)))
  have : ∀ g ∈ U, ∃ u, Nr (toPadicComplex₂ u) ∧ ClassFieldsTheory.LA.lg (toPadicComplex₂ u) = toPadicComplex₂ (l g) := fun g hg => by
    obtain ⟨u, nr, e⟩ := exists_padicLog_eq₂ ((norm_toCp_eq _).trans_lt (hU g hg).2)
    obtain ⟨u, rfl⟩ := exists_toCp_eq_of_eventually_fixed (c := u) ((ev_fix (l g)).mono fun t h =>
      eq_of_padicLog_eq₂ (nr.σ t) nr (by rw [← sigmaC_lg_eq_lg_sigmaC nr, e, galois_toCp_comm, h]))
    exact ⟨u, nr, e⟩
  choose! φ nr e using this
  have le : U ≤ H := fun g hg => (hU g hg).1
  have pl := fun g hg => toPadicComplex₂.injective ((toCp_padicLog_eq_lg (nr g hg)).trans (e g hg))
  refine ⟨U, le, o, φ, ⟨eq_one_of_padicLog_eq_zero (nr_iff.1 (nr 1 U.one_mem)) ((pl 1 U.one_mem).trans l1),
    fun a ha b hb => toPadicComplex₂.injective ?_, fun g hg => ?_⟩, fun g hg => ⟨nr g hg, pl g hg⟩⟩
  · rw [map_mul]
    refine eq_of_padicLog_eq₂ (nr _ (mul_mem ha hb)) ((nr a ha).mul (nr b hb)) ?_
    rw [ClassFieldsTheory.LA.padicLog_mul₃ (nr a ha) (nr b hb), e a ha, e b hb, e _ (mul_mem ha hb), h.1 a (le ha) b (le hb), map_add]
  · refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 (h.2.mono le g hg)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [e t ht, e g hg, ← map_sub, norm_toCp_eq] using norm_padicLog_sub_padicLog₂ (nr t ht) (nr g hg)

open PhiModuleTheory.T PhiModuleTheory.T.CyclotomicGenerator in
theorem tate_h1 (ho : IsOpen (H : Set (Γ p))) {w : Γ p → ℂ_[p]} (hc : ContinuousOn w H)
    (hw : ∀ g ∈ H, ∀ h ∈ H, w (g * h) = w g + σC g (w h)) :
    ∃ a, Cob fun g => w g - toPadicComplex₂ (logOf epsL g * a) := by
  have A := isSemilinearAction_padicComplex p
  have le : CyclotomicKernelSubgroup₃ H ≤ H := (cyclotomicKernelSubgroup_le_level H 0).trans (Hmm_le H 0)
  have L := isHom_log (isChar_eps (H := H)) ho
  obtain ⟨b, hb⟩ := additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC H w A ho (hc.mono le) fun g hg h hh => hw g (le hg) h (le hh)
  obtain ⟨C, -, hC⟩ := normalisedTracesExist_holds p
  obtain ⟨m, hm⟩ := hC H ho
  obtain ⟨γ, R, t⟩ := hm m le_rfl
  have gn : IsTowerGenerator H m γ := ⟨t.mem.1, t.two, t.gen⟩
  have ne : chi γ ≠ 1 := fun e => (zpow_pos (Nat.cast_pos.2 hp.out.pos) _).ne' (t.gen.symm.trans (by simp [e]))
  obtain ⟨x, hx⟩ : ∃ x, x = w γ - (σC γ b - b) := ⟨_, rfl⟩
  have fx : Fxd σC (CyclotomicKernelSubgroup₃ H) x := fun h hh => by
    have k : γ⁻¹ * h * γ ∈ CyclotomicKernelSubgroup₃ H := CyclotomicGenerator.mem_cyclotomicKernelSubgroup (mul_mem (mul_mem (inv_mem gn.mem) (le hh)) gn.mem)
      (by rw [chi_mul, chi_mul, CharacterPowerDensity.chi_eq_one hh, mul_one, chi_inv_mul])
    have e := hw γ gn.mem _ (le k)
    rw [hb _ k, map_sub, ← A.mul, show γ * (γ⁻¹ * h * γ) = h * γ by group, hw h (le hh) γ gn.mem,
      hb h hh, A.mul] at e
    rw [hx, map_sub, map_sub]; linear_combination e
  have fR := t.fix x fx
  have fR' : Fxd σC (CyclotomicKernelSubgroup₃ H) (R x) := fun h hh => fR h (cyclotomicKernelSubgroup_le_level H m hh)
  have fd : Fxd σC (CyclotomicKernelSubgroup₃ H) (x - R x) := fun h hh => by rw [map_sub, fx h hh, fR' h hh]
  obtain ⟨y, fy, -, hy⟩ := t.surj _ fd (by simpa [t.id _ fR] using t.add _ _ fd fR')
  obtain ⟨c, ec⟩ := exists_toCp_eq_of_eventually_fixed ((ev_open (Hmm_open ho m)).mono fR)
  have nz : ∀ z : ℤ_[p], ‖algebraMap ℤ_[p] (Qp p) z‖ = ‖z‖ := fun z => norm_algebraMap' (Qp p) (z : ℚ_[p])
  have n1 : ‖(epsL γ : Qp p) - 1‖ = ‖chi γ - 1‖ := by rw [← nz, map_sub, map_one]; rfl
  have l0 : logOf epsL γ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_padicLogarithm (by rw [n1, ← map_natCast (algebraMap ℤ_[p] _), nz]; exact gn.lt), n1]
    simpa [sub_eq_zero]
  obtain ⟨a, rfl⟩ : ∃ a, logOf epsL γ * a = c := ⟨_, mul_div_cancel₀ _ l0⟩
  let v g := w g - toPadicComplex₂ (logOf epsL g * a) - (σC g (b + y) - (b + y))
  have vm : ∀ g ∈ H, v (γ * g) = σC γ (v g) := fun g hg => by
    have fa : γ a = a := mul_left_cancel₀ l0 (toPadicComplex₂.injective (by
      have := fR γ t.mem; rwa [← ec, galois_toCp_comm, map_mul γ, gal_logEps] at this))
    simp only [v, hw γ gn.mem g hg, L.1 γ gn.mem g hg, A.mul, map_sub, map_add, galois_toCp_comm, add_mul,
      map_mul γ, gal_logEps, fa]
    linear_combination -hx - ec - hy
  refine ⟨a, b + y, (ev_open (Hmm_open ho m)).mono fun g hg => sub_eq_zero.1 ?_⟩
  obtain ⟨𝓕, n, h, hh, T⟩ := CharacterPowerDensity.dense_pts (Hmm_open ho m) t.mem ne gn.lt (fun g hg => t.gen ▸ hg.2) hg
  replace hh := Hinf_le_Hinf_of_le (Hmm_le H m) hh
  have v0 : ∀ k : ℕ, v (γ ^ k * h) = 0 := fun k => by
    induction k with
    | zero => simp [v, logOf, hb h hh, fy h hh, CharacterPowerDensity.cyclotomicCharacter_eq_one_of_mem_kernel hh]
    | succ k ih => rw [pow_succ', mul_assoc, vm _ (mul_mem (H.pow_mem gn.mem k) (le hh)), ih, map_zero]
  have cv : ContinuousOn v H := (hc.sub ((continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn
    (L.2.mul continuousOn_const))).sub ((A.cont _).sub continuous_const).continuousOn
  exact tendsto_nhds_unique ((cv.continuousAt (ho.mem_nhds hg.1)).tendsto.comp T)
    (tendsto_const_nhds.congr fun r => (v0 (n r)).symm)

theorem isHom_gal (h : IsHom H l) (s : Γ p) : IsHom H fun g => s (l g) :=
  ⟨fun a ha b hb => by simp only [h.1 a ha b hb, map_add], (isometry_gal s).continuous.comp_continuousOn h.2⟩

end PadicPeriodWeights
open PadicPeriodWeights

namespace HasWt

theorem congr (h : HasWt l s a) (e : ∀ᶠ g in 𝓝 1, l g = l' g) : HasWt l' s a :=
  hasWt_iff.2 ((hasWt_iff.1 h).congr (e.mono fun g e => by rw [e]))

theorem zero : HasWt (fun _ => 0) s 0 := hasWt_iff.2 ⟨0, by simp⟩

theorem add (h : HasWt l s a) (k : HasWt l' s b) : HasWt (fun g => l g + l' g) s (a + b) :=
  hasWt_iff.2 (((hasWt_iff.1 h).add (hasWt_iff.1 k)).congr
    (.of_forall fun g => by simp only [map_add, map_sub, map_mul]; ring))

theorem const_mul (h : HasWt l s a) (c : Qp p) : HasWt (fun g => c * l g) s (c * a) :=
  hasWt_iff.2 (((hasWt_iff.1 h).smul (s⁻¹ c)).congr
    (.of_forall fun g => show toPadicComplex₂ _ * _ = _ by simp only [map_sub, map_mul]; ring))

theorem neg (h : HasWt l s a) : HasWt (fun g => -l g) s (-a) := by simpa using h.const_mul (-1)

theorem sub (h : HasWt l s a) (k : HasWt l' s b) : HasWt (fun g => l g - l' g) s (a - b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {ι : Type} (t : Finset ι) {l : ι → Γ p → Qp p} {a : ι → Qp p} (h : ∀ i, HasWt (l i) s (a i)) :
    HasWt (fun g => ∑ i ∈ t, l i g) s (∑ i ∈ t, a i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using zero
  | cons i t _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem eps : HasWt (logOf epsL) s 1 :=
  hasWt_iff.2 ⟨0, .of_forall fun g => by simp only [gal_logEps, map_one, mul_one, sub_self, map_zero]⟩

theorem unique (h : HasWt l s a) (k : HasWt l s b) : a = b := by
  refine sub_eq_zero.1 ((map_eq_zero s⁻¹).1 (not_cob ((hasWt_iff.1 (k.sub h)).congr ?_)))
  filter_upwards [eventually_near_one_padicCyclotomicChar] with g hg
  change _ = toPadicComplex₂ _ * ClassFieldsTheory.LA.lg (toPadicComplex₂ (epsL g : Qp p))
  rw [← toCp_padicLog_eq_lg hg]; simp only [map_sub, map_mul]; ring

theorem wtHom_eq (h : HasWt l s a) : wtHom l s = a := unique (Classical.epsilon_spec ⟨a, h⟩) h
theorem wt_eq (h : HasWt (logOf μ) s a) : wt μ s = a := h.wtHom_eq

theorem conj (h : HasWt l s a) (t : Γ p) : HasWt (fun g => l (t⁻¹ * g * t)) (s * t⁻¹) a := by
  obtain ⟨β, h⟩ := hasWt_iff.1 h
  refine hasWt_iff.2 ⟨σC t β, ?_⟩
  filter_upwards [((by fun_prop : Continuous fun g => t⁻¹ * g * t).tendsto' 1 1 (by simp)).eventually h] with g e
  have k : logOf epsL (t⁻¹ * g * t) = logOf epsL g := by
    have m := fun a b => (isHom_log (isChar_eps (p := p) (H := ⊤)) isOpen_univ).1 a trivial b trivial
    rw [m, add_comm, ← m, mul_inv_cancel_left]
  have := congrArg (σC t) e
  rwa [galois_toCp_comm, map_sub t, map_mul t, gal_logEps, k, map_sub (σC t), ← (PhiModuleTheory.T.isSemilinearAction_padicComplex p).mul,
    show t * (t⁻¹ * g * t) = g * t by group, (PhiModuleTheory.T.isSemilinearAction_padicComplex p).mul] at this

theorem gal (h : HasWt l s a) (t : Γ p) : HasWt (fun g => t (l g)) (t * s) (t a) := by
  have : ∀ x, (t * s)⁻¹ (t x) = s⁻¹ x := fun x => by rw [← AlgEquiv.mul_apply]; congr 1; group
  simpa only [hasWt_iff, this] using h

end HasWt

theorem IsHom.hasWt (h : IsHom H l) (ho : IsOpen (H : Set (Γ p))) (s : Γ p) : HasWt l s (wtHom l s) := by
  replace h := isHom_gal h s⁻¹
  obtain ⟨U, le, o, φ, ch, e⟩ := exists_exp h ho
  obtain ⟨W, oW, hW⟩ := ex_open ((ev_open o).and (ch.fix o))
  have le' : W ≤ H := fun g hg => le (hW g hg).1
  obtain ⟨a, ha⟩ := tate_h1 oW (w := fun g => toPadicComplex₂ (s⁻¹ (l g)))
    ((continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn (h.2.mono le')) fun g hg k hk => by
      obtain ⟨nr, e⟩ := e k (hW k hk).1
      have m := h.1 g (le' hg) k (le' hk)
      beta_reduce at m e ⊢
      rw [m, map_add, galois_toCp_comm, ← e, ← padicLogarithm_galois ((norm_toCp_eq _).symm.trans nr.norm), (hW g hg).2 k (hW k hk).1]
  exact Classical.epsilon_spec (p := HasWt l s) ⟨s a, hasWt_iff.2 (by
    simpa only [show s⁻¹ (s a) = a from s.symm_apply_apply a, map_sub] using ha)⟩

theorem IsChar.hasWt (h : IsChar H μ) (ho : IsOpen (H : Set (Γ p))) (s : Γ p) : HasWt (logOf μ) s (wt μ s) :=
  (isHom_log h ho).hasWt ho s

theorem IsHom.hasWt_unram (h : IsHom H l) (ho : IsOpen (H : Set (Γ p))) (u : ∀ g ∈ H, Deg g 0 0 → l g = 0) :
    HasWt l s 0 := by
  obtain ⟨U, le, o, φ, ch, e⟩ := exists_exp (isHom_gal h s⁻¹) ho
  refine hasWt_iff.2 ((ch.unr o fun g hg d => eq_one_of_padicLog_eq_zero (nr_iff.1 (e g hg).1) ?_).cob.congr
    ((ev_open o).mono fun g hg => (toCp_padicLog_eq_lg (e g hg).1).symm.trans ?_))
  · rw [(e g hg).2, u g (le hg) d, map_zero]
  · rw [(e g hg).2, map_zero, mul_zero, sub_zero]

theorem wtHom_congr (e : ∀ᶠ g in 𝓝 1, l g = l' g) : wtHom l s = wtHom l' s :=
  congrArg Classical.epsilon (funext fun _ => propext ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => .symm)⟩)

theorem wt_congr (ho : IsOpen (H : Set (Γ p))) (e : Set.EqOn μ ν H) : wt μ s = wt ν s :=
  wtHom_congr ((ev_open ho).mono fun g hg => by rw [e hg])

theorem wtHom_conj (t : Γ p) : wtHom (fun g => l (t⁻¹ * g * t)) s = wtHom l (s * t) :=
  congrArg Classical.epsilon (funext fun _ => propext
    ⟨fun h => by simpa [mul_assoc] using h.conj t⁻¹, fun h => by simpa using h.conj t⟩)

theorem IsHom.wtHom_mul_right (h : IsHom H l) (ho : IsOpen (H : Set (Γ p))) (hg : g ∈ H) :
    wtHom l (s * g) = wtHom l s :=
  (wtHom_conj g).symm.trans (wtHom_congr ((ev_open ho).mono fun t ht => by
    have m := mul_mem (inv_mem hg) ht
    rw [h.1 _ m _ hg, add_comm, ← h.1 _ hg _ m, mul_inv_cancel_left]))

theorem IsChar.wt_mul_right (h : IsChar H μ) (ho : IsOpen (H : Set (Γ p))) (hg : g ∈ H) :
    wt μ (s * g) = wt μ s := (isHom_log h ho).wtHom_mul_right ho hg

@[simp] theorem wt_eps : wt epsL s = 1 := HasWt.eps.wt_eq

theorem wt_mul (ho : IsOpen (H : Set (Γ p))) (h : IsChar H μ) (k : IsChar H ν) : wt (μ * ν) s = wt μ s + wt ν s :=
  HasWt.wt_eq (((h.hasWt ho s).add (k.hasWt ho s)).congr
    ((ev_open ho).mono fun _ hg => (padicLogarithm_mul₂ (norm_eq h ho hg) (norm_eq k ho hg)).symm))

theorem wt_zpow (ho : IsOpen (H : Set (Γ p))) (h : IsChar H μ) (n : ℤ) : wt (μ ^ n) s = n * wt μ s :=
  HasWt.wt_eq (((h.hasWt ho s).const_mul n).congr
    ((ev_open ho).mono fun _ hg => by simp [logOf, padicLogarithm_zpow (norm_eq h ho hg)]))

theorem wt_inv (ho : IsOpen (H : Set (Γ p))) (h : IsChar H μ) : wt μ⁻¹ s = -wt μ s := by
  simpa using wt_zpow (s := s) ho h (-1)

theorem wt_of_finOrder (ho : IsOpen (H : Set (Γ p))) (h : ∀ g ∈ H, IsOfFinOrder (μ g)) : wt μ s = 0 :=
  HasWt.wt_eq (HasWt.zero.congr ((ev_open ho).mono fun g hg =>
    have f := Units.isOfFinOrder_val.2 (h g hg); ((padicLogarithm_eq_zero_iff f.norm_eq_one).2 f).symm))

theorem wt_along {σ : Type} [Fintype σ] [DecidableEq σ] (ho : IsOpen (H : Set (Γ p))) {π : Γ p → σ → ℤ_[p]}
    (h : IsHom H π) (χ : Chars p σ) : wt (along π χ) s =
      ∑ i, padicLogarithm (χ (.ofAdd (Pi.single i 1)) : Qp p) * wtHom (fun g => algebraMap ℚ_[p] _ (π g i)) s :=
  HasWt.wt_eq ((HasWt.sum _ fun i => (IsHom.hasWt (H := H) (l := fun g => algebraMap ℚ_[p] _ (π g i))
    ⟨fun a ha b hb => by simp [h.1 a ha b hb], (continuous_algebraMap ℚ_[p] (Qp p)).comp_continuousOn
      (continuous_subtype_val.comp_continuousOn (continuousOn_pi.1 h.2 i))⟩ ho s).const_mul _).congr
    (.of_forall fun g => ((padicLog_char_eq_sum χ _).trans (by simp only [mul_comm])).symm))

theorem weight_eq_neg_of_hodgeTateWeight (ho : IsOpen (H : Set (Γ p))) (h : IsChar H μ) {ρ : LRep p 1}
    (e : ∀ g ∈ H, (ρ g).val 0 0 = μ g) {i : ℤ} (ht : HasHT H ρ s {i}) : wt μ s = -i := by
  obtain ⟨j, hj, per⟩ := per_ht ho ht rfl
  obtain rfl := Multiset.mem_singleton.1 hj
  have ch : Ch H fun g => μ g := ⟨congrArg Units.val (map_one (hom h)), fun a ha b hb => by simp [h.1 a ha b hb], h.2⟩
  have t := ((ch.gal s⁻¹).tend ho).mul ((Ch_holds_ep.tend ho).zpow₀ j (.inl one_ne_zero))
  rw [one_zpow, one_mul] at t
  refine HasWt.wt_eq (hasWt_iff.2 (per.cob.congr ?_))
  filter_upwards [ev_open ho, tend_nr t (Log.norm_p_pos (p := p))] with g hg nr
  have n1 := norm_eq h ho hg
  have n2 := norm_eq isChar_eps ho hg
  rw [e g hg]
  refine (toCp_padicLog_eq_lg (nr_iff.2 nr)).symm.trans (congrArg _ ?_)
  rw [padicLogarithm_mul₂ (((isometry_gal s⁻¹).norm_map_of_map_zero (map_zero _) _).trans n1) (by simp [n2]),
    padicLogarithm_galois n1, padicLogarithm_zpow n2, map_neg, map_intCast]
  ring

end ArtinSoluble.P
