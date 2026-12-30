import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateDeRham
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.P.AtZero
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights Log DeRhamPeriods₂
open PadicHodge hiding io
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {s : Γ p}
theorem nC (a : Qp p) : ‖toPadicComplex₂ a‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem nσ (g : Γ p) (x : ℂ_[p]) : ‖σC g x‖ = ‖x‖ := by first | exact norm_σC g x | exact σC_norm g x
theorem ng (g : Γ p) (a : Qp p) : ‖g a‖ = ‖a‖ := by rw [← nC, ← galois_toCp_comm, nσ, nC]
variable (ho : IsOpen (H : Set (Γ p)))
include ho

open PhiModuleTheory.T PhiModuleTheory.T.CyclotomicGenerator in
theorem ax {δ : ℝ} (δ0 : 0 < δ) {b : ℂ_[p]} (h : ∀ g ∈ CyclotomicKernelSubgroup₃ H, ‖σC g b - b‖ ≤ δ) : ∃ c, ‖b - c‖ ≤ p * δ ∧ ∀ g ∈ CyclotomicKernelSubgroup₃ H, σC g c = c := by
  obtain ⟨a, ha : ‖b - toPadicComplex₂ a‖ < δ⟩ := ClassFieldsTheory.LA.approx b δ0
  obtain ⟨V, oV, fa⟩ := ex_open (ev_fix a)
  obtain ⟨U, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV V.one_mem
  obtain ⟨S, α, mem, rep, n, fα, one⟩ := ts1 p H U.toSubgroup ho U.isOpen inferInstance
  refine ⟨toPadicComplex₂ (∑ s ∈ S, s (α * a)), ?_, fun g hg => ?_⟩
  · rw [← one_mul b, ← map_one toPadicComplex₂, ← one, map_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s m => ?_
    rw [map_mul, map_mul, ← mul_sub, ← sub_add_sub_cancel b (σC s b), ← galois_toCp_comm s a, ← map_sub]
    exact norm_mul_le_of_le (by rwa [nC, ng]) (norm_add_le_of_norm_le₄ ((norm_sub_rev _ _).trans_le (h s (mem s m))) ((nσ _ _).trans_le ha.le))
  choose! r hr un using rep
  have back : ∀ g ∈ CyclotomicKernelSubgroup₃ H, ∀ s ∈ S, r (g⁻¹ * r (g * s)) = s := fun g hg s m => have k := hr _ (mul_mem hg (mem s m))
    (un _ (mul_mem (inv_mem hg) (mem _ k.1)) s ⟨m, by simpa [mul_assoc] using inv_mem k.2⟩).symm
  rw [galois_toCp_comm, map_sum g]; congr 1
  refine Finset.sum_nbij' (fun s => r (g * s)) (fun s => r (g⁻¹ * s)) (fun s m => (hr _ (mul_mem hg (mem s m))).1)
    (fun s m => (hr _ (mul_mem (inv_mem hg) (mem s m))).1) (back g hg) (by simpa using back _ (inv_mem hg)) fun s m => ?_
  have k := hr _ (mul_mem hg (mem s m))
  exact (r (g * s)).symm_apply_eq.1 (show ((r (g * s))⁻¹ * (g * s)) (α * a) = _ by
    rw [map_mul, fa _ (le k.2), fα _ (mul_mem (inv_mem (mem _ k.1)) (mul_mem hg (mem s m))) k.2])

open PhiModuleTheory.T PhiModuleTheory.T.CyclotomicGenerator in
theorem tate_bd : ∃ C : ℝ, ∀ (w : Γ p → ℂ_[p]) δ, 0 < δ → ContinuousOn w H → (∀ g ∈ H, ∀ h ∈ H, w (g * h) = w g + σC g (w h)) →
    (∀ g ∈ H, ‖w g‖ ≤ δ) → ∃ a, ‖a‖ ≤ C * δ ∧ Cob fun g => w g - toPadicComplex₂ (logOf epsL g * a) := by
  have A := isSemilinearAction_padicComplex p
  have le : CyclotomicKernelSubgroup₃ H ≤ H := (cyclotomicKernelSubgroup_le_level H 0).trans (Hmm_le H 0)
  have L := isHom_log (isChar_eps (H := H)) ho
  obtain ⟨C, C1, hC⟩ := normalisedTracesExist_holds p
  obtain ⟨m, hm⟩ := hC H ho
  obtain ⟨γ, R, t⟩ := hm m le_rfl
  have gn : IsTowerGenerator H m γ := ⟨t.mem.1, t.two, t.gen⟩
  have ne : chi γ ≠ 1 := fun e => (zpow_pos (Nat.cast_pos.2 hp.out.pos) _).ne' (t.gen.symm.trans (by simp [e]))
  refine ⟨C * (1 + 2 * p) / ‖logOf epsL γ‖, fun w δ δ0 hc hw bd => ?_⟩
  obtain ⟨b, nb, hb⟩ : ∃ b, ‖b‖ ≤ p * δ ∧ ∀ h ∈ CyclotomicKernelSubgroup₃ H, w h = σC h b - b := by
    obtain ⟨b, hb⟩ := additive_H1_of_almostEtaleDescent p (ts1 p) ℂ_[p] σC H w A ho (hc.mono le) fun g hg h hh => hw g (le hg) h (le hh)
    obtain ⟨c, n, f⟩ := ax ho δ0 (b := b) fun h m => hb h m ▸ bd h (le m)
    exact ⟨_, n, fun h m => by simp [hb h m, f h m]⟩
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
  have na : ‖a‖ ≤ C * (1 + 2 * p) / ‖logOf epsL γ‖ * δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 l0), ← norm_mul, ← nC, ec, mul_assoc]
    refine (t.bd x fx).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    rw [hx]; exact (norm_sub_le_of_le (bd γ gn.mem) (norm_sub_le_of_le ((nσ γ b).trans_le nb) nb)).trans_eq (by ring)
  refine ⟨a, na, b + y, (ev_open (Hmm_open ho m)).mono fun g hg => sub_eq_zero.1 ?_⟩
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

theorem reps {Q : Γ p → Prop} (h : ∀ᶠ v in 𝓝 1, Q v) : ∃ S : Finset (Γ p), (∀ a ∈ S, a ∈ H) ∧ ∀ g ∈ H, ∃ a ∈ S, ∃ v ∈ H, Q v ∧ g = a * v := by
  obtain ⟨S, m, c⟩ := (H.isClosed_of_isOpen ho).isCompact.elim_nhds_subcover (fun a => {g | Q (a⁻¹ * g)})
    fun a _ => ((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually h
  exact ⟨S, m, fun g hg => let ⟨a, ha, q⟩ := Set.mem_iUnion₂.1 (c hg); ⟨a, ha, _, H.mul_mem (inv_mem (m a ha)) hg, q, by simp⟩⟩

variable (p2 : p ≠ 2)
include p2
theorem equicontinuous_approximate_homs {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ v in 𝓝 (1 : Γ p), ∀ h : Γ p → Qp p, ContinuousOn h H → (∀ g ∈ H, ‖h g‖ ≤ 1) →
    (∀ a ∈ H, ∀ b ∈ H, ‖h (a * b) - (h a + h b)‖ < ε) → ‖h v‖ < ε := by
  obtain ⟨L, _, le, ζ⟩ : ∃ L : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] L ∧ L.fixingSubgroup ≤ H ∧ ∃ ζ : L, IsPrimitiveRoot ζ p := by
    obtain ⟨L, _, le⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) _).1 (ho.mem_nhds H.one_mem)
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) p
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
    exact ⟨L ⊔ .adjoin _ {ζ}, inferInstance, fun _ m => le (IntermediateField.fixingSubgroup_antitone le_sup_left m),
      ⟨ζ, le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self _ ζ)⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 h⟩
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := C.Rec.exists_ab (K := L) p2 ζ
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ε0 (y := ‖(p : Qp p)‖) (by rw [← nC, map_natCast]; exact PadicHodge.norm_p_lt)
  filter_upwards [(L.fixingSubgroup_isOpen.isOpenMap_subtype_val _ ((IsFiniteZpModule.isOpen_range_pow 𝒢 n).preimage (map_continuous A.gal))).mem_nhds
    ⟨(1 : L.fixingSubgroup), ⟨1, (one_pow _).trans (map_one A.gal).symm⟩, rfl⟩]
  rintro _ ⟨v, ⟨x, e⟩, rfl⟩ h c b m
  let N := IsUltrametricDist.ball_openAddSubgroup (Qp p) ε0
  have : DiscreteTopology (Multiplicative (Qp p ⧸ N.toAddSubgroup)) := QuotientAddGroup.discreteTopology N.isOpen
  have z : ∀ x : Qp p, (x : Qp p ⧸ N.toAddSubgroup) = 0 ↔ ‖x‖ < ε := fun x => (QuotientAddGroup.eq_zero_iff x).trans mem_ball_zero_iff
  let f : L.fixingSubgroup →* Multiplicative (Qp p ⧸ N.toAddSubgroup) := .mk' (fun g => .ofAdd (QuotientAddGroup.mk (h g))) fun a b =>
    QuotientAddGroup.eq_iff_sub_mem.2 (mem_ball_zero_iff.2 (m a (le a.2) b (le b.2)))
  have cf : Continuous f := continuous_quot_mk.comp (c.mono le).restrict
  have := PadicPeriodWeights.compactSpace L.fixingSubgroup_isOpen
  have : Finite f.range := (isCompact_range cf).finite_of_discrete
  have pw : ∀ y : f.range, y ^ p ^ n = 1 := by
    rintro ⟨_, g, rfl⟩
    exact Subtype.ext ((z (p ^ n • h g)).2 (by simpa using (mul_le_of_le_one_right (by positivity) (b g (le g.2))).trans_lt hn))
  have := IsFiniteZpModule.of_isPGroup fun y => ⟨n, pw y⟩
  obtain ⟨χ, k⟩ := A.gal_univ f.range ⟨f.rangeRestrict, cf.subtype_mk _⟩
  exact (z _).1 (congrArg Subtype.val ((DFunLike.congr_fun k v).symm.trans ((congrArg χ e).symm.trans ((map_pow χ _ _).trans (pw _)))))

theorem equi' {ε : ℝ} (ε0 : 0 < ε) {G} (le : H ≤ G) : ∀ᶠ v in 𝓝 (1 : Γ p), ∀ μ, ∀ h ∈ Z1 G (ofChar μ), (∀ g ∈ G, ‖h g‖ ≤ 1) →
    (∀ a ∈ H, ‖(μ a).1 - 1‖ < ε) → ‖h v‖ < ε := (equicontinuous_approximate_homs ho p2 ε0).mono fun v k μ h z b n =>
  k h ((DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 z).2.mono le) (fun g m => b g (le m)) fun x hx y hy => by
    rw [(DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 z).1 x (le hx) y (le hy), add_sub_add_left_eq_sub, ← sub_one_mul]
    exact (norm_mul_le_of_le le_rfl (b y (le hy))).trans_lt (by simpa using n x hx)

variable (E : IntermediateField ℚ_[p] (Qp p))
theorem exists_basis {μ} (hμ : IsChar H μ) (hE : ∀ g ∈ H, (μ g).1 ∈ E) : ∃ (S : Finset (Γ p)) (b : S → Γ p → Qp p), (∀ a ∈ S, a ∈ H) ∧
    (∀ a, b a ∈ Z1 H (ofChar μ) ∧ ∀ g ∈ H, ‖b a g‖ ≤ 1 ∧ b a g ∈ E) ∧ ∀ h ∈ Z1 H (ofChar μ), ∀ g ∈ H, h g = (∑ a : S, h a • b a) g := by
  classical
  obtain ⟨S, ⟨mem, nm⟩, min⟩ := exists_minimal_of_wellFoundedLT (fun S : Finset (Γ p) => (∀ a ∈ S, a ∈ H) ∧
      ∀ h ∈ Z1 H (ofChar μ), ∀ r ≥ 0, (∀ a ∈ S, ‖h a‖ ≤ r) → ∀ g ∈ H, ‖h g‖ ≤ r) (by
    obtain ⟨U, o, k⟩ := ex_open ((ev_open ho).and (tend_nr ((ch_of_isChar hμ).tend ho) one_pos))
    obtain ⟨S, mem, rep⟩ := reps ho (equi' o p2 one_pos (G := H) fun g m => (k g m).1)
    refine ⟨S, mem, fun h z r r0 l => ?_⟩
    obtain ⟨x, hx, max : ∀ g ∈ H, ‖h g‖ ≤ ‖h x‖⟩ := (H.isClosed_of_isOpen ho).isCompact.exists_isMaxOn ⟨1, H.one_mem⟩ (DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 z).2.norm
    refine fun g m => (max g m).trans (not_lt.1 fun lt => ?_)
    obtain ⟨a, ha, v, hv, q, e⟩ := rep x hx
    specialize q μ _ (Submodule.smul_mem _ (h x)⁻¹ z)
    simp only [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ (r0.trans_lt lt), inv_mul_lt_one₀ (r0.trans_lt lt)] at q
    have := IsUltrametricDist.norm_add_le_max (h a) (μ a * h v)
    rw [← (DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 z).1 a (mem a ha) v hv, ← e, norm_mul, PadicPeriodWeights.norm_eq hμ ho (mem a ha), one_mul] at this
    exact this.not_gt (max_lt ((l a ha).trans_lt lt) (q max fun g m => (k g m).2)))
  have top : (Z1 H (ofChar μ)).map (LinearMap.funLeft (Qp p) (Qp p) (Subtype.val : S → _)) = ⊤ := by
    by_contra n
    obtain ⟨f, f0, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    obtain ⟨c, e⟩ : ∃ c : S → Qp p, ∀ x, f x = ∑ a, x a * c a := ⟨_, f.pi_apply_eq_sum_univ⟩
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by by_contra! z; exact f0 (LinearMap.ext (by simp [e, z]))
    have : Nonempty S := ⟨i⟩
    obtain ⟨a, max⟩ := Finite.exists_max (‖c ·‖)
    refine S.notMem_erase a.1 (min ⟨fun x m => mem x (S.erase_subset _ m), fun h z r r0 l => nm h z r r0 fun x m => ?_⟩ (S.erase_subset a.1) a.2)
    obtain ne | rfl := ne_or_eq x a
    · exact l x (by simp [ne, m])
    have : ∑ a : S, h a * c a = 0 := (e _).symm.trans (k ⟨h, z, rfl⟩)
    rw [Fintype.sum_eq_add_sum_compl a, add_eq_zero_iff_eq_neg] at this
    refine le_of_mul_le_mul_right ?_ ((norm_pos_iff.2 hi).trans_le (max i))
    rw [← norm_mul, this, norm_neg]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j m => norm_mul_le_of_le (l _ (by simpa using m)) (max j)
  have : ∀ a : S, ∃ b ∈ Z1 H (ofChar μ), ∀ x : S, b x = if a = x then 1 else 0 := fun a =>
    let ⟨b, z, e⟩ := top.ge (x := fun x => if a = x then 1 else 0) trivial; ⟨b, z, congrFun e⟩
  choose b z e using this
  have ext : ∀ h ∈ Z1 H (ofChar μ), ∀ k ∈ Z1 H (ofChar μ), (∀ a : S, h a = k a) → ∀ g ∈ H, h g = k g := fun h x k y e => by
    simpa [sub_eq_zero] using nm _ (sub_mem x y) 0 le_rfl fun a m => by simp [e ⟨a, m⟩]
  refine ⟨S, b, mem, fun a => ⟨z a, fun g m => ⟨nm _ (z a) 1 zero_le_one (fun x k => by rw [e a ⟨x, k⟩]; split_ifs <;> simp) g m, ?_⟩⟩,
    fun h k => ext h k _ (sum_mem fun a _ => Submodule.smul_mem _ _ (z a)) fun a => by simp [e]⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  refine fun u => ext (fun g => u.1 (b a g)) (DeRhamPeriods₂.mem_cocycles_ofChar_iff.2 ⟨fun x hx y hy => ?_, (AddMonoidHomClass.isometry_of_norm _ (ng u.1)).continuous.comp_continuousOn (DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (z a)).2⟩)
    _ (z a) (fun x => by simp [e]) g m
  rw [(DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (z a)).1 x hx y hy, map_add, map_mul, show u.1 (μ x).1 = μ x from u.2 ⟨_, hE x hx⟩]

theorem star_eq (z : Roots p) {μ h} (hμ : IsChar H μ) (w : wt μ s = 0) (hh : h ∈ Z1 H (ofChar μ)) {t : ℂ_[p]} (t0 : t ≠ 0) {a : Qp p}
    (per : ∀ᶠ g in 𝓝 1, σC g t = toPadicComplex₂ (s⁻¹ (μ g).1) * t) (c : Cob fun g => t * toPadicComplex₂ (s⁻¹ (h g)) - toPadicComplex₂ (lε g * a)) :
    C.expStar z μ s h * σC s t = toPadicComplex₂ (s a) := by
  have n := (map_ne_zero (σC s)).2 t0
  rw [← eq_div_iff n, ← C.isExpStar_iff z p2 ho hμ (j := 0) (by simpa) hh]
  obtain ⟨c, e⟩ := c
  obtain ⟨x, hx⟩ := exists_leadingTerm 0 (σC s t)
  obtain ⟨u, hu⟩ := exists_leadingTerm 0 (σC s c)
  have l : ∀ {x : BdR p} {Ω Ω'}, HasLeadingTerm₂ 0 x Ω → Ω = Ω' → C.ExponentialPeriods.Lead z 0 x Ω' := fun ⟨y, a, b⟩ e => ⟨y, by rw [a, tt_zero, pow_zero, one_mul, one_mul]; try rfl, b.trans e⟩
  refine ⟨x, u, _, s a, l hx rfl, n, div_mul_cancel₀ _ n, ?_⟩
  filter_upwards [per, e] with g per e
  refine ⟨l ((hx.σ (cj s g)).sub (hx.smul _)) (by simp [galois_padicComplex_conj, per, galois_toCp_comm]),
    l (((show HasLeadingTerm₂ 0 _ _ from hx.mul (leadingTerm_zero_al _)).sub (leadingTerm_zero_al _)).sub ((hu.σ (cj s g)).sub hu)) ?_⟩
  simpa [galois_padicComplex_conj, galois_toCp_comm, logEps_smul, sub_eq_zero] using congrArg (σC s) e

theorem exists_lim [FiniteDimensional ℚ_[p] E] (z : Roots p) (𝓕 : Ultrafilter ℕ) {μ : ℕ → Γ p → (Qp p)ˣ} {h : ℕ → Γ p → Qp p} {t : ℕ → ℂ_[p]}
    (hμ : ∀ j, IsChar H (μ j)) (w : ∀ j, wt (μ j) s = 0) (μ1 : ∀ ε > 0, ∀ᶠ j in 𝓕, ∀ g ∈ H, ‖(μ j g).1 - 1‖ < ε) (t1 : Tendsto t 𝓕 (𝓝 1))
    (per : ∀ᶠ g in 𝓝 1, ∀ j, σC g (t j) = toPadicComplex₂ (s⁻¹ (μ j g).1) * t j) (hh : ∀ j, h j ∈ Z1 H (ofChar (μ j))) (b : ∀ j, ∀ g ∈ H, ‖h j g‖ ≤ 1 ∧ h j g ∈ E) :
    ∃ l, IsHom H l ∧ (∀ g ∈ H, Tendsto (h · g) 𝓕 (𝓝 (l g))) ∧ Tendsto (fun j => C.expStar z (μ j) s (h j)) 𝓕 (𝓝 (toPadicComplex₂ (wtHom l s))) := by
  have : ∀ g ∈ H, ∃ x ∈ E, Tendsto (h · g) 𝓕 (𝓝 x) := fun g m => by
    have := FiniteDimensional.proper ℚ_[p] E
    obtain ⟨_, ⟨x, -, rfl⟩, k⟩ := ((isCompact_closedBall (0 : E) 1).image continuous_subtype_val).ultrafilter_le_nhds' (𝓕.map (h · g))
      (univ_mem' (f := (𝓕 : Filter ℕ)) fun j => ⟨⟨_, (b j g m).2⟩, mem_closedBall_zero_iff.2 (b j g m).1, rfl⟩)
    exact ⟨x, x.2, k⟩
  choose! l lE lim using this
  have co := fun j => DeRhamPeriods₂.mem_cocycles_ofChar_iff.1 (hh j)
  have add : ∀ x ∈ H, ∀ y ∈ H, l (x * y) = l x + l y := fun x hx y hy => tendsto_nhds_unique (lim _ (mul_mem hx hy)) (by
    have : Tendsto (fun j => (μ j x).1) 𝓕 (𝓝 1) := Metric.tendsto_nhds.2 fun ε ε0 => (μ1 ε ε0).mono fun j k => (dist_eq_norm _ _).trans_lt (k x hx)
    simpa [(co _).1 x hx y hy] using (lim x hx).add (this.mul (lim y hy)))
  have uni : ∀ ε > 0, ∀ᶠ j in 𝓕, ∀ g ∈ H, ‖h j g - l g‖ ≤ ε := fun ε ε0 => by
    obtain ⟨S, mem, rep⟩ := reps ho (equi' ho p2 ε0 le_rfl)
    filter_upwards [μ1 ε ε0, S.eventually_all.2 fun a m => (tendsto_iff_norm_sub_tendsto_zero.1 (lim a (mem a m))).eventually_le_const ε0] with j n k g m
    obtain ⟨a, ha, v, hv, q, rfl⟩ := rep g m
    replace q := fun j n => (q _ _ (hh j) (fun g m => (b j g m).1) n).le
    rw [(co j).1 a (mem a ha) v hv, add a (mem a ha) v hv, add_sub_add_comm, sub_eq_add_neg _ (l v)]
    exact norm_add_le_of_norm_le₄ (k a ha) (norm_add_le_of_norm_le₄ (by simpa [PadicPeriodWeights.norm_eq (hμ j) ho (mem a ha)] using q j n) ((norm_neg _).trans_le (le_of_tendsto (lim v hv).norm ((μ1 ε ε0).mono q))))
  have hom : IsHom H l := ⟨add, TendstoUniformlyOn.continuousOn (F := h) (p := 𝓕) (Metric.tendstoUniformlyOn_iff.2 fun ε ε0 =>
    (uni _ (half_pos ε0)).mono fun j k g m => (dist_eq_norm' _ _).trans_lt ((k g m).trans_lt (half_lt_self ε0))) (.of_forall fun j => (co j).2)⟩
  refine ⟨l, hom, lim, ?_⟩
  suffices k : Tendsto (fun j => C.expStar z (μ j) s (h j) * σC s (t j)) 𝓕 (𝓝 (toPadicComplex₂ (wtHom l s))) by
    refine (tendsto_mul_iff_of_ne_zero (((AddMonoidHomClass.isometry_of_norm _ (nσ s)).continuous.tendsto' 1 1 (map_one _)).comp t1) one_ne_zero).1 ?_
    rwa [mul_one]
  obtain ⟨U, o, k⟩ := ex_open ((ev_open ho).and (per.and (eventually_conj_nhds_one s (ev_open E.fixingSubgroup_isOpen))))
  have le : U ≤ H := fun g m => (k g m).1
  have fix : ∀ g ∈ U, ∀ x ∈ E, g (s⁻¹ x) = s⁻¹ x := fun g m x e => s.eq_symm_apply.2 ((k g m).2.2 ⟨x, e⟩)
  have cs : Continuous fun x => toPadicComplex₂ (s⁻¹ x) := (AddMonoidHomClass.isometry_of_norm _ nC).continuous.comp (AddMonoidHomClass.isometry_of_norm _ (ng s⁻¹)).continuous
  obtain ⟨M, tate⟩ := tate_bd o
  refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt ε0 M
  filter_upwards [uni δ δ0, t1.eventually_ne one_ne_zero, (tendsto_iff_norm_sub_tendsto_zero.1 t1).eventually_le_const δ0] with j u t0 near
  obtain ⟨a, na, c⟩ := tate (fun g => t j * toPadicComplex₂ (s⁻¹ (h j g)) - toPadicComplex₂ (s⁻¹ (l g))) δ δ0
    (((continuousOn_const.mul (cs.comp_continuousOn (co j).2)).sub (cs.comp_continuousOn hom.2)).mono le)
    (fun x hx y hy => by
      simp only [(co j).1 x (le hx) y (le hy), add x (le hx) y (le hy), map_add, map_mul, map_sub, galois_toCp_comm, (k x hx).2.1, fix x hx _ (lE y (le hy)), fix x hx _ (b j y (le hy)).2]; ring)
    fun g m => by
      rw [← sub_add_sub_cancel _ (toPadicComplex₂ (s⁻¹ (h j g))), ← sub_one_mul, ← map_sub, ← map_sub]
      refine norm_add_le_of_norm_le₄ ((norm_mul_le_of_le near ?_).trans (mul_one δ).le) ?_ <;> rw [nC, ng]
      exacts [(b j g (le m)).1, u g (le m)]
  rw [star_eq ho p2 z (hμ j) (w j) (hh j) t0 (a := a + s⁻¹ (wtHom l s)) (per.mono fun _ k => k j)
    ((c.add (hasWt_iff.1 (hom.hasWt ho s))).congr (.of_forall fun g => by simp only [lε, map_add, map_sub, map_mul]; ring)), dist_eq_norm, ← map_sub, nC]
  simpa [ng] using na.trans_lt lt
end ArtinSoluble.P.AtZero
