import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.RiemannSums
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open NumberField Filter Topology
open scoped Classical commutatorElement
namespace ArtinAllFieldsLemmas.MeasureReciprocityTransport
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂

section integ
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]

def Small (f : G → ℂ_[p]) (U : OpenSubgroup G) (r : ℝ) : Prop := ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ r

theorem Small.mono {f : G → ℂ_[p]} {U V : OpenSubgroup G} {r : ℝ} (h : Small f V r) (le : U ≤ V) : Small f U r :=
  fun g u hu => h g u (le hu)

def rs (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (f : G → ℂ_[p]) : ℂ_[p] :=
  levelRiemannSum θ U fun x => f x.out

theorem riemannSum_add_fun (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (f g : G → ℂ_[p]) :
    rs θ U (f + g) = rs θ U f + rs θ U g := by
  simp only [rs, levelRiemannSum, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem riemannSum_smul_fun (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) (c : ℂ_[p]) (f : G → ℂ_[p]) :
    rs θ U (c • f) = c * rs θ U f := riemannSum_const_mul θ U c _

theorem norm_riemannSum_sub_le (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : G → ℂ_[p]} {U V : OpenSubgroup G} (h : U ≤ V) {r : ℝ}
    (hr : 0 ≤ r) (hV : Small f V r) : ‖rs θ U f - rs θ V f‖ ≤ r := by
  unfold rs
  rw [riemannSum_pushforward θ h, ← riemannSum_sub]
  refine norm_riemannSum_le θ U hr _ fun x => ?_
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans ?_)
  induction x using QuotientGroup.induction_on with
  | H z =>
    set a := (z : G ⧸ U.toSubgroup).out
    show ‖f a - f (z : G ⧸ V.toSubgroup).out‖ ≤ r
    set b := (z : G ⧸ V.toSubgroup).out
    have ha : a⁻¹ * z ∈ V := h (QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ U.toSubgroup)))
    have hb : b⁻¹ * z ∈ V := QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ V.toSubgroup))
    have hu : b⁻¹ * a ∈ V := by
      have := V.toSubgroup.mul_mem hb (V.toSubgroup.inv_mem ha)
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    simpa [mul_inv_cancel_left] using hV b _ hu

theorem norm_riemannSum_le₂ (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (U : OpenSubgroup G) {f : G → ℂ_[p]} {r : ℝ}
    (hf : ∀ g, ‖f g‖ ≤ r) : ‖rs θ U f‖ ≤ r :=
  norm_riemannSum_le θ U ((norm_nonneg _).trans (hf 1)) _ fun _ =>
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans (hf _))

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_small_fn {f : G → ℂ_[p]} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ U : OpenSubgroup G, Small f U r := by
  have hc : Continuous fun z : G × G => ‖f (z.2 * z.1) - f z.2‖ := by fun_prop
  have : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (Set.univ : Set G), ‖f (g * u) - f g‖ ≤ r :=
    isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
      (hc.tendsto (1, g)).eventually (eventually_le_nhds (by simpa using hr))
  obtain ⟨U, hU⟩ := exists_open_le this
  exact ⟨U, fun g u hu => hU hu g (Set.mem_univ g)⟩

theorem hasInt_integ (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : G → ℂ_[p]} (hf : Continuous f) :
    HasInt θ f (integ θ f) := by
  apply Classical.epsilon_spec
  set r : ℕ → ℝ := fun n => (p : ℝ)⁻¹ ^ n with hr
  have rpos : ∀ n, 0 < r n := fun n => pow_pos inv_p_pos n
  choose U hU using fun n => exists_small_fn hf (rpos n)
  have key : ∀ n V, Small f V (r n) → ∀ m, n ≤ m → ‖rs θ V f - rs θ (U m) f‖ ≤ r n := by
    intro n V hV m hm
    have hUm : Small f (U m) (r n) := fun g u hu =>
      (hU m g u hu).trans (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le hm)
    have a := norm_riemannSum_sub_le θ (inf_le_left : V ⊓ U m ≤ V) (rpos n).le hV
    have b := norm_riemannSum_sub_le θ (inf_le_right : V ⊓ U m ≤ U m) (rpos n).le hUm
    rw [norm_sub_rev] at a
    rw [← sub_add_sub_cancel (rs θ V f) (rs θ (V ⊓ U m) f) (rs θ (U m) f)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have hc : CauchySeq fun n => rs θ (U n) f :=
    cauchySeq_of_le_geometric (p : ℝ)⁻¹ 1 inv_p_lt_one fun n => by
      rw [dist_eq_norm, one_mul]; exact key n _ (hU n) (n + 1) n.le_succ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, fun n V hV => le_of_tendsto' ((tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat n).2 hv)).norm)
    fun m => key n V hV (m + n) (Nat.le_add_left _ _)⟩

theorem eq_of_close {a b : ℂ_[p]} (C : ℝ) (h : ∀ n : ℕ, ‖a - b‖ ≤ C * (p : ℝ)⁻¹ ^ n) : a = b := by
  have t : Tendsto (fun n : ℕ => C * (p : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt_one).const_mul C
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' t h))

theorem integ_add (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f g : G → ℂ_[p]} (hf : Continuous f) (hg : Continuous g) :
    integ θ (f + g) = integ θ f + integ θ g := by
  refine eq_of_close 3 fun n => ?_
  have h0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos inv_p_pos n
  obtain ⟨A, hA⟩ := exists_small_fn hf h0
  obtain ⟨B, hB⟩ := exists_small_fn hg h0
  obtain ⟨C, hC⟩ := exists_small_fn (hf.add hg) h0
  set U := A ⊓ B ⊓ C
  have e₁ : ‖rs θ U f - integ θ f‖ ≤ _ := hasInt_integ θ hf n U (hA.mono (inf_le_left.trans inf_le_left))
  have e₂ : ‖rs θ U g - integ θ g‖ ≤ _ := hasInt_integ θ hg n U (hB.mono (inf_le_left.trans inf_le_right))
  have e₃ : ‖rs θ U (f + g) - integ θ (f + g)‖ ≤ _ := hasInt_integ θ (hf.add hg) n U (hC.mono inf_le_right)
  have e : integ θ (f + g) - (integ θ f + integ θ g) =
      -(rs θ U (f + g) - integ θ (f + g)) + (rs θ U f - integ θ f) + (rs θ U g - integ θ g) := by
    rw [riemannSum_add_fun]; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_neg]
  linarith

theorem integ_smul (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (c : ℂ_[p]) {f : G → ℂ_[p]} (hf : Continuous f) :
    integ θ (c • f) = c * integ θ f := by
  refine eq_of_close (1 + ‖c‖) fun n => ?_
  have h0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ n := pow_pos inv_p_pos n
  obtain ⟨A, hA⟩ := exists_small_fn hf h0
  obtain ⟨B, hB⟩ := exists_small_fn (hf.const_smul c) h0
  set U := A ⊓ B
  have e₁ : ‖rs θ U f - integ θ f‖ ≤ _ := hasInt_integ θ hf n U (hA.mono inf_le_left)
  have e₂ : ‖rs θ U (c • f) - integ θ (c • f)‖ ≤ _ := hasInt_integ θ (hf.const_smul c) n U (hB.mono inf_le_right)
  have e : integ θ (c • f) - c * integ θ f =
      -(rs θ U (c • f) - integ θ (c • f)) + c * (rs θ U f - integ θ f) := by
    rw [riemannSum_smul_fun]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, add_mul, one_mul]
  exact add_le_add e₂ (mul_le_mul_of_nonneg_left e₁ (norm_nonneg _))

theorem norm_integ_le (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : G → ℂ_[p]} (hf : Continuous f) {r : ℝ}
    (h : ∀ g, ‖f g‖ ≤ r) : ‖integ θ f‖ ≤ r := by
  have t : Tendsto (fun n : ℕ => r + (p : ℝ)⁻¹ ^ n) atTop (𝓝 r) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le inv_p_lt_one).const_add r
  refine ge_of_tendsto' t fun n => ?_
  obtain ⟨U, hU⟩ := exists_small_fn hf (pow_pos (inv_p_pos (p := p)) n)
  have e : ‖rs θ U f - integ θ f‖ ≤ _ := hasInt_integ θ hf n U hU
  have e' := norm_riemannSum_le₂ θ U h
  have : ‖integ θ f‖ ≤ ‖rs θ U f‖ + ‖rs θ U f - integ θ f‖ := norm_le_insert _ _
  linarith

end integ

section pull
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace}

def invar (f : K.fixingSubgroup → ℂ_[p]) : Subgroup K.fixingSubgroup where
  carrier := {k | ∀ g, f (g * k) = f g}
  one_mem' g := by rw [mul_one]
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  inv_mem' {a} ha g := by rw [← ha (g * a⁻¹), inv_mul_cancel_right]

theorem exists_under (v : QPlace) : ∃ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, v.ideal.under (𝓞 K) = w.asIdeal := by
  have hmax : (v.ideal.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) v.ideal
  exact ⟨⟨v.ideal.under (𝓞 K), hmax.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hmax (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem continuous_res {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) :
    Continuous fun k : K.fixingSubgroup => f k := hf.cont.comp_continuous continuous_subtype_val fun k => k.2

theorem galKer_le {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) :
    galKer K (levelOf K S) ≤ invar K (fun k : K.fixingSubgroup => f k) := by
  set H := invar K (fun k : K.fixingSubgroup => f k)
  have comm : ∀ a b g : K.fixingSubgroup, f ((g * (a * b) : K.fixingSubgroup) : GQ) =
      f ((g * (b * a) : K.fixingSubgroup) : GQ) := fun a b g => hf.comm g g.2 a a.2 b b.2
  have normal : H.Normal := ⟨fun k hk x g => by
    show f ((g * (x * k * x⁻¹) : K.fixingSubgroup) : GQ) = f g
    rw [comm (x * k) x⁻¹ g, inv_mul_cancel_left]
    exact hk g⟩
  refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) ?_
  · rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _ g
    show f ((g * ⁅a, b⁆ : K.fixingSubgroup) : GQ) = f g
    have := comm a⁻¹ b⁻¹ (g * (a * b))
    rw [commutatorElement_def]
    convert this using 1
    · rw [show g * (a * b * a⁻¹ * b⁻¹) = g * (a * b) * (a⁻¹ * b⁻¹) by group]
    · rw [show g * (a * b) * (b⁻¹ * a⁻¹) = g by group]
  · refine Subgroup.normalClosure_le_normal ?_
    rintro i ⟨v, hv, hi⟩ g
    refine hf.unr v (fun hvS => ?_) g g.2 i i.2 hi
    obtain ⟨w, hw⟩ := exists_under K v
    exact hv w ⟨v, hvS, hw⟩ hw
  · have hr := continuous_res K hf
    have : (H : Set K.fixingSubgroup) = ⋂ g : K.fixingSubgroup, {k | f ((g * k : K.fixingSubgroup) : GQ) = f g} := by
      ext k; simp [H, invar]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (hr.comp (continuous_const_mul g)) continuous_const

theorem continuous_out {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) :
    Continuous fun q : K.fixingSubgroup ⧸ galKer K (levelOf K S) => f (q.out : GQ) := by
  refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((continuous_res K hf).congr fun k => ?_)
  have h : k⁻¹ * (k : K.fixingSubgroup ⧸ galKer K (levelOf K S)).out ∈ galKer K (levelOf K S) :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have := galKer_le K hf h k
  simpa [mul_inv_cancel_left] using this.symm

end pull

end ArtinAllFieldsLemmas.MeasureReciprocityTransport

open ArtinAllFieldsLemmas.MeasureReciprocityTransport in
theorem ArtinAllFieldsProofs.Z.G.measureGivesBoundedFormAllPrimes_holds : ArtinAllFieldsProofs.Z.G.MeasureGivesBoundedFormAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.MeasureGivesBoundedFormAllPrimes ArtinAllFieldsProofs.Z.G.MeasureGivesBoundedForm
  intro p _ K _ S rec hrec Θ
  obtain ⟨hC, hT2, hTD⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds K (ArtinAllFieldsProofs.Z.G.levelOf K S)
  have hc : ∀ f : ArtinSoluble.GQ → ℂ_[p], ArtinSoluble.Z.IsFn K.fixingSubgroup S f → Continuous (ArtinAllFieldsProofs.Z.G.pull rec f) :=
    fun f hf => (continuous_out K hf).comp hrec.1
  let V : Submodule ℂ_[p] (ArtinSoluble.GQ → ℂ_[p]) :=
    { carrier := {f | ArtinSoluble.Z.IsFn K.fixingSubgroup S f}
      zero_mem' := ⟨continuousOn_const, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨ha.cont.add hb.cont,
        fun g hg x hx y hy => congrArg₂ (· + ·) (ha.comm g hg x hx y hy) (hb.comm g hg x hx y hy),
        fun v hv g hg i hi h => congrArg₂ (· + ·) (ha.unr v hv g hg i hi h) (hb.unr v hv g hg i hi h)⟩
      smul_mem' := fun c a ha => ⟨ha.cont.const_smul c,
        fun g hg x hx y hy => congrArg (c • ·) (ha.comm g hg x hx y hy),
        fun v hv g hg i hi h => congrArg (c • ·) (ha.unr v hv g hg i hi h)⟩ }
  let φ : V →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun f => ArtinAllFieldsProofs.Z.G.integ Θ (ArtinAllFieldsProofs.Z.G.pull rec f.1)
      map_add' := fun a b => integ_add Θ (hc _ a.2) (hc _ b.2)
      map_smul' := fun c a => integ_smul Θ c (hc _ a.2) }
  obtain ⟨θ, hθ⟩ := φ.exists_extend
  have e : ∀ f, ArtinSoluble.Z.IsFn K.fixingSubgroup S f → θ f = ArtinAllFieldsProofs.Z.G.integ Θ (ArtinAllFieldsProofs.Z.G.pull rec f) :=
    fun f hf => LinearMap.congr_fun hθ ⟨f, hf⟩
  refine ⟨θ, e, fun f hf r hr => ?_⟩
  rw [e f hf]
  exact norm_integ_le Θ (hc f hf) fun g => hr _ (rec g).out.2
