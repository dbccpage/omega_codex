import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.RiemannSums
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.DiracTranslatedMeasureIntegral
open ArtinSoluble ArtinAllFieldsLemmas.FiniteOrderTwistDensity₂

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]

def Near (f : G → ℂ_[p]) (U : OpenSubgroup G) (r : ℝ) : Prop := ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ r

theorem Near.mono {f : G → ℂ_[p]} {U V : OpenSubgroup G} {r : ℝ} (h : Near f V r) (le : U ≤ V) : Near f U r :=
  fun g u hu => h g u (le hu)

theorem Near.shift {f : G → ℂ_[p]} {U : OpenSubgroup G} {r : ℝ} (h : Near f U r) (g : G) :
    Near (fun x => f (g * x)) U r := fun x u hu => by
  simpa only [mul_assoc] using h (g * x) u hu

theorem Near.close {f : G → ℂ_[p]} {U : OpenSubgroup G} {r : ℝ} (h : Near f U r) {x y : G}
    (e : (x : G ⧸ U.toSubgroup) = (y : G ⧸ U.toSubgroup)) : ‖f y - f x‖ ≤ r := by
  simpa using h x (x⁻¹ * y) (QuotientGroup.eq.1 e)

theorem norm_riemannSum_sub_le_of_near (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : G → ℂ_[p]} {U V : OpenSubgroup G} (h : U ≤ V)
    {r : ℝ} (hr : 0 ≤ r) (hV : Near f V r) :
    ‖levelRiemannSum θ U (fun x => f x.out) - levelRiemannSum θ V (fun x => f x.out)‖ ≤ r := by
  rw [riemannSum_pushforward θ h, ← riemannSum_sub]
  refine norm_riemannSum_le θ U hr _ fun x => ?_
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans ?_)
  refine hV.close ?_
  rw [QuotientGroup.out_eq']
  induction x using QuotientGroup.induction_on with
  | H z =>
    show (z : G ⧸ V.toSubgroup) = (((z : G ⧸ U.toSubgroup).out : G) : G ⧸ V.toSubgroup)
    exact (QuotientGroup.eq.2 (h (QuotientGroup.eq.1 (QuotientGroup.out_eq' (z : G ⧸ U.toSubgroup))))).symm

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_near {f : G → ℂ_[p]} (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    ∃ U : OpenSubgroup G, Near f U r := by
  have h : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (Set.univ : Set G), ‖f (g * u) - f g‖ ≤ r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_
    have hc : Continuous fun z : G × G => ‖f (z.2 * z.1) - f z.2‖ := by fun_prop
    exact (hc.tendsto (1, g)).eventually
      (eventually_le_nhds (show ‖f (g * 1) - f g‖ < r by simpa using hr))
  obtain ⟨U, hU⟩ := exists_open_le h
  exact ⟨U, fun g u hu => hU hu g (Set.mem_univ g)⟩

theorem integ_spec (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : G → ℂ_[p]} (hf : Continuous f) :
    ArtinAllFieldsProofs.Z.G.HasInt θ f (ArtinAllFieldsProofs.Z.G.integ θ f) := by
  apply Classical.epsilon_spec
  set r : ℕ → ℝ := fun n => (p : ℝ)⁻¹ ^ n with hr
  have rpos : ∀ n, 0 < r n := fun n => pow_pos inv_p_pos n
  choose U hU using fun n => exists_near hf (rpos n)
  let s : OpenSubgroup G → ℂ_[p] := fun V => levelRiemannSum θ V fun x => f x.out
  have key : ∀ n V, Near f V (r n) → ∀ m, n ≤ m → ‖s V - s (U m)‖ ≤ r n := by
    intro n V hV m hm
    have hUm : Near f (U m) (r n) := fun g u hu =>
      (hU m g u hu).trans (pow_le_pow_of_le_one inv_p_pos.le inv_p_lt_one.le hm)
    have a := norm_riemannSum_sub_le_of_near θ (inf_le_left : V ⊓ U m ≤ V) (rpos n).le hV
    have b := norm_riemannSum_sub_le_of_near θ (inf_le_right : V ⊓ U m ≤ U m) (rpos n).le hUm
    rw [norm_sub_rev] at a
    rw [← sub_add_sub_cancel (s V) (s (V ⊓ U m)) (s (U m))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  have hc : CauchySeq fun n => s (U n) :=
    cauchySeq_of_le_geometric (p : ℝ)⁻¹ 1 inv_p_lt_one fun n => by
      rw [dist_eq_norm, one_mul]; exact key n _ (hU n) (n + 1) n.le_succ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨v, fun n V hV => le_of_tendsto' ((tendsto_const_nhds.sub ((tendsto_add_atTop_iff_nat n).2 hv)).norm)
    fun m => key n V hV (m + n) (Nat.le_add_left _ _)⟩

theorem integ_eq {θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G} {f : G → ℂ_[p]} (hf : Continuous f) {v : ℂ_[p]}
    (hv : ArtinAllFieldsProofs.Z.G.HasInt θ f v) : ArtinAllFieldsProofs.Z.G.integ θ f = v := by
  refine eq_of_sub_eq_zero (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one inv_p_pos.le (inv_p_lt_one (p := p))) fun n => ?_))
  obtain ⟨U, hU⟩ := exists_near hf (pow_pos (inv_p_pos (p := p)) n)
  have a := hv n U hU
  have b := integ_spec θ hf n U hU
  rw [norm_sub_rev] at b
  rw [← sub_add_sub_cancel (ArtinAllFieldsProofs.Z.G.integ θ f)
    ((ArtinSoluble.Iwasawa.proj U θ).coeff.sum (fun g a => (a : ℂ_[p]) * f g.out)) v]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le b a)

theorem riemannSum_one_sub_of_mul (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (g : G) (U : OpenSubgroup G)
    (f : G ⧸ U.toSubgroup → ℂ_[p]) :
    levelRiemannSum ((1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) g) * θ) U f =
      levelRiemannSum θ U f - levelRiemannSum θ U (fun x => f ((g : G ⧸ U.toSubgroup) * x)) := by
  simp only [levelRiemannSum, map_mul, map_sub, ArtinSoluble.Iwasawa.proj_of, sub_mul, one_mul, MonoidAlgebra.coeff_sub]
  rw [Finsupp.sum_sub_index (by intros; push_cast; ring)]
  congr 1
  induction ArtinSoluble.Iwasawa.proj U θ using ArtinSoluble.Iwasawa.Level.induction with
  | single h a =>
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  | add x y hx hy =>
    rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp)
      (by intros; push_cast; ring), Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring), hx, hy]

theorem integ_dirac (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (g : G) {F : G → ℂ_[p]} (hF : Continuous F) :
    ArtinAllFieldsProofs.Z.G.integ ((1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) g) * θ) F =
      ArtinAllFieldsProofs.Z.G.integ θ F - ArtinAllFieldsProofs.Z.G.integ θ (fun x => F (g * x)) := by
  refine integ_eq hF fun n U (hU : Near F U _) => ?_
  have hg : Continuous fun x => F (g * x) := by fun_prop
  have hr : 0 ≤ (p : ℝ)⁻¹ ^ n := (pow_pos (inv_p_pos (p := p)) n).le
  have a : ‖levelRiemannSum θ U (fun x => F x.out) - ArtinAllFieldsProofs.Z.G.integ θ F‖ ≤ (p : ℝ)⁻¹ ^ n := integ_spec θ hF n U hU
  have b : ‖levelRiemannSum θ U (fun x => F (g * x.out)) - ArtinAllFieldsProofs.Z.G.integ θ (fun x => F (g * x))‖ ≤ (p : ℝ)⁻¹ ^ n :=
    integ_spec θ hg n U (hU.shift g)
  have c : ‖levelRiemannSum θ U (fun x => F ((g : G ⧸ U.toSubgroup) * x).out) - levelRiemannSum θ U (fun x => F (g * x.out))‖
      ≤ (p : ℝ)⁻¹ ^ n := by
    rw [← riemannSum_sub]
    refine norm_riemannSum_le θ U hr _ fun x => ?_
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (witt_norm _)).trans ?_)
    refine hU.close ?_
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  change ‖levelRiemannSum ((1 - ArtinSoluble.Iwasawa.of (ArtinSoluble.Z.K.Witt p) g) * θ) U (fun x => F x.out) - _‖ ≤ _
  rw [riemannSum_one_sub_of_mul, sub_sub_sub_comm]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a ?_)
  rw [norm_neg]
  rw [← sub_add_sub_cancel _ (levelRiemannSum θ U (fun x => F (g * x.out))) _]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le c b)

end ArtinAllFieldsLemmas.DiracTranslatedMeasureIntegral

theorem ArtinAllFieldsProofs.Z.G.intDiracAll_holds : ArtinAllFieldsProofs.Z.G.IntDiracAll := by
  unfold ArtinAllFieldsProofs.Z.G.IntDiracAll ArtinAllFieldsProofs.Z.G.IntDirac
  intro p _ K _ _ S Θ g F hF
  obtain ⟨hc, _, ht⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds K S
  exact ArtinAllFieldsLemmas.DiracTranslatedMeasureIntegral.integ_dirac Θ g hF
