import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzIntegralRiemannSums
open ArtinSoluble ArtinSoluble.Z ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime]

abbrev eps (p n : ℕ) : ℝ := (p : ℝ)⁻¹ ^ n

theorem eps_pos (n : ℕ) : 0 < eps p n := by
  have := (Fact.out : p.Prime).pos
  unfold eps; positivity

theorem base_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem eps_anti {m n : ℕ} (h : m ≤ n) : eps p n ≤ eps p m :=
  pow_le_pow_of_le_one (by positivity) (base_lt (p := p)).le h

theorem eps_tendsto : Tendsto (eps p) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) base_lt

theorem na (x y : ℂ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem tri {x y z : ℂ_[p]} {r : ℝ} (h : ‖x - y‖ ≤ r) (h' : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  have := (na (x - y) (y - z)).trans (max_le h h')
  simpa using this

theorem witt_norm (a : ArtinSoluble.Z.K.Witt p) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  let ball : Subring ℂ_[p] :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (na a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  refine Subring.topologicalClosure_minimal (t := ball) _ (Subring.closure_le.2 ?_)
    (isClosed_le continuous_norm continuous_const) a.2
  rintro z ⟨n, hn, hz⟩
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  refine (pow_le_one_iff_of_nonneg (norm_nonneg z) hn0).1 ?_
  rw [← norm_pow, hz, norm_one]

variable {G : Type} [CommGroup G] [TopologicalSpace G]

def Small (f : G → ℂ_[p]) (n : ℕ) (U : OpenSubgroup G) : Prop :=
  ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ eps p n

def R (f : G → ℂ_[p]) (U : OpenSubgroup G) : Level (ArtinSoluble.Z.K.Witt p) U →+ ℂ_[p] where
  toFun x := x.coeff.sum (fun g a => (a : ℂ_[p]) * f g.out)
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]

theorem R_single_eq (f : G → ℂ_[p]) (U : OpenSubgroup G) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    R f U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) = (a : ℂ_[p]) * f (g : G ⧸ U.toSubgroup).out := by
  show (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a).coeff.sum
    (fun g a => (a : ℂ_[p]) * f g.out) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem R_single {f : G → ℂ_[p]} {n : ℕ} {U : OpenSubgroup G} (hU : Small f n U) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    ‖R f U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) - (a : ℂ_[p]) * f g‖ ≤ eps p n := by
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [R_single_eq, e, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (witt_norm a)).trans (hU g u hu)

theorem R_transition {f : G → ℂ_[p]} {n : ℕ} {U W : OpenSubgroup G} (h : W ≤ U) (hU : Small f n U)
    (x : Level (ArtinSoluble.Z.K.Witt p) W) : ‖R f U (transition _ h x) - R f W x‖ ≤ eps p n := by
  induction x using Level.induction with
  | single g a =>
    rw [transition_single]
    refine tri (R_single hU g a) ?_
    rw [norm_sub_rev]
    exact R_single (fun g u hu => hU g u (h hu)) g a
  | add x y hx hy =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact (na _ _).trans (max_le hx hy)

theorem R_pair {f : G → ℂ_[p]} {n : ℕ} {U V : OpenSubgroup G} (hU : Small f n U) (hV : Small f n V)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖R f U (proj U θ) - R f V (proj V θ)‖ ≤ eps p n := by
  have h1 : U ⊓ V ≤ U := inf_le_left
  have h2 : U ⊓ V ≤ V := inf_le_right
  rw [← transition_proj h1 θ, ← transition_proj h2 θ]
  refine tri (R_transition h1 hU _) ?_
  rw [norm_sub_rev]
  exact R_transition h2 hV _

theorem R_mem {f : G → ℂ_[p]} (hf : ∀ g, f g ∈ ArtinSoluble.Z.K.Witt p) (U : OpenSubgroup G)
    (x : Level (ArtinSoluble.Z.K.Witt p) U) : R f U x ∈ ArtinSoluble.Z.K.Witt p := by
  induction x using Level.induction with
  | single g a => rw [R_single_eq]; exact mul_mem a.2 (hf _)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem exists_small {f : G → ℂ_[p]} (hf : Continuous f) (n : ℕ) : ∃ U : OpenSubgroup G, Small f n U := by
  have key : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (Set.univ : Set G), ‖f (g * u) - f g‖ < eps p n := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_
    have hc : Continuous fun z : G × G => ‖f (z.2 * z.1) - f z.2‖ :=
      ((hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_snd)).norm
    exact (hc.tendsto (1, g)).eventually_lt_const (by simpa using eps_pos (p := p) n)
  obtain ⟨W, hW, hWo, h1⟩ := eventually_nhds_iff.1 key
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1
  exact ⟨N.toOpenSubgroup, fun g u hu => (hW u (hN hu) g (Set.mem_univ g)).le⟩

theorem integ_mem {f : G → ℂ_[p]} (hf : Continuous f) (hW : ∀ g, f g ∈ ArtinSoluble.Z.K.Witt p)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ArtinAllFieldsProofs.Z.G.integ θ f ∈ ArtinSoluble.Z.K.Witt p := by
  choose U hU using fun n => exists_small hf n
  have hc : CauchySeq fun n => R f (U n) (proj (U n) θ) := by
    refine cauchySeq_of_le_tendsto_0 (eps p) (fun a b N ha hb => ?_) eps_tendsto
    rw [dist_eq_norm]
    exact R_pair (fun g u hu => (hU a g u hu).trans (eps_anti ha)) (fun g u hu => (hU b g u hu).trans (eps_anti hb)) θ
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  have ex : ∃ v, ArtinAllFieldsProofs.Z.G.HasInt θ f v := by
    refine ⟨v, fun n V hV => ?_⟩
    show ‖R f V (proj V θ) - v‖ ≤ eps p n
    refine le_of_tendsto ((tendsto_const_nhds.sub hv).norm) (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
    exact R_pair hV (fun g u hu => (hU m g u hu).trans (eps_anti hm)) θ
  have hI : ArtinAllFieldsProofs.Z.G.HasInt θ f (ArtinAllFieldsProofs.Z.G.integ θ f) := Classical.epsilon_spec ex
  have hT : Tendsto (fun n => R f (U n) (proj (U n) θ)) atTop (𝓝 (ArtinAllFieldsProofs.Z.G.integ θ f)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun n => norm_nonneg _) (fun n => hI n (U n) (hU n)) eps_tendsto
  exact (Subring.isClosed_topologicalClosure _).mem_of_tendsto hT (Eventually.of_forall fun n => R_mem hW _ _)

end ArtinAllFieldsLemmas.KatzIntegralRiemannSums
