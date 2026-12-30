import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Values
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.PushforwardMeasureIntegral
open ArtinAllFieldsProofs.Z.G ArtinSoluble ArtinSoluble.Iwasawa ArtinAllFieldsLemmas.KatzUniquenessValues

variable {p : ℕ} [Fact p.Prime] {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

def Var (f : G → ℂ_[p]) (n : ℕ) (U : OpenSubgroup G) : Prop :=
  ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ eps p n

def RiemannSumHom (f : G → ℂ_[p]) (U : OpenSubgroup G) : Level (ArtinSoluble.Z.K.Witt p) U →+ ℂ_[p] where
  toFun x := x.coeff.sum (fun g a => (a : ℂ_[p]) * f g.out)
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]

theorem hasInt_iff (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (f : G → ℂ_[p]) (v : ℂ_[p]) :
    HasInt θ f v ↔ ∀ n U, Var f n U → ‖RiemannSumHom f U (proj U θ) - v‖ ≤ eps p n := Iff.rfl

theorem norm_Rf_single_sub_le {f : G → ℂ_[p]} {n : ℕ} {U : OpenSubgroup G} (hU : Var f n U) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    ‖RiemannSumHom f U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) - (a : ℂ_[p]) * f g‖ ≤ eps p n := by
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  show ‖(MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a).coeff.sum
    (fun g a => (a : ℂ_[p]) * f g.out) - _‖ ≤ _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), e, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (witt_norm a)).trans (hU g u hu)

theorem var_comap {f : H → ℂ_[p]} {n : ℕ} {U : OpenSubgroup G} {V : OpenSubgroup H} (hV : Var f n V) (φ : G →ₜ* H)
    (h : ∀ g ∈ U, φ g ∈ V) : Var (f ∘ φ) n U := fun g u hu => by
  simpa [Function.comp] using hV (φ g) (φ u) (h u hu)

theorem norm_Rf_levelMap_sub_le {f : H → ℂ_[p]} {n : ℕ} {U : OpenSubgroup G} {V : OpenSubgroup H} (hV : Var f n V)
    (φ : G →ₜ* H) (h : ∀ g ∈ U, φ g ∈ V) (x : Level (ArtinSoluble.Z.K.Witt p) U) :
    ‖RiemannSumHom f V (levelMap _ φ U V h x) - RiemannSumHom (f ∘ φ) U x‖ ≤ eps p n := by
  induction x using Level.induction with
  | add x y hx hy => simp only [map_add]; exact add_close hx hy
  | single g a =>
    rw [levelMap_single]
    exact tri (norm_Rf_single_sub_le hV (φ g) a) (flip' (norm_Rf_single_sub_le (var_comap hV φ h) g a))

theorem norm_Rf_proj_sub_le_of_le {f : G → ℂ_[p]} {n : ℕ} {U V : OpenSubgroup G} (hV : Var f n V) (h : U ≤ V)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖RiemannSumHom f U (proj U θ) - RiemannSumHom f V (proj V θ)‖ ≤ eps p n := by
  rw [← transition_proj h θ]
  generalize proj U θ = x
  induction x using Level.induction with
  | add x y hx hy => simp only [map_add]; exact add_close hx hy
  | single g a =>
    rw [transition_single]
    exact tri (norm_Rf_single_sub_le (fun g u hu => hV g u (h hu)) g a) (flip' (norm_Rf_single_sub_le hV g a))

theorem norm_Rf_proj_sub_le {f : G → ℂ_[p]} {n m : ℕ} {U V : OpenSubgroup G} (hU : Var f n U) (hV : Var f m V) (hmn : n ≤ m)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖RiemannSumHom f U (proj U θ) - RiemannSumHom f V (proj V θ)‖ ≤ eps p n :=
  tri (flip' (norm_Rf_proj_sub_le_of_le hU (inf_le_left : U ⊓ V ≤ U) θ))
    ((norm_Rf_proj_sub_le_of_le hV (inf_le_right : U ⊓ V ≤ V) θ).trans (eps_anti hmn))

theorem exists_var [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] {f : G → ℂ_[p]}
    (hf : Continuous f) (n : ℕ) : ∃ U : OpenSubgroup G, Var f n U := by
  have key : ∀ g ∈ (Set.univ : Set G), ∀ᶠ z : G × G in 𝓝 (1, g), ‖f (z.2 * z.1) - f z.2‖ ≤ eps p n :=
    fun g _ => (((hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_snd)).norm.tendsto
      ((1 : G), g)).eventually_le_const (by simpa using eps_pos n)
  have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun u g => ‖f (g * u) - f g‖ ≤ eps p n) key
  obtain ⟨W, hW, hWo, h1W⟩ := eventually_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G) hWo h1W
  exact ⟨N.toOpenSubgroup, fun g u hu => hW u (hN hu) g trivial⟩

theorem exists_hasInt {f : G → ℂ_[p]} (hl : ∀ n, ∃ U : OpenSubgroup G, Var f n U)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ∃ v, HasInt θ f v := by
  choose L hL using hl
  let s : ℕ → ℂ_[p] := fun k => RiemannSumHom f (L k) (proj (L k) θ)
  have hs : CauchySeq s := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (base_lt (p := p))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    exact (flip' (norm_Rf_proj_sub_le (hL N) (hL k) hk θ)).trans_lt hN
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨v, (hasInt_iff θ f v).2 fun n U hU => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub hv).norm ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact norm_Rf_proj_sub_le hU (hL k) hk θ

theorem integ_push (φ : G →ₜ* H) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {f : H → ℂ_[p]}
    (hl : ∀ n, ∃ V : OpenSubgroup H, Var f n V) :
    integ (push (ArtinSoluble.Z.K.Witt p) φ θ) f = integ θ (f ∘ φ) := by
  have hl' : ∀ n, ∃ U : OpenSubgroup G, Var (f ∘ φ) n U := fun n => by
    obtain ⟨V, hV⟩ := hl n
    exact ⟨_, var_comap hV φ (mem_of_mem_comap φ V)⟩
  have a : HasInt θ (f ∘ φ) (integ θ (f ∘ φ)) := Classical.epsilon_spec (exists_hasInt hl' θ)
  have b : HasInt (push (ArtinSoluble.Z.K.Witt p) φ θ) f (integ (push (ArtinSoluble.Z.K.Witt p) φ θ) f) :=
    Classical.epsilon_spec (exists_hasInt hl _)
  refine eq_of_le fun n => ?_
  obtain ⟨V, hV⟩ := hl n
  refine tri (flip' ((hasInt_iff _ _ _).1 b n V hV)) ?_
  rw [proj_push φ _ V (mem_of_mem_comap φ V)]
  exact tri (norm_Rf_levelMap_sub_le hV φ _ _) ((hasInt_iff _ _ _).1 a n _ (var_comap hV φ (mem_of_mem_comap φ V)))

end ArtinAllFieldsLemmas.PushforwardMeasureIntegral

open ArtinAllFieldsLemmas.PushforwardMeasureIntegral in
theorem ArtinAllFieldsProofs.Z.G.intPushAll_holds : ArtinAllFieldsProofs.Z.G.IntPushAll := by
  unfold ArtinAllFieldsProofs.Z.G.IntPushAll
  intro p _ K _ _ S S' φ Θ F hF
  have := ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.compact_gal K S
  have := ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.sep_gal K S
  exact integ_push φ Θ (exists_var hF)
