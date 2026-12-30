import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Values
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.all false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzMeasurePullback
open ArtinAllFieldsProofs.Z.G ArtinSoluble ArtinSoluble.Iwasawa ArtinAllFieldsLemmas.KatzUniquenessValues

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G]

def Near (f : G → ℂ_[p]) (n : ℕ) (U : OpenSubgroup G) : Prop :=
  ∀ g, ∀ u ∈ U, ‖f (g * u) - f g‖ ≤ eps p n

theorem exists_near [IsTopologicalGroup G] [CompactSpace G] {f : G → ℂ_[p]} (hf : Continuous f) (n : ℕ) :
    ∃ U : OpenSubgroup G, Near f n U := by
  let H : Subgroup G :=
    { carrier := {u | ∀ g, ‖f (g * u) - f g‖ ≤ eps p n}
      one_mem' := fun g => by simpa using eps_nonneg n
      mul_mem' := fun {a b} ha hb g => by
        rw [← mul_assoc]; exact tri (hb (g * a)) (ha g)
      inv_mem' := fun {a} ha g => by
        have := ha (g * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact flip' this }
  refine ⟨⟨H, H.isOpen_of_mem_nhds (g := 1) ?_⟩, fun g u hu => hu g⟩
  have key : ∀ᶠ u in 𝓝 (1 : G), ∀ g ∈ (Set.univ : Set G), ‖f (g * u) - f g‖ ≤ eps p n := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun g _ => ?_
    have hc : Continuous fun z : G × G => ‖f (z.2 * z.1) - f z.2‖ :=
      ((hf.comp (continuous_snd.mul continuous_fst)).sub (hf.comp continuous_snd)).norm
    exact (hc.tendsto (1, g)).eventually_le_const (by simpa using eps_pos n)
  exact key.mono fun u hu g => hu g trivial

def Q (f : G → ℂ_[p]) (U : OpenSubgroup G) : Level (ArtinSoluble.Z.K.Witt p) U →+ ℂ_[p] where
  toFun x := x.coeff.sum (fun g a => (a : ℂ_[p]) * f g.out)
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]

theorem hasInt_iff (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (f : G → ℂ_[p]) (v : ℂ_[p]) :
    HasInt θ f v ↔ ∀ n U, Near f n U → ‖Q f U (proj U θ) - v‖ ≤ eps p n := Iff.rfl

theorem Q_single_eq (f : G → ℂ_[p]) (U : OpenSubgroup G) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    Q f U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) =
      (a : ℂ_[p]) * f (g : G ⧸ U.toSubgroup).out := by
  show (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a).coeff.sum
    (fun g a => (a : ℂ_[p]) * f g.out) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

variable {f : G → ℂ_[p]} {n : ℕ} {U : OpenSubgroup G}

theorem Q_single (hU : Near f n U) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    ‖Q f U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) - (a : ℂ_[p]) * f g‖ ≤ eps p n := by
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [Q_single_eq, e, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (witt_norm a)).trans (hU g u hu)

theorem Q_norm {r : ℝ} (hr : ∀ g, ‖f g‖ ≤ r) (U : OpenSubgroup G) (x : Level (ArtinSoluble.Z.K.Witt p) U) :
    ‖Q f U x‖ ≤ r := by
  induction x using Level.induction with
  | single g a =>
    rw [Q_single_eq, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (witt_norm a)).trans (hr _)
  | add x y hx hy => rw [map_add]; exact (na _ _).trans (max_le hx hy)

theorem Q_transition {V : OpenSubgroup G} (hV : Near f n V) (h : U ≤ V) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) :
    ‖Q f U (proj U θ) - Q f V (proj V θ)‖ ≤ eps p n := by
  rw [← transition_proj h θ]
  generalize proj U θ = x
  induction x using Level.induction with
  | add x y hx hy => simp only [map_add]; exact add_close hx hy
  | single g a =>
    rw [transition_single]
    exact tri (Q_single (fun g u hu => hV g u (h hu)) g a) (flip' (Q_single hV g a))

theorem Q_compare {m : ℕ} {V : OpenSubgroup G} (hU : Near f n U) (hV : Near f m V) (hmn : n ≤ m)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖Q f U (proj U θ) - Q f V (proj V θ)‖ ≤ eps p n :=
  tri (flip' (Q_transition hU (inf_le_left : U ⊓ V ≤ U) θ))
    ((Q_transition hV (inf_le_right : U ⊓ V ≤ V) θ).trans (eps_anti hmn))

theorem integ_norm [IsTopologicalGroup G] [CompactSpace G] (hf : Continuous f)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {r : ℝ} (hr : ∀ g, ‖f g‖ ≤ r) : ‖integ θ f‖ ≤ r := by
  choose L hL using exists_near hf
  let s : ℕ → ℂ_[p] := fun k => Q f (L k) (proj (L k) θ)
  have hs : CauchySeq s := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (base_lt (p := p))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    exact (flip' (Q_compare (hL N) (hL k) hk θ)).trans_lt hN
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hs
  have ex : ∃ v, HasInt θ f v := by
    refine ⟨v, (hasInt_iff θ f v).2 fun n U hU => ?_⟩
    refine le_of_tendsto (tendsto_const_nhds.sub hv).norm ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact Q_compare hU (hL k) hk θ
  have w : HasInt θ f (integ θ f) := Classical.epsilon_spec ex
  rw [hasInt_iff] at w
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (base_lt (p := p))
  have a := (norm_add_le (integ θ f - s N) (s N)).trans (add_le_add (flip' (w N _ (hL N))) (Q_norm hr _ _))
  rw [sub_add_cancel] at a
  have b : eps p N < ε := hN
  linarith

end ArtinAllFieldsLemmas.KatzMeasurePullback
