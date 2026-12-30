import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.all false
noncomputable section
open Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzUniquenessValues
open ArtinAllFieldsProofs.Z ArtinSoluble ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

abbrev eps (p n : ℕ) : ℝ := (p : ℝ)⁻¹ ^ n

theorem eps_nonneg (n : ℕ) : 0 ≤ eps p n := by unfold eps; positivity

theorem eps_pos (n : ℕ) : 0 < eps p n := by
  have := (Fact.out : p.Prime).pos
  unfold eps; positivity

theorem base_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem eps_le_one (n : ℕ) : eps p n ≤ 1 := pow_le_one₀ (by positivity) (base_lt (p := p)).le

theorem eps_anti {m n : ℕ} (h : m ≤ n) : eps p n ≤ eps p m :=
  pow_le_pow_of_le_one (by positivity) (base_lt (p := p)).le h

theorem eps_tendsto : Tendsto (eps p) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) base_lt

theorem eq_of_le {x y : ℂ_[p]} (h : ∀ n, ‖x - y‖ ≤ eps p n) : x = y :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto eps_tendsto (Eventually.of_forall h)))

theorem na (x y : ℂ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem tri {x y z : ℂ_[p]} {r : ℝ} (h : ‖x - y‖ ≤ r) (h' : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  have := (na (x - y) (y - z)).trans (max_le h h')
  simpa using this

theorem flip' {x y : ℂ_[p]} {r : ℝ} (h : ‖x - y‖ ≤ r) : ‖y - x‖ ≤ r := by rwa [norm_sub_rev]

theorem add_close {a b c d : ℂ_[p]} {r : ℝ} (h : ‖a - c‖ ≤ r) (h' : ‖b - d‖ ≤ r) : ‖a + b - (c + d)‖ ≤ r := by
  rw [show a + b - (c + d) = (a - c) + (b - d) by ring]
  exact (na _ _).trans (max_le h h')

theorem mul_close {a b c d : ℂ_[p]} {r : ℝ} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h : ‖a - c‖ ≤ r) (h' : ‖b - d‖ ≤ r) :
    ‖a * b - c * d‖ ≤ r := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (na _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h
  · exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h'

def ball (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (na a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem witt_norm (a : ArtinSoluble.Z.K.Witt p) : ‖(a : ℂ_[p])‖ ≤ 1 := by
  refine Subring.topologicalClosure_minimal (t := ball p) _ (Subring.closure_le.2 ?_)
    (isClosed_le continuous_norm continuous_const) a.2
  rintro z ⟨n, hn, hz⟩
  have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
  refine (pow_le_one_iff_of_nonneg (norm_nonneg z) hn0).1 ?_
  rw [← norm_pow, hz, norm_one]

theorem char_norm [IsTopologicalGroup G] [CompactSpace G] {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (g : G) :
    ‖(χ g : ℂ_[p])‖ = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_norm.comp hχ)).bddAbove
  have key : ∀ g : G, ‖(χ g : ℂ_[p])‖ ≤ 1 := fun g => by
    by_contra h
    rw [not_le] at h
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h
    have := hC ⟨g ^ k, rfl⟩
    simp [map_pow, norm_pow] at this
    linarith
  refine le_antisymm (key g) ?_
  have h : ‖(χ g : ℂ_[p])‖ * ‖(χ g⁻¹ : ℂ_[p])‖ = 1 := by simp [← norm_mul, ← Units.val_mul, ← map_mul]
  nlinarith [key g⁻¹, norm_nonneg (χ g : ℂ_[p]), norm_nonneg (χ g⁻¹ : ℂ_[p])]

def Small (χ : G →* ℂ_[p]ˣ) (n : ℕ) (U : OpenSubgroup G) : Prop :=
  ∀ g ∈ U, ‖(χ g : ℂ_[p]) - 1‖ ≤ eps p n

theorem exists_small [IsTopologicalGroup G] [CompactSpace G] {χ : G →* ℂ_[p]ˣ} (hχ : Cont χ) (n : ℕ) :
    ∃ U : OpenSubgroup G, Small χ n U := by
  have one := char_norm hχ
  let S : Subgroup G :=
    { carrier := {g | ‖(χ g : ℂ_[p]) - 1‖ ≤ eps p n}
      one_mem' := by simpa using eps_nonneg n
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul, Units.val_mul] at *
        have := mul_close (d := (1 : ℂ_[p])) (one b).le (norm_one (α := ℂ_[p])).le ha hb
        simpa using this
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        have e : (χ a⁻¹ : ℂ_[p]) - 1 = (χ a⁻¹ : ℂ_[p]) * (1 - (χ a : ℂ_[p])) := by
          rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
        rw [e, norm_mul, one, one_mul, norm_sub_rev]; exact ha }
  refine ⟨⟨S, S.isOpen_of_mem_nhds (g := 1) ?_⟩, fun g hg => hg⟩
  have hc : Continuous fun g => ‖(χ g : ℂ_[p]) - 1‖ := (Continuous.sub hχ continuous_const).norm
  have := (hc.tendsto 1).eventually_le_const (u := eps p n) (by simpa using eps_pos n)
  exact this

def R (χ : G →* ℂ_[p]ˣ) (U : OpenSubgroup G) : Level (ArtinSoluble.Z.K.Witt p) U →+ ℂ_[p] where
  toFun x := x.coeff.sum (fun g a => (a : ℂ_[p]) * (χ g.out : ℂ_[p]))
  map_zero' := by simp
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])]

theorem hasVal_iff (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) (χ : G →* ℂ_[p]ˣ) (v : ℂ_[p]) :
    HasVal θ χ v ↔ ∀ n U, Small χ n U → ‖R χ U (proj U θ) - v‖ ≤ eps p n := Iff.rfl

theorem R_single_eq (χ : G →* ℂ_[p]ˣ) (U : OpenSubgroup G) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    R χ U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) =
      (a : ℂ_[p]) * (χ (g : G ⧸ U.toSubgroup).out : ℂ_[p]) := by
  show (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a).coeff.sum
    (fun g a => (a : ℂ_[p]) * (χ g.out : ℂ_[p])) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

variable {χ : G →* ℂ_[p]ˣ} {n : ℕ} {U : OpenSubgroup G}

theorem R_single (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) (hU : Small χ n U) (g : G) (a : ArtinSoluble.Z.K.Witt p) :
    ‖R χ U (MonoidAlgebra.single (g : G ⧸ U.toSubgroup) a) - (a : ℂ_[p]) * χ g‖ ≤ eps p n := by
  obtain ⟨⟨u, hu⟩, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  rw [R_single_eq, e, map_mul, Units.val_mul, ← mul_sub, norm_mul,
    show (χ g : ℂ_[p]) * χ u - χ g = χ g * (χ u - 1) by ring, norm_mul, h1, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (witt_norm a)).trans (hU u hu)

theorem R_norm (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) (U : OpenSubgroup G) (x : Level (ArtinSoluble.Z.K.Witt p) U) :
    ‖R χ U x‖ ≤ 1 := by
  induction x using Level.induction with
  | single g a => rw [R_single_eq, norm_mul, h1, mul_one]; exact witt_norm a
  | add x y hx hy => rw [map_add]; exact (na _ _).trans (max_le hx hy)

theorem R_one (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) (hU : Small χ n U) : ‖R χ U 1 - 1‖ ≤ eps p n := by
  simpa [MonoidAlgebra.one_def] using R_single h1 hU 1 1

theorem R_mul (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) (hU : Small χ n U) (x y : Level (ArtinSoluble.Z.K.Witt p) U) :
    ‖R χ U (x * y) - R χ U x * R χ U y‖ ≤ eps p n := by
  induction x using Level.induction with
  | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul]; exact add_close hx hx'
  | single g a =>
    induction y using Level.induction with
    | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add]; exact add_close hy hy'
    | single g' a' =>
      rw [MonoidAlgebra.single_mul_single, ← QuotientGroup.mk_mul]
      refine tri (R_single h1 hU _ _) (flip' ?_)
      rw [show ((a * a' : ArtinSoluble.Z.K.Witt p) : ℂ_[p]) * χ (g * g') = ((a : ℂ_[p]) * χ g) * ((a' : ℂ_[p]) * χ g') by
        push_cast [map_mul, Units.val_mul]; ring]
      refine mul_close (R_norm h1 U _) ?_ (R_single h1 hU g a) (R_single h1 hU g' a')
      rw [norm_mul, h1, mul_one]; exact witt_norm a

theorem R_levelMap {V : OpenSubgroup H} {χ : H →* ℂ_[p]ˣ} (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) (hV : Small χ n V)
    (φ : G →ₜ* H) (h : ∀ g ∈ U, φ g ∈ V) (x : Level (ArtinSoluble.Z.K.Witt p) U) :
    ‖R χ V (levelMap _ φ U V h x) - R (χ.comp φ.toMonoidHom) U x‖ ≤ eps p n := by
  induction x using Level.induction with
  | add x y hx hy => simp only [map_add]; exact add_close hx hy
  | single g a =>
    rw [levelMap_single]
    exact tri (R_single h1 hV (φ g) a) (flip' (R_single (χ := χ.comp φ.toMonoidHom) (fun g => h1 _)
      (fun u hu => hV _ (h u hu)) g a))

theorem R_transition (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) {U V : OpenSubgroup G} (hV : Small χ n V) (h : U ≤ V)
    (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖R χ U (proj U θ) - R χ V (proj V θ)‖ ≤ eps p n := by
  rw [← transition_proj h θ]
  generalize proj U θ = x
  induction x using Level.induction with
  | add x y hx hy => simp only [map_add]; exact add_close hx hy
  | single g a =>
    rw [transition_single]
    exact tri (R_single h1 (fun u hu => hV u (h hu)) g a) (flip' (R_single h1 hV g a))

theorem R_compare (h1 : ∀ g, ‖(χ g : ℂ_[p])‖ = 1) {m : ℕ} {V : OpenSubgroup G} (hU : Small χ n U) (hV : Small χ m V)
    (hmn : n ≤ m) (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖R χ U (proj U θ) - R χ V (proj V θ)‖ ≤ eps p n :=
  tri (flip' (R_transition h1 hU (inf_le_left : U ⊓ V ≤ U) θ))
    ((R_transition h1 hV (inf_le_right : U ⊓ V ≤ V) θ).trans (eps_anti hmn))

section
variable [IsTopologicalGroup G] [CompactSpace G] (hχ : Cont χ)
include hχ

theorem exists_hasVal (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ∃ v, HasVal θ χ v := by
  have h1 := char_norm hχ
  choose L hL using exists_small hχ
  let s : ℕ → ℂ_[p] := fun k => R χ (L k) (proj (L k) θ)
  have hs : CauchySeq s := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (base_lt (p := p))
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    exact (flip' (R_compare h1 (hL N) (hL k) hk θ)).trans_lt hN
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨v, (hasVal_iff θ χ v).2 fun n U hU => ?_⟩
  refine le_of_tendsto (tendsto_const_nhds.sub hv).norm ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact R_compare h1 hU (hL k) hk θ

theorem val_spec (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) {n : ℕ} {U : OpenSubgroup G} (hU : Small χ n U) :
    ‖R χ U (proj U θ) - val θ χ‖ ≤ eps p n :=
  Classical.epsilon_spec (exists_hasVal hχ θ) n U hU

theorem val_eq {θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G} {v : ℂ_[p]}
    (h : ∀ n U, Small χ n U → ‖R χ U (proj U θ) - v‖ ≤ eps p n) : val θ χ = v :=
  eq_of_le fun n => by
    obtain ⟨U, hU⟩ := exists_small hχ n
    exact tri (flip' (val_spec hχ θ hU)) (h n U hU)

theorem val_norm (θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) G) : ‖val θ χ‖ ≤ 1 := by
  obtain ⟨U, hU⟩ := exists_small hχ 0
  have a := (na (val θ χ - R χ U (proj U θ)) (R χ U (proj U θ))).trans
    (max_le ((flip' (val_spec hχ θ hU)).trans (eps_le_one 0)) (R_norm (char_norm hχ) U _))
  simpa using a

end

end ArtinAllFieldsLemmas.KatzUniquenessValues

open ArtinAllFieldsLemmas.KatzUniquenessValues ArtinSoluble.Iwasawa in
theorem ArtinAllFieldsProofs.Z.U.headVal_holds : ArtinAllFieldsProofs.Z.U.HeadVal := by
  unfold ArtinAllFieldsProofs.Z.U.HeadVal
  intro p _ G H _ _ _ _ _ _ _ _ _ _ χ hχ
  have h1 := char_norm hχ
  refine ⟨fun θ => Classical.epsilon_spec (exists_hasVal hχ θ), fun θ θ' => ?_, fun θ θ' => ?_, fun θ => ?_, ?_,
    fun g => ?_, fun φ θ => ?_⟩
  · refine val_eq hχ fun n U hU => ?_
    rw [map_mul (proj U)]
    exact tri (R_mul h1 hU _ _) (mul_close (R_norm h1 U _) (val_norm hχ θ) (val_spec hχ θ hU) (val_spec hχ θ' hU))
  · refine val_eq hχ fun n U hU => ?_
    rw [map_add (proj U), map_add]
    exact add_close (val_spec hχ θ hU) (val_spec hχ θ' hU)
  · refine val_eq hχ fun n U hU => ?_
    rw [map_neg (proj U), map_neg, show ∀ a b : ℂ_[p], -a - -b = b - a by intros; ring]
    exact flip' (val_spec hχ θ hU)
  · refine val_eq hχ fun n U hU => ?_
    rw [map_one (proj U)]
    exact R_one h1 hU
  · refine val_eq hχ fun n U hU => ?_
    rw [proj_of]
    simpa using R_single h1 hU g 1
  · have hφ : ArtinAllFieldsProofs.Z.Cont (χ.comp φ.toMonoidHom) := Continuous.comp (g := fun x => (χ x : ℂ_[p])) hχ φ.continuous
    refine val_eq hχ fun n V hV => ?_
    rw [proj_push φ (V.comap φ.toMonoidHom φ.continuous) V (mem_of_mem_comap φ V)]
    exact tri (R_levelMap h1 hV φ _ _)
      (val_spec hφ θ (U := V.comap φ.toMonoidHom φ.continuous) fun u hu => hV _ hu)
