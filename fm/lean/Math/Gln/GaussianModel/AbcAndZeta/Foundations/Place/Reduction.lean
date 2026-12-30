import Gln.ForMathlib.ValuedLattice.RealFiltration.Rescale
import Gln.GaussianModel.AbcAndZeta.Foundations.Place.IntegralStructure
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Subquotient

open Filter Topology ValuedModule RankModule MetricLattice
open Subquotient (coe_le_coe coe_infComap coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaceModule

variable {O K R k G : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R]
    [Algebra O R] [CommRing k]
  [Monoid G] {ι κ : Type} [Fintype ι] [Fintype κ]

section Level

variable {P : PlaceModule R} (n : ℕ) [NeZero n]

variable (P) in
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨Sub.hom_mono hX.2 le_rfl (mem_ball_hom_ball t 0), hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}

theorem val_coe {ℓ : k →+* _} (A : ((P.ballInterval n).rankModule ℓ).Sub ι) :
    val A.1 = n * (dim A - Fintype.card ι) :=
  (Subquotient.val_coe A).trans ((congrArg _ (val_ball n)).trans (mul_sub ..).symm)

noncomputable def Action.onAdicQuotientOver (a : P.Action G) (ℓ : k →+* _) :
    ((P.ballInterval n).rankModule ℓ).Action G :=
  (P.ballInterval n).action ℓ a.hom fun g ι _ A mem => by
    simpa only [a.app_ball] using! (a.hom g).isLax.monotone.mapsTo_Icc mem

variable (O P n ι) in
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  let step (k : ℤ) : (P.adicQuotient O n).Sub ι := ⟨P.ball (min k.toNat n : ℕ) ι,
    ball_antitone (Nat.cast_le.2 inf_le_right), ball_antitone (Nat.cast_nonneg _)⟩
  .ofInt (s := step) (m := 0) (n := n)
    (fun _ _ le => coe_le_coe.1 (ball_antitone (mod_cast by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by simp))) (Subtype.ext (congrArg (P.ball · ι) (by simp)))

theorem adicFiltration_eq_pow : P.adicFiltration O ι n =
    Filtration.pow (P.adicFiltration O Unit n) ι := by
  have lax : IsLax (.id O) (algebraMap O R) fun {ι} _ (A : (P.adicQuotient O n).Sub ι) => A.1 :=
    .of_le_infComap fun _ _ _ => (coe_infComap rfl).le
  refine RealFiltration.ext fun a => Subtype.ext ?_
  let B := (P.adicFiltration O Unit n).step a
  calc P.ball (min ⌈a⌉₊ n : ℕ) ι = Sub.box fun _ => B.1 := ball_eq_box _
    _ = (Sub.box fun _ : ι => B).1 := (lax.map_box _).symm

end Level

section Graded

variable {P : PlaceModule R} (ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator) (j : ℕ) (X : P.Sub ι)

noncomputable def leadingTerms : ((P.ballInterval 1).rankModule ℓ).Sub ι :=
  ⟨layer j 1 X, layer_mem_Icc ..⟩

theorem dim_leadingTerms : dim (leadingTerms ℓ j X) =
    val (X ⊔ P.ball (j + 1) ι) - val (X ⊔ P.ball j ι) + Fintype.card ι := by
  simpa [leadingTerms, val_layer, sub_eq_iff_eq_add] using! (val_coe (leadingTerms ℓ j X)).symm

theorem leadingTerms_inf_ball (m : ℕ) :
    leadingTerms ℓ j (X ⊓ P.ball m ι) = if m ≤ j then leadingTerms ℓ j X else ⊥ := by
  have divided : layer j 1 (X ⊓ P.ball m ι) =
      P.ball 0 ι ⊓ P.ball (-j + m) ι ⊓ twist (-j) X ⊔ P.ball (1 : ℕ) ι := by
    rw [layer, twist_inf, twist_ball, inf_comm (twist ..), inf_assoc]
  split_ifs with le <;> refine Subtype.ext (divided.trans ?_)
  · rw [inf_of_le_left (ball_antitone (by simpa))]
    rfl
  · have small : P.ball (-j + m) ι ≤ P.ball (1 : ℕ) ι :=
      ball_antitone (le_neg_add_iff_add_le.2 (mod_cast not_le.1 le))
    exact sup_of_le_right (inf_le_of_left_le (inf_le_of_right_le small))

variable (O ι) (n : ℕ+)

noncomputable def graded : MetricLatticeHom ((P.adicQuotient O n).Sub ι)
    (Rescaled (((P.ballInterval 1).rankModule ℓ).Sub (Σ _ : Fin n, ι)) n) :=
  let gr (A : (P.adicQuotient O n).Sub ι) := Sub.pi (.refl _) fun j : Fin n => leadingTerms ℓ j A.1
  have length (A) : dim (gr A) = n * dim A := by
    obtain ⟨ball_le, le_ball⟩ := A.2
    have degree : val A.1 = n * (dim A - Fintype.card ι) := val_coe A
    calc _ = ∑ j ∈ .range n, dim (leadingTerms ℓ j A.1) := by rw [dim_pi, Finset.sum_range]
      _ = val (A.1 ⊔ P.ball n ι) - val (A.1 ⊔ P.ball (0 : ℕ) ι) + n * Fintype.card ι := by
          rw [← Finset.sum_range_sub (val <| A.1 ⊔ P.ball · ι)]
          simp [dim_leadingTerms, Finset.sum_add_distrib]
      _ = n * dim A := by simp [ball_le, le_ball, val_ball, degree, mul_sub]
  { toFun := gr
    monotone' _ _ le := Sub.pi_mono fun j =>
      coe_le_coe.1 ((isLax_layer j 1).monotone (coe_le_coe.2 le))
    val_map A := (div_eq_iff (by simp)).2 ((length A).trans (mul_comm ..))
    map_top := show gr ⊤ = ⊤ from eq_of_le_of_dim_le le_top (by simp [length, dim_top]) }

local notation "Ξ" => adicFiltration O ι P n
local notation "order" =>
  RealFiltration.rescale n (Filtration.pi (Equiv.refl _) fun j : Fin n => RealFiltration.const j)

theorem graded_inf_step (A) (a : ℝ) :
    graded O ι ℓ n (A ⊓ (Ξ).step a) = graded O ι ℓ n A ⊓ (order).step a := by
  have meet : (A ⊓ (Ξ).step a).1 = A.1 ⊓ P.ball (min ⌈a⌉₊ n : ℕ) ι := coe_infComap (by simp)
  have summand (j : Fin n) : leadingTerms ℓ j (A ⊓ (Ξ).step a).1 =
      leadingTerms ℓ j A.1 ⊓ (RealFiltration.const j).step a := by
    rw [meet, leadingTerms_inf_ball, RealFiltration.step_const]
    by_cases le : a ≤ j <;> simp [Nat.ceil_le, le]
  exact (congrArg (Sub.pi _) (funext summand)).trans Sub.pi_inf_pi.symm

theorem map_graded_adicFiltration : (Ξ).map (graded O ι ℓ n) = order :=
  RealFiltration.ext fun a => by
    simpa only [MetricLatticeHom.map_top, top_inf_eq] using! graded_inf_step O ι ℓ n ⊤ a

theorem inner_map_graded (w) : ⟪(Ξ).map (graded O ι ℓ n), w.map (graded O ι ℓ n)⟫ = ⟪Ξ, w⟫ :=
  RealFiltration.inner_map_of_val_inf _ fun a b => by
    rw [← RealFiltration.step_map, map_graded_adicFiltration, inf_comm, ← graded_inf_step,
      MetricLatticeHom.val_map, inf_comm]

end Graded

namespace IntegralStructure

variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}

variable (n : ℕ) [NeZero n]

section Scalars

variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)

noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne, val_eq_dim] }

variable {L} in
theorem isEquivariant_reductionAlong {a : M.Action G} {b : P.Action G}
    (equivariant : L.IsEquivariant a b.genericFibre) :
    (L.reductionAlong n above).IsEquivariant a (b.onAdicQuotientOver ℓ) :=
  fun g _ _ S => Subtype.ext (lattice_app equivariant g S n)

variable (t : Matrix κ ι O) (S : M.Sub ι)

theorem coe_map_reductionAlong : (((L.reductionAlong n above).app S).map (t.map σ)).1 =
    (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) := coe_mapSup congr(t.map $above)

theorem mul_dist_map : letI r := L.reductionAlong n above
    n * dist (r.app (S.map (t.mapAlgebraMap K))) ((r.app S).map (t.map σ)) =
      L.truncatedIndex t S n := by
  have lax := coe_le_coe.2 ((L.reductionAlong n above).map_app_le t S)
  rw [truncatedIndex, ← L.coe_map_reductionAlong n above, dist_comm]
  exact (Subquotient.dist_coe ..).symm.trans (dist_of_le lax)

theorem mul_dist_infKer : letI r := L.reductionAlong n above
    n * dist (r.app (S.infKer (t.mapAlgebraMap K))) ((r.app S).infKer (t.map σ)) =
      L.truncatedIndex t S n := by
  let r := L.reductionAlong n above
  let kernel := L.lattice (S.infKer (t.mapAlgebraMap K)) n
  let solutions := (L.lattice S n).infComap (t.mapAlgebraMap R) (P.ball n κ)
  have coe_eq : ((r.app S).infKer (t.map σ)).1 = solutions := coe_infComap congr(t.map $above)
  have le : kernel ≤ solutions := by
    simpa only [L.lattice_bot] using! (L.isLax_lattice n).le_infComap S t ⊥
  calc n * dist (r.app (S.infKer (t.mapAlgebraMap K))) ((r.app S).infKer (t.map σ))
    _ = dist kernel solutions := coe_eq ▸ (Subquotient.dist_coe ..).symm
    _ = val solutions - val kernel := dist_of_le le
    _ = L.truncatedIndex t S n := (L.truncatedIndex_eq_val_infComap_sub t S n).symm

end Scalars

noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

noncomputable abbrev reductionValuationHom :
    MetricLatticeHom (M.Sub ι) ((P.adicQuotient O n).Sub ι) :=
  (L.reduction n).toMetricLatticeHom ι

end IntegralStructure

variable {P : PlaceModule R} {ord : O → ℤ} [P.IsValuedBy ord] (n : ℕ) [NeZero n] {c : O}

theorem map_step_adicFiltration_le {e : ℝ} (le : c ≠ 0 → e ≤ ord c) [DecidableEq ι] (a : ℝ) :
    ((P.adicFiltration O ι n).step a).map (c • 1) ≤ (P.adicFiltration O ι n).step (a + e) := by
  obtain rfl | ne := eq_or_ne c 0
  · simp
  have depth : (min ⌈a + e⌉₊ n : ℕ) ≤ (min ⌈a⌉₊ n : ℕ) + ord c := by
    have ceil_le : ⌈a + e⌉ ≤ ⌈a⌉ + ord c := by grw [le ne, Int.ceil_add_intCast]
    have nonneg : 0 ≤ ord c := mod_cast IsValuedBy.nonneg P c
    simp only [← Int.ceil_toNat]
    omega
  have maps : algebraMap O R c • 1 ∈
      (P.ball (min ⌈a⌉₊ n : ℕ) ι).hom (P.ball (min ⌈a + e⌉₊ n : ℕ) ι) :=
    Sub.hom_mono le_rfl (ball_antitone (mod_cast depth)) (smul_mem_ball_hom c 1 _)
  refine Sub.mapSup_le_iff.2 ⟨?_, bot_le⟩
  exact (mem_hom_iff (by simp [Matrix.smul_one_eq_diagonal, -algebraMap_smul])).2 maps

end PlaceModule
