import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ClassCalculus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.CompactSupportCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PolarParts

noncomputable section
open Filter Topology

namespace ArtinSoluble.L.BerkovichSpaces.VectorMap₂
open C.Rec
variable {p : ℕ} [Fact p.Prime] {ε ε' r : ℝ} {k : ℤ}

section
variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z U : Set (Pt p R)} {s s' d d' : R} {x : Pt p R} {φ : AlexanderSpanierDeRhamCochain p R}

def Off (Z U : Set (Pt p R)) (d : R) : Prop := ∀ x, x ∈ U ↔ x ∈ Z ∧ x d ≠ 0

def fr (ε : ℝ) (s d : R) : CylinderFunction ℂ_[p] R := .X s * .inv ε d

theorem fn_fr : (AlexanderSpanierDeRhamCochain.var s * AlexanderSpanierDeRhamCochain.inv ε d : AlexanderSpanierDeRhamCochain p R) = AlexanderSpanierDeRhamCochain.fn (fr ε s d) := (map_mul ..).symm

theorem fr_apply (u : R → ℂ_[p]) : (fr ε s d : CylinderFunction ℂ_[p] R) u = u s * if 0 < ε ∧ ε < ‖u d‖ then (u d)⁻¹ else 0 := rfl

theorem fraction_mem_analyticCylSubalgebra (h : ε < x d) : fr ε s d ∈ Calc.analyticCylSubalgebra x := by
  have := AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_var s) (AlexanderSpanierDeRhamCochain.reg_inv h)
  rw [fn_fr] at this
  obtain ⟨V, m, h⟩ := this
  exact Calc.fn_mem_analyticForms_iff.1 (h x (mem_of_mem_nhds m) [] (by simp))

theorem Off.null (o : Off Z U d) (e : 0 < ε) (z : x ∈ Z) (n : x ∉ U) : AlexanderSpanierDeRhamCochain.fn (fr ε s d) ∈ deRhamComplex.null x :=
  AlexanderSpanierDeRhamCochain.null_fn (((x.tendsto_coord d).eventually_le_const ((by simpa [o x, z] using n : x d = 0).trans_lt e)).mono fun u h => by
    simp [fr_apply, h.not_gt])

theorem Off.nullOn (o : Off Z U d) (e : 0 < ε) (h : deRhamComplex.NullOn U φ) : (small r).NullOn Z (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) := fun x z =>
  AlexanderSpanierDeRhamCochain.small_of_null ((em (x ∈ U)).elim (fun m => AlexanderSpanierDeRhamCochain.mul_null _ (h x m)) fun n => AlexanderSpanierDeRhamCochain.null_mul (o.null e z n) _)

def Low (U : Set (Pt p R)) (d : R) (φ : AlexanderSpanierDeRhamCochain p R) (ε : ℝ) : Prop := 0 < ε ∧ ∀ x ∈ U, φ ∉ deRhamComplex.null x → ε < x d

theorem Off.low (o : Off Z U d) (h : deRhamComplex.Chain U k φ) : ∀ᶠ ε in 𝓝[>] 0, Low U d φ ε := by
  obtain ⟨K, s, c, n⟩ := h.supp
  obtain ⟨δ, pos, le⟩ := c.exists_forall_le' (Pt.continuous_val d).continuousOn fun x hx => (x.nonneg d).lt_of_ne' ((o x).1 (s hx)).2
  filter_upwards [Ioo_mem_nhdsGT pos] with ε e using ⟨e.1, fun x m k => e.2.trans_le (le x (by_contra fun j => k (n x ⟨m, j⟩)))⟩

theorem Off.chain (o : Off Z U d) (h : deRhamComplex.Chain U k φ) (l : Low U d φ ε) (s) : (small 0).Chain Z k (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) ∧
    (small 0).NullOn Z (AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) - AlexanderSpanierDeRhamCochain.fn (fr ε s d) * AlexanderSpanierDeRhamCochain.D φ) := by
  have three (x) (z : x ∈ Z) : AlexanderSpanierDeRhamCochain.fn (fr ε s d) ∈ deRhamComplex.null x ∨ φ ∈ deRhamComplex.null x ∨ φ ∈ deRhamComplex.reg x ∧ fr ε s d ∈ Calc.analyticCylSubalgebra x :=
    (em' (x ∈ U)).imp (o.null l.1 z) fun m => or_iff_not_imp_left.2 fun n => ⟨h.reg x m, fraction_mem_analyticCylSubalgebra (l.2 x m n)⟩
  obtain ⟨K, sub, c, n⟩ := h.supp
  refine ⟨⟨zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) h.deg, fun x z => ?_, K, fun x m => ((o x).1 (sub m)).1, c, fun x z => AlexanderSpanierDeRhamCochain.small_of_null
    ((em (x ∈ U)).elim (fun m => AlexanderSpanierDeRhamCochain.mul_null _ (n x ⟨m, z.2⟩)) fun n => AlexanderSpanierDeRhamCochain.null_mul (o.null l.1 z.1 n) _)⟩, fun x z => ?_⟩
  · rcases three x z with a | a | a
    exacts [AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.null_mul a _), AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.mul_null _ a), AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_fn a.2) a.1]
  · rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_fn _), zpow_zero, one_smul, add_sub_cancel_right]
    rcases three x z with a | a | a
    exacts [AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_D a) _), AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ a), (AlexanderSpanierDeRhamCochain.reg_mul_small a.1 (AlexanderSpanierDeRhamCochain.small_D_fn a.2)).2]

theorem Off.closed (o : Off Z U d) (h : deRhamComplex.Closed U k φ) (l : Low U d φ ε) (s) : (small 0).Closed Z k (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) :=
  ⟨(o.chain h.1 l s).1, fun x z => by
    have := add_mem ((o.chain h.1 l s).2 x z) (o.nullOn (s := s) (φ := AlexanderSpanierDeRhamCochain.D φ) l.1 h.closed x z)
    rwa [sub_add_cancel] at this⟩

theorem Off.exact (o : Off Z U d) (h : deRhamComplex.Exact U k φ) (s) : ∀ᶠ ε in 𝓝[>] 0, (small 0).Exact Z k (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) := by
  obtain ⟨b, c, n⟩ := h.prim
  refine (o.low c).mono fun ε l => ⟨zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) h.deg, _, (o.chain c l s).1, fun x z => ?_⟩
  have := sub_mem (o.nullOn (s := s) (φ := φ - AlexanderSpanierDeRhamCochain.D b) l.1 n x z) ((o.chain c l s).2 x z)
  rwa [mul_sub, sub_sub_sub_cancel_right] at this

theorem Off.relation (o : Off Z U d) (o' : Off Z U d') (h : deRhamComplex.Chain U k φ) (l : Low U d φ ε) (l' : Low U d' φ ε') {I : Type} [Fintype I]
    {c : I → ℂ_[p]} {c' : ℂ_[p]} {s : I → R} (e : (∑ i, c i • s i) * d' = d * c' • s') (r0 : 0 < r) :
    (small r).Exact Z k (AlexanderSpanierDeRhamCochain.fn (∑ i, c i • fr ε (s i) d - c' • fr ε' s' d') * φ) := by
  refine ⟨zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) h.deg, 0, ⟨zero_mem _, fun _ _ => zero_mem _, ∅, by simp, by simp, fun _ _ => zero_mem _⟩, fun x z => ?_⟩
  rw [map_zero, sub_zero]
  obtain m | m := em' (x ∈ U)
  · refine AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.null_mul ?_ _)
    simp only [map_sub, map_sum, map_smul]
    exact sub_mem (sum_mem fun _ _ => AlexanderSpanierDeRhamCochain.null_smul (o.null l.1 z m) _) (AlexanderSpanierDeRhamCochain.null_smul (o'.null l'.1 z m) _)
  by_cases n : φ ∈ deRhamComplex.null x
  · exact AlexanderSpanierDeRhamCochain.small_of_null (AlexanderSpanierDeRhamCochain.mul_null _ n)
  have a := l.2 x m n
  have a' := l'.2 x m n
  have an : ∑ i, c i • fr ε (s i) d - c' • fr ε' s' d' ∈ Calc.analyticCylSubalgebra x :=
    sub_mem (sum_mem fun _ _ => Subalgebra.smul_mem _ (fraction_mem_analyticCylSubalgebra a) _) (Subalgebra.smul_mem _ (fraction_mem_analyticCylSubalgebra a') _)
  refine AlexanderSpanierDeRhamCochain.fn_mul_small an (tendsto_zero_iff_norm_tendsto_zero.2 ?_) (h.reg x m) r0
  have t := (x.tendsto_eval ((∑ i, c i • .X (s i)) * .X d' - .X d * c' • .X s')).div ((x.tendsto_coord d).mul (x.tendsto_coord d'))
    (mul_pos (l.1.trans a) (l'.1.trans a')).ne'
  simp only [map_sub, map_mul, map_sum, map_smul, MvPolynomial.aeval_X, MvPolynomial.eval_X, id, e, sub_self, map_zero, zero_div] at t
  refine t.congr' ?_
  filter_upwards [(x.tendsto_coord d).eventually_const_lt a, (x.tendsto_coord d').eventually_const_lt a'] with u b b'
  have sum (F : I → CylinderFunction ℂ_[p] R) : (∑ i, F i) u = ∑ i, F i u := map_sum (AddMonoidHom.mk' (fun F : CylinderFunction ℂ_[p] R => F u) fun _ _ => rfl) _ _
  have sub (F G : CylinderFunction ℂ_[p] R) : (F - G) u = F u - G u := rfl
  rw [Pi.div_apply, ← norm_mul, ← norm_div, ← div_sub_div _ _ (norm_pos_iff.1 (l.1.trans b)) (norm_pos_iff.1 (l'.1.trans b'))]
  simp [sum, sub, fr_apply, b, b', l.1, l'.1, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
end

variable {ι X : Type} [Fintype ι] (D : Disc p ι X)

def graph : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p (Hol D) × M p ι) where
  carrier := {z | ∀ r > 0, ∀ᶠ s in atTop, (small r).Exact (spec D) (Fintype.card ι) (z.1 - ∑ a ∈ s, z.2 a • AlexanderSpanierDeRhamCochain.pole D a)}
  zero_mem' _ _ := .of_forall fun _ => by simpa using Cx.Exact.zero
  add_mem' a b r h := ((a r h).and (b r h)).mono fun s h => by simpa [add_smul, Finset.sum_add_distrib, sub_add_sub_comm] using h.1.add h.2
  smul_mem' c z a r h := by
    obtain rfl | c0 := eq_or_ne c 0
    · exact .of_forall fun _ => by simpa using Cx.Exact.zero
    have pos : 0 < r / ‖c‖ := by positivity
    filter_upwards [a _ pos] with s k
    simpa [smul_sub, Finset.smul_sum, mul_smul] using k.weighted_smul (s := fun _ => r) c0 fun _ _ => ⟨pos.le, (mul_div_cancel₀ _ (by simpa)).le⟩

variable {D} {ω φ ψ : AlexanderSpanierDeRhamCochain p (Hol D)} {α : M p ι} {U : Set (Pt p (Hol D))} {s' d d' : Hol D}

theorem mem_graph : (ω, α) ∈ graph D ↔ ∀ r > 0, HasPolar D r ω α := forall₂_congr fun r r0 => by
  classical
  refine ⟨fun h => ?_, fun ⟨s, lt, h⟩ => (eventually_ge_atTop s).mono fun t le => ?_⟩
  · have fin := eventually_cofinite.1 (((zero_at_infty α).mono_left (cocompact_eq_cofinite _).ge).norm.eventually_lt_const (u := r) (by simpa))
    exact ((eventually_ge_atTop fin.toFinset).and h).exists.imp fun s h => ⟨fun a => not_imp_comm.1 fun n => h.1 (fin.mem_toFinset.2 n), h.2⟩
  rw [← Finset.sum_sdiff le, sub_add_eq_sub_sub_swap]
  refine h.sub (Finset.sum_induction _ _ (fun _ _ => Cx.Exact.add) .zero fun a ha => ?_)
  obtain ⟨β, e⟩ : ∃ β : M p ι, ∀ b, β b = if b = a then α a else 0 :=
    ⟨⟨⟨fun b => if b = a then α a else 0, continuous_of_discreteTopology⟩, tendsto_nhds_of_eventually_eq
      (((eventually_cofinite_ne a).filter_mono cocompact_le_cofinite).mono fun _ n => if_neg n)⟩, fun _ => rfl⟩
  have : HasPolar D r (α a • AlexanderSpanierDeRhamCochain.pole D a) β := ⟨{a}, by simp +contextual [e, r0.lt], by simpa [e] using Cx.Exact.zero⟩
  exact (this.exact_iff r0).2 (lt_of_le_of_lt ((β.toBCF.norm_le (norm_nonneg (α a))).2 fun b =>
    show ‖β b‖ ≤ _ by rw [e]; split_ifs <;> simp) (lt a (Finset.mem_sdiff.1 ha).2))

theorem polar_graph {z} (h : z ∈ graph D) : polar D z.1 = z.2 := polar_eq (mem_graph.1 h)

def val (s d : Hol D) (φ : AlexanderSpanierDeRhamCochain p (Hol D)) : M p ι := Classical.epsilon fun α => ∀ᶠ ε in 𝓝[>] 0, polar D (AlexanderSpanierDeRhamCochain.var s * AlexanderSpanierDeRhamCochain.inv ε d * φ) = α

theorem val_eq {s} (h : ∀ᶠ ε in 𝓝[>] 0, polar D (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) = α) : val s d φ = α := by
  simp only [← fn_fr] at h
  obtain ⟨ε, a, b⟩ := (h.and (Classical.epsilon_spec (p := fun α => ∀ᶠ ε in 𝓝[>] 0, polar D (AlexanderSpanierDeRhamCochain.var s * AlexanderSpanierDeRhamCochain.inv ε d * φ) = α) ⟨α, h⟩)).exists
  exact b.symm.trans a

variable (o : Off (spec D) U d) (h : deRhamComplex.Closed U (Fintype.card ι) φ)
include o

theorem Off.val_exact (h : deRhamComplex.Exact U (Fintype.card ι) φ) (s) : val s d φ = 0 := val_eq <| (o.exact h s).mono fun _ e =>
  polar_eq fun r r0 => ⟨∅, by simp [r0.lt], by simpa using e.exact_weighted_mono (s := fun _ => r) fun _ _ => ⟨le_rfl, r0.le⟩⟩

include h

theorem Off.mem (l : Low U d φ ε) (s) : (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ, polar D (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ)) ∈ graph D :=
  mem_graph.2 fun _ => hasPolar_polar fun _ r0 => (o.closed h l s).closed_weighted_mono fun _ _ => ⟨le_rfl, r0.le⟩

theorem Off.polar_rel (o' : Off (spec D) U d') (l : Low U d φ ε) (l' : Low U d' φ ε') {I : Type} [Fintype I] {c : I → ℂ_[p]} {c' : ℂ_[p]}
    {s : I → Hol D} (e : (∑ i, c i • s i) * d' = d * c' • s') :
    ∑ i, c i • polar D (AlexanderSpanierDeRhamCochain.fn (fr ε (s i) d) * φ) = c' • polar D (AlexanderSpanierDeRhamCochain.fn (fr ε' s' d') * φ) := by
  have := polar_graph (sub_mem (sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (c i) (o.mem h l (s i))) (Submodule.smul_mem _ c' (o'.mem h l' s')))
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] at this
  rw [← sub_eq_zero, ← this]
  exact polar_eq fun r r0 => ⟨∅, by simp [r0.lt], by simpa [sub_mul, Finset.sum_mul] using o.relation o' h.1 l l' e r0⟩

theorem Off.val_low (l : Low U d φ ε) (s) : val s d φ = polar D (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ) := val_eq <| (o.low h.1).mono fun _ l' => by
  simpa using o.polar_rel h o l' l (c := 1) (c' := 1) (s := fun _ : Unit => s) (s' := s) (by simp [mul_comm])

theorem Off.val_mem : ∀ᶠ ε in 𝓝[>] 0, ∀ s, (AlexanderSpanierDeRhamCochain.fn (fr ε s d) * φ, val s d φ) ∈ graph D :=
  (o.low h.1).mono fun _ l s => by rw [o.val_low h l]; exact o.mem h l s

theorem Off.val_add (h' : deRhamComplex.Closed U (Fintype.card ι) ψ) (s) : val s d (φ + ψ) = val s d φ + val s d ψ :=
  val_eq (((o.val_mem h).and (o.val_mem h')).mono fun _ k => by simpa only [mul_add, Prod.mk_add_mk] using polar_graph (add_mem (k.1 s) (k.2 s)))

theorem Off.val_smul (c : ℂ_[p]) (s) : val s d (c • φ) = c • val s d φ :=
  val_eq ((o.val_mem h).mono fun _ k => by simpa only [mul_smul_comm, Prod.smul_mk] using polar_graph (Submodule.smul_mem _ c (k s)))

theorem Off.val_rel (o' : Off (spec D) U d') {I : Type} [Fintype I] {c : I → ℂ_[p]} {c' : ℂ_[p]} {s : I → Hol D}
    (e : (∑ i, c i • s i) * d' = d * c' • s') : ∑ i, c i • val (s i) d φ = c' • val s' d' φ := by
  obtain ⟨ε, l, l'⟩ := ((o.low h.1).and (o'.low h.1)).exists
  simpa only [o.val_low h l, o'.val_low h l'] using o.polar_rel h o' l l' e

end ArtinSoluble.L.BerkovichSpaces.VectorMap₂
