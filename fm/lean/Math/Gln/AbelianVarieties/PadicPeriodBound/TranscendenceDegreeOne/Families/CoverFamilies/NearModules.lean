import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Tiles
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UpperBound

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {k V ι κ ν μ : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq μ] {e N : V → ℕ}
theorem cyc_low (ψ : PolynomialModuleStructure V k ν) (w : Matrix ν μ k) (θ : Matrix ι ι (MvPolynomial V k)) (y) (s : (ι × ExponentBox₅ e) × μ) (h : ∀ i v, (θ i s.1.1).degreeOf v + s.1.2 v < e v) :
    (atM ψ θ * cyc ι e ψ w) y s = (cyc ι e ψ w * truncatedMulMatrix e e θ ⊗ₖ (1 : Matrix μ μ k)) y s := by
  have a : ∀ t : Matrix ι (ι × ExponentBox₅ e) (MvPolynomial V k), (atM ψ t * oneKronecker (ι × ExponentBox₅ e) w) y s = (ψ (t y.1 s.1) * w) y.2 s.2 := fun t => by
    simp [atM, Matrix.mul_apply, Fintype.sum_prod_type_right, one_apply]
  rw [cyc_eq, ← Matrix.mul_assoc, ← atM_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_one (truncatedMulMatrix e e θ),
    ← Matrix.one_mul w, mul_kronecker_mul, ← Matrix.mul_assoc, ← evalAtModule_map_C (ψ := ψ), ← atM_mul, Matrix.one_mul, a, a, generators_mul_mulCoeffMatrix (h _)]
theorem mulMatrix_eq_coeff_of_degreeOf_lt (p : MvPolynomial V k) (c a : ExponentBox₅ N) (h : ∀ v, p.degreeOf v + a v < N v) : CyclicPolynomialModule k N p c a = (p * monomial (mon a) 1).coeff (mon c) := by
  have r : ∀ d : ExponentBox₅ N, rot (mon d) (fun v => ⟨0, (a v).pos⟩) = d := fun d => _root_.funext fun v => Fin.ext (by simp [rot, Nat.mod_eq_of_lt])
  have := box_sum (e := N) (entryLinearMap k k c (fun v => ⟨0, (a v).pos⟩) ∘ₗ (CyclicPolynomialModule k N).toLinearMap) (p * monomial (mon a) 1) fun s z => .inl (lt_of_coeff h z)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, entryLinearMap_apply, map_mul, cyclicModule_monomial, mul_functionMatrix, r] at this
  rw [← this]; simp [mx, r]
end
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι β ν μ : ExponentialSizeIndexSets b} {S : UltrafilterModuleSystem b R G}
namespace Cov
variable (c : Cov R V β)
abbrev A (ι : ExponentialSizeIndexSets b) (j) (i : Option (β.ι j)) : Matrix (ι.ι j × β.ι j) (ι.ι j × β.ι j) (MvPolynomial V (R j)) := (1 : Matrix (ι.ι j) (ι.ι j) _) ⊗ₖ c.a j i
def dgA (j : ℕ) (v : V) : ℕ := Finset.univ.sup fun x : Option (β.ι j) × β.ι j × β.ι j => (c.a j x.1 x.2.1 x.2.2).degreeOf v
theorem degreeOf_entry_le (j i x x' v) : (c.A ι j i x x').degreeOf v ≤ c.dgA j v := by
  by_cases h : x.1 = x'.1
  · rw [A, kroneckerMap_apply, h, one_apply_eq, one_mul]
    exact Finset.le_sup (f := fun x : Option (β.ι j) × β.ι j × β.ι j => (c.a j x.1 x.2.1 x.2.2).degreeOf v) (Finset.mem_univ (i, x.2, x'.2))
  · simp [h]
abbrev HighIndexCondition (ι : ExponentialSizeIndexSets b) (e : BoxSides b V) (j) (s : (ι.ι j × β.ι j) × ExponentBox₅ (e.e j)) : Prop := ¬∀ v, s.2 v < e.e j v - c.dgA j v
theorem gen_A {j} {n N : V → ℕ} (i : Option (β.ι j)) (p : MvPolynomial V (R j)) (y) (s : (ι.ι j × β.ι j) × ExponentBox₅ n) (h : ∀ x v, ((p • c.A ι j i) x s.1).degreeOf v + s.2 v < N v) :
    (c.gen j (ι.ι j) N * (truncatedMulMatrix N n (p • c.A ι j i)).map (c.o j)) y s = c.h j * i.elim 1 (c.fr j) * c.y j p * c.gen j _ n y s := by
  have f : c.gen j (ι.ι j) N = rowS (ι.ι j) (σ := ι.ι j × β.ι j) (·.1) (fun x => c.fr j x.2) * (Vl.gen (R j) (ι.ι j × β.ι j) N).map (c.y j) := by
    ext y s; simp [Cov.gen, rowS, Matrix.mul_apply, Vl.gen, apply_ite (c.y j)]
  rw [f, show (truncatedMulMatrix N n (p • c.A ι j i)).map (c.o j) = ((truncatedMulMatrix N n (p • c.A ι j i)).map C).map (c.y j) from rfl, Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_apply]
  simp only [map_apply, fun x => generators_mul_mulCoeffMatrix (h x), mul_gen]
  by_cases u : y = s.1.1
  · rw [Cov.gen, rowS, if_pos u, mul_mul_mul_comm, c.a_eq, Finset.sum_mul]
    simp only [rowS, Fintype.sum_prod_type, u, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun x _ => by simp; ring
  · simp [Cov.gen, rowS, Fintype.sum_prod_type, u]
variable {c} {e : BoxSides b V}
theorem Good.lo (g : c.Good e) : ((ι.mul β).mul e.ix).Lil fun j => card (((ι.mul β).mul e.ix).ι j) - lg (vanishingOnSubmodule (S.M j) (c.HighIndexCondition ι e j)) :=
  ((share (d := c.dgA) fun ε z => (worst (Q := fun j i => ∀ a' a v, ((c.a j i a' a).degreeOf v : ℝ) ≤ ε * e.e j v) fun i => g.1 i ε z).mono fun j a v => by
    obtain ⟨x, -, q⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun x : Option (β.ι j) × β.ι j × β.ι j => (c.a j x.1 x.2.1 x.2.2).degreeOf v
    rw [dgA, q]; exact a _ _ _ _).mul (ι.mul β)).2.of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_le_card (S.mass j) _), by
    have := card_le_length_vanishingOnSubmodule (S.mass j) (B := c.HighIndexCondition ι e j) (f := fun x : (ι.ι j × β.ι j) × ExponentBox₅ fun v => e.e j v - c.dgA j v => (x.1, fun v => (x.2 v).castLE (Nat.sub_le _ _))) (fun x y h =>
        Prod.ext (Prod.ext_iff.1 h).1 (_root_.funext fun v => Fin.castLE_injective (Nat.sub_le _ _) (congrFun (Prod.ext_iff.1 h).2 v))) fun a z => z fun v => (a.2 v).2
    simp only [card_prod, card_pi, Fintype.card_fin, Nat.cast_mul] at this ⊢
    linarith⟩)
theorem Good.tile (g : c.Good e) (ψ : PolynomialModuleFamily R V ν) (w : Mat R ν μ) {τ : Mat R ((ι.mul β).mul ν) (((ι.mul β).mul e.ix).mul μ)} (h : τ = fun j => cyc _ _ (ψ j) (w j))
    (q : S.AsymptoticMatrixCondition τ) (u) : S.Into (RenamingMatrixPairSets.of fun j => Set.range fun i => truncatedMulMatrix (e.e j) (e.e j) (c.A ι j i)) u u ↔
      S.Into (RenamingMatrixPairSets.of fun j => Set.range fun i => atM (ψ j) (c.A ι j i)) (S.op τ (S.cp 1 u)) (S.op τ (S.cp 1 u)) :=
  into_tile q g.lo (fun j i y s n => h ▸ cyc_low _ _ _ _ _ fun x v => by have := c.degreeOf_entry_le j i x s.1.1 v; have := not_not.1 n v; omega) u
theorem Fam.near (hU : IndependentMultiplesContained) (D : ∀ j, Dom (c.o j)) {u} (f : c.Fam S (ι := ι) e u) (t) (K : ℕ) : ∃ w : S.SubobjectSequence ((ι.mul β).mul e.ix), cl _ w = u.step t ∧
    ∀ᶠ j in (b.U : Filter ℕ), (FamilyByValues.of (c.o j) (c.gen j _ _) (w j)).Rk ((val (u.step t) + 1 / ((K : ℝ) + 1)) * (1 + 1 / ((K : ℝ) + 1)) ^ card V * card (ι.ι j)) := by
  obtain ⟨g, m, f⟩ := f
  let r := BoxSides.cst b V (fun _ => K + 1) (K + 1 : ℕ) fun j => le_mul_of_one_le_right (Nat.cast_nonneg _) (b.ge j)
  let n := r.mul e
  have h : ∀ j v, n.e j v = r.e j v * e.e j v := fun _ _ => rfl
  obtain ⟨U, Z, p, p', st⟩ := comm ((g.tile (ν := n.ix) (μ := r.ix) (fun j => CyclicPolynomialModule _ _) (fun j => bw _ _ _ _)
    ((blockFamily_eq_functionMatrix h).trans (_root_.funext fun j => (cyclic_eq_functionMatrix (cyclic_monomial_mul_blockMatrix (h j))).symm)) (quasiInvertible_blockFamily h) u).1 f) (fun j =>
    { carrier := {γ | ∃ s, γ.1 = cM R _ n s j}
      one_mem' := ⟨0, ((congrArg (oneKronecker _) (map_one (CyclicPolynomialModule _ _))).trans one_kronecker_one).symm⟩
      mul_mem' := fun ⟨s, p⟩ ⟨s', p'⟩ => ⟨s + s', by rw [cM_add, Units.val_mul, p, p']⟩
      inv_mem' := fun ⟨s, p⟩ => ⟨fun j => sm (n.e j - 1) (s j), Units.inv_eq_of_mul_eq_one_left ((congrArg (_ * ·) p).trans (cM_inv s j))⟩ }) (fun γ => by
    choose s hs using fun j => (γ j).2
    convert m.cyc (moduleSystemLawsStatement_holds _ _ _ S) (module_systems_all_laws_hold _ _ _ S) h (K + 2) (fun j => Finsupp.equivFunOnFinite.symm fun v => s j j v % n.e j v) (fun j v =>
      (Nat.mod_lt _ (n.pos j v)).le) using 3 with j
    rw [hs, cM, cM, cyclicModule_monomial, cyclicModule_monomial]
    exact congrArg (fun f => oneKronecker _ (mx _ f)) (_root_.funext fun y => _root_.funext fun v => Fin.ext (Nat.add_mod_mod _ _ _).symm))
    (fun j i γ ⟨s, p⟩ => p ▸ atM_hom _ _ (fun q => by rw [← map_mul, ← map_mul, mul_comm]) _) t
  obtain ⟨y, hy⟩ := cl_surj (u.step t)
  have l : ∀ j, e.e j ≤ n.e j := fun j v => Nat.le_mul_of_pos_left _ (r.pos j v)
  let I : Mat R ((ι.mul β).mul n.ix) ((ι.mul β).mul e.ix) := fun j => mx _ fun x => (x.1, fun v => (x.2 v).castLE (l j v))
  have cd : ∀ j, (card (((ι.mul β).mul n.ix).ι j) : ℝ) = (K + 2) ^ card V * card (((ι.mul β).mul e.ix).ι j) := fun j => by
    simp [n, r, Finset.prod_mul_distrib]; ring
  refine ⟨fun j => (y j ⊓ (U j).comap (I j)) ⊓ vanishingOnSubmodule _ (c.HighIndexCondition ι e j), (UltrafilterModuleSystem.cl_top g.lo).trans
    ((le_antisymm (UltrafilterModuleSystem.cl_mono (.of_forall fun _ => inf_le_left)) (UltrafilterModuleSystem.cl_le_iff.2 ?_)).trans hy), ?_⟩
  · refine ((UltrafilterModuleSystem.cl_le_iff.1 ((UltrafilterModuleSystem.cl_op (quasiInvertible_blockFamily (ι := ι.mul β) h) (UltrafilterModuleSystem.class_copy_eq_step (ν := r.ix) hy)).trans p.symm).le).of_abs ((K + 2) ^ card V) (by positivity) (.of_forall fun j => by
      rw [cd]; exact le_of_eq (by ring))).of_le (.of_forall fun j => ⟨sub_nonneg.2 (sub_length_mono inf_le_left), ?_⟩)
    rw [inf_left_idem]
    refine rel_comap ?_
    rw [blockFamily_eq_functionMatrix h, show I j = mx _ (fun x => (x.1.1, tl (h j) x.1.2 x.2)) * mx _ fun x => (x, fun v => (⟨0, r.pos j v⟩ : Fin _)) from by
      rw [functionMatrix_mul₂]; exact congrArg (mx _) (_root_.funext fun x => Prod.ext rfl (_root_.funext fun v => Fin.ext (by simp [tl]))), ← Sub.map_map]
    exact Sub.map_mono _ (map_le_pi fun q => scal_le (if q = fun v => ⟨0, r.pos j v⟩ then 1 else 0) fun _ _ => by simp [mx, ite_and])
  have z := cl_val Z
  rw [p', val_op (quasiInvertible_blockFamily h), UltrafilterModuleSystem.value_step_copy] at z
  refine (z.eventually_lt_const (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := K)))).mono fun j a ν _ _ ψ => ?_
  obtain ⟨_, h₀, -, ind, -⟩ := g.2 j
  have q := hU (S.a j) (fun s : β.ι j × ExponentBox₅ fun v => (K + 1) * e.e j v => c.h j * c.fr j s.1 * c.y j (monomial (mon s.2) 1)) (c.gen j _ _) (c.gen j _ (n.e j))
    ((y j ⊓ (U j).comap (I j)) ⊓ vanishingOnSubmodule _ (c.HighIndexCondition ι e j)) (Z j) _ ψ (S.mass j) (D j) (fun x z => ?_) inf_le_right fun s => ?_
  · rw [div_lt_iff₀ (ExponentialSizeIndexSets.pos _ j), cd] at a
    haveI : Nonempty (ExponentBox₅ fun v => (K + 1) * e.e j v) := ⟨fun v => ⟨0, mul_pos K.succ_pos (e.pos j v)⟩⟩
    refine le_of_mul_le_mul_left (q.trans ((mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg _)).trans_eq ?_)) (Nat.cast_pos.2 card_pos)
    rw [show (K + 2 : ℝ) = (K + 1) * (1 + 1 / ((K : ℝ) + 1)) by field_simp; ring, mul_pow]
    simp [Finset.prod_mul_distrib]; ring
  · have := ind (fun i => ∑ s, monomial (mon s) (x (i, s))) ((mul_eq_zero.1 (Eq.trans (by
      simp only [Fintype.sum_prod_type, map_sum, Finset.sum_mul, Finset.mul_sum, RingHom.comp_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_one (x (i, s)), ← C_mul_monomial, map_mul, mul_one]; ring) z)).resolve_left h₀)
    ext ⟨i, s⟩
    simpa [coeff_sum, coeff_monomial, mon_inj] using congrArg (·.coeff (mon s)) (congrFun this i)
  have dg : ∀ x (a : (ι.ι j × β.ι j) × ExponentBox₅ (e.e j)), ¬c.HighIndexCondition ι e j a → ∀ v, (((monomial (mon s.2) 1 : MvPolynomial V (R j)) • c.A ι j (some s.1)) x a.1).degreeOf v + a.2 v < n.e j v :=
    fun x a z v => by
      have := degreeOf_mul_le v (monomial (mon s.2) 1) (c.A ι j (some s.1) x a.1)
      have : (monomial (mon s.2) (1 : R j)).degreeOf v ≤ s.2 v := degreeOf_le_iff.2 fun t h => by rw [Finset.mem_singleton.1 (support_monomial_subset h)]; rfl
      have := c.degreeOf_entry_le j (some s.1) x a.1 v; have := not_not.1 z v; have : (s.2 v : ℕ) < (K + 1) * e.e j v := (s.2 v).2
      rw [Matrix.smul_apply, smul_eq_mul, show n.e j v = (K + 1) * e.e j v + e.e j v from Nat.succ_mul _ _]; omega
  refine ⟨_, (map_le_map_of_le_vanishingOnSubmodule₂ (t' := cM R (ι.mul β) n (fun _ => mon s.2) j * atM (CyclicPolynomialModule _ (n.e j)) (c.A ι j (some s.1)) * I j) inf_le_right fun x a z => ?_).trans ?_,
    fun i a z => c.gen_A (some s.1) _ i a fun x => dg x a z⟩
  · rw [mul_functionMatrix, cM, oneKronecker, ← atM_diag, ← atM_mul, ← smul_eq_diagonal_mul]
    exact (mulMatrix_eq_coeff_of_degreeOf_lt _ x.2 (fun v => (a.2 v).castLE (l j v)) (dg x.1 a z)).symm
  · rw [← Sub.map_map]
    exact (Sub.map_mono _ (Sub.map_le_iff.2 (inf_le_left.trans inf_le_right))).trans
      (st j _ ⟨_, _, mul_eq_one_comm.1 (cM_inv (fun _ => mon s.2) j), cM_inv (fun _ => mon s.2) j⟩ ⟨fun _ => mon s.2, rfl⟩)
end Cov
theorem nearModules_of_domination (hU : IndependentMultiplesContained) (hD : CoverFamilyValuesStatement) : SmallSpreadSmallDefect := fun {b R G _ _ _ V _ _ β} c S _ ι e u f t => by
  choose w p k using f.near @hU (fun j => let ⟨_, _, a, a', a''⟩ := f.1.2 j; hD _ _ _ _ _ _ a a' a'') t
  obtain ⟨ρ, o, d⟩ := (slow_top.and (slow_diag fun K => (k K).and ((ExponentialSizeIndexSets.Lil.iff.1 (UltrafilterModuleSystem.cl_le_iff.1 ((p K).trans (p 0).symm).le) _ (Nat.one_div_pos_of_nat (n := K))).and
    (ExponentialSizeIndexSets.Lil.iff.1 (UltrafilterModuleSystem.cl_le_iff.1 ((p 0).trans (p K).symm).le) _ (Nat.one_div_pos_of_nat (n := K)))))).exists
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp o
  have li : ∀ f : ℕ → ℝ, (∀ᶠ j in (b.U : Filter ℕ), |f j| ≤ 1 / ((ρ j : ℝ) + 1) * card (((ι.mul β).mul e.ix).ι j)) → ((ι.mul β).mul e.ix).Lil f := fun f h =>
    ExponentialSizeIndexSets.Lil.iff.2 fun ε q => (h.and (z.eventually_lt_const q)).mono fun j a => a.1.trans (mul_le_mul_of_nonneg_right a.2.le (Nat.cast_nonneg _))
  refine ⟨fun j => .of _ (c.gen j _ _) (w (ρ j) j), fun j => w (ρ j) j, _, (le_antisymm (UltrafilterModuleSystem.cl_le_iff.2 (li _ (d.mono fun j d => (d _ le_rfl).2.1)))
    (UltrafilterModuleSystem.cl_le_iff.2 (li _ (d.mono fun j d => (d _ le_rfl).2.2)))).trans (p 0), ?_, d.mono fun j d => ⟨fun _ _ _ _ => le_rfl, (d _ le_rfl).1⟩⟩
  simpa using (z.const_add (val (u.step t))).mul ((z.const_add 1).pow (card V))
theorem nearModules_statement_holds : FamiliesDeterminedByFullModule := fun {b R G _ _ _ V _ _ β} c S _ ι e u g m => ⟨fun ν μ Ψ w z q a h => ⟨g, m, by
  subst a
  refine (into_tile (φ := fun j i => oneKronecker _ (Ψ.ψ j (c.h j * i.elim 1 (c.fr j)))) q g.lo (fun j i y s n => ?_) u).2 (h.sp (.of_forall fun j p ⟨l, i, k⟩ =>
    Submodule.subset_span ⟨l, _, fun f => by rw [← map_mul, ← map_mul, mul_comm], k.symm⟩))
  have a : Ψ.cyc ι e w j = atS (Ψ.at j) (c.gen j (ι.ι j) (e.e j)) * oneKronecker ((ι.ι j × β.ι j) × ExponentBox₅ (e.e j)) (w j) := by
    ext y s; rw [evalOnModule_mul_kronecker_apply]; by_cases u : y.1 = s.1.1.1 <;> simp [Cov.CoverModuleFamily.cyc, Cov.gen, rowS, u]
  have k := c.gen_A (N := e.e j) i 1 y.1 s.1 fun x v => by have := c.degreeOf_entry_le j i x s.1.1 v; have := not_not.1 n v; rw [one_smul]; omega
  rw [one_smul, map_one, mul_one] at k
  rw [a, ← Matrix.mul_assoc, ← evalOnModule_diagonal_eq_kronecker (ψ := Ψ.at j), ← evalOnModule_mul, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_one (truncatedMulMatrix _ _ _),
    ← Matrix.one_mul (w j), mul_kronecker_mul, ← Matrix.mul_assoc, ← evalOnModule_map_const_eq_kronecker_one (ψ := Ψ.at j), ← evalOnModule_mul, Matrix.one_mul, evalOnModule_mul_kronecker_apply, evalOnModule_mul_kronecker_apply, k, diagonal_mul]⟩,
  fun e' r q h => ⟨g, m, (g.tile (ν := e'.ix) (μ := r.ix) _ _ blockMatrix_eq_cyclic q u).2 h.2.2⟩⟩

end TranscendenceDegreeOne.E
