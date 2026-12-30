import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.TwoModules

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {V : Type} [Fintype V] [DecidableEq V] {ι κ β ν ν' μ : ExponentialSizeIndexSets b}
  {c : Cov R V β} {S : UltrafilterModuleSystem b R G} {e e' r : BoxSides b V} {Ψ : c.CoverModuleFamily ν} {Ψ' : c.CoverModuleFamily ν'} {a a' : S.N ((ι.mul β).mul e.ix)} {F F' : c.FamiliesOverIndex S ι} {s s' : S.N (ι.mul ν)}
  {u u' : S.X ((ι.mul β).mul e.ix)} {z z' : S.X (ι.mul ν)} {t : ℝ}
namespace Cov
theorem val_of (N : c.Nice) (g : c.Good e) (m : S.Mod e u) (k : ∀ t, TwoModulesRelated Ψ (u.step t) (z.step t)) : Val Ψ u z :=
  ⟨CoverFamilyCondition.fam N Ψ (fun t => (k t).2.imp fun _ h => h.1) g m, k⟩
theorem Gd.of {a' : S.N ((ι.mul β).mul e'.ix)} (g : c.Gd e a F) (g' : c.Gd e' a' fun j => (F j).two (F' j)) (h : val a' = val a) :
    c.Gd e a fun j => (F j).two (F' j) := let ⟨w, _, p, _, k⟩ := g; let ⟨_, f, _, l, k'⟩ := g'
  ⟨w, f, p, h ▸ l, (k.and k').mono fun _ k => ⟨fun _ _ _ ψ => (k.1.1 _ ψ).trans le_sup_left, k.2.2⟩⟩
theorem TwoModulesRelated.related_step_rename (h : TwoModulesRelated Ψ (u.step t) (z.step t)) (γ) : TwoModulesRelated Ψ ((S.ren γ u).step t) ((S.ren γ z).step t) :=
  let ⟨v, F, ⟨_, φ, a, l, k⟩, p⟩ := h
  ⟨(LengthPreservingMonotoneMap.hv _ _).trans (v.trans (LengthPreservingMonotoneMap.hv _ _).symm), fun j => (F j).rn (S.a j) (γ j), ⟨_, φ, cl_rn γ a, l.mono_right (congrArg 𝓝 (LengthPreservingMonotoneMap.hv _ _)).ge, k.mono fun j k =>
    ⟨fun _ _ _ ψ => le_trans (by rw [Hom.app_map, Hom.app_pi]) (Hom.mono _ (k.1 _ ψ)), fun _ _ _ _ => ((S.a j).lg _ _ _).trans_le (k.2 _ _)⟩⟩, cl_rn γ p⟩
theorem triangular_const (x : S.X ι) : TwoModulesRelated (e := e) Ψ ((S.cp 1 (S.cp 1 x)).step t) ((S.cp 1 x).step t) := let ⟨y, h⟩ := cl_surj (x.step t)
  ⟨by simp only [UltrafilterModuleSystem.value_step_copy], fun j => .cst _ (y j), ⟨_, _, class_copy_eq_step (class_copy_eq_step h), by rw [UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy, ← h]; exact cl_val y, .of_forall fun j =>
    ⟨fun _ _ _ ψ => pi_map_pi fun q' q => pi_map_le fun m => pi_map_le fun i => scal_le (ψ.1 (c.fr j i * c.y j (monomial (mon m) 1)) q' q) fun _ _ => by
      simp only [of_apply, atS, gen, rowS]; split_ifs <;> simp,
    fun _ _ _ _ => length_copies_eq_card_mul.trans_le (by rw [div_mul_cancel₀ _ (ι.pos j).ne', mul_comm])⟩⟩, class_copy_eq_step h⟩
theorem cyc_eq (w : Mat R ν μ) (j) : Ψ.cyc ι e w j = atS (Ψ.at j) (c.gen j _ _) * oneKronecker _ (w j) := by
  ext y x; rw [evalOnModule_mul_kronecker_apply]; simp only [CoverModuleFamily.cyc, gen, rowS]; split_ifs <;> simp
theorem cyc_le {w : Mat R ν μ} (q : S.AsymptoticMatrixCondition (Ψ.cyc ι e w)) {y} (p : cl _ y = u.step t) (h : ∀ᶠ j in (b.U : Filter ℕ), ValueSubmodule (c.gen j _ _) (y j) (Ψ.at j) ≤ (F j).Φ (Ψ.at j)) :
    (S.op (Ψ.cyc ι e w) (S.cp 1 u)).step t ≤ vc Ψ F := (cl_op q (class_copy_eq_step p)).ge.trans (UltrafilterModuleSystem.cl_mono (h.mono fun j h => by rw [cyc_eq]; exact (map_copies_le_valueSubmodule _).trans h))
theorem Gd.full {w : Mat R ν μ} (q : S.AsymptoticMatrixCondition (Ψ.cyc ι e w)) (g : c.Gd e (u.step t) F) : TwoModulesRelated Ψ (u.step t) ((S.op (Ψ.cyc ι e w) (S.cp 1 u)).step t) :=
  let ⟨_, _, p, _, k⟩ := id g; g.fl (cyc_le q p (k.mono fun _ k => k.1 _ _)) ((val_op q).trans (UltrafilterModuleSystem.value_step_copy _)).ge
theorem Val.hom (N : c.Nice) (h : Val Ψ u z) {y} (h' : Val Ψ' u y) : S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν') fun j =>
    {t | ∃ s, Ψ.Hom Ψ' j s ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ s}) z y := into_iff.2 fun t => by
  obtain ⟨F, -, p, p'⟩ := (h.fl t).both N (h'.fl t)
  refine ⟨_, _, p.ge, p'.le, .of_forall ?_⟩
  rintro j ⟨_, _⟩ ⟨rfl, s, i, rfl⟩
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (S.a j).one]
  exact (F j).hom _ _ _ i
theorem Val.into (h : Val Ψ u z) : S.Into (Ψ.ev ι e) u z := into_iff.2 fun t => by
  obtain ⟨-, F, ⟨w, _, a, -, k⟩, p⟩ := h.2 t
  refine ⟨_, _, a.ge, p.le, k.mono ?_⟩
  rintro j k ⟨_, _⟩ ⟨rfl, s, rfl⟩
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (S.a j).one]
  refine le_trans (congrArg (Sub.map · _) ?_).le ((le_pi_map (S := fun _ => w j) _ ()).trans ((map_copies_le_valueSubmodule (replicateCol Unit s)).trans (k.1 _ (Ψ.at j))))
  ext y x; rw [of_apply, evalOnModule_mul_kronecker_apply]; simp only [gen, rowS]; split_ifs
  · rfl
  · simp
theorem card_mul_length_value_le_length_mulCoeff (N : c.Nice) {j} {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {e d : V → ℕ} (ψ : FiniteRankModule (c.o j) ν)
    {θ : Matrix (κ × β.ι j) (ι × β.ι j) (MvPolynomial V (R j))} {T : Matrix κ ι (c.S j)}
    (h : ∀ k i x, T k i * c.fr j x = ∑ x', c.y j (θ (k, x') (i, x)) * c.fr j x') (g : ∀ i s v, (θ i s).degreeOf v ≤ d v) :
    card (β.ι j × ExponentBox₅ fun v => e v - d v) * lg (ValueSubmodule T (⊤ : (S.M j).Sub ι) ψ) ≤ card ν * lg ((⊤ : (S.M j).Sub _).map (truncatedMulMatrix e e θ) : (S.M j).Sub _) := by
  refine independentMultiplesContained_holds (S.a j) _ T (c.gen j κ e) ⊤ _ (fun _ => False) ψ (S.mass j) (N j).1 (ind (N j).2 fun v => e v - d v) (fun _ _ => mem_vanishingOnSubmodule.2 fun _ => False.elim) fun s => ?_
  let f : ι → (ι × β.ι j) × ExponentBox₅ e := fun i => ((i, s.1), fun v => (s.2 v).castLE (Nat.sub_le _ _))
  refine ⟨truncatedMulMatrix e e θ * mx (R j) f, (Sub.map_map _ _ _).ge.trans (Sub.map_mono _ le_top), fun k i _ => ?_⟩
  have A : ∀ x', (Vl.gen (R j) (κ × β.ι j) e * (truncatedMulMatrix e e θ * mx (R j) f).map C : Matrix _ ι (MvPolynomial V (R j))) x' i =
    θ x' (i, s.1) * monomial (mon s.2) 1 := fun x' => gen_mul (fun _ => mul_functionMatrix _ _ _ _) fun _ => lt_of_coeff fun v => by
      have := g x' (i, s.1) v; have : (s.2 v : ℕ) < e v - d v := (s.2 v).2; rw [mon_apply]; omega
  rw [gen_eq, Matrix.mul_assoc, RingHom.coe_comp, ← Matrix.map_map, ← Matrix.map_mul, Matrix.mul_apply, mul_right_comm, mul_comm _ (T k i), h]
  simp only [Matrix.map_apply, A, map_mul, Fr, rowS, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_mul]
  rw [Finset.sum_eq_single k (fun x _ n => by simp [n.symm]) (by simp)]
  exact Finset.sum_congr rfl fun _ _ => by rw [if_pos rfl]; ring
section
variable {T : Mat c.S κ ι} {θ : PM R V (κ.mul β) (ι.mul β)} {σ : Mat R (κ.mul ν) (ι.mul ν)} (d : e.HasLittleODegrees θ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ k i,
  (∀ x, T j k i * c.fr j x = ∑ x', c.y j (θ j (k, x') (i, x)) * c.fr j x') ∧ ∀ q q', σ j (k, q) (i, q') = Ψ.ψ j (T j k i) q q') (q : S.AsymptoticMatrixCondition σ)
variable (e θ) in
abbrev mc : Mat R ((κ.mul β).mul e.ix) ((ι.mul β).mul e.ix) := fun j => truncatedMulMatrix _ _ (θ j)
include d h q
theorem quasiInvertible_mulCoeff_of_nice (N : c.Nice) : S.AsymptoticMatrixCondition (mc e θ) := by
  have a : ι.Lil fun j => card (ι.ι j) - S.rk (σ j) / card (ν.ι j) := negligible_of_negligible_mul_card (ν := ν) ((UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.1 q).2.congr fun j => by
    have := (ν.pos j).ne'; simp only [card_prod, Nat.cast_mul]; field_simp)
  refine UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨((sim_of_mul q.sim).mul (.refl _)).mul (.refl _), (((a.mul β).1.mul e.ix).1.add ((share (eventually_maxDegree_le_of_small d)).mul (ι.mul β)).2).of_le (h.mono fun j l =>
    ⟨sub_nonneg.2 (S.rk_le _).1, ?_⟩)⟩
  have v := card_mul_length_value_le_length_mulCoeff (S := S) (e := e.e j) N (Ψ.at j) (fun k i => (l k i).1) (degreeOf_le_maxDegree (θ := θ) j)
  rw [ValueSubmodule, cpS, Sub.pi_top, ← S.rk_eq, ← S.rk_eq, show atS (Ψ.at j) (T j) = σ j from Matrix.ext fun y x => ((l _ _).2 _ _).symm] at v
  replace v := (div_le_iff₀' (ν.pos j)).2 v
  have u : S.rk (σ j) / card (ν.ι j) ≤ card (ι.ι j) := (div_le_iff₀ (ν.pos j)).2 ((S.rk_le _).1.trans_eq (by simp))
  have w : ((∏ v, (e.e j v - degreeBoundInVariable θ j v) : ℕ) : ℝ) ≤ card (ExponentBox₅ (e.e j)) := by
    simp only [card_pi, Fintype.card_fin]; exact_mod_cast Finset.prod_le_prod' fun v _ => Nat.sub_le _ _
  rw [mul_div_assoc, card_prod, card_pi, Nat.cast_mul] at v
  simp only [Fintype.card_fin] at v
  rw [card_prod, card_prod, Nat.cast_mul, Nat.cast_mul]
  nlinarith [mul_nonneg (β.pos j).le (mul_nonneg (sub_nonneg.2 u) (sub_nonneg.2 w))]
theorem Gd.op (Q : S.AsymptoticMatrixCondition (mc e θ)) (g : c.Gd e (u.step t) F) : c.Gd e ((S.op (mc e θ) u).step t) fun j => (F j).map (T j) := by
  obtain ⟨w, φ, a, l, k⟩ := g
  refine ⟨_, fun j => φ j * (1 - (card (κ.ι j) - card (ι.ι j)) / card (κ.ι j)), cl_op Q ((UltrafilterModuleSystem.cl_top (negligible_colength_vanishing_off_shrunk_box d)).trans a), ?_, (k.and h).mono fun j ⟨k, h⟩ =>
    ⟨fun _ _ _ ψ => (valueSubmodule_map_mulCoeff (fun k i => (h k i).1) (degreeOf_le_maxDegree (θ := θ) j) inf_le_right).trans_le (Sub.map_mono _ ((valueSubmodule_mono inf_le_left).trans (k.1 _ _))),
      fun _ _ _ _ => (length_map_le₆ _ _).trans ((k.2 _ _).trans_eq ?_)⟩⟩
  · simpa [val_op Q] using l.mul (Tendsto.const_sub 1 (sim_of_mul q.sim).symm)
  · have := (κ.pos j).ne'; field_simp; ring
theorem TwoModulesRelated.op (Q : S.AsymptoticMatrixCondition (mc e θ)) (f : TwoModulesRelated Ψ (u.step t) (z.step t)) : TwoModulesRelated Ψ ((S.op (mc e θ) u).step t) ((S.op σ z).step t) := let ⟨v, _, g, p⟩ := f
  (g.op d h q Q).fl ((cl_op q p).ge.trans (UltrafilterModuleSystem.cl_mono (h.mono fun _ l => (congrArg (Sub.map · _) (Matrix.ext fun _ _ => (l _ _).2 _ _)).le)))
    (by rw [val_op Q, val_op q, v])
theorem CoverFamilyCondition.of_op (N : c.Nice) (Q : S.AsymptoticMatrixCondition (mc e θ)) (g : c.CoverFamilyCondition e (S.op (mc e θ) u)) : c.CoverFamilyCondition e u := fun t => by
  obtain ⟨F, w, φ, p, l, k⟩ := g t
  obtain ⟨y, hy⟩ := cl_surj (u.step t)
  have o : cl ((ι.mul β).mul e.ix) (fun _ => ⊤) = (0 : S.X _).step 0 :=
    ((congrArg _ (_root_.funext fun _ => S.e.symm.map_top)).trans (S.U _).cls_top).trans (Fil.const_step_of_le le_rfl).symm
  have o' := cl_op Q ((UltrafilterModuleSystem.cl_top (negligible_colength_vanishing_off_shrunk_box d)).trans o)
  have v := (cl_val _).mono_right (congrArg 𝓝 ((congrArg val o').trans ((val_op Q).trans ((congrArg val (Fil.const_step_of_le le_rfl)).trans S.mass_N)))).le
  refine ⟨fun j => .of _ (c.gen j _ _) _, _, _, cl_comap Q ((UltrafilterModuleSystem.cl_top (negligible_colength_vanishing_off_shrunk_box d)).trans hy) p.ge,
    (((l.sub v).mul (Tendsto.const_sub 1 (sim_of_mul q.sim))).add_const 1).mono_right (congrArg 𝓝 (by rw [val_op Q]; ring)).le,
    (k.and h).mono fun j ⟨k, h⟩ => ⟨fun _ _ _ _ => le_rfl, ?_⟩⟩
  convert N.rk (κ := κ) (e := e) (r := φ j * card (κ.ι j) + card (ι.ι j)) fun ν _ _ ψ => (add_le_add (length_le_length_map_add_colength (S.mass j) (atS ψ (T j)) _)
    (sub_length_mono ((valueSubmodule_map_mulCoeff (w := ⊤ ⊓ _) (fun k i => (h k i).1) (degreeOf_le_maxDegree (θ := θ) j) inf_le_right).trans_le (Sub.map_mono _ le_top)))).trans ?_ using 1
  · have := (ι.pos j).ne'; field_simp; ring
  · have := (sub_length_mono ((valueSubmodule_map_mulCoeff (w := (y j ⊓ _) ⊓ (w j).comap (mc e θ j)) (fun k i => (h k i).1) (degreeOf_le_maxDegree (θ := θ) j) (inf_le_left.trans inf_le_right)).ge.trans
      ((valueSubmodule_mono (Sub.map_le_iff.2 inf_le_right)).trans (k.1 _ ψ)))).trans (k.2 _ ψ)
    rw [card_prod, Nat.cast_mul, add_assoc, sub_add_cancel, add_mul]
    exact add_le_add this le_rfl
end
theorem Gd.up (g : c.Gd e (u.step t) F) (q : S.AsymptoticMatrixCondition (bM R (ι.mul β) e' e r)) : c.Gd e' ((S.op (bM R (ι.mul β) e' e r) (S.cp 1 u)).step t) F := by
  obtain ⟨w, φ, a, l, k⟩ := g
  have A : ∀ j y s, bM R (ι.mul β) e' e r j y s = (Matrix.of (fun i s => if i = s.1.1 then monomial (sm (e.e j) (mon s.2) + mon s.1.2) (1 : R j) else 0) y.1 s).coeff (mon y.2) :=
    fun j y s => by by_cases z : y.1 = s.1.1 <;> simp [blockMatrix_apply_ite, z, coeff_monomial, eq_comm]
  refine ⟨_, φ, cl_op q ((UltrafilterModuleSystem.cl_top (negligible_colength_of_zero_columns q fun j => coeffMatrix_eq_zero_of_not_in_box (A j) fun _ _ => rfl)).trans (class_copy_eq_step a)), by rwa [val_op q, UltrafilterModuleSystem.value_step_copy],
    k.mono fun j k => ⟨fun _ _ _ ψ => valueSubmodule_gen.trans_le ((Sub.map_mono _ ((value_monomial_layer (A j) (fun _ _ => rfl) inf_le_right).trans_le ((val_mono inf_le_left).trans
      (Vl.value_copy_le_of_mul (fun m => monomial (sm (e.e j) (mon m)) 1) fun i s => ?_)))).trans (valueSubmodule_gen.ge.trans (k.1 _ ψ))), k.2⟩⟩
  by_cases z : i = s.1.1 <;> simp [Vl.gen, z, add_comm]
variable (R ι β e μ) in
abbrev pM : Mat R (((ι.mul μ).mul β).mul e.ix) (((ι.mul β).mul e.ix).mul μ) := fun _ => mx _ fun a => (((a.1.1.1, a.2), a.1.1.2), a.1.2)
theorem quasiInvertible_permMatrix : S.AsymptoticMatrixCondition (pM R ι β μ e) := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ((ι.mul β).mul e.ix).mul μ) (κ := ((ι.mul μ).mul β).mul e.ix) fun _ =>
  ⟨fun a => (((a.1.1.1, a.2), a.1.1.2), a.1.2), fun a => (((a.1.1.1, a.1.2), a.2), a.1.1.2), fun _ => rfl, fun _ => rfl⟩
section
variable {j : ℕ} {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {e : V → ℕ} (F : FamilyByValues ι (S.M j) (c.o j)) (ρ : μ → G j)
def cpF : FamilyByValues (ι × μ) (S.M j) (c.o j) := .sup fun m => (F.rn (S.a j) (ρ m)).map ((mx _ fun i => (i, m)).map (c.o j))
theorem copyFamily_has {w : (S.M j).Sub ((ι × β.ι j) × ExponentBox₅ e)} (k : F.Has (c.gen j ι e) w) : (cpF F ρ).Has (c.gen j (ι × μ) e)
    ((Sub.pi fun q => rnR (S.a j) (ρ q) w).map (mx (R j) fun a : ((ι × β.ι j) × ExponentBox₅ e) × μ => (((a.1.1.1, a.2), a.1.1.2), a.1.2))) := fun _ _ _ ψ => by
  refine pi_map_le fun q => (Sub.map_map _ _ _).trans_le (pi_map_le fun m => le_iSup_of_le m (le_trans ?_ (Sub.map_mono _ (Hom.mono _ (k _ ψ)))))
  rw [Hom.app_map, Hom.app_pi, Sub.map_map, ← evalOnModule_mul]
  refine le_trans (le_of_eq ?_) (le_pi_map (S := fun _ => rnR (S.a j) (ρ m) w) _ q)
  refine congrArg (Sub.map · (rnR (S.a j) (ρ m) w)) (Matrix.ext fun y x => ?_)
  rw [of_apply, mul_functionMatrix]
  refine congrArg (fun f => ψ.1 f y.2 q) ?_
  obtain ⟨⟨i, m'⟩, y⟩ := y
  by_cases h : m' = m <;> simp [Matrix.mul_apply, gen, rowS, mx, h]
theorem copyFamily_rank {r : ℝ} (k : F.Rk (r * card ι)) : (cpF F ρ).Rk (r * card (ι × μ)) := fun _ _ _ ψ => (length_iSup_le_sum _).trans
  ((Finset.sum_le_sum fun m _ => (length_map_le₆ _ _).trans (((S.a j).lg _ _ _).trans_le (k _ ψ))).trans_eq (by simp; ring))
theorem map_pi_le_copyFamily {ν : Type} [Fintype ν] [DecidableEq ν] (ψ : FiniteRankModule (c.o j) ν) : (Sub.pi fun q => rnR (S.a j) (ρ q) (F.Φ ψ)).map
    (mx (R j) fun a : (ι × ν) × μ => ((a.1.1, a.2), a.1.2)) ≤ (cpF F ρ).Φ ψ := pi_map_swap_le_iSup.trans (iSup_mono fun m => by rw [← evalOnModule_map_const_eq_kronecker_one (ψ := ψ)]; rfl)
end
theorem TwoModulesRelated.cp (f : TwoModulesRelated Ψ (u.step t) (z.step t)) (ρ : Rg G μ) : TwoModulesRelated Ψ ((S.op (pM R ι β μ e) (S.cp ρ u)).step t) ((S.op (swM R ι ν μ) (S.cp ρ z)).step t) := by
  obtain ⟨v, F, ⟨w, φ, a, l, k⟩, p⟩ := f
  have g : c.Gd (ι := ι.mul μ) e ((S.op (pM R ι β μ e) (S.cp ρ u)).step t) fun j => cpF (F j) (ρ j) := ⟨_, φ, cl_op quasiInvertible_permMatrix (class_pi_translate_eq_step_copies ρ a),
    by rwa [val_op quasiInvertible_permMatrix, UltrafilterModuleSystem.value_step_copy], k.mono fun j k => ⟨copyFamily_has _ _ k.1, copyFamily_rank _ _ k.2⟩⟩
  exact g.fl ((cl_op quasiIso_swap₂ (class_pi_translate_eq_step_copies ρ p)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun j => map_pi_le_copyFamily _ _ _))) (by rw [val_op quasiInvertible_permMatrix, val_op quasiIso_swap₂, UltrafilterModuleSystem.value_step_copy, UltrafilterModuleSystem.value_step_copy, v])
theorem TwoModulesRelated.dup {Ψ' : c.CoverModuleFamily (ν.mul μ)} (h : ∀ j f, Ψ'.ψ j f = Ψ.ψ j f ⊗ₖ 1) (f : TwoModulesRelated Ψ (u.step t) (z.step t)) : TwoModulesRelated Ψ' (u.step t)
    ((S.op (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) (fun _ => mx _ fun a => (a.1.1, a.1.2, a.2)) (S.cp 1 z)).step t) := by
  have q : S.AsymptoticMatrixCondition (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) fun _ => mx _ fun a => (a.1.1, a.1.2, a.2) :=
    UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) fun _ => Equiv.prodAssoc _ _ _
  obtain ⟨v, F, g, p⟩ := f
  refine g.fl ((cl_op q (class_copy_eq_step p)).ge.trans (UltrafilterModuleSystem.cl_mono (.of_forall fun j => (F j).dup Prod.mk fun m f => ?_))) (by rw [val_op q, UltrafilterModuleSystem.value_step_copy, v])
  ext ⟨y, m'⟩ x; rw [mul_functionMatrix]; by_cases u : m' = m <;> simp [Matrix.mul_apply, mx, h, u]
theorem Val.tri (N : c.Nice) {Ψ₀ : c.CoverModuleFamily ν} {d : ∀ j, ν.ι j → ℕ} (h : ∀ j f, Tri (d j) (d j) (Ψ.ψ j f) (Ψ₀.ψ j f)) (f : Val Ψ₀ u z') :
    ∃ z, Val Ψ u z ∧ S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 z = z' := by
  obtain ⟨z, k⟩ := val_ex (Ψ := Ψ) N f.1 fun q => let ⟨v, F, g, p⟩ := f.2 q; ⟨F, g, v.ge.trans ((congrArg val p).ge.trans <|
    le_of_tendsto_of_tendsto' (cl_val _) (cl_val _) fun j => div_le_div_of_nonneg_right
      ((sub_length_mono ((F j).le_gr (S.a j) (h j))).trans_eq (length_graded_over_ring fun _ _ _ => rfl)) (Nat.cast_nonneg _))⟩
  refine ⟨z, k, fil_rat fun t => ?_⟩
  obtain ⟨F, -, p, p₀⟩ := (k.fl t).both N (f.fl t)
  exact (ValLat.eq_of_le_of_val_le (p₀.ge.trans ((UltrafilterModuleSystem.cl_mono (.of_forall fun j => (F j).le_gr (S.a j) (h j))).trans_eq (cl_gr (fun _ _ _ _ => rfl) p)))
    ((LengthPreservingMonotoneMap.hv _ _).trans ((k.2 t).1.trans (f.2 t).1.symm)).le).symm
end Cov

end TranscendenceDegreeOne.E
