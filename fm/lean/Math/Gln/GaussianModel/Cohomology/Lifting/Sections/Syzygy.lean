import Gln.GaussianModel.Cohomology.Lifting.Sections.FreeCovers
import Gln.GaussianModel.Cohomology.Lifting.Sections.LinearAlgebra

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety TensorProduct Function CategoryTheory
open scoped Matrix

variable {k : Type} [Field k] {X : Variety k} {r c : ℕ} {m : ℕ → ℕ} {V : X.System (Fin (r + 1))}

variable (V c m) in
structure Thick where
  ample : X.Ample V.deg
  t : X.A
  mem : t ∈ X.deg 0
  nil : IsNilpotent t
  regular : X.O.Regular V.deg (c • V.deg)
  regular_ann : (Mod.ker (X.O.mul ⟨0, t, mem⟩)).Regular V.deg (c • V.deg)
  le (n : ℕ) : Module.finrank k ((Mod.ker (X.O.mul ⟨0, t, mem⟩)).deg (n • V.deg)) ≤ m n

namespace Thick

variable (T : Thick c m V) {R S N ι κ : Type} [Ring R] [Algebra k R] [Ring S] [Algebra k S] [Ring N] [Algebra k N] [Fintype ι] [Fintype κ] {a b g δ : X.G}

abbrev form : X.Form := ⟨0, T.t, T.mem⟩

abbrev ann : X.Mod := Mod.ker (X.O.mul T.form)

variable (R ι a) in
theorem exists_kernel : ∃ u : sums R ι T.ann a ⟶ frees X R ι a, Injective u.hom ∧ Exact u.hom (T.t • ·) := by
  let i := (X.O.mul T.form).hom.ker.subtype.restrictScalars k
  refine ⟨Rep.piLift fun j => Rep.piProj _ j ≫ Rep.twistMap (Mod.timesMap (X.O.incl _) .id) a,
    (Module.Flat.rTensor_preserves_injective_linearMap (M := R) i Subtype.val_injective).comp_left, exact_compLeft (f := i.rTensor R) (f' := (T.t • ·)) ?_⟩
  convert Module.Flat.rTensor_exact R (f := i) (g := LinearMap.mulLeft k T.t) (Mod.exact_incl (X.O.mul T.form)) using 1
  exact funext fun z => z.inductionOn (fun _ _ => rfl) (by simp +contextual)

variable [X.Projective] [Norm S] [Neumann S] (P : Pairing k S R N)

theorem exists_rows (K : Submodule S ((frees X S κ a).Part g)) [Module.Finite S K] (stable : ∀ z ∈ K, Rep.mulPart _ T.form g g (add_zero g) z ∈ K) {n l : ℕ}
    (e : g + a = n • V.deg) (le : Fintype.card κ * m n ≤ l) : ∃ d : Fin l → (frees X S κ a).Part g, (∀ i, d i ∈ K) ∧
      ∀ (E : X.Rep R) (b : X.G), ∀ z ∈ K, ∀ y ∈ E.deg b, row P E a z.1 y ∈ (act P E b a (.of fun i => (d i).1)).range := by
  let τ : Module.End S _ := (frees X S κ a).mulPart T.form g g (add_zero g)
  have pow (j : ℕ) (z) : ((τ ^ j) z).1 = T.t ^ j • z.1 := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', mul_smul, ← ih]; rfl
  obtain ⟨u, -, x⟩ := T.exists_kernel S κ a
  have small : rdim S τ.ker ≤ l := by
    grw [realModuleDim_mono (B := (u.part g).range) (A := τ.ker) fun z h => Rep.mem_range_part.2 ((x _).1 (congrArg Rep.Part.val h)), ← linearMapRealRank, linearMapRealRank_le_src, realDim_sums_part, e, T.le, ← le, Nat.cast_mul]
  obtain ⟨d, mem, h⟩ := exists_generators τ (T.nil.imp fun j z => LinearMap.ext fun y => Rep.Part.ext (by rw [pow, z]; exact zero_smul ..)) K stable (n := l)
    (by linarith [realModuleDim_inf_ker_add_map τ K, realModuleDim_mono (inf_le_right : K ⊓ τ.ker ≤ _)])
  refine ⟨d, mem, fun E b => h ⟨⟨⟨{z | ∀ y ∈ E.deg b, row P E a z.1 y ∈ (act P E b a (.of fun i => (d i).1)).range}, fun p q y o => ?_⟩, fun y _ => ?_⟩, fun s z p y o => ?_⟩
    (fun i y o => ⟨_, act_single i o⟩) fun z p y o => ?_⟩
  · convert add_mem (p y o) (q y o) using 1; exact funext fun _ => LinearMap.map_add₂ ..
  · convert zero_mem (LinearMap.range _) using 1; exact funext fun _ => LinearMap.map_zero₂ ..
  · convert Submodule.smul_mem _ (P.left s) (p y o) using 1; rw [Rep.Part.val_smul, act_frees]; exact funext fun _ => mul_coeff ..
  · convert p _ (E.smul_mem' T.mem o (zero_add b)) using 1; exact funext fun _ => smul_mul ..

variable [Norm R] [Neumann R] [Norm N] [Neumann N]

include T in
theorem exists_next {d : Matrix κ ι (X.A ⊗[k] S)} (mem : ∀ j i, d j i ∈ X.O.timesDeg S (g - a)) (e : b + (c + r) • V.deg = a) {l : ℕ}
    (le : Fintype.card κ * m (c + r) ≤ l) {ρ : X.Rep R → ℝ} (add : Rep.AdditiveOn (Reg V.deg (b + c • V.deg)) ρ)
    (rank : ∀ E, Reg V.deg (b + c • V.deg) E → linearMapRealRank (act P E a g d) = ρ E) :
    ∃ d' : Matrix (Fin l) κ (X.A ⊗[k] S), (∀ j i, d' j i ∈ X.O.timesDeg S (a - b)) ∧ d' * d = 0 ∧
      ∀ E, Reg V.deg (b - r • V.deg) E → linearMapRealRank (act P E b a d') = Fintype.card κ * E.chi a - ρ E := by
  let u : frees X S κ a ⟶ frees X S ι g := ofRows d mem
  obtain ⟨d', z, gen⟩ := T.exists_rows P (u.part (-b)).ker (fun z h => Rep.Part.ext ((u.hom.map_smul T.t z.1).trans (smul_eq_zero_of_right _ congr(($h).1))))
    (by rw [← e]; abel) le
  have zero : Matrix.of (fun i => (d' i).1) * d = 0 := funext fun i => congr($(z i).1)
  refine ⟨_, fun j => neg_add_eq_sub b a ▸ mem_frees.1 (d' j).2, zero, fun E reg => ?_⟩
  obtain ⟨n, x, o, onto, short, ker⟩ := reg.exists_cover T.ample T.regular
  have free : Reg V.deg (b + c • V.deg) (frees X R (Fin n) (-b)) := reg_sums T.regular
  replace reg : Reg V.deg (b + c • V.deg) E := reg.add (r + c)
  have high {E : X.Rep R} (h : Reg V.deg (b + c • V.deg) E) : Reg V.deg a E := h.add r (by rw [← e]; module)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro ((high reg).space_up (κ := κ) P) ((high ker).space_up (κ := κ) P)
  have : Module.Projective N (ι → Up P (frees X R (Fin n) (-b)) g) := .of_equiv DFinsupp.linearEquivFunOnFintype
  have key := ker_onto (up_exact (evHom o)) (up_injective Subtype.val_injective) (up_surjective (onto _ _ e)) (up_injective Subtype.val_injective)
    (act_up (P := P) (g' := g) (d := d) _) (act_up _) (by rw [rank _ free, rank _ ker, rank _ reg, add short ker free reg])
  have : (act P E b a (.of fun i => (d' i).1)).range = (act P E a g d).ker := by
    refine le_antisymm (range_le fun i y h => ?_) (key ▸ Submodule.map_le_iff_le_comap.2 ?_)
    · rw [LinearMap.mem_ker, act_single i h, act_row mem (sub_add_cancel ..), ← Matrix.mul_apply_eq_vecMul, zero]
      exact funext fun _ => LinearMap.map_zero₂ ..
    refine (isInduced_rows P).ker_le (isInduced_rows P) ((u.part (-b)).compLeft _) (fun z => ?_) fun z h => ?_
    · simp only [rows_apply, map_sum, act_row mem (sub_add_cancel g a)]; rfl
    · rw [Submodule.mem_comap, rows_apply, map_sum]
      exact sum_mem fun i _ => Set.mem_of_eq_of_mem (up_row (evHom o) ..) (gen E b _ (congrFun h i) _ ((evHom o).mod.map_mem (single_mem i (add_neg_cancel b))))
  rw [linearMapRealRank, this, ← rank _ reg, eq_sub_iff_add_eq, realDim_ker_add_lrank, (high reg).realDim_up_eq_card_mul_chi]

end Thick

end GaussianCohomology.Lift.Sections
