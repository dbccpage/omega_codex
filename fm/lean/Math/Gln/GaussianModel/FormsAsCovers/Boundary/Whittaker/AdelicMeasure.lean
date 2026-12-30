import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.AveragesDense
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.Truncation
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.ShortCombinationInvertibility
import Gln.GaussianModel.FormsAsCovers.Boundary.Whittaker.DualSubspace
import Gln.GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp Matrix GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Boundary.Whittaker
variable {P : Type} {n j j' : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E] {t : AdelicVector n}
  {e : j + 1 = frank n} {Λ : Frame n (j + 1)} {K : Set (Frame n (j + 1))} {W V : GA (frank n) (Fld n) → ℝ} {W' V' : Frame n (j + 1) → ℝ}

def Support.generic (S : Support P n) : Support P n := { S with band := 0, band_nonneg _ := le_rfl }

omit [HasField n] in
theorem Support.generic_vertical : S.generic.Vertical = S.Null := by ext; simp [Vertical, Within, Null, generic]

namespace Whittaker

variable (e) in
def mat (Λ : Frame n (j + 1)) : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n)) := .of fun i => Λ (i.cast e.symm)

variable (e) in
theorem indep_iff : Indep Λ ↔ IsUnit ((mat e Λ).map arch) := by
  classical
  have : IsArtinianRing (NumberField.mixedEmbedding.mixedSpace (Fld n)) := .of_finite ℝ _
  refine (linearIndependent_equiv (finCongr e.symm)).symm.trans ((vecMul_injective_iff (M := (mat e Λ).map arch)).symm.trans ⟨fun h => ?_, vecMul_injective_of_isUnit⟩)
  exact vecMul_surjective_iff_isUnit.1 (IsArtinian.surjective_of_injective_endomorphism (vecMulLinear _) h)

theorem indep_rows (g) : Indep (rows e g) := (indep_iff e).2 (GeneralLinearGroup.map arch g).isUnit

theorem sameFlag_tail (x) (Λ : Frame n (j + 1)) : SameFlag (Fin.tail Λ) (Fin.tail (unslide x Λ)) := by
  cases j with
  | zero => exact finZeroElim
  | succ j => rw [unslide, Fin.tail_cons]; exact sameFlag_unslide (Fin.tail x) (Fin.tail Λ)

variable [Divisors P]

theorem Spans.vecMul {𝓕} (s : Spans S late) (b : Beyond S 𝓕) (a : ∀ i, IsPersistentVector late 𝓕 (Λ i)) (ξ) : IsPersistentVector late 𝓕 (rat ξ ᵥ* mat e Λ) :=
  vecMul_eq_sum (rat ξ) (mat e Λ) ▸ s.sum b (fun _ => a _) ξ

end Whittaker

variable [Divisors P]

variable (S early late t) in
structure Horocycle : Prop where
  halves : Halves S early late
  spans : Spans S.generic late
  cell {φ} : IsBump φ t → ∃ a ∈ S.cells, ∃ Z, Small S.chain Z ∧ a ≤ early φ + Z

variable (S late e) in
structure Represents (W : GA (frank n) (Fld n) → ℝ) (W' : Frame n (j + 1) → ℝ) : Prop where
  weight : ∃ K, Fits S late 0 K ∧ IsWeight K W'
  eq (g) : ¬Near late S.Null 0 (rows e g) → W' (rows e g) = W g

theorem Represents.add (h : Represents S late e W W') (k : Represents S late e V V') (r : ℝ) : Represents S late e (W + r • V) (W' + r • V') := by
  obtain ⟨⟨K, f, w⟩, K', f', w'⟩ := And.intro h.1 k.1
  refine ⟨⟨K ∪ K', ⟨f.1.union f'.1, fun Λ m => m.elim (f.2 Λ) (f'.2 Λ), f.3, fun Λ m => m.elim (f.4 Λ) (f'.4 Λ)⟩,
    .of_zero (w.1.add (w'.1.const_smul r)) fun Λ m => ?_⟩, fun g m => by simp [h.eq g m, k.eq g m]⟩
  simp [w.eq_zero (not_or.1 m).1, w'.eq_zero (not_or.1 m).2]

variable (e) in
def Measures.group (M : Measures S late E) (W : GA (frank n) (Fld n) → ℝ) : E := M.ν 0 (Classical.epsilon (Represents S late e W))

namespace Horocycle
variable (h : Horocycle S early late t)
include h

theorem beyond (i : Indep Λ) (far : ¬Near late S.Null 0 Λ) : ∃ 𝓕 : Filter _, 𝓕.NeBot ∧ Beyond S.generic 𝓕 ∧ ∀ i, IsPersistentVector late 𝓕 (Λ i) :=
  exists_beyond (early := early) { h.halves with } i.ne_zero (S.generic_vertical ▸ far)

variable (e) in
theorem exists_rows_eq_detPos_le (c : IsCompact K) : ∃ r, ∀ Λ ∈ K, Indep Λ → ¬Near late S.Null 0 Λ → ∃ g, |detPos g| ≤ r ∧ rows e g = Λ := by
  obtain ⟨U, o, short⟩ := h.spans.narrow
  obtain ⟨Z, cz, z⟩ := exists_coords (isCompact_iUnion fun i => c.image (continuous_apply i))
  refine (exists_detPos_le_of_no_short_combination cz o).imp fun r k Λ m i far => ?_
  obtain ⟨𝓕, ne, b, a⟩ := h.beyond i far
  rw [indep_iff e] at i
  refine (k (mat e Λ) (fun i => z _ (Set.mem_iUnion.2 ⟨i.cast e.symm, Λ, m, rfl⟩)) (fun ξ m => ?_) i).imp fun g x => ⟨x.1, by unfold rows; rw [x.2]; rfl⟩
  have z := short 𝓕 ne b _ m (h.spans.vecMul b a ξ)
  have : arch ∘ rat ξ = 0 := vecMul_injective_of_isUnit i (funext fun k => by simp [← RingHom.map_vecMul, z])
  exact funext fun k => by simpa using congrFun this k

theorem rational {g} (far : ¬Near late S.Null 0 (rows e g)) : g.1 *ᵥ t ∈ Set.range rat := by
  obtain ⟨𝓕, _, b, a⟩ := h.beyond (indep_rows g) far
  have (i : Fin (j + 1)) : rows e g i ⬝ᵥ t ∈ Set.range (algebraMap (Fld n) _) := by_contra fun irr => by
    obtain ⟨φ, ψ, bφ, bψ, c, m, Z, s, apart⟩ := h.halves.apart ((indep_rows g).shade_ne i) irr
    obtain ⟨c', m', Z', s', le⟩ := h.cell bφ
    obtain ⟨⟨p, ρ⟩, x, y, z, u⟩ := ((b.lt 0 (s.add s'.abs)).and ((b.le m).and ((b.le m').and (a i ψ bψ)))).exists
    replace le := le p
    replace apart := apart p
    simp at x y z u le apart; grind
  choose ξ q using this
  exact ⟨fun i => ξ (i.cast e.symm), funext fun i => q _⟩

theorem near_of_span {Λ' : Frame n j'} (i : Indep Λ) (v : Near late S.Vertical 0 Λ') (s : ∀ i, ∃ ξ, rat ξ ᵥ* mat e Λ = Λ' i) : Near late S.Vertical 0 Λ := by
  by_contra far
  obtain ⟨𝓕, _, b, a⟩ := exists_beyond h.halves i.ne_zero far
  exact b.not_near (fun i => (s i).elim fun ξ q => q ▸ h.spans.vecMul ⟨fun R Z s => by simpa [Support.generic] using b.lt 0 s, b.le⟩ a ξ) v

theorem near_of_good {Λ' : Frame n (j + 1)} (i : Indep Λ) (good : Good early late S j 0 (Fin.tail Λ')) {Λ''} (same : SameFlag (Fin.tail Λ') Λ'')
    (s : ∀ i, ∃ ξ, rat ξ ᵥ* mat e Λ = Λ'' i) : Near late S.Vertical 0 Λ := by
  cases j with
  | zero => exact i.near Support.isLower_vertical (Support.Null.vertical good)
  | succ j => exact h.near_of_span i ((Eventually.self_of_nhds good).1 _ same) s

variable (M : Measures S late E)

theorem group_eq (r : Represents S late e W W') : M.group e W = M.ν 0 W' := by
  obtain ⟨⟨K, f, w⟩, z⟩ := Represents.add (Classical.epsilon_spec (p := Represents S late e W) ⟨_, r⟩) r (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at w z
  rw [Measures.group, ← sub_eq_zero, ← map_sub]
  generalize Classical.epsilon (Represents S late e W) - W' = D at w z
  obtain ⟨C, b⟩ := M.bound f
  obtain ⟨_, slab⟩ := h.exists_rows_eq_detPos_le e f.1
  refine Values.eq_zero (y := C) fun ε p => ?_
  have c : IsWeight K fun Λ => max (-ε) (min (D Λ) ε) := .of_zero (continuous_const.max (w.1.min continuous_const)) fun Λ m => by rw [w.eq_zero m]; grind
  have := M.null (w := D - fun Λ => max (-ε) (min (D Λ) ε)) (f.inter (isClosed_le (continuous_const (y := ε)) w.1.abs))
    (fun Λ m => by_contra fun far => by obtain ⟨g, -, rfl⟩ := slab Λ m.1 (f.indep Λ m.1) far; exact p.not_ge (by simpa [z g far] using m.2))
    ⟨w.1.sub c.1, fun ne => ⟨(w.sub c).2 ne, by simp only [Set.mem_ofPred_eq, Pi.sub_apply] at ne ⊢; grind⟩⟩
  rw [map_sub, sub_eq_zero] at this
  exact this ▸ c.abs_le b p.le fun _ => by grind

variable (e) in
theorem det_le (c : IsCompact K) : ∀ᶠ r in atTop, ∀ g, rows e g ∈ K → ¬Near late S.Null 0 (rows e g) → |detPos g| ≤ r := by
  refine eventually_atTop.2 ((h.exists_rows_eq_detPos_le e c).imp fun r k _ l g m far => ?_)
  obtain ⟨g', d, q⟩ := k _ m (indep_rows g) far
  exact (Units.ext (funext fun i => congrFun q (i.cast e.symm)) : g' = g) ▸ d.trans l

theorem exists_represents (c : Continuous W) (cs : HasCompactSupport W) (v : ∀ g ∈ tsupport W, Near late S.Vertical 0 (rows e g)) :
    ∃ W', Represents S late e W W' := by
  obtain ⟨K, k, sub, ext⟩ := exists_extension e (Complex.continuous_ofReal.comp c) cs
    (isOpen_indep.and (isOpen_iff_mem_nhds.2 fun _ => Near.eventually (late := late) (Q := S.Vertical) (l := 0))) (Set.image_subset_iff.2 fun g m => ⟨indep_rows g, v g m⟩)
  obtain ⟨r, slab⟩ := (h.det_le e (k.union (cs.isCompact.image (continuous_rows e)))).exists
  obtain ⟨W', w, same⟩ := ext r
  refine ⟨_, ⟨K, ⟨k, fun _ m => (sub m).1, by simp, fun _ m => (sub m).2⟩, w.re⟩, fun g far => ?_⟩
  by_cases m : rows e g ∈ K ∪ rows e '' tsupport W
  · exact congrArg Complex.re (same g (slab g m far) fun ne => subset_tsupport _ (Complex.ofReal_ne_zero.1 ne))
  · rw [w.eq_zero (not_or.1 m).1, image_eq_zero_of_notMem_tsupport (f := W) fun x => m (.inr ⟨g, x, rfl⟩)]; rfl

theorem exists_null {w} (i : IsWhittaker (fdiff n).1 w) (s : ∀ g ∈ tsupport w, ∀ k, (g.1 *ᵥ t) k - (Pi.single 0 1 : AdelicVector n) k ∈ cube (Fld n) 2⁻¹)
    (good : ∀ g ∈ tsupport w, g.1 *ᵥ t = Pi.single 0 1 → Good early late S j 0 (Fin.tail (rows e g))) :
    ∃ W', Represents S late e (fun g => (smoothed (part n) (fdiff n) w g).re) W' ∧ M.ν 0 W' = 0 := by
  obtain ⟨μ, ker, m⟩ := exists_isKernel n
  obtain ⟨K, k, sub, ext⟩ := exists_extension e i.1
    (i.2.inter_right (isClosed_eq (Units.continuous_val.matrix_mulVec (continuous_const (y := t))) (continuous_const (y := Pi.single 0 1))))
    (U := {Λ | Indep Λ ∧ Good early late S j 0 (Fin.tail Λ)})
    (isOpen_indep.and (isOpen_iff_mem_nhds.2 fun Λ g => (continuous_id.finTail.tendsto Λ).eventually (Good.eventually g)))
    (Set.image_subset_iff.2 fun g m => ⟨indep_rows g, good g m.1 m.2⟩)
  have fits : Fits S late 0 (orbit μ K) := ⟨isCompact_orbit ker.1 k, Set.forall_mem_image.2 fun x m => (sub m.2).1.unslide _, by simp,
    Set.forall_mem_image.2 fun x m => h.near_of_good (e := e) ((sub m.2).1.unslide _) (sub m.2).2 (sameFlag_tail x.1 x.2)
      fun k => ⟨Pi.single (k.succ.cast e) 1, by rw [rat_single, single_one_vecMul]; rfl⟩⟩
  obtain ⟨r, slab⟩ := (h.det_le e (fits.1.union (((isPartition n).compact_smoothed (a := (fdiff n).1) i.2).isCompact.image (continuous_rows e)))).exists
  obtain ⟨W, weight, same⟩ := ext r
  refine ⟨_, ⟨⟨_, fits, (weight.average ker.1).re⟩, fun g far => congrArg Complex.re ?_⟩, M.average_eq_zero h.halves ker (by omega) (by simp) k sub weight⟩
  by_cases mem : rows e g ∈ orbit μ K ∪ rows e '' tsupport (smoothed (part n) (fdiff n) w)
  swap; · rw [(weight.average ker.1).eq_zero (not_or.1 mem).1, image_eq_zero_of_notMem_tsupport (f := smoothed (part n) (fdiff n) w) fun x => mem (.inr ⟨g, x, rfl⟩)]
  have det := slab g mem far
  obtain ⟨ξ, q⟩ := h.rational far
  have eq (y) := same (RamanujanBound.Change.upper y * g)
    (by rwa [detPos_mul, show detPos (RamanujanBound.Change.upper y) = 0 by simpa using log_detNorm (RamanujanBound.Change.upper y), zero_add])
    fun z => ⟨subset_tsupport _ z, by
      have := s _ (subset_tsupport _ z)
      simp only [Set.mem_ofPred_eq, Units.val_mul, ← mulVec_mulVec, ← q] at this ⊢
      exact eq_single_of_upper this⟩
  simp only [average_eq e m, smoothed, Function.comp_apply, eq]

end Horocycle
end FormsAsCovers.Boundary
