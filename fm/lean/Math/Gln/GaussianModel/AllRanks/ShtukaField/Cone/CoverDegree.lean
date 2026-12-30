import Gln.GaussianModel.AllRanks.ShtukaField.Cone.GaloisAction
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.CoordinateDirections
import Gln.GaussianModel.AllRanks.ShtukaField.Cone.ShtukaLeg

noncomputable section

namespace Grand.Conjugates
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Finset Tangent
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Motives.Fields (layer)

variable {τ : Scale} {L : Lin} [World L] {I : Type} [Fintype I] {n k : ℕ}

local instance overRat [NeZero n] : HasField n := ⟨ℚ, n, NeZero.pos n, by simp⟩

theorem linear_rat [NeZero n] (g : GL (Fin n) 𝔸) (α) : α ∈ linearAt g := mem_linearAt.2 fun c => by
  obtain ⟨q, rfl⟩ : ∃ q, algebraMap ℚ (Fld n) q = c := ⟨c, rfl⟩
  rw [AlgHom.commutes]; ext; simp [Matrix.algebraMap_eq_diagonal, Matrix.vecMul_diagonal, mul_comm]

def mix {K : Type} [Field K] (c : K) (z : Fin 4 → K) : Fin 2 → K := ![z 0 + c * z 1, z 2 + c * z 3]

theorem mix_add (c t : Qbar) (z z') : mix c (z + t • z') = mix c z + t • mix c z' := by ext i; fin_cases i <;> simp [mix] <;> ring

theorem lineOpen_boxTest (W : AllFields τ L) (g) (w : Pos) (l : I → Cond 2) (c : Bool → Qbar) (r : ℝ) :
    LineOpen fun z => (boxTest L I).value (constants L).incl (fun b q => FarPoint.model W ⟨g, mix (c b) z⟩ w (l q)) < r := fun z a z' => by
  have e (t : Qbar) (α β) : FarPoint.site ⟨g, α + t • β⟩ = fun v => FarPoint.site ⟨g, α⟩ v + t * FarPoint.site ⟨g, β⟩ v := by
    ext; simp [FarPoint.site]; ring
  have p := mul_pos w.2 (density_pos g)
  filter_upwards [Pencil.eventually_countAt_lt (fun _ => (levels W).frame (w * density g)) (fun _ => ((levels W).scale_width p).symm ▸ p) Sum.isLeft
    ((constants L).incl (boxTest L I).coeff) (fun s => (l (s.elim id id)).2 / w) (fun s => vectors g (l (s.elim id id)).1) (fun s => FarPoint.site ⟨g, mix (c s.isLeft) z⟩)
    (fun s => FarPoint.site ⟨g, mix (c s.isLeft) z'⟩) (fun s v => (l (s.elim id id)).1 (address g v) / (w * density g)) (sub_pos.2 a)] with t h
  have := h 0
  unfold RankTest.value Layout.kernels FarPoint.model FarPoint.frame at this ⊢
  simp only [Pencil.countAt, zero_mul, add_zero, add_sub_cancel] at this
  simpa only [mix_add, e] using this

variable [Arith L]

theorem eq_of_invariants (c : Bool → Qbar) (h : ∀ g (z : Fin 4 → ℚ), letI T (b) := FarPoint.model (matrices L) ⟨g, mix (c b) (z ·)⟩
    SameCounts (constants L).incl (T true) (constants L).incl (T false) ∧ ∀ Z, invariants (constants L).incl (T true) Z →
      ∀ e : FarFormula L 2 Unit, e.gap (constants L).incl (T false) Z = e.gap (constants L).incl (T true) Z) : c true = c false := by
  by_contra ne
  obtain ⟨A, r, grid⟩ := exists_grid (matrices L)
  obtain ⟨χ, one, r'⟩ := exists_cutoff ((IsCompact.prod A.hasCompactSupport A.hasCompactSupport).image (f := fun p => p.1 - p.2) (by fun_prop))
  have nonneg (u) : 0 ≤ (χ + χ) u := add_nonneg (r' u).1 (r' u).1
  obtain ⟨w, wide⟩ : ∃ w : Pos, w - ∫ u, (χ + χ) u = (1 : ℝ) := ⟨⟨_, add_pos_of_pos_of_nonneg one_pos (MeasureTheory.integral_nonneg nonneg)⟩, add_sub_cancel_right ..⟩
  obtain ⟨I, _, _, v, grid⟩ := grid w
  obtain ⟨ε, ε0, small⟩ := exists_between (pow_pos (one_div_pos.2 w.2) 2)
  let K (g α q) := FarPoint.model (matrices L) ⟨g, α⟩ w (A.shift (v q), w)
  have rank (g α q) : rk (K g α q) = _ := FarPoint.rk_frame _ _ w.2 (FarPoint.integral_adm _ _)
  have d := disjoint_second (W := matrices L) (n := 2) (w := w)
  obtain ⟨x, good⟩ := GenericPoint.exists_of_frequently (W := matrices L) (P := fun x => ∃ z : Fin 4 → ℚ, ⟨x.g, mix (c true) (z ·)⟩ = x ∧
      (boxTest L I).value (constants L).incl (fun b => K x.g (mix (c b) (z ·))) < ε + ∑ q, rk (K x.g x.α q) * rk (K x.g x.α q)) fun no => by
    obtain ⟨X, ⟨P, o, ⟨α, -, a⟩, sub⟩, bot⟩ := ((tendsto_shrink_stableRecedingFilter.eventually (eventually_most _ no)).and grid).exists
    have o' : LineOpen fun z => P (mix (c true) z) := fun z a z' => by simpa only [mix_add] using o _ a _
    obtain ⟨z, e, e'⟩ : ∃ z, mix (c true) z = ![1, 0] ∧ mix (c false) z = ![0, 1] := ⟨(c true - c false)⁻¹ • ![-c false, 1, c true, -1], by simp [mix]; grind⟩
    obtain ⟨z, a, b⟩ := exists_int ((o'.eventually (linear_rat 1 ![α 0, 0, α 1, 0]) (by convert a; simp [mix, funext_iff])).and <|
      (lineOpen_boxTest (matrices L) (shrink 2 X) w (fun q => (A.shift (v q), w)) c (ε + ∑ q, rk (K (shrink 2 X) 0 q) * rk (K (shrink 2 X) 0 q))).eventually
        (linear_rat 1 z) (by rw [value_boxTest _ d fun _ _ => FarPoint.on_model .., e, e', bot _ d]; simpa [K, rank]))
    exact sub _ (linear_rat ..) a ⟨fun i => (z i).1, by simp only [← eq_ratCast (F := ℚ →+* Qbar) (embeddingInAlgebraicClosure₂ 4), rank] at b ⊢; exact ⟨rfl, b⟩⟩
  choose z eq few using good
  replace h (i) := h (x.pt i).g (z i)
  simp only [eq] at h
  have gen : IsGeneric (matrices L) x.const fun w l => ulim x.𝒰 fun i => FarPoint.model (matrices L) ⟨(x.pt i).g, mix (c false) (z i ·)⟩ w l := by
    rw [GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]; exact isGeneric_ultralimit fun t => ((tendsto_count _ t).comp x.tendsto).congr fun i => ((h i).1 t).symm
  have emb (X : (Sht (matrices L) 2).Sub Unit) : gen.emb X = x.emb X := gen.emb_eq_of_le fun e => by
    obtain ⟨Y, val, inv⟩ := Sht.exists_values X
    rw [val.emb_eq, GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
    exact le_of_tendsto_of_tendsto' (e.tendsto_gap ..) ((val.tendsto e).comp x.tendsto) fun i => ((h i).2 _ (inv _) e).le
  have same := SameCounts.of_alike (.ulim x.𝒰 fun _ => (constants L).incl) (T := fun _ q => x.model w (A.shift (v q), w))
    (T' := fun b q => ulim x.𝒰 fun i => K (x.pt i).g (mix (c b) (z i ·)) q) (fun
      | true => by simp only [K, eq]; exact .refl _
      | false => ((x.isGeneric.alike_model w).trans (by simpa only [emb] using (gen.alike_model w).symm)).comp fun q => (A.shift (v q), w.1)) (boxTest L I)
  have t (q) : Tendsto (fun i => rk (K (x.pt i).g (x.pt i).α q)) x.𝒰 (𝓝 (rk (x.model w (A.shift (v q), w)))) := tendsto_rk_ultralimit x.𝒰 _
  have le := le_of_tendsto_of_tendsto' ((boxTest L I).tendsto_value x.𝒰 ..) ((tendsto_finsetSum univ fun q _ => (t q).mul (t q)).const_add ε) (few · |>.le)
  rw [same, value_boxTest (T := fun _ q => x.model w (A.shift (v q), w)) _ d fun _ _ => on_ultralimit (.of_forall fun _ => FarPoint.on_model ..), add_le_add_iff_right] at le
  refine small.not_ge (le_trans ?_ ((rk_mono (a := x.lim (diagonal (matrices L) w (χ + χ) 1)) (Finset.le_inf fun q _ => ?_)).trans le))
  · rw [rk_diagonal x nonneg, wide, max_eq_left zero_le_one]
  refine (diagonal_le x nonneg (A := A.shift (v q)) (B := A.shift (v q)) (fun _ => (r _).1) (fun _ => (r _).1) fun a b p p' => ?_).trans (by simp [GenericPoint.lim, GenericPoint.model])
  simpa [one (a - b) ⟨(a + v q, b + v q), ⟨subset_tsupport A p.ne', subset_tsupport A p'.ne'⟩, by simp⟩] using add_le_add (r _).2 (r _).2

theorem fixes_iff {F : Type} [Field F] [NumberField F] (i : F →+* layer k) (f : Gal(layer k/ℚ)) :
    (∀ (ι : Type) [Finite ι] (Z : L.Sub ι), coverField L ((algebraMap _ Qbar).comp i) Z → conj L f Z = Z) ↔ ∀ c, f (i c) = i c := by
  refine ⟨fun h c => Subtype.ext (eq_of_invariants (L := L) (cond · (i c) (f (i c))) fun g z => ?_).symm,
    fun h _ _ _ z => conj_eq (g := 1) (α := (i <| Module.finBasis ℚ F ·)) z (funext fun _ => h _)⟩
  let α (a) := i (mix c (z ·) a)
  have a : mix (i c : Qbar) (z ·) = fun a => (α a : Qbar) := by simp [α, mix, funext_iff]
  have b : mix (f (i c) : Qbar) (z ·) = fun a => ((f • α) a : Qbar) := by simp [α, mix, funext_iff]
  simp only [Bool.cond_true, Bool.cond_false, a, b]
  refine ⟨sameCounts _ g α f, fun Z m e => ?_⟩
  rw [← gap_conj g α f (FarPoint.invariants_le_coverField _ (fun _ => ⟨_, rfl⟩) m), h _ Z (FarPoint.invariants_le_coverField _ (fun _ => ⟨_, rfl⟩) m)]

variable (L k) in
def galExt : GalExt (intField L) (field L k) Gal(layer k/ℚ) where
  toFun f := conj L f⁻¹
  mem _ _ := conj_mem _
  one_apply z := conj_eq (g := 1) (α := Module.finBasis ℚ (layer k)) z (by simp)
  mul_apply f h _ z := by rw [mul_inv_rev, conj_mul _ z]
  continuous _ := continuous_of_discreteTopology
  faithful f h := inv_eq_one.1 (AlgEquiv.ext ((fixes_iff (L := L) (.id _) _).1 h))
  fixed_iff := ⟨fun z => ⟨intField_le_coverField L _ z, fun f => (fixes_iff (Rat.castHom _) _).2 (by simp) _ _ (intField_le_coverField L _ z)⟩,
    fun h => intField_of_fixed h.1 fun f => inv_inv f ▸ h.2 f⁻¹⟩

variable (L) in
theorem _root_.Grand.degree_coverField {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : ∃ (N : SubField L) (G : Type) (_ : Group G) (_ : Finite G) (_ : TopologicalSpace G)
    (_ : DiscreteTopology G) (E : GalExt (intField L) N G) (H : Subgroup G), H.index = Module.finrank ℚ F ∧
      ∀ (ι : Type) [Finite ι] (Z : L.Sub ι), coverField L i Z ↔ N Z ∧ ∀ g ∈ H, E g Z = Z := by
  obtain ⟨k, mem⟩ := (eventually_all.2 fun a => let ⟨k, m⟩ := Motives.Fields.exists_mem_layer (i (Module.finBasis ℚ F a))
    (eventually_ge_atTop k).mono fun k l => show i (Module.finBasis ℚ F a) ∈ layer k from Motives.Fields.layer_mono l m).exists
  obtain ⟨j, rfl⟩ : ∃ j : F →+* layer k, (algebraMap _ Qbar).comp j = i := ⟨i.codRestrict (layer k) fun c => by
    rw [← (Module.finBasis ℚ F).sum_repr c, map_sum]; exact sum_mem fun a _ => by rw [Rat.smul_def, map_mul, map_ratCast]; exact mul_mem (by simp) (mem a), rfl⟩
  have le : coverField L ((algebraMap _ Qbar).comp j) ≤ field L k := FarPoint.invariants_le_coverField _ fun _ => ⟨_, rfl⟩
  have key (f) : f ∈ j.toRatAlgHom.fieldRange.fixingSubgroup ↔ _ := .trans (by rw [← inv_mem_iff]; simp [-inv_mem_iff]) (fixes_iff (L := L) j f⁻¹).symm
  exact ⟨_, _, _, inferInstance, _, inferInstance, galExt L k, j.toRatAlgHom.fieldRange.fixingSubgroup,
    (IntermediateField.finrank_eq_fixingSubgroup_index _ _).symm.trans (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finrank_eq.symm, fun ι _ Z =>
    ⟨fun z => ⟨le z, fun f m => (key f).1 m _ _ z⟩, fun h => ((galExt L k).facts (Integers.rich (thetaCode L).constants_le)).intermediate
      (intField_le_coverField L _) le h.1 fun f m => h.2 f ((key f).2 m)⟩⟩

end Grand.Conjugates
