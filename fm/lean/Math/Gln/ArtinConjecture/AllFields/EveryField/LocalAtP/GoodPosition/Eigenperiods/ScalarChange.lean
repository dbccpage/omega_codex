import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
open scoped Matrix TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
open scoped ArtinSoluble.L.Blk.GalAux
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def cf (y : Tilt.basis p) : Per p R →ₗ[R] R := (Ann.coef y).toLinearMap ∘ₗ (Per.res (.pure 0)).toLinearMap
theorem cf_eq_coef_res (J y) (x : Per p R) : cf y x = Ann.coef y (Per.res J x) := GalAux.co_eq (x := fun _ : Unit => x) J y ()
theorem periodCoord_ext {x z : Per p R} (h : ∀ y, cf y x = cf y z) : x = z := Per.res_injective (.pure 0) (Ann.coef_ext h)

theorem periodCoord_map {f : C →+* R} (h : IsHom p f) (y x) : cf y (Per.map h x) = f (cf y x) := by
  have s : HasSum (fun y => cf y x • Per.tch C y.1) x := Pi.hasSum.1 (GalAux.hasSum_co (x := fun _ : Unit => x)) ()
  refine Ann.coef_of_hasSum (c := fun y => f (cf y x)) (x := Per.res (.pure 0) (Per.map h x)) ?_ y
  simpa [Function.comp_def] using (s.map _ (Per.continuous_map h)).map _ (Per.continuous_res (.pure 0))

theorem exists_cf_eq_linearMap [NormedAlgebra C R] [Module.Finite C R] (l : R →ₗ[C] C) (x : Per p R) : ∃ z : Per p C, ∀ y, cf y z = l (cf y x) := by
  obtain ⟨M, -, hM⟩ : ∃ M, 0 < M ∧ ∀ r, ‖l r‖ ≤ M * ‖r‖ := by
    let _ : NontriviallyNormedField C := ⟨(NormedField.exists_one_lt_norm (PadicAlgCl p)).elim fun a h => ⟨algebraMap _ _ a, by simpa⟩⟩
    exact l.toContinuousLinearMap.bound
  choose z hz using fun J => Ann.exists_of_coef (J := J) (fun y => l (cf y x)) <|
    squeeze_zero (fun y => mul_nonneg (norm_nonneg _) (gaussWeight_nonneg₂ _))
      (fun y => by rw [← mul_assoc, ← cf_eq_coef_res]; exact mul_le_mul_of_nonneg_right (hM _) (gaussWeight_nonneg₂ _))
      (mul_zero M ▸ (Ann.tendsto_coef (Per.res J x)).const_mul M)
  obtain ⟨a, ha⟩ := Per.exists_of_compatible z fun _ _ _ => Ann.coef_ext (by simp [hz])
  exact ⟨a, fun y => by rw [cf_eq_coef_res (.pure 0), ha, hz]⟩

theorem bijective [NormedAlgebra C R] [Module.Finite C R] (h : IsHom p (algebraMap C R)) (e : R ⊗[C] Per p C →+* Per p R)
    (he : ∀ r x, e (r ⊗ₜ x) = r • Per.map h x) : Function.Bijective e := by
  let b := Module.finBasis C R
  have key (x : _ → Per p C) (y) : cf y (e (∑ i, b i ⊗ₜ x i)) = ∑ i, cf y (x i) • b i := by
    simp only [map_sum, he, map_smul, periodCoord_map]; simp [Algebra.smul_def, mul_comm]
  refine ⟨(injective_iff_map_eq_zero e).2 fun z hz => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := TensorProduct.eq_repr_basis_left b z
    rw [Finsupp.sum_fintype _ _ (by simp)] at hz ⊢
    have (i : _) : x i = 0 := periodCoord_ext fun y => by
      rw [map_zero]; exact Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => cf y (x i)) (by rw [← key, hz, map_zero]) i
    simp [this]
  · choose z hz using fun i => exists_cf_eq_linearMap (b.coord i) x
    exact ⟨∑ i, b i ⊗ₜ z i, periodCoord_ext fun y => by rw [key]; simp [hz]⟩

theorem norm_eq_one {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (f : G →ₜ* Cˣ) (g) : ‖(f g : C)‖ = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val.comp f.continuous).norm).bddAbove
  have le (g) : ‖(f g : C)‖ ≤ 1 := le_of_not_gt fun h => (pow_unbounded_of_one_lt M h).elim fun k hk =>
    hk.not_ge (hM ⟨g ^ k, by simp⟩)
  exact (le g).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using le g⁻¹))

theorem wt_of_type {δ : Kˣ →ₜ* Cˣ} {m} (h : OfType δ m) (σ) : wt δ σ = (m σ : C) :=
  (wt_eq_int_iff δ m).2 ((LocalCharacterWeights.eventually_norm p K).mono h) σ

variable {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ} (o : IsOrd V h)
include o

theorem ord_inj : h.Injective := fun i j e => by_contra fun ne => by simpa [e] using o.gap ne

theorem exists_char (i) : ∃ f : K.fixingSubgroup →ₜ* Cˣ, ∀ g, V g i i = f g := by
  let f : K.fixingSubgroup →* C := ⟨⟨(V · i i), by simp⟩, fun g g' => by
    simp only [map_mul, Matrix.mul_apply]
    refine Fintype.sum_eq_single i fun l ne => ?_
    obtain k | k := ((ord_inj o).ne ne).lt_or_gt <;> simp [o.tri _ _ _ k]⟩
  exact ⟨⟨f.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (o.cont.matrix_elem i i)⟩, fun _ => rfl⟩

def chG (i : ν) : K.fixingSubgroup →ₜ* Cˣ := (exists_char o i).choose
theorem diag_eq_chG (i g) : V g i i = chG o i g := (exists_char o i).choose_spec g
def ch (i : ν) : Kˣ →ₜ* Cˣ := onUnits (chG o i)
theorem diag_galK_eq_ch (w : weil K) (i) : V (weilToGalois w) i i = ch o i (recip w) := by rw [ch, onUnits_recip, diag_eq_chG o]

theorem ofType_ch (i) : OfType (ch o i) fun _ : Emb p K => h i := fun u hu => by
  obtain ⟨w, rfl⟩ := recip_surjective u
  rw [← diag_galK_eq_ch, o.wt w (by rw [← BlockBundleRank.ord_recip, BlockBundleRank.ord_eq_zero.2 hu]), nrm, ← map_zpow₀]
  simp only [mono, Finset.prod_zpow, Pi.one_apply, zpow_one]

theorem wt_ch_div (i j) (σ : Emb p K) : wt ⇑(ch o i / ch o j) σ = ((h i - h j : ℤ) : C) := by
  rw [wt_div, wt_of_type (ofType_ch o i), wt_of_type (ofType_ch o j), Int.cast_sub]

theorem pos_noH2_avoids_ch_div (i j) (lt : h j < h i) :
    (∀ σ, Pos (ch o i / ch o j) σ) ∧ AvoidsH2Collisions (ch o i / ch o j) ∧ ∀ m, Avoids (ch o i / ch o j) (mono m) := by
  have := char0 p C
  have gap : 2 ≤ h i - h j := by have := o.gap (ne_of_apply_ne h lt.ne'); grind
  have key (m : Emb p K → ℤ) (a : ℕ) (ha : a ≤ 1) : ch o i / ch o j ≠ BlockBundleRank.X C m * BlockBundleRank.Abs K C ^ a := fun e => by
    obtain rfl : m = fun _ => h i - h j := funext fun σ => Int.cast_injective (α := C) <| by
      rw [← wt_ch_div o i j σ, e, wt_mul, wt_pow, BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, mul_zero, add_zero]
    have one : ‖((ch o i / ch o j) (BlockBundleRank.P K) : C)‖ = 1 := norm_eq_one (chG o i / chG o j) _
    have p1 : ‖(p : C)‖ < 1 := (inferInstance : Coef p C).norm_p
    have p0 : (p : C) ≠ 0 := NeZero.ne _
    have ab : (BlockBundleRank.Abs K C (BlockBundleRank.P K) : C) = (p : C) ^ (-BlockBundleRank.ord (BlockBundleRank.P K)) := by rw [BlockBundleRank.Abs_val, absK, map_zpow₀, map_natCast]; rfl
    rw [e, BlockBundleRank.mul_val, BlockBundleRank.X_P, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, ab, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p0,
      norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) p1.ne, BlockBundleRank.ord_P, Finset.sum_const, Finset.card_univ,
      BlockBundleRank.card_emb, nsmul_eq_mul] at one
    have : 0 < Module.finrank ℚ_[p] K := Module.finrank_pos
    nlinarith
  exact ⟨fun σ => (BlockBundleRank.pos_iff (wt_ch_div o i j σ)).2 (by omega), fun m _ => BlockBundleRank.avoids2.2 (by simpa using key m 1 le_rfl),
    fun m => BlockBundleRank.avoids0.2 (by simpa using key m 0 zero_le_one)⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
