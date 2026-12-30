import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.ComplexPlaceConvolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

namespace FormsAsCovers.Infinity.Capelli

open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum Topology Filter
open mixedEmbedding (mixedSpace)
open Bounded (Grows IsBump IsKernel IsLip)
open Grand.Cusp (IsForm Decays)
open scoped Classical Pointwise ContDiff

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {S : Finset (Place E)} {α : Place E → Fin n → ℂ}
  {f : GA n E → ℂ}

theorem exists_levelled (c : IsForm S α f) (ne : f ≠ 0) :
    ∃ N ≠ 0, ∃ φ : Fn n E, φ ≠ 0 ∧ IsForm S α φ ∧ HasLevel N φ := by
  obtain ⟨g, nz⟩ := Function.ne_iff.1 ne
  obtain ⟨V, v, near⟩ := Bounded.exists_conv_near c.continuous g (half_pos (norm_pos_iff.2 nz))
  obtain ⟨W, w, split⟩ := exists_nhds_one_split (inter_mem v ((Grand.Cusp.isOpen_unitsOff (S := ∅)).mem_nhds (one_mem _)))
  obtain ⟨N, pos, sub⟩ := exists_principal_subset w
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (mixedSpace E)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → _))
  obtain ⟨b, one, zero, compact, range⟩ := exists_continuous_one_zero_of_isCompact (s := {1})
    (t := (archGL ⁻¹' interior W)ᶜ) isCompact_singleton (isOpen_interior.preimage continuous_archGL).isClosed_compl
    (by simpa using mem_interior_iff_mem_nhds.2 w)
  let fin : GA n E →* GA n E := .mk' (fun h => (archGL (compArch h))⁻¹ * h) fun h k => by
    have := (commute_archGL (k := (archGL (compArch h))⁻¹ * h) (by simp) (compArch k)).inv_left.eq
    simp only [map_mul, mul_inv_rev, ← mul_assoc] at this ⊢
    rw [this]
  let H := (principal n N E).comap fin
  have o : IsOpen (H : Set (GA n E)) := H.isOpen_of_mem_nhds (eventually_principal pos)
  let β : GA n E → ℝ := (H : Set (GA n E)).indicator fun h => b (compArch h)
  have supp (h) (z : β h ≠ 0) : h ∈ H ∧ b (compArch h) ≠ 0 := Set.indicator_apply_ne_zero.1 z
  have k : IsKernel β := ⟨IsClopen.continuous_indicator ⟨H.isClosed_of_isOpen o, o⟩ (b.continuous.comp continuous_compArch),
    .of_support_subset_isCompact ((compact.image continuous_archGL).mul (isCompact_principal (N := N))) fun h z =>
      ⟨_, ⟨_, subset_tsupport _ (supp h z).2, rfl⟩, _, (supp h z).1, mul_inv_cancel_left _ _⟩⟩
  have bump {V} (l : ∀ a ∈ W, ∀ b ∈ W, a * b ∈ V) := k.isBump (V := V) (Set.indicator_nonneg fun _ _ => (range _).1)
    (by simp [β, one rfl]) fun h z => mul_inv_cancel_left (archGL (compArch h)) h ▸
      l _ (interior_subset (not_not.1 fun m => (supp h z).2 (zero m))) _ (sub (supp h z).1)
  have form := c.conv (bump split) Set.inter_subset_right
  obtain ⟨φ, e⟩ := form.1.exists_bounded
  refine ⟨N, pos, φ, fun z => ?_, e ▸ form, fun u m => DFunLike.ext _ _ fun x => ?_⟩
  · have := near _ (bump fun a p b q => (split a p b q).1)
    rw [← e, z] at this
    exact (half_lt_self (norm_pos_iff.2 nz)).not_ge (by simpa using this)
  have a := (mem_principal.1 m).1
  have i : u⁻¹ ∈ H := H.inv_mem (by simpa [H, fin, a])
  rw [rightBy_apply, e, Bounded.conv_mul]
  simp [β, Set.indicator_apply, H.mul_mem_cancel_left i, a]

variable (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedSpace E))

lemma exists_smooth_bump {V : Set (GL (Fin n) ℂ)} (v : V ∈ 𝓝 1) : ∃ b ∈ bumps n, ∃ r : GL (Fin n) ℂ → ℝ,
    (∀ g, b.on g = r g) ∧ Continuous r ∧ HasCompactSupport r ∧ 0 ≤ r ∧ r 1 ≠ 0 ∧ Function.support r ⊆ V := by
  obtain ⟨K, k, sub, c⟩ := local_compact_nhds v
  rw [isInducing_mat.nhds_eq_comap] at k
  obtain ⟨O, o, l⟩ := k
  obtain ⟨r, s, -, smooth, range, one⟩ := exists_contDiff_tsupport_subset (n := ⊤) o
  have t : Function.support (r ∘ mat) ⊆ K := fun g h => l (s (subset_tsupport _ h))
  have h : HasCompactSupport (r ∘ mat) := .of_support_subset_isCompact c t
  let b : Weights n := .of (fun g => r g) fun _ _ => (Complex.ofRealCLM.contDiff.comp smooth).contDiffAt
  have e (g) : b.on g = r (mat g) := Set.indicator_of_mem (s := {g : Mat n | (Matrix.of g).det ≠ 0}) (det_mat g)
    fun g => (r g : ℂ)
  refine ⟨b, ?_, r ∘ mat, e, smooth.continuous.comp continuous_mat, h, fun _ => (range ⟨_, rfl⟩).1,
    one.trans_ne one_ne_zero, t.trans sub⟩
  change HasCompactSupport fun g => b.on g
  simp only [e]
  exact h.comp_left Complex.ofReal_zero

section Space

variable {z : Idele E} {c : ℂ} (p : 0 < pos (z : Class E)) {B : Submodule ℂ (Fn n E)}
  (cusp : ∀ φ ∈ B, IsCusp φ ∧ Spectrum.rightBy (centre z) φ = c • φ) (stable : ∀ {T}, Keeps T → ∀ φ ∈ B, T φ ∈ B)
  (nz : N ≠ 0) (level : ∀ φ ∈ B, HasLevel N φ) (closed : IsClosed (B : Set (Fn n E)))

include p cusp stable nz level closed in
theorem exists_fixed [MeasurableSpace (GL (Fin n) ℂ)] [BorelSpace (GL (Fin n) ℂ)] {φ : Fn n E} (m : φ ∈ B) (ne : φ ≠ 0) :
    ∃ b ∈ bumps n, ∃ β, IsKernel β ∧ IsLip β ∧ ∃ T₁ ∈ good ι, ∃ T₂ ∈ good ι, ∃ T₃ ∈ good ι,
      (∀ φ, T₁ φ = smoothed ι .haar b φ) ∧ (∀ φ ∈ B, T₂ φ = Bounded.conv β φ) ∧
      IsCompactOperator ((T₁ * T₂ * T₃) ∘L B.subtypeL) ∧ ∃ φ ∈ B, φ ≠ 0 ∧ ∃ l : ℂ, l • (T₁ * T₂ * T₃) φ = φ := by
  obtain ⟨x, hx⟩ : ∃ g, φ g ≠ 0 := DFunLike.ne_iff.1 ne
  have unit := norm_eigenvalue ne (cusp φ m).2
  obtain ⟨ν, _, mean⟩ := exists_petersson p unit x
  have small {φ : Fn n E} (hx : φ x ≠ 0) : ∃ V ∈ 𝓝 (1 : GL (Fin n) (mixedSpace E)), ∀ {Ω : Type} [TopologicalSpace Ω]
      [T2Space Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ], μ ≠ 0 →
      ∀ {h : Ω → _}, Continuous h → ∀ {K}, IsCompact K → (∀ᵐ a ∂μ, a ∈ K ∧ h a ∈ V) → ∃ T ∈ good ι, ∃ T' ∈ good ι,
      (∀ φ x, T φ x = ∫ a, φ (x * archGL (h a)) ∂μ) ∧ T' φ x ≠ 0 ∧
      ∀ φ ∈ B, ∀ ψ ∈ B, petersson ν φ (T ψ) = petersson ν (T' φ) ψ := by
    obtain ⟨W, near, w⟩ := exists_nhds_smear hx
    refine ⟨_, inter_mem eventually_det ((continuous_archGL.comp' continuous_inv).tendsto' 1 _ (by simp) near),
      fun μ _ ne h c K k a => ?_⟩
    have s := (continuous_archGL.comp' c).measurable
    have t := (continuous_archGL.comp' (continuous_inv.comp' c)).measurable
    have : NeZero μ := ⟨ne⟩
    refine ⟨_, smear_good ι μ c k (a.mono fun _ => And.left) s, _,
      smear_good ι μ (continuous_inv.comp' c) k (a.mono fun _ => And.left) t, fun _ _ => smear_apply ..,
      w μ t (a.mono fun _ h => h.2.2), fun φ i ψ j => ?_⟩
    rw [petersson_smear, ← conj_petersson, petersson_smear, ← integral_conj]
    refine integral_congr_ae (a.mono fun _ m => m.2.1.elim fun y e => ?_)
    exact ((mean (cusp _ i) (cusp _ j)).2 _ y e).trans (by simp only [conj_petersson, map_inv])
  obtain ⟨V, v, h⟩ := small hx
  obtain ⟨b, bump, r, e, cont, supp, nonneg, one, sub⟩ := exists_smooth_bump (ι.continuous.tendsto' 1 1 (map_one ι) v)
  obtain ⟨μ, _, ae, nonzero, int⟩ := exists_density .haar cont supp nonneg
  obtain ⟨T₁, g₁, U₁, k₁, e₁, hx, a₁⟩ := h μ (nonzero (cont.integral_pos_of_hasCompactSupport_nonneg_nonzero supp nonneg one).ne')
    (map_continuous ι) supp (ae.mono fun _ m => ⟨subset_tsupport _ m, sub m⟩)
  obtain ⟨V, v, h⟩ := small hx
  obtain ⟨β, q, lip⟩ := Bounded.exists_lip (inter_mem (eventually_principal nz) (continuous_compArch.tendsto' 1 1 (map_one _) v))
  obtain ⟨μ', _, ae', nonzero, int'⟩ := exists_density .haar q.continuous q.compact q.nonneg
  obtain ⟨T₂, g₂, U₂, k₂, e₂, hx, a₂⟩ := h μ' (nonzero (q.mass.trans_ne one_ne_zero)) continuous_compArch q.compact
    (ae'.mono fun _ m => ⟨subset_tsupport _ m, (q.mem _ m).2⟩)
  obtain ⟨V, v, h⟩ := small hx
  let := borel (GL (Fin n) (mixedSpace E))
  have : BorelSpace (GL (Fin n) (mixedSpace E)) := ⟨rfl⟩
  have := ι.toHomeomorph.locallyCompactSpace_iff.1 inferInstance
  obtain ⟨K, mem, le, compact⟩ := local_compact_nhds v
  have : IsFiniteMeasure (Measure.haar.restrict K) := isFiniteMeasure_restrict.2 compact.measure_ne_top
  obtain ⟨T₃, g₃, U₃, k₃, e₃, hx, a₃⟩ := h (Measure.haar.restrict K)
    (mt Measure.restrict_eq_zero.1 (Measure.measure_pos_of_mem_nhds _ mem).ne') continuous_id compact
    (ae_restrict_of_forall_mem compact.measurableSet fun _ m => ⟨m, le m⟩)
  let U := U₃ * U₂ * U₁
  have gU : U ∈ good ι := mul_mem (mul_mem k₃ k₂) k₁
  have g := mul_mem g₃ gU
  have steady : Steady (T₃ * U) := fun C ε p => by
    filter_upwards [eventually_steady compact (‖U‖ * C) p] with y h φ g l
    simpa only [mul_apply_eq_comp, e₃, id, MonoidHom.map_mul, mul_assoc] using h (fun x => U φ (g * archGL x)) (by fun_prop)
      fun x => (BoundedContinuousFunction.norm_coe_le_norm ..).trans (U.le_opNorm_of_le l)
  have cpt : IsCompactOperator ((T₁ * T₂ * (T₃ * U)) ∘L B.subtypeL) :=
    (steady.isCompactOperator p cusp stable g.1 unit nz level).clm_comp (T₁ * T₂)
  have adj {φ ψ} (i : φ ∈ B) (j : ψ ∈ B) : petersson ν φ ((T₁ * T₂ * (T₃ * U)) ψ) = petersson ν (U φ) (U ψ) :=
    (a₁ _ i _ (stable g₂.1 _ (stable g.1 _ j))).trans ((a₂ _ (stable k₁.1 _ i) _ (stable g.1 _ j)).trans
      (a₃ _ (stable k₂.1 _ (stable k₁.1 _ i)) _ (stable gU.1 _ j)))
  refine ⟨b, bump, β, q.1, lip, T₁, g₁, T₂, g₂, _, g, fun φ => funext fun x => by simp only [e₁, int, smoothed, e],
    fun φ m => funext fun x => ?_, cpt, ?_⟩
  · simp only [e₂, Grand.Cusp.conv_eq_integral, ← int']
    refine integral_congr_ae (ae'.mono fun a z => ?_)
    simpa [mul_assoc] using (DFunLike.congr_fun (level φ m _ (q.mem a z).1) (x * archGL (compArch a))).symm
  have k := stable (mul_mem (mul_mem g₁ g₂) g).1
  generalize T₁ * T₂ * (T₃ * U) = T at k cpt adj
  have symm (x y : B) : petersson ν (T x) y = petersson ν x (T y) := by
    rw [← conj_petersson, adj y.2 x.2, adj x.2 y.2, conj_petersson]
  have : CompleteSpace B := closed.completeSpace_coe
  have positive : petersson ν φ (T φ) ≠ 0 := fun e =>
    hx ((mean (cusp _ (stable gU.1 _ m)) (cusp _ m)).1 ((adj m m).symm.trans e))
  obtain ⟨l, nz, v⟩ := Automorphic.Vectors.Spectral.exists_eigenvalue (B := B) (S := T.restrict k)
    (cpt.codRestrict (fun φ => k φ.1 φ.2) closed) (BoundedContinuousFunction.toLp 2 ν ℂ ∘L B.subtypeL) symm
    (x := ⟨_, m⟩) positive
  obtain ⟨ψ, v⟩ := v.exists_hasEigenvector
  exact ⟨ψ, ψ.2, by simpa using v.2, l⁻¹, (inv_smul_eq_iff₀ nz).2 (congrArg Subtype.val v.apply_eq_smul)⟩

end Space

end FormsAsCovers.Infinity.Capelli
