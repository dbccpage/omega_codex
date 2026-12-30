import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.StableSubspace
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison GeometricSubgroupClosure CliffordClosureAutomorphism CliffordBaseChange GeometricDeterminant
theorem clifford_of_rank_one_of_restriction : Pts → Rst → WeightZeroRankOne → Cli → Clf := by
  intro hp hr h1 hcl ka kb _ _ _ l _ A _ _ _ a R hb h ⟨F, hF⟩ hR
  have := hb.1
  obtain ⟨n, hn, la, M, hM, hla, hc⟩ := cen hF R hR.1 hR.2.1
  obtain ⟨c, d, P, P', c1, c2, c3, c4, c5, c6, c7⟩ := hcl (PadicAlgCl l) (FractionFieldGaloisGroup A) (ConstantsFixingSubgroup₃ ka A n) F R.d ((Units.coeHom _).comp R.ρ)
    (fun h0 => by have := idx hF hn; rw [h0, zero_dvd_iff] at this; omega) (top hF hn) hR.1.1 hR.1.2
  have cn := c1.trans (idx hF hn)
  have hc1 : 1 ≤ c := Nat.pos_of_dvd_of_pos cn hn
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by have := hR.1.1; rw [← c2, h0] at this; simp at this
  rw [sup hF hn cn] at c4 c5
  let τ : ℕ → FractionFieldGaloisGroup A → Matrix (Fin d) (Fin d) (PadicAlgCl l) := fun i g => P' * (R.ρ (F ^ i * g * (F ^ i)⁻¹)).val * P
  have τc : ∀ i, Continuous (τ i) := fun i =>
    (continuous_const.matrix_mul ((continuous_matrix R.cont).comp (by fun_prop))).matrix_mul continuous_const
  have hc : ∀ S : Set (FractionFieldGaloisGroup A), IsClosed S → (∀ x k, ∀ w ∈ G0 A, (∀ i, τ i x = la ^ k • τ i w) → x ∈ S) → ∀ g ∈ ConstantsFixingSubgroup₃ ka A n, g ∈ S := fun S hS H g hg => by
    refine hS.closure_subset_iff.2 ?_ (hc g hg)
    rintro x ⟨k, w, hw, hx⟩
    refine H x k w hw fun i => ?_
    simp only [τ, map_mul, Units.val_mul, hx, Matrix.mul_smul, Matrix.smul_mul]
  refine ⟨c, hc1, fun ka' A' _ _ _ _ _ _ _ _ e c' he hf hc' cc => ?_⟩
  have : FiniteDimensional ka ka' := Module.finite_of_finrank_pos (by omega)
  have hb' : Base ka' kb l := base hb
  have h' := nice' e he h
  obtain ⟨r, rc, r1, r2, r3, r4, r5, r6⟩ := bc hr hp hb e he hf hc' h hF
  have r1 : ∀ g, r g ∈ ConstantsFixingSubgroup₃ ka A c := fun g => anti cc (r1 g)
  have r3 : ∀ w ∈ G0 A, ∃ g, Geo g ∧ r g = w := fun w hw => by
    obtain ⟨g, rfl⟩ := r3 w ((mem_iff hc' (deg_zero.2 hw)).2 (dvd_zero _))
    exact ⟨g, (r2 g).2 hw, rfl⟩
  have st : ∀ (i : ℕ) g, g ∈ ConstantsFixingSubgroup₃ ka A c → (R.ρ (F ^ i * g * (F ^ i)⁻¹)).val * P = P * τ i g := fun i g hg =>
    (c4 _ (Subgroup.Normal.conj_mem inferInstance _ hg _)).1
  let T : Fin c → LadicGaloisSystem l A' := fun i => sub (ClosedSpanComparison.cmp R ((MulAut.conj (F ^ (i : ℕ))).toMonoidHom.comp r)
    ((continuous_const.mul rc).mul continuous_const)) P P' c3 fun g => st i _ (r1 g)
  have hT : ∀ i g, ((T i).ρ g).val = τ i (r g) := fun _ _ => rfl
  have gs : ∀ i, (T i).IsGeometricallySimple := fun i => ⟨hd1, by
    rw [eq_top_iff]
    refine c6.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨g, hg, rfl⟩
    have := hc _ (span_cl (τ i) (τc i) (Submodule.span _ ((fun g => ((T i).ρ g).val) '' {g | Geo g}))) (fun x k w hw hx => by
      obtain ⟨g, hg, rfl⟩ := r3 w hw
      rw [Set.mem_setOf_eq, hx]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)) _ (Subgroup.Normal.conj_mem' inferInstance _ hg (F ^ (i : ℕ)))
    simp only [τ, Set.mem_setOf_eq, mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one] at this
    exact this⟩
  have un : ∀ i, (T i).Unr kb ka' (algebraMap A A' a) := fun i z' hz g hg => Units.ext (by
    obtain ⟨z, h⟩ := r4 z'
    have := hR.2.2.1 z (by rwa [h]) _ (r5 0 z' z g h hg)
    show τ i (r g) = 1
    simp only [τ, map_mul, this, mul_one]
    rw [← map_mul, mul_inv_cancel, map_one, Units.val_one, Matrix.mul_one, c3])
  refine ⟨h', T, fun i => ⟨⟨⟨hd1, eq_top_iff.2 ((gs i).2.ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))⟩, ?_, un i, fun io m hm z' hz x hx => ?_⟩, gs i⟩,
    fun i j hij => c7 (funext fun g => ?_), fun m z hm hz => ?_, fun m hm z' hz => ?_⟩
  · obtain ⟨N, hN, H⟩ := geo_det h1 hb' h' (T i) (un i)
    refine fd_of (M := n * (M * N)) (Nat.mul_pos hn (Nat.mul_pos hM hN)) fun g => ?_
    rw [pow_mul, ← Matrix.det_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
    refine hc {x | (τ i x).det ^ (M * N) = 1} (isClosed_eq ((τc i).matrix_det.pow _) continuous_const) (fun x k w hw hx => ?_) (r (g ^ n)) ?_
    · obtain ⟨g, hg, rfl⟩ := r3 w hw
      have : (τ i (r g)).det ^ N = 1 := H g hg
      show (τ i x).det ^ (M * N) = 1
      rw [hx, Matrix.det_smul, mul_pow, pow_mul' (τ i (r g)).det, this, ← pow_mul, ← pow_mul, show k * (Fintype.card (Fin d) * (M * N)) = M * (k * (Fintype.card (Fin d) * N)) by ring,
        pow_mul, hla]
      simp
    · obtain ⟨k, hk⟩ := idx hF hn
      rw [map_pow, show r g ^ n = (r g ^ (ConstantsFixingSubgroup₃ ka A n).index) ^ k by rw [← pow_mul, ← hk]]
      exact pow_mem (Subgroup.pow_index_mem _ _) _
  · by_cases hg : ∃ g, Frb z' m g
    swap
    · simp [LadicGaloisSystem.ev, hg] at hx
    obtain ⟨g, hg⟩ := hg
    obtain ⟨z, hzz⟩ := r4 z'
    have hz0 : z a ≠ 0 := by rwa [hzz]
    rw [ev_eq hp hb' h' (un i) hz hg] at hx
    have hx := root c3 (st i _ (r1 g⁻¹)) hx
    rw [map_mul, map_mul, map_inv R.ρ, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj, map_inv r, ← ev_eq hp hb h hR.2.2.1 hz0 (r5 m z' z g hzz hg)] at hx
    simpa using hR.2.2.2 io _ (Nat.mul_pos hc' hm) z hz0 x hx
  · refine hc {x | (τ i x).trace = (τ j x).trace} (isClosed_eq (τc i).matrix_trace (τc j).matrix_trace) (fun x k w hw hx => ?_) g g.2
    obtain ⟨g, hg, rfl⟩ := r3 w hw
    have : (τ i (r g)).trace = (τ j (r g)).trace := congrFun hij ⟨g, hg⟩
    show (τ i x).trace = (τ j x).trace
    rw [hx, hx, Matrix.trace_smul, Matrix.trace_smul, this]
  · by_cases hg : ∃ g, Frb z m g
    swap
    · simp [LadicGaloisSystem.tr, LadicGaloisSystem.ev, hg]
    obtain ⟨g, hg⟩ := hg
    rw [tr_eq hp hb h hR.2.2.1 hz hg]
    exact c5 _ fun h0 => hm ((mem_iff hc1 (deg_of hp hb h hz hg)).1 (inv_mem_iff.1 h0))
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb' h' hz
  refine ⟨fun z hzz => ?_, fun z'' hzz i => ?_⟩
  · rw [tr_eq hp hb h hR.2.2.1 (by rw [hzz]; exact hz.1) (r5 m z' z g hzz hg), ← map_inv r]
    refine (c4 _ (r1 _)).2.trans ?_
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (tr_eq hp hb' h' (un i) hz.1 hg).symm
  obtain ⟨g', hg', h2⟩ := r6 m z' z'' g hzz hg
  rw [tr_eq hp hb' h' (un _) hz.1 hg, tr_eq hp hb' h' (un _) (by rw [hzz]; exact pow_ne_zero _ hz.1) hg']
  have h3 : τ i (r g'⁻¹) = τ (i + 1) (r g⁻¹) := by
    have : F ^ (i : ℕ) * (F * r g * F⁻¹)⁻¹ * (F ^ (i : ℕ))⁻¹ = F ^ ((i : ℕ) + 1) * (r g)⁻¹ * (F ^ ((i : ℕ) + 1))⁻¹ := by rw [pow_succ]; group
    simp only [τ, map_inv r, h2, this]
  show (τ i (r g'⁻¹)).trace = (τ (finRotate c i) (r g⁻¹)).trace
  rw [h3]
  obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [coe_finRotate]
  split_ifs with hi
  swap
  · rfl
  have hF' := (mem_iff hc1 (deg_pow_of_deg_one hF (c + 1))).2 dvd_rfl
  have ml : ∀ x, ∀ y ∈ ConstantsFixingSubgroup₃ ka A (c + 1), P' * (R.ρ (x * y)).val * P = (P' * (R.ρ x).val * P) * (P' * (R.ρ y).val * P) := fun x y hy => by
    rw [map_mul, Units.val_mul]; exact GeometricDeterminant.mul _ _ (c4 y hy).1
  simp only [τ, hi, Fin.val_last]
  rw [ml _ _ (inv_mem hF'), Matrix.trace_mul_comm, ← ml _ _ (mul_mem hF' (r1 _))]
  congr 5; group
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
