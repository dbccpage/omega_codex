import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

private theorem eq_of_exists_eq_mk {K : Type} {p q : M K} {h : K → ℂ} (hp : ∃ a : PlaneConfiguration K, a.1 = h ∧ p = mk a)
    (hq : ∃ a : PlaneConfiguration K, a.1 = h ∧ q = mk a) : p = q := by
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  rw [Subtype.ext (ha.trans hb.symm)]

private theorem exists_fg_eq_mk {K J : Type} (j : J ↪ K) {p : M K} {h : K → ℂ}
    (hp : ∃ a : PlaneConfiguration K, a.1 = h ∧ p = mk a) : ∃ a : PlaneConfiguration J, a.1 = (fun i => h (j i)) ∧ fg j p = mk a := by
  obtain ⟨a, rfl, rfl⟩ := hp
  exact ⟨forgetConfiguration j a, rfl, rfl⟩

private theorem exists_fg_inr_Wm_eq_mk (e : El) {K : Type} [Finite K] {ρ : K ↪ ℚ} {φ : C(X Unit, X K)} (hφ : IsRationalMultipleMap ρ φ)
    (x : X Unit) (t : ℝ) (h1 : x.1.1 = I) (h2 : x.1.2 () = dg t) :
    ∃ a : PlaneConfiguration K, a.1 = (fun i => e.W I (v0 + (ρ i : ℝ) • dg t)) ∧ fg .inr (e.Wm K (φ x)) = mk a := by
  obtain ⟨a, ha, h⟩ := exists_fg_eq_mk .inr (e.cov.rep K (φ x))
  refine ⟨a, ha.trans (funext fun i => ?_), h⟩
  change e.W (φ x).1.1 ((φ x).1.2 i) = _
  rw [(hφ x).1, (hφ x).2 i, h1, h2]

private theorem cm_ratCast_dg (q : ℚ) (t : ℝ) : cm (q : ℂ) (dg t) = (q : ℝ) • dg t := by
  ext k
  fin_cases k <;> simp [cm, zz, dg]

private theorem admissible_diagonal (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : IsAdmissibleTuple (fun _ : Unit => dg t) := by
  refine ⟨fun _ h => ?_, fun i j h => (h rfl).elim⟩
  obtain ⟨m, hm⟩ := h 0
  have hm' : t = m := by simpa [dg] using hm
  rw [hm'] at h0 h1
  have a : (0 : ℤ) < m := by exact_mod_cast h0
  have b : m < (1 : ℤ) := by exact_mod_cast h1
  omega

private theorem exists_ray_half (bu : BU) (e : El) {K : Type} [Finite K] {ρ : K ↪ ℚ} {φ : C(X Unit, X K)}
    (hφ : IsRationalMultipleMap ρ φ) : ∃ δ, Ray e ρ (1 / 2) δ := by
  obtain ⟨ε, ⟨-, H, -, hH⟩, h0, h1⟩ := ((bu e K Unit (ContinuousMap.const _ (cf q0 ρ))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos))).exists
  let r : unitInterval → ℝ := fun s => (1 - s) * (1 / 2)
  have rc : Continuous r := by fun_prop
  have r0 : ∀ s, 0 ≤ r s := fun s => by have := s.2.2; simp only [r]; linarith
  have r1 : ∀ s, r s < 1 := fun s => by have := s.2.1; simp only [r]; linarith
  let x : unitInterval → X Unit := fun s => ⟨(I, fun _ => dg (max ε (r s))),
    admissible_diagonal _ (lt_max_of_lt_left h0) (max_lt h1 (r1 s))⟩
  have xc : Continuous x := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_pi fun _ => continuous_pi fun k => ?_)) _
    fin_cases k <;> exact continuous_const.max rc
  let A : unitInterval → M K := fun s => H (Set.projIcc 0 1 zero_le_one (r s / ε), ())
  have Ac : Continuous A :=
    H.continuous.comp ((continuous_projIcc.comp (rc.div_const ε)).prodMk continuous_const)
  let D : unitInterval → M K := fun s => fg .inr (e.Wm K (φ (x s)))
  have Dc : Continuous D := (fg _).continuous.comp ((e.Wm K).continuous.comp (φ.continuous.comp xc))
  let h : ℝ → K → ℂ := fun s i =>
    if s = 1 then (ρ i : ℂ) else e.W I (v0 + (ρ i : ℝ) • dg ((1 - s) * (1 / 2)))
  have hA : ∀ s, r s ≤ ε → ∃ a : PlaneConfiguration K, a.1 = h s ∧ A s = mk a := fun s hs => by
    obtain ⟨a, ha, h⟩ := hH (Set.projIcc 0 1 zero_le_one (r s / ε), ())
    refine ⟨a, ha.trans (funext fun i => ?_), h⟩
    have hm : r s / ε ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (r0 s) h0.le, (div_le_one h0).2 hs⟩
    rw [Set.projIcc_of_mem _ hm]
    by_cases h1 : (s : ℝ) = 1
    · have : (⟨r s / ε, hm⟩ : unitInterval) = 0 := Subtype.ext (by simp [r, h1])
      exact (if_pos this).trans (if_pos h1).symm
    · have : (⟨r s / ε, hm⟩ : unitInterval) ≠ 0 := fun hz => by
        have hz' : r s / ε = 0 := congrArg Subtype.val hz
        rw [div_eq_zero_iff] at hz'
        rcases hz' with hz' | hz'
        · simp only [r] at hz'; exact h1 (by linarith)
        · exact h0.ne' hz'
      refine (if_neg this).trans (Eq.trans ?_ (if_neg h1).symm)
      change e.W I (v0 + cm (ρ i : ℂ) (dg (r s / ε * ε))) = _
      rw [cm_ratCast_dg, div_mul_cancel₀ _ h0.ne']
  have hD : ∀ s, ε ≤ r s → ∃ a : PlaneConfiguration K, a.1 = h s ∧ D s = mk a := fun s hs => by
    obtain ⟨a, ha, h⟩ := exists_fg_inr_Wm_eq_mk e hφ (x s) (r s) rfl (congrArg dg (max_eq_right hs))
    refine ⟨a, ha.trans (funext fun i => (if_neg fun h1 => ?_).symm), h⟩
    simp only [r, h1] at hs
    linarith
  refine ⟨_, ⟨fun s => if r s ≤ ε then A s else D s,
    Continuous.if_le Ac Dc rc continuous_const fun s hs => eq_of_exists_eq_mk (hA s hs.le) (hD s hs.ge)⟩, fun s => ?_, rfl⟩
  by_cases hs : r s ≤ ε
  · obtain ⟨a, ha, h⟩ := hA s hs
    exact ⟨a, ha, (if_pos hs).trans h⟩
  · obtain ⟨a, ha, h⟩ := hD s (le_of_not_ge hs)
    exact ⟨a, ha, (if_neg hs).trans h⟩

private theorem mem_paths_of_ray (e : El) {K : Type} [Finite K] {ρ : K ↪ ℚ} {φ : C(X Unit, X K)} (hφ : IsRationalMultipleMap ρ φ)
    (x : X Unit) (h1 : x.1.1 = I) (h2 : x.1.2 () = dg (1 / 2)) {δ : G (M K)} (hδ : Ray e ρ (1 / 2) δ) :
    δ ∈ P (fg .inr (e.Wm K (φ x))) (pt q0 ρ) := by
  obtain ⟨γ, hγ, rfl⟩ := hδ
  have a : γ 0 = fg .inr (e.Wm K (φ x)) := by
    refine eq_of_exists_eq_mk (hγ 0) ?_
    obtain ⟨a, ha, h⟩ := exists_fg_inr_Wm_eq_mk e hφ x _ h1 h2
    refine ⟨a, ha.trans (funext fun i => ?_), h⟩
    simp
  have b : γ 1 = pt q0 ρ := eq_of_exists_eq_mk (hγ 1) ⟨cf q0 ρ, funext fun i => (if_pos rfl).symm, rfl⟩
  rw [← a, ← b]
  exact cls_mem _

private theorem profinitePathMap_fg_ray (e : El) {K J : Type} (j : J ↪ K) {ρ : K ↪ ℚ} {ε : ℝ} {δ δ'}
    (hδ : Ray e ρ ε δ) (hδ' : Ray e (j.trans ρ) ε δ') : profinitePathMap (fg j) δ = δ' := by
  obtain ⟨γ, hγ, rfl⟩ := hδ
  obtain ⟨γ', hγ', rfl⟩ := hδ'
  rw [curveClass₂, curveClass₂, gmap_cls_eq_cls_map]
  exact cls_congr _ _ fun s => eq_of_exists_eq_mk (exists_fg_eq_mk j (hγ s)) (hγ' s)

private theorem fg_sb_Wm_eq_Wm (e : El) {K J : Type} [Finite K] [Finite J] (j : J ↪ K) {ρ : K ↪ ℚ} {φ φ'}
    (hφ : IsRationalMultipleMap ρ φ) (hφ' : IsRationalMultipleMap (j.trans ρ) φ') (x : X Unit) :
    fg (sb j) (e.Wm K (φ x)) = e.Wm J (φ' x) := by
  refine eq_of_exists_eq_mk (exists_fg_eq_mk (sb j) (e.cov.rep K (φ x))) ?_
  obtain ⟨a, ha, h⟩ := e.cov.rep J (φ' x)
  refine ⟨a, ha.trans (funext fun i => ?_), h⟩
  rcases i with k | i
  · change e.W (φ' x).1.1 (ep k) = e.W (φ x).1.1 (ep k)
    rw [(hφ x).1, (hφ' x).1]
  · change e.W (φ' x).1.1 ((φ' x).1.2 i) = e.W (φ x).1.1 ((φ x).1.2 (j i))
    rw [(hφ x).1, (hφ' x).1, (hφ x).2, (hφ' x).2]
    rfl

private theorem profinitePathMap_fg_inr_comm {K J : Type} (j : J ↪ K) (y : G (MM K)) :
    profinitePathMap (fg j) (profinitePathMap (fg .inr) y) = profinitePathMap (fg .inr) (profinitePathMap (fg (sb j)) y) := by
  rw [← profinitePathMap_comp, ← profinitePathMap_comp, ← fg_trans, ← fg_trans]
  rfl

private theorem tr_mv_eq_conj (B : Fam) {K : Type} (d δ g : G (M K)) :
    tr B (mv B d δ δ) (mv B d δ δ) g = δ * tr B d d (δ⁻¹ * g * δ) * δ⁻¹ := by
  simp only [tr, mv, map_mul, map_inv]
  group

theorem l20_of : UniformizationLemma20 := by
  intro l _ p0 rp ps bu m B f K _ ρ hρ
  have h1 : f.xs.1.1 = I := f.ht.1.1
  have h2 : f.xs.1.2 () = dg (1 / 2) := congrFun f.hx ()
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := (p0 f.toEl K ρ hρ).1
    obtain ⟨c, hc, -⟩ := rp m B f K ρ φ hρ hφ
    obtain ⟨d0, ⟨hd, ho⟩, -⟩ := (l.pu m B f.sys _ K .inr _ _ (f.Wm K (φ f.xs)) (f.Wm K (φ f.xs))).1 c
      (mem_Pi.1 hc.1.2.1)
    obtain ⟨δ, hδ⟩ := exists_ray_half bu f.toEl hφ
    exact ⟨_, φ, c, d0, δ, hφ, hc, mem_Pi.2 hd, ho, hδ, rfl⟩
  · rintro d ⟨φ, c, d0, δ, hφ, hc, hd, ho, hδ, rfl⟩
    have hm := mem_paths_of_ray f.toEl hφ f.xs h1 h2 hδ
    refine ⟨mem_Pi.2 (P.mul (P.mul hm (mem_Pi.1 hd)) (P.inv ((f.sys.bij K _ _).mapsTo hm))), ?_⟩
    rintro J _ j d' ⟨φ', c', d0', δ', hφ', hc', -, ho', hδ', rfl⟩ g hg
    obtain ⟨y, hy, hyg⟩ := l.b.up _ K .inr _ _ (P.mul (P.mul (P.inv hm) (mem_Pi.1 hg)) hm)
    have hy' : profinitePathMap (fg (sb j)) y ∈ ProfiniteFundamentalGroup (f.Wm J (φ' f.xs)) := by
      rw [← fg_sb_Wm_eq_Wm f.toEl j hφ hφ']
      exact mem_Pi.2 (P.map _ hy)
    have key : profinitePathMap (fg j) (tr B d0 d0 (δ⁻¹ * g * δ)) = tr B d0' d0' (profinitePathMap (fg j) (δ⁻¹ * g * δ)) := by
      rw [← hyg, ← ho y (mem_Pi.2 hy), profinitePathMap_fg_inr_comm, ps m B f K J j ρ φ φ' c c' hρ hφ hφ' hc hc' y (mem_Pi.2 hy),
        ho' _ hy', profinitePathMap_fg_inr_comm]
    rw [tr_mv_eq_conj, tr_mv_eq_conj, map_mul, map_mul, map_inv, key, map_mul, map_mul, map_inv,
      profinitePathMap_fg_ray f.toEl j hδ hδ']

end R
end PadicSections.GrothendieckTeichmullerTheory
