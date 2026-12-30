import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.DivisionPart01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem isDeckRelated_target_unique {K : Type} {z a b : X K} {g : SL(2, ℤ)} {s : K → ℤˣ} {T : K → Fin 2 → ℤ}
    (h : IsDeckRelated z a g s T) (h' : IsDeckRelated z b g s T) : a = b := by
  apply Subtype.ext
  apply Prod.ext
  · exact smul_left_cancel g (h.2.1.symm.trans h'.2.1)
  · funext i
    rw [h.2.2 i, h'.2.2 i]

private theorem scaled_of_scaled_base {K : Type} (L : ℕ) {z z' a a' z0 z0' a0 a0' : X K} {g : SL(2, ℤ)}
    {s : K → ℤˣ} {T T' : K → Fin 2 → ℤ} (h : IsDeckRelated z a g s T) (h' : IsDeckRelated z' a' g s T')
    (h0 : IsDeckRelated z0 a0 g s T) (h0' : IsDeckRelated z0' a0' g s T')
    (hz : z.1.1 = z'.1.1 ∧ z.1.2 = (L : ℝ) • z'.1.2)
    (hz0 : z0.1.2 = (L : ℝ) • z0'.1.2) (ha0 : a0.1.2 = (L : ℝ) • a0'.1.2) :
    a.1.1 = a'.1.1 ∧ a.1.2 = (L : ℝ) • a'.1.2 := by
  refine ⟨smul_left_cancel g (h.2.1.symm.trans (hz.1.trans h'.2.1)), ?_⟩
  funext i k
  have e1 := congrFun (h.2.2 i) k
  have e2 := congrFun (h'.2.2 i) k
  have e3 := congrFun (h0.2.2 i) k
  have e4 := congrFun (h0'.2.2 i) k
  have e5 := congrFun (congrFun ha0 i) k
  have e60 := congrFun (congrFun hz.2 i) 0
  have e61 := congrFun (congrFun hz.2 i) 1
  have e70 := congrFun (congrFun hz0 i) 0
  have e71 := congrFun (congrFun hz0 i) 1
  simp only [rm, vecMul, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.map_apply] at e1 e2 e3 e4 e5 e60 e61 e70 e71 ⊢
  linear_combination e1 - (L : ℝ) * e2 - e3 + (L : ℝ) * e4 + e5 +
    (((s i : ℤ) : ℝ) * ((g.1 0 k : ℤ) : ℝ)) * (e60 - e70) +
    (((s i : ℤ) : ℝ) * ((g.1 1 k : ℤ) : ℝ)) * (e61 - e71)

private theorem ucls_path_refl {A : Type} [TopologicalSpace A] (a : A) : discretePathClass (Path.refl a) = 1 := by
  have h1 := ucls_path_trans (Path.refl a) (Path.refl a)
  have h2 : discretePathClass ((Path.refl a).trans (Path.refl a)) = discretePathClass (Path.refl a) :=
    ucls_eq_of_homotopic ⟨Path.Homotopy.transRefl _⟩
  rw [h2] at h1
  exact (mul_eq_left.mp h1.symm)

private theorem cls_refl_eq_one {A : Type} [TopologicalSpace A] (a : A) : cls (Path.refl a) = 1 := by
  unfold cls; rw [ucls_path_refl, map_one]

private theorem cls_trans_eq_mul {A : Type} [TopologicalSpace A] {a b c : A} (p : Path a b)
    (q : Path b c) : cls (p.trans q) = cls q * cls p := by
  unfold cls; rw [ucls_path_trans, map_mul]

private theorem cls_symm_eq_inv {A : Type} [TopologicalSpace A] {a b : A} (p : Path a b) :
    cls p.symm = (cls p)⁻¹ := by
  have h1 := cls_trans_eq_mul p p.symm
  have h2 : cls (p.trans p.symm) = cls (Path.refl a) := by
    unfold cls; rw [ucls_eq_of_homotopic ⟨Path.Homotopy.reflTransSymm p⟩]
  rw [h2, cls_refl_eq_one] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

private def gaugeGroupPairSet (e : El) {K : Type} [Finite K] (L : ℕ) (x x' : X K) : Set (G (MM K) × G (MM K)) :=
  {q | ∃ (y y' : X K) (p : Path x y) (p' : Path x' y'),
    (∀ s, (p s).1.1 = (p' s).1.1 ∧ (p s).1.2 = (L : ℝ) • (p' s).1.2) ∧ e.Wm K y' = e.Wm K x' ∧
      q = (e.w (cls p), e.w (cls p'))}

private theorem valueClass_map_of_comp_eq (e : El) {K : Type} [Finite K] (k : C(X K, X K))
    (hk : (e.Wm K).comp k = e.Wm K) {a b c : X K} (p : Path a b) (hc : c = k a) :
    e.w (cls ((p.map k.continuous).cast hc rfl)) = e.w (cls p) := by
  unfold El.w
  rw [gmap_cls_eq_cls_map₂, gmap_cls_eq_cls_map₂]
  exact l3_cls_eq _ _ fun s => congrFun (congrArg DFunLike.coe hk) (p s)

private def gaugeGroupPairSubgroup (e : El) {K : Type} [Finite K] (hK0 : K0) (L : ℕ) (x x' : X K)
    (hx1 : x.1.1 = x'.1.1) (hx2 : x.1.2 = (L : ℝ) • x'.1.2) : Subgroup (G (MM K) × G (MM K)) where
  carrier := gaugeGroupPairSet e L x x'
  one_mem' := ⟨x, x', Path.refl x, Path.refl x', fun _ => ⟨hx1, hx2⟩, rfl, by
    simp only [El.w, cls_refl_eq_one, map_one]; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨y1, y1', p1, p1', hp1, hw1, rfl⟩ ⟨y2, y2', p2, p2', hp2, hw2, rfl⟩
    have hy2 := hp2 1
    rw [p2.target, p2'.target] at hy2
    obtain ⟨g, s, t, hd'⟩ := (e.cov.fib K x' y2').1 hw2.symm
    have hd := isDeckRelated_scaled L hx1 hx2 hy2.1 hy2.2 hd'
    obtain ⟨k, hk, hkW⟩ := (hK0 e K).1 g s (fun i j => (L : ℤ) * t i j) hd.1
    obtain ⟨k', hk', hkW'⟩ := (hK0 e K).1 g s t hd'.1
    have hkx : y2 = k x := isDeckRelated_target_unique hd (hk x)
    have hkx' : y2' = k' x' := isDeckRelated_target_unique hd' (hk' x')
    have ha0 : (k x).1.2 = (L : ℝ) • (k' x').1.2 := by rw [← hkx, ← hkx']; exact hy2.2
    refine ⟨k y1, k' y1', p2.trans ((p1.map k.continuous).cast hkx rfl),
      p2'.trans ((p1'.map k'.continuous).cast hkx' rfl), fun r => ?_, ?_, ?_⟩
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hp2 _
      · exact scaled_of_scaled_base L (hk _) (hk' _) (hk x) (hk' x') (hp1 _) hx2 ha0
    · exact (congrFun (congrArg DFunLike.coe hkW') y1').trans hw1
    · have m1 := valueClass_map_of_comp_eq e k hkW p1 hkx
      have m1' := valueClass_map_of_comp_eq e k' hkW' p1' hkx'
      simp only [El.w] at m1 m1' ⊢
      rw [cls_trans_eq_mul, cls_trans_eq_mul, map_mul, map_mul, m1, m1']
      rfl
  inv_mem' := by
    rintro _ ⟨y, y', p, p', hp, hw, rfl⟩
    have hy := hp 1
    rw [p.target, p'.target] at hy
    obtain ⟨g, s, t, hd'⟩ := (e.cov.fib K x' y').1 hw.symm
    have hd := isDeckRelated_scaled L hx1 hx2 hy.1 hy.2 hd'
    have hi := (hK0 e K).2.2.1 x y _ _ _ hd
    have hi' := (hK0 e K).2.2.1 x' y' _ _ _ hd'
    obtain ⟨k, hk, hkW⟩ := (hK0 e K).1 _ _ _ hi.1
    obtain ⟨k', hk', hkW'⟩ := (hK0 e K).1 _ _ _ hi'.1
    have hkx : x = k y := isDeckRelated_target_unique hi (hk y)
    have hkx' : x' = k' y' := isDeckRelated_target_unique hi' (hk' y')
    have ha0 : (k y).1.2 = (L : ℝ) • (k' y').1.2 := by rw [← hkx, ← hkx']; exact hx2
    refine ⟨k x, k' x', (p.symm.map k.continuous).cast hkx rfl,
      (p'.symm.map k'.continuous).cast hkx' rfl, fun r => ?_, ?_, ?_⟩
    · exact scaled_of_scaled_base L (hk _) (hk' _) (hk y) (hk' y') (hp _) hy.2 ha0
    · exact congrFun (congrArg DFunLike.coe hkW') x'
    · have m1 := valueClass_map_of_comp_eq e k hkW p.symm hkx
      have m1' := valueClass_map_of_comp_eq e k' hkW' p'.symm hkx'
      simp only [El.w] at m1 m1' ⊢
      rw [m1, m1', cls_symm_eq_inv, cls_symm_eq_inv, map_inv, map_inv]
      rfl

theorem ql0_of_lib_k0 (l : BaseFacts) (hK0 : K0) : DivisionClosedGroup := by
  intro e K _ L x x' hsc
  obtain ⟨hL, hx1, hx2⟩ := hsc
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  refine ⟨⟨⟨fun z => ⟨(z.1.1, (1 / (L : ℝ)) • z.1.2), Ok_of_natCast_smul L ?_⟩, ?_⟩, fun z => ⟨hL, rfl, ?_⟩⟩,
    ⟨(gaugeGroupPairSubgroup e hK0 L x x' hx1 hx2).topologicalClosure, ?_⟩, fun q hq => ?_⟩
  · rw [smul_smul, mul_one_div_cancel hL0, one_smul]
    exact z.2
  · exact Continuous.subtype_mk (by fun_prop) _
  · show z.1.2 = (L : ℝ) • ((1 / (L : ℝ)) • z.1.2)
    rw [smul_smul, mul_one_div_cancel hL0, one_smul]
  · rw [Subgroup.topologicalClosure_coe]
    rfl
  · have h := l3_all e K L x x' hx1 hx2 q hq
    have hc : (L • (1 : M2)) = (L : ProfiniteIntegerRing₂) • 1 := (Nat.cast_smul_eq_nsmul ProfiniteIntegerRing₂ L 1).symm
    refine ⟨h.1, h.2.1, h.2.2.1, fun i => ?_⟩
    rw [hc]
    exact h.2.2.2 i

end PadicSections.GrothendieckTeichmullerTheory.R
