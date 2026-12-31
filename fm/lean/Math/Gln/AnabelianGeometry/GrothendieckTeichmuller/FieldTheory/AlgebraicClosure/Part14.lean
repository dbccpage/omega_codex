import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

private theorem ev_freeGenX {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (a b : H) : ev a b fx = a := by
  simp [ev, fx, Hat.lift_of]

private theorem ev_freeGenY {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (a b : H) : ev a b fy = b := by
  simp [ev, fy, Hat.lift_of]

private theorem freeProfinite_hom_ext {H : Type} [Group H] [TopologicalSpace H] [T2Space H] {f g : F2 →ₜ* H}
    (h0 : f fx = g fx) (h1 : f fy = g fy) : f = g := by
  have : f.toMonoidHom.comp Hat.of = g.toMonoidHom.comp Hat.of :=
    FreeGroup.ext_hom _ _ fun i => by
      fin_cases i
      · exact h0
      · exact h1
  exact DFunLike.ext' (Hat.ext f.continuous g.continuous fun x => DFunLike.congr_fun this x)

private def PuncturedLineConjugate (z : PuncturedLine a01) : PuncturedLine a01 :=
  ⟨starRingEnd ℂ z.1, by
    rintro ⟨i, hi⟩
    apply z.2
    refine ⟨i, ?_⟩
    have h := congrArg (starRingEnd ℂ) hi
    rw [Complex.conj_conj] at h
    rw [← h]
    fin_cases i <;> simp [a01]⟩

private def PuncturedLineConjEquiv : PuncturedLine a01 ≃ PuncturedLine a01 where
  toFun := PuncturedLineConjugate
  invFun := PuncturedLineConjugate
  left_inv z := Subtype.ext (Complex.conj_conj z.1)
  right_inv z := Subtype.ext (Complex.conj_conj z.1)

private def PuncturedLineConjMap : C(PuncturedLine a01, PuncturedLine a01) :=
  ⟨PuncturedLineConjugate, (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _⟩

private theorem conj_exp_two_pi_I_mul_eq (s : ℝ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * s)) =
      Complex.exp (2 * Real.pi * Complex.I * ((1 - s : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]
  have : 2 * Real.pi * Complex.I * ((1 - s : ℝ) : ℂ) =
      2 * Real.pi * Complex.I - 2 * Real.pi * Complex.I * s := by push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]


private theorem profinitePathMap_conj_fst_loop {b : PuncturedLine a01} {γ δ : Path b b} (hs : Std b γ δ) :
    profinitePathMap PuncturedLineConjMap (cls γ) = (cls γ)⁻¹ := by
  rw [gmap_cls_eq_cls_map, ← cls_symm]
  refine cls_congr _ _ fun s => Subtype.ext ?_
  change starRingEnd ℂ (γ s).1 = (γ (unitInterval.symm s)).1
  rw [(hs.2 s).1, (hs.2 (unitInterval.symm s)).1, map_div₀, map_ofNat, conj_exp_two_pi_I_mul_eq,
    unitInterval.coe_symm_eq]

private theorem profinitePathMap_conj_snd_loop {b : PuncturedLine a01} {γ δ : Path b b} (hs : Std b γ δ) :
    profinitePathMap PuncturedLineConjMap (cls δ) = (cls δ)⁻¹ := by
  rw [gmap_cls_eq_cls_map, ← cls_symm]
  refine cls_congr _ _ fun s => Subtype.ext ?_
  change starRingEnd ℂ (δ s).1 = (δ (unitInterval.symm s)).1
  rw [(hs.2 s).2, (hs.2 (unitInterval.symm s)).2, map_sub, map_one, map_div₀, map_ofNat, conj_exp_two_pi_I_mul_eq,
    unitInterval.coe_symm_eq]

theorem joinFourthImplication_holds : joinFourthImplication := by
  intro hF hV1 hV4 hG5 hK hJ2 hJ3 j π b γ δ hL hs
  obtain ⟨h0, h1⟩ := hJ3 j π b γ δ hL hs
  have hL' := hL
  obtain ⟨hstd, J, x, π0, hJ, hpi, ε, hε, hrel⟩ := hL'
  have hbij := (hF.2 b γ δ hstd).injOn
  refine ⟨hs, ?_, h0, h1, ?_⟩
  · rw [← hK J x π0 hpi]
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change π a = 1 ↔ π0 a = 1
    rw [hrel a, conj_eq_one_iff]
    constructor
    · intro h; rw [h, map_one]
    · intro h
      exact hbij (Set.mem_univ _) (Set.mem_univ _) (by rw [h, map_one])
  · intro σ hσ
    have hτ : ∀ c, (starRingAut : ℂ ≃+* ℂ) (j c) = j (σ c) := fun c => by rw [hσ]; rfl
    have hcj : ConjugateVarietyPair (starRingAut : ℂ ≃+* ℂ) PuncturedLineConjEquiv (LineFunctionAlgebra (Set.range a01.1)) (LineFunctionAlgebra (Set.range a01.1)) :=
      ⟨hV1 _ (Set.finite_range _), hV1 _ (Set.finite_range _),
        (hV4 starRingAut).1 _ _ PuncturedLineConjEquiv fun z => rfl⟩
    have hE : IsActionOnLine (starRingAut : ℂ ≃+* ℂ) PuncturedLineConjEquiv (profinitePathMap PuncturedLineConjMap) :=
      ⟨Set.finite_range _, fun z => rfl,
        hG5 _ _ _ PuncturedLineConjEquiv _ _ PuncturedLineConjMap hcj continuous_star fun z => rfl⟩
    refine hJ2 j π b γ δ σ starRingAut PuncturedLineConjEquiv (profinitePathMap PuncturedLineConjMap) (ev fx⁻¹ fy⁻¹) hL hs hτ hE
      ⟨1, P.one b, fun w => ?_⟩
    have key : (profinitePathMap PuncturedLineConjMap).comp (ev (cls γ) (cls δ)) =
        (ev (cls γ) (cls δ)).comp (ev fx⁻¹ fy⁻¹) := by
      refine freeProfinite_hom_ext ?_ ?_
      · change profinitePathMap PuncturedLineConjMap (ev (cls γ) (cls δ) fx) = ev (cls γ) (cls δ) (ev fx⁻¹ fy⁻¹ fx)
        rw [ev_freeGenX, ev_freeGenX, map_inv, ev_freeGenX, profinitePathMap_conj_fst_loop hstd]
      · change profinitePathMap PuncturedLineConjMap (ev (cls γ) (cls δ) fy) = ev (cls γ) (cls δ) (ev fx⁻¹ fy⁻¹ fy)
        rw [ev_freeGenY, ev_freeGenY, map_inv, ev_freeGenY, profinitePathMap_conj_snd_loop hstd]
    have hw := DFunLike.congr_fun key w
    rw [one_mul, inv_one, mul_one]
    exact hw

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
