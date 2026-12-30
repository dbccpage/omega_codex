import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticeParametrisation

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cell_subset_lineAddPowLattice {h : ℕ} (v : Lat p (Fin h)) (n : ℕ) {x : Lat p (Fin h)}
    (hx : x ∈ LineAddPowLattice p v n) : cell p n x ⊆ LineAddPowLattice p v n := by
  obtain ⟨u, w, rfl⟩ := hx
  intro y hy
  refine ⟨u, w + fun i => dv p n (y i - (u • v + (p : ℤ_[p]) ^ n • w) i), ?_⟩
  funext i
  have := eq_pow_mul_dv_of_norm_le p (hy i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linear_combination this

theorem isOpen_lineAddPowLattice {h : ℕ} (v : Lat p (Fin h)) (n : ℕ) : IsOpen (LineAddPowLattice p v n) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxx : x ∈ cell p n x := fun i => by simp
  exact Filter.mem_of_superset ((orb_cell_clopen p n x).isOpen.mem_nhds hxx)
    (cell_subset_lineAddPowLattice p v n hx)

theorem localConstruction_of_lineLatticeParametrization (hY : LineLatticeParametrization p) : AbsoluteGrothendieck.ScaledProcyclicMoments.S.LocalConstruction p := by
  intro F _ _ _ _ _ _ φ Q V h π c L hφ hVo hch hK hL n z' hn hz' hprim
  classical
  set v : Lat p (Fin h) := fun i => π i z' with hv
  obtain ⟨P, R, ΦY, hPimg, hRP, hPR, hRadd, hRcont, hMimg, hPΦ, hΦ1⟩ := hY h L v n hn hprim
  set πv : F → Lat p (Fin h) := fun x i => π i x with hπv
  have hadd : ∀ x ∈ V, ∀ y ∈ V, πv (x * y) = πv x + πv y := fun x hx y hy => by
    funext j; exact (hch.1 j).2 x hx y hy
  have hone : πv 1 = 0 := by funext j; exact isHom_map_one₂ p (hch.1 j)
  have hinv : ∀ x ∈ V, πv x⁻¹ = -πv x := fun x hx => by
    funext j; exact isHom_map_inv₃ p (hch.1 j) hx
  set T : MulAut F := φ ^ p ^ c with hTdef
  have hit : ∀ m : ℕ, ∀ x ∈ V, πv ((T ^ m) x) = (One p 2 L ^ m) (πv x) := by
    intro m
    induction m with
    | zero => intro x _; simp
    | succ m ih =>
      intro x hx
      rw [pow_succ, MulAut.mul_apply, ih (T x) ((hK x).mpr hx), pow_succ, Module.End.mul_apply]
      exact congrArg _ (hL x hx)
  have hΦeq : (φ ^ p ^ (n + c) : MulAut F) = T ^ (p ^ n) := by
    rw [hTdef, ← pow_mul, ← pow_add, add_comm]
  have hKΦ : Keeps (φ ^ p ^ (n + c) : MulAut F) V := by rw [hΦeq]; exact keeps_pow_of_keeps hK _
  have hπΦ : ∀ x ∈ V, πv ((φ ^ p ^ (n + c) : MulAut F) x) = (One p 2 L ^ p ^ n) (πv x) := by
    intro x hx; rw [hΦeq]; exact hit _ x hx
  let W : Subgroup F :=
    { carrier := {x | x ∈ V ∧ πv x ∈ LineAddPowLattice p v n}
      one_mem' := ⟨V.one_mem, ⟨0, 0, by rw [hone]; simp⟩⟩
      mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, by
        obtain ⟨u, w, hu⟩ := hx.2
        obtain ⟨u', w', hu'⟩ := hy.2
        refine ⟨u + u', w + w', ?_⟩
        rw [hadd x hx.1 y hy.1, hu, hu']
        module⟩
      inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, by
        obtain ⟨u, w, hu⟩ := hx.2
        refine ⟨-u, -w, ?_⟩
        rw [hinv x hx.1, hu]
        module⟩ }
  have hπcont : ContinuousOn πv (V : Set F) := continuousOn_pi.mpr fun i => (hch.1 i).1
  have hWo : IsOpen (W : Set F) := hπcont.isOpen_inter_preimage hVo (isOpen_lineAddPowLattice p v n)
  have hWV : ∀ x ∈ W, x ∈ V := fun x hx => hx.1
  set J : F → Lat p (Fin h) := fun x => R (πv x) with hJdef
  have hJ : ContinuousOn J (W : Set F) :=
    hRcont.comp (hπcont.mono fun x hx => hWV x hx) (fun x hx => hx.2)
  have hcellNN : ∀ x ∈ V, (πv x ∈ cell p n v ↔ z'⁻¹ * x ∈ NN p n V) := by
    intro x hx
    have hπ : πv (z'⁻¹ * x) = πv x - v := by
      rw [hadd _ (V.inv_mem hz') x hx, hinv z' hz']; simp [hv, hπv]; abel
    have hr : (0 : ℝ) ≤ (p : ℝ) ^ (-(n : ℤ)) := by positivity
    constructor
    · intro hc
      refine ⟨V.mul_mem (V.inv_mem hz') hx, fun lam hlam => ?_⟩
      obtain ⟨d, hd⟩ := hch.2.2 lam hlam
      rw [hd _ (V.mul_mem (V.inv_mem hz') hx)]
      refine padicInt_norm_sum_le p _ _ hr fun i _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
      have := congrFun hπ i
      simp only [hπv, Pi.sub_apply] at this
      rw [this]; exact hc i
    · intro hN i
      have h1 := hN.2 (π i) (hch.1 i)
      have := congrFun hπ i
      simp only [hπv, Pi.sub_apply] at this
      rw [this] at h1; exact h1
  refine ⟨W, hWo, h, J, hJ, P, ΦY, fun x hx => hx.1, fun x hx y hy => ?_, fun x hx => hPR _ hx.2,
    fun y => hPimg y, fun u w => ⟨R (u • v + (p : ℤ_[p]) ^ n • w), hPR _ ⟨u, w, rfl⟩⟩, ?_,
    fun x hx => ?_, hPΦ, hΦ1, ?_⟩
  · show R (πv (x * y)) = R (πv x) + R (πv y)
    rw [hadd x hx.1 y hy.1]
    exact hRadd _ hx.2 _ hy.2
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      have hx := (hKΦ x).mp h1
      refine ⟨hx, ?_⟩
      rw [hπΦ x hx] at h2
      exact (hMimg _).mpr h2
    · rintro ⟨h1, h2⟩
      refine ⟨(hKΦ x).mpr h1, ?_⟩
      rw [hπΦ x h1]
      exact (hMimg _).mp h2
  · show R (πv ((φ ^ p ^ (n + c) : MulAut F) x)) = ΦY (R (πv x))
    rw [hπΦ x hx.1, ← hRP (ΦY (R (πv x))), hPΦ, hPR _ hx.2]
  · intro f hf hvan
    have hPc : Continuous P := by
      have : (P : Lat p (Fin h) → Lat p (Fin h)) =
          fun y => ∑ i, y i • P (fun j => if i = j then 1 else 0) :=
        funext (LinearMap.pi_apply_eq_sum_univ P)
      rw [this]
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
    let g0 : LocallyConstant (Lat p (Fin h)) ℂ_[p] :=
      LocallyConstant.charFn ℂ_[p] ((orb_cell_clopen p n v).preimage hPc)
    have hg0 : IsInd p g0 {y | P y ∈ cell p n v} := fun y => by
      simp only [g0, LocallyConstant.coe_charFn, Set.indicator_apply]
      constructor
      · intro hy; rw [if_pos (show y ∈ ⇑P ⁻¹' cell p n v from hy)]; rfl
      · intro hy; rw [if_neg (show y ∉ ⇑P ⁻¹' cell p n v from hy)]
    have h0 := mass_eq_zero_of_level_one_cells p (latticePushforward p Q W hWo J hJ) g0 _ hg0 hvan
    have hpf : pullbackExtendZero p W hWo J hJ g0 = f := by
      ext x
      rw [pullbackExtendZero_apply]
      by_cases hx : x ∈ W
      · rw [if_pos hx]
        have hPJ : P (J x) = πv x := hPR _ hx.2
        by_cases hc : πv x ∈ cell p n v
        · rw [(hg0 _).1 (show P (J x) ∈ cell p n v by rw [hPJ]; exact hc),
            (hf x).1 ((hcellNN x hx.1).mp hc)]
        · rw [(hg0 _).2 (fun h1 => hc (by rw [← hPJ]; exact h1)),
            (hf x).2 (fun h1 => hc ((hcellNN x hx.1).mpr h1))]
      · rw [if_neg hx]
        refine ((hf x).2 fun hN => hx ?_).symm
        have hxV : x ∈ V := by
          have := V.mul_mem hz' hN.1
          simpa using this
        refine ⟨hxV, cell_subset_lineAddPowLattice p v n ⟨1, 0, by simp⟩ ((hcellNN x hxV).mpr hN)⟩
    rw [latticePushforward_apply, hpf] at h0
    have : Finite (F ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
    have hi : (W.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
    exact (mul_eq_zero.mp h0).resolve_left hi

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
