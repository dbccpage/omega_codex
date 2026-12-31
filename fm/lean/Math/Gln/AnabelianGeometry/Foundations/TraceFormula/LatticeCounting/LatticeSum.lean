import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeInclusion
noncomputable section
open Classical Matrix Polynomial Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ}

theorem finsum_comp_injective_of_support_subset_range {A B M : Type} [AddCommMonoid M] {ι : A → B} (h : Injective ι) (F : B → M) (hF : ∀ b, F b ≠ 0 → b ∈ Set.range ι) :
    ∑ᶠ a, F (ι a) = ∑ᶠ b, F b := by
  rw [← finsum_mem_range h, ← finsum_mem_univ F]
  exact finsum_mem_inter_support_eq _ _ _ (Set.ext fun b => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨hF b h.2, h.2⟩⟩)

theorem exists_local_addChar_frame₂ [Finite ka] (hF : B.IsFunField ka K) (V : P ka K) (π : Kˣ) (hπ : B.IsUnif V (π : K)) :
    ∃ ψ : AddChar K ℂ, Lo.Fr V.1 π ψ := by
  have hn : (π : K)⁻¹ ∉ V.ring := fun h => by
    have := (V.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (valuation_unif_pos₃ hπ)] at this
    exact hπ.1.not_ge this
  obtain ⟨l, h1, h2⟩ := V.ring.exists_le_ker_of_notMem hn
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive ka h1)
  refine ⟨(AddChar.FiniteField.primitiveChar_to_Complex ka).compAddMonoidHom l.toAddMonoidHom, ?_, hπ.1,
    fun y hy => (IdeleDivisorExistence.ord_ex hF V y hy).imp fun n h => h _ hπ, inferInstance, fun y hy => ?_, algebraMap ka K a, V.2.1 a, ?_⟩
  · exact Nat.finite_of_card_ne_zero (by
      rw [FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg (CharP.char_is_prime ka (ringChar ka)) hF V]; exact pow_ne_zero _ Nat.card_pos.ne')
  · have : l y = 0 := h2 hy
    simp [this]
  · rw [div_eq_mul_inv, ← Algebra.smul_def]
    simpa [mul_comm] using ha

theorem latticeSum_of_moebius_inversion : E0 → ClosureApproximationDescent → TwistedClassNorms → SymmetricFunctionAlgebra.PosetMoebiusVanishing → MoebiusInversionSemilinear → OnePlaceLegFormula → LF := by
  intro h0 _ _ hFL hM hLV ka K _ _ _ X Om _ _ k hX hk x γ δ V j j₀ hj₀ hP hd hV hj s f v Y π hs hY ⟨hπ1, hπ2, c₀, hc₀, hc₀', hv⟩ hfin
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  have := hX.1
  have hu := H.H.up V hV
  have hp := valuation_unif_pos₃ hu
  let ϖ : X.Lˣ := Units.mk0 _ (ne_zero_of_isUnif₁₂ hu)
  obtain ⟨φ, hφ⟩ := exists_addEquiv_eq_semilinear_iterate δ (Nat.gcd X.n x.deg)
  obtain ⟨r, hr⟩ := exists_iterate_eq_io_mulVec H hP hφ
  obtain ⟨h1, e, he⟩ := hLV ka K X Om k hX hk x γ δ V j j₀ hj₀ hP hd hV hj ϖ φ hu hφ
  obtain ⟨ψ, hψ⟩ := exists_local_addChar_frame₂ hX.2.2.1 V ϖ hu
  obtain ⟨hM1, hM2⟩ := hM X.L V.1 ϖ ℂ ψ k hψ (X.θ ^ Nat.gcd X.n x.deg).toRingEquiv φ (theta_pow_gcd_mem_iff H)
    fun a w => by rw [hφ, hφ]; exact semilinear_iterate_smul _ _ _
  have hL : ∀ c, (e c).1 = ColumnLattice V c.1.out := fun c => Submodule.ext (he c).1
  have hγ := io_mem_zc hP
  have hmu : ∀ L' L, Lo.mu V.1 ϖ φ L' L ≠ 0 → L'.1 ≤ L.1 ∧ ∀ w ∈ L.1, φ w ∈ L'.1 ∧ (ϖ : X.L) • w ∈ L'.1 := fun L' L h => by
    rw [Lo.mu, ne_eq, ite_eq_right_iff, Classical.not_imp] at h; exact h.1
  have hn : ∀ c' c, Lo.mu V.1 ϖ φ (e c') (e c) ≠ 0 → (c'.1 ∈ Y ↔ c.1 ∈ Y) := fun c' c h => by
    obtain ⟨h2, h3⟩ := hmu _ _ h
    have h2 : IsLatticeLE (io X γ ^ 0 • c'.1) c.1 := by rw [pow_zero, one_smul]; exact ((he c).2.2.1 c').1 h2
    have h3 : IsLatticeLE (io X γ ^ 1 • c.1) c'.1 := by
      rw [pow_one, isLatticeLE_smul_iff_mulVec_mem_columnLattice H hγ c'.2 c.2, ← hL, ← hL]
      intro w hw
      rw [← hr]
      exact Set.MapsTo.iterate (f := φ) (s := ((e c').1 : Set (Fin k → X.L))) (fun y hy => (e c').2.2.2 y hy) r (h3 w hw).1
    obtain ⟨d, rfl, h4, -⟩ := hY
    exact ⟨fun h => mem_latticeClass_of_isLatticeLE_pow (latticeLE_smul_left_iff.2 h4) h h3 h2, fun h => mem_latticeClass_of_isLatticeLE_pow (latticeLE_smul_left_iff.2 h4) h h2 h3⟩
  let PP := {c // c ∈ Y ∧ InLegSupport X x δ V c}
  let ι : PP → Lo.Lat V.1 φ := fun c => e ⟨c.1, c.2.2⟩
  have hι : Injective ι := fun c c' h => Subtype.ext (congrArg (·.1) (e.injective h))
  have r1 : ∀ c L, Lo.mu V.1 ϖ φ L (ι c) ≠ 0 → L ∈ Set.range ι := fun c L h => by
    obtain ⟨d, rfl⟩ := e.surjective L
    exact ⟨⟨d, (hn _ _ h).2 c.2.1, d.2⟩, rfl⟩
  have r2 : ∀ c L, Lo.mu V.1 ϖ φ (ι c) L ≠ 0 → L ∈ Set.range ι := fun c L h => by
    obtain ⟨d, rfl⟩ := e.surjective L
    exact ⟨⟨d, (hn _ _ h).1 c.2.1, d.2⟩, rfl⟩
  let _ : PartialOrder PP := PartialOrder.lift (fun c => (ι c).1) (Subtype.val_injective.comp hι)
  let _ : AddAction (Fin s → ℤ) PP :=
    { vadd := fun a c => ⟨π (.ofAdd a) • c.1, (hπ1 (.ofAdd a)).le (Set.smul_mem_smul_set c.2.1), sp_smul_of_mem_zc H (π _).2 c.2.2⟩
      zero_vadd := fun c => Subtype.ext (show π 1 • c.1 = c.1 by rw [map_one, one_smul])
      add_vadd := fun a b c => Subtype.ext (show π (.ofAdd a * .ofAdd b) • c.1 = π _ • π _ • c.1 by rw [map_mul, mul_smul]) }
  have hle : ∀ c' c : PP, c' ≤ c ↔ IsLatticeLE c'.1 c.1 := fun c' c => (he ⟨c.1, c.2.2⟩).2.2.1 _
  have hle' : ∀ (a : Fin s → ℤ) (c' c : PP), a +ᵥ c' ≤ a +ᵥ c ↔ c' ≤ c := fun a c' c => by
    rw [hle, hle]; exact isLatticeLE_smul_iff
  choose ell hell using fun c : PP => IdeleDivisorExistence.ord_ex hX.2.2.1 V _ (Matrix.isUnits_det_units c.1.out).ne_zero
  have hlen : ∀ c' c : PP, c' ≤ c → ((Module.length V.1 ((ι c).1 ⧸ (ι c').1.submoduleOf (ι c).1)).toNat : ℤ) = ell c' - ell c :=
    fun c' c h => by
    simp only [ι]
    rw [hL, hL]
    refine length_columnLattice_quotient_eq hX.2.2.1 hu ((hle _ _).1 h V hV) _ ?_
    rw [zpow_sub₀ hp.ne', ← hell _ _ hu, ← hell _ _ hu, eq_div_iff (by rw [hell _ _ hu]; exact zpow_ne_zero _ hp.ne'), mul_comm,
      ← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left]
  have hea : ∀ (a : Fin s → ℤ) (c : PP), ell (a +ᵥ c) = ell c + ∑ i, (f i : ℤ) * a i := fun a c => by
    refine zpow_right_injective₀ hp hu.1.ne ?_
    have h2 := valuation_det_eq_one_of_mem_kx (mem_level_zero_iff_forall_over.1 (inv_mul_out_mem_level_zero (x := x) ((π (.ofAdd a)).1 * c.1.out)) V hV)
    have h3 := hπ2 (.ofAdd a) _ hu
    simp only [toAdd_ofAdd] at h3
    show _ ^ _ = _ ^ _
    rw [add_comm, zpow_add₀ hp.ne', ← h3, ← hell _ _ hu, ← hell _ _ hu, ← map_mul, ← det_mul, ← Units.val_mul,
      ← mul_one (V.1.valuation ((π (.ofAdd a)).1 * c.1.out).val.det), ← h2, ← map_mul, ← det_mul, ← Units.val_mul, mul_inv_cancel_left, ← smul_coset_eq_mul_out]
    rfl
  have hv' : ∀ (a : Fin s → ℤ) (c : PP), c ≤ a +ᵥ (⟨c₀, hc₀, hc₀'⟩ : PP) ↔ a ≤ v c.1 := fun a c =>
    (hle _ _).trans (latticeLE_smul_right_iff.trans (hv _ c.2.1 c.2.2 (.ofAdd a)))
  have hfin' : {c : PP | v c.1 = 0}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun c hc => ⟨c.2.1, c.2.2, hc⟩
  have key := hFL s PP (fun c' c => Lo.mu V.1 ϖ φ (ι c') (ι c)) (fun c => v c.1) ell (fun i => f i) ⟨c₀, hc₀, hc₀'⟩ hs ?_
    (fun a c => ⟨eq_of_forall_le_iff fun b => ?_, hea a c⟩) hv' hfin' (fun _ _ h => (hmu _ _ h).1) (fun c => ?_) (fun c' c h => ?_)
  · have e1 : ∀ c : PP, (lo X x 0 δ (lg X x V j) c.1 : Om) =
        ((-∑ᶠ c', Lo.mu V.1 ϖ φ (ι c') (ι c) * (ell c' - ell c) : ℤ) : Om) := fun c => by
      rw [(he ⟨c.1, c.2.2⟩).2.2.2, ← finsum_comp_injective_of_support_subset_range hι _ fun L h => r1 c L (left_ne_zero_of_mul h)]
      congr 2
      refine finsum_congr fun c' => ?_
      by_cases h : Lo.mu V.1 ϖ φ (ι c') (ι c) = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hlen c' c (hmu _ _ h).1]
    rw [← finsum_comp_injective_of_support_subset_range (Subtype.val_injective (p := fun c => c ∈ Y ∧ InLegSupport X x δ V c))]
    · have e2 : ∑ᶠ (c : PP) (_ : c.1 ∈ Y ∧ v c.1 = 0), (lo X x 0 δ (lg X x V j) c.1 : Om) =
          ∑ᶠ c ∈ {c : PP | v c.1 = 0}, (lo X x 0 δ (lg X x V j) c.1 : Om) :=
        finsum_congr fun c => finsum_congr_Prop (by simp [c.2.1]) fun _ => rfl
      have e3 := finsum_mem_eq_finite_toFinset_sum (fun c => ∑ᶠ c', Lo.mu V.1 ϖ φ (ι c') (ι c) * (ell c' - ell c)) hfin'
      have e4 := congrArg (Int.cast : ℤ → Om) ((congrArg Neg.neg e3).symm.trans key)
      rw [e2, finsum_mem_eq_finite_toFinset_sum _ hfin', Finset.sum_congr rfl fun c _ => e1 c]
      rw [← Finset.sum_neg_distrib, Int.cast_sum] at e4
      rw [e4]; simp
    · intro c h
      rw [finsum_eq_if, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact ⟨⟨c, h.1.1, (h1 c).1 h.2⟩, rfl⟩
  · intro a c' c
    have m : ∀ (c : PP) w, (π (.ofAdd a)).1.val *ᵥ w ∈ (ι (a +ᵥ c)).1 ↔ w ∈ (ι c).1 := fun c w => by
      simp only [ι]; rw [hL, hL]; exact mulVec_mem_columnLattice_smul_out_iff hV
    refine ite_congr (propext (and_congr (hle' a c' c) ?_)) (fun h => ?_) fun _ => rfl
    · rw [(Matrix.mulVec_surjective_iff_isUnit.2 (π (.ofAdd a)).1.isUnit).forall]
      refine forall_congr' fun w => ?_
      rw [hφ, iterate_mulVec_theta_comm_of_mem_zc (π _).2, ← mulVec_smul, m, m, m, hφ]
    · have := hlen _ _ ((hle' a c' c).2 h.1)
      rw [hea, hea, add_sub_add_right_eq_sub, ← hlen _ _ h.1] at this
      rw [Nat.cast_injective this]
  · rw [← hv', ← sub_le_iff_le_add', ← hv', ← hle' a c, vadd_vadd, add_sub_cancel]
  · obtain ⟨a1, a2, a3, a4⟩ := hM1 (ι c) (he _).2.1
    exact ⟨a1.preimage hι.injOn, a2.preimage hι.injOn, (finsum_comp_injective_of_support_subset_range hι _ (r1 c)).trans a3, (finsum_comp_injective_of_support_subset_range hι _ (r2 c)).trans a4⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, IsLatticeLE (io X γ ^ N • c.1) c'.1 := by
      obtain ⟨d, rfl, -⟩ := hY
      exact exists_pow_smul_latticeLE_of_mem_class c.2.1 c'.2.1
    have := hM2 (ι c') (ι c) ((r + 1) * N) h fun w hw => by
      have e1 : ∀ N, (φ^[r + 1])^[N] w = (io X γ ^ N).val *ᵥ w := fun N => by
        induction N with
        | zero => simp
        | succ N ih => rw [iterate_succ_apply' _ N, ih, hr, mulVec_mulVec, pow_succ']; rfl
      rw [iterate_mul, e1]
      simp only [ι] at hw ⊢
      rw [hL] at hw ⊢
      exact mulVec_mem_columnLattice_of_latticeLE hV hN w hw
    rw [← finsum_comp_injective_of_support_subset_range hι _ fun L h => r2 c' L fun h' => h (by simp [h'])] at this
    exact this.trans (by simp [hι.eq_iff])
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
