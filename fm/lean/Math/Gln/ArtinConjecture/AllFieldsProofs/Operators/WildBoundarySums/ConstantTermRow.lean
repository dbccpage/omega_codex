import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.ConstantTermRowLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped Weak
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  (F : Model 𝔈 L) (s : Bool) {a b : ℕ} [NeZero a] [NeZero b]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [Algebra (Witt p) Λ]
  [CommRing A] [Algebra Λ A] [Algebra ℤ_[p] A] (𝔟 : Bd Λ A L) {χ : Lˣ →* Aˣ} (hχ : ∀ u : Lˣ, ‖u.val‖ = 1 → χ u = 𝔟.char u)
  {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : L, IsPrimitiveRoot ζ p)

include hχ in
theorem twist_cen (N : ℕ) (z : (Z2 p)ˣ) : 𝔟.char (ArtinSoluble.L.Vec.cen N F z).det / χ (ArtinSoluble.L.Vec.cen N F z).det = 1 := by
  rw [hχ _ ?_, div_self']
  have : (Matrix.GeneralLinearGroup.det (ArtinSoluble.L.Vec.cen N F z)).val = (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers F z.val) ^ N := by
    show (algebraMap L (Matrix (Fin N) (Fin N) L) (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers F z.val)).det = _
    rw [Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [this, norm_pow, ArtinSoluble.L.Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers F z, one_pow]

include hχ Q root

theorem formalSum_constantTerm_row {β : Pole p (F.Idx a) × Pole p (F.Idx b)} {D : Pole p (F.Idx (a + b)) → Witt p} (hD : IsRow F s β D)
    {f : GL (Fin (a + b)) L → A} (hf : ArtinSoluble.L.Loc.IsCc f) (inv : RadInv f) :
    FSum Λ (fun α => algebraMap _ Λ (D α) • 𝔟.mu F s χ f α)
      (ArtinAllFields.Cx.integ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) fun z => 𝔟.mu F s χ (fun l₁ => 𝔟.mu F s χ (fun l₂ =>
        let l := (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂)
        cyc l.2.val.det ^ a • cosetSum (radInt L a b) fun m => f (rad m * levi l)) β.2) β.1) := by
  set h : GL (Fin (a + b)) L → A := fun g => ↑(𝔟.char g.det / χ g.det) • f g with hh
  have sh : ArtinAllFields.Cx.Lc.IsSch Set.univ h := ArtinAllFieldsProofs.FiniteSubmoduleSum.isSchwartz_twist 𝔟 hχ hf
  have hinv : ∀ m ∈ radInt L a b, ∀ g, h (rad m * g) = h g := fun m hm g => by
    simp only [hh, map_mul, det_rad, one_mul, inv m hm g]
  obtain ⟨e, pe, le⟩ := p_nil 𝔟
  have κ := isKappa F s a b 𝔟.S 𝔟.Λ₀ Q root
  set R := sh.finite.toFinset.erase 0 with hR
  let f' : A → GL (Fin (a + b)) L → ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E := fun w x => if x ∈ h ⁻¹' {w} then 1 else 0
  have test : ∀ w ∈ R, ArtinAllFields.Kron.IsTest Set.univ (h ⁻¹' {w}) := fun w m => sh.fibre (Finset.ne_of_mem_erase m)
  have isSchwartz_ft' : ∀ w ∈ R, ArtinAllFields.Cx.Lc.IsSch Set.univ (f' w) := fun w m => ArtinAllFields.Cx.Lc.IsSch.ite (test w m) 1
  have finv : ∀ w, RadInv (f' w) := fun w m hm g => by simp only [f', Set.mem_preimage, Set.mem_singleton_iff, hinv m hm g]
  let V : A → ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E := fun w => adic (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (kappa F s a b 𝔟.S 𝔟.Λ₀) fun z =>
    mu F s 𝔟.S 𝔟.Λ₀ (fun l₁ => mu F s 𝔟.S 𝔟.Λ₀ (fun l₂ => cterm (f' w) (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂)) β.2) β.1
  have each : ∀ w ∈ R, FSum Λ (fun α => algebraMap (Witt p) Λ (D α) • (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s α (h ⁻¹' {w}) • w)) (𝔟.φ (V w) * w) := by
    intro w m
    have W := κ.eq β D hD (f' w) (IsCont.of_isSchwartz (isSchwartz_ft' w m)) (finv w)
    have := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_linear (ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_map_of_wSum 𝔟 W) (LinearMap.mulRight Λ w)
    refine ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ this fun α => ?_
    rw [ArtinAllFieldsProofs.FiniteSubmoduleSum.bd_witt, mu, adic_ite ((isMeas F s (a + b) 𝔟.S 𝔟.Λ₀).dist α) (test w m), mul_one, LinearMap.mulRight_apply]
    simp only [ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas, Function.comp_apply, smul_eq_mul, Algebra.smul_def, mul_assoc]
  have total := ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_finset_sum₃ R each
  have lhs : ∀ α, algebraMap (Witt p) Λ (D α) • 𝔟.mu F s χ f α =
      ∑ w ∈ R, algebraMap (Witt p) Λ (D α) • (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s α (h ⁻¹' {w}) • w) := by
    intro α
    rw [← Finset.smul_sum, ArtinAllFieldsProofs.FiniteSubmoduleSum.mu_eq_integral_boundaryMeasure]
    refine congrArg _ ((sh.integ_eq (ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s α).empty).trans ?_)
    rw [hR, Finset.sum_erase _ (by simp)]
  have key : ∑ w ∈ R, 𝔟.φ (V w) * w = ArtinAllFields.Cx.integ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) fun z => 𝔟.mu F s χ (fun l₁ => 𝔟.mu F s χ (fun l₂ =>
        let l := (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂)
        cyc l.2.val.det ^ a • cosetSum (radInt L a b) fun m => f (rad m * levi l)) β.2) β.1 := by
    have dκ : ArtinAllFields.Kron.IsDist Set.univ (kappa F s a b 𝔟.S 𝔟.Λ₀) := κ.dist
    have dκφ : ArtinAllFields.Kron.IsDist Set.univ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) := dκ.map 𝔟.φ.toAddMonoidHom
    have d1 := ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s β.1
    have d2 := ArtinAllFieldsProofs.FiniteSubmoduleSum.dist_bdMeas 𝔟 F s β.2
    have m1 := (isMeas F s a 𝔟.S 𝔟.Λ₀).dist β.1
    have m2 := (isMeas F s b 𝔟.S 𝔟.Λ₀).dist β.2
    let Φ3 : A → (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) L) × GL (Fin b) L → ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E :=
      fun w y => cterm (f' w) (ArtinSoluble.L.Vec.cen a F y.1.1.1 * y.1.2, ArtinSoluble.L.Vec.cen b F y.1.1.2 * y.2)
    have c3 : ∀ w ∈ R, IsCont (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (Φ3 w) := fun w m =>
      isCont_cterm F (p_mem 𝔟) (isSchwartz_ft' w m).smooth (isSchwartz_ft' w m).compact
    let Φ2 : A → ((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) L → ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E :=
      fun w y => adic (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (meas F s 𝔟.S 𝔟.Λ₀ β.2) fun l₂ => Φ3 w (y, l₂)
    have c2 : ∀ w ∈ R, IsCont (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (Φ2 w) := fun w m => isCont_adic m2 (c3 w m)
    let G : A → (Z2 p)ˣ × (Z2 p)ˣ → ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E :=
      fun w z => adic (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (meas F s 𝔟.S 𝔟.Λ₀ β.1) fun l₁ => Φ2 w (z, l₁)
    have c1 : ∀ w ∈ R, IsCont (ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E) (G w) := fun w m => isCont_adic m1 (c2 w m)
    have E1 : ∀ w ∈ R, 𝔟.φ (V w) = ArtinAllFields.Cx.integ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) fun z => 𝔟.φ (G w z) := fun w m =>
      map_adic_of_nil dκ (c1 w m) 𝔟.φ le
    have E2 : ∀ w ∈ R, ∀ z, 𝔟.φ (G w z) = ArtinAllFields.Cx.integ (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s β.1) fun l₁ => 𝔟.φ (Φ2 w (z, l₁)) := fun w m z =>
      map_adic_of_nil m1 (isCont_slice (c2 w m) z) 𝔟.φ le
    have E3 : ∀ w ∈ R, ∀ z l₁, 𝔟.φ (Φ2 w (z, l₁)) = ArtinAllFields.Cx.integ (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s β.2) fun l₂ => 𝔟.φ (Φ3 w ((z, l₁), l₂)) :=
      fun w m z l₁ => map_adic_of_nil m2 (isCont_slice (c3 w m) (z, l₁)) 𝔟.φ le
    have S1 : ∀ w ∈ R, ArtinAllFields.Cx.Lc.IsSch Set.univ fun z => 𝔟.φ (G w z) := fun w m => isSch_comp (c1 w m) 𝔟.φ le
    have S2 : ∀ w ∈ R, ∀ z, ArtinAllFields.Cx.Lc.IsSch Set.univ fun l₁ => 𝔟.φ (Φ2 w (z, l₁)) := fun w m z =>
      isSch_comp (isCont_slice (c2 w m) z) 𝔟.φ le
    have S3 : ∀ w ∈ R, ∀ z l₁, ArtinAllFields.Cx.Lc.IsSch Set.univ fun l₂ => 𝔟.φ (Φ3 w ((z, l₁), l₂)) := fun w m z l₁ =>
      isSch_comp (isCont_slice (c3 w m) (z, l₁)) 𝔟.φ le
    have PI : ∀ (z : (Z2 p)ˣ × (Z2 p)ˣ) (l₁ : GL (Fin a) L) (l₂ : GL (Fin b) L),
        (↑(𝔟.char l₁.det / χ l₁.det) : A) * ((↑(𝔟.char l₂.det / χ l₂.det) : A) •
          (cyc (ArtinSoluble.L.Vec.cen b F z.2 * l₂).val.det ^ a • cosetSum (radInt L a b) fun m =>
            f (rad m * levi (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂)))) =
        ∑ w ∈ R, 𝔟.φ (Φ3 w ((z, l₁), l₂)) * w := by
      intro z l₁ l₂
      set l' : GL (Fin a) L × GL (Fin b) L := (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂) with hl'
      set c : ℤ_[p] := cyc (ArtinSoluble.L.Vec.cen b F z.2 * l₂).val.det ^ a with hc
      have fin := finite_coset (a := a) (b := b) sh.compact l'
      set Sf := fin.toFinset with hSf
      have sub : ∀ {g : Matrix (Fin a) (Fin b) L ⧸ AddSubgroup.closure (radInt L a b) → A},
          (∀ y, h (rad (Quotient.out y) * levi l') = 0 → g y = 0) → Function.support g ⊆ ↑Sf :=
        fun hg y hy => by rw [hSf, Set.Finite.coe_toFinset]; exact fun h0 => hy (hg y h0)
      have cw : ∀ w ∈ R, 𝔟.φ (Φ3 w ((z, l₁), l₂)) = algebraMap ℤ_[p] A c *
          ∑ y ∈ Sf, (if rad (Quotient.out y) * levi l' ∈ h ⁻¹' {w} then (1 : A) else 0) := by
        intro w m
        show 𝔟.φ (ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers c • cosetSum (radInt L a b) fun m => f' w (rad m * levi l')) = _
        rw [Algebra.smul_def, map_mul, boundary_map_toQuadraticIntegers 𝔟 c]
        congr 1
        unfold cosetSum
        rw [map_finsum 𝔟.φ (finite_coset (isSchwartz_ft' w m).compact l'), finsum_eq_sum_of_support_subset _ (sub fun y h0 => ?_)]
        · refine Finset.sum_congr rfl fun y _ => ?_
          simp only [f']; split_ifs <;> simp
        · simp only [f']; split_ifs with hx
          · exact absurd ((Set.mem_singleton_iff.1 hx).symm.trans h0) (Finset.ne_of_mem_erase m)
          · simp
      have tw : ∀ u v : Lˣ, 𝔟.char (u * v) / χ (u * v) = (𝔟.char u / χ u) * (𝔟.char v / χ v) := fun u v => by
        rw [map_mul, map_mul, mul_div_mul_comm]
      have ldet : ∀ l : GL (Fin a) L × GL (Fin b) L, (levi l).det = l.1.det * l.2.det := fun l => Units.ext (by
        simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.val_mul, levi_val, Tm.det_tri])
      have TW : ∀ y : Matrix (Fin a) (Fin b) L ⧸ AddSubgroup.closure (radInt L a b), ((𝔟.char l₁.det / χ l₁.det : Aˣ) : A) * ((𝔟.char l₂.det / χ l₂.det : Aˣ) : A) =
          ((𝔟.char (rad (Quotient.out y) * levi l').det / χ (rad (Quotient.out y) * levi l').det : Aˣ) : A) := fun y => by
        rw [← Units.val_mul]; congr 1
        have dg : Matrix.GeneralLinearGroup.det (rad (Quotient.out y) * levi l') =
            (Matrix.GeneralLinearGroup.det (ArtinSoluble.L.Vec.cen a F z.1) * Matrix.GeneralLinearGroup.det l₁) *
            (Matrix.GeneralLinearGroup.det (ArtinSoluble.L.Vec.cen b F z.2) * Matrix.GeneralLinearGroup.det l₂) := by
          rw [map_mul, det_rad, one_mul, ldet, hl', map_mul, map_mul]
        rw [dg, tw, tw, tw, twist_cen F 𝔟 hχ a z.1, twist_cen F 𝔟 hχ b z.2, one_mul, one_mul]
      have IND : ∀ x, ∑ w ∈ R, (if x ∈ h ⁻¹' {w} then (1 : A) else 0) * w = h x := fun x => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        split_ifs with hm
        · rfl
        · by_contra ne
          exact hm (Finset.mem_erase.2 ⟨fun e => ne e.symm, by simp⟩)
      have RHS : ∑ w ∈ R, 𝔟.φ (Φ3 w ((z, l₁), l₂)) * w =
          algebraMap ℤ_[p] A c * ∑ y ∈ Sf, h (rad (Quotient.out y) * levi l') := by
        rw [Finset.sum_congr rfl fun w m => by rw [cw w m, mul_assoc], ← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => IND _
      rw [RHS]
      show _ * (_ • (c • ∑ᶠ y : Matrix (Fin a) (Fin b) L ⧸ AddSubgroup.closure (radInt L a b), f (rad (Quotient.out y) * levi l'))) = _
      rw [finsum_eq_sum_of_support_subset _ (sub fun y h0 => ?_)]
      · rw [Finset.smul_sum, Finset.smul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Algebra.smul_def c, smul_eq_mul]
        simp only [hh]
        rw [Units.smul_def, smul_eq_mul, ← TW y]; ring
      · rw [hh] at h0
        exact (smul_eq_zero_iff_eq _).1 h0
    calc ∑ w ∈ R, 𝔟.φ (V w) * w
        = ∑ w ∈ R, ArtinAllFields.Cx.integ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) (fun z => 𝔟.φ (G w z)) * w :=
          Finset.sum_congr rfl fun w m => by rw [E1 w m]
      _ = ArtinAllFields.Cx.integ (𝔟.φ ∘ kappa F s a b 𝔟.S 𝔟.Λ₀) fun z => ∑ w ∈ R, 𝔟.φ (G w z) * w := integ_sum_mul dκφ R id S1
      _ = _ := by
          refine congrArg _ (funext fun z => ?_)
          rw [Finset.sum_congr rfl fun w m => by rw [E2 w m z]]
          refine (integ_sum_mul d1 R id fun w m => S2 w m z).trans ?_
          show _ = ArtinAllFields.Cx.integ (ArtinAllFieldsProofs.FiniteSubmoduleSum.bdMeas 𝔟 F s β.1) fun l₁ => _
          refine congrArg _ (funext fun l₁ => ?_)
          rw [Finset.sum_congr rfl fun w m => by rw [E3 w m z l₁]]
          refine (integ_sum_mul d2 R id fun w m => S3 w m z l₁).trans ?_
          have SP : ArtinAllFields.Cx.Lc.IsSch Set.univ fun l₂ => ∑ w ∈ R, 𝔟.φ (Φ3 w ((z, l₁), l₂)) * id w :=
            ArtinAllFields.Cx.Lc.IsSch.sum fun w m => (S3 w m z l₁).comp (· * w) (zero_mul _)
          have e : (fun l₂ : GL (Fin b) L => (↑(𝔟.char l₂.det / χ l₂.det) : A) •
              (cyc (ArtinSoluble.L.Vec.cen b F z.2 * l₂).val.det ^ a • cosetSum (radInt L a b) fun m =>
                f (rad m * levi (ArtinSoluble.L.Vec.cen a F z.1 * l₁, ArtinSoluble.L.Vec.cen b F z.2 * l₂)))) =
              fun l₂ => (((𝔟.char l₁.det / χ l₁.det)⁻¹ : Aˣ) : A) • ∑ w ∈ R, 𝔟.φ (Φ3 w ((z, l₁), l₂)) * id w := by
            funext l₂
            simp only [id]
            rw [← PI z l₁ l₂, smul_eq_mul (((𝔟.char l₁.det / χ l₁.det)⁻¹ : Aˣ) : A), ← mul_assoc, Units.inv_mul, one_mul]
          have SF := e ▸ SP.const_smul (((𝔟.char l₁.det / χ l₁.det)⁻¹ : Aˣ) : A)
          refine Eq.trans ?_ (ArtinAllFields.Cx.Lc.integ_smul d2 SF ((𝔟.char l₁.det / χ l₁.det : Aˣ) : A))
          refine congrArg _ (funext fun l₂ => ?_)
          simp only [id]
          rw [smul_eq_mul]
          exact (PI z l₁ l₂).symm
  rw [← key]
  exact ArtinAllFieldsProofs.FiniteSubmoduleSum.formalSum_congr₂ total lhs

end ArtinAllFieldsProofs.WildPlaceContraction
