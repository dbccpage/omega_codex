import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ActionPullback
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCoverCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsCauchyFormula
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Loc.ClassicalVectors
open C.Rec C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) (s t : Bool)
  {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

theorem isMor_eval {R} (i : ι) : (𝔈.disc ι).IsMor 𝔈.D R (· i) := fun _ a => T_mem (D := 𝔈.disc ι) i a
theorem isMor_const (y : 𝔈.X) : (𝔈.disc ι).IsMor 𝔈.D ⊤ fun _ => y := fun i a => const_mem (c := 𝔈.D.T y i a) (Subring.mem_top _)
theorem coord_hol : 𝔈.coord s t ∈ 𝔈.D.hol := (Div.smul_hol (𝔈.per s t) (𝔈.q_mem t) :)
theorem coord_mem (i : ι) : (fun x => 𝔈.coord s t (x i)) ∈ (𝔈.disc ι).hol := ((isMor_eval 𝔈 i).comp_mem (coord_hol 𝔈 s t) :)

theorem rad_le {x : ι → 𝔈.X} {ρ : ℝ} : (𝔈.disc ι).rad x ≤ ρ ↔ 0 ≤ ρ ∧ ∀ i, 𝔈.D.rad (x i) ≤ ρ := by
  simp only [LocalModelAction.rad_eq]; exact ReciprocityFractions.rad_le

theorem isZeros : (𝔈.disc ι).IsZeros (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) where
  mem := coord_mem 𝔈 s s
  zero i a := by simp [Curve.pt, 𝔈.coord_smul_ξ]
  inj a b h := funext fun i => (𝔈.zeros s).inj (congrFun h i)
  cont i b := ((𝔈.zeros s).cont () b).comp (continuous_apply i)
  proper ρ h := by
    by_cases k : 0 ≤ ρ
    · simpa [rad_le, k, Curve.pt] using isCompact_pi_infinite fun _ : ι => (𝔈.zeros s).proper ρ h
    · simp [rad_le, k]
  near ρ h U hU l := by
    choose a ha using fun i : ι => (𝔈.zeros s).near ρ h (U.map fun x : ι → 𝔈.X => x i) (hU.mono fun x k => ((rad_le 𝔈).1 k).2 i) fun _ => by
      simpa [Curve.coord, 𝔈.per_ne_zero, comp_def] using (l i).const_mul (𝔈.per s s)⁻¹
    exact ⟨a, fun i b => tendsto_map'_iff.1 (ha i () b)⟩

abbrev Ok (Ψ : (ι → Q2 p) → ℂ_[p]) (g : (ι → 𝔈.X) → ℂ_[p]) : Prop :=
  (𝔈.disc ι).IsRationalFractionData (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) Ψ g

theorem isAdic_add (y : ι → 𝔈.X) : (𝔈.disc ι).IsAdic (𝔈.disc ι) (· + y) :=
  have m (y : ι → 𝔈.X) : (𝔈.disc ι).IsMor (𝔈.disc ι) ⊤ (· + y) := fun i =>
    (𝔈.add_mor.mono le_top).comp ((isMor_eval 𝔈 i).prod (isMor_const 𝔈 (y i))) ()
  (m y).isAdic (m (-y)) (by simp)

theorem E_lt (x y : 𝔈.X) : ‖𝔈.E x y - 1‖ < 1 := by
  have := Ser.sub_const_lt (holIn_mono IsRingOfIntegersOfClosed.le 𝔈.E_mem)
  simpa [𝔈.E_zero] using Ser.sub_lt' (this (x, y)) (this (0, y))

theorem E_pt (k u : Q2 p) : 𝔈.E (k • 𝔈.ξ s) (u • 𝔈.ξ (!s)) = psi 𝔈.toRoots (u * k) := by
  rw [← 𝔈.E_smul, smul_smul, ← 𝔈.E_ξ]
  cases s
  · rw [𝔈.E_smul, 𝔈.E_comm]; rfl
  · rfl

variable {𝔈 s} {Ψ : (ι → Q2 p) → ℂ_[p]} {g : (ι → 𝔈.X) → ℂ_[p]}

theorem isCauchyRationalData_comp (h : Ok 𝔈 s Ψ g) {φ} (m : (𝔈.disc κ).IsMor (𝔈.disc ι) ⊤ φ) (e : (κ → Q2 p) ≃ₜ (ι → Q2 p))
    (he : ∀ k, φ (𝔈.pt s k) = 𝔈.pt s (e k)) : Ok 𝔈 s (Ψ ∘ e) (g ∘ φ) :=
  ⟨isZeros 𝔈 s, h.smooth.comp_continuous e.continuous, h.compact.comp_homeomorph e,
    ratOn_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨e a, ha, (he a).symm⟩) (m.comp_mem_ratOn h.rat)⟩

theorem isRationalFractionData_lin (h : Ok 𝔈 s Ψ g) {A : Matrix ι ι (Q2 p)} (hA : IsUnit A) : Ok 𝔈 s (Ψ ∘ A.mulVec) (g ∘ 𝔈.lin A) := by
  obtain ⟨B, a, b⟩ := isUnit_iff_exists.1 hA
  exact isCauchyRationalData_comp h ((LocalModelAction.isMor_lin 𝔈 A).mono le_top) ⟨⟨A.mulVec, B.mulVec, fun x => by simp [b], fun x => by simp [a]⟩,
    continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩ (LocalModelAction.lin_pt 𝔈 A s)

theorem zeros_lin {X V : Type} [TopologicalSpace V] {D : Disc p ι X} {f} {v : V → X} (h : D.IsZeros f v) {A : Matrix ι ι ℂ_[p]}
    (hA : A.det ≠ 0) : D.IsZeros (fun i => ∑ j, A i j • f j) v := by
  refine ⟨fun i => FExp.sum_hol _ _ h.mem, by simp [h.zero], h.inj, h.cont, h.proper, fun ρ k U hU l => h.near ρ k U hU fun i => ?_⟩
  have : Tendsto (fun x => A.mulVec (f · x)) U (𝓝 0) := tendsto_pi_nhds.2 fun i => (l i).congr (by simp [Matrix.mulVec, dotProduct])
  simpa [A.nonsing_inv_mul hA.isUnit] using tendsto_pi_nhds.1 ((((continuous_const (y := A⁻¹)).matrix_mulVec continuous_id).tendsto _).comp this) i

theorem subst_subst {K : Type} [CommRing K] {A B : Matrix ι ι K} (h : B * A = 1) (P) : linSubst A (linSubst B P) = P := by
  have : (linSubst A).comp (linSubst B) = linSubst (B * A) := MvPolynomial.algHom_ext fun i => by
    simp only [linSubst, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  rw [← AlgHom.comp_apply, this, h]
  simp [linSubst, Matrix.one_apply]

theorem pull_cls (h : Ok 𝔈 s Ψ g) {A : Matrix ι ι (Q2 p)} (hA : IsUnit A) (P : MvPolynomial ι ℂ_[p]) :
    𝔈.pull A (𝔈.cls s Ψ g P) =
      (e2 s A.det)⁻¹ • 𝔈.cls s (Ψ ∘ A.mulVec) (g ∘ 𝔈.lin A) (linSubst (A⁻¹.transpose.map (e2 s)) P) := by
  have u := A.isUnit_iff_isUnit_det.1 hA
  have ed : e2 s A.det = (A.map (e2 s)).det := (e2 s).map_det A
  have d : (A.map (e2 s)).det ≠ 0 := ed ▸ (u.map (e2 s)).ne_zero
  have o := isRationalFractionData_lin h hA
  have e : (fun i => (fun x : ι → 𝔈.X => 𝔈.coord s s (x i)) ∘ 𝔈.lin A) =
      fun i => ∑ j, A.map (e2 s) i j • fun x : ι → 𝔈.X => 𝔈.coord s s (x j) := by
    ext; simp [Curve.coord, Curve.lin, 𝔈.q_smul, Finset.mul_sum, mul_left_comm]
  rw [Curve.cls, Curve.cls, ← o.dfrac_linSubst _ d, ed, inv_smul_smul₀ d, subst_subst, Curve.pull,
    h.pull_dfrac P (v' := 𝔈.pt s) (s := A.mulVec) (LocalModelAction.isAdic_lin 𝔈 hA) (funext (LocalModelAction.lin_pt 𝔈 A s)), e]
  · rw [e]; exact ⟨zeros_lin o.zeros d, o.smooth, o.compact, o.rat⟩
  · rw [← Matrix.transpose_map, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, ← map_mul, ← Matrix.transpose_mul,
      A.mul_nonsing_inv u, Matrix.transpose_one, map_one]

theorem pt_add (a k : ι → Q2 p) : 𝔈.pt s a + 𝔈.pt s k = 𝔈.pt s (a + k) := funext fun _ => (add_smul _ _ _).symm

theorem isCauchyRationalData_add (h : Ok 𝔈 s Ψ g) (k : ι → Q2 p) : Ok 𝔈 s (fun a => Ψ (a + k)) fun x => g (x + 𝔈.pt s k) :=
  isCauchyRationalData_comp h (isAdic_add 𝔈 (𝔈.pt s k)).1 (.addRight k) fun a => pt_add a k

theorem pull_add_cls (h : Ok 𝔈 s Ψ g) (k : ι → Q2 p) (P : MvPolynomial ι ℂ_[p]) :
    (𝔈.disc ι).pull (𝔈.disc ι) (· + 𝔈.pt s k) (𝔈.cls s Ψ g P) =
      𝔈.cls s (fun a => Ψ (a + k)) (fun x => g (x + 𝔈.pt s k)) P := by
  have e : (fun i => (fun x : ι → 𝔈.X => 𝔈.coord s s (x i)) ∘ (· + 𝔈.pt s k)) = fun i x => 𝔈.coord s s (x i) := by
    ext; simp [Curve.coord, Curve.pt, (𝔈.zeros s).zero ()]
  have := h.pull_dfrac P (v' := 𝔈.pt s) (s := (· + k)) (isAdic_add 𝔈 (𝔈.pt s k)) (funext fun a => pt_add a k)
  rw [e] at this
  exact this (isCauchyRationalData_add h k)

theorem cls_weil (h : Ok 𝔈 s Ψ g) (u : ι → Q2 p) (P : MvPolynomial ι ℂ_[p]) :
    𝔈.cls s Ψ ((fun x => ∏ i, 𝔈.E (x i) (𝔈.pt (!s) u i)) * g) P =
      𝔈.cls s (fun k => psi 𝔈.toRoots (u ⬝ᵥ k) * Ψ k) g (MvPolynomial.aeval (fun i => .X i + .C (e2 s (u i))) P) := by
  have k (x : ι → 𝔈.X) := FExp.padicLog_prod₃ .univ fun i => E_lt 𝔈 (x i) (𝔈.pt (!s) u i)
  have e (a : ι → Q2 p) (S : Finset ι) : psi 𝔈.toRoots (∑ i ∈ S, a i) = ∏ i ∈ S, psi 𝔈.toRoots (a i) := by
    induction S using Finset.cons_induction with
    | empty => exact psi_eq_one (by simp)
    | cons i S _ ih => rw [Finset.sum_cons, Finset.prod_cons, psi_add, ih]
  rw [Curve.cls, h.dfrac_exp (c := fun i => e2 s (u i)) ?_ (fun x => (k x).1) fun x => ?_, Curve.cls]
  · simp only [Pi.mul_def, comp_def, Curve.pt, E_pt, dotProduct, e]
  · rw [← Finset.prod_fn]
    exact prod_mem fun i _ => (((isMor_eval 𝔈 i).prod (isMor_const 𝔈 (𝔈.pt (!s) u i))).comp_mem (mem_hol 𝔈.E_mem) :)
  · refine (k x).2.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp only [𝔈.padicLog_E_eq_sum_coord_mul_coord s, Curve.pt, 𝔈.coord_smul_ξ]
    cases s <;> simp [mul_comm]

def precomp (K : Type) [TopologicalSpace K] (e : ι ≃ κ) : (κ → K) ≃ₜ (ι → K) :=
  ⟨e.symm.arrowCongr (.refl K), continuous_pi fun i => continuous_apply (e i), continuous_pi fun i => continuous_apply (e.symm i)⟩

theorem cls_equiv (h : Ok 𝔈 s Ψ g) (e : ι ≃ κ) (P : MvPolynomial ι ℂ_[p]) (a : Pole p κ) :
    𝔈.cls s (fun k => Ψ (k ∘ e)) (fun x => g (x ∘ e)) (MvPolynomial.rename e P) a = 𝔈.cls s Ψ g P (subPole e a) :=
  (DFunLike.congr_fun (FProd.dfrac_rename (D := 𝔈.disc κ) (E := 𝔈.disc ι) (e := e) (φ := (· ∘ e)) (v := 𝔈.pt s) (v' := 𝔈.pt s)
    (fun _ _ => rfl) (precomp _ e) rfl h (isZeros 𝔈 s) (fun _ => rfl) P) a :)

theorem cls_sum {Ψ' : (κ → Q2 p) → ℂ_[p]} {g'} (h : Ok 𝔈 s Ψ g) (h' : Ok 𝔈 s Ψ' g') {i : ι → ν} {j : κ → ν} (b : Bijective (Sum.elim i j)) :
    Ok 𝔈 s (fun k => Ψ (k ∘ i) * Ψ' (k ∘ j)) (fun x => g (x ∘ i) * g' (x ∘ j)) ∧ ∀ P Q a,
    𝔈.cls s (fun k => Ψ (k ∘ i) * Ψ' (k ∘ j)) (fun x => g (x ∘ i) * g' (x ∘ j)) (MvPolynomial.rename i P * MvPolynomial.rename j Q) a =
      𝔈.cls s Ψ g P (subPole i a) * 𝔈.cls s Ψ' g' Q (subPole j a) := by
  let e := Equiv.ofBijective _ b
  let φ (x : ν → 𝔈.X) := (x ∘ i, x ∘ j)
  let S := (precomp (Q2 p) e).trans Homeomorph.sumArrowHomeomorphProdArrow
  have T (x k) : ((𝔈.disc ι).prod (𝔈.disc κ)).T (φ x) k = (𝔈.disc ν).T x (e k) := by cases k <;> rfl
  have hS : φ ∘ 𝔈.pt s = Prod.map (𝔈.pt s) (𝔈.pt s) ∘ S := rfl
  refine ⟨(FProd.ratOk_comp_rename T S hS (FProd.isRationalFractionData_prod h h') (isZeros 𝔈 s) :), fun P Q a => ?_⟩
  have := DFunLike.congr_fun (FProd.dfrac_rename T S hS (FProd.isRationalFractionData_prod h h') (isZeros 𝔈 s) (by rintro (k | k) <;> rfl)
    (P.rename Sum.inl * Q.rename Sum.inr)) a
  rw [FProd.prod_dfrac h h', LocalModelAction.rename_apply₂, M.tmul_apply, map_mul, MvPolynomial.rename_rename, MvPolynomial.rename_rename] at this
  exact this

theorem cls_empty [IsEmpty ι] : Ok (ι := ι) 𝔈 s 1 1 ∧ ∀ a : Pole p ι, 𝔈.cls s 1 1 1 a = 1 := by
  have o : Ok (ι := ι) 𝔈 s 1 1 := ⟨isZeros 𝔈 s, .const 1, (Set.toFinite _).isCompact, one_mem _⟩
  have z (f) : (𝔈.disc ι).IsZeros f (𝔈.pt s) := by convert o.zeros
  refine ⟨o, fun a => ?_⟩
  have this (f) : (𝔈.disc ι).rationalFractionSymbol f (𝔈.pt s) 1 1 = .single a := by
    obtain rfl := Subsingleton.elim ((𝔈.disc ι).pows a.e) f
    rw [(FractionHypotheses.mk (z _) o.smooth o.compact (one_mem _) (one_mem _) (by simp)).rationalFractionSymbol_eq (by simp), ← inv_pows (D := 𝔈.disc ι),
      (isSys_pows a).inv_eq_frac (A := 1) (by simp) (z _) (by simp)]
    simp
  rw [Curve.cls, MvPolynomial.one_def, dfrac_monomial, this]
  simp [M.single_apply]

theorem cls_prod : ∀ (κ : Type) [Fintype κ] {ν : Type} [Fintype ν] [DecidableEq ν] {I : κ → Type} [∀ w, Fintype (I w)]
    [∀ w, DecidableEq (I w)] (j : ∀ w, I w → ν), Bijective (fun a : Σ w, I w => j a.1 a.2) → ∀ {Ψ : ∀ w, (I w → Q2 p) → ℂ_[p]}
    {g : ∀ w, (I w → 𝔈.X) → ℂ_[p]}, (∀ w, Ok 𝔈 s (Ψ w) (g w)) →
    Ok 𝔈 s (fun k => ∏ w, Ψ w (k ∘ j w)) (fun x => ∏ w, g w (x ∘ j w)) ∧ ∀ (P : ∀ w, MvPolynomial (I w) ℂ_[p]) a,
    𝔈.cls s (fun k => ∏ w, Ψ w (k ∘ j w)) (fun x => ∏ w, g w (x ∘ j w))
      (∏ w, MvPolynomial.rename (j w) (P w)) a = ∏ w, 𝔈.cls s (Ψ w) (g w) (P w) (subPole (j w) a) := by
  refine @Fintype.induction_empty_option _ ?_ ?_ ?_
  · intro κ κ' _ e ih ν _ _ I _ _ j b Ψ g h
    let _ := Fintype.ofEquiv κ' e.symm
    have := ih (fun w => j (e w)) (b.comp (Equiv.sigmaCongrLeft (β := I) e).bijective) fun w => h (e w)
    simp only [← e.prod_comp]
    exact ⟨this.1, fun P => this.2 fun w => P (e w)⟩
  · intro ν _ _ I _ _ j b Ψ g h
    have := b.2.isEmpty
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact ⟨(cls_empty (ι := ν)).1, fun _ => (cls_empty (ι := ν)).2⟩
  · intro κ _ ih ν _ _ I _ _ j b Ψ g h
    let _ := Classical.decEq κ
    obtain ⟨o, e⟩ := ih (I := fun w => I (some w)) Sigma.mk bijective_id fun w => h (some w)
    have := cls_sum (i := j none) (j := fun a => j (some a.1) a.2) (h none) o <| by
      refine ⟨Injective.sumElim (fun x y k => by cases @b.1 ⟨_, x⟩ ⟨_, y⟩ k; rfl)
        (fun ⟨_, x⟩ ⟨_, y⟩ k => by cases @b.1 ⟨_, x⟩ ⟨_, y⟩ k; rfl) fun x ⟨_, y⟩ k => (by cases @b.1 ⟨_, x⟩ ⟨_, y⟩ k), fun z => ?_⟩
      obtain ⟨⟨_ | w, x⟩, k⟩ := b.2 z
      exacts [⟨.inl x, k⟩, ⟨.inr ⟨w, x⟩, k⟩]
    simp only [Fintype.prod_option]
    refine ⟨this.1, fun P a => ?_⟩
    have := this.2 (P none) (∏ w, MvPolynomial.rename (Sigma.mk w) (P (some w))) a
    rw [e fun w => P (some w), map_prod] at this
    simp only [MvPolynomial.rename_rename] at this
    exact this

theorem cls_cauchy {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (m : ℕ) {c : ℚ → ℂ_[p]}
    (hc : Tendsto (fun e : ℚ => ‖c e‖ * ρ ^ (e : ℝ)) cofinite (𝓝 0))
    (h : ∀ e : ℚ, ∑' b, 𝔈.D.coeff (𝔈.coord s s ^ (m + 1)) b * c (e - b ()) = if e = 0 then 1 else 0) (a : Pole p Unit) :
    𝔈.cls s (Set.indicator {k | 𝔈.D.rad (k () • 𝔈.ξ s) < ρ} 1) 1 (.X () ^ m) a = m.factorial * c (-a.e ()) := by
  obtain ⟨C, hC⟩ := hc.bddAbove_range_of_cofinite
  let f := (fun x : Unit → 𝔈.X => 𝔈.coord s s (x ())) ^ (m + 1)
  have z : (𝔈.disc Unit).IsZeros (fun _ => f) (𝔈.pt s) := ((isZeros 𝔈 s).pow (k := fun _ : Unit => m + 1) (by simp) :)
  have S := isSeries_coeff (pow_mem (coord_hol 𝔈 s s) (m + 1))
  replace S : (𝔈.disc Unit).IsSeries _ f := ⟨S.conv, fun x => S.sum (x ())⟩
  have I : CauchyFormula.Inv (𝔈.disc Unit) ρ C f c := ⟨h0, h1, z.mem (), hc, fun e => hC ⟨e, rfl⟩, by rwa [S.coeff_eq]⟩
  have e : ⇑(Finsupp.single () m) = fun _ => m := funext fun _ => Finsupp.single_eq_same
  have := I.part_apply 0 a
  rw [← I.frac_eq z, ← (I.fractionHypotheses_indicator_of_isZeros z).rationalFractionSymbol_eq (g := 1) (by simp), Nat.cast_zero, zero_sub] at this
  rw [Curve.cls, MvPolynomial.X_pow_eq_monomial, dfrac_monomial, e, ← this, one_mul, Fintype.prod_unique]
  rfl

end ArtinSoluble.L.Loc.ClassicalVectors
