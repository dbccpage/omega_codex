import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LevelCharacter
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {π : Kˣ}

theorem exists_operator_trace_isOfFinOrder [CharZero Om] {G : Type} [Group G] {J H : Subgroup G} (le : J ≤ H) {S : Finset (G ⧸ J)} (hS : ∀ g : G, (g : G ⧸ J) ∈ S ↔ g ∈ H) {Y : Submodule Om (G → Om)} [Module.Finite Om Y]
    (hY : ∀ f ∈ Y, ∀ h ∈ H, (fun g => f (g * h)) ∈ Y) (hJ : ∀ f ∈ Y, ∀ h ∈ J, ∀ g, f (g * h) = f g) {χ : G → Om} (x1 : ∀ h ∈ J, χ h = 1)
    (xm : ∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) {γ : G} (g1 : ∀ h ∈ H, γ⁻¹ * h * γ ∈ H ∧ χ (γ⁻¹ * h * γ) = χ h) (g2 : ∀ f ∈ Y, (fun g => f (g * γ)) ∈ Y)
    {n : ℕ} (hn : 0 < n) (g3 : γ ^ n ∈ J) {f₀ : G → Om} (f1 : f₀ ∈ Y) (f2 : f₀ ≠ 0) (f3 : ∀ h ∈ H, ∀ g, f₀ (g * h) = χ h * f₀ g)
    (f4 : ∀ f ∈ Y, (∀ h ∈ H, ∀ g, f (g * h) = χ h * f g) → ∃ c : Om, c • f₀ = f) :
    ∃ T : Y →ₗ[Om] Y, IsOfFinOrder (LinearMap.trace Om Y T) ∧ ∀ f g, (T f).1 g = ∑ c ∈ S, (χ c.out)⁻¹ / S.card * f.1 (g * γ * c.out) := by
  obtain ⟨Q, q1, q⟩ := exists_averaging_trace_eq_finrank le hS (Z := Om ∙ f₀) hY hJ x1 xm fun f => ⟨fun h => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨Y.smul_mem c f1, fun h hh g => by simp [f3 h hh, mul_left_comm]⟩, fun h => Submodule.mem_span_singleton.2 (f4 f h.1 h.2)⟩
  have o : ∀ c, c ∈ S ↔ c.out ∈ H := fun c => by rw [← hS, QuotientGroup.out_eq']
  have x0 : ∀ a ∈ H, χ a ≠ 0 := fun a ha => left_ne_zero_of_mul_eq_one (b := χ a⁻¹) (by rw [← xm a ha _ (inv_mem ha), mul_inv_cancel, x1 _ (one_mem _)])
  obtain ⟨l, hl⟩ := f4 _ (g2 _ f1) fun h hh g => by
    rw [← (g1 h hh).2, ← f3 _ (g1 h hh).1]; simp [mul_assoc]
  have hl : ∀ g, f₀ (g * γ) = l * f₀ g := fun g => (congrFun hl g).symm
  refine ⟨l • Q, ?_, fun f g => ?_⟩
  · rw [map_smul, q1, finrank_span_singleton f2, Nat.cast_one, smul_eq_mul, mul_one]
    obtain ⟨g, hg⟩ := Function.ne_iff.1 f2
    have : ∀ j : ℕ, f₀ (g * γ ^ j) = l ^ j * f₀ g := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ← mul_assoc, hl, ih, pow_succ', mul_assoc]
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, mul_right_cancel₀ hg (by rw [← this, hJ _ f1 _ g3, one_mul])⟩
  · obtain ⟨c, hc⟩ := f4 _ (Q f).2 fun h hh g => by
      rw [q, q, Finset.mul_sum]
      refine Finset.sum_equiv (MulAction.toPerm h) (fun c => ?_) fun c hc => ?_
      · rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, hS, o, smul_eq_mul, H.mul_mem_cancel_left hh]
      · obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J (h • c.out)
        have hc := (o c).1 hc
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, hj, smul_eq_mul, xm _ (mul_mem hh hc) _ (le j.2), x1 _ j.2, xm _ hh _ hc, ← mul_assoc g, hJ _ f.2 _ j.2, mul_assoc g]
        have := x0 h hh
        field_simp
    rw [← q, LinearMap.smul_apply, Submodule.coe_smul, ← hc]
    simp [hl, mul_left_comm]

theorem local_function_superdiagonalLevelCharacter (br : ClosureApproximationDescent) (wl : WeightLiftsMatch) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : B.IsUnif x (pi x : K)) (ok : D.IsValidWeightData) {W'} (hx : x ∈ D.T) (lf : IsNormTraceLift₂ (one ka K) D x (W' x)) {g₀} (ip : IsTranslatedHoweType om ψ pi m D x g₀)
    (δ : GL (Fin (k + 1)) K) : bx (one ka K) D 0 W' x (g₀ * δ) = if δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x) then (SuperdiagonalLevelCharacter om ψ (pi x) m x δ)⁻¹ / ((Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.i x)) : Om) else 0 := by
  have := fr.2.2.1
  obtain ⟨n1, n2, n3, -⟩ := ok.2.2.2.2 x hx
  have le : ∀ y ∈ D.i x, y ∈ D.J x := fun y hy => show y ∈ (D.J x).toSubmodule from n3 ▸ Submodule.mem_sup_right hy
  have le' : ∀ y ∈ D.c x, y ∈ D.J x := fun y hy => show y ∈ (D.J x).toSubmodule from n3 ▸ Submodule.mem_sup_left hy
  have cw := (((wl ka K (one ka K) Om (k + 1) (local_hyp_one_of_isUnif fr un).ok (by omega) fr.2.2.2.1 D D.N ok fun x V e => by rw [ov_one_iff.1 e]).1 x hx).2 _ lf).1
  have e : ∀ δ : GL (Fin (k + 1)) K, bx (one ka K) D 0 W' x δ = if δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.J x) then D.W x δ / ((Kb (one ka K) x (D.N x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.J x)) : Om) else 0 := fun δ => by
    have w : δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.J x) → W' x δ = D.W x δ := fun h => (cw δ h).2.2 δ (by
      show δ⁻¹ * (δ * 1) ∈ _
      rw [inv_mul_cancel_left]; exact one_mem _)
    simp only [bx, sc, mul_zero, zpow_zero, map_one, one_mul, ite_self, wt]
    split_ifs with h
    exacts [by rw [w h], rfl]
  rw [e]
  obtain ⟨-, p1, -, p0, p2⟩ := ip
  have p3 := p2 δ
  rw [← p1] at p3
  have q := Subgroup.relIndex_mul_relIndex (Kb (one ka K) x (D.N x)) (OnePlusExtendedSubalgebra (one ka K) (D.i x)) (OnePlusExtendedSubalgebra (one ka K) (D.J x))
    (fun h hh => mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (n1.2.2 h ((mem_Kb_one_iff_cong br fr un (zero_le_one.trans n1.1)).1 hh))) (onePlusExtendedSubalgebra_mono le)
  have q0 : (((OnePlusExtendedSubalgebra (one ka K) (D.i x)).relIndex (OnePlusExtendedSubalgebra (one ka K) (D.J x)) : ℕ) : Om) ≠ 0 :=
    Nat.cast_ne_zero.2 (right_ne_zero_of_mul (q ▸ relIndex_Kb_onePlusExtendedSubalgebra_ne_zero br fr un ⟨n1.1, n2, fun h hh => le _ (n1.2.2 h hh)⟩))
  rw [p3, ← q, SuperdiagonalLevelCharacter, AddChar.map_neg_eq_inv]
  by_cases h : δ ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x)
  · rw [if_pos (mul_mem (onePlusExtendedSubalgebra_mono le' p0) (onePlusExtendedSubalgebra_mono le h)), if_pos h, if_pos h, Nat.cast_mul, mul_comm, mul_div_mul_right _ _ q0]
  · simp [h]

theorem finite_span_isCuspidalEigenform_howe (fs : CuspFormsFiniteSupport) (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (ok : D.IsValidWeightData) {sq : Om} {A : Sat ka K Om} : Module.Finite Om (Submodule.span Om {φ | IsCuspidalEigenform D sq A φ}) := by
  have := fr.1
  have hB := FunctionFieldLFunctionRoots.base_holds ka K fr.2.1
  let b : ℤ := D.M * (k + 1 : ℕ) * D.z.deg
  have b0 : 0 < b := mul_pos (mul_pos (Nat.cast_pos.2 ok.2.2.1) (by omega)) (Nat.cast_pos.2 (hB.2.2.2.2.2.2.1 D.z).1)
  have X := (Set.finite_Ico 0 b).biUnion fun d _ => fs ka K Om gen K0 om ψ (k + 1) fr D.N d
  refine Module.Finite.of_injective ((LinearMap.funLeft Om Om fun c : X.toFinset => Quot.out c.1) ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun φ h0 => Subtype.ext ?_)
  obtain ⟨φ, hφ⟩ := φ
  refine (eq_zero_or_isCuspidalEigenform_of_mem_span br fr hφ).elim id fun h => funext fun g => by_contra fun hg => ?_
  have az : ∀ g, φ (CentralElementAtPlace D.z D.t D.M * g) = φ g := az_one_eq_centralElementAtPlace (D := D) ▸ h.2.2.1
  have z : ∀ j : ℤ, φ (CentralElementAtPlace D.z D.t (D.M * j) * g) = φ g := fun j => by
    induction j using Int.induction_on with
    | zero => rw [mul_zero, centralElementAtPlace_zero, one_mul]
    | succ j ih => rw [← ih, ← az (CentralElementAtPlace _ _ (_ * j) * g), ← mul_assoc, centralElementAtPlace_add]; congr 3; ring
    | pred j ih => rw [← ih, ← az, ← mul_assoc, centralElementAtPlace_add]; congr 3; ring
  have ad : IsAdelicFamily g := by_contra fun e => hg (h.2.1 g e)
  have d := (deg_mul_of_isDeg hB ad (isDeg_centralElementAtPlace _ _ ok.2.1 (D.M * -(dg g / b)))).2
  have z := z (-(dg g / b))
  have ad := ad_mul (isAdelicFamily_centralElementAtPlace D.z D.t (D.M * -(dg g / b))) ad
  generalize CentralElementAtPlace D.z D.t (D.M * -(dg g / b)) * g = u at d z ad
  have d' : dg u = dg g % b := by rw [d, Int.emod_def]; ring
  let F : Cls D.N (k + 1) → Option (ℤ × Om) := Quot.lift (fun g => if IsAdelicFamily g then some (dg g, φ g) else none) (by
    rintro g _ ⟨γ, s, hs, rfl⟩
    have c := affineSimpleCoord_cst hB γ
    by_cases a : IsAdelicFamily g
    · have : dg (cst γ * g * s) = dg (cst γ * g) := by simp only [dg, isDeg_mul_of_mem_Kx _ fun V => (hs V).1]
      simp only [a, ad_mul (ad_mul c.1 a) (isAdelicFamily_of_KN hs), if_true, this, (deg_mul_of_isDeg hB a c.2).2, add_zero, h.1.2.2.1 _ _ (ad_mul c.1 a) hs, h.1.2.1 g a]
    · have : ¬ IsAdelicFamily (cst γ * g * s) := fun e => a (by simpa using ad_mul (ad_inv c.1) ((ad_iff (isAdelicFamily_of_KN hs)).1 e))
      simp only [a, this, if_false])
  let c : Cls D.N (k + 1) := Quot.mk _ u
  have e : (if IsAdelicFamily (Quot.out c) then some (dg (Quot.out c), φ (Quot.out c)) else none) = if IsAdelicFamily u then some (dg u, φ u) else none := congrArg F (Quot.out_eq c)
  rw [if_pos ad] at e
  split_ifs at e with a
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  have n : φ (Quot.out c) ≠ 0 := by rw [e.2, z]; exact hg
  exact n (congrFun h0 ⟨c, X.mem_toFinset.2 (Set.mem_biUnion (x := dg (Quot.out c)) (by rw [e.1, d']; exact ⟨Int.emod_nonneg _ b0.ne', Int.emod_lt_of_pos _ b0⟩)
    ⟨a, isDeg_dg_of_ad hB a, φ, h.1, n⟩)⟩)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
