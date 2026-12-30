import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.PolynomialLength
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums

open MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG

section
variable {ι : Type} {g : ℕ}

def IteratedPartialDerivative (α : Fin g →₀ ℕ) (F : (Fin g → ℂ) → ℂ) : (Fin g → ℂ) → ℂ :=
  α.toMultiset.toList.foldr partialDerivAt F

abbrev ChainRuleVariable (ι : Type) (g : ℕ) := (ι × (Fin g →₀ ℕ)) ⊕ Fin g

def FirstCoordinatesProjection (g : ℕ) : (Fin (g + g) → ℂ) →L[ℂ] (Fin g → ℂ) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.castAdd g k)

theorem firstCoordinatesProjection_apply (δ : Fin (g + g) → ℂ) : FirstCoordinatesProjection g δ = fun k => δ (Fin.castAdd g k) := rfl

def ChainRuleVariableValue (G : ι → (Fin g → ℂ) → ℂ) : ChainRuleVariable ι g → (Fin (g + g) → ℂ) → ℂ :=
  Sum.elim (fun x δ => IteratedPartialDerivative x.2 (G x.1) (FirstCoordinatesProjection g δ)) (fun k δ => δ (Fin.natAdd g k))

def ChainRulePolynomialEval (G : ι → (Fin g → ℂ) → ℂ) (N : MvPolynomial (ChainRuleVariable ι g) ℤ) (δ : Fin (g + g) → ℂ) : ℂ :=
  aeval (fun v => ChainRuleVariableValue G v δ) N

def CoordinateDerivation (j : Fin (g + g)) (v : ChainRuleVariable ι g) : MvPolynomial (ChainRuleVariable ι g) ℤ :=
  Fin.addCases (motive := fun _ => MvPolynomial (ChainRuleVariable ι g) ℤ)
    (fun k => Sum.elim (fun x => X (Sum.inl (x.1, x.2 + Finsupp.single k 1))) (fun _ => 0) v)
    (fun k => Sum.elim (fun _ => 0) (fun k' => if k' = k then 1 else 0) v) j

theorem iteratedPartialDerivative_zero (F : (Fin g → ℂ) → ℂ) : IteratedPartialDerivative 0 F = F := by
  simp [IteratedPartialDerivative]

theorem iteratedPartialDerivative_single (k : Fin g) (F : (Fin g → ℂ) → ℂ) : IteratedPartialDerivative (Finsupp.single k 1) F = partialDerivAt k F := by
  simp [IteratedPartialDerivative, Finsupp.toMultiset_single]

theorem analyticAt_iteratedPartialDerivative (α : Fin g →₀ ℕ) {F : (Fin g → ℂ) → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) (z : Fin g → ℂ) :
    AnalyticAt ℂ (IteratedPartialDerivative α F) z := analyticAt_foldr_partialDeriv_list _ (hF z)

theorem partialDeriv_iteratedPartialDerivative (α : Fin g →₀ ℕ) (k : Fin g) {F : (Fin g → ℂ) → ℂ} (hF : ∀ z, AnalyticAt ℂ F z) :
    partialDerivAt k (IteratedPartialDerivative α F) = IteratedPartialDerivative (α + Finsupp.single k 1) F := by
  funext z
  have hp : (k :: α.toMultiset.toList).Perm (α + Finsupp.single k 1).toMultiset.toList := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, Multiset.coe_toList, Multiset.coe_toList,
      Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul, add_comm, Multiset.singleton_add]
  exact eqOn_foldr_partialDeriv_of_perm isOpen_univ (fun z _ => hF z) hp (Set.mem_univ z)

theorem fin_castAdd_ne_natAdd (k k' : Fin g) : Fin.castAdd g k ≠ Fin.natAdd g k' := by
  intro h
  have h1 := congrArg Fin.val h
  simp at h1
  omega

theorem fderiv_chainRuleVariableValue (G : ι → (Fin g → ℂ) → ℂ) (hG : ∀ i z, AnalyticAt ℂ (G i) z) (v : ChainRuleVariable ι g)
    (δ : Fin (g + g) → ℂ) : DifferentiableAt ℂ (ChainRuleVariableValue G v) δ ∧
      ∀ j, fderiv ℂ (ChainRuleVariableValue G v) δ (Pi.single j 1) = ChainRulePolynomialEval G (CoordinateDerivation j v) δ := by
  rcases v with ⟨i, α⟩ | k'
  · have hd : DifferentiableAt ℂ (IteratedPartialDerivative α (G i)) (FirstCoordinatesProjection g δ) :=
      (analyticAt_iteratedPartialDerivative α (hG i) _).differentiableAt
    have he : ChainRuleVariableValue G (Sum.inl (i, α)) = IteratedPartialDerivative α (G i) ∘ FirstCoordinatesProjection g := rfl
    rw [he]
    refine ⟨hd.comp δ (FirstCoordinatesProjection g).differentiableAt, fun j => ?_⟩
    rw [fderiv_comp δ hd (FirstCoordinatesProjection g).differentiableAt, (FirstCoordinatesProjection g).fderiv, ContinuousLinearMap.comp_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · have h1 : FirstCoordinatesProjection g (Pi.single (Fin.castAdd g k) 1) = Pi.single k 1 := by
        funext k'
        simp only [firstCoordinatesProjection_apply, Pi.single_apply, (Fin.castAdd_injective g g).eq_iff]
      rw [h1]
      show partialDerivAt k (IteratedPartialDerivative α (G i)) _ = _
      rw [partialDeriv_iteratedPartialDerivative α k (hG i)]
      rw [CoordinateDerivation, Fin.addCases_left]
      simp [ChainRulePolynomialEval, ChainRuleVariableValue]
    · have h1 : FirstCoordinatesProjection g (Pi.single (Fin.natAdd g k) 1) = 0 := by
        funext k'
        show Pi.single (M := fun _ : Fin (g + g) => ℂ) (Fin.natAdd g k) (1 : ℂ) (Fin.castAdd g k') = 0
        rw [Pi.single_apply, if_neg (fin_castAdd_ne_natAdd k' k)]
      rw [h1, map_zero, CoordinateDerivation, Fin.addCases_right]
      simp [ChainRulePolynomialEval]
  · have he : ChainRuleVariableValue G (Sum.inr k') = fun δ : Fin (g + g) → ℂ => δ (Fin.natAdd g k') := rfl
    have hh := hasFDerivAt_apply (𝕜 := ℂ) (Fin.natAdd g k') δ
    rw [he]
    refine ⟨hh.differentiableAt, fun j => ?_⟩
    rw [hh.fderiv]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · show Pi.single (M := fun _ : Fin (g + g) => ℂ) (Fin.castAdd g k) (1 : ℂ) (Fin.natAdd g k') = _
      rw [Pi.single_apply, if_neg (fin_castAdd_ne_natAdd k k').symm, CoordinateDerivation, Fin.addCases_left]
      simp [ChainRulePolynomialEval]
    · by_cases h : k' = k
      · subst h
        show Pi.single (M := fun _ : Fin (g + g) => ℂ) (Fin.natAdd g k') (1 : ℂ) (Fin.natAdd g k') = _
        rw [Pi.single_eq_same, CoordinateDerivation, Fin.addCases_right]
        simp [ChainRulePolynomialEval]
      · have h2 : Fin.natAdd g k' ≠ Fin.natAdd g k := fun h3 => h (Fin.natAdd_injective g g h3)
        show Pi.single (M := fun _ : Fin (g + g) => ℂ) (Fin.natAdd g k) (1 : ℂ) (Fin.natAdd g k') = _
        rw [Pi.single_apply, if_neg h2, CoordinateDerivation, Fin.addCases_right]
        simp [ChainRulePolynomialEval, h]

theorem fderiv_chainRulePolynomialEval (G : ι → (Fin g → ℂ) → ℂ) (hG : ∀ i z, AnalyticAt ℂ (G i) z)
    (N : MvPolynomial (ChainRuleVariable ι g) ℤ) : ∀ δ, DifferentiableAt ℂ (ChainRulePolynomialEval G N) δ ∧
      ∀ j, fderiv ℂ (ChainRulePolynomialEval G N) δ (Pi.single j 1) = ChainRulePolynomialEval G (mkDerivation ℤ (CoordinateDerivation j) N) δ := by
  refine MvPolynomial.induction_on (motive := fun N => ∀ δ, DifferentiableAt ℂ (ChainRulePolynomialEval G N) δ ∧
      ∀ j, fderiv ℂ (ChainRulePolynomialEval G N) δ (Pi.single j 1) = ChainRulePolynomialEval G (mkDerivation ℤ (CoordinateDerivation j) N) δ) N ?_ ?_ ?_
  · intro a δ
    have he : ChainRulePolynomialEval G (C a) = fun _ => (a : ℂ) := by funext δ; simp [ChainRulePolynomialEval]
    rw [he]
    refine ⟨differentiableAt_const _, fun j => ?_⟩
    rw [(hasFDerivAt_const (a : ℂ) δ).fderiv, derivation_C]
    simp [ChainRulePolynomialEval]
  · intro p q hp hq δ
    have he : ChainRulePolynomialEval G (p + q) = fun δ => ChainRulePolynomialEval G p δ + ChainRulePolynomialEval G q δ := by
      funext δ; simp [ChainRulePolynomialEval]
    rw [he]
    have hh := (hp δ).1.hasFDerivAt.add (hq δ).1.hasFDerivAt
    refine ⟨hh.differentiableAt, fun j => ?_⟩
    have e2 : fderiv ℂ (fun δ => ChainRulePolynomialEval G p δ + ChainRulePolynomialEval G q δ) δ = _ := hh.fderiv
    rw [e2, ContinuousLinearMap.add_apply, (hp δ).2 j, (hq δ).2 j, map_add]
    simp [ChainRulePolynomialEval]
  · intro p v hp δ
    have he : ChainRulePolynomialEval G (p * X v) = fun δ => ChainRulePolynomialEval G p δ * ChainRuleVariableValue G v δ := by
      funext δ; simp [ChainRulePolynomialEval]
    rw [he]
    have hv := fderiv_chainRuleVariableValue G hG v δ
    have hh := (hp δ).1.hasFDerivAt.mul hv.1.hasFDerivAt
    refine ⟨hh.differentiableAt, fun j => ?_⟩
    have e2 : fderiv ℂ (fun δ => ChainRulePolynomialEval G p δ * ChainRuleVariableValue G v δ) δ = _ := hh.fderiv
    rw [e2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smul_apply, hv.2 j, (hp δ).2 j, Derivation.leibniz, mkDerivation_X]
    simp [ChainRulePolynomialEval, smul_eq_mul]

theorem fderiv_div_pow_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℂ} {x : E}
    (hf : DifferentiableAt ℂ f x) (hh : DifferentiableAt ℂ h x) (hx : h x ≠ 0) (p : ℕ) (u : E) :
    fderiv ℂ (fun y => f y / h y ^ p) x u =
      (h x * fderiv ℂ f x u - p * f x * fderiv ℂ h x u) / h x ^ (p + 1) := by
  have hhp : DifferentiableAt ℂ (h ^ p) x := hh.pow p
  have hi : DifferentiableAt ℂ (h ^ p)⁻¹ x := hhp.inv (by simpa using pow_ne_zero p hx)
  have hq : DifferentiableAt ℂ (fun y => f y / h y ^ p) x := by
    have e : (fun y => f y / h y ^ p) = f * (h ^ p)⁻¹ := by
      funext y; simp [div_eq_mul_inv]
    rw [e]; exact hf.mul hi
  have hev : ((fun y => f y / h y ^ p) * h ^ p : E → ℂ) =ᶠ[𝓝 x] f := by
    filter_upwards [hh.continuousAt.eventually_ne hx] with y hy
    simp [div_mul_cancel₀ _ (pow_ne_zero p hy)]
  have h1 := hev.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_mul hq hhp, fderiv_pow p hh] at h1
  have h2 := congrArg (fun L => L u) h1
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply] at h2
  rw [eq_div_iff (pow_ne_zero _ hx)]
  set Q := fderiv ℂ (fun y => f y / h y ^ p) x u
  rcases p with _ | n
  · simp only [nsmul_eq_mul] at h2
    push_cast at h2 ⊢
    linear_combination h x * h2
  · have key : f x / h x ^ (n + 1) * h x ^ (n + 1) = f x := div_mul_cancel₀ _ (pow_ne_zero _ hx)
    set Z := f x / h x ^ (n + 1)
    simp only [nsmul_eq_mul, Nat.add_sub_cancel] at h2
    push_cast at h2 ⊢
    linear_combination h x * h2 - ((n : ℂ) + 1) * fderiv ℂ h x u * key

def BaseJetVariable (o : ι) : ChainRuleVariable ι g := Sum.inl (o, 0)

def IteratedDerivativeNumerator (o : ι) (N₀ : MvPolynomial (ChainRuleVariable ι g) ℤ) (m : ℕ) :
    List (Fin (g + g)) → MvPolynomial (ChainRuleVariable ι g) ℤ
  | [] => N₀
  | j :: L => X (BaseJetVariable o) * mkDerivation ℤ (CoordinateDerivation j) (IteratedDerivativeNumerator o N₀ m L) -
      C ((m + L.length : ℕ) : ℤ) * IteratedDerivativeNumerator o N₀ m L * CoordinateDerivation j (BaseJetVariable o)

theorem chainRulePolynomialEval_baseJetVariable (G : ι → (Fin g → ℂ) → ℂ) (o : ι) (δ : Fin (g + g) → ℂ) :
    ChainRulePolynomialEval G (X (BaseJetVariable o)) δ = G o (FirstCoordinatesProjection g δ) := by
  simp [ChainRulePolynomialEval, BaseJetVariable, ChainRuleVariableValue, iteratedPartialDerivative_zero]

theorem foldr_partialDeriv_eq_numerator_div_pow (G : ι → (Fin g → ℂ) → ℂ) (hG : ∀ i z, AnalyticAt ℂ (G i) z) (o : ι)
    (N₀ : MvPolynomial (ChainRuleVariable ι g) ℤ) (m : ℕ) (H : (Fin (g + g) → ℂ) → ℂ)
    (hH : ∀ δ, H δ = ChainRulePolynomialEval G N₀ δ / G o (FirstCoordinatesProjection g δ) ^ m) (L : List (Fin (g + g))) :
    ∀ δ, G o (FirstCoordinatesProjection g δ) ≠ 0 →
      L.foldr partialDerivAt H δ = ChainRulePolynomialEval G (IteratedDerivativeNumerator o N₀ m L) δ / G o (FirstCoordinatesProjection g δ) ^ (m + L.length) := by
  have hc : Continuous fun δ => G o (FirstCoordinatesProjection g δ) :=
    (continuous_iff_continuousAt.2 fun z => (hG o z).continuousAt).comp (FirstCoordinatesProjection g).continuous
  have hU : IsOpen {δ : Fin (g + g) → ℂ | G o (FirstCoordinatesProjection g δ) ≠ 0} := isOpen_ne_fun hc continuous_const
  induction L with
  | nil => intro δ _; simp [IteratedDerivativeNumerator, hH]
  | cons j L ih =>
    intro δ hδ
    have heq : Set.EqOn (L.foldr partialDerivAt H) (fun δ => ChainRulePolynomialEval G (IteratedDerivativeNumerator o N₀ m L) δ /
        ChainRulePolynomialEval G (X (BaseJetVariable o)) δ ^ (m + L.length)) {δ | G o (FirstCoordinatesProjection g δ) ≠ 0} :=
      fun δ hδ => by rw [ih δ hδ]; simp only [chainRulePolynomialEval_baseJetVariable]
    have h1 := eqOn_partialDeriv_of_eqOn hU heq j hδ
    show partialDerivAt j (L.foldr partialDerivAt H) δ = _
    rw [h1]
    have hd := fderiv_chainRulePolynomialEval G hG (IteratedDerivativeNumerator o N₀ m L) δ
    have ht := fderiv_chainRulePolynomialEval G hG (X (BaseJetVariable o)) δ
    have hx : ChainRulePolynomialEval G (X (BaseJetVariable o)) δ ≠ 0 := by rwa [chainRulePolynomialEval_baseJetVariable]
    show fderiv ℂ _ δ (Pi.single j 1) = _
    rw [fderiv_div_pow_apply hd.1 ht.1 hx, hd.2 j, ht.2 j, chainRulePolynomialEval_baseJetVariable, mkDerivation_X]
    have hn : ChainRulePolynomialEval G (IteratedDerivativeNumerator o N₀ m (j :: L)) δ = ChainRulePolynomialEval G (X (BaseJetVariable o)) δ *
        ChainRulePolynomialEval G (mkDerivation ℤ (CoordinateDerivation j) (IteratedDerivativeNumerator o N₀ m L)) δ -
        ((m + L.length : ℕ) : ℂ) * ChainRulePolynomialEval G (IteratedDerivativeNumerator o N₀ m L) δ * ChainRulePolynomialEval G (CoordinateDerivation j (BaseJetVariable o)) δ := by
      simp only [IteratedDerivativeNumerator, ChainRulePolynomialEval, map_sub, map_mul, aeval_C]
      simp
    rw [hn, chainRulePolynomialEval_baseJetVariable, List.length_cons, ← add_assoc]

end

end MumfordTateTateForms.LG
