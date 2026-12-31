import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.EulerProducts
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DivisorPushforward₃
open HE HR
open InductionInGroup BrauerInductionTensorProduct InductiveInvariant LocalFrobenius ProductOverDivisor EulerProducts₂
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' : Subgroup (GK K)} {Z S : ValuationSubringSet K} {B : Type} [CommGroup B] {s : ClosureValuationSubring K}
  {c c' : ClosureValuationSubring K → ℤ} {d d' : ℕ}
theorem hom {W : MatrixValuedFunction (GK K) R d} (hW : IsMultiplicativeOn₄ H W) : ∃ φ : H →* Rˣ, ∀ g : H, (φ g : R) = (W g).det :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => (W g).det, by simp [hW.1]⟩, fun a b => by
    simp only [Subgroup.coe_mul, hW.2 _ a.2 _ b.2, Matrix.det_mul]⟩, fun _ => rfl⟩
theorem exists_units_eq_det {W : MatrixValuedFunction (GK K) R d} (hW : IsMultiplicativeOn₄ H W) : ∃ δ : GK K → Rˣ, ∀ g ∈ H, (δ g : R) = (W g).det := by
  obtain ⟨φ, h⟩ := hom hW
  exact ⟨fun g => if h : g ∈ H then φ ⟨g, h⟩ else 1, fun g hg => by simp only [dif_pos hg, h]⟩
theorem zpow_sum {ι : Type} (a : B) (s : Finset ι) (n : ι → ℤ) : a ^ ∑ i ∈ s, n i = ∏ i ∈ s, a ^ n i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]
def pu (p : ℕ) (H H' : Subgroup (GK K)) (c : ClosureValuationSubring K → ℤ) (s : ClosureValuationSubring K) : ℤ :=
  ∑ᶠ (o : PlaceOrbitQuotient H') (_ : ∃ g ∈ H, act g s = o.out), c o.out * (dg p H' o.out / dg p H s : ℕ)
theorem pushforward_eq_zero (h : ∀ o : PlaceOrbitQuotient H', (∃ g ∈ H, act g s = o.out) → c o.out = 0) : pu p H H' c s = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun o => (finsum_congr fun ho => by rw [h o ho, zero_mul]).trans finsum_zero
theorem divisor_eq_zero_of_not_isPlaceOff (hc : ∀ s, c s ≠ 0 → IsPlaceOff S s) (hs : ¬ IsPlaceOff S s) (o : PlaceOrbitQuotient H') (ho : ∃ g ∈ H, act g s = o.out) : c o.out = 0 := by
  obtain ⟨g, -, e⟩ := ho
  by_contra h0
  have := of_act g⁻¹ (hc _ h0)
  rw [← e, act_inv] at this
  exact hs this
theorem finite_support_pu (hc : IsInvariantDivisorOff H' S c) : {o : PlaceOrbitQuotient H | pu p H H' c o.out ≠ 0}.Finite := by
  refine (hc.2.1.image fun o => mk H o.out).subset fun o ho => ?_
  by_contra h0
  exact ho (pushforward_eq_zero fun o' h' => by_contra fun h1 => h0 ⟨o', h1, (mk_eq' o).2 h'⟩)
theorem pushforward_act₂ {g : GK K} (hg : g ∈ H) : pu p H H' c (act g s) = pu p H H' c s := by
  have : ∀ t, (∃ x ∈ H, act x (act g s) = t) ↔ ∃ x ∈ H, act x s = t := fun t =>
    ⟨(eqv H).trans ⟨g, hg, rfl⟩, (eqv H).trans ((eqv H).symm ⟨g, hg, rfl⟩)⟩
  simp only [pu, this, frobeniusDegree_act_eq hg]
theorem prodOverDivisor_sum {ι : Type} [Fintype ι] (e : ι → ClosureValuationSubring K → ℤ) (ε : ι → ℤ) (he : ∀ i, {o : PlaceOrbitQuotient H | e i o.out ≠ 0}.Finite)
    (h : ∀ s, c s = ∑ i, ε i * e i s) (f : GK K → B) : FrobeniusProductOverDivisor p H c f = ∏ i, FrobeniusProductOverDivisor p H (e i) f ^ ε i := by
  have : ∀ i, FrobeniusProductOverDivisor p H (e i) f ^ ε i = ∏ᶠ o : PlaceOrbitQuotient H, (f (fr p H o.out)⁻¹ ^ e i o.out) ^ ε i := fun i =>
    (zpowGroupHom (ε i) : B →* B).map_finprod (finite_mulSupport_zpow_divisor (he i) _)
  simp only [this]
  rw [← finprod_prod_comm]
  · refine finprod_congr fun o => ?_
    rw [h, zpow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
  · exact fun i _ => (he i).subset fun o ho e => ho (by simp only [e, zpow_zero, one_zpow])
variable (E : LocalFrobeniusFacts p K)
include E
theorem dv_eq_pd_det (h : IsOpenGaloisSubgroup₂ H) (h1 : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite) (h2 : c ⊤ = 0) {W : MatrixValuedFunction (GK K) R d} (hW : IsMultiplicativeOn₄ H W) {δ : GK K → Rˣ}
    (hδ : ∀ g ∈ H, (δ g : R) = (W g).det) : dv p H W c = FrobeniusProductOverDivisor p H c δ := by
  obtain ⟨φ, hφ⟩ := hom hW
  refine Eq.trans (finprod_congr fun o => ?_) ((Units.coeHom R).map_finprod (finite_mulSupport_zpow_divisor h1 _)).symm
  by_cases h0 : c o.out = 0
  · simp [h0, hW.1]
  have hm := H.inv_mem (E H h o.out fun e => h0 (e ▸ h2)).1
  have : δ _ = φ ⟨_, hm⟩ := Units.ext ((hδ _ hm).trans (hφ ⟨_, hm⟩).symm)
  rw [this, ← map_zpow, Units.coeHom_apply, hφ, Subgroup.coe_zpow, inv_zpow']
theorem pd_eq_pd_pu (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hc : IsInvariantDivisorOff H' S c) {W : MatrixValuedFunction (GK K) R d} (hW : IsMultiplicativeOn₄ H W)
    (hS : ∀ g ∈ H, g ∈ InertiaOff₂ S → W g = 1) {δ : GK K → Rˣ} (hδ : ∀ g ∈ H, (δ g : R) = (W g).det) :
    FrobeniusProductOverDivisor p H' c δ = FrobeniusProductOverDivisor p H (pu p H H' c) δ := by
  obtain ⟨φ, hφ⟩ := hom hW
  have e0 : ∀ g : H, δ g = φ g := fun g => Units.ext ((hδ _ g.2).trans (hφ g).symm)
  rw [FrobeniusProductOverDivisor, fp H _ (finite_mulSupport_zpow_divisor hc.2.1 _)]
  refine finprod_congr fun o => ?_
  by_cases ho : IsPlaceOff S o.out
  swap
  · rw [pushforward_eq_zero (divisor_eq_zero_of_not_isPlaceOff hc.2.2 ho), zpow_zero]
    exact finprod_eq_one_of_forall_eq_one fun o' => (finprod_congr fun h0 => by
      rw [divisor_eq_zero_of_not_isPlaceOff hc.2.2 ho o' h0, zpow_zero]).trans finprod_one
  obtain ⟨T, hT, -⟩ := fib E h h' hl ho.1
  simp only [pu, ← hT]
  rw [finprod_mem_finset_eq_prod, finsum_mem_finset_eq_sum, zpow_sum]
  refine Finset.prod_congr rfl fun x hx => ?_
  obtain ⟨g, hg, e⟩ := (hT x).1 hx
  have h3 := (lf E h h' hl ho.1 hg).2
  have m1 := (E H h _ ho.1).1
  have m2 := hl (E H' h' _ (act_ne g ho.1)).1
  rw [e] at h3 m2
  have h4 : φ (⟨g, hg⟩⁻¹ * ⟨_, m2⟩ * ⟨g, hg⟩ * (⟨_, m1⟩ ^ (dg p H' x.out / dg p H o.out))⁻¹) = 1 :=
    Units.ext (by rw [hφ, hS _ (Subtype.prop _) ⟨_, ho, h3⟩, Matrix.det_one, Units.val_one])
  rw [map_mul, map_mul, map_mul, mul_right_comm (φ _), ← map_mul, inv_mul_cancel, map_one, one_mul, map_inv, mul_inv_eq_one, map_pow] at h4
  rw [mul_comm, zpow_mul, zpow_natCast]
  congr 1
  exact (e0 ⟨_, m2⟩⁻¹).trans (by rw [map_inv, h4, ← inv_pow, ← map_inv, ← e0]; rfl)
theorem pushforward_add (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hs : s ≠ ⊤) : pu p H H' (c + c') s = pu p H H' c s + pu p H H' c' s := by
  obtain ⟨T, hT, -⟩ := fib E h h' hl hs
  simp only [pu, ← hT, finsum_mem_finset_eq_sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem pushforward_eq_relIndex_mul (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hs : s ≠ ⊤) (h1 : ∀ g ∈ H, ∀ s, c (act g s) = c s)
    (h2 : ∀ s, c' s * ee H s = c s * ee H' s) : pu p H H' c' s = H'.relIndex H * c s := by
  obtain ⟨T, hT, e⟩ := fib E h h' hl hs
  simp only [pu, ← hT, finsum_mem_finset_eq_sum]
  have h0 : ((ee H s * dg p H s : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero (E H h s hs).2.2.1 (frobeniusDegree_ne_zero E h hs))
  refine mul_right_cancel₀ h0 ?_
  rw [mul_right_comm, ← Nat.cast_mul, ← e, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨g, hg, e⟩ := (hT x).1 hx
  have h3 := congrArg (Nat.cast (R := ℤ)) (Nat.div_mul_cancel (lf E h h' hl hs hg).1)
  have h4 := h2 (act g s)
  rw [ramificationIdx_act_eq_of_open E h hs hg, h1 g hg] at h4
  rw [← e, Nat.cast_mul, Nat.cast_mul, ← h3, Nat.cast_mul, mul_mul_mul_comm, h4]
  ring
theorem topTermTwistingFormula_iff (L : EulerProductFacts p K R) (h : IsOpenGaloisSubgroup₂ H) (h1 : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite) (h2 : c ⊤ = 0) {σ : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R d'}
    (hσ : IsMultiplicativeOn₄ H σ) (hW : IsMultiplicativeOn₄ H W) (z1 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → σ g = 1) (z2 : ∀ g ∈ H, g ∈ InertiaOff₂ Z → W g = 1) {δ : GK K → Rˣ}
    (hδ : ∀ g ∈ H, (δ g : R) = (W g).det) :
    TopTermTwistingFormula p H Z σ W c ↔ ∃ x, Tr p Z H (k1 σ) x ∧ Tr p Z H (k2 σ W) (x ^ d' * MonoidHom.inr _ _ (FrobeniusProductOverDivisor p H c δ)) := by
  have c1 : IsNormalizedPolynomialClassFunction H Z (k1 σ) := by
    have := cf_k2_of_trivial_on_iz (W := o1 1) hσ (isMultiplicativeOn_rankOne_iff.2 ⟨rfl, fun _ _ _ _ => by simp⟩) z1 fun _ _ _ => o1_one.2 rfl
    rwa [k2_o1, show sc 1 σ = σ from funext fun g => one_smul _ _] at this
  rw [TopTermTwistingFormula, dv_eq_pd_det E h h1 h2 hW hδ]
  constructor
  · rintro ⟨n, t, a, b⟩
    obtain ⟨u, rfl⟩ := ((L H Z _ _ h).1 _ _ n t c1 c1 a).2.1
    exact ⟨(Multiplicative.ofAdd n, u), ⟨h, c1, a⟩, h, cf_k2_of_trivial_on_iz hσ hW z1 z2, by simpa using b⟩
  · rintro ⟨x, a, b⟩
    exact ⟨_, _, a.2.2, by simpa using b.2.2⟩

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.DivisorPushforward₃
