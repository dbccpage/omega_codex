import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FieldsAndFrobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (kp Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.PotentialModularityFields
variable {l : ℕ} [Fact l.Prime]

theorem farZ (ch : TotallyRealModularity.ChebotarevDegreeOne₂) {k F₀ X : Fld} {Z : Finset (Ideal Zb)} (far : U.Far k F₀ X Z) (fF₀ : FiniteDimensional ℚ F₀)
    (kF₀ : kp k ≤ F₀) (fX : FiniteDimensional ℚ X) (gX : GalOver ⊥ X) (B : Finset ℕ) :
    ∃ Z' : Finset (Ideal Zb), (∀ P ∈ Z', P.IsMaximal ∧ Off B P) ∧ U.Far k F₀ X Z' := by
  obtain ⟨Ft, gF, F₀Ft, fFt, -, dk⟩ := exists_galoisClosure_unramIn_split (l := 2) kF₀ fF₀
  have fN : FiniteDimensional ℚ ↥(Ft ⊔ X) := AutomorphyLiftingStatement.fd_sup fFt fX
  have : Finite (G ⧸ Gal (Ft ⊔ X)) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal _)
  have := Fintype.ofFinite (G ⧸ Gal (Ft ⊔ X))
  have ex : ∀ c : G ⧸ Gal (Ft ⊔ X), ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ Dec P ≤ Gal Ft ∧
      ∀ a ∈ Gal Ft, (QuotientGroup.mk a : G ⧸ Gal (Ft ⊔ X)) = c → ∃ φ ∈ Dec P, φ⁻¹ * a ∈ Gal (Ft ⊔ X) := by
    intro c
    by_cases h : ∃ a₀ ∈ Gal Ft, (QuotientGroup.mk a₀ : G ⧸ Gal (Ft ⊔ X)) = c
    · obtain ⟨a₀, m, e⟩ := h
      obtain ⟨P, hP, o, d, -, φ, f, hφ⟩ := ch Ft (Ft ⊔ X) le_sup_left fN a₀ m B
      have := hP
      refine ⟨P, hP, o, d, fun a _ ea => ⟨φ, (WeilDeligneTheory.frob_loc f).1, ?_⟩⟩
      have e2 : a₀⁻¹ * a ∈ Gal (Ft ⊔ X) := QuotientGroup.eq.1 (e.trans ea.symm)
      have := (Gal (Ft ⊔ X)).mul_mem hφ e2
      simpa [mul_assoc] using this
    · obtain ⟨P, hP, o, d, -⟩ := ch Ft (Ft ⊔ X) le_sup_left fN 1 (one_mem _) B
      exact ⟨P, hP, o, d, fun a m e => (h ⟨a, m, e⟩).elim⟩
  choose Pc h1 h2 h3 h4 using ex
  refine ⟨Finset.univ.image Pc, fun P m => ?_, ⟨fun P m => ?_, fun g hg => ?_⟩⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 m
    exact ⟨h1 c, h2 c⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 m
    exact ⟨h1 c, fun x hx => (TotallyRealModularity.SolubleFieldChebotarev.dec_smul gF hx (h3 c)).trans (Gal_anti F₀Ft)⟩
  · obtain ⟨P, m, P', m', a, ha, b, hb, e⟩ := far.gen g hg
    have aF : a ∈ Gal Ft := dk P (far.spl P m).2 ha
    have bF : b ∈ Gal Ft := dk P' (far.spl P' m').2 hb
    obtain ⟨φ, fa, ea⟩ := h4 _ a aF rfl
    obtain ⟨ψ, fb, eb⟩ := h4 _ b bF rfl
    refine ⟨_, Finset.mem_image_of_mem Pc (Finset.mem_univ _), _, Finset.mem_image_of_mem Pc (Finset.mem_univ _),
      φ, fa, ψ, fb, ?_⟩
    have ex' := Gal_anti (le_sup_right : X ≤ Ft ⊔ X) ea
    have ey := Gal_anti (le_sup_right : X ≤ Ft ⊔ X) eb
    have n := gX.2 ψ⁻¹ (top_mem _) _ ex'
    have := (Gal X).mul_mem ((Gal X).mul_mem n ey) e
    have e3 : ψ⁻¹ * (φ⁻¹ * a) * ψ⁻¹⁻¹ * (ψ⁻¹ * b) * ((a * b)⁻¹ * g) = (φ * ψ)⁻¹ * g := by group
    rwa [e3] at this

theorem coef1 (a b : ℂ) : ((X - C a) * (X - C b) : ℂ[X]).coeff 1 = -(a + b) := by
  have : ((X - C a) * (X - C b) : ℂ[X]) = X ^ 2 + C (-(a + b)) * X + C (a * b) := by
    simp only [map_neg, map_add, map_mul]
    ring
  rw [this]
  simp [coeff_X, coeff_C]

theorem pure_up {k F : Fld} [NumberField k] [NumberField F] (kF : k ≤ F) {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∉ P)
    {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} (hR : IsHom (Gal k) (gen R)) (un : Unram k P R)
    (hdet : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1)
    (pure : ∀ φ, IsFrob k P φ → ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq k P : ℝ))
    {φ : G} (hφ : IsFrob F P φ) : ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq F P : ℝ) := by
  have := hP
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob k P
  obtain ⟨t, et, bt⟩ := pure ψ hψ
  have q0 : (0 : ℝ) ≤ 4 * (GaloisComparison.qq k P : ℝ) - t ^ 2 := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 4 * (GaloisComparison.qq k P : ℝ) - t ^ 2 := ⟨√_, Real.sq_sqrt q0⟩
  let α : ℂ := ⟨t / 2, s / 2⟩
  have nα : Complex.normSq α = (GaloisComparison.qq k P : ℝ) := by
    simp only [Complex.normSq_apply, α]
    nlinarith
  have sα : α + (starRingEnd ℂ) α = (t : ℂ) := by
    apply Complex.ext <;> simp [α]
  have pα : α * (starRingEnd ℂ) α = (GaloisComparison.qq k P : ℂ) := by
    rw [Complex.mul_conj, nα]
    simp
  have same : ∀ ψ', IsFrob k P ψ' → gen R ψ'⁻¹ = gen R ψ⁻¹ := fun ψ' h' => by
    have i := (WeilDeligneTheory.isDeg_iff h').1 (WeilDeligneTheory.frob_iff.1 hψ)
    have i1 : ψ'⁻¹ * ψ ∈ Ine P ⊓ Gal k := by
      have i' : ψ'⁻¹ * ψ ∈ WeilDeligneTheory.LocalInertiaGroup k P := by simpa using i
      exact i'
    have u : gen R (ψ'⁻¹ * ψ) = 1 := by
      have := un _ i1
      simp [gen, this]
    have := hR _ i1.2 _ ((Gal k).inv_mem hψ.1)
    rw [mul_inv_cancel_right, u, one_mul] at this
    exact this
  have dψ : ι (gen R ψ⁻¹).val.det = (GaloisComparison.qq k P : ℂ) := by
    have h1 := hdet _ ((Gal k).inv_mem hψ.1)
    have h2 := LocalLiftingRing.B.eps_frob hP lP hψ
    have h3 : eps l ψ * eps l ψ⁻¹ = 1 := by
      rw [← LocalLiftingRing.B.eps_mul, mul_inv_cancel]
      exact LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP lP (one_mem _)
    have h4 : (gen R ψ⁻¹).val.det = eps l ψ := by
      calc (gen R ψ⁻¹).val.det = (eps l ψ * eps l ψ⁻¹) * (gen R ψ⁻¹).val.det := by rw [h3, one_mul]
        _ = eps l ψ := by rw [mul_assoc, h1, mul_one]
    rw [h4, h2, map_natCast]
  have fr : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k P R (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol {α, (starRingEnd ℂ) α}) := ⟨un, fun ψ' h' => by
    rw [same ψ' h', Matrix.charpoly_fin_two]
    have e1 : ι.toRingHom (gen R ψ⁻¹).val.trace = α + (starRingEnd ℂ) α := by rw [sα]; exact et
    have e2 : ι.toRingHom (gen R ψ⁻¹).val.det = α * (starRingEnd ℂ) α := by rw [pα]; exact dψ
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      e1, e2, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, map_add, map_mul]
    ring⟩
  have hq := PolarisedDeformation.b6b.residueCard_eq_pow_fd kF hP
  have e := PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow kF hR fr hq hφ
  set f := AutomorphicTensorProduct.fd kF (PolarisedDeformation.pt F P hP).v with hf
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) e
  simp only [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton, coef1, Matrix.charpoly_fin_two] at c1
  have tr : ι (gen R φ⁻¹).val.trace = α ^ f + (starRingEnd ℂ) (α ^ f) := by
    have c2 : -(ι.toRingHom (gen R φ⁻¹).val.trace) = -(α ^ f + (starRingEnd ℂ) α ^ f) := by
      rw [← c1]
      simp [coeff_X, coeff_C]
    rw [map_pow]
    exact neg_injective c2
  refine ⟨2 * (α ^ f).re, ?_, ?_⟩
  · rw [tr, Complex.add_conj]
  · have n1 : Complex.normSq (α ^ f) = (GaloisComparison.qq F P : ℝ) := by
      rw [map_pow, nα, hq]
      simp
    rw [← n1, Complex.normSq_apply]
    nlinarith [mul_self_nonneg (α ^ f).im]

end ModularityOverCMFields.PotentialModularityFields
