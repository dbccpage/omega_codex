import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RootRatios.CharacterFields
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.r15_2
open ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ} [Fact p.Prime]

theorem p_nonunit (k : PadicCoefficientRing₂ p) : (p : k.O) ∈ nonunits k.O := by
  intro h
  have : Algebra.IsIntegral ℤ_[p] k.O := Algebra.IsIntegral.of_finite ℤ_[p] k.O
  have hi : (algebraMap ℤ_[p] k.O).IsIntegral := algebraMap_isIntegral_iff.2 this
  have hl : IsLocalHom (algebraMap ℤ_[p] k.O) := hi.isLocalHom (by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    by_contra h0
    rw [PadicInt.unitCoeff_spec h0, map_mul, map_pow, map_natCast] at hx
    exact mul_ne_zero ((PadicInt.unitCoeff h0).isUnit.map (algebraMap ℤ_[p] k.O)).ne_zero
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hx)
  have h' : IsUnit (algebraMap ℤ_[p] k.O (p : ℤ_[p])) := by rwa [map_natCast]
  exact PadicInt.p_nonunit (IsLocalHom.map_nonunit _ h')

theorem exists_h {k : PadicCoefficientRing₂ p} {m : ℕ} {T : Type} [CommRing T] [Algebra (WeightAlgebra k m) T] [Module.Finite (WeightAlgebra k m) T]
    (Q : Ideal T) [hQ : Q.IsPrime] (h : Algebra.IsEtaleAt (WeightAlgebra k m) Q) :
    ∃ f : T, f ∉ Q ∧ Algebra.Etale (WeightAlgebra k m) (Localization.Away f) := by
  have : Algebra.FinitePresentation (WeightAlgebra k m) T := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨_, ⟨f, rfl⟩, hf, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (⟨Q, hQ⟩ : PrimeSpectrum T) ∈ Algebra.etaleLocus (WeightAlgebra k m) T from h) Algebra.isOpen_etaleLocus
  exact ⟨f, hf, Algebra.basicOpen_subset_etaleLocus_iff_etale.1 hsub⟩

theorem pow_jacobson_map {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (f : A →+* B)
    [IsLocalHom f] {n : ℕ} {x : A} (h : x ∈ Ring.jacobson A ^ n) : f x ∈ Ring.jacobson B ^ n := by
  have h1 : (Ring.jacobson A).map f ≤ Ring.jacobson B := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.ringJacobson_eq_maximalIdeal]
    rw [Ideal.map_le_iff_le_comap]
    exact fun x hx hu => hx (IsLocalHom.map_nonunit (f := f) x hu)
  exact Ideal.pow_right_mono h1 n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h)

theorem integral_of_root {T R ι : Type} [CommRing T] [CommRing R] [Fintype ι] (f : T →+* R) {N : ℕ} (Q : T[X])
    (hdeg : Q.natDegree ≤ N) (al : ι → R) (i : ι) (hu : IsUnit (al i))
    (h : Q.map f = ∏ j, (1 - C (al j) * Polynomial.X)) :
    (Q.coeff 0 = 1 → f.IsIntegralElem (al i)) ∧
      (IsUnit (Q.coeff N) → ∀ b, b * al i = 1 → f.IsIntegralElem b) := by
  have hz : ∀ b, b * al i = 1 → Q.eval₂ f b = 0 := by
    intro b hb
    rw [Polynomial.eval₂_eq_eval_map, h, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [mul_comm (al i) b, hb]
  constructor
  · intro h0
    obtain ⟨u, hu⟩ := hu
    refine ⟨Q.reflect N, monic_of_natDegree_le_of_coeff_eq_one N ?_ ?_, ?_⟩
    · exact (Polynomial.natDegree_reflect_le).trans (max_le le_rfl hdeg)
    · rw [Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, h0]
    · rw [← hu]
      letI : Invertible ((u⁻¹ : Rˣ) : R) := (u⁻¹).invertible
      have e := Polynomial.eval₂_reflect_eq_zero_iff f ((u⁻¹ : Rˣ) : R) N Q hdeg
      rw [hz _ (by rw [← hu, Units.inv_mul])] at e
      have e2 : ⅟((u⁻¹ : Rˣ) : R) = (u : R) := invOf_eq_right_inv (by simp)
      rw [e2] at e
      exact e.2 rfl
  · intro hN b hb
    obtain ⟨u, hu⟩ := hN
    refine ⟨C (↑u⁻¹ : T) * Q, monic_of_natDegree_le_of_coeff_eq_one N ?_ ?_, ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg
    · rw [Polynomial.coeff_C_mul, ← hu, Units.inv_mul]
    · rw [Polynomial.eval₂_mul, hz b hb, mul_zero]

theorem natDegree_prod_le {R ι : Type} [CommRing R] [Fintype ι] (v : ι → R) :
    (∏ j, (1 - C (v j) * Polynomial.X)).natDegree ≤ Fintype.card ι := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

theorem isUnit_coeff_prod {R ι : Type} [CommRing R] [Fintype ι] (v : ι → R) (hv : ∀ j, IsUnit (v j)) :
    IsUnit ((∏ j, (1 - C (v j) * Polynomial.X)).coeff (Fintype.card ι)) := by
  have h := Polynomial.coeff_prod_of_natDegree_le (s := Finset.univ) (f := fun j => 1 - C (v j) * Polynomial.X) 1
    (fun j _ => (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)))
  rw [mul_one, Finset.card_univ] at h
  rw [h, IsUnit.prod_univ_iff]
  intro j
  simp [coeff_one, hv j]

variable {D₀ D : Setting p} {k : PadicCoefficientRing₂ p} {m : ℕ} {X : Fam D k m} {ρ : Det D.GK (ZMod p) X.T} (a : AxOn D₀ X ρ)

include a in
theorem coeff_unit (g : D.GK) (hT : IsLocalRing X.T) : IsUnit ((ρ.poly g).coeff p) := by
  have := a.loc
  refine @IsLocalHom.map_nonunit _ _ _ _ _ _ a.ax a.loc _ ?_
  rw [← Polynomial.coeff_map, a.rho g]
  have hd : IsUnit (a.r ⟨g, a.hK g.2⟩).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit (⟨g, a.hK g.2⟩ : D₀.GK)).map a.r)
  set M := a.r ⟨g, a.hK g.2⟩ with hM
  have e : M.charpolyRev.coeff p = (-1) ^ p * M.det := by
    rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, ZMod.card,
      Polynomial.revAt_le le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff M, ZMod.card, ← mul_assoc, ← mul_pow]
    simp
  rw [e]
  exact ((isUnit_one.neg).pow p).mul hd

theorem integral_div (hB : HatBasic) (hN : IsNoetherianRing X.T) (hdeg : ∀ w, Tame w → (X.H w).coeff 0 = 1 ∧ (X.H w).natDegree ≤ p)
    {w : Place p} (hw : Tame w) {g : D.GK} {α β : ZMod p → Hat a.P} (hr : Roots a w g α β) {l : ZMod p} {x : Hat a.P}
    (hx : x * β l = α l) : (∃ q : X.T[X], q.Monic ∧ q.eval₂ (toHat a.P) x = 0) ∧ IsUnit x := by
  obtain ⟨hD, -, hL, -, -⟩ := X.cover
  have hinj : Function.Injective (toHat a.P) := (hB X.T a.P).2.1 hD
  obtain ⟨u, hu⟩ := (hr.unit l).2
  have hPd : (ρ.poly g).natDegree ≤ p := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hr.P]
    exact (natDegree_prod_le β).trans (ZMod.card p).le
  have h1 := (integral_of_root (toHat a.P) _ (hdeg w hw).2 α l (hr.unit l).1 hr.H).1 (hdeg w hw).1
  have h2 := (integral_of_root (toHat a.P) _ hPd β l (hr.unit l).2 hr.P).2 (coeff_unit a g hL) _
    (show ((u⁻¹ : (Hat a.P)ˣ) : Hat a.P) * β l = 1 by rw [← hu, Units.inv_mul])
  have e : x = α l * ((u⁻¹ : (Hat a.P)ˣ) : Hat a.P) := by rw [← hx, ← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [e]
  exact ⟨RingHom.IsIntegralElem.mul _ h1 h2, (hr.unit l).1.mul (Units.isUnit _)⟩

theorem coeff_near (hL : IsLocalRing X.T) {n : ℕ} {z : Place p} (hz : Tame z) (φ : D.GK) (hφ : z.IsFrob D.K φ)
    {g : 𝔾 p} (hg : g ∈ D₀.K1) (hφg : g⁻¹ * (φ : 𝔾 p) ∈ grp a n) (c : ℕ) :
    a.ax ((X.H z).coeff c) - (∏ b, (1 - C (ent a g b) * Polynomial.X)).coeff c ∈ Ring.jacobson (WeightAlgebra k D₀.d) ^ n := by
  have hφ1 : (φ : 𝔾 p) ∈ D₀.K1 := by simpa using mul_mem hg hφg.1
  rw [← Polynomial.coeff_map, a.F2 z hz φ hφ, r_K1 a _ hφ1, charpolyRev_diagonal, ← Ideal.Quotient.eq,
    ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_prod, Polynomial.map_prod]
  refine congrArg (fun P => Polynomial.coeff P c) (Finset.prod_congr rfl fun b _ => ?_)
  have e := ent_near a hg hφg b
  rw [mul_inv_cancel_left] at e
  simp [Ideal.Quotient.eq.2 e]

theorem cluster_eq (_hL : IsLocalRing X.T) {N : ℕ} {s : ℕ → Fin N → X.T} {a₀ : Fin N → X.T} (hc : Cluster s a₀)
    {t : Fin N → WeightAlgebra k D₀.d} (h : ∀ j c, a.ax (s j c) - t c ∈ Ring.jacobson (WeightAlgebra k D₀.d) ^ j) (c : Fin N) :
    a.ax (a₀ c) = t c := by
  have := a.loc
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _
    (IsLocalRing.maximalIdeal.isMaximal (WeightAlgebra k D₀.d)).ne_top, Ideal.mem_iInf]
  intro n
  obtain ⟨j, hj, hjn⟩ := ((hc n).and_eventually (eventually_ge_atTop n)).exists
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  have e : a.ax (a₀ c) - t c = (a.ax (s j c) - t c) - a.ax (s j c - a₀ c) := by rw [map_sub]; ring
  rw [e]
  exact sub_mem (Ideal.pow_le_pow_right hjn (h j c)) (pow_jacobson_map a.ax (hj c))

end ArtinGaloisProofs.r15_2
