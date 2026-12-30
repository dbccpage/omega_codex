import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part04
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InductionInGroup
open HE HR
variable {Γ Γ' R : Type} [Group Γ] [Group Γ'] [CommRing R]
def ig (U : Subgroup Γ) (κ : Γ → R[X]) (g : Γ) : R[X] := ∏ᶠ o : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Γ ⧸ U),
  expand R (Function.minimalPeriod (g • ·) o.out) (κ (o.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) o.out * o.out.out))
theorem ik_eq_ig_subgroupOf (H' H : Subgroup Γ) (κ : Γ → R[X]) (g : H) : ik H' H κ g = ig (H'.subgroupOf H) (fun h : H => κ h) g := rfl
def IsCosetOrbitRepresentatives (U : Subgroup Γ) (g : Γ) {ι : Type} (y : ι → Γ) (m : ι → ℕ) : Prop :=
  (∀ h, ∃ i, ∃ k : ℤ, (y i)⁻¹ * g ^ k * h ∈ U) ∧ (∀ i j (k : ℤ), (y i)⁻¹ * g ^ k * y j ∈ U → i = j) ∧
  ∀ i (k : ℕ), m i ∣ k ↔ (y i)⁻¹ * g ^ k * y i ∈ U
theorem rp_orbit_out_minimalPeriod (U : Subgroup Γ) (g : Γ) : IsCosetOrbitRepresentatives U g (fun o : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Γ ⧸ U) => o.out.out)
    (fun o => Function.minimalPeriod (g • ·) o.out) := by
  have key : ∀ (a : Γ ⧸ U) (x h : Γ), a.out⁻¹ * x * h ∈ U ↔ x • (h : Γ ⧸ U) = a := by
    intro a x h
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]; rfl
  refine ⟨fun h => ?_, fun i j k hk => ?_, fun i k => ?_⟩
  · refine ⟨Quotient.mk _ (h : Γ ⧸ U), ?_⟩
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (MulAction.orbitRel_apply.1
      (Quotient.mk_out (s := MulAction.orbitRel (Subgroup.zpowers g) (Γ ⧸ U)) (h : Γ ⧸ U)))
    exact ⟨k, (key _ _ _).2 hk⟩
  · rw [key, QuotientGroup.out_eq'] at hk
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨_, k, rfl⟩, hk⟩)
  · rw [key, QuotientGroup.out_eq', MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
theorem finprod_expand_eq_of_orbit_representatives {U : Subgroup Γ} {g : Γ} {ι ι' : Type} {y : ι → Γ} {m : ι → ℕ} {y' : ι' → Γ} {m' : ι' → ℕ}
    (h : IsCosetOrbitRepresentatives U g y m) (h' : IsCosetOrbitRepresentatives U g y' m') (κ : Γ → R[X]) (hκ : ∀ a ∈ U, ∀ b ∈ U, κ (b * a * b⁻¹) = κ a) :
    ∏ᶠ i, expand R (m i) (κ ((y i)⁻¹ * g ^ m i * y i)) = ∏ᶠ i, expand R (m' i) (κ ((y' i)⁻¹ * g ^ m' i * y' i)) := by
  choose e k hk using fun i => h'.1 (y i)
  have cj : ∀ i (n : ℕ), (y' (e i))⁻¹ * g ^ n * y' (e i) =
      ((y' (e i))⁻¹ * g ^ k i * y i) * ((y i)⁻¹ * g ^ n * y i) * ((y' (e i))⁻¹ * g ^ k i * y i)⁻¹ := by
    intro i n; group
  refine finprod_eq_of_bijective e ⟨fun i j hij => ?_, fun j => ?_⟩ fun i => ?_
  · refine h.2.1 i j (k j - k i) ?_
    have := U.mul_mem (U.inv_mem (hk i)) (hk j)
    rw [hij] at this
    convert this using 1; group
  · obtain ⟨i, n, hn⟩ := h.1 (y' j)
    refine ⟨i, h'.2.1 _ _ (k i + n) ?_⟩
    convert U.mul_mem (hk i) hn using 1; group
  · have hm : m i = m' (e i) := by
      have : ∀ n, m i ∣ n ↔ m' (e i) ∣ n := fun n => by
        rw [h.2.2, h'.2.2, cj, U.mul_mem_cancel_right (U.inv_mem (hk i)), U.mul_mem_cancel_left (hk i)]
      exact Nat.dvd_antisymm ((this _).2 dvd_rfl) ((this _).1 dvd_rfl)
    rw [← hm, cj, hκ _ ((h.2.2 _ _).1 dvd_rfl) _ (hk i)]
theorem ig_comap (π : Γ →* Γ') (hπ : Function.Surjective π) (U : Subgroup Γ') (κ : Γ' → R[X])
    (hκ : ∀ a ∈ U, ∀ b ∈ U, κ (b * a * b⁻¹) = κ a) (g : Γ) : ig (U.comap π) (fun x => κ (π x)) g = ig U κ (π g) := by
  have h := rp_orbit_out_minimalPeriod (U.comap π) g
  refine Eq.trans ?_ (finprod_expand_eq_of_orbit_representatives (y := fun o => π (Quotient.out (Quotient.out o))) (m := fun o => Function.minimalPeriod (g • ·) (Quotient.out o))
    (ι := MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Γ ⧸ U.comap π)) ?_ (rp_orbit_out_minimalPeriod U (π g)) κ hκ)
  · simp only [ig, map_mul, map_inv, map_pow]
  · refine ⟨fun x => ?_, fun i j k hk => h.2.1 i j k ?_, fun i k => ?_⟩
    · obtain ⟨x, rfl⟩ := hπ x
      obtain ⟨i, k, hk⟩ := h.1 x
      exact ⟨i, k, by simpa using hk⟩
    · simpa using hk
    · rw [h.2.2]; simp
theorem exists_inducedFactor_eq_prod_expand (U : Subgroup Γ) [U.FiniteIndex] (g : Γ) : ∃ (ι : Type) (_ : Fintype ι) (y : ι → Γ) (m : ι → ℕ), IsCosetOrbitRepresentatives U g y m ∧
    (∀ i, m i ≠ 0) ∧ ∑ i, m i = U.index ∧ ∀ (R : Type) [CommRing R] (κ : Γ → R[X]),
      ig U κ g = ∏ i, expand R (m i) (κ ((y i)⁻¹ * g ^ m i * y i)) := by
  letI : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Γ ⧸ U)) := Fintype.ofFinite _
  refine ⟨_, this, _, _, rp_orbit_out_minimalPeriod U g, fun i => NeZero.ne _, (U.index_eq_sum_minimalPeriod g).symm, fun R _ κ => ?_⟩
  exact finprod_eq_prod_of_fintype _
variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] [Algebra O R]
def DetOfPolynomialAtMatrix (O : Type) [CommRing O] [Algebra O R] (A : Matrix ι ι R) : O[X] →* R[X] :=
  Matrix.detMonoidHom.comp ((aeval (R := R) ((X : R[X]) • A.map C)).toMonoidHom.comp (mapRingHom (algebraMap O R)).toMonoidHom)
theorem th_ap (A : Matrix ι ι R) (c : O) (m : ℕ) :
    DetOfPolynomialAtMatrix O A (1 - C c * X ^ m) = expand R m (algebraMap O R c • A ^ m).charpolyRev := by
  have e : expand R m (algebraMap O R c • A ^ m).charpolyRev = (expand R m).toRingHom _ := rfl
  rw [e, Matrix.charpolyRev, RingHom.map_det]
  simp only [DetOfPolynomialAtMatrix, MonoidHom.comp_apply, Matrix.coe_detMonoidHom]
  congr 1
  have : (A.map C) ^ m = (A ^ m).map (C : R →+* R[X]) := (map_pow (RingHom.mapMatrix (C : R →+* R[X])) A m).symm
  show aeval _ (Polynomial.map _ _) = _
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  generalize algebraMap O R c = r
  rw [map_sub, map_one, map_mul, aeval_C, map_pow, aeval_X, _root_.smul_pow, this, ← Algebra.smul_def, map_sub, map_one]
  congr 1
  ext i j : 1
  simp only [Matrix.smul_apply, Matrix.map_apply, RingHom.mapMatrix_apply, smul_eq_mul, smul_eq_C_mul, map_mul]
  show _ = expand R m _ * (expand R m _ * expand R m _)
  rw [expand_C, expand_C, expand_X]; ring
theorem charpolyRev_conj₂ (A B B' : Matrix ι ι R) (h : B' * B = 1) : (B * A * B').charpolyRev = A.charpolyRev := by
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, Matrix.charpoly_mul_comm, ← mul_assoc, h, one_mul]
theorem k1_o1 (μ : Γ → O) (g : Γ) : k1 (o1 μ) g = 1 - C (μ g) * X := by
  rw [k1, Matrix.charpolyRev, Matrix.det_fin_one, mul_comm]; rfl
theorem detOfPolynomialAtMatrix_inducedFactor (U : Subgroup Γ) [U.FiniteIndex] (F : Γ →* Matrix ι ι R) (μ : Γ → O) (g : Γ) :
    DetOfPolynomialAtMatrix O (F g) (ig U (k1 (o1 μ)) g) = ig U (fun x => (algebraMap O R (μ x) • F x).charpolyRev) g := by
  obtain ⟨j, _, y, m, -, -, -, h⟩ := exists_inducedFactor_eq_prod_expand U g
  rw [h, h, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [k1_o1, map_sub, map_one, map_mul, expand_C, expand_X, th_ap, map_mul, map_mul, map_pow, ← smul_mul_assoc,
    ← mul_smul_comm, charpolyRev_conj₂ _ _ _ (by rw [← map_mul]; simp)]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InductionInGroup
