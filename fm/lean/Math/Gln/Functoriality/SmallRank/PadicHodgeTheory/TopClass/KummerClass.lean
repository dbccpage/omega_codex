import Gln.Functoriality.SmallRank.PadicHodgeTheory.TopClass.AlternatingForms
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.FractionalPowers
section

open CategoryTheory Function PadicHodge Ideal
namespace PerfectRingCohomology.K
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {d n : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
theorem der_lift {M : Type*} [AddCommGroup M] [Module R M] (δ : R → M)
    (a : ∀ x y, δ (x + y) = δ x + δ y) (m : ∀ x y, δ (x * y) = x • δ y + y • δ x)
    (z : ∀ x, δ (algebraMap R₀ R x) = 0) :
    ∃ L : Ω[R⁄R₀] →ₗ[R] M, ∀ v, L (KaehlerDifferential.D R₀ R v) = δ v := by
  let := Module.compHom M (algebraMap R₀ R)
  have : IsScalarTower R₀ R M := ⟨fun a b c => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  let D : Derivation R₀ R M := Derivation.mk'
    ⟨⟨δ, a⟩, fun r x => by
      change δ _ = _; rw [Algebra.smul_def, m, z, smul_zero, add_zero]; rfl⟩ m
  exact ⟨D.liftKaehlerDifferential, D.liftKaehlerDifferential_comp_D⟩
theorem isNaturalFunction_affineCoefficients (v : R) : IsNaturalFunction (AffineCoefficients ι R n).π (k := ptF _) fun c _ => c.2.1 v :=
  fun _ c' g _ => (congrArg (fun y : (ptR ι R).obj c'.1 => y.1 v) g.2).symm
theorem derivationDomain_ro (x : IntegralBaseChange ι R) : IsNaturalFunction (AffineCoefficients ι R n).π (k := ptF _) fun c _ => TestObjectOver.ro c x :=
  fun _ _ g _ => (TestObjectOver.ro_naturality g x).symm
variable (ι R) in
abbrev LF : TestObjectOver ι R ⥤ Type := lf (h := ptF _) (π := CategoryOfElements.π _)
  (fun (c : TestObjectOver ι R) _ (r : R) => c.2.1 r) (isNaturalFunction_affineCoefficients (n := 0))
def sl {c : TestObjectOver ι R} (z : (LF ι R).obj c) (r : R) : WittVector p c.1.T := z.1.2 r
def TestRingAsAlgebra (c : TestObjectOver ι R) : Type := c.1.A
instance (c : TestObjectOver ι R) : CommRing (TestRingAsAlgebra c) := inferInstanceAs (CommRing c.1.A)
instance (c : TestObjectOver ι R) : Algebra R (TestRingAsAlgebra c) := RingHom.toAlgebra (S := TestRingAsAlgebra c) c.2.1
variable (ι R) in
abbrev M1 : Type 1 := ∀ c : TestObjectOver ι R, (LF ι R).obj c → (LF ι R).obj c → TestRingAsAlgebra c
def del (f : ∀ c : TestObjectOver ι R, (LF ι R).obj c → WittVector p c.1.T) : M1 ι R :=
  fun (c : TestObjectOver ι R) z z' => dv c.1 (f c z' - f c z)
def IsNaturalInKerTheta (f : ∀ c : TestObjectOver ι R, (LF ι R).obj c → WittVector p c.1.T) : Prop :=
  (∀ ⦃c c'⦄ (g : c ⟶ c') z, f c' ((LF ι R).map g z) = WittVectorRingHom g.1 (f c z)) ∧
    ∀ (c : TestObjectOver ι R) z, c.1.θ (f c z) = 0
theorem lθ {c : TestObjectOver ι R} (z : (LF ι R).obj c) (r : R) : c.1.θ (sl z r) = c.2.1 r := z.2 r
theorem lm {c c' : TestObjectOver ι R} (g : c ⟶ c') (z : (LF ι R).obj c) (r : R) :
    sl ((LF ι R).map g z) r = WittVectorRingHom g.1 (sl z r) := rfl
variable (ι R) in
def B1 : Submodule R (M1 ι R) where
  carrier := {m | ∃ f, IsNaturalInKerTheta f ∧ del f = m}
  zero_mem' := ⟨0, ⟨fun _ _ _ _ => (map_zero _).symm, fun _ _ => map_zero _⟩, by
    funext c z z'; exact (congrArg _ (sub_self _)).trans divKernelGenerator_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    refine ⟨f + g, ⟨fun _ _ _ _ => by simp [a.1, b.1], fun _ _ => by simp [a.2, b.2]⟩, ?_⟩
    funext c z z'
    exact (congrArg _ (add_sub_add_comm _ _ _ _)).trans (divKernelGenerator_add (by simp [a.2]) (by simp [b.2]))
  smul_mem' := by
    rintro r _ ⟨f, a, rfl⟩
    refine ⟨fun c z => sl z r * f c z, ⟨fun _ _ _ _ => by beta_reduce; rw [map_mul, a.1, lm], fun _ _ => by
      rw [map_mul, a.2, mul_zero]⟩, ?_⟩
    funext c z z'
    change dv c.1 (sl z' r * f c z' - sl z r * f c z) = c.2.1 r * dv c.1 (f c z' - f c z)
    rw [divKernelGenerator_sub (by simp [a.2]) (by simp [a.2]), divKernelGenerator_mul (a.2 _ _), divKernelGenerator_mul (a.2 _ _),
      divKernelGenerator_sub (a.2 _ _) (a.2 _ _), lθ, lθ, mul_sub]
def dl (v : R) : M1 ι R := del fun _ z => sl z v
theorem ex_der : ∃ L : Ω[R⁄R₀] →ₗ[R] (M1 ι R ⧸ B1 ι R),
    ∀ v, L (KaehlerDifferential.D R₀ R v) = (B1 ι R).mkQ (dl v) := by
  have h0 {c : TestObjectOver ι R} (z z' : (LF ι R).obj c) (r) : c.1.θ (sl z' r - sl z r) = 0 := by
    rw [map_sub, lθ, lθ, sub_self]
  refine der_lift _ (fun x y => ?_) (fun x y => ?_) fun a => ?_
  · rw [← map_add]
    refine (Submodule.Quotient.eq _).2 ⟨fun c z => sl z (x + y) - (sl z x + sl z y),
      ⟨fun _ _ _ _ => by simp only [lm, map_sub, map_add], fun _ _ => by simp [lθ]⟩, ?_⟩
    funext c z z'
    change dv c.1 (_ - _) = dv c.1 (sl z' _ - sl z _) - (dv c.1 (sl z' x - sl z x) + dv c.1 (sl z' y - sl z y))
    beta_reduce
    rw [← divKernelGenerator_add (h0 _ _ _) (h0 _ _ _), ← divKernelGenerator_sub (h0 _ _ _) (by rw [map_add, h0, h0, add_zero])]
    congr 1; ring
  · rw [← map_smul, ← map_smul, ← map_add]
    refine (Submodule.Quotient.eq _).2 ⟨fun c z => sl z (x * y) - sl z x * sl z y,
      ⟨fun _ _ _ _ => by simp only [lm, map_sub, map_mul], fun _ _ => by simp [lθ]⟩, ?_⟩
    funext c z z'
    change dv c.1 (_ - _) = dv c.1 (sl z' _ - sl z _) -
      (c.2.1 x * dv c.1 (sl z' y - sl z y) + c.2.1 y * dv c.1 (sl z' x - sl z x))
    beta_reduce
    rw [← lθ z' x, ← lθ z y, ← divKernelGenerator_linearCombination (h0 _ _ _) (h0 _ _ _), ← divKernelGenerator_sub (h0 _ _ _)
      (by rw [map_add, map_mul, map_mul, h0, h0, mul_zero, mul_zero, add_zero])]
    congr 1; ring
  · obtain ⟨b, hb⟩ := (ai (p := p)).surj (ι a)
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun c z => sl z (algebraMap _ _ a) -
      WittVector.map c.1.s b, ⟨fun _ _ g _ => ?_, fun c _ => ?_⟩, funext fun c => ?_⟩
    · beta_reduce; rw [map_sub, lm]
      exact congrArg _ (WittVector.ext fun _ => (RingHom.congr_fun g.1.f.hs _).symm)
    · beta_reduce; rw [map_sub, lθ, sub_eq_zero]
      exact (RingHom.congr_fun c.2.2 a).trans
        ((congrArg c.1.o hb.symm).trans (RingHom.congr_fun c.1.ho b))
    · funext z z'
      exact congrArg (dv c.1) (sub_sub_sub_cancel_right _ _ _)
variable {x x' : IntegralBaseChange ι R} {v T : Fin d → R} {z z' : AffineModPowCohomology ι R n d}
theorem IsWedgeDerivationClass.uniq (a : IsWedgeDerivationClass ι n x v z) (b : IsWedgeDerivationClass ι n x v z') : z = z' :=
  IsBoundaryWedgeClass.uniq (K := AffineCoefficients ι R n) (h := ptF _) (derivationDomain_ro x) a b
variable (ι n x v) in
theorem IsWedgeDerivationClass.ex : ∃ z, IsWedgeDerivationClass ι n x v z :=
  IsBoundaryWedgeClass.ex (K := AffineCoefficients ι R n) (h := ptF _) (derivationDomain_ro x) fun i => isNaturalFunction_affineCoefficients (v i)
theorem IsWedgeDerivationClass.smul (a : IsWedgeDerivationClass ι n x v z) (y : IntegralBaseChange ι R) : IsWedgeDerivationClass ι n (y * x) v (y • z) :=
  IsBoundaryWedgeClass.smul a y fun c _ t => by
    change RelativeTestRingModPow.mk ι c n _ = RelativeTestRingModPow.mk ι c n _ * RelativeTestRingModPow.mk ι c n _
    rw [← map_mul, map_mul (TestObjectOver.ro c), mul_assoc]
theorem IsWedgeDerivationClass.modp (a : IsWedgeDerivationClass ι n x v z) (h : (p : IntegralBaseChange ι R) ^ n ∣ x' - x) : IsWedgeDerivationClass ι n x' v z :=
  IsBoundaryWedgeClass.congr a fun c _ t => Ideal.Quotient.eq.2 (mem_span_singleton.2 (by
    rw [← sub_mul, ← map_sub]
    exact Dvd.dvd.mul_right (by simpa using map_dvd (TestObjectOver.ro c) h) _))
theorem IsWedgeDerivationClass.ρ (a : IsWedgeDerivationClass ι n x v z) (φ : R →ₐ[R₀] R') :
    IsWedgeDerivationClass ι n (IntegralBaseChange.map ι φ x) (fun i => φ (v i)) (ρA ι φ n d z) := by
  have := (IsBoundaryWedgeClass.res a (TestObjectOver.G ι φ)).isBoundaryWedgeClass_semilinearMap (nat := (AffineCoefficients ι R' n).nat) (uA ι φ n) (semilinear_base_change_map ι φ n)
    fun _ _ => rfl
  exact IsBoundaryWedgeClass.congr this fun c _ t => congrArg (fun s : c.1.A => RelativeTestRingModPow.mk ι c n (s * (show c.1.A from t))) (ro_G_obj ι φ c x).symm
theorem IsWedgeDerivationClass.chain (a : Matrix (Fin d) (Fin d) R) (e : ∀ i, KaehlerDifferential.D R₀ R (v i) =
    ∑ j, a i j • KaehlerDifferential.D R₀ R (T j)) (h : IsWedgeDerivationClass ι n (x * IntegralBaseChange.r ι a.det) T z) :
    IsWedgeDerivationClass ι n x v z := by
  obtain ⟨L, hL⟩ := ex_der (ι := ι) (R := R)
  have (i : Fin d) : dl (v i) - ∑ j, a i j • dl (T j) ∈ B1 ι R := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply, ← hL, e]
    simp only [map_sum, map_smul, hL]
  choose f hf hd using this
  let u : LF ι R ⟶ ptF _ := liftForget _ _
  have hu : ∀ c, Surjective (u.app c) := liftForget_app_surjective _ _
  refine ⟨_, u, hu, fun c z i => sl z (v i) - f i c z, ⟨fun _ _ g z i => ?_, fun c z i => ?_⟩,
    (IsBoundaryWedgeClass.cl (K := AffineCoefficients ι R n) (h := ptF _) (derivationDomain_ro _) h hu (l := fun c z i => sl z (T i))
      ⟨fun _ _ _ _ _ => rfl, fun _ z _ => z.2 _⟩).congr fun c z => ?_⟩
  · exact (congrArg₂ (· - ·) rfl ((hf i).1 g z)).trans (map_sub _ _ _).symm
  · exact (map_sub _ _ _).trans ((congrArg₂ (· - ·) (lθ z _) ((hf i).2 c z)).trans (sub_zero _))
  refine congrArg (RelativeTestRingModPow.mk ι c n) ?_
  have k (j i) : dv c.1 ((sl (z.1 j) (v i) - f i c (z.1 j)) - (sl (z.1 0) (v i) - f i c (z.1 0))) =
      ∑ m, c.2.1 (a i m) * dv c.1 (sl (z.1 j) (T m) - sl (z.1 0) (T m)) := by
    have := congrFun (congrFun (congrFun (hd i) c) (z.1 0)) (z.1 j)
    rw [sub_sub_sub_comm, divKernelGenerator_sub (by rw [map_sub, lθ, lθ, sub_self]) (by simp [(hf i).2])]
    simp only [Pi.sub_apply, Finset.sum_apply] at this
    exact (congrArg (fun t : c.1.A => _ - t) this).trans (sub_sub_cancel _ _)
  change c.ro _ * dividedDeterminant c.1 _ = c.ro _ * dividedDeterminant c.1 _
  rw [map_mul, mul_assoc, TestObjectOver.ro_apply_r, RingHom.map_det, dividedDeterminant, dividedDeterminant, vol, vol, mul_comm (Matrix.det _),
    ← Matrix.det_transpose (RingHom.mapMatrix _ _), ← Matrix.det_mul]
  congr 2
  ext j i
  simp only [Matrix.of_apply, k, Matrix.mul_apply, sub_self, divKernelGenerator_zero, sub_zero,
    Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, mul_comm]
end
end PerfectRingCohomology.K
end
section

open Function PadicHodge Ideal KaehlerDifferential
open scoped TensorProduct
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
theorem alt_det {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (α : M [⋀^Fin d]→ₗ[A] N) (a : Matrix (Fin d) (Fin d) A) (e : Fin d → M) :
    α (fun i => ∑ j, a i j • e j) = a.det • α e := by
  let β := α.compLinearMap (Fintype.linearCombination A e)
  have : β = (Matrix.detRowAlternating.smulRight (α e)) := by
    refine (Pi.basisFun A (Fin d)).ext_alternating fun i hi => ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change β ((Pi.basisFun A (Fin d)) ∘ σ) = AlternatingMap.smulRight _ _ ((Pi.basisFun A (Fin d)) ∘ σ)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm]
    congr 1
    have : Matrix.detRowAlternating (Pi.basisFun A (Fin d)) = (1 : A) := by
      rw [← Matrix.det_one (n := Fin d)]
      change Matrix.det _ = _
      congr 1; ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    simp [β, this]
  have h := congrArg (fun f => f (fun i j => a i j)) this
  simp only [β, AlternatingMap.compLinearMap_apply, Fintype.linearCombination_apply] at h
  exact h
theorem exists_eq_sum_smul_D_of_chart {T : Fin d → R} (h : Chart R₀ T) (ω : Ω[R⁄R₀]) :
    ∃ a : Fin d → R, ω = ∑ j, a j • D R₀ R (T j) := by
  let := (MvPolynomial.aeval (R := R₀) T).toRingHom.toAlgebra
  have : IsScalarTower R₀ (MvPolynomial (Fin d) R₀) R :=
    .of_algebraMap_eq fun a => ((MvPolynomial.aeval (R := R₀) T).commutes a).symm
  have : Algebra.Etale (MvPolynomial (Fin d) R₀) R := h.2
  obtain ⟨x, rfl⟩ := (tensorKaehlerEquivOfFormallyEtale R₀ (MvPolynomial (Fin d) R₀) R).surjective ω
  refine ⟨((mvPolynomialBasis R₀ (Fin d)).baseChange R).repr x, ?_⟩
  conv_lhs => rw [← ((mvPolynomialBasis R₀ (Fin d)).baseChange R).sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Module.Basis.baseChange_apply, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, mvPolynomialBasis_apply, map_D, one_smul]
  exact congrArg (fun t => _ • D R₀ R t) (MvPolynomial.aeval_X T j)
section
variable [Algebra R R'] [IsScalarTower R₀ R R'] (s : R) [IsLocalization.Away s R']
abbrev al (R₀ R R' : Type) [CommRing R₀] [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
    [Algebra R R'] [IsScalarTower R₀ R R'] : R →ₐ[R₀] R' := IsScalarTower.toAlgHom R₀ R R'
theorem kaehler_localization_spanning {T : Fin d → R'} (h : Chart R₀ T) : ∃ (e : Fin d → Ω[R⁄R₀]) (M : ℕ),
    (∀ j, KaehlerDifferential.map R₀ R₀ R R' (e j) = s ^ M • D R₀ R' (T j)) ∧
    ∀ ω : Fin d → Ω[R⁄R₀], ∃ (N : ℕ) (a : Matrix (Fin d) (Fin d) R),
      ∀ i, s ^ N • ω i = ∑ j, a i j • e j := by
  let f := KaehlerDifferential.map R₀ R₀ R R'
  have h1 (j) : ∃ (m : ℕ) (e : Ω[R⁄R₀]), f e = s ^ m • D R₀ R' (T j) := by
    obtain ⟨⟨e, _, m, rfl⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers s) f (D R₀ R' (T j))
    exact ⟨m, e, h.symm⟩
  choose m e he using h1
  have hm (j) : m j ≤ ∑ j, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  let e' j := s ^ (∑ j, m j - m j) • e j
  have he' (j) : f (e' j) = s ^ (∑ j, m j) • D R₀ R' (T j) := by
    rw [map_smul, he, smul_smul, ← pow_add, Nat.sub_add_cancel (hm j)]
  refine ⟨e', _, he', fun ω => ?_⟩
  have h2 (i) : ∃ (N : ℕ) (a : Fin d → R), s ^ N • ω i = ∑ j, a j • e' j := by
    obtain ⟨b, hb⟩ := exists_eq_sum_smul_D_of_chart h (f (ω i))
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers s) b
    choose a ha using hk
    have : f (s ^ (∑ j, m j + k) • ω i) = f (∑ j, a j • e' j) := by
      rw [map_smul, map_sum, hb, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, he', smul_comm (a j), ← algebraMap_smul R' (a j), ha, pow_add, mul_smul,
        smul_assoc]
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers s) this
    refine ⟨t + (∑ j, m j + k), fun j => s ^ t * a j, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, pow_add s t]
    exact ht
  choose N a ha using h2
  refine ⟨∑ i, N i, fun i j => s ^ (∑ i, N i - N i) * a i j, fun i => ?_⟩
  simp only [mul_smul, ← Finset.smul_sum, ← ha, ← pow_add]
  rw [← mul_smul, ← pow_add, Nat.sub_add_cancel
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))]
theorem integralBaseChange_isLocalization : letI := (IntegralBaseChange.map ι (al R₀ R R')).toAlgebra
    IsLocalization.Away (IntegralBaseChange.r ι s) (IntegralBaseChange ι R') := by
  let := (IntegralBaseChange.map ι (al R₀ R R')).toAlgebra
  have : IsScalarTower (Oι ι) (IntegralBaseChange ι R) (IntegralBaseChange ι R') := .of_algebraMap_eq fun a => (IntegralBaseChange.map_o ι _ a).symm
  have := IsLocalization.tensorProduct_tensorProduct_right R₀ (Oι ι) (Submonoid.powers s) R'
    (RingHom.ext fun a => IntegralBaseChange.map_r ι (al R₀ R R') a)
  rwa [Submonoid.map_powers] at this
theorem integralBaseChange_map_surj_up_to_pow (x' : IntegralBaseChange ι R') : ∃ (N : ℕ) (x : IntegralBaseChange ι R),
    IntegralBaseChange.map ι (al R₀ R R') x = IntegralBaseChange.map ι (al R₀ R R') (IntegralBaseChange.r ι s ^ N) * x' := by
  let := (IntegralBaseChange.map ι (al R₀ R R')).toAlgebra
  have := integralBaseChange_isLocalization ι (R' := R') s
  obtain ⟨N, x, h⟩ := IsLocalization.Away.surj (IntegralBaseChange.r ι s) x'
  exact ⟨N, x, by rw [map_pow, mul_comm]; exact h.symm⟩
theorem exists_dvd_pow_mul_of_map_dvd {x c : IntegralBaseChange ι R} (h : IntegralBaseChange.map ι (al R₀ R R') c ∣ IntegralBaseChange.map ι (al R₀ R R') x) :
    ∃ N : ℕ, c ∣ IntegralBaseChange.r ι s ^ N * x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨N, z, hz⟩ := integralBaseChange_map_surj_up_to_pow ι s y
  let := (IntegralBaseChange.map ι (al R₀ R R')).toAlgebra
  have := integralBaseChange_isLocalization ι (R' := R') s
  obtain ⟨t, ht⟩ := IsLocalization.Away.exists_of_eq (IntegralBaseChange.r ι s) (S := IntegralBaseChange ι R')
    (a := IntegralBaseChange.r ι s ^ N * x) (b := c * z) (by
      change IntegralBaseChange.map ι _ _ = IntegralBaseChange.map ι _ _
      rw [map_mul, map_mul, hz, hy]; ring)
  exact ⟨t + N, IntegralBaseChange.r ι s ^ t * z, by rw [pow_add, mul_assoc, ht]; ring⟩
end
theorem top_of_pow {s : Finset R} (h : span (s : Set R) = ⊤) (I : Ideal R)
    (e : ∀ x ∈ s, ∃ N, x ^ N ∈ I) : 1 ∈ I := by
  rw [← eq_top_iff_one, ← radical_eq_top, eq_top_iff, ← h, span_le]
  exact e
variable {L : Type} [AddCommGroup L] [Module R L] [Module R₀ L] [IsScalarTower R₀ R L]
def BaseChangedTraceForm (τ : L →ₗ[R₀] R₀) (ω : L) : IntegralBaseChange ι R →ₗ[Oι ι] Oι ι :=
  (TensorProduct.AlgebraTensorModule.rid R₀ (Oι ι) (Oι ι)).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.lTensor (Oι ι) (Oι ι)
      (τ ∘ₗ (LinearMap.toSpanSingleton R L ω).restrictScalars R₀)
theorem Lb_tmul (τ : L →ₗ[R₀] R₀) (ω : L) (o : Oι ι) (w : R) :
    BaseChangedTraceForm ι τ ω (o ⊗ₜ w) = τ (w • ω) • o := by simp [BaseChangedTraceForm]
theorem Lb_smul (τ : L →ₗ[R₀] R₀) (ω : L) (a : R) (x : IntegralBaseChange ι R) :
    BaseChangedTraceForm ι τ (a • ω) x = BaseChangedTraceForm ι τ ω (x * IntegralBaseChange.r ι a) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => rw [add_mul, map_add, map_add, h, h']
  | tmul o w =>
    change _ = BaseChangedTraceForm ι τ ω (_ * (1 : Oι ι) ⊗ₜ a)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Lb_tmul, Lb_tmul, mul_one, mul_smul]
theorem Lb_p (τ : L →ₗ[R₀] R₀) (ω : L) (k : ℕ) (x : IntegralBaseChange ι R) :
    BaseChangedTraceForm ι τ ω ((p : IntegralBaseChange ι R) ^ k * x) = (p : Oι ι) ^ k * BaseChangedTraceForm ι τ ω x := by
  rw [← smul_eq_mul ((p : Oι ι) ^ k), ← map_smul, Algebra.smul_def, map_pow, map_natCast]
end
end PerfectRingCohomology.K
end
section

open CategoryTheory Function PadicHodge Ideal KaehlerDifferential
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
variable (n) in
def hc (v : Fin d → R) : AffineModPowCohomology ι R n d := (IsWedgeDerivationClass.ex ι n 1 v).choose
theorem hc_spec (x : IntegralBaseChange ι R) (v : Fin d → R) : IsWedgeDerivationClass ι n x v (x • hc ι n v) := by
  have := (IsWedgeDerivationClass.ex ι n 1 v).choose_spec.smul x
  rwa [mul_one] at this
variable (R d) in
abbrev Fr : Type := (Fin d → R) →₀ IntegralBaseChange ι R
variable (n) in
def Ψ : Fr ι d R →ₗ[IntegralBaseChange ι R] AffineModPowCohomology ι R n d := Finsupp.linearCombination _ (hc ι n)
theorem Ψ_single (v : Fin d → R) (x) : Ψ ι n (Finsupp.single v x) = x • hc ι n v :=
  Finsupp.linearCombination_single _ _ _
def Frm (φ : R →ₐ[R₀] R') : Fr ι d R →+ Fr ι d R' := Finsupp.liftAddHom fun v =>
  (Finsupp.singleAddHom fun i => φ (v i)).comp (IntegralBaseChange.map ι φ).toAddMonoidHom
theorem Frm_single (φ : R →ₐ[R₀] R') (v : Fin d → R) (x) :
    Frm ι φ (Finsupp.single v x) = Finsupp.single (fun i => φ (v i)) (IntegralBaseChange.map ι φ x) :=
  Finsupp.liftAddHom_apply_single _ _ _
theorem ρ_hc (φ : R →ₐ[R₀] R') (x) (v : Fin d → R) :
    ρA ι φ n d (x • hc ι n v) = IntegralBaseChange.map ι φ x • hc ι n fun i => φ (v i) :=
  ((hc_spec ι x v).ρ φ).uniq (hc_spec ι _ _)
theorem ρ_Ψ (φ : R →ₐ[R₀] R') (m : Fr ι d R) : ρA ι φ n d (Ψ ι n m) = Ψ ι n (Frm ι φ m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add a b h h' => simp only [map_add, h, h']
  | single v x => rw [Ψ_single, Frm_single, Ψ_single, ρ_hc]
variable (R₀) in
abbrev df (v : Fin d → R) : ⋀[R]^d Ω[R⁄R₀] := exteriorPower.ιMulti R d fun i => D R₀ R (v i)
def TraceFormOnFormalSums (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) : Fr ι d R →+ Oι ι :=
  Finsupp.liftAddHom fun v => (BaseChangedTraceForm ι τ (df R₀ v)).toAddMonoidHom
theorem Lt_single (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) (v : Fin d → R) (x) :
    TraceFormOnFormalSums ι τ (Finsupp.single v x) = BaseChangedTraceForm ι τ (df R₀ v) x := Finsupp.liftAddHom_apply_single _ _ _
theorem hc_chain {v T : Fin d → R} (a : Matrix (Fin d) (Fin d) R)
    (e : ∀ i, D R₀ R (v i) = ∑ j, a i j • D R₀ R (T j)) (x : IntegralBaseChange ι R) :
    x • hc ι n v = (x * IntegralBaseChange.r ι a.det) • hc ι n T :=
  (hc_spec ι x v).uniq (IsWedgeDerivationClass.chain a e (hc_spec ι _ T))
theorem mp (φ : R →ₐ[R₀] R') (c : ℕ) : IntegralBaseChange.map ι φ ((p : IntegralBaseChange ι R) ^ c) = (p : IntegralBaseChange ι R') ^ c := by simp
variable {ι}
theorem gV (hc : ChartTopCohomology p) (hz : ChartLocalizationKernel p) (d q : ℕ) (hq : d < q) : ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀]
    (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
    ∀ n (z : AffineModPowCohomology ι R n q), (p : IntegralBaseChange ι R) ^ c • z = 0 := by
  obtain ⟨c, hc⟩ := hc d
  obtain ⟨c', hz⟩ := hz q
  refine ⟨c' + c, fun ι R _ _ h n z => ?_⟩
  obtain ⟨s, hs, hT⟩ := id h
  have := top_of_pow hs ((Submodule.annihilator (Submodule.span (IntegralBaseChange ι R)
      {(p : IntegralBaseChange ι R) ^ (c' + c) • z})).comap (IntegralBaseChange.r ι)) fun x hx => by
    obtain ⟨T, hT⟩ := hT x hx
    obtain ⟨N, hN⟩ := hz ι (R' := Localization.Away x) h x n ((p : IntegralBaseChange ι R) ^ c • z) (by
      rw [map_smulₛₗ, mp]; exact (hc ι T hT n).1 q hq _)
    refine ⟨N, (Submodule.mem_annihilator_span_singleton _ _).2 ?_⟩
    rw [← hN, smul_smul, smul_smul, map_pow]; congr 1; ring
  simpa using (Submodule.mem_annihilator_span_singleton _ _).1 this
theorem gS (hch : ChartTopCohomology p) (hz : ChartLocalizationKernel p) (d : ℕ) : ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀]
    (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
    ∀ n (z : AffineModPowCohomology ι R n d), ∃ m, Ψ ι n m = (p : IntegralBaseChange ι R) ^ c • z := by
  obtain ⟨c, hch⟩ := hch d
  obtain ⟨c', hz⟩ := hz d
  refine ⟨c' + c, fun {R₀} _ ι R _ _ h n z => ?_⟩
  obtain ⟨s, hs, hT⟩ := id h
  have := top_of_pow hs (Ideal.comap (IntegralBaseChange.r ι) ((LinearMap.range (Ψ ι n)).comap (LinearMap.toSpanSingleton (IntegralBaseChange ι R) _
      ((p : IntegralBaseChange ι R) ^ (c' + c) • z)))) fun s hx => by
    obtain ⟨T, hT⟩ := hT s hx
    let φ := al R₀ R (Localization.Away s)
    obtain ⟨x', hx'⟩ := (hch ι T hT n).2.1 (ρA ι φ n d z)
    obtain ⟨N, x, hx⟩ := integralBaseChange_map_surj_up_to_pow ι s x'
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers s) T
    choose t₀ ht using hk
    obtain ⟨k', hk'⟩ : ∃ k', p ^ n * (k + 1) = k' + k + 1 := ⟨p ^ n * (k + 1) - (k + 1), by
      have := Nat.le_mul_of_pos_left (k + 1) (pow_pos (Fact.out : p.Prime).pos n); omega⟩
    let σ := φ s
    have e1 (j) : φ (s ^ (k' + 1) * t₀ j) = σ ^ (p ^ n * (k + 1)) * T j := by
      rw [map_mul, map_pow, show φ (t₀ j) = _ from ht j, hk', Algebra.smul_def, map_pow]
      change σ ^ _ * (σ ^ _ * _) = _; ring
    obtain ⟨b, hb⟩ := exists_eq_sum_smul_D_of_chart hT (D R₀ _ σ)
    let a : Matrix (Fin d) (Fin d) (Localization.Away s) := σ ^ (p ^ n * (k + 1)) • 1 +
      (p : Localization.Away s) ^ n • Matrix.of fun i j => T i * (k + 1 : ℕ) * σ ^ (k' + k) * b j
    have e2 (i) : D R₀ _ (φ (s ^ (k' + 1) * t₀ i)) = ∑ j, a i j • D R₀ _ (T j) := by
      rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hb]
      simp only [a, Matrix.add_apply, Matrix.smul_apply, add_smul, Finset.sum_add_distrib,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, Matrix.of_apply,
        ← Nat.cast_smul_eq_nsmul (Localization.Away s), smul_smul]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [show p ^ n * (k + 1) - 1 = k' + k by omega]; congr 1; push_cast; ring
    have e3 : (p : Localization.Away s) ^ n ∣ a.det - σ ^ (p ^ n * (k + 1) * d) := by
      rw [← mem_span_singleton, ← Ideal.Quotient.eq, RingHom.map_det]
      have : (Ideal.Quotient.mk (span {(p : Localization.Away s) ^ n})).mapMatrix a =
          Ideal.Quotient.mk (span {(p : Localization.Away s) ^ n}) (σ ^ (p ^ n * (k + 1))) • 1 := by
        ext i j
        simp only [a, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, map_add, map_mul, Ideal.Quotient.mk_singleton_self, zero_mul, add_zero,
          Matrix.one_apply]
        split_ifs <;> simp
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← map_pow, ← pow_mul]
    let y := IntegralBaseChange.r ι s ^ (N + p ^ n * (k + 1) * d) * (p : IntegralBaseChange ι R) ^ c
    have e4 : ρA ι φ n d (y • z) = ρA ι φ n d (x • hc ι n fun i => s ^ (k' + 1) * t₀ i) := by
      refine IsWedgeDerivationClass.uniq (IsWedgeDerivationClass.chain a e2 (IsWedgeDerivationClass.modp (x := IntegralBaseChange.map ι φ (IntegralBaseChange.r ι s ^ (N + p ^ n * (k + 1) * d)) * x')
        ?_ ?_)) ((hc_spec ι x _).ρ φ)
      · rw [map_smulₛₗ, map_mul, mul_smul, mp]; exact hx'.smul _
      · obtain ⟨w, hw⟩ := e3
        refine ⟨IntegralBaseChange.map ι φ x * IntegralBaseChange.r ι w, ?_⟩
        rw [sub_eq_iff_eq_add.1 hw, hx]
        simp only [map_pow, map_add, map_mul, map_natCast, IntegralBaseChange.map_r, σ, φ]; ring
    obtain ⟨N', hN⟩ := hz ι (R' := Localization.Away s) h s n _ (by rw [map_sub, e4, sub_self] :
      ρA ι φ n d (y • z - x • hc ι n fun i => s ^ (k' + 1) * t₀ i) = 0)
    refine ⟨N' + (N + p ^ n * (k + 1) * d), Finsupp.single (fun i => s ^ (k' + 1) * t₀ i)
      ((p : IntegralBaseChange ι R) ^ c' * IntegralBaseChange.r ι s ^ N' * x), ?_⟩
    rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at hN
    rw [Ψ_single, ← hN, LinearMap.toSpanSingleton_apply, smul_smul, map_pow (IntegralBaseChange.r ι)]
    congr 1; simp only [y]; ring
  obtain ⟨m, hm⟩ := this
  exact ⟨m, by simpa using hm⟩
theorem gI (hch : ChartTopCohomology p) (d : ℕ) : ∃ c : ℕ, ∀ {R₀ : Type} [CommRing R₀]
    (ι : R₀ →+* PadicComplexIntegers₃ p) {R : Type} [CommRing R] [Algebra R₀ R], LCh R₀ R d →
    ∀ (τ : (⋀[R]^d Ω[R⁄R₀]) →ₗ[R₀] R₀) n (m : Fr ι d R), Ψ ι n m = 0 →
      (p : Oι ι) ^ n ∣ TraceFormOnFormalSums ι τ ((p : IntegralBaseChange ι R) ^ c • m) := by
  obtain ⟨c, hch⟩ := hch d
  refine ⟨c, fun {R₀} _ ι R _ _ h τ n m hm => ?_⟩
  obtain ⟨s, hs, hT⟩ := id h
  let I : Ideal R :=
    { carrier := {r | ∀ y : IntegralBaseChange ι R, (p : Oι ι) ^ n ∣ TraceFormOnFormalSums ι τ ((y * IntegralBaseChange.r ι r * (p : IntegralBaseChange ι R) ^ c) • m)}
      zero_mem' := fun y => by simp
      add_mem' := fun a b y => by
        rw [map_add, mul_add, add_mul, add_smul, map_add]; exact dvd_add (a y) (b y)
      smul_mem' := fun r _ a y => by rw [smul_eq_mul, map_mul, ← mul_assoc]; exact a _ }
  have := top_of_pow hs I fun s hx => by
    obtain ⟨T, hT⟩ := hT s hx
    let φ := al R₀ R (Localization.Away s)
    obtain ⟨e, M, he, hω⟩ := kaehler_localization_spanning s hT
    have hu : IsUnit (IntegralBaseChange.r ι (φ s)) := (IsLocalization.Away.algebraMap_isUnit s).map _
    have key (m : Fr ι d R) : ∃ (N : ℕ) (x : IntegralBaseChange ι R), (∀ y, TraceFormOnFormalSums ι τ ((y * IntegralBaseChange.r ι s ^ N) • m) =
        BaseChangedTraceForm ι τ (exteriorPower.ιMulti R d e) (y * x)) ∧ ρA ι φ n d (Ψ ι n (IntegralBaseChange.r ι s ^ N • m)) =
          IntegralBaseChange.map ι φ (IntegralBaseChange.r ι s ^ (M * d) * x) • hc ι n T := by
      induction m using Finsupp.induction_linear with
      | zero => exact ⟨0, 0, by simp, by simp⟩
      | add a b h h' =>
        obtain ⟨N, x, h1, h2⟩ := h
        obtain ⟨N', x', h1', h2'⟩ := h'
        refine ⟨N + N', IntegralBaseChange.r ι s ^ N' * x + IntegralBaseChange.r ι s ^ N * x', fun y => ?_, ?_⟩
        · rw [smul_add, map_add, mul_add, map_add, ← mul_assoc, ← mul_assoc, ← h1, ← h1', pow_add,
            mul_assoc, mul_assoc, mul_comm (IntegralBaseChange.r ι s ^ N')]
        · rw [smul_add, map_add, map_add, pow_add, mul_smul _ _ b, mul_comm, mul_smul, map_smul _ _ (_ • a),
            map_smul _ _ (_ • b), map_smulₛₗ, map_smulₛₗ _ _ (Ψ ι n (_ • b)), h2, h2', smul_smul, smul_smul,
            ← add_smul, ← map_mul, ← map_mul, ← map_add]
          congr 2; ring
      | single v x =>
        obtain ⟨N, a, ha⟩ := hω fun i => D R₀ R (v i)
        refine ⟨N * d, x * IntegralBaseChange.r ι a.det, fun y => ?_, ?_⟩
        · rw [Finsupp.smul_single, Lt_single, ← mul_assoc, ← Lb_smul, ← alt_det, ← funext ha,
            AlternatingMap.map_smul_univ, Lb_smul, smul_eq_mul]
          congr 1; simp [pow_mul]; ring
        · obtain ⟨u, hu'⟩ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).exists_left_inv
          rw [Finsupp.smul_single, Ψ_single, ρ_hc, hc_chain ι
            ((u ^ N * φ s ^ M) • φ.toRingHom.mapMatrix a) (T := T) (fun i => ?_), Matrix.det_smul,
            ← RingHom.map_det, Fintype.card_fin]
          · have := congrArg (fun t => IntegralBaseChange.r ι t ^ (N * d)) (show u * φ s = 1 from hu')
            simp only [map_mul, map_one, one_pow, mul_pow] at this
            congr 1
            simp only [smul_eq_mul, map_mul, map_pow, IntegralBaseChange.map_r, mul_pow, ← pow_mul]
            change _ * _ * (_ * _ * IntegralBaseChange.r ι (φ _)) = _
            linear_combination (IntegralBaseChange.map ι φ x * IntegralBaseChange.r ι (φ s) ^ (M * d) * IntegralBaseChange.r ι (φ a.det)) * this
          · have := congrArg (fun t => u ^ N • KaehlerDifferential.map R₀ R₀ R (Localization.Away s) t) (ha i)
            simp only [map_smul, map_sum, he, map_D, ← algebraMap_smul (Localization.Away s) (a i _),
              ← algebraMap_smul (Localization.Away s) (s ^ _), smul_smul, map_pow, ← mul_pow, hu', one_pow,
              one_smul, Finset.smul_sum] at this
            refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
            congr 1
            rw [Matrix.smul_apply, smul_eq_mul]
            change _ = u ^ N * algebraMap R _ s ^ M * algebraMap R _ (a i j)
            ring
    obtain ⟨N, x, h1, h2⟩ := key m
    rw [map_smul, hm, smul_zero, map_zero] at h2
    have := (hch ι T hT n).2.2 _ (h2 ▸ hc_spec ι _ T)
    rw [← mp ι φ, ← mp ι φ, ← map_mul] at this
    obtain ⟨N', w, hw⟩ := exists_dvd_pow_mul_of_map_dvd ι s this
    refine ⟨N' + M * d + N, fun y => ?_⟩
    rw [show y * IntegralBaseChange.r ι (s ^ (N' + M * d + N)) * (p : IntegralBaseChange ι R) ^ c =
      y * (IntegralBaseChange.r ι s ^ (N' + M * d) * (p : IntegralBaseChange ι R) ^ c) * IntegralBaseChange.r ι s ^ N by rw [map_pow]; ring, h1,
      show y * (IntegralBaseChange.r ι s ^ (N' + M * d) * (p : IntegralBaseChange ι R) ^ c) * x = (p : IntegralBaseChange ι R) ^ n * (y * w) by
        linear_combination y * hw, Lb_p]
    exact dvd_mul_right _ _
  simpa using this 1
end
end PerfectRingCohomology.K
end
section

open CategoryTheory CategoryTheory.Abelian Function PadicHodge Ideal AlgebraicGeometry
namespace PerfectRingCohomology.K
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
variable {R R' : Type} [CommRing R] [Algebra R₀ R] [CommRing R'] [Algebra R₀ R']
section
variable {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C'] [Category.{0} C''] {S : Type} [CommRing S]
  {F : C ⥤ ModuleCat.{0} S} {q : ℕ} {k k₂ : C ⥤ Type} {k' k₂' : C' ⥤ Type}
def Th (G : C' ⥤ C) (η : k' ⟶ G ⋙ k) : FunctorExtGroup (FreeAbelianFunctor.obj k) F q →ₗ[S] FunctorExtGroup (FreeAbelianFunctor.obj k') (G ⋙ F) q :=
  FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj k) (P' := FreeAbelianFunctor.obj k') (FreeAbelianFunctor.map η) ∘ₗ FunctorExtGroup.res G
theorem restrictPullback_pullback (G : C' ⥤ C) (η₂ : k₂' ⟶ G ⋙ k₂) (a : k₂ ⟶ k) (t : FunctorExtGroup (FreeAbelianFunctor.obj k) F q) :
    Th G η₂ (FunctorExtGroup.pb (FreeAbelianFunctor.map a) t) = Th G (η₂ ≫ G.whiskerLeft a) t := by
  have h := FunctorExtGroup.res_pullback G (FreeAbelianFunctor.map a) t
  have h' := FunctorExtGroup.pullback_pullback₂ (P := G ⋙ FreeAbelianFunctor.obj k) (P' := G ⋙ FreeAbelianFunctor.obj k₂) (P'' := FreeAbelianFunctor.obj k₂')
    (G.whiskerLeft (FreeAbelianFunctor.map a)) (FreeAbelianFunctor.map η₂) (FunctorExtGroup.res G t)
  exact (congrArg (FunctorExtGroup.pb (P := G ⋙ FreeAbelianFunctor.obj k₂) (P' := FreeAbelianFunctor.obj k₂') (FreeAbelianFunctor.map η₂)) h).trans (h'.trans
    (congrArg (fun v : FreeAbelianFunctor.obj k₂' ⟶ G ⋙ FreeAbelianFunctor.obj k => FunctorExtGroup.pb v (FunctorExtGroup.res G t))
      (FreeAbelianFunctor.map_comp η₂ (G.whiskerLeft a)).symm))
theorem pb_Th_eq_Th_comp (G : C' ⥤ C) (η : k' ⟶ G ⋙ k) (a : k₂' ⟶ k') (t : FunctorExtGroup (FreeAbelianFunctor.obj k) F q) :
    FunctorExtGroup.pb (FreeAbelianFunctor.map a) (Th G η t) = Th G (a ≫ η) t :=
  (FunctorExtGroup.pullback_pullback₂ (P := G ⋙ FreeAbelianFunctor.obj k) (P' := FreeAbelianFunctor.obj k') (FreeAbelianFunctor.map η) (FreeAbelianFunctor.map a) (FunctorExtGroup.res G t)).trans
    (congrArg (fun v : FreeAbelianFunctor.obj k₂' ⟶ G ⋙ FreeAbelianFunctor.obj k => FunctorExtGroup.pb v (FunctorExtGroup.res G t)) (FreeAbelianFunctor.map_comp a η).symm)
theorem res_Th (G : C' ⥤ C) (G' : C'' ⥤ C') (η : k' ⟶ G ⋙ k) (t : FunctorExtGroup (FreeAbelianFunctor.obj k) F q) :
    FunctorExtGroup.res G' (Th G η t) = Th (k' := G' ⋙ k') (G' ⋙ G) (G'.whiskerLeft η) t :=
  (FunctorExtGroup.res_pullback G' (P := G ⋙ FreeAbelianFunctor.obj k) (P' := FreeAbelianFunctor.obj k') (FreeAbelianFunctor.map η) (FunctorExtGroup.res G t)).trans
    (congrArg (FunctorExtGroup.pb (P := G' ⋙ G ⋙ FreeAbelianFunctor.obj k) (P' := G' ⋙ FreeAbelianFunctor.obj k') (G'.whiskerLeft (FreeAbelianFunctor.map η)))
      (resComp _ _ _ G G' _ _ F q t).1.symm)
end
def TestRingModPow (c : PerfectTestObject p) (n : ℕ) : Type := c.A ⧸ span {(p : c.A) ^ n}
instance (c : PerfectTestObject p) : CommRing (TestRingModPow c n) := inferInstanceAs (CommRing (_ ⧸ _))
def TestRingModPow.mk (c : PerfectTestObject p) (n : ℕ) : c.A →+* TestRingModPow c n := Ideal.Quotient.mk _
instance (c : PerfectTestObject p) : Algebra (PadicComplexIntegers₃ p) (TestRingModPow c n) := ((TestRingModPow.mk c n).comp c.o).toAlgebra
def TestRingModPow.map {c c' : PerfectTestObject p} (a : c ⟶ c') (n : ℕ) : TestRingModPow c n →ₐ[PadicComplexIntegers₃ p] TestRingModPow c' n :=
  ⟨Ideal.quotientMap _ a.g (by simp [span_le]),
    fun x => congrArg (TestRingModPow.mk c' n) (RingHom.congr_fun (PerfectTestObject.Hom.ho a) x)⟩
variable (p) in
def TestRingModPowFunctor (n : ℕ) : PerfectTestObject p ⥤ ModuleCat.{0} (PadicComplexIntegers₃ p) where
  obj c := ModuleCat.of _ (TestRingModPow c n)
  map a := ModuleCat.ofHom (TestRingModPow.map a n).toLinearMap
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl)
variable (p) in
@[reducible] def TestObjectCoefficients (n : ℕ) : CoefficientsReceivingRing p (PerfectTestObject p) (PadicComplexIntegers₃ p) :=
  ⟨𝟭 _, TestRingModPowFunctor p n, fun c => (TestRingModPow.mk c n).toAddMonoidHom, fun _ _ _ _ => rfl⟩
@[reducible] def ElementsCoefficients (hX : PerfectTestObject p ⥤ Type) (n : ℕ) : CoefficientsReceivingRing p hX.Elements (PadicComplexIntegers₃ p) :=
  ⟨CategoryOfElements.π hX, CategoryOfElements.π hX ⋙ TestRingModPowFunctor p n, fun c => (TestRingModPow.mk c.1 n).toAddMonoidHom,
    fun _ _ _ _ => rfl⟩
section
variable {hX : PerfectTestObject p ⥤ Type} {k k₂ : PerfectTestObject p ⥤ Type} {k' k₂' : hX.Elements ⥤ Type}
def Θ (η : k' ⟶ CategoryOfElements.π hX ⋙ k) (n q : ℕ) :
    FunctorExtGroup (FreeAbelianFunctor.obj k) (TestRingModPowFunctor p n) q →ₗ[PadicComplexIntegers₃ p] FunctorExtGroup (FreeAbelianFunctor.obj k') (CategoryOfElements.π hX ⋙ TestRingModPowFunctor p n) q :=
  Th _ η
theorem Θ_bij {η : k' ⟶ CategoryOfElements.π hX ⋙ k} (h : IsTot η) (n q : ℕ) : Bijective (Θ η n q) :=
  slice _ hX k' k η h _ _ q
theorem theta_pullback (η : k' ⟶ CategoryOfElements.π hX ⋙ k) (η₂ : k₂' ⟶ CategoryOfElements.π hX ⋙ k₂)
    (a : k₂ ⟶ k) (a' : k₂' ⟶ k') (e : a' ≫ η = η₂ ≫ Functor.whiskerLeft _ a) (q t) :
    Θ η₂ n q (FunctorExtGroup.pb (FreeAbelianFunctor.map a) t) = FunctorExtGroup.pb (FreeAbelianFunctor.map a') (Θ η n q t) := by
  rw [Θ, Θ, restrictPullback_pullback, pb_Th_eq_Th_comp, e]
theorem Θ_cl {w Y} {t : FunctorExtGroup (FreeAbelianFunctor.obj k) (TestRingModPowFunctor p n) d} (a : IsBoundaryWedgeClass (TestObjectCoefficients p n) w Y t)
    (η : k' ⟶ CategoryOfElements.π hX ⋙ k) :
    IsBoundaryWedgeClass (ElementsCoefficients hX n) (fun c z => w c.1 (η.app c z)) (fun c z => Y c.1 (η.app c z)) (Θ η n d t) :=
  (a.res (CategoryOfElements.π hX)).pb η
end
variable (R) in
def ηR : ptF (TestObjectOver ι R) ⟶ CategoryOfElements.π _ ⋙ ptR ι R :=
  ⟨fun c => TypeCat.ofHom fun _ => c.2, fun _ _ a => by ext : 3; exact a.2.symm⟩
theorem ηR_tot : IsTot (ηR ι R) := fun _ =>
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ e => by cases e; rfl, fun y => ⟨⟨y, ⟨⟩⟩, rfl⟩⟩
variable (R) in
def iA (n : ℕ) : (ab _).obj (CategoryOfElements.π (ptR ι R) ⋙ TestRingModPowFunctor p n) ⟶ (ab _).obj (RelativeModPowFunctor ι R n) where
  app c := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (RelativeTestRingModPow ι c n)))
  naturality _ _ _ := rfl
theorem semi_iA (n : ℕ) : Semi (IntegralBaseChange.o ι R) (iA ι R n) := fun r => by
  ext c x
  exact congrArg (fun t => ULift.up (RelativeTestRingModPow.mk ι c n t * (show RelativeTestRingModPow ι c n from x.down))) (TestObjectOver.ro_apply_o c r).symm
variable (R) in
abbrev AffineModPowCohomology₂ (n q : ℕ) : Type 2 := FunctorExtGroup (FreeAbelianFunctor.obj (ptR ι R)) (TestRingModPowFunctor p n) q
variable (R) in
def ΘR (n q : ℕ) : AffineModPowCohomology₂ ι R n q →ₛₗ[IntegralBaseChange.o ι R] AffineModPowCohomology ι R n q :=
  (FunctorExtGroup.semilinearMap₂ (P := ZZ _) (iA ι R n) (semi_iA ι n)).comp (Θ (ηR ι R) n q)
theorem ΘR_eq (q t) : ΘR ι R n q t = Θ (ηR ι R) n q t := Ext.comp_mk₀_id (Θ (ηR ι R) n q t)
theorem ΘR_bij (q : ℕ) : Bijective (ΘR ι R n q) := by
  rw [show ⇑(ΘR ι R n q) = _ from funext (ΘR_eq ι q)]
  exact Θ_bij (ηR_tot ι) n q
def ptM (φ : R →ₐ[R₀] R') : ptR ι R' ⟶ ptR ι R :=
  ⟨fun c => TypeCat.ofHom fun y => ((TestObjectOver.G ι φ).obj (Functor.Elements.mk (F := ptR ι R') (obj := c) y)).2, fun _ _ _ => rfl⟩
theorem thetaAffine_pullback (φ : R →ₐ[R₀] R') (q t) :
    ΘR ι R' n q (FunctorExtGroup.pb (FreeAbelianFunctor.map (ptM ι φ)) t) = ρA ι φ n q (ΘR ι R n q t) := by
  rw [ΘR_eq, ΘR_eq]
  refine Eq.trans ?_ (Ext.comp_mk₀_id (FunctorExtGroup.res (TestObjectOver.G ι φ) (Θ (ηR ι R) n q t))).symm
  exact (restrictPullback_pullback _ _ _ t).trans (res_Th _ (TestObjectOver.G ι φ) (ηR ι R) t).symm
theorem ex_T (w : R) (v : Fin d → R) : ∃ t : AffineModPowCohomology₂ ι R n d,
    IsBoundaryWedgeClass (TestObjectCoefficients p n) (h := ptR ι R) (fun _ y => y.1 w) (fun _ y i => y.1 (v i)) t ∧
      ΘR ι R n d t = IntegralBaseChange.r ι w • hc ι n v := by
  obtain ⟨t, ht⟩ := IsBoundaryWedgeClass.ex (K := TestObjectCoefficients p n) (h := ptR ι R) (w := fun _ y => y.1 w)
    (Y := fun _ y i => y.1 (v i)) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  refine ⟨t, ht, IsWedgeDerivationClass.uniq ?_ (hc_spec ι _ v)⟩
  have := (Θ_cl ht (ηR ι R)).isBoundaryWedgeClass_semilinearMap (nat := (AffineCoefficients ι R n).nat) (iA ι R n) (semi_iA ι n) fun _ _ => rfl
  exact IsBoundaryWedgeClass.congr this fun c _ t => congrArg
    (fun s : c.1.A => RelativeTestRingModPow.mk ι c n (s * (show c.1.A from t))) (TestObjectOver.ro_apply_r c w)
variable {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
def ηv (v : UnitarySimilitudeShimura.Sp R ⟶ X) (hv : v ≫ f = UnitarySimilitudeShimura.spectrumMap₂ (algebraMap R₀ R)) :
    fib ι f v ⟶ CategoryOfElements.π _ ⋙ ptR ι R :=
  ⟨fun c => TypeCat.ofHom fun y => ⟨y.1, congrArg CommRingCat.Hom.hom (Spec.map_injective
    (show Spec.map (CommRingCat.ofHom (y.1.comp (algebraMap R₀ R))) =
        Spec.map (CommRingCat.ofHom (c.1.o.comp ι)) by
      rw [CommRingCat.ofHom_comp, Spec.map_comp]
      exact (congrArg (_ ≫ ·) hv.symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f) y.2).trans c.2.2))))⟩,
    fun _ _ _ => rfl⟩
theorem ηv_tot (v : UnitarySimilitudeShimura.Sp R ⟶ X) (hv) : IsTot (ηv ι f v hv) := fun c =>
  ⟨fun ⟨⟨_, _⟩, ⟨_, h⟩⟩ ⟨⟨_, _⟩, ⟨_, h'⟩⟩ e => by
    obtain rfl := congrArg Subtype.val e
    obtain rfl : _ = _ := h.symm.trans h'
    rfl,
  fun y => ⟨⟨⟨Spec.map (CommRingCat.ofHom y.1) ≫ v, by
    rw [Category.assoc, hv, ← Spec.map_comp, ← CommRingCat.ofHom_comp, y.2]⟩, ⟨y.1, rfl⟩⟩, rfl⟩⟩
theorem kill_of {hX : PerfectTestObject p ⥤ Type} {k' : hX.Elements ⥤ Type}
    {η : k' ⟶ CategoryOfElements.π hX ⋙ ptR ι R} (h : IsTot η) {q c : ℕ}
    (e : ∀ z : AffineModPowCohomology ι R n q, (p : IntegralBaseChange ι R) ^ c • z = 0) :
    Kill ((p : PadicComplexIntegers₃ p) ^ c) (FunctorExtGroup (FreeAbelianFunctor.obj k') (CategoryOfElements.π hX ⋙ TestRingModPowFunctor p n) q) := fun x => by
  obtain ⟨t, rfl⟩ := (Θ_bij h n q).2 x
  rw [← map_smul, (ΘR_bij ι q).1 (show ΘR ι R n q ((p : PadicComplexIntegers₃ p) ^ c • t) = ΘR ι R n q 0 by
    rw [map_smulₛₗ, map_pow, map_natCast, e, map_zero]), map_zero]
end
end PerfectRingCohomology.K
end
section

open CategoryTheory Function PadicHodge Ideal AlgebraicGeometry UnitarySimilitudeShimura
namespace PerfectRingCohomology.K
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {d n : ℕ}
theorem TestRingModPow.zero (c : PerfectTestObject p) (n : ℕ) : (p : TestRingModPow c n) ^ n = 0 := by
  rw [← map_natCast (TestRingModPow.mk c n), ← map_pow]; exact Ideal.Quotient.mk_singleton_self _
def zq (c : PerfectTestObject p) (n : ℕ) : ZMod (p ^ n) →+* TestRingModPow c n :=
  (Ideal.Quotient.lift _ (Int.castRingHom (TestRingModPow c n)) fun a h => by
    obtain ⟨b, rfl⟩ := mem_span_singleton.1 h
    simp [TestRingModPow.zero]).comp (Int.quotientSpanNatEquivZMod (p ^ n)).symm.toRingHom
theorem zmodToTestRing_eq_val (c : PerfectTestObject p) (b : ZMod (p ^ n)) : zq c n b = (b.val : ℕ) := by
  rw [← map_natCast (zq c n), ZMod.natCast_zmod_val]
abbrev πq (c : PerfectTestObject p) (n : ℕ) : WittVector p c.T →+* TestRingModPow c n := (TestRingModPow.mk c n).comp c.θ
def lq (c : PerfectTestObject p) (n : ℕ) : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ n)) →+* TestRingModPow c n :=
  ((lc c).hom _ (πq c n) _ (zq c n)).choose
theorem lq_eq (c : PerfectTestObject p) (a) : lq c n a = c.lc (πq c n) (zq c n) a :=
  ((lc c).hom _ (πq c n) _ (zq c n)).choose_spec a
theorem lq_near (c : PerfectTestObject p) (a q) : c.Near (πq c n) q (lq c n a) ((a q).val : ℕ) := by
  rw [lq_eq, ← zmodToTestRing_eq_val]; exact (lc c).spec _ _ _ _ _ _
theorem lq_nat {c c' : PerfectTestObject p} (g : c ⟶ c') (a) : lq c' n (PerfectTestObject.Hom.lc g a) = TestRingModPow.map g n (lq c n a) := by
  rw [lq_eq, lq_eq, RingHom.ext_zmod (zq c' n) ((TestRingModPow.map g n).toRingHom.comp (zq c n))]
  exact ((lc c).nat c' g _ _ (πq c n) (πq c' n) (TestRingModPow.map g n).toRingHom
    (RingHom.ext fun x => congrArg (TestRingModPow.mk c' n) (theta_wittVectorMap g x).symm) _ (zq c n) a).symm
variable (p) in
def σZ : ℤ_[p] →+* PadicComplexIntegers₃ p := (θ p).comp (algebraMap _ _)
theorem lq_smul (c : PerfectTestObject p) (r : ℤ_[p]) (a) :
    lq c n (LocallyConstant.const _ (PadicInt.toZModPow n r) * a) = σZ p r • lq c n a := by
  rw [map_mul, Algebra.smul_def]
  congr 1
  refine ((lc c).ext _ (πq c n) _ ((PadicInt.toZModPow n r).val : ℕ) (lq_near c _)).trans ?_
  obtain ⟨t, ht⟩ : (p : ℤ_[p]) ^ n ∣ r - ((PadicInt.toZModPow n r).val : ℕ) := by
    rw [← mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have := congrArg ((algebraMap (PadicComplexIntegers₃ p) (TestRingModPow c n)).comp (σZ p)) ht
  rw [map_mul, map_pow, map_natCast, TestRingModPow.zero, zero_mul, map_sub, map_natCast, sub_eq_zero] at this
  exact this.symm
def lqSemilinear (c : PerfectTestObject p) (n : ℕ) : (Lam p n).obj c →ₛₗ[σZ p] (TestRingModPowFunctor p n).obj c :=
  ⟨⟨lq c n, map_add (lq c n)⟩, fun r a => lq_smul c r a⟩
variable {X : SmallScheme₃} (f : X ⟶ Sp R₀)
def uL (n : ℕ) : (ab _).obj (ZModPowOnTestObjects ι f n) ⟶ (ab _).obj (CategoryOfElements.π (pt ι f) ⋙ TestRingModPowFunctor p n) :=
  semiMk (σ := σZ p) (fun c => lqSemilinear c.1 n) fun g a => lq_nat g.1 a
theorem semi_uL (n : ℕ) : Semi (σZ p) (uL ι f n) :=
  fun r => by ext c x; exact congrArg ULift.up ((lqSemilinear c.1 n).map_smulₛₗ r x.down)
theorem kummerClass_local_formula {c : PerfectTestObject p} {e₀ : Fl p} (he : (e₀ ^ p ^ n).untilt = 1) {τ τ' : c.T} (hτ : IsUnit τ) (a)
    (h : c.sh (c.rt n τ') = c.sh (c.rt n τ) * c.zp e₀.untilt a) (h0 : c.sh τ' = c.sh τ) :
    TestRingModPow.mk c n (dv c (c.tm τ' - c.tm τ)) =
      TestRingModPow.mk c n (c.sh τ * c.o (beta (e₀ ^ p ^ n))) * lq c n a := by
  refine (lc c).ext _ (πq c n) _ _ fun q => ?_
  have s1 : c.sh (c.s (e₀ ^ p ^ n)) = 1 := by rw [(basic c).sh_s, he, map_one]
  have h1 : c.sh (c.s (e₀ ^ p ^ n) ^ (a q).val * τ) = c.sh τ := by rw [map_mul, map_pow, s1]; simp
  obtain ⟨e, i1, i2, i3⟩ := (lc c).spec _ c.θ _ (fun b : ZMod (p ^ n) => c.o e₀.untilt ^ b.val) a q
  have := kummer_pow_dvd_sh_mul_dv_of_roots_eq i1 (τ := c.s (e₀ ^ p ^ n) ^ (a q).val * τ) (τ' := τ')
    ((IsUnit.pow _ (((basic c).sh_unit _).1 (s1 ▸ isUnit_one))).mul hτ) n (h0.trans h1.symm) (by
      rw [h, map_mul, map_pow, map_pow c.s, c.iterateRoot_of_pow, map_mul, map_pow, (basic c).sh_s]
      change c.sh e * c.zp _ a = c.sh e * _ at i3
      linear_combination c.sh (c.rt n τ) * i3)
  have n1 : c.Near (πq c n) q (TestRingModPow.mk c n (dv c (c.tm τ' - c.tm (c.s (e₀ ^ p ^ n) ^ (a q).val * τ)))) 0 :=
    ⟨e, i1, i2, by
      rw [mul_zero]
      exact (map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 this))⟩
  have e2 := dv_sub_eq_dv_sub_sub_dv_sub (c := c) (x := c.tm τ') (y := c.tm (c.s (e₀ ^ p ^ n) ^ (a q).val * τ)) (z := c.tm τ)
    h0 h1
  rw [dv_tm_pow_mul_sub he, eq_sub_iff_add_eq] at e2
  rw [← e2, map_add]
  refine (n1.add (PerfectTestObject.Near.refl _)).trans ?_
  rw [zero_add, mul_comm ((a q).val : c.A), ← mul_assoc, map_mul, map_natCast]
  exact (PerfectTestObject.Near.refl _).mul (lq_near c a q).symm
theorem kap {R : Type} [CommRing R] (v : Sp R ⟶ X) (T : Fin d → R) (w : R) (hw : w * ∏ i, T i = 1)
    {x} (h : IsKap ι f v T n x) : ∃ β : PadicComplexIntegers₃ p, IsBoundaryWedgeClass (ElementsCoefficients (pt ι f) n) (h := fib ι f v) (fun _ y => y.1 w)
      (fun _ y i => y.1 (T i)) (β • FunctorExtGroup.semilinearMap₂ (uL ι f n) (semi_uL ι f n) x) := by
  obtain ⟨ζ, h₀, u, hu, ρ, e, hζ, hn, hp, rfl, ha⟩ := h
  obtain ⟨e₀, rfl⟩ := (fl1 (p := p)).surj ζ
  rw [← map_pow] at hζ
  let k₁ : TestObjectOverScheme ι f ⥤ Type :=
    { obj c := {z : h₀.obj c × (Fin d → c.1.T) // ∀ i, c.1.sh (c.1.rt n (z.2 i)) = ρ c z.1 i}
      map {c c'} g := TypeCat.ofHom fun z => ⟨(h₀.map g z.1.1, fun i => g.1.f.f (z.1.2 i)), fun i => by
        rw [hn, ← z.2, (basic c.1).hom_sh, c.1.map_iterateRoot]⟩
      map_id c := by ext z : 3; exact Subtype.ext (Prod.ext (h₀.map_id_apply _ _) rfl)
      map_comp _ _ := by ext z : 3; exact Subtype.ext (Prod.ext (h₀.map_comp_apply _ _ _) rfl) }
  let s : k₁ ⟶ h₀ := ⟨fun _ => TypeCat.ofHom fun z => z.1.1, fun _ _ _ => rfl⟩
  have hs (c) : Surjective ((s ≫ u).app c) := fun y => by
    obtain ⟨z, rfl⟩ := hu c y
    choose τ hτ using fun i => (basic c.1).sh_surj (ρ c z i)
    exact ⟨⟨(z, fun i => τ i ^ p ^ n), fun i => by rw [c.1.iterateRoot_of_pow, hτ]⟩, rfl⟩
  have h1 (c : TestObjectOverScheme ι f) (z : k₁.obj c) (i) : c.1.sh (z.1.2 i) = (u.app c z.1.1).1 (T i) := by
    rw [← c.1.iterateRoot_pow_self n (z.1.2 i), map_pow, z.2, hp]
  have a : Cl u hu (ZModPowOnTestObjects ι f n) d _ _ := ⟨e, rfl, fun _ _ => rfl⟩
  refine ⟨beta (e₀ ^ p ^ n) ^ d, k₁, s ≫ u, hs, fun c z i => c.1.tm (z.1.2 i),
    ⟨fun _ _ _ _ _ => (WittVector.map_teichmuller _ _ _).symm, h1⟩,
    (((a.isEdgeClass_mapSemilinear (uL ι f n) (semi_uL ι f n)).smul _).ref _ hs s rfl).congr fun c z => ?_⟩
  obtain ⟨m, hm, he⟩ := ha c ((cechNerveMap u (s ≫ u) (𝟭 _) s (𝟙 _) (Category.comp_id _) d).app c z)
  let y := (u.app c (z.1 0).1.1).1
  have hy (j) : (u.app c (z.1 j).1.1).1 = y := congrArg Subtype.val (z.2 j 0)
  have hu' (i) : IsUnit ((z.1 0).1.2 i) := ((basic c.1).sh_unit _).1 (h1 c _ i ▸ IsUnit.map y
    (isUnit_of_dvd_one ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Dvd.intro_left _ hw))))
  have k (j : Fin d) (i) : TestRingModPow.mk c.1 n (dv c.1 (c.1.tm ((z.1 j.succ).1.2 i) - c.1.tm ((z.1 0).1.2 i))) =
      TestRingModPow.mk c.1 n (y (T i) * c.1.o (beta (e₀ ^ p ^ n))) * lq c.1 n (m j i) := by
    rw [kummerClass_local_formula hζ (hu' i) (m j i) (by rw [(z.1 _).2, (z.1 _).2]; exact hm j i)
      (by rw [h1, h1, hy]), h1]
  refine (congrArg (fun t => beta (e₀ ^ p ^ n) ^ d • lq c.1 n t) he).trans ?_
  change TestRingModPow.mk c.1 n (c.1.o _) * _ = TestRingModPow.mk c.1 n (y w * dividedDeterminant c.1 _)
  rw [map_mul, dividedDeterminant, vol, RingHom.map_det, RingHom.map_det]
  have : (TestRingModPow.mk c.1 n).mapMatrix (Matrix.of fun j i : Fin d =>
      dv c.1 (c.1.tm ((z.1 j.succ).1.2 i) - c.1.tm ((z.1 0).1.2 i)) -
        dv c.1 (c.1.tm ((z.1 0).1.2 i) - c.1.tm ((z.1 0).1.2 i))) = Matrix.of fun j i =>
      TestRingModPow.mk c.1 n (y (T i) * c.1.o (beta (e₀ ^ p ^ n))) * (lq c.1 n).mapMatrix m j i := by
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, sub_self, divKernelGenerator_zero, sub_zero, k]
  refine Eq.trans ?_ (congrArg (fun t => _ * Matrix.det t) this.symm)
  rw [Matrix.det_mul_row, ← mul_assoc, ← map_prod, ← map_mul, Finset.prod_mul_distrib, ← map_prod,
    ← mul_assoc, ← map_mul, hw, map_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    map_pow]
end
end PerfectRingCohomology.K
end
