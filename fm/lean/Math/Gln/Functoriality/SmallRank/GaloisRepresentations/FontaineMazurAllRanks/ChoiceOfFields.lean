import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFieldsCongruent
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.TracesInFiniteField
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicDegreeStatement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus

structure IsPrimeDivisorOfSquarefree (N e : ℕ) : Prop where
  ep : e.Prime
  eN : e ∣ N
  sq : Squarefree N

namespace IsPrimeDivisorOfSquarefree
variable {N e : ℕ}

lemma Npos (h : IsPrimeDivisorOfSquarefree N e) : 0 < N := Nat.pos_of_ne_zero h.sq.ne_zero
lemma seed_coprime_div (h : IsPrimeDivisorOfSquarefree N e) : e.Coprime (N / e) := by
  have h1 : N = e * (N / e) := (Nat.mul_div_cancel' h.eN).symm
  have h2 : Squarefree (e * (N / e)) := h1 ▸ h.sq
  exact Nat.coprime_of_squarefree_mul h2
lemma Neq (h : IsPrimeDivisorOfSquarefree N e) : N = e * (N / e) := (Nat.mul_div_cancel' h.eN).symm
lemma prime_factor_le_level (h : IsPrimeDivisorOfSquarefree N e) : e ≤ N := Nat.le_of_dvd h.Npos h.eN
end IsPrimeDivisorOfSquarefree

lemma not_mem_N {N : ℕ} (sq : Squarefree N) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P) : (N : Zb) ∉ P := fun m => by
  rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.cast_prod] at m
  obtain ⟨t, ht, m'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP.isPrime)).1 m
  exact h t (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht) m'

lemma exists_mul_rootsOfUnity_of_coprime {e M : ℕ} (cop : e.Coprime M) (pos : 0 < e * M) {z : Qb} (hz : z ^ (e * M) = 1) :
    ∃ x y : Qb, x ^ e = 1 ∧ y ^ M = 1 ∧ z = x * y := by
  have z0 : z ≠ 0 := fun e' => by
    rw [e', zero_pow pos.ne'] at hz
    exact zero_ne_one hz
  have bez := Nat.gcd_eq_gcd_ab e M
  rw [cop] at bez
  set A := Nat.gcdA e M
  set B := Nat.gcdB e M
  have hN : z ^ ((e : ℤ) * M) = 1 := by
    have : ((e : ℤ) * M) = ((e * M : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, hz]
  refine ⟨z ^ ((M : ℤ) * B), z ^ ((e : ℤ) * A), ?_, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, show (M : ℤ) * B * e = (e : ℤ) * M * B by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, show (e : ℤ) * A * M = (e : ℤ) * M * A by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_add₀ z0, show (M : ℤ) * B + e * A = 1 by push_cast at bez; linarith, zpow_one]

lemma exists_mem_agree_on_rootsOfUnity_of_inertia {N : ℕ} (sq : Squarefree N) (H : Subgroup G)
    (hH : ∀ (t : ℕ) (P : Ideal Zb), t.Prime → t ∣ N → P.IsMaximal → (t : Zb) ∈ P → Ine P ≤ H) (w : Qb →* Qb)
    (hw : ∀ t : ℕ, t.Prime → t ∣ N → ∀ ζ, IsPrimitiveRoot ζ t → IsPrimitiveRoot (w ζ) t) :
    ∃ t ∈ H, ∀ z : Qb, z ^ N = 1 → t z = w z := by
  suffices key : ∀ s : Finset ℕ, s ⊆ N.primeFactors → ∃ t ∈ H, ∀ z : Qb, z ^ (∏ i ∈ s, i) = 1 → t z = w z by
    have := key N.primeFactors subset_rfl
    rwa [Nat.prod_primeFactors_of_squarefree sq] at this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, one_mem _, fun z hz => ?_⟩
    have : z = 1 := by simpa using hz
    simp [this]
  | insert e s hes ih =>
    intro hs
    obtain ⟨t', ht', a'⟩ := ih ((Finset.subset_insert _ _).trans hs)
    have em := hs (Finset.mem_insert_self _ _)
    have ep : e.Prime := Nat.prime_of_mem_primeFactors em
    have eN : e ∣ N := Nat.dvd_of_mem_primeFactors em
    have sp : ∀ i ∈ s, i.Prime := fun i hi => Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hi))
    have cop : e.Coprime (∏ i ∈ s, i) := Nat.Coprime.prod_right fun i hi =>
      (Nat.coprime_primes ep (sp i hi)).2 fun z => hes (z ▸ hi)
    have M0 : 0 < ∏ i ∈ s, i := Finset.prod_pos fun i hi => (sp i hi).pos
    obtain ⟨P, hP, eP⟩ := ex_max ep
    have : Fact e.Prime := ⟨ep⟩
    obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
    have hζ' : IsPrimitiveRoot (t'⁻¹ (w ζ)) e := (hw e ep eN ζ hζ).map_of_injective
      (f := ((t'⁻¹ : G) : Qb →+* Qb)) (t'⁻¹ : G).injective
    obtain ⟨t₁, ht₁, a₁⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq hP eP hζ hζ'
    have f1 : t₁ ∈ Gal (cyc (∏ i ∈ s, i)) := TotallyRealModularity.P.T.unram_cyc' M0 cop P hP eP ht₁
    refine ⟨t' * t₁, mul_mem ht' (hH e P ep eN hP eP ht₁), fun z hz => ?_⟩
    rw [Finset.prod_insert hes] at hz
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_rootsOfUnity_of_coprime cop (Nat.mul_pos ep.pos M0) hz
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    have b1 : t₁ y = y := mem_Gal.1 f1 y (IntermediateField.subset_adjoin ℚ _ hy)
    have b2 : t' (t'⁻¹ (w ζ)) = w ζ := by
      rw [← AlgEquiv.mul_apply]
      simp
    rw [AlgEquiv.mul_apply, map_mul, map_mul, map_pow, map_pow, b1, a₁, b2, a' y hy, map_mul, map_pow]

theorem l0_ex (hFl : K.Fl) (hCyc : SplitCyclotomicTower) {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)}
    (hQ : Q.Spl B₀) (hFX : F ≤ X) (gX : GalOver ⊥ X) {N n u : ℕ} (par : IsDworkParameterAnyRank N n u) (sq : Squarefree N)
    (uX : ∀ t : ℕ, t.Prime → t ∣ N → UnramIn t X)
    (he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P → (pt F P hP).v ∈ B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) :
    FieldTower₃ Q.k (Q.k ⊔ K0 N n u) ∧ Fd (Q.k ⊔ K0 N n u) ∧ LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u) X ∧
      LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u ⊔ cyc N : Fld) X ∧ ∃ t ∈ Gal (Q.k ⊔ K0 N n u : Fld), ∀ z : Qb, z ^ N = 1 → t z = z ^ u := by
  have fk := sq_fd hFl Q
  have tw0 : FieldTower₃ Q.k (Q.k ⊔ K0 N n u) := hCyc Q.k N n u fk par sq fun P hP NP => by
    by_contra ns
    refine not_mem_N sq hP (fun t tp td tP => ns (sq_spl hFl Q hQ hP (he t P hP tp td tP))) NP
  have hH : ∀ (t : ℕ) (P : Ideal Zb), t.Prime → t ∣ N → P.IsMaximal → (t : Zb) ∈ P →
      Ine P ≤ Gal Q.k ⊓ Gal X := fun t P tp td hP tP x hx =>
    ⟨sq_loc Q hQ hP (he t P hP tp td tP) (hf.mem_local_of_mem_inertia₂ hx (Gal_anti hFX (uX t tp td P hP tP hx))),
      uX t tp td P hP tP hx⟩
  have dC : LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u ⊔ cyc N : Fld) X := disj_tr (disj_sq Q hQ h) fun g hg => by
    obtain ⟨t, ⟨tk, tX⟩, a⟩ := exists_mem_agree_on_rootsOfUnity_of_inertia sq (Gal Q.k ⊓ Gal X) hH (MonoidHomClass.toMonoidHom g)
      (fun _ _ _ ζ hζ => hζ.map_of_injective (f := (g : Qb →+* Qb)) g.injective)
    have mc : t⁻¹ * g ∈ Gal (cyc N) := SolubleExtensionTower.mem_Gal_cyc fun z hz => by
      have a' : t z = g z := a z hz
      rw [AlgEquiv.mul_apply, ← a']
      exact t.symm_apply_apply z
    refine ⟨t⁻¹ * g, mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨mul_mem (inv_mem tk) hg, Gal_anti (SolubleExtensionTower.K0_le_cyc N n u) mc⟩, mc⟩, ?_⟩
    have := gX.2 g⁻¹ (Gal_bot _) t tX
    simpa using this
  refine ⟨tw0, fd_top tw0 fk, fun g hg => ?_, dC, ?_⟩
  · obtain ⟨h, hh, m⟩ := dC g hg
    exact ⟨h, (mem_Gal_sup.1 hh).1, m⟩
  · have cu : u.Coprime N := (ZMod.isUnit_iff_coprime u N).1 (IsUnit.of_pow_eq_one
      (par.ord ▸ pow_orderOf_eq_one (u : ZMod N)) par.np.ne_zero)
    obtain ⟨t, ⟨tk, tX⟩, a⟩ := exists_mem_agree_on_rootsOfUnity_of_inertia sq (Gal Q.k ⊓ Gal X) hH (powMonoidHom u)
      (fun t _ td ζ hζ => hζ.pow_of_coprime u (Nat.Coprime.coprime_dvd_right td cu))
    have a' : ∀ z : Qb, z ^ N = 1 → t z = z ^ u := a
    exact ⟨t, mem_Gal_sup.2 ⟨tk, DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank.tau_K0 par a'⟩, a'⟩

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.PolarisedTypeConjugation DworkFamily.Q.InitialDataTwoPrimeModulus

lemma q_perm {e n u : ℕ} [Fact e.Prime] (hu : orderOf (u : ZMod e) = n) {q : ℕ} (hq : orderOf (q : ZMod e) = n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, (u : ZMod e) ^ (τ j).val = (q : ZMod e) ^ j.val := by
  have := SolubleExtensionTower.range_pow_eq hq hu
  rw [map_range_fin, map_range_fin] at this
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ this
  exact ⟨e, he⟩

lemma seed_place (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {e n u : ℕ} (hu : orderOf (u : ZMod e) = n) (ep : e.Prime)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ (e : Zb) ∉ P ∧ Spl L₀ P ∧ orderOf (GaloisComparison.qq L₀ P : ZMod e) = n := by
  have cm := fL.1
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fN : FiniteDimensional ℚ (L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup fL₀ fc
  obtain ⟨P, hP, oB, -, iP, φ, hφ, m⟩ := hCh (kp L₀) (L₀ ⊔ cyc e) (cm.le.trans le_sup_left) fN t (Gal_anti cm.le ht)
    (insert e B)
  have := hP
  have eP : (e : Zb) ∉ P := oB e (Finset.mem_insert_self _ _) ep
  obtain ⟨m1, m2⟩ := mem_Gal_sup.1 m
  have φL : φ ∈ Gal L₀ := by simpa using mul_mem ht (inv_mem m1)
  have spl : Spl L₀ P := fun g hg => by
    obtain ⟨j, i, hi, n', hn, rfl⟩ := CharactersWithLocalConditions.cyc L₀ cm.le hφ hg.2 hg.1
    exact mul_mem (mul_mem (pow_mem φL j) (Gal_anti le_sup_left (iP hi.1))) hn
  refine ⟨P, hP, fun x hx => oB x (Finset.mem_insert_of_mem hx), eP, spl, ?_⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  have hq : GaloisComparison.qq L₀ P = GaloisComparison.qq (kp L₀) P := mh1.residueCard_eq_of_split₂ cm.le hP spl
  have a1 := frob_root hφ eP hζ.pow_eq_one
  have a2 : (φ⁻¹ * t) ζ = ζ := mem_Gal.1 m2 ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have a3 : t ζ = φ ζ := by
    have : t ζ = (φ * (φ⁻¹ * t)) ζ := by simp
    rw [this, AlgEquiv.mul_apply, a2]
  rw [h1 ζ hζ.pow_eq_one, a1] at a3
  have a4 : ζ ^ (u % e) = ζ ^ (GaloisComparison.qq (kp L₀) P % e) := by
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    exact a3
  have a5 := hζ.pow_inj (Nat.mod_lt _ ep.pos) (Nat.mod_lt _ ep.pos) a4
  have a6 : (u : ZMod e) = (GaloisComparison.qq (kp L₀) P : ZMod e) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 a5
  rw [hq, ← a6]
  exact hu

theorem inertial_type_fermat_fibre {N n u l e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {P : Ideal Zb} {L : Fld}
    (he : e.Prime) (heN : e ∣ N) (N0 : 0 < N) (hu : orderOf (u : ZMod e) = n) (F : Fam N n u l j J) (ι : Ql l ≃+* ℂ)
    (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hNP : (N : Zb) ∉ P)
    (lN : e ≠ l) (jb : PrimeOrderBound n < e) {c c' γ : Qb} (cL : c ∈ L) (c0 : c ≠ 0) (cL' : c' ∈ L) (c0' : c' ≠ 0)
    (hγ : γ ^ N = c) (hγ' : γ ^ e = c')
    (cop : e.Coprime (GaloisComparison.qq L P)) (ord : orderOf ((GaloisComparison.qq L P : ℕ) : ZMod e) = n)
    (hs : ∃ s ∈ Ine P ⊓ Gal L, rho γ s ≠ 1) : TyG ι L P (F.R c 0) e := by
  have : Fact e.Prime := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨e₀, eu, hz⟩ := F.v0z
  obtain ⟨X, hX⟩ := fam_diag F fd hK N0 cL c0 hγ
  set q := GaloisComparison.qq L P with hq
  set e₁ : ZMod e := ZMod.castHom heN (ZMod e) e₀ with he₁
  have e1u : IsUnit e₁ := eu.map (ZMod.castHom heN (ZMod e))
  have fixc : ∀ x ∈ Ine P ⊓ Gal L, x c = c := fun x hx => mem_Gal.1 hx.2 _ cL
  have fixc' : ∀ x ∈ Ine P ⊓ Gal L, x c' = c' := fun x hx => mem_Gal.1 hx.2 _ cL'
  have ne : ∀ x, ι (j (rho γ x)) ≠ 0 := fun x e => rho_ne N0 hγ c0 (x := x)
    (j.injective (ι.injective (by simpa using e)))
  let θ : G → ℂˣ := fun x => Units.mk0 (ι (j (rho γ x))) (ne x)
  have θv : ∀ x, ((θ x : ℂˣ) : ℂ) = ι (j (rho γ x)) := fun x => rfl
  have θN : ∀ x ∈ Ine P ⊓ Gal L, θ x ^ e = 1 := fun x hx => Units.ext (by
    rw [Units.val_pow_eq_pow_val, θv, ← map_pow, ← map_pow, rho_pow he.pos hγ' c0' (fixc' x hx)]; simp)
  have θm : IsHom (Ine P ⊓ Gal L) θ := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, θv, θv, θv, rho_mul N0 hγ c0 hP hNP ha.1 (fixc a ha) (fixc b hb)]; simp)
  let ϑ : G → ℂˣ := fun x => θ x ^ e₁.val
  have e0 : e₁.val.Coprime e := by
    have h1 : e₁ ≠ 0 := e1u.ne_zero
    have h2 : e₁.val ≠ 0 := fun h => h1 ((ZMod.val_eq_zero e₁).1 h)
    exact ((Nat.Prime.coprime_iff_not_dvd he).2 fun d =>
      h2 (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt e₁))).symm
  obtain ⟨s, hs, s1⟩ := hs
  have tm : Tm L P e ϑ := by
    refine ⟨fun a ha b hb => ?_, ⟨IntermediateField.adjoin ℚ {γ}, fd_adjoin γ, fun g hg hg' => ?_⟩,
      fun g hg => ?_, s, hs, ?_⟩
    · show θ (a * b) ^ e₁.val = θ a ^ e₁.val * θ b ^ e₁.val
      rw [θm a ha b hb, mul_pow]
    · have : rho γ g = 1 := by
        rw [rho, mem_Gal_adjoin.1 hg', div_self (gam_ne N0 hγ c0)]
      show θ g ^ e₁.val = 1
      have t1 : θ g = 1 := Units.ext (by rw [θv, this]; simp)
      rw [t1, one_pow]
    · show (θ g ^ e₁.val) ^ e = 1
      rw [pow_right_comm, θN g hg, one_pow]
    · apply orderOf_eq_prime
      · show (θ s ^ e₁.val) ^ e = 1
        rw [pow_right_comm, θN s hs, one_pow]
      · intro h
        have := (pow_eq_one_iff_of_coprime e0).1 ⟨h, θN s hs⟩
        exact s1 (j.injective (ι.injective (by
          have e2 := congrArg Units.val this
          rw [θv] at e2
          simpa using e2)))
  obtain ⟨τ, hτ⟩ := q_perm hu ord
  have hb : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), ((gn X)⁻¹ * gen (F.R c 0) x * ((gn X)⁻¹)⁻¹).val =
      Matrix.diagonal fun i : Fin n => j (rho γ x) ^ (e₀ * (u : ZMod N) ^ i.val).val := fun x hx => by
    have e1 : gen (F.R c 0) x = gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹ := by
      rw [gen, hX P hP hl hNP x hx, map_mul, map_mul, map_inv]
    rw [e1, inv_inv, show (gn X)⁻¹ * (gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹) * gn X =
      gn (F.V0 1 (rho γ x)) by group]
    exact hz _ (rho_pow N0 hγ c0 (fixc x hx))
  obtain ⟨Y, hY⟩ := perm_form τ hb
  refine ⟨he, jb, lN, hP, hl, ϑ, tm, cop, ord, fun i g => ((ϑ g ^ q ^ i.val : ℂˣ) : ℂ), Y,
    (map_range_fin n (fun k g => ((ϑ g ^ q ^ k : ℂˣ) : ℂ))).symm, fun x hx => ?_⟩
  rw [hY x hx, Matrix.diagonal_map (map_zero ι)]
  congr 1
  ext i
  have w1 : (ι (j (rho γ x))) ^ e = 1 := by
    rw [← map_pow, ← map_pow, rho_pow he.pos hγ' c0' (fixc' x hx)]; simp
  rw [map_pow]
  show _ = (((θ x ^ e₁.val) ^ q ^ i.val : ℂˣ) : ℂ)
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, θv]
  have w2 : (ι (j (rho γ x)) ^ e₁.val) ^ e = 1 := by rw [pow_right_comm, w1, one_pow]
  have e3 := pow_val_mul w1 e₁ (((q ^ i.val : ℕ) : ZMod e))
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ w2] at e3
  rw [e3]
  rw [pow_cast heN w1, map_mul, map_pow, map_natCast, hτ, ← he₁]
  push_cast
  rfl

theorem fermat_fibre_conj_diagonal {N u l n e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {k : Fld} {c : Qb}
    {P : Ideal Zb} (par : IsDworkParameterAnyRank N n u) (he : e.Prime) (heN : e ∣ N) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k)
    (ck : c ∈ k) (c0 : c ≠ 0) [P.IsPrime] (eP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ)
    (od : orderOf (GaloisComparison.qq k P : ZMod e) = n) :
    ∃ W : Rep n (Ol l), Iso (Gal k) W (F.R c 0) ∧ ∀ g ∈ Gal k ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  have N0 : 0 < N := by have := par.three; omega
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨θ, b, e', -, -, -, -, ind⟩ := F.fer k c fk k0 ck c0
  have hb : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq k P : ZMod e) := fun z hz => by
    rw [DworkFamily.FrobeniusMonomialShape.frob_root eP hφ hz, ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
  obtain ⟨σ, hσ⟩ := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.ex_sig par k0 he heN hφ.1 hb od
  obtain ⟨W, I, iso⟩ := ind σ hσ
  exact ⟨W, iso, fun g hg a b' h => FrobeniusMonomialShape.diag_cyc Gal_sup_le_right
    (fun i j m => DworkFamily.Q.GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) m) I hg.1 hg.2 a b' h⟩

theorem seed_ex (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {N e n u : ℕ} (hu : orderOf (u : ZMod e) = n) (nn : IsPrimeDivisorOfSquarefree N e)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) [NumberField (kp L₀)] :
    ∃ (P₁ P₂ : Ideal Zb) (c : 𝓞 (kp L₀)), c ≠ 0 ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, Spl L₀ P) ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (N : Zb) ∉ P) ∧
      (∃ B : Finset ℕ, ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ¬ Off B P) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n) ∧ Two (ConjugatePlacesOfPair L₀ P₁ P₂) ∅ ∧
      ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ γ : Qb, γ ^ e = ((c : kp L₀) : Qb) → ∃ s ∈ Ine P ⊓ Gal L₀, PolarisedTypeConjugation.rho γ s ≠ 1 := by
  have cm := fL.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  have ep := nn.ep
  obtain ⟨P₁, m₁, o₁', e₁, s₁, o₁⟩ := seed_place hCh fL hu ep ht h1 N.primeFactors
  have := m₁
  have f₁ : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P₁ := fun t tp td =>
    o₁' t (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩) tp
  obtain ⟨t₁, tp₁, tP₁⟩ := exists_prime_under P₁
  obtain ⟨P₂, m₂, oB, e₂, s₂, o₂⟩ := seed_place hCh fL hu ep ht h1 (insert t₁ N.primeFactors)
  have := m₂
  have f₂ : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P₂ := fun t tp td =>
    oB t (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩)) tp
  obtain ⟨t₂, tp₂, tP₂⟩ := exists_prime_under P₂
  have n₂ : (t₁ : Zb) ∉ P₂ := oB t₁ (by simp) tp₁
  have hm : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact smul_max m₁ g
    · exact smul_max m₂ g
  obtain ⟨c, c0, hc⟩ := PolarisedTypeConjugation.ex_pow (k := kp L₀) ({P₁, P₂} : Finset (Ideal Zb)) (by
    intro P hP
    rcases Finset.mem_insert.1 hP with rfl | h
    · exact m₁
    · rw [Finset.mem_singleton.1 h]; exact m₂) (by
    have key : P₁.under (𝓞 (kp L₀)) ≠ P₂.under (𝓞 (kp L₀)) := fun z => n₂ (by
      have : ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₁.under (𝓞 (kp L₀)) := by
        show algebraMap (𝓞 (kp L₀)) Zb _ ∈ P₁
        rw [map_natCast]
        exact tP₁
      rw [z] at this
      have e' : algebraMap (𝓞 (kp L₀)) Zb ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₂ := this
      rwa [map_natCast] at e')
    intro P hP P' hP' z
    rcases Finset.mem_insert.1 hP with rfl | h <;> rcases Finset.mem_insert.1 hP' with rfl | h'
    · rfl
    · rw [Finset.mem_singleton.1 h'] at z ⊢
      exact absurd z key
    · rw [Finset.mem_singleton.1 h] at z ⊢
      exact absurd z.symm key
    · rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h']) (fun _ => 1)
  have hDq : ∀ {g : G} {P : Ideal Zb} [P.IsMaximal], g ∈ Gal (kp L₀) → GaloisComparison.qq L₀ (g • P) = GaloisComparison.qq L₀ P := fun hg =>
    residueCard_smul_eq (fun x hx => kb.conj_mem_gal_of_fd fL hg hx) fun x hx => by simpa using kb.conj_mem_gal_of_fd fL (inv_mem hg) hx
  have hDe : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (e : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact fun z => e₁ (nat_mem.1 z)
    · exact fun z => e₂ (nat_mem.1 z)
  have hD3 : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩ t tp td
    · exact fun z => f₁ t tp td (nat_mem.1 z)
    · exact fun z => f₂ t tp td (nat_mem.1 z)
  refine ⟨P₁, P₂, c, c0, hm, ?_, fun P hP => not_mem_N nn.sq (hm P hP) (hD3 P hP), ⟨{t₁, t₂}, ?_⟩, ?_,
    ⟨P₁, left_mem_Dset, P₂, right_mem_Dset, ?_, by simp, by simp⟩, ?_⟩
  · rintro P ⟨g, hg, rfl | rfl⟩
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₁
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₂
  · rintro P ⟨g, -, rfl | rfl⟩ o
    · exact o t₁ (by simp) tp₁ (nat_mem.2 tP₁)
    · exact o t₂ (by simp) tp₂ (nat_mem.2 tP₂)
  · rintro P ⟨g, hg, rfl | rfl⟩
    · rw [hDq hg]; exact o₁
    · rw [hDq hg]; exact o₂
  · intro s sp sP sP'
    have : s = t₁ := CharactersWithLocalConditions.prime_unique m₁.ne_top sp tp₁ sP tP₁
    exact n₂ (this ▸ sP')
  · rintro P ⟨g, hg, rfl | rfl⟩ γ hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₁
      obtain ⟨a, b⟩ := hc P₁ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₁ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inl rfl⟩) hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₂
      obtain ⟨a, b⟩ := hc P₂ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₂ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inr rfl⟩) hγ

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

lemma IsPrimeDivisorOfSquarefree.e_of {N e : ℕ} (h : IsPrimeDivisorOfSquarefree N e) {P : Ideal Zb} (a : (N : Zb) ∉ P) : (e : Zb) ∉ P := fun m => a (by
  rw [h.Neq, Nat.cast_mul]
  exact P.mul_mem_right _ m)

structure BaseFieldData (N e n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L₀ : Fld) (c : Qb) (c₁ : Zb)
    (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ) : Prop where
  par : IsDworkParameterAnyRank N n u
  nn : IsPrimeDivisorOfSquarefree N e
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L₀
  k0 : K0 N n u ≤ L₀
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L₀
  cz : (c₁ : Qb) = c
  cu : ∀ P : Ideal Zb, P.IsMaximal → Off Bc P → UnitAt P c
  cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c
  ψrp : IsRep (Gal L₀) (c1 ψp)
  ψrl : IsRep (Gal L₀) (c1 ψl)
  ψcd : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps l g ^ (N - n - 1) * (((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  psiConjugateDual : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1
  ψcmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → (p : Zb) ∉ P → (l : Zb) ∉ P →
    Unram L₀ P (c1 ψp) ∧ Unram L₀ P (c1 ψl) ∧ ∀ φ, IsFrob L₀ P φ →
      ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)
  ψl1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L₀ P (c1 ψl)
  wtW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR n l L₀ P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n)
  pl : p ≠ l
  pn : p ≠ n
  lN : ¬ l ∣ N
  l1N : l ≡ 1 [MOD N]
  pN : ¬ p ∣ N
  lsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀
  dv0 : IsSplitPlaceSetAwayFromEll l L₀ D₀
  two0 : Two D₀ ∅
  tyW : ∀ P ∈ D₀, TyG ιl L₀ P (Fl.R c 0) e
  ψD : ∀ P ∈ D₀, Unram L₀ P (c1 ψl)
  od : ∀ P ∈ D₀, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n
  eD : ∀ P ∈ D₀, (N : Zb) ∉ P
  el : e ≠ l

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

theorem exists_tower_primeSwitchInput (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : BaseFieldData N e n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ) {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have nn := pre.nn
  have ep := nn.ep
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow nn.Npos.ne']; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert p (N.primeFactors ∪ (Bc ∪ B₁ ∪ BD))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have NB : ∀ {t : ℕ}, t.Prime → t ∣ N → t ∈ B := fun tp td => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩)))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := N) nn.Npos
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have nL : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have lk : kp L₀ ≤ kp L := BrauerDescentCMFields.maximalRealSubfield_mono₂ le
  have k0L : K0 N n u ≤ L := pre.k0.trans le
  have cL : c ∈ L := le cL₀
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L := fun P hm hl g hg => by
    have : g ∈ loc L₀ P := ⟨hg, pre.lsplit P hm hl hg⟩
    rw [← (kl P hm hl).2] at this
    exact this.2
  have eL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P = loc L₀ P := fun P hm hl => (kl P hm hl).2
  have sD : ∀ P ∈ D₀, loc L₀ P ≤ Gal L := fun P hP g hg => by
    rw [← (kD P hP).2] at hg
    exact hg.2
  have ψI : ∀ P ∈ D₀, ∀ g ∈ Ine P ⊓ Gal L, (ψl g)⁻¹ = 1 := fun P hP g hg =>
    one_chr (pre.ψD P hP g ⟨hg.1, Gal_anti le hg.2⟩)
  obtain ⟨P₀, h0, -⟩ := id pre.two0
  have hP₀ := pre.dv0.max P₀ h0
  have := hP₀
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have od : orderOf (GaloisComparison.qq L P₀ : ZMod e) = n := by
    rw [mh1.residueCard_eq_of_split₂ le hP₀ (sD P₀ h0)]
    exact pre.od P₀ h0
  obtain ⟨W', iW, dW⟩ := fermat_fibre_conj_diagonal Fl pre.par ep nn.eN fd k0L cL pre.c0 (nn.e_of (pre.eD P₀ h0)) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (N : Zb) ∉ P := not_mem_N nn.sq hP fun t tp td => o t (NB tp td) tp
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow nn.Npos.ne', zero_sub]
          exact fun z => u1 (by simpa using z)) x hx
    · have hU : P ∈ RemainingBadPlaces l D₀ B := ⟨hP, o, nD, nl⟩
      have xl : x ∈ loc L P := ⟨Ine_le_Dec P hx.1, hx.2⟩
      refine one_of_diag (CharacterTwistImage.iso_tw (fun g => (ψl g)⁻¹) iW) hx.2 (fun a b h => ?_) ((kU P hU).2.2.2 x hx).2
      rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨hx.2, (kU P hU).2.1 xl⟩ a b h, smul_zero]
  have hR := hRU L le fL
  refine ⟨L, nL, tw, dL, ?_⟩
  exact
    { par := pre.par
      comp := pre.comp
      fd := fL
      k0 := k0L
      c0 := pre.c0
      const_mem_plusField := lk pre.const_mem_plusField
      rep := hR.rep
      pol := hR.pol
      pcr := hR.pcr
      reg := hR.reg
      unrAe := hR.unrAe
      ψrp := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrp
      ψrl := BrauerDescentCMFields.isRep_mono (Gal_anti le) pre.ψrl
      ψcd := fun s hs sn g hg => pre.ψcd s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      psiConjugateDual := fun s hs sn g hg => pre.psiConjugateDual s (Gal_anti lk hs) (fun m => sn (BrauerDescentCMFields.cm_key fL₀ fL le ⟨hs, m⟩)) g
        (Gal_anti le hg)
      ψcmp := by
        refine ⟨B₁, fun P hm o hp hl => ?_⟩
        obtain ⟨a, b, e'⟩ := hB₁ P hm o hp hl
        refine ⟨BrauerDescentCMFields.unram_mono le a, BrauerDescentCMFields.unram_mono le b, fun φ hφ => ?_⟩
        have := hm
        obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
        obtain ⟨φ₀, h₀⟩ := exists_frob L₀ P
        rw [chr_frob le hm hφ h₀ hf pre.ψrp a, chr_frob le hm hφ h₀ hf pre.ψrl b]
        have := e' φ₀ h₀
        push_cast
        rw [map_pow, map_pow, this]
      ψl1 := fun P hm hl => cris_up fd (eL P hm hl) (pre.ψl1 P hm hl)
      wtW := fun P hm hl => deRham_of_loc_eq fd (eL P hm hl) (pre.wtW P hm hl)
      lC := hC
      pl := pre.pl
      pn := pre.pn
      lN := pre.lN
      l1N := pre.l1N
      pN := pre.pN
      lsplit := decL
      cl := pre.cl
      ep := ep
      eN := nn.eN
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus
set_option backward.isDefEq.respectTransparency false

lemma cyc_le {t N : ℕ} (d : t ∣ N) : cyc t ≤ cyc N :=
  IntermediateField.adjoin.mono _ _ _ fun z hz => by
    obtain ⟨m, rfl⟩ := d
    have h : z ^ t = 1 := hz
    show z ^ (t * m) = 1
    rw [pow_mul, h, one_pow]

lemma mod_N {l N : ℕ} (lp : l.Prime) (sq : Squarefree N) (lN : N < l)
    (h : ∀ {t : ℕ}, t ∣ N → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (cyc t)) : l ≡ 1 [MOD N] := by
  have dv : N ∣ l - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    refine Finset.prod_primes_dvd _ (fun t ht => (Nat.prime_of_mem_primeFactors ht).prime) fun t ht => ?_
    have tp := Nat.prime_of_mem_primeFactors ht
    have td := Nat.dvd_of_mem_primeFactors ht
    have tl : t ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) td
    exact (Nat.modEq_iff_dvd' lp.one_lt.le).1 (split_mod lp tp (by omega) (h td)).symm
  exact ((Nat.modEq_iff_dvd' lp.one_lt.le).2 dv).symm

theorem pre_ex (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {N e n u p : ℕ} [Fact p.Prime] {L₀ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {ιp : Ql p ≃+* ℂ} {R : Rep n (Ol p)} (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀) (repL : IsRep (Gal L₀) R)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (C' : ℕ) (pC : p ≤ C') :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb) (c₁ : Zb) (ψp : G → (Ol p)ˣ)
      (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ), C' < l ∧
      BaseFieldData N e n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L₀ c c₁ ψp ψl D₀ Bc ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
        red (TensorProductLifting.tw R ψp) g = 1 ∧ red ((Fm p (jOf ιp φ₀) N u hpar hp).R c 0) g = 1 := by
  have cm := fL.1
  have fd : FiniteDimensional ℚ L₀ := cm.fd
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have ep := nn.ep
  obtain ⟨P₁, P₂, b', b0, hDm, hspl, hDe, ⟨Bd, hBd⟩, hDo, htwo, hs⟩ := seed_ex hCh fL hu nn ht h1
  have bk0 : (b' : kp L₀) ≠ 0 := by exact_mod_cast b0
  have bq0 : ((b' : kp L₀) : Qb) ≠ 0 := fun e => bk0 (Subtype.ext e)
  have bL : ((b' : kp L₀) : Qb) ∈ L₀ := cm.le (b' : kp L₀).2
  obtain ⟨c', hc'⟩ : ∃ c' : 𝓞 (kp L₀), c' = b' ^ (N / e) := ⟨_, rfl⟩
  have c0 : c' ≠ 0 := hc' ▸ pow_ne_zero _ b0
  have ck0 : (c' : kp L₀) ≠ 0 := by exact_mod_cast c0
  have cq0 : ((c' : kp L₀) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have cm' : ((c' : kp L₀) : Qb) ∈ kp L₀ := (c' : kp L₀).2
  have cL : ((c' : kp L₀) : Qb) ∈ L₀ := cm.le cm'
  have cb : ((c' : kp L₀) : Qb) = ((b' : kp L₀) : Qb) ^ (N / e) := by
    rw [hc']
    push_cast
    rfl
  obtain ⟨Bc, hBc⟩ := PolarisedTypeConjugation.almost_unit c' c0
  obtain ⟨ψ, Bψ, hψ⟩ := hPsi N n u φ₀ J Fm L₀ ((c' : kp L₀) : Qb) (ConjugatePlacesOfPair L₀ P₁ P₂) hpar nn.sq fL k0 cm' cq0
    (fun P hP => ⟨hDm P hP, hspl P hP⟩) hDe ⟨Bd, hBd⟩
  obtain ⟨ψrep, ψcd, -, ψcmp, -⟩ := hψ p ιp hp
  have sm := smooth_red_twist fd repL ψrep
  have repF : IsRep (Gal L₀) ((Fm p (jOf ιp φ₀) N u hpar hp).R ((c' : kp L₀) : Qb) 0) :=
    (Fm p (jOf ιp φ₀) N u hpar hp).rep L₀ _ 0 fd k0 cL (zero_mem _) cq0
      (by rw [zero_pow nn.Npos.ne']; exact cq0.symm)
  obtain ⟨N₁, fN₁, hN₁⟩ := sm
  obtain ⟨N₂, fN₂, hN₂⟩ := th2.sm_red_of_isRep repF
  have fc : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have fW : FiniteDimensional ℚ (L₀ ⊔ N₁ ⊔ N₂ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fd fN₁) fN₂) fc
  obtain ⟨X₂, fX₂, leX₂, nX₂⟩ := exists_normal (L₀ ⊔ N₁ ⊔ N₂ ⊔ cyc N : Fld)
  have l1' : L₀ ≤ X₂ := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l2' : N₁ ≤ X₂ := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l3' : N₂ ≤ X₂ := (le_sup_right.trans le_sup_left).trans leX₂
  have l4' : cyc N ≤ X₂ := le_sup_right.trans leX₂
  obtain ⟨l, lp, Cl, hlX⟩ := h0 X₂ (C' + N + Bc.sup id + Bψ.sup id + Bd.sup id) fX₂
    ⟨bot_le, fun g _ h hh => nX₂ g h hh⟩
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ιl⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  have notin : ∀ {B : Finset ℕ}, B.sup id + 0 < l → l ∉ B := fun {B} hb m => by
    have := Finset.le_sup (f := id) m
    simp only [id] at this
    omega
  have lBc : l ∉ Bc := notin (by omega)
  have lBψ : l ∉ Bψ := notin (by omega)
  have lBd : l ∉ Bd := notin (by omega)
  have hl : ¬ l ∣ N := fun d => by
    have := Nat.le_of_dvd nn.Npos d
    omega
  have leN : e ≤ N := nn.prime_factor_le_level
  have l1 : l ≡ 1 [MOD N] := mod_N lp nn.sq (by omega) fun td P hP lP =>
    ((hlX P hP lP).trans (Gal_anti l4')).trans (Gal_anti (cyc_le td))
  have dl : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (l : Zb) ∉ P := fun P hP lP => by
    have := hDm P hP
    have o := hBd P hP
    simp only [Off, not_forall, not_not] at o
    obtain ⟨t, tB, tp, tP⟩ := o
    exact lBd (CharactersWithLocalConditions.prime_unique (hDm P hP).ne_top tp lp tP lP ▸ tB)
  have unit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P ((c' : kp L₀) : Qb) := fun P hP lP =>
    hBc P hP fun t tB tp tP => lBc (CharactersWithLocalConditions.prime_unique hP.ne_top tp lp tP lP ▸ tB)
  have decL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀ := fun P hP lP =>
    (hlX P hP lP).trans (Gal_anti l1')
  obtain ⟨lrep, lcd, lunr, lcmp, lwt⟩ := hψ l ιl hl
  obtain ⟨B₁, c1'⟩ := ψcmp l ιl hl
  obtain ⟨B₂, c2'⟩ := lcmp p ιp hp
  have wt := lwt lBψ hl l1 fun P hP lP => ⟨decL P hP lP, unit P hP lP⟩
  have comp : ∀ x : Qb, ιl (jOf ιl φ₀ x) = ιp (jOf ιp φ₀ x) := fun x => by simp [jOf]
  have npl : p ≠ l := fun e' => by omega
  have dinv : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ g ∈ Gal (kp L₀), g • P ∈ ConjugatePlacesOfPair L₀ P₁ P₂ := fun P hP g hg => smul_mem_Dset hP hg
  refine ⟨l, ‹_›, ιl, hl, ((c' : kp L₀) : Qb), algebraMap (𝓞 (kp L₀)) Zb c', ψ p ιp, ψ l ιl, ConjugatePlacesOfPair L₀ P₁ P₂, Bc, by omega, ?_,
    fun P hP lP g hg => ⟨hN₁ g hg.2 (Gal_anti l2' (hlX P hP lP hg.1)), hN₂ g hg.2 (Gal_anti l3' (hlX P hP lP hg.1))⟩⟩
  exact
    { par := hpar, nn := nn, comp := comp, fd := fL, k0 := k0, c0 := cq0, const_mem_plusField := cm', cz := rfl, cu := hBc, cl := unit
      ψrp := ψrep, ψrl := lrep, ψcd := lcd, psiConjugateDual := ψcd
      ψcmp := ⟨B₁ ∪ B₂, fun P hP o pP lP => by
        have a := c1' P hP (fun t ht => o t (Finset.mem_union_left _ ht)) pP lP
        have b := c2' P hP (fun t ht => o t (Finset.mem_union_right _ ht)) lP pP
        exact ⟨a.1, b.1, a.2⟩⟩
      ψl1 := fun P hP lP => (wt P hP lP).1, wtW := fun P hP lP => (wt P hP lP).2
      pl := npl, pn := pn, lN := hl, l1N := l1, pN := hp, lsplit := decL
      dv0 := ⟨hDm, hspl, dl, ⟨Bd, hBd⟩, dinv⟩, two0 := htwo
      tyW := fun P hP => by
        have := hDm P hP
        obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((b' : kp L₀) : Qb) ep.pos
        have hγN : γ ^ N = ((c' : kp L₀) : Qb) := by rw [nn.Neq, pow_mul, hγ, cb]
        exact inertial_type_fermat_fibre ep nn.eN nn.Npos hu _ ιl fd k0 (hDm P hP) (dl P hP) (hDe P hP) (by omega) hJ cL cq0 bL bq0 hγN hγ
          (coprime_residueCard ep (nn.e_of (hDe P hP))) (hDo P hP) (hs P hP γ hγ)
      ψD := fun P hP => lunr P hP (dl P hP)
      od := hDo, eD := hDe, el := by omega }


end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

lemma fix_dvd {k : Type} [Field k] {p a f : ℕ} (af : a ∣ f) {M : Matrix (Fin n) (Fin n) k} (h : C.Fix (p ^ a) M) :
    C.Fix (p ^ f) M := fun i j => by
  obtain ⟨m, rfl⟩ := af
  rw [pow_mul]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, ih, h i j]

lemma step_cyc {A B X Z : Fld} (d : LinearlyDisjointFromGalois A B X) (cX : Z ≤ X) {g : G} (hg : g ∈ Gal A) (gc : g ∈ Gal Z) :
    ∃ h ∈ Gal B, h ∈ Gal Z ∧ h⁻¹ * g ∈ Gal X := by
  obtain ⟨h, hh, m⟩ := d g hg
  refine ⟨h, hh, ?_, m⟩
  have := mul_mem gc (inv_mem (Gal_anti cX m))
  simpa using this

theorem res_of (hRho : ResidualTwistRationalModel) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f a : ℕ} {F : Fld} [NumberField F] [IsCMField F] [NumberField L]
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p}
    (sw : PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e μ) (le : L₀ ≤ L) (FL : F ≤ L)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (d2 : 2 * n * n.totient * a ∣ f)
    (pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1) (p2 : p ≠ 2) (np : n < p)
    (repF : IsRep (Gal F) R) (polF : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen R)) (symF : Even n → SymPol F R)
    (fixF : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    DworkCurveStepHyp N n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have ne1 : n + 1 ≤ N := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.n_lt sw.par
  have rho : ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fun g hg => fix_dvd af (fix g hg), fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n N L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.acts_through_neg_memPowersMod fL sw.par sw.k0
          const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := hRho N n p f a F L R ψp sw.par.n3 (by omega) p2 np a0 af d2 pw FL fL repF polF symF fixF sw.ψrp sw.psiConjugateDual rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0 (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hRho : ResidualTwistRationalModel) {f a : ℕ} {F X₁ : Fld} [NumberField F] [IsCMField F]
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (dC : LinearlyDisjointFromGalois F (L₀ ⊔ cyc N : Fld) X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (gX₁ : GalOver ⊥ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (repF : IsRep (Gal F) R) (polF : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen R)) (symF : Even n → SymPol F R)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (d2 : 2 * n * n.totient * a ∣ f)
    (pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C')
    (rel : 4 * (n * n) < (Gal (cyc p)).relIndex (Gal F)) :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      DworkCurveStepHyp N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchInput N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c R ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → 4 * (n * n) < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red R) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar nn hu hp hJ pn fL k0 repL₀ ht h1 C' pC
  have cechNerveFace : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) cechNerveFace
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc N : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchInput hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) N u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow nn.Npos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have fc' : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc (Fact.out : p.Prime).pos
  have A1 : XR ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_left.trans le_sup_left).trans le_sup_left
  have A2 : XW ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_right.trans le_sup_left).trans le_sup_left
  have A3 : cyc p ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := le_sup_right.trans le_sup_left
  have A4 : X₁ ⊔ cyc N ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := le_sup_right
  have B1 : X₁ ≤ X' := (le_sup_left.trans le_sup_left).trans leX'
  have B2 : cyc N ≤ X' := le_sup_right.trans leX'
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N), tw, lC, ?_, sw, fun K' a b => ?_,
    fun K' a b => ⟨hXR _ K' A1 a b, hXW _ K' A2 a b⟩, fun K' a b => ?_⟩
  · exact res_of hRho hPolM sw le FL pf a0 af d2 pw p2 np repF polF symF fix fixL irrL atl
      (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc') (AutomorphyLiftingStatement.fd_sup fX₁ cechNerveFace))
      (sup_gal (sup_gal (sup_gal gR gW) (gal_cyc p)) (sup_gal gX₁ (gal_cyc N))) (lR.trans A1)
  · rw [← rel_up FL dFL cX A3 a b]
    exact rel
  · refine fun V hV => bigF.1 V fun g hg v hv => ?_
    obtain ⟨h₁, hh₁, m₁⟩ := dC g hg.1
    obtain ⟨a₁, a₂⟩ := mem_Gal_sup.1 hh₁
    obtain ⟨h₂, hh₂, c₂, m₂⟩ := step_cyc dL B2 a₁ a₂
    obtain ⟨h₃, hh₃, c₃, m₃⟩ := step_cyc b (le_sup_right.trans A4) hh₂ c₂
    have w : h₃⁻¹ * g ∈ Gal X₁ := by
      have e : h₃⁻¹ * g = (h₃⁻¹ * h₂) * ((h₂⁻¹ * h₁) * (h₁⁻¹ * g)) := by group
      rw [e]
      exact mul_mem (Gal_anti (le_sup_left.trans A4) m₃) (mul_mem (Gal_anti B1 m₂) m₁)
    have hF : h₃ ∈ Gal F := Gal_anti (FL.trans a) hh₃
    have mF : h₃⁻¹ * g ∈ Gal F := mul_mem (inv_mem hF) hg.1
    have e : g = h₃ * (h₃⁻¹ * g) := by group
    have e2 : red R g = red R h₃ := by
      conv_lhs => rw [e]
      rw [hom _ hF _ mF, ker _ mF w, mul_one]
    rw [e2]
    exact hV h₃ (mem_Gal_sup.2 ⟨hh₃, c₃⟩) v hv

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.Q.InitialDataTwoPrimeModulus

lemma big_of {N n p B : ℕ} {ee : ℕ → ℕ} (hN : N = ee 0 * ∏ d ∈ n.divisors.erase 1, ee d)
    (hpr : ∀ d ∈ DworkFamily.DeterminantClassAllRanks.ModulusPrimeIndex n, (ee d).Prime ∧ B < ee d ∧ ee d ≠ p) (t : ℕ) (tp : t.Prime) (td : t ∣ N) : B < t := by
  rw [hN] at td
  rcases (Nat.Prime.dvd_mul tp).1 td with h | h
  · have h0 := hpr 0 (Finset.mem_insert_self _ _)
    rw [(Nat.prime_dvd_prime_iff_eq tp h0.1).1 h]
    exact h0.2.1
  · obtain ⟨d, hd, hqd⟩ := (Prime.dvd_finsetProd_iff tp.prime _).1 h
    have h1 := hpr d (Finset.mem_insert_of_mem hd)
    rw [(Nat.prime_dvd_prime_iff_eq tp h1.1).1 hqd]
    exact h1.2.1

lemma symPol_conj {p n : ℕ} [Fact p.Prime] {F : Fld} (X : GL (Fin n) (Ol p)) {r : Rep n (Ol p)} (h : SymPol F r) :
    SymPol F (cj X r) := by
  intro c hc cc A hA
  set Y : GL (Fin n) (Ql p) := Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) X with hY
  set y : Matrix (Fin n) (Fin n) (Ql p) := Y.val with hy
  set d : Matrix (Fin n) (Fin n) (Ql p) := (Y⁻¹).val with hd
  have h1 : d * y = 1 := by rw [hd, hy, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : y * d = 1 := by rw [hd, hy, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h3 : yᵀ * dᵀ = 1 := by rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
  have h4 : dᵀ * yᵀ = 1 := by rw [← Matrix.transpose_mul, h2, Matrix.transpose_one]
  let D : GL (Fin n) (Ql p) := ⟨dᵀ, yᵀ, h4, h3⟩
  have key := h c hc cc (Y⁻¹ * A * D) fun g hg => by
    have e := hA g hg
    rw [ConjugationInvariance.gen_repConj] at e
    simp only [cj, Units.val_mul, Matrix.transpose_mul] at e ⊢
    show _ • ((gen r (c * g * c⁻¹)).val * (d * A.val * dᵀ) * (gen r g).valᵀ) = d * A.val * dᵀ
    set W := (gen r (c * g * c⁻¹)).val * (d * A.val * dᵀ) * (gen r g).valᵀ with hW
    have e' : eps p g ^ (n - 1) • (y * W * yᵀ) = A.val := by
      rw [← e, hW]
      simp only [Matrix.mul_assoc]
      rfl
    rw [← e', Matrix.mul_smul, Matrix.smul_mul]
    rw [show d * (y * W * yᵀ) * dᵀ = (d * y) * W * (yᵀ * dᵀ) by simp only [Matrix.mul_assoc], h1, h3, one_mul, mul_one]
  have k2 : (d * A.val * dᵀ)ᵀ = d * A.val * dᵀ := key
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at k2
  have k3 := congrArg (fun m => y * m * yᵀ) k2
  beta_reduce at k3
  rw [show y * (d * ((A.val)ᵀ * dᵀ)) * yᵀ = (y * d) * (A.val)ᵀ * (dᵀ * yᵀ) by simp only [Matrix.mul_assoc],
    show y * (d * A.val * dᵀ) * yᵀ = (y * d) * A.val * (dᵀ * yᵀ) by simp only [Matrix.mul_assoc], h2, h4, one_mul, mul_one,
    one_mul, mul_one] at k3
  exact k3

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData

theorem step0x (h0 : Z.ExistsSplitPrime) (hCyc : SplitCyclotomicTower) (hPsi : TwistingCharacterExists) (hPolM : Z.MatrixPolarisationOfTraces) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hche : DworkFamily.DeterminantClassAllRanks.ModulusChoiceAnyRank) (hRho : ResidualTwistRationalModel) : DworkParameterChoice := by
  intro n p _ F _ _ ιp r μ J Fm C Cl φ₀ n3 p2 npl Cp rep pol sym ae reg cr bigF hrel
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := by omega
  obtain ⟨M', fM, hM⟩ := th2.sm_red_of_isRep rep
  have fF : FiniteDimensional ℚ F := inferInstance
  have fc : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc pp.pos
  have fS : FiniteDimensional ℚ (F ⊔ M' ⊔ cyc p : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fF fM) fc
  obtain ⟨X₁, fX₁, leX₁, nX₁⟩ := exists_normal (F ⊔ M' ⊔ cyc p : Fld)
  have gX₁ : GalOver ⊥ X₁ := ⟨bot_le, fun g _ h hh => nX₁ g h hh⟩
  have FX : F ≤ X₁ := (le_sup_left.trans le_sup_left).trans leX₁
  have MX : M' ≤ X₁ := (le_sup_right.trans le_sup_left).trans leX₁
  have cX : cyc p ≤ X₁ := le_sup_right.trans leX₁
  obtain ⟨n₀, hn₀⟩ := AutomorphyLiftingStatement.ram_bound fX₁
  obtain ⟨a, a0, trF⟩ := DworkFamily.Q.fina n p F r fF rep
  obtain ⟨N, u, ee, hN, hpr, -, hed, h0a, -, par, hp, sqN, copN, nneg, nmeet, d2, pw⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3 + C) n3 pp p2 (fun d => by have := Nat.le_of_dvd n0 d; omega) a0
  have hB : ∀ t : ℕ, t.Prime → t ∣ N → n₀ + PrimeOrderBound n + n + p + 3 + C < t := big_of hN hpr
  have hm : n ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩⟩
  have ep : (ee n).Prime := (hpr n (Finset.mem_insert_of_mem hm)).1
  have eNd : ee n ∣ N := by
    rw [hN]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm) _
  have nn : IsPrimeDivisorOfSquarefree N (ee n) := ⟨ep, eNd, sqN⟩
  have hu : orderOf (u : ZMod (ee n)) = n := (hed n hm).1
  have eB := hB _ ep eNd
  have cop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd pp).2 hp
  have f0 : 0 < orderOf (p : ZMod N) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient cop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (Nat.totient_pos.2 nn.Npos)
  have pf : p ^ orderOf (p : ZMod N) ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  have af : a ∣ orderOf (p : ZMod N) := (dvd_mul_left a (2 * n * n.totient)).trans d2
  have chx : DworkParameterChoices N n u p (orderOf (p : ZMod N)) a := ⟨par, hp, sqN, copN, fun t tp td => by
      have := hB t tp td
      omega, fun d hd h1 => by
      have hm' : d ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨hd, by omega⟩⟩
      refine ⟨ee d, (hpr d (Finset.mem_insert_of_mem hm')).1, ?_, hed d hm'⟩
      rw [hN]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm') _,
    ⟨ee 0, (hpr 0 (Finset.mem_insert_self _ _)).1, by rw [hN]; exact dvd_mul_right _ _, h0a⟩,
    f0, rfl, a0, af, d2, pw, nneg, nmeet⟩
  obtain ⟨X, fix⟩ := FZ.rat_q a0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1) trF
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (N.primeFactors ∪ Bae) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have NT : ∀ {t : ℕ}, t.Prime → t ∣ N → t ∈ T := fun tp td => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨tp, td, sqN.ne_zero⟩))
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S :=
    fun t P hP tp td tP => Finset.mem_union_left _ (hB₁ P hP fun o => o t (NT tp td) tp tP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, dC, t, ht, h1⟩ := l0_ex hFl hCyc Q hQ FX gX₁ par sqN
    (fun t tp td => hn₀ t tp (by have := hB t tp td; omega)) he hfro
  have h1e : ∀ z : Qb, z ^ ee n = 1 → t z = z ^ u := fun z hz => h1 z (by
    obtain ⟨m, hm'⟩ := eNd
    rw [hm', pow_mul, hz, one_pow])
  have FL₀ : F ≤ Q.k ⊔ K0 N n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, rels, bigs, irrs⟩ := after_L0 (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod N)) (Cc := Cl N) h0 hPsi hCh hPolM hQU hFl hBigImageDisjointExtension hBW hRho par nn hu
    hp (by omega) (by omega) fL₀ le_sup_right
    (fun L le fL => DworkFamily.X.RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF dC fX₁ gX₁ homR ker cX fix repR
    (ConjugationInvariance.polarised_repConj X pol) (fun ev => symPol_conj X (sym ev)) bigR ht h1e pf a0 af d2 pw p2 npl
    (C + Cl N + p ^ (orderOf (p : ZMod N) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega) hrel
  refine ⟨L, nL, N, orderOf (p : ZMod N), a, u, l, ee n, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, chx, fun t tp td => by have := hB t tp td; omega, res, sw, rels, bigs, irrs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.CyclotomicDegreeBound.AuxiliaryFieldSqDegree
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightBaseExtension DworkFamily.X.RegularWeightInitialReduction DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData DworkFamily.CyclotomicDegreeBound
set_option backward.isDefEq.respectTransparency false

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem exists_auxiliary_field_sqDegree (h0 : Z.ExistsSplitPrime) (hPsi : TwistingCharacterExists) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hRho : ResidualTwistRationalModel) {f a : ℕ} {F X₁ : Fld} [NumberField F] [IsCMField F]
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), IsDworkParameterAnyRank N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} (hpar : IsDworkParameterAnyRank N n u) (nn : IsPrimeDivisorOfSquarefree N e) (hu : orderOf (u : ZMod e) = n)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RegularDeRhamOverExtension p L R μ)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (dC : LinearlyDisjointFromGalois F (L₀ ⊔ cyc N : Fld) X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (gX₁ : GalOver ⊥ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ a) (red R g).val)
    (repF : IsRep (Gal F) R) (polF : PolarisedDeformation.Pol (PolarisedDeformation.kp F) F (eps p) (gen R)) (symF : Even n → SymPol F R)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (a0 : 0 < a) (af : a ∣ f) (d2 : 2 * n * n.totient * a ∣ f)
    (pw : 4 * n ^ 2 * (p ^ a - 1) ∣ p ^ f - 1) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C')
    (rel : n * n < (Gal (cyc p)).relIndex (Gal F)) :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      DworkCurveStepHyp N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchInput N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c R ψp ψl D₀ e μ ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → n * n < (Gal (cyc p)).relIndex (Gal K')) ∧
      (∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹))) ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Irr (Gal (K' ⊔ cyc N)) (red R) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar nn hu hp hJ pn fL k0 repL₀ ht h1 C' pC
  have cechNerveFace : FiniteDimensional ℚ (cyc N) := AutomorphyLiftingStatement.fd_cyc nn.Npos
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) cechNerveFace
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ cyc N : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchInput hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ a) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) N u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow nn.Npos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  have fc' : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc (Fact.out : p.Prime).pos
  have A1 : XR ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_left.trans le_sup_left).trans le_sup_left
  have A2 : XW ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := (le_sup_right.trans le_sup_left).trans le_sup_left
  have A3 : cyc p ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := le_sup_right.trans le_sup_left
  have A4 : X₁ ⊔ cyc N ≤ XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N) := le_sup_right
  have B1 : X₁ ≤ X' := (le_sup_left.trans le_sup_left).trans leX'
  have B2 : cyc N ≤ X' := le_sup_right.trans leX'
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW ⊔ cyc p ⊔ (X₁ ⊔ cyc N), tw, lC, ?_, sw, fun K' a b => ?_,
    fun K' a b => ⟨hXR _ K' A1 a b, hXW _ K' A2 a b⟩, fun K' a b => ?_⟩
  · exact res_of hRho hPolM sw le FL pf a0 af d2 pw p2 np repF polF symF fix fixL irrL atl
      (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fR fW) fc') (AutomorphyLiftingStatement.fd_sup fX₁ cechNerveFace))
      (sup_gal (sup_gal (sup_gal gR gW) (gal_cyc p)) (sup_gal gX₁ (gal_cyc N))) (lR.trans A1)
  · rw [← rel_up FL dFL cX A3 a b]
    exact rel
  · refine fun V hV => bigF.1 V fun g hg v hv => ?_
    obtain ⟨h₁, hh₁, m₁⟩ := dC g hg.1
    obtain ⟨a₁, a₂⟩ := mem_Gal_sup.1 hh₁
    obtain ⟨h₂, hh₂, c₂, m₂⟩ := step_cyc dL B2 a₁ a₂
    obtain ⟨h₃, hh₃, c₃, m₃⟩ := step_cyc b (le_sup_right.trans A4) hh₂ c₂
    have w : h₃⁻¹ * g ∈ Gal X₁ := by
      have e : h₃⁻¹ * g = (h₃⁻¹ * h₂) * ((h₂⁻¹ * h₁) * (h₁⁻¹ * g)) := by group
      rw [e]
      exact mul_mem (Gal_anti (le_sup_left.trans A4) m₃) (mul_mem (Gal_anti B1 m₂) m₁)
    have hF : h₃ ∈ Gal F := Gal_anti (FL.trans a) hh₃
    have mF : h₃⁻¹ * g ∈ Gal F := mul_mem (inv_mem hF) hg.1
    have e : g = h₃ * (h₃⁻¹ * g) := by group
    have e2 : red R g = red R h₃ := by
      conv_lhs => rw [e]
      rw [hom _ hF _ mF, ker _ mF w, mul_one]
    rw [e2]
    exact hV h₃ (mem_Gal_sup.2 ⟨hh₃, c₃⟩) v hv

end DworkFamily.CyclotomicDegreeBound.AuxiliaryFieldSqDegree

namespace DworkFamily.CyclotomicDegreeBound
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData DworkFamily.CyclotomicDegreeBound.AuxiliaryFieldSqDegree

theorem step0x2 (h0 : Z.ExistsSplitPrime) (hCyc : SplitCyclotomicTower) (hPsi : TwistingCharacterExists) (hPolM : Z.MatrixPolarisationOfTraces) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkBigImageWeight) (hche : DworkFamily.DeterminantClassAllRanks.ModulusChoiceAnyRank) (hRho : ResidualTwistRationalModel) : DworkParameterChoiceSqDegree := by
  intro n p _ F _ _ ιp r μ J Fm C Cl φ₀ n3 p2 npl Cp rep pol sym ae reg cr bigF hrel
  have pp : p.Prime := Fact.out
  have n0 : 0 < n := by omega
  obtain ⟨M', fM, hM⟩ := th2.sm_red_of_isRep rep
  have fF : FiniteDimensional ℚ F := inferInstance
  have fc : FiniteDimensional ℚ (cyc p) := AutomorphyLiftingStatement.fd_cyc pp.pos
  have fS : FiniteDimensional ℚ (F ⊔ M' ⊔ cyc p : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fF fM) fc
  obtain ⟨X₁, fX₁, leX₁, nX₁⟩ := exists_normal (F ⊔ M' ⊔ cyc p : Fld)
  have gX₁ : GalOver ⊥ X₁ := ⟨bot_le, fun g _ h hh => nX₁ g h hh⟩
  have FX : F ≤ X₁ := (le_sup_left.trans le_sup_left).trans leX₁
  have MX : M' ≤ X₁ := (le_sup_right.trans le_sup_left).trans leX₁
  have cX : cyc p ≤ X₁ := le_sup_right.trans leX₁
  obtain ⟨n₀, hn₀⟩ := AutomorphyLiftingStatement.ram_bound fX₁
  obtain ⟨a, a0, trF⟩ := DworkFamily.Q.fina n p F r fF rep
  obtain ⟨N, u, ee, hN, hpr, -, hed, h0a, -, par, hp, sqN, copN, nneg, nmeet, d2, pw⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3 + C) n3 pp p2 (fun d => by have := Nat.le_of_dvd n0 d; omega) a0
  have hB : ∀ t : ℕ, t.Prime → t ∣ N → n₀ + PrimeOrderBound n + n + p + 3 + C < t := big_of hN hpr
  have hm : n ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩⟩
  have ep : (ee n).Prime := (hpr n (Finset.mem_insert_of_mem hm)).1
  have eNd : ee n ∣ N := by
    rw [hN]
    exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm) _
  have nn : IsPrimeDivisorOfSquarefree N (ee n) := ⟨ep, eNd, sqN⟩
  have hu : orderOf (u : ZMod (ee n)) = n := (hed n hm).1
  have eB := hB _ ep eNd
  have cop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd pp).2 hp
  have f0 : 0 < orderOf (p : ZMod N) := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient cop)
    rw [Nat.cast_pow, Nat.cast_one] at h
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one h) (Nat.totient_pos.2 nn.Npos)
  have pf : p ^ orderOf (p : ZMod N) ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  have af : a ∣ orderOf (p : ZMod N) := (dvd_mul_left a (2 * n * n.totient)).trans d2
  have chx : DworkParameterChoices N n u p (orderOf (p : ZMod N)) a := ⟨par, hp, sqN, copN, fun t tp td => by
      have := hB t tp td
      omega, fun d hd h1 => by
      have hm' : d ∈ n.divisors.erase 1 := Finset.mem_erase.2 ⟨by omega, Nat.mem_divisors.2 ⟨hd, by omega⟩⟩
      refine ⟨ee d, (hpr d (Finset.mem_insert_of_mem hm')).1, ?_, hed d hm'⟩
      rw [hN]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hm') _,
    ⟨ee 0, (hpr 0 (Finset.mem_insert_self _ _)).1, by rw [hN]; exact dvd_mul_right _ _, h0a⟩,
    f0, rfl, a0, af, d2, pw, nneg, nmeet⟩
  obtain ⟨X, fix⟩ := FZ.rat_q a0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1) trF
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (N.primeFactors ∪ Bae) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have NT : ∀ {t : ℕ}, t.Prime → t ∣ N → t ∈ T := fun tp td => Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Nat.mem_primeFactors.2 ⟨tp, td, sqN.ne_zero⟩))
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S :=
    fun t P hP tp td tP => Finset.mem_union_left _ (hB₁ P hP fun o => o t (NT tp td) tp tP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, dC, t, ht, h1⟩ := l0_ex hFl hCyc Q hQ FX gX₁ par sqN
    (fun t tp td => hn₀ t tp (by have := hB t tp td; omega)) he hfro
  have h1e : ∀ z : Qb, z ^ ee n = 1 → t z = z ^ u := fun z hz => h1 z (by
    obtain ⟨m, hm'⟩ := eNd
    rw [hm', pow_mul, hz, one_pow])
  have FL₀ : F ≤ Q.k ⊔ K0 N n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, rels, bigs, irrs⟩ := exists_auxiliary_field_sqDegree (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod N)) (Cc := Cl N) h0 hPsi hCh hPolM hQU hFl hBigImageDisjointExtension hBW hRho par nn hu
    hp (by omega) (by omega) fL₀ le_sup_right
    (fun L le fL => DworkFamily.X.RegularWeightBaseExtension.regularDeRhamOverExtension_conj (FL₀.trans le) fL X rep pol ae reg cr) FL₀ dF dC fX₁ gX₁ homR ker cX fix repR
    (ConjugationInvariance.polarised_repConj X pol) (fun ev => symPol_conj X (sym ev)) bigR ht h1e pf a0 af d2 pw p2 npl
    (C + Cl N + p ^ (orderOf (p : ZMod N) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega) hrel
  refine ⟨L, nL, N, orderOf (p : ZMod N), a, u, l, ee n, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, chx, fun t tp td => by have := hB t tp td; omega, res, sw, rels, bigs, irrs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht)))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.CyclotomicDegreeBound

end
end
