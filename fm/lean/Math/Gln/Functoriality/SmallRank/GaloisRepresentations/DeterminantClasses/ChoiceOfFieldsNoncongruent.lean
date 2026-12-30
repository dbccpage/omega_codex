import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ActionOnRootsOfUnity
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields

structure NN (N e e3 : ℕ) : Prop where
  ep : e.Prime
  e3p : e3.Prime
  ne : e ≠ e3
  eq : N = e * e3

namespace NN
variable {N e e3 : ℕ}

lemma pos (h : NN N e e3) : 0 < N := h.eq ▸ Nat.mul_pos h.ep.pos h.e3p.pos
lemma dvd (h : NN N e e3) : e ∣ N := h.eq ▸ Dvd.intro _ rfl
lemma dvd3 (h : NN N e e3) : e3 ∣ N := h.eq ▸ Dvd.intro_left _ rfl
lemma cop (h : NN N e e3) : e.Coprime e3 := (Nat.coprime_primes h.ep h.e3p).2 h.ne
lemma sq (h : NN N e e3) : Squarefree N := by
  rw [h.eq]
  exact (Nat.squarefree_mul h.cop).2 ⟨h.ep.prime.irreducible.squarefree, h.e3p.prime.irreducible.squarefree⟩
lemma mem (h : NN N e e3) {P : Ideal Zb} (hP : P.IsMaximal) (m : (N : Zb) ∈ P) : (e : Zb) ∈ P ∨ (e3 : Zb) ∈ P := by
  rw [h.eq, Nat.cast_mul] at m
  exact hP.isPrime.mem_or_mem m
lemma not_mem (h : NN N e e3) {P : Ideal Zb} (hP : P.IsMaximal) (a : (e : Zb) ∉ P) (b : (e3 : Zb) ∉ P) : (N : Zb) ∉ P :=
  fun m => (h.mem hP m).elim a b
lemma e_of (h : NN N e e3) {P : Ideal Zb} (a : (N : Zb) ∉ P) : (e : Zb) ∉ P := fun m => a (by
  rw [h.eq, Nat.cast_mul]
  exact P.mul_mem_right _ m)
end NN

lemma ord_of_dvd {N n u t : ℕ} (par : Par N n u) (tp : t.Prime) (d : t ∣ N) : orderOf (u : ZMod t) = n := by
  have : Fact t.Prime := ⟨tp⟩
  have np := par.np
  have e1 : ((ZMod.castHom d (ZMod t)) (u : ZMod N)) = (u : ZMod t) := map_natCast _ _
  have h1 : (u : ZMod t) ^ n = 1 := by
    have := congrArg (ZMod.castHom d (ZMod t)) (par.ord ▸ pow_orderOf_eq_one (u : ZMod N))
    rwa [map_pow, e1, map_one] at this
  rcases (Nat.dvd_prime np).1 (orderOf_dvd_of_pow_eq_one h1) with o | o
  · exfalso
    have u1 : (u : ZMod t) = 1 := orderOf_eq_one_iff.1 o
    have := (par.unit 1 one_pos (by have := np.two_le; have := par.n2; omega)).map (ZMod.castHom d (ZMod t))
    rw [map_sub, map_pow, e1, map_one, u1, pow_one, sub_self] at this
    exact not_isUnit_zero this
  · exact o

lemma dvd_sub_one {n u t : ℕ} (tp : t.Prime) (o : orderOf (u : ZMod t) = n) (n0 : 1 < n) : n ∣ t - 1 := by
  have : Fact t.Prime := ⟨tp⟩
  have u0 : (u : ZMod t) ≠ 0 := fun z => by
    rw [z, orderOf_zero] at o
    omega
  exact o ▸ ZMod.orderOf_dvd_card_sub_one u0

lemma dvd_N {N e e3 n : ℕ} (h : NN N e e3) (a : n ∣ e - 1) (b : n ∣ e3 - 1) : n ∣ N - 1 := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨y, hy⟩ := b
  have h1 := h.ep.one_lt
  have h2 := h.e3p.one_lt
  have ee : e = n * x + 1 := by omega
  have ee3 : e3 = n * y + 1 := by omega
  refine ⟨n * x * y + x + y, ?_⟩
  rw [h.eq, ee, ee3]
  have : (n * x + 1) * (n * y + 1) = n * (n * x * y + x + y) + 1 := by ring
  omega

lemma cop_par {N n u : ℕ} (par : Par N n u) : u.Coprime N := by
  have h1 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one (u : ZMod N)
  exact (ZMod.isUnit_iff_coprime u N).1 (IsUnit.of_pow_eq_one h1 par.np.ne_zero)

lemma dec {N e e3 : ℕ} (h : NN N e e3) {z : Qb} (hz : z ^ N = 1) : ∃ x y : Qb, x ^ e = 1 ∧ y ^ e3 = 1 ∧ z = x * y := by
  have z0 : z ≠ 0 := fun e' => by
    rw [e', zero_pow h.pos.ne'] at hz
    exact zero_ne_one hz
  have bez := Nat.gcd_eq_gcd_ab e e3
  rw [h.cop] at bez
  set A := Nat.gcdA e e3
  set B := Nat.gcdB e e3
  have hN : z ^ ((e : ℤ) * e3) = 1 := by
    have : ((e : ℤ) * e3) = ((N : ℕ) : ℤ) := by rw [h.eq]; push_cast; ring
    rw [this, zpow_natCast, hz]
  refine ⟨z ^ ((e3 : ℤ) * B), z ^ ((e : ℤ) * A), ?_, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, show (e3 : ℤ) * B * e = (e : ℤ) * e3 * B by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, show (e : ℤ) * A * e3 = (e : ℤ) * e3 * A by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_add₀ z0, show (e3 : ℤ) * B + e * A = 1 by push_cast at bez; linarith, zpow_one]

lemma exists_inertia_mul_eq_on_rootsOfUnity {N e e3 : ℕ} (h : NN N e e3) {P₁ P₂ : Ideal Zb} (h1 : P₁.IsMaximal) (h2 : P₂.IsMaximal)
    (m1 : (e : Zb) ∈ P₁) (m2 : (e3 : Zb) ∈ P₂) (w : Qb →* Qb)
    (w1 : ∀ ζ, IsPrimitiveRoot ζ e → IsPrimitiveRoot (w ζ) e) (w2 : ∀ ζ, IsPrimitiveRoot ζ e3 → IsPrimitiveRoot (w ζ) e3) :
    ∃ t₁ ∈ Ine P₁, ∃ t₂ ∈ Ine P₂, ∀ z : Qb, z ^ N = 1 → (t₁ * t₂) z = w z := by
  have : Fact e.Prime := ⟨h.ep⟩
  have : Fact e3.Prime := ⟨h.e3p⟩
  have : NeZero e := ⟨h.ep.ne_zero⟩
  have : NeZero e3 := ⟨h.e3p.ne_zero⟩
  obtain ⟨ζ₁, hζ₁⟩ := SolubleExtensionTower.ex_prim h.ep
  obtain ⟨ζ₂, hζ₂⟩ := SolubleExtensionTower.ex_prim h.e3p
  obtain ⟨t₁, ht₁, a₁⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq h1 m1 hζ₁ (w1 _ hζ₁)
  obtain ⟨t₂, ht₂, a₂⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq h2 m2 hζ₂ (w2 _ hζ₂)
  have f1 : t₁ ∈ Gal (cyc e3) := TotallyRealModularity.P.T.unram_cyc' h.e3p.pos h.cop P₁ h1 m1 ht₁
  have f2 : t₂ ∈ Gal (cyc e) := TotallyRealModularity.P.T.unram_cyc' h.ep.pos h.cop.symm P₂ h2 m2 ht₂
  refine ⟨t₁, ht₁, t₂, ht₂, fun z hz => ?_⟩
  obtain ⟨x, y, hx, hy, rfl⟩ := dec h hz
  obtain ⟨i, -, rfl⟩ := hζ₁.eq_pow_of_pow_eq_one hx
  obtain ⟨k, -, rfl⟩ := hζ₂.eq_pow_of_pow_eq_one hy
  have b1 : t₂ ζ₁ = ζ₁ := mem_Gal.1 f2 ζ₁ (IntermediateField.subset_adjoin ℚ _ hζ₁.pow_eq_one)
  have b2 : t₁ (w ζ₂) = w ζ₂ := mem_Gal.1 f1 _ (IntermediateField.subset_adjoin ℚ _ (w2 _ hζ₂).pow_eq_one)
  rw [AlgEquiv.mul_apply, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, b1, a₂, a₁, b2, map_mul, map_pow, map_pow]

theorem l0_ex (hFl : K.Fl) (hCyc : DworkFamily.Q.CyclotomicTowerSquarefree) {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)} (hQ : Q.Spl B₀)
    (hFX : F ≤ X) (gX : GalOver ⊥ X) {N e e3 n u : ℕ} (par : Par N n u) (nn : NN N e e3) (uX : UnramIn e X)
    (uX3 : UnramIn e3 X)
    (he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₀)
    (he3 : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e3 : Zb) ∈ P → (pt F P hP).v ∈ B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) :
    FieldTower₃ Q.k (Q.k ⊔ K0 N n u) ∧ Fd (Q.k ⊔ K0 N n u) ∧ LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u) X ∧
      ∃ t ∈ Gal (Q.k ⊔ K0 N n u : Fld), ∀ z : Qb, z ^ N = 1 → t z = z ^ u := by
  have fk := sq_fd hFl Q
  have tw0 : FieldTower₃ Q.k (Q.k ⊔ K0 N n u) := hCyc Q.k N n u fk par nn.sq fun P hP NP =>
    (nn.mem hP NP).elim (fun m => sq_spl hFl Q hQ hP (he P hP m)) fun m => sq_spl hFl Q hQ hP (he3 P hP m)
  obtain ⟨P₁, hP₁, eP₁⟩ := ex_max nn.ep
  obtain ⟨P₂, hP₂, eP₂⟩ := ex_max nn.e3p
  have iF₁ : Ine P₁ ≤ Gal X := uX P₁ hP₁ eP₁
  have iF₂ : Ine P₂ ≤ Gal X := uX3 P₂ hP₂ eP₂
  have ik₁ : Ine P₁ ≤ Gal Q.k := fun x hx => sq_loc Q hQ hP₁ (he P₁ hP₁ eP₁)
    (hf.mem_local_of_mem_inertia₂ hx (Gal_anti hFX (iF₁ hx)))
  have ik₂ : Ine P₂ ≤ Gal Q.k := fun x hx => sq_loc Q hQ hP₂ (he3 P₂ hP₂ eP₂)
    (hf.mem_local_of_mem_inertia₂ hx (Gal_anti hFX (iF₂ hx)))
  refine ⟨tw0, fd_top tw0 fk, disj_tr (disj_sq Q hQ h) fun g hg => ?_, ?_⟩
  · obtain ⟨t₁, h₁, t₂, h₂, a⟩ := exists_inertia_mul_eq_on_rootsOfUnity nn hP₁ hP₂ eP₁ eP₂ (MonoidHomClass.toMonoidHom g)
      (fun ζ hζ => hζ.map_of_injective (f := (g : Qb →+* Qb)) g.injective)
      (fun ζ hζ => hζ.map_of_injective (f := (g : Qb →+* Qb)) g.injective)
    have tk : t₁ * t₂ ∈ Gal Q.k := mul_mem (ik₁ h₁) (ik₂ h₂)
    have tX : t₁ * t₂ ∈ Gal X := mul_mem (iF₁ h₁) (iF₂ h₂)
    refine ⟨(t₁ * t₂)⁻¹ * g, mem_Gal_sup.2 ⟨mul_mem (inv_mem tk) hg, Gal_anti (SolubleExtensionTower.K0_le_cyc N n u) ?_⟩, ?_⟩
    · refine SolubleExtensionTower.mem_Gal_cyc fun z hz => ?_
      have a' : (t₁ * t₂) z = g z := a z hz
      rw [AlgEquiv.mul_apply, ← a']
      exact (t₁ * t₂).symm_apply_apply z
    · have := gX.2 g⁻¹ (Gal_bot _) (t₁ * t₂) tX
      simpa using this
  · have cu := cop_par par
    obtain ⟨t₁, h₁, t₂, h₂, a⟩ := exists_inertia_mul_eq_on_rootsOfUnity nn hP₁ hP₂ eP₁ eP₂ (powMonoidHom u)
      (fun ζ hζ => hζ.pow_of_coprime u (Nat.Coprime.coprime_dvd_right nn.dvd cu))
      (fun ζ hζ => hζ.pow_of_coprime u (Nat.Coprime.coprime_dvd_right nn.dvd3 cu))
    have a' : ∀ z : Qb, z ^ N = 1 → (t₁ * t₂) z = z ^ u := a
    exact ⟨t₁ * t₂, mem_Gal_sup.2 ⟨mul_mem (ik₁ h₁) (ik₂ h₂), M.MonodromyTraceIdentity.tau_K0 par a'⟩, a'⟩

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.PolarisedTypeConjugation

lemma pow_cast {N e : ℕ} [NeZero N] [NeZero e] (d : e ∣ N) {M : Type} [Monoid M] {x : M} (h : x ^ e = 1) (a : ZMod N) :
    x ^ a.val = x ^ (ZMod.castHom d (ZMod e) a).val := by
  have : (ZMod.castHom d (ZMod e) a) = ((a.val : ℕ) : ZMod e) := by
    rw [← map_natCast (ZMod.castHom d (ZMod e)), ZMod.natCast_zmod_val]
  rw [this, ZMod.val_natCast, ← pow_eq_pow_mod _ h]

theorem galoisType_fermatFibre_of_prime_dvd {N n u l e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {P : Ideal Zb} {L : Fld}
    (he : e.Prime) (heN : e ∣ N) (N0 : 0 < N) (hp' : Par e n u) (F : Fam N n u l j J) (ι : Ql l ≃+* ℂ)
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
  obtain ⟨τ, hτ⟩ := q_perm hp' ord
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

theorem fermatFibre_conj_diagonal_cyclotomic {N u l n e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {k : Fld} {c : Qb}
    {P : Ideal Zb} (par : Par N n u) (he : e.Prime) (heN : e ∣ N) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k)
    (ck : c ∈ k) (c0 : c ≠ 0) [P.IsPrime] (eP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ)
    (od : orderOf (GaloisComparison.qq k P : ZMod e) = n) :
    ∃ W : Rep n (Ol l), Iso (Gal k) W (F.R c 0) ∧ ∀ g ∈ Gal k ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  have N0 : 0 < N := by have := par.three; omega
  obtain ⟨θ, b, e', -, -, -, -, ind⟩ := F.fer k c fk k0 ck c0
  obtain ⟨σ, hσ⟩ := GaussPeriodGaloisAction.exists_sig par he heN k0 eP hφ od
  obtain ⟨W, I, iso⟩ := ind σ hσ
  exact ⟨W, iso, fun g hg a b' h => FrobeniusMonomialShape.diag_cyc Gal_sup_le_right
    (fun i j m => GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) m) I hg.1 hg.2 a b' h⟩

theorem seed_ex (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {N e e3 n u : ℕ} (par' : Par e n u) (nn : NN N e e3)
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
  obtain ⟨P₁, m₁, o₁', e₁, s₁, o₁⟩ := seed_place hCh fL par' ep ht h1 {e3}
  have := m₁
  have f₁ : (e3 : Zb) ∉ P₁ := o₁' e3 (by simp) nn.e3p
  obtain ⟨t₁, tp₁, tP₁⟩ := exists_prime_under P₁
  obtain ⟨P₂, m₂, oB, e₂, s₂, o₂⟩ := seed_place hCh fL par' ep ht h1 {t₁, e3}
  have := m₂
  have f₂ : (e3 : Zb) ∉ P₂ := oB e3 (by simp) nn.e3p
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
  have hD3 : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (e3 : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact fun z => f₁ (nat_mem.1 z)
    · exact fun z => f₂ (nat_mem.1 z)
  refine ⟨P₁, P₂, c, c0, hm, ?_, fun P hP => nn.not_mem (hm P hP) (hDe P hP) (hD3 P hP), ⟨{t₁, t₂}, ?_⟩, ?_,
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

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields
set_option backward.isDefEq.respectTransparency false

structure Pre (N e e3 n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L₀ : Fld) (c : Qb) (c₁ : Zb)
    (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ) : Prop where
  par : Par N n u
  nn : NN N e e3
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

variable {N e e3 n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

theorem exists_tower_primeSwitchHypotheses (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (pre : Pre N e e3 n u p l jp jl ιp ιl Jp Jl Fp Fl L₀ c c₁ ψp ψl D₀ Bc)
    {R : Rep n (Ol p)} (hRU : ∀ L, L₀ ≤ L → Fd L → RestrictedRepProperties p L R) {X' : Fld} (fX : FiniteDimensional ℚ X')
    (gX : GalOver (kp L₀) X') {Cc : ℕ} (hC : Cc < l) :
    ∃ (L : Fld) (_ : NumberField L), FieldTower₃ L₀ L ∧ LinearlyDisjointFromGalois L₀ L X' ∧
      PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e := by
  have fL₀ := pre.fd
  have fd₀ : FiniteDimensional ℚ L₀ := fL₀.1.fd
  have nL₀ : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd₀ }
  have nn := pre.nn
  have ep := nn.ep
  have e3p := nn.e3p
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have cL₀ : c ∈ L₀ := fL₀.1.le pre.const_mem_plusField
  have rF₀ : IsRep (Gal L₀) (Fl.R c 0) := Fl.rep L₀ c 0 fd₀ pre.k0 cL₀ (zero_mem _) pre.c0
    (by rw [zero_pow nn.pos.ne']; exact pre.c0.symm)
  have rW₀ : IsRep (Gal L₀) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF₀ pre.ψrl
  obtain ⟨B₁, hB₁⟩ := pre.ψcmp
  obtain ⟨BD, hBD⟩ := pre.dv0.fin
  set B : Finset ℕ := insert l (insert e (insert p (insert e3 (Bc ∪ B₁ ∪ BD)))) with hB
  have lB : l ∈ B := Finset.mem_insert_self _ _
  have eB : e ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have pB : p ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have e3B : e3 ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have cB : ∀ {x : ℕ}, x ∈ Bc ∪ B₁ ∪ BD → x ∈ B := fun h => Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
  obtain ⟨L, tw, fL, dL, kD, kl, kU⟩ := top_d (l := l) hQU hFl (D := D₀) (B := B) fL₀ fX gX rW₀ rW₀ lB
    (fun P hP => ⟨pre.dv0.max P hP, fun o => hBD P hP fun t ht => o t (cB (Finset.mem_union_right _ ht)),
      pre.dv0.ne P hP⟩) pre.dv0.inv (q := N) nn.pos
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
  obtain ⟨W', iW, dW⟩ := fermatFibre_conj_diagonal_cyclotomic Fl pre.par ep nn.dvd fd k0L cL pre.c0 (nn.e_of (pre.eD P₀ h0)) hφ od
  have unrW : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D₀ → (l : Zb) ∉ P →
      Unram L P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := fun P hP nD nl x hx => by
    by_cases o : Off B P
    · have oc : Off Bc P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
      have o1 : Off B₁ P := fun t ht => o t (cB (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
      have nP : (p : Zb) ∉ P := o p pB pp
      have nE : (N : Zb) ∉ P := nn.not_mem hP (o e eB ep) (o e3 e3B e3p)
      have u1 : c₁ ∉ P := ClearedFamilyPolarisation.not_mem_of_unit (pre.cz ▸ pre.cu P hP oc)
      have e1 : (ψl x)⁻¹ = 1 := one_chr ((hB₁ P hP o1 nP nl).2.1 x ⟨hx.1, Gal_anti le hx.2⟩)
      rw [CharacterTwistImage.tw_one e1]
      exact unr_sc Fl (m := 1) (τ := 0) (τ₁ := 0) (c₁ := c₁) fd k0L cL (zero_mem _) one_pos (by simp [pre.cz]) (by simp) hP
        nl nE u1 (by
          rw [zero_pow nn.pos.ne', zero_sub]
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
      finI := hR.finI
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
      eN := nn.dvd
      dv0 := divisionPlaces_of_extension fL₀ fL le pre.dv0
      two0 := pre.two0
      tyW := fun P hP => CharacterTwistImage.galoisType_twist_of_split_extension le (sD P hP) (ψI P hP) (pre.tyW P hP)
      unrW := unrW }

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.InitialDataTwoPrimeModulus
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ConjugationInvariance DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields
set_option backward.isDefEq.respectTransparency false

theorem pre_ex (h0 : Z.ExistsSplitPrime) (hPsi : DworkFamily.Q.PsiExS) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {N e e3 n u p : ℕ} [Fact p.Prime] {L₀ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {ιp : Ql p ≃+* ℂ} {R : Rep n (Ol p)} (hpar : Par N n u) (nn : NN N e e3) (par' : Par e n u)
    (nd : n ∣ N - 1) (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀) (repL : IsRep (Gal L₀) R)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (C' : ℕ) (pC : p ≤ C') :
    ∃ (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb) (c₁ : Zb) (ψp : G → (Ol p)ˣ)
      (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ), C' < l ∧
      Pre N e e3 n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L₀ c c₁ ψp ψl D₀ Bc ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
        red (TensorProductLifting.tw R ψp) g = 1 ∧ red ((Fm p (jOf ιp φ₀) N u hpar hp).R c 0) g = 1 := by
  have cm := fL.1
  have fd : FiniteDimensional ℚ L₀ := cm.fd
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have ep := nn.ep
  obtain ⟨P₁, P₂, b', b0, hDm, hspl, hDe, ⟨Bd, hBd⟩, hDo, htwo, hs⟩ := seed_ex hCh fL par' nn ht h1
  have bk0 : (b' : kp L₀) ≠ 0 := by exact_mod_cast b0
  have bq0 : ((b' : kp L₀) : Qb) ≠ 0 := fun e => bk0 (Subtype.ext e)
  have bL : ((b' : kp L₀) : Qb) ∈ L₀ := cm.le (b' : kp L₀).2
  obtain ⟨c', hc'⟩ : ∃ c' : 𝓞 (kp L₀), c' = b' ^ e3 := ⟨_, rfl⟩
  have c0 : c' ≠ 0 := hc' ▸ pow_ne_zero _ b0
  have ck0 : (c' : kp L₀) ≠ 0 := by exact_mod_cast c0
  have cq0 : ((c' : kp L₀) : Qb) ≠ 0 := fun e => ck0 (Subtype.ext e)
  have cm' : ((c' : kp L₀) : Qb) ∈ kp L₀ := (c' : kp L₀).2
  have cL : ((c' : kp L₀) : Qb) ∈ L₀ := cm.le cm'
  have cb : ((c' : kp L₀) : Qb) = ((b' : kp L₀) : Qb) ^ e3 := by
    rw [hc']
    push_cast
    rfl
  obtain ⟨Bc, hBc⟩ := PolarisedTypeConjugation.almost_unit c' c0
  obtain ⟨ψ, Bψ, hψ⟩ := hPsi N n u φ₀ J Fm L₀ ((c' : kp L₀) : Qb) (ConjugatePlacesOfPair L₀ P₁ P₂) hpar nn.sq nd fL k0 cm' cq0
    (fun P hP => ⟨hDm P hP, hspl P hP⟩) hDe ⟨Bd, hBd⟩
  obtain ⟨ψrep, ψcd, -, ψcmp, -⟩ := hψ p ιp hp
  have sm := smooth_red_twist fd repL ψrep
  have repF : IsRep (Gal L₀) ((Fm p (jOf ιp φ₀) N u hpar hp).R ((c' : kp L₀) : Qb) 0) :=
    (Fm p (jOf ιp φ₀) N u hpar hp).rep L₀ _ 0 fd k0 cL (zero_mem _) cq0
      (by rw [zero_pow nn.pos.ne']; exact cq0.symm)
  obtain ⟨N₁, fN₁, hN₁⟩ := sm
  obtain ⟨N₂, fN₂, hN₂⟩ := th2.sm_red_of_isRep repF
  have fc : FiniteDimensional ℚ (cyc e ⊔ cyc e3 : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_cyc ep.pos) (AutomorphyLiftingStatement.fd_cyc nn.e3p.pos)
  have fW : FiniteDimensional ℚ (L₀ ⊔ N₁ ⊔ N₂ ⊔ (cyc e ⊔ cyc e3) : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fd fN₁) fN₂) fc
  obtain ⟨X₂, fX₂, leX₂, nX₂⟩ := exists_normal (L₀ ⊔ N₁ ⊔ N₂ ⊔ (cyc e ⊔ cyc e3) : Fld)
  have l1' : L₀ ≤ X₂ := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l2' : N₁ ≤ X₂ := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans leX₂
  have l3' : N₂ ≤ X₂ := (le_sup_right.trans le_sup_left).trans leX₂
  have l4' : cyc e ≤ X₂ := (le_sup_left.trans le_sup_right).trans leX₂
  have l5' : cyc e3 ≤ X₂ := (le_sup_right.trans le_sup_right).trans leX₂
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
    have := Nat.le_of_dvd nn.pos d
    omega
  have leN : e ≤ N := Nat.le_of_dvd nn.pos nn.dvd
  have le3 : e3 ≤ N := Nat.le_of_dvd nn.pos nn.dvd3
  have l1 : l ≡ 1 [MOD N] := by
    rw [nn.eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul nn.cop).1
      ⟨split_mod lp ep (by omega) fun P hP lP => (hlX P hP lP).trans (Gal_anti l4'),
        split_mod lp nn.e3p (by omega) fun P hP lP => (hlX P hP lP).trans (Gal_anti l5')⟩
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
        have hγN : γ ^ N = ((c' : kp L₀) : Qb) := by rw [nn.eq, pow_mul, hγ, cb]
        exact galoisType_fermatFibre_of_prime_dvd ep nn.dvd nn.pos par' _ ιl fd k0 (hDm P hP) (dl P hP) (hDe P hP) (by omega) hJ cL cq0 bL bq0 hγN hγ
          (coprime_residueCard ep (nn.e_of (hDe P hP))) (hDo P hP) (hs P hP γ hγ)
      ψD := fun P hP => lunr P hP (dl P hP)
      od := hDo, eD := hDe, el := by omega }


variable {N e e3 n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

theorem res_of (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) {Cc f : ℕ} [NumberField L] {R : Rep n (Ol p)}
    (sq : Squarefree N) (sw : PrimeSwitchHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl Cc L c R ψp ψl D₀ e) (le : L₀ ≤ L)
    (pf : p ^ f ≡ 1 [MOD N]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p) (ne1 : n + 1 ≤ N)
    (fix : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val)
    (irr : Irr (Gal L) (red R))
    (atl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Dec P ⊓ Gal L₀,
      red (TensorProductLifting.tw R ψp) g = 1 ∧ red (Fp.R c 0) g = 1)
    {Y : Fld} (fY : FiniteDimensional ℚ Y) (gY : GalOver ⊥ Y) (lY : L ≤ Y) :
    ResHg N n u p f l Fp Fl L c (red (TensorProductLifting.tw R ψp)) Y := by
  have fL := sw.fd
  have fd : FiniteDimensional ℚ L := fL.1.fd
  have ψhom := hf.c1_hom sw.ψrp
  have hom : IsHom (Gal L) (red (TensorProductLifting.tw R ψp)) := hom_tw sw.rep.1 ψhom
  have irrρ : Irr (Gal L) (red (TensorProductLifting.tw R ψp)) := irr_tw _ irr
  have n1 : 1 ≤ n := sw.par.np.pos
  have rho : ResidualRepHypothesesFq N n p (p ^ f) L (red (TensorProductLifting.tw R ψp)) := ⟨hom, smooth_red_twist fd sw.rep sw.ψrp,
    ⟨red R, fun g => M.TwistedCountIntegrality.rU p (ψp g), QuadraticStepLemmas.hom_red sw.rep, fix, fun g hg => by
      rw [red_tw_val]
      rfl⟩, irrρ,
    hPolM p n N L _ fL hom irrρ (pol_tr ne1 n1 ψhom sw.pol sw.psiConjugateDual)⟩
  exact { par := sw.par, pl := sw.pl, pN := sw.pN, lN := sw.lN, pf := pf, l1 := sw.l1N, pfn := pfn, p2 := p2
          np := np, fd := fL, k0 := sw.k0, om := hOm L N n u fL sw.par sq sw.k0, const_mem_plusField := sw.const_mem_plusField, c0 := sw.c0
          rho := rho
          atl := fun P hP lP => ⟨sw.cl P hP lP, fun x hx => sw.lsplit P hP lP hx.1, fun g hg => by
            have m : g ∈ Dec P ⊓ Gal L₀ := ⟨hg.1, Gal_anti le hg.2⟩
            exact ⟨⟨1, by rw [(atl P hP lP g m).1]; simp⟩, ⟨1, by rw [(atl P hP lP g m).2]; simp⟩⟩⟩
          fY := fY, gY := gY, lY := lY }

theorem after_L0 (h0 : Z.ExistsSplitPrime) (hPsi : DworkFamily.Q.PsiExS) (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hPolM : Z.MatrixPolarisationOfTraces) (hQU : T.GrothendieckQuasiUnipotence)
    (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) {f : ℕ} {F X₁ : Fld}
    {φ₀ : Qb →+* ℂ} {J : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l), Jac l j}
    {Fm : ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (N u : ℕ), Par N n u → ¬ l ∣ N → Fam N n u l j (J l j)}
    {R : Rep n (Ol p)} (hpar : Par N n u) (nn : NN N e e3) (par' : Par e n u) (nd : n ∣ N - 1)
    (hp : ¬ p ∣ N) (hJ : PrimeOrderBound n < e) (ne1 : n + 1 ≤ N)
    (pn : p ≠ n) (fL : Fd L₀) (k0 : K0 N n u ≤ L₀)
    (hRU : ∀ L, L₀ ≤ L → Fd L → RestrictedRepProperties p L R)
    (FL₀ : F ≤ L₀) (dF : LinearlyDisjointFromGalois F L₀ X₁) (fX₁ : FiniteDimensional ℚ X₁)
    (hom : IsHom (Gal F) (red R)) (ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red R g = 1) (cX : cyc p ≤ X₁)
    (fix : ∀ g ∈ Gal F, C.Fix (p ^ f) (red R g).val)
    (bigF : Big F (red R))
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u)
    (pf : p ^ f ≡ 1 [MOD N]) (pfn : ¬ p ^ f ≡ 1 [MOD n]) (p2 : p ≠ 2) (np : n < p)
    {Cc : ℕ} (C' : ℕ) (pC : p ≤ C') (CC : Cc ≤ C') (nC : 2 * n + 1 ≤ C') :
    ∃ (L : Fld) (_ : NumberField L) (l : ℕ) (_ : Fact l.Prime) (ιl : Ql l ≃+* ℂ) (hl : ¬ l ∣ N) (c : Qb)
      (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Y : Fld), FieldTower₃ L₀ L ∧ C' < l ∧
      ResHg N n u p f l (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) L c
        (red (TensorProductLifting.tw R ψp)) Y ∧
      PrimeSwitchHypotheses N n u p l (jOf ιp φ₀) (jOf ιl φ₀) ιp ιl (J p (jOf ιp φ₀)) (J l (jOf ιl φ₀))
        (Fm p (jOf ιp φ₀) N u hpar hp) (Fm l (jOf ιl φ₀) N u hpar hl) Cc L c R ψp ψl D₀ e ∧
      ∀ K', L ≤ K' → LinearlyDisjointFromGalois L K' Y → Big K' (red R) ∧
        Big K' (red (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹)) := by
  have cm := fL.1
  have fd₀ : FiniteDimensional ℚ L₀ := cm.fd
  have repL₀ := (hRU L₀ le_rfl fL).rep
  obtain ⟨l, fl, ιl, hl, c, c₁, ψp, ψl, D₀, Bc, lC, pre, atl⟩ := pre_ex (J := J) (Fm := Fm) (ιp := ιp) (φ₀ := φ₀)
    h0 hPsi hCh hpar nn par' nd hp hJ pn fL k0 repL₀ ht h1 C' pC
  have fS : FiniteDimensional ℚ (X₁ ⊔ L₀ ⊔ (⊥ : Fld) : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX₁ fd₀) inferInstance
  obtain ⟨X', fX', leX', nX'⟩ := exists_normal (X₁ ⊔ L₀ ⊔ (⊥ : Fld) : Fld)
  have gX' : GalOver (kp L₀) X' := ⟨cm.le.trans ((le_sup_right.trans le_sup_left).trans leX'),
    fun g _ h hh => nX' g h hh⟩
  obtain ⟨L, nL, tw, dL, sw⟩ := exists_tower_primeSwitchHypotheses hQU hFl pre hRU fX' gX' (lt_of_le_of_lt CC lC)
  have le : L₀ ≤ L := mh1.le_of_fieldTower₃ tw
  have fLL := sw.fd
  have fd : FiniteDimensional ℚ L := fLL.1.fd
  have FL : F ≤ L := FL₀.trans le
  have dFL : LinearlyDisjointFromGalois F L X₁ := disj_tr dF fun g hg => by
    obtain ⟨h, hh, m⟩ := dL g hg
    exact ⟨h, hh, Gal_anti (le_sup_left.trans (le_sup_left.trans leX')) m⟩
  have bigL := big_L dFL FL hom ker cX bigF
  have irrL : Irr (Gal L) (red R) := irr_mono inf_le_left bigL.1
  have fixL : ∀ g ∈ Gal L, C.Fix (p ^ f) (red R g).val := fun g hg => fix g (Gal_anti FL hg)
  have cL : c ∈ L := fLL.1.le sw.const_mem_plusField
  have rF : IsRep (Gal L) ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) := (Fm l (jOf ιl φ₀) N u hpar hl).rep L c 0 fd sw.k0 cL
    (zero_mem _) sw.c0 (by rw [zero_pow nn.pos.ne']; exact sw.c0.symm)
  have rW : IsRep (Gal L) (TensorProductLifting.tw ((Fm l (jOf ιl φ₀) N u hpar hl).R c 0) fun g => (ψl g)⁻¹) := QuadraticStepLemmas.isRep_tw_inv rF sw.ψrl
  obtain ⟨P₀, hP₀, -⟩ := id sw.two0
  have bigW := hBW N n u l e _ ιl _ (Fm l (jOf ιl φ₀) N u hpar hl) L c (fun g => (ψl g)⁻¹) D₀ sw.par sw.ep sw.eN sw.l1N (by omega) fLL
    sw.k0 sw.const_mem_plusField sw.c0 sw.dv0 ⟨P₀, hP₀⟩ sw.tyW (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 sw.ψrl 0)) sw.lsplit
  obtain ⟨XR, fR, gR, lR, hXR⟩ := hBigImageDisjointExtension p n L R fLL sw.rep bigL
  obtain ⟨XW, fW, gW, lW, hXW⟩ := hBigImageDisjointExtension l n L _ fLL rW bigW
  refine ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, XR ⊔ XW, tw, lC, ?_, sw, fun K' a b =>
    ⟨hXR _ K' le_sup_left a b, hXW _ K' le_sup_right a b⟩⟩
  exact res_of hOm hPolM nn.sq sw le pf pfn p2 np ne1 fixL irrL atl (AutomorphyLiftingStatement.fd_sup fR fW) (sup_gal gR gW) (lR.trans le_sup_left)

end DworkFamily.Q.InitialDataTwoPrimeModulus
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.InitialDataFieldChoice DworkFamily.Q.InitialDataTwoPrimeModulus

lemma InitialDataTwoPrimeModulus.pow_fix {R : Type} [Monoid R] {t : R} {q a f : ℕ} (d : a ∣ f) (h : t ^ q ^ a = t) : t ^ q ^ f = t := by
  obtain ⟨k, rfl⟩ := d
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul', h, ih]

theorem step0c1 (h0 : Z.ExistsSplitPrime) (hOm : DworkFamily.Q.ConjActsByNegSquarefree) (hCyc : DworkFamily.Q.CyclotomicTowerSquarefree) (hPsi : DworkFamily.Q.PsiExS) (hPolM : Z.MatrixPolarisationOfTraces)
    (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) (hQU : T.GrothendieckQuasiUnipotence) (hFl : PolarisedDeformation.K.Fl) (hBigImageDisjointExtension : BigImageDisjointExtension) (hBW : DworkFamily.Q.BigImageInducedPrimeDivisor) (_hIn : DworkFamily.Q.NormMemPowersSquarefree)
    (hche : DworkFamily.Q.ModulusChoiceIncongruent) : InitialDataIncongruent := by
  intro n p _ F _ _ ιp r a J Fm C Cl φ₀ np n2 p2 pnn npl Cp a0 pa trF rep pol ae fin cr bigF
  have pp : p.Prime := Fact.out
  have n0 := np.pos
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
  obtain ⟨e, e3, u, ep, e3p, eB, e3B, ee3, ne', ne3', par, hu, nd, nneg, nmeet, nmeetN, adv, pfn⟩ :=
    hche n p a (n₀ + PrimeOrderBound n + n + p + 3) np n2 pp pnn p2 a0 pa
  have nn : NN (e * e3) e e3 := ⟨ep, e3p, ee3, rfl⟩
  have par' : Par e n u := par_of ep (by omega) np n2 hu
  have ndv : n ∣ e * e3 - 1 := dvd_N nn (dvd_sub_one ep hu np.one_lt)
    (dvd_sub_one e3p (ord_of_dvd par e3p nn.dvd3) np.one_lt)
  have leN : e ≤ e * e3 := Nat.le_of_dvd nn.pos nn.dvd
  have hp : ¬ p ∣ e * e3 := fun d => (pp.dvd_mul.1 d).elim
    (fun d => ne' ((Nat.prime_dvd_prime_iff_eq pp ep).1 d).symm)
    (fun d => ne3' ((Nat.prime_dvd_prime_iff_eq pp e3p).1 d).symm)
  have f0 : 0 < orderOf (p : ZMod (e * e3)) := Nat.pos_of_ne_zero fun z => pfn (by simp [z, Nat.ModEq])
  have pf : p ^ orderOf (p : ZMod (e * e3)) ≡ 1 [MOD e * e3] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
    rw [Nat.cast_pow, pow_orderOf_eq_one, Nat.cast_one])
  obtain ⟨X, fix⟩ := FZ.rat_q f0 (QuadraticStepLemmas.hom_red rep) (irr_mono inf_le_left bigF.1)
    fun g hg => InitialDataTwoPrimeModulus.pow_fix adv (trF g hg)
  have repR : IsRep (Gal F) (cj X r) := ConjugationInvariance.isRep_repConj X rep
  have homR := QuadraticStepLemmas.hom_red repR
  have bigR : Big F (red (cj X r)) := by
    rw [red_conjRep₂]
    exact ChoiceOfFields.big_conj_rep _ bigF
  have ker : ∀ g ∈ Gal F, g ∈ Gal X₁ → red (cj X r) g = 1 := fun g hg m => by
    rw [red_conjRep₂]
    simp [cj, hM g hg (Gal_anti MX m)]
  obtain ⟨Bae, hBae⟩ := id ae
  set T : Finset ℕ := insert p (insert e (insert e3 Bae)) with hT
  have pT : p ∈ T := Finset.mem_insert_self _ _
  have eT : e ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have e3T : e3 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨B₁, hB₁⟩ := exists_finset_places_over_primes (F := F) T
  obtain ⟨S, hS⟩ := ChoiceOfFields.frob_cosets hCh FX fX₁
  refine ⟨B₁ ∪ S, fun Q hQ => ?_⟩
  have he : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e eT ep eP)
  have he3 : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (e3 : Zb) ∈ P → (pt F P hP).v ∈ B₁ ∪ S := fun P hP eP =>
    Finset.mem_union_left _ (hB₁ P hP fun o => o e3 e3T e3p eP)
  have hfro : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₁ ∪ S ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X₁ := fun g hg => by
    obtain ⟨P, hP, φ, a, b, c⟩ := hS g hg
    exact ⟨P, hP, φ, Finset.mem_union_right _ a, b, c⟩
  obtain ⟨tw0, fL₀, dF, t, ht, h1⟩ := InitialDataTwoPrimeModulus.l0_ex hFl hCyc Q hQ FX gX₁ par nn (hn₀ e ep (by omega))
    (hn₀ e3 e3p (by omega)) he he3 hfro
  have h1e : ∀ z : Qb, z ^ e = 1 → t z = z ^ u := fun z hz => h1 z (by rw [pow_mul, hz, one_pow])
  have FL₀ : F ≤ Q.k ⊔ K0 (e * e3) n u := Q.le.trans le_sup_left
  obtain ⟨L, nL, l, fl, ιl, hl, c, ψp, ψl, D₀, Y, tw, lC, res, sw, bigs⟩ := InitialDataTwoPrimeModulus.after_L0 (ιp := ιp) (φ₀ := φ₀) (J := J)
    (Fm := Fm) (f := orderOf (p : ZMod (e * e3))) (Cc := Cl (e * e3)) h0 hPsi hCh hOm hPolM hQU hFl hBigImageDisjointExtension hBW par nn par'
    ndv hp (by omega) (by omega) pnn fL₀ le_sup_right
    (fun L le fL => ChoiceOfFields.restricted_rep_properties_conj (FL₀.trans le) fL X rep pol ae fin cr) FL₀ dF fX₁ homR ker cX fix bigR ht h1e pf pfn p2 npl
    (C + Cl (e * e3) + p ^ (orderOf (p : ZMod (e * e3)) * n ^ 2) + 2 * n + 1 + p) (by omega) (by omega) (by omega)
  refine ⟨L, nL, e, e3, orderOf (p : ZMod (e * e3)), u, l, fl, ιl, par, hp, hl, c, X, ψp, ψl, D₀, Y, tw0.trans tw, by omega,
    by omega, by omega, f0, rfl, ep, e3p, by omega, hu, nd, nneg, nmeet, nmeetN, res, sw, bigs, fun P hP => ?_⟩
  by_cases o : Off T P
  · exact Or.inr ⟨o p pT pp, BrauerDescentCMFields.unram_mono Q.le (hBae P hP fun t ht => o t
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))))⟩
  · exact Or.inl (sq_spl hFl Q hQ hP (Finset.mem_union_left _ (hB₁ P hP o)))

end DworkFamily.Q

end
end
