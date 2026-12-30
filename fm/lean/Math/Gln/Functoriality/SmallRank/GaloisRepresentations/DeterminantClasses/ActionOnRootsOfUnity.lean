import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.NoncongruentCaseStatement
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily
namespace GaussPeriodGaloisAction
variable {n N : ℕ}

lemma orth {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (y : ℕ) :
    ∑ k ∈ Finset.range N, (ζ ^ y) ^ k = if N ∣ y then (N : Qb) else 0 := by
  split_ifs with h
  · have : ζ ^ y = 1 := (hζ.pow_eq_one_iff_dvd y).2 h
    simp [this]
  · have h1 : ζ ^ y ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd y).1 e)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

lemma mem_of_period {u a : ℕ} (hN : 0 < N) (hn : 0 < n) {ζ : Qb} (hζ : IsPrimitiveRoot ζ N)
    (h : ∀ k : ℕ, ∑ j ∈ Finset.range n, (ζ ^ (a * k)) ^ (u ^ j) = ∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j)) :
    ∃ j < n, (a : ZMod N) = (u : ZMod N) ^ j := by
  obtain ⟨c, hc⟩ : ∃ c, N ∣ c + a := by
    refine ⟨(N - 1) * a, ⟨a, ?_⟩⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have key : ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then (N : Qb) else 0) =
      ∑ j ∈ Finset.range n, (if N ∣ c + u ^ j then (N : Qb) else 0) := by
    simp only [← orth hζ]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrArg (fun x => ζ ^ (c * k) * x) (h k)
    simp only [Finset.mul_sum] at this
    convert this using 2 <;> ring
  by_contra hno
  push Not at hno
  have z : ∀ j ∈ Finset.range n, ¬ N ∣ c + u ^ j := fun j hj d => by
    refine hno j (Finset.mem_range.1 hj) ?_
    have e1 : ((c + a : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hc
    have e2 : ((c + u ^ j : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    push_cast at e1 e2
    exact (add_left_cancel (e1.trans e2.symm))
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun j => if N ∣ c + u ^ j then (N : Qb) else 0)
    fun j hj => if_neg (z j hj)] at key
  have pos : ∀ j ∈ Finset.range n, (0 : ℝ) ≤ (if N ∣ c + a * u ^ j then (N : ℝ) else 0) := fun j _ => by
    split_ifs <;> positivity
  have e0 : (0 : ℝ) < ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then (N : ℝ) else 0) := by
    refine Finset.sum_pos' pos ⟨0, Finset.mem_range.2 hn, ?_⟩
    rw [if_pos (by simpa using hc)]
    exact_mod_cast hN
  have e1 : ((∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) : ℕ) : Qb) = 0 := by
    rw [← key]; push_cast; rfl
  have e2 : ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) = 0 := by exact_mod_cast e1
  have e3 : ((∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) : ℕ) : ℝ) = 0 := by rw [e2]; simp
  push_cast at e3
  exact e0.ne' e3

lemma act_K0 {u : ℕ} (hN : 0 < N) (hn : 0 < n) {g : G} (hg : g ∈ Gal (K0 N n u)) :
    ∃ (a j : ℕ), j < n ∧ (a : ZMod N) = (u : ZMod N) ^ j ∧ ∀ z : Qb, z ^ N = 1 → g z = z ^ a := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hw : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hz : ∀ z : Qb, z ^ N = 1 → g z = z ^ a := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨j, hj, e⟩ := mem_of_period (u := u) (a := a) hN hn hζ fun k => by
    have hk : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hm : (∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j)) ∈ K0 N n u :=
      IntermediateField.subset_adjoin ℚ _ ⟨ζ ^ k, hk, rfl⟩
    have := mem_Gal.1 hg _ hm
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, hz _ hk]
    simp only [← pow_mul]
    ring_nf
  exact ⟨a, j, hj, e, hz⟩

lemma pow_act {g : G} {a : ℕ} (h : ∀ z : Qb, z ^ N = 1 → g z = z ^ a) {z : Qb} (hz : z ^ N = 1) (m : ℕ) :
    (g ^ m) z = z ^ a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h z hz, ← pow_mul, pow_succ']

lemma exists_sig {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] {u e : ℕ} (par : Par N n u) (he : e.Prime) (heN : e ∣ N)
    (hK : K0 N n u ≤ K) (heP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob K P φ)
    (hq : orderOf (GaloisComparison.qq K P : ZMod e) = n) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have : Fact e.Prime := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨a, j, hj, ea, hact⟩ := act_K0 (u := u) N0 n0 (Gal_anti hK hφ.1)
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb e
  have hξN : ξ ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, hξ.pow_eq_one, one_pow]
  have h1 : ξ ^ a = ξ ^ GaloisComparison.qq K P := by
    rw [← hact ξ hξN, FrobeniusMonomialShape.frob_root heP hφ hξ.pow_eq_one]
  have h2 : (a : ZMod e) = (GaloisComparison.qq K P : ZMod e) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (hξ.pow_inj (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos)
      (by rw [← pow_eq_pow_mod _ hξ.pow_eq_one, ← pow_eq_pow_mod _ hξ.pow_eq_one, h1]))
  have h3 : (a : ZMod e) = (u : ZMod e) ^ j := by
    have := congrArg (ZMod.castHom heN (ZMod e)) ea
    rwa [map_natCast, map_pow, map_natCast] at this
  have j0 : j ≠ 0 := by
    rintro rfl
    have : (GaloisComparison.qq K P : ZMod e) = 1 := by rw [← h2, h3, pow_zero]
    rw [this, orderOf_one] at hq
    exact par.np.one_lt.ne hq
  have cop : Nat.Coprime n j := (Nat.Prime.coprime_iff_not_dvd par.np).2 fun d => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero j0) d
    omega
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop.symm par.np.one_lt
  have hu : (u : ZMod N) ^ (j * m) = u := by
    rw [← pow_mod_orderOf, par.ord, hm.2, pow_one]
  refine ⟨fun i => φ ^ (m * i.val), fun i => ⟨pow_mem hφ.1 _,
    FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast (b := a ^ (m * i.val)) ?_ fun z hz => pow_act hact hz _⟩⟩
  rw [Nat.cast_pow, ea, ← pow_mul, ← mul_assoc, pow_mul, hu]

lemma sig_inj {u : ℕ} (hN : 0 < N) (hu : orderOf (u : ZMod N) = n) {σ : Fin n → G}
    (hσ : ∀ i : Fin n, ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {i j : Fin n}
    (h : (σ i)⁻¹ * σ j ∈ Gal (cyc N)) : i = j := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := mem_Gal_cyc.1 h ζ hζ.pow_eq_one
  have h2 : σ j ζ = σ i ζ := by
    have := congrArg (σ i) h1
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  rw [hσ j ζ hζ.pow_eq_one, hσ i ζ hζ.pow_eq_one] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ i.val := ZMod.val_injective N h3
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simp [hu])
    (by simp [hu]) h4
  exact (Fin.ext h5).symm

end GaussPeriodGaloisAction
end DworkFamily.Q
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily

theorem bigWe_of : DworkFamily.Q.BigImageInducedPrimeDivisor := by
  intro N n u l e _ jl ιl Jl Fl K _ c χ D par he heN hlN hl fd hK0 hc hc0 dv hD hTy hχ hDec
  obtain ⟨P, hPD⟩ := hD
  obtain ⟨tp, tJ, tl, hP, hlP, ϑ, T, tc, hto, tI⟩ := hTy P hPD
  have n0 : 0 < n := par.np.pos
  have N0 : 0 < N := by have := par.three; omega
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  have := hP
  have heP : (e : Zb) ∉ P := fun h =>
    he.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc (ha.prime_dvd_residue_card fdK hP he h))
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨σ, hσ⟩ := GaussPeriodGaloisAction.exists_sig par he heN hK0 heP hφ hto
  obtain ⟨θ, b, e', -, -, -, -, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) h
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  have hN0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow N0.ne']; exact hc0.symm
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 hN0) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) τ :=
    fun g hg => by
      obtain ⟨τ, h⟩ := FrobeniusMonomialShape.perm_col hcn hinj hI hg
      exact ⟨τ, fun i j hij => by rw [FrobeniusMonomialShape.mono_tw hX χ hg, h i j hij]; simp⟩
  have hun : UnramIn l K := fun Q hQ hlQ => (Ine_le_Dec Q).trans (hDec Q hQ hlQ)
  have lN : Nat.Coprime l N := by
    have h1 : Nat.gcd l N = Nat.gcd 1 N := hlN.gcd_eq
    simpa using h1
  have hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q,
      LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) 1 :=
    fun Q hQ hlQ g hg i j hij => by
      have gK : g ∈ Gal K := hun Q hQ hlQ hg
      have gc : g ∈ Gal (cyc N) := TotallyRealModularity.P.T.unram_cyc' N0 lN Q hQ hlQ hg
      rw [FrobeniusMonomialShape.mono_tw hX χ gK, FrobeniusMonomialShape.diag_cyc hcn hinj hI gK gc i j (by simpa using hij)]
      simp
  have ml : n < l := by omega
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  have irr := ha.residual_irreducible_of_monomial_inertia ha.cycTot fdK hr tp tl.symm (ha.lt_of_primeOrderBound_lt tJ) (by omega) hP hlP T tc hto tI
    hg0 hg0o hφ hun hY hIl
  exact ha.big_of (fun h => by omega) irr (ha.as_of_mono fdK hr ml n0 hY irr)

theorem bigWe (_hAdq : PolarisedDeformation.H.TensorAdequacy) (_inaq : DworkFamily.Q.NormMemPowersSquarefree) : DworkFamily.Q.BigImageInducedPrimeDivisor := bigWe_of

end DworkFamily.Q

end
end
