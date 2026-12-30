import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorAdequate
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace FrobeniusMonomialShape
variable {l n N : ℕ} [Fact l.Prime]

lemma red_tw' (σ : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (red (TensorProductLifting.tw σ θ) g).val = (IsLocalRing.residue (Ol l) (θ g : Ol l)) • (red σ g).val := by
  ext x y
  simp only [red, TensorProductLifting.tw, TensorProductLifting.dg, map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_map_apply]
  rw [Matrix.diagonal_map (map_zero _)]
  simp [Matrix.diagonal_mul, Matrix.smul_apply]

lemma frob_root {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] (hN : (N : Zb) ∉ P) {φ : G}
    (hφ : IsFrob K P φ) {z : Qb} (hz : z ^ N = 1) : φ z = z ^ GaloisComparison.qq K P := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  let y : Zb := ⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (hz ▸ isIntegral_one)⟩
  have hy : y ^ N = 1 := NumberField.RingOfIntegers.ext hz
  have hyP : y ^ GaloisComparison.qq K P ∉ P := fun h => hP.ne_top (by
    rw [Ideal.eq_top_iff_one]
    have h1 : (y ^ GaloisComparison.qq K P) ^ N ∈ P := P.pow_mem_of_mem h _ (Nat.pos_of_ne_zero hN0)
    rwa [← pow_mul, mul_comm, pow_mul, hy, one_pow] at h1)
  have e : φ • y = y ^ GaloisComparison.qq K P := kummer_eq hN hyP
    (by rw [← smul_pow', hy, smul_one, ← pow_mul, mul_comm, pow_mul, hy, one_pow]) (hφ.2 y)
  exact congrArg (fun x : Zb => (x : Qb)) e

lemma frob_pow {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] (hN : (N : Zb) ∉ P) {φ : G}
    (hφ : IsFrob K P φ) {z : Qb} (hz : z ^ N = 1) (m : ℕ) : (φ ^ m) z = z ^ (GaloisComparison.qq K P) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, frob_root hN hφ hz, ← pow_mul, pow_succ']

lemma actsOnRootsOfUnityByPow_of_natCast {g : G} {a : ZMod N} {b : ℕ} (h : (b : ZMod N) = a)
    (hg : ∀ z : Qb, z ^ N = 1 → g z = z ^ b) : ActsOnRootsOfUnityByPow N g a := fun z hz => by
  rw [hg z hz, ← h, ZMod.val_natCast]
  exact pow_eq_pow_mod b hz

lemma exists_sig {K : Fld} {P : Ideal Zb} [hP : P.IsPrime] {u : ℕ} (hNp : N.Prime) (hn : 0 < n)
    (hN : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob K P φ) (hu : orderOf (u : ZMod N) = n)
    (hq : orderOf (GaloisComparison.qq K P : ZMod N) = n) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  haveI : Fact N.Prime := ⟨hNp⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  have hp : IsPrimitiveRoot (GaloisComparison.qq K P : ZMod N) n := hq ▸ IsPrimitiveRoot.orderOf _
  obtain ⟨k, -, hk⟩ := hp.eq_pow_of_pow_eq_one (ξ := (u : ZMod N))
    (by rw [← hu]; exact pow_orderOf_eq_one _)
  refine ⟨fun i => φ ^ (k * i.val), fun i => ⟨pow_mem hφ.1 _,
    actsOnRootsOfUnityByPow_of_natCast (b := (GaloisComparison.qq K P) ^ (k * i.val)) ?_ fun z hz => frob_pow hN hφ hz _⟩⟩
  rw [Nat.cast_pow, pow_mul, hk]

lemma sig_inj {u : ℕ} (hNp : N.Prime) (hu : orderOf (u : ZMod N) = n) {σ : Fin n → G}
    (hσ : ∀ i : Fin n, ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {i j : Fin n}
    (h : (σ i)⁻¹ * σ j ∈ Gal (cyc N)) : i = j := by
  haveI : Fact N.Prime := ⟨hNp⟩
  haveI : NeZero N := ⟨hNp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := mem_Gal_cyc.1 h ζ hζ.pow_eq_one
  have h2 : σ j ζ = σ i ζ := by
    have := congrArg (σ i) h1
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  rw [hσ j ζ hζ.pow_eq_one, hσ i ζ hζ.pow_eq_one] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ i.val := ZMod.val_injective N h3
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simpa [hu] using j.2)
    (by simpa [hu] using i.2) h4
  exact (Fin.ext h5).symm

variable {K M : Fld} {σ : Fin n → G} {θ : G → (Ol l)ˣ} {W0 : Rep n (Ol l)}

lemma perm_col (hcn : Gal M ≤ Gal (cyc N))
    (hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j) (I : TensorProductLifting.IsInd K M σ θ W0) {g : G}
    (hg : g ∈ Gal K) : ∃ τ : Equiv.Perm (Fin n), ∀ i j, i ≠ τ j → (W0 g).val i j = 0 := by
  have col : ∀ j, ∃ i, (σ i)⁻¹ * g * σ j ∈ Gal M := by
    intro j
    by_contra hc
    push Not at hc
    have z : ∀ i, (W0 g).val i j = 0 := fun i => by rw [I g hg i j, if_neg (hc i)]
    have e : ((W0 g)⁻¹ * W0 g).val = 1 := by simp
    have e2 := congrFun (congrFun e j) j
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_zero (fun i _ => by rw [z i, mul_zero])] at e2
    simp at e2
  choose f hf using col
  have up : ∀ i i' j, (σ i)⁻¹ * g * σ j ∈ Gal M → (σ i')⁻¹ * g * σ j ∈ Gal M → i = i' := by
    intro i i' j h h'
    refine hinj i i' (hcn ?_)
    have := mul_mem h (inv_mem h')
    convert this using 1
    group
  have inj : Function.Injective f := by
    intro j j' e
    refine hinj j j' (hcn ?_)
    have h' := hf j'
    rw [← e] at h'
    have := mul_mem (inv_mem (hf j)) h'
    convert this using 1
    group
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj)
  refine ⟨τ, fun i j hij => ?_⟩
  rw [I g hg i j, if_neg]
  exact fun h => hij (up i (f j) j h (hf j))

lemma diag_cyc (hcn : Gal M ≤ Gal (cyc N))
    (hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j) (I : TensorProductLifting.IsInd K M σ θ W0) {g : G}
    (hg : g ∈ Gal K) (hc : g ∈ Gal (cyc N)) (i j : Fin n) (hij : i ≠ j) : (W0 g).val i j = 0 := by
  rw [I g hg i j, if_neg]
  intro h
  refine hij (hinj i j (mem_Gal_cyc.2 fun z hz => ?_))
  have h1 := mem_Gal_cyc.1 (hcn h) z hz
  have hw : (σ j z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have h2 := mem_Gal_cyc.1 hc _ hw
  simpa [AlgEquiv.mul_apply, h2] using h1

lemma mono_tw {H : Subgroup G} {R : Rep n (Ol l)} {X : GL (Fin n) (Ol l)}
    (hX : ∀ h ∈ H, R h = X * W0 h * X⁻¹) (χ : G → (Ol l)ˣ) {g : G} (hg : g ∈ H) (i j : Fin n) :
    ((rd X)⁻¹ * red (TensorProductLifting.tw R χ) g * ((rd X)⁻¹)⁻¹).val i j =
      IsLocalRing.residue (Ol l) (χ g : Ol l) * IsLocalRing.residue (Ol l) ((W0 g).val i j) := by
  have e : red R g = rd X * red W0 g * (rd X)⁻¹ := by
    simp only [red, rd, hX g hg, map_mul, map_inv]
  have e2 : (rd X)⁻¹ * red R g * ((rd X)⁻¹)⁻¹ = red W0 g := by rw [e]; group
  have e3 : ((rd X)⁻¹ * red (TensorProductLifting.tw R χ) g * ((rd X)⁻¹)⁻¹).val =
      IsLocalRing.residue (Ol l) (χ g : Ol l) • (red W0 g).val := by
    rw [← e2, Units.val_mul, Units.val_mul, red_tw', Units.val_mul, Units.val_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e3]
  simp [red, Matrix.GeneralLinearGroup.val_map_apply]

end FrobeniusMonomialShape
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace T

theorem inducedRepIrreducibleAdequate_of_adequacy (hAdq : PolarisedDeformation.H.TensorAdequacy) : DworkFamily.T.InducedRepIrreducibleAdequate := by
  intro N n u l _ jl ιl Jl Fl K _ c χ D par hN hlN hl fd hK0 hc hc0 dv hD hTy hχ hDec
  obtain ⟨P, hPD⟩ := hD
  obtain ⟨tp, tJ, tl, hP, hlP, ϑ, T, tc, hto, tI⟩ := hTy P hPD
  have n0 : 0 < n := par.np.pos
  have hcK : c ∈ K := (show kp K ≤ K from inf_le_left) hc
  have fdK : FiniteDimensional ℚ K := inferInstance
  haveI := hP
  have hNP : (N : Zb) ∉ P := fun h =>
    hN.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc (ha.prime_dvd_residue_card fdK hP hN h))
  obtain ⟨φ, hφ⟩ := exists_frob K P
  obtain ⟨σ, hσ⟩ := FrobeniusMonomialShape.exists_sig hN n0 hNP hφ par.ord hto
  obtain ⟨θ, b, e, -, -, -, -, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have hinj : ∀ i j : Fin n, (σ i)⁻¹ * σ j ∈ Gal (cyc N) → i = j := fun i j h =>
    FrobeniusMonomialShape.sig_inj hN par.ord (fun i => (hσ i).2) h
  have hcn : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_sup_le_right
  have hN0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne_zero]; exact hc0.symm
  have hr : IsRep (Gal K) (TensorProductLifting.tw (Fl.R c 0) χ) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep K c 0 fdK hK0 hcK (zero_mem _) hc0 hN0) (TensorProductLifting.isRep_diagonalCharacters_iff.1 hχ 0)
  have hY : ∀ g ∈ Gal K, ∃ τ, LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) τ :=
    fun g hg => by
      obtain ⟨τ, h⟩ := FrobeniusMonomialShape.perm_col hcn hinj hI hg
      exact ⟨τ, fun i j hij => by rw [FrobeniusMonomialShape.mono_tw hX χ hg, h i j hij]; simp⟩
  have hun : UnramIn l K := fun Q hQ hlQ => (Ine_le_Dec Q).trans (hDec Q hQ hlQ)
  have hIl : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → ∀ g ∈ Ine Q,
      LarsenPink.Mono ((rd X)⁻¹ * red (TensorProductLifting.tw (Fl.R c 0) χ) g * ((rd X)⁻¹)⁻¹) 1 :=
    fun Q hQ hlQ g hg i j hij => by
      have gK : g ∈ Gal K := hun Q hQ hlQ hg
      have gc : g ∈ Gal (cyc N) := unram_cyc Fact.out hN tl.symm Q hQ hlQ hg
      rw [FrobeniusMonomialShape.mono_tw hX χ gK, FrobeniusMonomialShape.diag_cyc hcn hinj hI gK gc i j (by simpa using hij)]
      simp
  have ml : n < l := by omega
  obtain ⟨g0, hg0, hg0o⟩ := T.2.2.2
  have irr := ha.residual_irreducible_of_monomial_inertia ha.cycTot fdK hr tp tl.symm (ha.lt_of_primeOrderBound_lt tJ) (by omega) hP hlP T tc hto tI
    hg0 hg0o hφ hun hY hIl
  exact ha.big_of (fun h => by omega) irr (ha.as_of_mono fdK hr ml n0 hY irr)

end T
end DworkFamily

end
end
