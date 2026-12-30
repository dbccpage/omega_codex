import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.PowerSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicSubgroups
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SymmetrisedLatticeAction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ChoiceOfFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.FibreRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.QuadraticStep
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma k0_le (N n u : ℕ) : K0 N n u ≤ cyc N := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ⟨z, hz, rfl⟩
  refine sum_mem fun i _ => IntermediateField.subset_adjoin _ _ ?_
  show (z ^ u ^ i) ^ N = 1
  rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

lemma fd_K0 (par : Par N n u) : FiniteDimensional ℚ (K0 N n u) := by
  have hN : 0 < N := by have := par.three; omega
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (k0_le N n u)).toLinearMap
    (IntermediateField.inclusion (k0_le N n u)).injective

lemma sig (par : Par N n u) : ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have hN : 1 < N := by have := par.three; omega
  obtain ⟨s, hs⟩ := DworkFamily.M.MonodromyDecompositionGroup.exists_gal_actsOnRootsOfUnityByPow par
  have ia : MemPowersMod N n u (u : ZMod N) := ⟨1, par.np.one_lt, (pow_one _).symm⟩
  have hK : s ∈ Gal (K0 N n u) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    exact DworkFamily.G.DworkGenericSpecialisation.mem_gal_of_actsOnRootsOfUnityByPow par ia hs
  exact ⟨fun i => s ^ i.val, fun i => ⟨pow_mem hK _, DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN hs _⟩⟩

lemma conj_cyc {s h : G} (hh : h ∈ Gal (cyc N)) : s⁻¹ * h * s ∈ Gal (cyc N) := by
  refine DworkFamily.F.Fr.gal_cyc_of fun z hz => ?_
  have h1 : (s z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have h2 := DworkFamily.F.Fr.gal_cyc_root hh h1
  show s⁻¹ (h (s z)) = z
  rw [h2]
  exact s.symm_apply_apply z

lemma ne_cyc (par : Par N n u) {σ : Fin n → G} (hσ : ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
    {h : G} (hh : h ∈ Gal (cyc N)) {a b : Fin n} (hab : a ≠ b) : (σ a)⁻¹ * h * σ b ∉ Gal (cyc N) := fun hx => by
  have hN : 1 < N := by have := par.three; omega
  have o1 : ActsOnRootsOfUnityByPow N (h * σ b) ((u : ZMod N) ^ b.val) := fun z hz => by
    have h1 : (σ b z) ^ N = 1 := by rw [← map_pow, hz, map_one]
    show h (σ b z) = _
    rw [DworkFamily.F.Fr.gal_cyc_root hh h1]
    exact (hσ b).2 z hz
  have o2 : ActsOnRootsOfUnityByPow N (σ a * ((σ a)⁻¹ * h * σ b)) ((u : ZMod N) ^ a.val) := fun z hz => by
    show σ a (((σ a)⁻¹ * h * σ b) z) = _
    rw [DworkFamily.F.Fr.gal_cyc_root hx hz]
    exact (hσ a).2 z hz
  have e : σ a * ((σ a)⁻¹ * h * σ b) = h * σ b := by group
  rw [e] at o2
  have := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_unique_of_one_lt hN o1 o2
  have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
  have hb : b.val < orderOf (u : ZMod N) := by rw [par.ord]; exact b.2
  exact hab (Fin.ext (pow_injOn_Iio_orderOf ha hb this.symm))

theorem det_cyc (F : Fam N n u p j J) (par : Par N n u) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∃ b : ZMod N, MemPowersMod N n u (-b) ∧ ∀ h ∈ Gal (cyc N), (((F.R 1 0 h).val.det : Ol p) : Ql p) =
      ∏ i, ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ * h * σ i) : Ol p) : Ql p) := by
  have hM : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (k0_le N n u)
  obtain ⟨θ, b, e, hb, -, -, hval, hind⟩ := F.fer (K0 N n u) 1 (fd_K0 par) le_rfl (one_mem _) one_ne_zero
  refine ⟨b, hb, fun h hh => ?_⟩
  obtain ⟨W, hW, X, hX⟩ := hind σ hσ
  rw [hM] at hval hW
  have hhK : h ∈ Gal (K0 N n u) := Gal_anti (k0_le N n u) hh
  have hd : (W h).val = Matrix.diagonal fun i => ((θ ((σ i)⁻¹ * h * σ i) : (Ol p)ˣ) : Ol p) := by
    ext a b'
    rw [hW h hhK a b', Matrix.diagonal_apply]
    by_cases e1 : a = b'
    · subst e1
      simp [conj_cyc hh]
    · simp [e1, ne_cyc par hσ hh e1]
  have hdet : (F.R 1 0 h).val.det = (W h).val.det := by
    rw [hX h hhK, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  rw [hdet, hd, Matrix.det_diagonal]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hval 1 (one_pow _) _ (conj_cyc (s := σ i) hh)
  simpa using this

theorem det_c (F : Fam N n u p j J) (par : Par N n u) {L : Fld} {c : Qb} (fL : FiniteDimensional ℚ L)
    (hK : K0 N n u ≤ L) (hc : c ∈ L) (hc0 : c ≠ 0) {g : G} (hg : g ∈ Gal L) :
    (F.R c 0 g).val.det = (F.R 1 0 g).val.det := by
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  obtain ⟨X, hX⟩ := F.v0c L c γ fL hK hc hγ hc0
  have hgK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  have gc : g c = c := mem_Gal.1 hg c hc
  have hγ0 : γ ≠ 0 := fun h => hc0 (by rw [← hγ, h, zero_pow hN.ne'])
  set z := γ / g γ with hz
  have zN : z ^ N = 1 := by
    rw [hz, div_pow, ← map_pow, hγ, gc, div_self hc0]
  have one : (1 : G) ∈ Gal (K0 N n u) := one_mem _
  have e1 : F.V0 g z = F.V0 1 z * F.R 1 0 g := by
    have := F.v0mul 1 g z 1 one hgK zN (one_pow _)
    rw [one_mul, map_one, mul_one] at this
    rw [this, F.v0R g hgK]
  obtain ⟨e, -, he⟩ := F.v0z
  have d1 : (F.V0 1 z).val.det = 1 := by
    apply Subtype.val_injective
    have h1 : ((gn (F.V0 1 z)).val).det = (((F.V0 1 z).val.det : Ol p) : Ql p) := by
      have := RingHom.map_det (algebraMap (Ol p) (Ql p)) (F.V0 1 z).val
      exact this.symm
    have h2 := he z zN
    rw [← h1.trans rfl, h2, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i : Fin n, e * (u : ZMod N) ^ i.val = 0 := by
      rw [← Finset.mul_sum, sum_t par (fun i : Fin n => (u : ZMod N) ^ i.val)
        (fun i => ⟨i.val, i.2, rfl⟩) (fun a b h => by
          have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
          have hb : b.val < orderOf (u : ZMod N) := by rw [par.ord]; exact b.2
          exact Fin.ext (pow_injOn_Iio_orderOf ha hb h)), mul_zero]
    haveI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨d, hd⟩ := val_sum Finset.univ _ hs
    rw [hd, pow_mul, ← map_pow, zN, map_one, one_pow]
    rfl
  have hx : F.R c 0 g = X * F.V0 g z * X⁻¹ := hX g hg
  rw [hx, e1, Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, d1, one_mul,
    mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]

lemma det_tr {m : ℕ} (A B : Matrix (Fin m) (Fin m) (Ql p)) (h : ∀ k, 0 < k → (A ^ k).trace = (B ^ k).trace) :
    A.det = B.det := by
  obtain ⟨ι⟩ : Nonempty (Ql p ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota p
  apply ι.injective
  have tr : ∀ (C : Matrix (Fin m) (Fin m) (Ql p)) k, (((ι : Ql p →+* ℂ).mapMatrix C) ^ k).trace = ι (C ^ k).trace := fun C k => by
    rw [← map_pow]
    simp [Matrix.trace, map_sum]
  have := DworkFamily.CyclotomicEmbeddingExponent.det_of_tr ((ι : Ql p →+* ℂ).mapMatrix A) ((ι : Ql p →+* ℂ).mapMatrix B) fun k hk => by
    rw [tr, tr, h k hk]
  have e : ∀ C : Matrix (Fin m) (Fin m) (Ql p), ((ι : Ql p →+* ℂ).mapMatrix C).det = ι C.det := fun C =>
    (RingHom.map_det (ι : Ql p →+* ℂ) C).symm
  rwa [e, e] at this

end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily DworkFamily.G.TeichmullerCharacterLift

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma map_integral_mem_padicIntegers (j : Qb →+* Ql p) (z : Zb) : j (algebraMap Zb Qb z) ∈ Ol p := by
  have h1 : IsIntegral ℤ (algebraMap Zb Qb z) := z.2
  have h2 : IsIntegral ℤ (j (algebraMap Zb Qb z)) := h1.map j.toIntAlgHom
  have h3 : IsIntegral (Ol p) (j (algebraMap Zb Qb z)) := h2.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hy]
  exact y.2

def integralClosureToPadicIntegers (j : Qb →+* Ql p) : Zb →+* Ol p where
  toFun z := ⟨j (algebraMap Zb Qb z), map_integral_mem_padicIntegers j z⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

lemma coe_jz_eq_algebraMap (j : Qb →+* Ql p) (z : Zb) : ((integralClosureToPadicIntegers j z : Ol p) : Ql p) = j (algebraMap Zb Qb z) := rfl

instance char_k : CharP (kl p) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    have := DworkFamily.G.DworkRationalTraces.res_l p
    simpa using this)

lemma cop_ne {R : Type} [Field R] {a b : ℕ} (h : a.Coprime b) (ha : (a : R) = 0) : (b : R) ≠ 0 := fun hb => by
  obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have := congrArg (Int.cast : ℤ → R) e
  push_cast at this
  rw [ha, hb] at this
  simp at this

lemma red_det {m : ℕ} (r : Rep m (Ol p)) (g : G) :
    (red r g).val.det = IsLocalRing.residue (Ol p) (r g).val.det :=
  (RingHom.map_det (IsLocalRing.residue (Ol p)) (r g).val).symm

lemma fin_bij (par : Par N n u) [NeZero N] : Function.Bijective (fun k : Fin N => ((k.val : ℕ) : ZMod N)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this

lemma sum_label_eq_zero₅ (par : Par N n u) [NeZero N] : ∑ x : ZMod N, lab N n u x = 0 := by
  have h0 : (0 : ZMod N) ∉ PowersModFinset N n u := fun h => not_memPowersMod_zero par (mem_As.1 h)
  have pt : ∀ x : ZMod N, lab N n u x + (if x ∈ insert (0 : ZMod N) (PowersModFinset N n u) then x else 0) = x := fun x => by
    by_cases hx : x ∈ insert (0 : ZMod N) (PowersModFinset N n u)
    · have : x = 0 ∨ MemPowersMod N n u x := by simpa [mem_As] using hx
      simp [hx, lab, this]
    · have : ¬ (x = 0 ∨ MemPowersMod N n u x) := by simpa [mem_As] using hx
      simp [hx, lab, this]
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod N)) = Finset.univ) fun x _ => pt x
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_insert h0, sum_As par, sum_zmod par] at e
  simpa using e

lemma a_ne (par : Par N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (x : ZMod N) : lab N n u x + b ≠ 0 := fun h => by
  have h1 : lab N n u x = -b := eq_neg_of_add_eq_zero_left h
  by_cases hx : x = 0 ∨ MemPowersMod N n u x
  · rw [lab, if_pos hx] at h1
    exact not_memPowersMod_zero par (h1 ▸ hb)
  · rw [lab, if_neg hx] at h1
    exact hx (Or.inr (h1 ▸ hb))

lemma a_sum (par : Par N n u) [NeZero N] (b : ZMod N) :
    ∑ k : Fin N, (lab N n u ((k.val : ℕ) : ZMod N) + b) = 0 := by
  rw [(fin_bij par).sum_comp (fun x => lab N n u x + b), Finset.sum_add_distrib, sum_label_eq_zero₅ par]
  simp

theorem cl_phi (F : Fam N n u p j J) (par : Par N n u) (hpN : ¬ p ∣ N) {f : ℕ} (hf : 0 < f) (hq : p ^ f ≡ 1 [MOD N])
    {P : Ideal Zb} [hP : P.IsMaximal] (hpP : (p : Zb) ∉ P) (hNP : (N : Zb) ∉ P) {φ : G} (hφ : IsFrob (cyc N) P φ) :
    ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) φ⁻¹).val.det := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  haveI : NumberField (cyc N) := { to_finiteDimensional := fC }
  obtain ⟨σ, hσ⟩ := sig par
  obtain ⟨b, hb, hdet⟩ := det_cyc F par hσ
  obtain ⟨p', r, hp', hp'P, hr, hQ⟩ := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_eq_prime_pow (cyc N) P
  have hmod := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_cyclotomic_modEq_one hNP hφ
  set Q := GaloisComparison.qq (cyc N) P with hQd
  obtain ⟨E, iE, fE, θ, ψ, hc, hψ, hθN, hθ, hgs⟩ := fermatTwistedCount_eq_prod_Gs N N P Q p' r hN0 hN0 hNP hp' hp'P hr hQ hmod
  have hpp : p ≠ p' := fun h => hpP (h ▸ hp'P)
  have hcop : (p ^ f).Coprime Q := by
    rw [hQ]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Fact.out : p.Prime) hp').2 hpp)
  have ht : ((p ^ f : ℕ) : E) ≠ 0 := fun h0 =>
    cop_ne hcop h0 (by rw [← hc]; exact Nat.cast_card_eq_zero E)
  have hρ : (Fintype.card E : kl p) ≠ 0 := by
    rw [hc]
    exact cop_ne hcop (by
      rw [Nat.cast_pow, CharP.cast_eq_zero (kl p) p, zero_pow hf.ne'])
  choose t hta ht1 using fun i : Fin n => exists_memPowersMod_mul_eq_one₂ par (a := (u : ZMod N) ^ i.val) ⟨i.val, i.2, rfl⟩
  have hinj : Function.Injective t := fun a c h => by
    have e : (u : ZMod N) ^ a.val = (u : ZMod N) ^ c.val := by
      calc _ = (t c * (u : ZMod N) ^ c.val) * (u : ZMod N) ^ a.val := by rw [ht1, one_mul]
        _ = (t a * (u : ZMod N) ^ a.val) * (u : ZMod N) ^ c.val := by rw [h]; ring
        _ = _ := by rw [ht1, one_mul]
    have ha : a.val < orderOf (u : ZMod N) := by rw [par.ord]; exact a.2
    have hc' : c.val < orderOf (u : ZMod N) := by rw [par.ord]; exact c.2
    exact Fin.ext (pow_injOn_Iio_orderOf ha hc' e)
  set ρ : Zb →+* kl p := (IsLocalRing.residue (Ol p)).comp (integralClosureToPadicIntegers j) with hρd
  obtain ⟨Num, Den, d0, dq, nq, key⟩ := core (p := p) θ ψ par hψ hθN hθ ρ f hq ht hρ hb t hta hinj
  have one : ∀ i : Fin n, ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ * φ⁻¹ * σ i) : Ol p) : Ql p) =
      j ((-1 : Qb) ^ N * ((Fintype.card E : Qb)⁻¹ *
        ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) := fun i => by
    have hmx := max_smul (P := P) (σ i)⁻¹
    have tr : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr (σ i)⁻¹ (cyc N) (cyc N) := fun g => ⟨fun h => by simpa using conj_cyc (s := σ i) h,
      fun h => by simpa [mul_assoc] using conj_cyc (s := (σ i)⁻¹) h⟩
    have fr : IsFrob (cyc N) ((σ i)⁻¹ • P) ((σ i)⁻¹ * φ * σ i) := (tr.frob).2 (by simpa [mul_assoc] using hφ)
    have hom : ActsOnRootsOfUnityByPow N (σ i)⁻¹ (t i) := DworkFamily.G.DworkFibreRepresentation.actsOnRootsOfUnityByPow_inv (hσ i).2 (by rw [mul_comm]; exact ht1 i) hN1
    have qe : GaloisComparison.qq (cyc N) ((σ i)⁻¹ • P) = Q :=
      DworkFamily.InitialDataFieldChoice.residueCard_smul_eq (fun x h => by simpa using conj_cyc (s := σ i) h)
        (fun x h => by simpa using conj_cyc (s := (σ i)⁻¹) h)
    have := J.frob N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) ((σ i)⁻¹ • P) _ hN0 hpN (by omega)
      (fun k => a_ne par hb _) (a_sum par b) hmx (nat_smul _ hpP) (nat_smul _ hNP) fr
    have e : ((σ i)⁻¹ * φ * σ i)⁻¹ = (σ i)⁻¹ * φ⁻¹ * σ i := by group
    rw [e, qe, fermatJacobiTwistedCount_smul _ N N _ hN1 hNP hom, hgs _ (fun k => by
      intro h0
      exact a_ne par hb _ ((isUnit_of_memPowersMod₃ par (hta i)).mul_right_eq_zero.1 h0)) (by
        rw [← Finset.mul_sum, a_sum par b, mul_zero]), ← hc] at this
    rw [this]
    simp only [map_mul, map_pow, map_neg, map_one]
  have hd := hdet φ⁻¹ (inv_mem hφ.1)
  have hE : (((F.R 1 0 φ⁻¹).val.det : Ol p) : Ql p) = j (∏ i, (-1 : Qb) ^ N * ((Fintype.card E : Qb)⁻¹ *
      ∏ x : Fin N, GaussSumOfPower θ ψ (t i * (lab N n u ((x.val : ℕ) : ZMod N) + b)))) := by
    rw [hd, map_prod]
    exact Finset.prod_congr rfl fun i _ => one i
  have hOl : (F.R 1 0 φ⁻¹).val.det * integralClosureToPadicIntegers j Den ^ n = integralClosureToPadicIntegers j Num ^ n := by
    apply Subtype.val_injective
    have := congrArg j key
    rw [map_mul, map_pow, map_pow, ← hE] at this
    simpa [coe_jz_eq_algebraMap] using this
  have hres := congrArg (IsLocalRing.residue (Ol p)) hOl
  rw [map_mul, map_pow, map_pow, ← red_det] at hres
  have hρ' : ∀ z, IsLocalRing.residue (Ol p) (integralClosureToPadicIntegers j z) = ρ z := fun z => rfl
  rw [hρ', hρ'] at hres
  refine ⟨ρ Num / ρ Den, by rw [div_pow, dq, nq], ?_⟩
  rw [div_pow, ← hres, mul_div_assoc, div_self (pow_ne_zero _ d0), mul_one]

theorem cl_cyc (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (F : Fam N n u p j J) (par : Par N n u) (hpN : ¬ p ∣ N) {f : ℕ} (hf : 0 < f)
    (hq : p ^ f ≡ 1 [MOD N]) {h : G} (hh : h ∈ Gal (cyc N)) :
    ∃ y : kl p, y ≠ 0 ∧ y ^ (p ^ f) = y ∧ y ^ n = (red (F.R 1 0) h).val.det := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  have rep : IsRep (Gal (cyc N)) (F.R 1 0) := F.rep (cyc N) 1 0 fC (k0_le N n u) (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN0.ne']; exact zero_ne_one)
  obtain ⟨M0, fM, hM0⟩ := exists_ker fC rep
  obtain ⟨P, hP, hOff, -, -, φ, hφ, hx⟩ := cheb (cyc N) (cyc N ⊔ M0) le_sup_left inferInstance h hh
    (insert p N.primeFactors)
  have hpP : (p : Zb) ∉ P := hOff p (Finset.mem_insert_self _ _) Fact.out
  have hNP : (N : Zb) ∉ P := fun hm => by
    obtain ⟨q', hq', hd, hm'⟩ := DworkFamily.CharacterTwistImage.prime_mem hP N hN0 hm
    exact hOff q' (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hq', hd, hN0.ne'⟩)) hq' hm'
  haveI := hP
  obtain ⟨y, hy1, hy2⟩ := cl_phi F par hpN hf hq hpP hNP hφ
  have hr := DworkFamily.F.QuadraticStepLemmas.hom_red rep
  have e1 : red (F.R 1 0) h = red (F.R 1 0) φ := by
    have a := hM0 _ (Gal_sup_le_right hx)
    have := hr φ hφ.1 _ a.1
    rw [a.2, mul_one, mul_inv_cancel_left] at this
    exact this
  have e2 : (red (F.R 1 0) φ⁻¹).val.det * (red (F.R 1 0) φ).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← hr _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel]
    have : red (F.R 1 0) 1 = 1 := by
      have := hr 1 (one_mem _) 1 (one_mem _)
      simpa using this
    rw [this]
    simp
  have y0 : y ≠ 0 := fun h0 => by
    rw [← hy2, h0, zero_pow par.np.ne_zero, zero_mul] at e2
    exact zero_ne_one e2
  refine ⟨y⁻¹, inv_ne_zero y0, by rw [inv_pow, hy1], ?_⟩
  rw [e1, inv_pow, hy2]
  exact inv_eq_of_mul_eq_one_right e2

end DworkFamily.Q.FermatFibreDeterminant
end
end
section

open scoped Classical Pointwise Matrix commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.Q.FermatFibreDeterminant
open DworkFamily

variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

lemma exists_integral_eps_residue_eq_natCast (g : G) : ∃ (e : Ol p) (c : ℕ), ((e : Ol p) : Ql p) = eps p g ∧ IsLocalRing.residue (Ol p) e = c :=
  ⟨DworkFamily.G.DworkGenericSpecialisation.zO p _, _, rfl, DworkFamily.G.DworkGenericSpecialisation.res_z p _⟩

lemma gen_det {m : ℕ} (r : Rep m (Ol p)) (g : G) : (gen r g).val.det = (((r g).val.det : Ol p) : Ql p) :=
  (RingHom.map_det (algebraMap (Ol p) (Ql p)) (r g).val).symm

lemma eps_pow (g : G) (k : ℕ) : eps p (g ^ k) = eps p g ^ k := by
  induction k with
  | zero => simp [DworkFamily.G.DworkFibrePairingTrace.eps_one]
  | succ k ih => rw [pow_succ, pow_succ, LocalLiftingRing.B.eps_mul, ih]

theorem pol_det {m c : ℕ} {F' L : Fld} {r : Rep m (Ol p)} (polarization_condition : PolarisedDeformation.IsPolarisedOnTraces₂ c F' L (eps p) (gen r)) (hr : IsHom (Gal L) r)
    {s g : G} (hs : s ∈ Gal F') (hs' : s ∉ Gal L) (hg : g ∈ Gal L) (hc : s * g * s⁻¹ ∈ Gal L) :
    eps p g ^ (c * m) * (((r (s * g * s⁻¹)).val.det : Ol p) : Ql p) * (((r g).val.det : Ol p) : Ql p) = 1 := by
  have hgen : IsHom (Gal L) (gen r) := fun a ha b hb => by simp only [gen, hr a ha b hb, map_mul]
  have r1 : gen r 1 = 1 := by
    have h1 := hgen 1 (one_mem _) 1 (one_mem _)
    simpa using h1
  have pw : ∀ {x : G}, x ∈ Gal L → ∀ k, gen r (x ^ k) = gen r x ^ k := fun {x} hx k => by
    induction k with
    | zero => simpa using r1
    | succ k ih => rw [pow_succ, hgen _ (pow_mem hx k) _ hx, ih, pow_succ]
  set A := (gen r (s * g * s⁻¹)).val with hA
  set Bi := (gen r g⁻¹).val with hBi
  have hk : ∀ k, 0 < k → (((eps p g ^ c) • A) ^ k).trace = (Bi ^ k).trace := fun k _ => by
    have := polarization_condition s hs hs' (g ^ k) (pow_mem hg k)
    have e1 : s * g ^ k * s⁻¹ = (s * g * s⁻¹) ^ k := (conj_pow).symm
    have e2 : (g ^ k)⁻¹ = g⁻¹ ^ k := (inv_pow _ _).symm
    rw [e1, e2, pw hc, pw (inv_mem hg), eps_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at this
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← pow_mul, mul_comm c k, pow_mul, ← hA, ← hBi] at *
    rw [← this]
  have hd := det_tr _ _ hk
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at hd
  have hB : Bi.det * (gen r g).val.det = 1 := by
    rw [← Matrix.det_mul, hBi, ← Units.val_mul, ← hgen _ (inv_mem hg) _ hg, inv_mul_cancel, r1]
    simp
  rw [← gen_det, ← gen_det, ← hA, hd, hB]

end DworkFamily.Q.FermatFibreDeterminant

namespace DworkFamily.Q
open DworkFamily DworkFamily.Q.FermatFibreDeterminant

theorem fermat_det_isNthPower (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : DworkFamily.Q.FermatDetIsNthPower := by
  intro N n u p f _ j J F L c par hpN hnN hf hq hnp fL hK hCM hc hc0 hs0 g hg
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have h0N : (0 : Qb) ^ N ≠ 1 := by rw [zero_pow hN0.ne']; exact zero_ne_one
  set r := F.R 1 0 with hrd
  have fK := fd_K0 par
  have repK : IsRep (Gal (K0 N n u)) r := F.rep _ 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero h0N
  have repL : IsRep (Gal L) r := F.rep L 1 0 fL hK (one_mem _) (zero_mem _) one_ne_zero h0N
  have hrK := DworkFamily.F.QuadraticStepLemmas.hom_red repK
  have hD : IsHom (Gal (K0 N n u)) (fun x => (red r x).val.det) := fun a ha b hb => by
    simp only [hrK a ha b hb, Units.val_mul, Matrix.det_mul]
  have D1 : (red r 1).val.det = 1 := by
    have h1 := hrK 1 (one_mem _) 1 (one_mem _)
    have : red r 1 = 1 := by simpa using h1
    rw [this]
    simp
  have gK : g ∈ Gal (K0 N n u) := Gal_anti hK hg
  obtain ⟨s, hcs⟩ := DworkFamily.BrauerDescentCMFields.conj_ex
  have hs : s ∈ Gal (PolarisedDeformation.kp L) := DworkFamily.BrauerDescentCMFields.conj_mem hcs
  have hs' : s ∉ Gal L := hCM.cx s hcs
  have gF : g ∈ Gal (PolarisedDeformation.kp L) := Gal_anti hCM.le hg
  have hsg : s * g ∉ Gal L := fun h => hs' (by simpa using mul_mem h (inv_mem hg))
  have hconj : s * g * s⁻¹ ∈ Gal L :=
    hCM.two _ (mul_mem hs gF) _ (inv_mem hs) hsg (fun h => hs' (by simpa using inv_mem h))
  have cK : s * g * s⁻¹ ∈ Gal (K0 N n u) := Gal_anti hK hconj
  have polarization_condition := F.pol L 1 0 fL hK hCM (one_mem _) (zero_mem _) one_ne_zero h0N hs0
  have pd := pol_det polarization_condition repL.1 hs hs' hg hconj
  obtain ⟨eo, cn, he, hcn⟩ := exists_integral_eps_residue_eq_natCast (p := p) g
  have pO : eo ^ ((N - 2) * n) * (r (s * g * s⁻¹)).val.det * (r g).val.det = 1 := by
    apply Subtype.val_injective
    simpa [he] using pd
  have pk := congrArg (IsLocalRing.residue (Ol p)) pO
  rw [map_mul, map_mul, map_pow, map_one, hcn, ← red_det, ← red_det] at pk
  obtain ⟨a₁, ha₁⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 s
  obtain ⟨a₂, ha₂⟩ := DworkFamily.F.CyclotomicInductionSwitch.ex_om' hN1 g
  have hcomm : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
    have := DworkFamily.F.Fr.comm_cyc ha₁ ha₂
    rwa [commutatorElement_def] at this
  have hpow : g ^ n ∈ Gal (cyc N) := Gal_sup_le_right (DworkFamily.F.RootOfUnityExponent.pow_n par le_rfl gK)
  obtain ⟨y₁, -, q₁, n₁⟩ := cl_cyc cheb F par hpN hf hq hcomm
  obtain ⟨y₂, y₂0, q₂, n₂⟩ := cl_cyc cheb F par hpN hf hq hpow
  set d := (red r g).val.det with hd
  set a' := (red r (s * g * s⁻¹)).val.det with ha'
  have e1 : y₁ ^ n * d = a' := by
    have h1 := hD _ cK _ (inv_mem gK)
    have h2 := hD _ (inv_mem gK) _ gK
    simp only [inv_mul_cancel, D1] at h1 h2
    rw [n₁, h1, mul_assoc, ← h2, mul_one]
  have e2 : y₂ ^ n = d ^ n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
    rw [n₂]
    exact DworkFamily.F.RootOfUnityExponent.hom_pow hD gK k
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := (par.np.odd_of_ne_two par.n2).exists_bit1.imp fun _ h => h
  set v := (cn : kl p) ^ (N - 2) * y₁ with hv
  have e3 : v ^ n * d ^ 2 = 1 := by
    rw [hv, mul_pow, ← pow_mul, sq, ← mul_assoc, mul_assoc ((cn : kl p) ^ ((N - 2) * n)), e1]
    exact pk
  have qv : v ^ (p ^ f) = v := by
    rw [hv, mul_pow, q₁, pow_right_comm, nat_frob]
  refine ⟨y₂ * v ^ m, ?_, ?_⟩
  · rw [mul_pow, q₂, pow_right_comm, qv]
  · have hdet : (red (F.R c 0) g).val.det = d := by
      rw [red_det, det_c F par fL hK (hCM.le hc) hc0 hg, ← red_det]
    rw [hdet, mul_pow, e2, ← pow_mul, mul_comm m, pow_mul]
    calc d ^ n * (v ^ n) ^ m = d * ((v ^ n * d ^ 2) ^ m) := by
          rw [mul_pow, hm]
          ring
      _ = d := by rw [e3, one_pow, mul_one]
end DworkFamily.Q

end
end
