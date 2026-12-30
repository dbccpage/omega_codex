import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClassesAllRanks.AuxiliaryPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.FermatFibreDeterminant
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant
open DworkFamily

variable {N n u : ℕ}

lemma u_pow (par : IsDworkParameterAnyRank N n u) : (u : ZMod N) ^ n = 1 := by
  rw [← par.ord]
  exact pow_orderOf_eq_one _

lemma u_unit (par : IsDworkParameterAnyRank N n u) : IsUnit (u : ZMod N) := by
  have h0 : 0 < orderOf (u : ZMod N) := by rw [par.ord]; exact par.np.pos
  exact (orderOf_pos_iff.1 h0).isUnit

lemma isUnit_of_memPowersMod_of_parX (par : IsDworkParameterAnyRank N n u) {a : ZMod N} (ha : MemPowersMod N n u a) : IsUnit a := by
  obtain ⟨i, -, rfl⟩ := ha
  exact (u_unit par).pow i

lemma not_memPowersMod_zero_of_parX (par : IsDworkParameterAnyRank N n u) : ¬ MemPowersMod N n u (0 : ZMod N) := fun h => by
  haveI : Fact (1 < N) := ⟨by have := par.three; omega⟩
  exact not_isUnit_zero (isUnit_of_memPowersMod_of_parX par h)

lemma u_cop (par : IsDworkParameterAnyRank N n u) : u.Coprime N := (ZMod.isUnit_iff_coprime u N).1 (u_unit par)

lemma exists_actsOnRootsOfUnityByPow_of_parX (par : IsDworkParameterAnyRank N n u) : ∃ σ : G, ActsOnRootsOfUnityByPow N σ (u : ZMod N) := by
  have h0 : 0 < N := by have := par.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := DworkFamily.M.MonodromyDecompositionGroup.ex_prim h0
  have hu := hζ.pow_of_coprime u (u_cop par)
  have hc : IsConjRoot ℚ (ζ ^ u) ζ := by
    rw [isConjRoot_def, ← Polynomial.cyclotomic_eq_minpoly_rat hu h0,
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ h0]
  obtain ⟨σ, hσ⟩ := hc.exists_algEquiv
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [map_pow, hσ, ZMod.val_natCast, ← pow_mul, mul_comm, pow_mul, ← pow_eq_pow_mod u hz]

theorem mem_gal_K0_of_memPowersMod (par : IsDworkParameterAnyRank N n u) {σ : G} {a : ZMod N} (ia : MemPowersMod N n u a) (om : ActsOnRootsOfUnityByPow N σ a) :
    σ ∈ Gal (K0 N n u) := by
  have h0 : 0 < N := by have := par.three; omega
  haveI : NeZero N := ⟨h0.ne'⟩
  refine mem_Gal.2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨ζ, hζ, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := ia
    have s := DworkFamily.M.MonodromyDecompositionGroup.sum_shift (fun m => ζ ^ (u ^ m)) n (fun m =>
      DworkFamily.DworkGeometryAllRanks.CyclotomicTraceField.pow_congr hζ ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by
        push_cast
        rw [pow_add, u_pow par, mul_one]))) i
    rw [map_sum, ← s]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, om ζ hζ, ← pow_mul]
    exact DworkFamily.DworkGeometryAllRanks.CyclotomicTraceField.pow_congr hζ ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      simp [pow_add, mul_comm]))
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma fd_K0 (par : IsDworkParameterAnyRank N n u) : FiniteDimensional ℚ (K0 N n u) := by
  have hN : 0 < N := by have := par.three; omega
  have := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u)).toLinearMap
    (IntermediateField.inclusion (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u)).injective

lemma sum_zmod (par : IsDworkParameterAnyRank N n u) [NeZero N] : ∑ x : ZMod N, x = 0 := by
  have h1 : ∑ x : ZMod N, x = ∑ x : ZMod N, -x := Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ x : ZMod N, x = 0 := by linear_combination h1
  have hu : IsUnit ((2 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 par.odd)
  exact (hu.mul_right_eq_zero).1 (by exact_mod_cast h2)

lemma sum_As (par : IsDworkParameterAnyRank N n u) : ∑ a ∈ DworkFamily.Q.FermatFibreDeterminant.PowersModFinset N n u, a = 0 := by
  have h1 : ∑ a ∈ DworkFamily.Q.FermatFibreDeterminant.PowersModFinset N n u, a = ∑ i ∈ Finset.range n, (u : ZMod N) ^ i := by
    rw [DworkFamily.Q.FermatFibreDeterminant.PowersModFinset, Finset.sum_image]
    intro i hi j hj h
    have hi' : i < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hi
    have hj' : j < orderOf (u : ZMod N) := by rw [par.ord]; simpa using hj
    exact pow_injOn_Iio_orderOf hi' hj' h
  have h2 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow par, sub_self] at h2
  rw [h1]
  exact (par.unit1.mul_right_eq_zero).1 h2

lemma sum_label_eq_zero_of_parX (par : IsDworkParameterAnyRank N n u) [NeZero N] : ∑ x : ZMod N, lab N n u x = 0 := by
  have h0 : (0 : ZMod N) ∉ DworkFamily.Q.FermatFibreDeterminant.PowersModFinset N n u := fun h => not_memPowersMod_zero_of_parX par (DworkFamily.Q.FermatFibreDeterminant.mem_As.1 h)
  have pt : ∀ x : ZMod N, lab N n u x + (if x ∈ insert (0 : ZMod N) (DworkFamily.Q.FermatFibreDeterminant.PowersModFinset N n u) then x else 0) = x := fun x => by
    by_cases hx : x ∈ insert (0 : ZMod N) (DworkFamily.Q.FermatFibreDeterminant.PowersModFinset N n u)
    · have : x = 0 ∨ MemPowersMod N n u x := by simpa [DworkFamily.Q.FermatFibreDeterminant.mem_As] using hx
      simp [hx, lab, this]
    · have : ¬ (x = 0 ∨ MemPowersMod N n u x) := by simpa [DworkFamily.Q.FermatFibreDeterminant.mem_As] using hx
      simp [hx, lab, this]
  have e := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod N)) = Finset.univ) fun x _ => pt x
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_insert h0, sum_As par, sum_zmod par] at e
  simpa using e

lemma a_ne (par : IsDworkParameterAnyRank N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (x : ZMod N) : lab N n u x + b ≠ 0 := fun h => by
  have h1 : lab N n u x = -b := eq_neg_of_add_eq_zero_left h
  by_cases hx : x = 0 ∨ MemPowersMod N n u x
  · rw [lab, if_pos hx] at h1
    exact not_memPowersMod_zero_of_parX par (h1 ▸ hb)
  · rw [lab, if_neg hx] at h1
    exact hx (Or.inr (h1 ▸ hb))

lemma fin_bij [NeZero N] : Function.Bijective (fun k : Fin N => ((k.val : ℕ) : ZMod N)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b h => ?_, by simp [ZMod.card]⟩
  have := congrArg ZMod.val h
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
  exact Fin.ext this

lemma a_sum (par : IsDworkParameterAnyRank N n u) [NeZero N] (b : ZMod N) :
    ∑ k : Fin N, (lab N n u ((k.val : ℕ) : ZMod N) + b) = 0 := by
  rw [fin_bij.sum_comp (fun x => lab N n u x + b), Finset.sum_add_distrib, sum_label_eq_zero_of_parX par]
  simp

theorem sel (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (par : IsDworkParameterAnyRank N n u) (p : ℕ) (hp : p.Prime) :
    ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (p : Zb) ∉ P ∧ (N : Zb) ∉ P ∧ IsFrob (K0 N n u) P φ ∧
      ActsOnRootsOfUnityByPow N φ (u : ZMod N) ∧ IsFrob (cyc N) P (φ ^ n) ∧ GaloisComparison.qq (cyc N) P = GaloisComparison.qq (K0 N n u) P ^ n ∧
      GaloisComparison.qq (K0 N n u) P ≡ u [MOD N] := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : Fact (1 < N) := ⟨hN1⟩
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  have fK := fd_K0 par
  obtain ⟨s1, hs1⟩ := exists_actsOnRootsOfUnityByPow_of_parX par
  have hK : s1 ∈ Gal (K0 N n u) := mem_gal_K0_of_memPowersMod par ⟨1, par.np.one_lt, (pow_one _).symm⟩ hs1
  obtain ⟨P, hP, hOff, -, -, φ, hφ, hx⟩ := cheb (K0 N n u) (cyc N) (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u) fC s1 hK
    (insert p N.primeFactors)
  have hpP : (p : Zb) ∉ P := hOff p (Finset.mem_insert_self _ _) hp
  have hNP : (N : Zb) ∉ P := fun hm => by
    obtain ⟨q', hq', hd, hm'⟩ := DworkFamily.CharacterTwistImage.prime_mem hP N hN0 hm
    exact hOff q' (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨hq', hd, hN0.ne'⟩)) hq' hm'
  haveI := hP
  have om : ActsOnRootsOfUnityByPow N φ (u : ZMod N) := fun z hz => by
    have h1 := hs1 z hz
    have e : s1 = φ * (φ⁻¹ * s1) := by group
    rw [e, AlgEquiv.mul_apply, DworkFamily.F.Fr.gal_cyc_root hx hz] at h1
    exact h1
  have hQ : (GaloisComparison.qq (K0 N n u) P : ZMod N) = u := by
    have h1 : ((ClassFieldsTheory.R.ep N φ : (ZMod N)ˣ) : ZMod N) = GaloisComparison.qq (K0 N n u) P := ClassFieldsTheory.R.modCyclotomicChar_frobenius (m := N) hNP hφ
    have h2 : ActsOnRootsOfUnityByPow N φ ((ClassFieldsTheory.R.ep N φ : (ZMod N)ˣ) : ZMod N) := fun z hz => ClassFieldsTheory.R.modCyclotomicChar_spec φ hz
    rw [← h1]
    exact DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_unique_of_one_lt hN1 h2 om
  have hmod : GaloisComparison.qq (K0 N n u) P ^ n ≡ 1 [MOD N] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; rw [hQ, u_pow par])
  obtain ⟨s, r', hs, hr', e, hfr, hq⟩ := DworkFamily.DworkGeometryAllRanks.frk N (K0 N n u) P φ n hN0 fK hP hNP hφ par.np.pos hmod
  have hM : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u)
  rw [hM] at hfr hq
  have o1 : ActsOnRootsOfUnityByPow N (φ ^ s) ((u : ZMod N) ^ s) := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN1 om s
  have o2 : ActsOnRootsOfUnityByPow N (φ ^ s) (1 : ZMod N) := fun z hz => by
    rw [DworkFamily.F.Fr.gal_cyc_root hfr.1 hz, ZMod.val_one, pow_one]
  have h1 : (u : ZMod N) ^ s = 1 := DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_unique_of_one_lt hN1 o1 o2
  have h2 : n ∣ s := by rw [← par.ord]; exact orderOf_dvd_of_pow_eq_one h1
  have h3 : s = n := Nat.dvd_antisymm ⟨r', e⟩ h2
  rw [h3] at hfr hq
  exact ⟨P, φ, hP, hpP, hNP, hφ, om, hfr, hq, (ZMod.natCast_eq_natCast_iff _ _ _).1 hQ⟩

lemma nth {p : ℕ} [Fact p.Prime] {n q m : ℕ} (hn : 0 < n) (hm : q - 1 = n * m) (hq : 0 < q) {z : kl p}
    (h : z ^ m = 1) : ∃ y : kl p, y ^ q = y ∧ y ^ n = z := by
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  refine ⟨y, ?_, hy⟩
  have h1 : y ^ (q - 1) = 1 := by rw [hm, pow_mul, hy, h]
  calc y ^ q = y ^ (q - 1) * y := by rw [← pow_succ, Nat.sub_add_cancel hq]
    _ = y := by rw [h1, one_mul]

lemma hyp_k {p n N f : ℕ} [Fact p.Prime] (hn : 0 < n) (oddN : Odd N) (hnN : n.Coprime N)
    (hq : p ^ f ≡ 1 [MOD N]) (hd : 4 * n ^ 2 * (p - 1) ∣ p ^ f - 1) (z : kl p) (z0 : z ≠ 0)
    (h : z ^ p = z ∨ z ^ (4 * n * N) = 1) : ∃ y : kl p, y ^ (p ^ f) = y ∧ y ^ n = z := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hq0 : 0 < p ^ f := pow_pos hp0 f
  rcases h with h | h
  · obtain ⟨c, hc⟩ := hd
    have h1 : z ^ (p - 1) = 1 := by
      refine mul_right_cancel₀ z0 ?_
      rw [← pow_succ, Nat.sub_add_cancel hp0, h, one_mul]
    refine nth (m := (p - 1) * (4 * n * c)) hn (by rw [hc]; ring) hq0 ?_
    rw [pow_mul, h1, one_pow]
  · have hN : N ∣ p ^ f - 1 := (Nat.modEq_iff_dvd' hq0).1 hq.symm
    have h4 : 4 * n ^ 2 ∣ p ^ f - 1 := (Dvd.intro _ rfl).trans hd
    have c4 : Nat.Coprime 4 N := by
      have : Nat.Coprime (2 ^ 2) N := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 oddN)
      simpa using this
    have cc : Nat.Coprime (4 * n ^ 2) N := Nat.Coprime.mul_left c4 (hnN.pow_left 2)
    obtain ⟨c, hc⟩ := cc.mul_dvd_of_dvd_of_dvd h4 hN
    refine nth (m := 4 * n * N * c) hn (by rw [hc]; ring) hq0 ?_
    rw [pow_mul, h, one_pow]

end DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant
open DworkFamily

variable {N n u : ℕ}

lemma ne_cyc (par : IsDworkParameterAnyRank N n u) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal (K0 N n u) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val))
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

theorem det_pow {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J) (par : IsDworkParameterAnyRank N n u)
    {φ : G} (hK : φ ∈ Gal (K0 N n u)) (om : ActsOnRootsOfUnityByPow N φ (u : ZMod N)) (hn : φ ^ n ∈ Gal (cyc N)) :
    ∃ b : ZMod N, MemPowersMod N n u (-b) ∧ (F.R 1 0 φ⁻¹).val.det ^ n =
      ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) (φ ^ n)⁻¹ : (Ol p)ˣ) : Ol p) ^ n := by
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  have hM : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u)
  have fK := fd_K0 par
  obtain ⟨θ, b, e, hb, -, -, hval, hind⟩ := F.fer (K0 N n u) 1 fK le_rfl (one_mem _) one_ne_zero
  refine ⟨b, hb, ?_⟩
  have hσ : ∀ i : Fin n, (fun i : Fin n => φ ^ i.val) i ∈ Gal (K0 N n u) ∧
      ActsOnRootsOfUnityByPow N ((fun i : Fin n => φ ^ i.val) i) ((u : ZMod N) ^ i.val) :=
    fun i => ⟨pow_mem hK _, DworkFamily.F.RootOfUnityExponent.actsOnRootsOfUnityByPow_pow hN1 om _⟩
  obtain ⟨W, hW, X, hX⟩ := hind (fun i => φ ^ i.val) hσ
  rw [hM] at hval hW
  have hgC : (φ ^ n)⁻¹ ∈ Gal (cyc N) := inv_mem hn
  have hgK : (φ ^ n)⁻¹ ∈ Gal (K0 N n u) := Gal_anti (DworkFamily.Q.FermatFibreDeterminant.k0_le N n u) hgC
  have hd : (W (φ ^ n)⁻¹).val = Matrix.diagonal fun _ => ((θ (φ ^ n)⁻¹ : (Ol p)ˣ) : Ol p) := by
    ext a c
    rw [hW _ hgK a c, Matrix.diagonal_apply]
    by_cases e1 : a = c
    · subst e1
      have h1 : (φ ^ a.val)⁻¹ * (φ ^ n)⁻¹ * φ ^ a.val = (φ ^ n)⁻¹ := by
        have c1 : Commute (φ ^ n)⁻¹ (φ ^ a.val) := ((Commute.refl φ).pow_pow n a.val).inv_left
        rw [mul_assoc, c1.eq, inv_mul_cancel_left]
      simp [h1, hgC]
    · have h2 := ne_cyc par hσ hgC e1
      simp [e1, h2]
  have hdet : (F.R 1 0 (φ ^ n)⁻¹).val.det = (W (φ ^ n)⁻¹).val.det := by
    rw [hX _ hgK, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc,
      ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  have hθ : ((θ (φ ^ n)⁻¹ : (Ol p)ˣ) : Ol p) =
      ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) (φ ^ n)⁻¹ : (Ol p)ˣ) : Ol p) := by
    apply Subtype.val_injective
    have := hval 1 (one_pow _) _ hgC
    simpa using this
  have rep := F.rep (K0 N n u) 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN0.ne']; exact zero_ne_one)
  have hp : F.R 1 0 (φ ^ n)⁻¹ = F.R 1 0 φ⁻¹ ^ n := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := par.np.pos; omega⟩
    have := DworkFamily.F.RootOfUnityExponent.hom_pow rep.1 (inv_mem hK) m
    rw [← hm] at this
    rw [← inv_pow]
    exact this
  calc (F.R 1 0 φ⁻¹).val.det ^ n = (F.R 1 0 (φ ^ n)⁻¹).val.det := by
        rw [hp, Units.val_pow_eq_pow_val, Matrix.det_pow]
    _ = (W (φ ^ n)⁻¹).val.det := hdet
    _ = _ := by
        rw [hd, Matrix.det_diagonal, Finset.prod_const, hθ]
        simp

end DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
noncomputable section
namespace DworkFamily.DeterminantClassAllRanks
open DworkFamily DworkFamily.DeterminantClassAllRanks.GeneratorDeterminant

theorem generator_det_isNthPower_of_gaussSum (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) (hG : GaussSumFrobeniusFormula) : GeneratorDetIsNthPower := by
  intro N n u p f _ j J F par hpN hnN hf hq hdiv
  have hN1 : 1 < N := by have := par.three; omega
  have hN0 : 0 < N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  have hn0 := par.np.pos
  have hp : p.Prime := Fact.out
  have fK := fd_K0 par
  haveI : NumberField (K0 N n u) := { to_finiteDimensional := fK }
  have fC : FiniteDimensional ℚ (cyc N) := DworkFamily.M.MonodromyTraceIdentity.fd_cyc hN0
  obtain ⟨P, φ, hP, hpP, hNP, hφ, om, hfn, hqq, hmod⟩ := sel cheb par p hp
  haveI := hP
  obtain ⟨b, hb, hdet⟩ := det_pow F par hφ.1 om hfn.1
  obtain ⟨p', r, hp', hp'P, hr, hQ⟩ := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_eq_prime_pow (K0 N n u) P
  have hQn : GaloisComparison.qq (cyc N) P = p' ^ (r * n) := by rw [hqq, hQ, pow_mul]
  have hmodn : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] := DworkFamily.G.JacobiEigenspaceCharacter.residueCard_cyclotomic_modEq_one hNP hfn
  obtain ⟨E, iE, fE, θ, ψ, hc, hψ, hθN, hθ, hgs⟩ := DworkFamily.Q.FermatFibreDeterminant.fermatTwistedCount_eq_prod_Gs N N P _ p' (r * n) hN0 hN0 hNP hp' hp'P
    (Nat.mul_pos hr hn0) hQn hmodn
  have hpp : p ≠ p' := fun h => hpP (h ▸ hp'P)
  have hcop : (p ^ f).Coprime (GaloisComparison.qq (cyc N) P) := by
    rw [hQn]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hp').2 hpp)
  have ht : ((p ^ f : ℕ) : E) ≠ 0 := fun h0 =>
    DworkFamily.Q.FermatFibreDeterminant.cop_ne hcop h0 (by rw [← hc]; exact Nat.cast_card_eq_zero E)
  have hρ0 : (Fintype.card E : kl p) ≠ 0 := by
    rw [hc]
    exact DworkFamily.Q.FermatFibreDeterminant.cop_ne hcop (by
      rw [Nat.cast_pow, CharP.cast_eq_zero (kl p) p, zero_pow hf.ne'])
  have chE : CharP E p' := by
    obtain ⟨c, hcc⟩ := CharP.exists E
    haveI := hcc
    obtain ⟨m, hcp, e⟩ := FiniteField.card E c
    rw [hc, hQn] at e
    have h1 : c ∣ p' ^ (r * n) := e ▸ dvd_pow_self c m.ne_zero
    have h2 : c = p' := (Nat.prime_dvd_prime_iff_eq hcp hp').1 (hcp.dvd_of_dvd_pow h1)
    exact h2 ▸ hcc
  obtain ⟨ρ, hρd⟩ : ∃ ρ : Zb →+* kl p, ρ = (IsLocalRing.residue (Ol p)).comp (DworkFamily.Q.FermatFibreDeterminant.integralClosureToPadicIntegers j) := ⟨_, rfl⟩
  obtain ⟨Num, Den, Z, d0, dq, nq, ⟨y, yq, yn⟩, key⟩ := hG N n u p f p' r E θ ψ (kl p) ρ b par hnN hp' chE hr
    (by rw [hc, hqq, hQ]) (by rw [← hQ]; exact hmod) hψ hθN hθ hq ht hρ0 (hyp_k hn0 par.odd hnN hq hdiv) hb
  have hfr := J.frob N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) P (φ ^ n) hN0 hpN (by omega)
    (fun k => a_ne par hb _) (a_sum par b) hP hpP hNP hfn
  rw [hgs _ (fun k => a_ne par hb _) (a_sum par b), ← hc] at hfr
  generalize hV : ((-1 : Qb) ^ N * ((Fintype.card E : Qb)⁻¹ *
    ∏ x : Fin N, DworkFamily.Q.FermatFibreDeterminant.GaussSumOfPower θ ψ (lab N n u ((x.val : ℕ) : ZMod N) + b))) = V at key
  generalize hTd : ((J.th N N (fun k => lab N n u ((k.val : ℕ) : ZMod N) + b) (φ ^ n)⁻¹ : (Ol p)ˣ) : Ol p) = T at hdet hfr
  have hT : (T : Ql p) = j V := by
    rw [hfr, ← hV]
    simp only [map_mul, map_pow, map_neg, map_one]
  have hOl : T * DworkFamily.Q.FermatFibreDeterminant.integralClosureToPadicIntegers j Den ^ n = DworkFamily.Q.FermatFibreDeterminant.integralClosureToPadicIntegers j Num ^ n * DworkFamily.Q.FermatFibreDeterminant.integralClosureToPadicIntegers j Z := by
    apply Subtype.val_injective
    have := congrArg j key
    rw [map_mul, map_mul, map_pow, map_pow, ← hT] at this
    simpa [DworkFamily.Q.FermatFibreDeterminant.coe_jz_eq_algebraMap] using this
  have hρ' : ∀ z, IsLocalRing.residue (Ol p) (DworkFamily.Q.FermatFibreDeterminant.integralClosureToPadicIntegers j z) = ρ z := fun z => by rw [hρd]; rfl
  have hres := congrArg (IsLocalRing.residue (Ol p)) hOl
  simp only [map_mul, map_pow, hρ'] at hres
  have hD := congrArg (IsLocalRing.residue (Ol p)) hdet
  rw [map_pow, map_pow, ← DworkFamily.Q.FermatFibreDeterminant.red_det] at hD
  have hx0q : (ρ Num * y / ρ Den) ^ (p ^ f) = ρ Num * y / ρ Den := by
    rw [div_pow, mul_pow, nq, yq, dq]
  have hx0 : (ρ Num * y / ρ Den) ^ n = IsLocalRing.residue (Ol p) T := by
    rw [div_pow, mul_pow, yn, ← hres, mul_div_assoc, div_self (pow_ne_zero _ d0), mul_one]
  have rep := F.rep (K0 N n u) 1 0 fK le_rfl (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN0.ne']; exact zero_ne_one)
  have hr' := DworkFamily.F.QuadraticStepLemmas.hom_red rep
  have e2 : (red (F.R 1 0) φ⁻¹).val.det * (red (F.R 1 0) φ).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, ← hr' _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel]
    have : red (F.R 1 0) 1 = 1 := by
      have := hr' 1 (one_mem _) 1 (one_mem _)
      simpa using this
    rw [this]
    simp
  generalize hDd : (red (F.R 1 0) φ⁻¹).val.det = D at e2 hD
  generalize hxd : ρ Num * y / ρ Den = x0 at hx0q hx0
  have D0 : D ≠ 0 := fun h => by
    rw [h, zero_mul] at e2
    exact zero_ne_one e2
  have hDn : D ^ n = (x0 ^ n) ^ n := by rw [hD, hx0]
  have x0n : x0 ^ n ≠ 0 := fun h => pow_ne_zero n D0 (by rw [hDn, h, zero_pow hn0.ne'])
  have hζ : (D / x0 ^ n) ^ n = 1 := by
    rw [div_pow, hDn, div_self (pow_ne_zero _ x0n)]
  obtain ⟨y1, y1q, y1n⟩ := hyp_k hn0 par.odd hnN hq hdiv (D / x0 ^ n) (div_ne_zero D0 x0n)
    (Or.inr (by rw [show 4 * n * N = n * (4 * N) by ring, pow_mul, hζ, one_pow]))
  refine ⟨φ, hφ.1, om, (y1 * x0)⁻¹, by rw [inv_pow, mul_pow, y1q, hx0q], ?_⟩
  rw [inv_pow, mul_pow, y1n, div_mul_cancel₀ _ x0n]
  exact inv_eq_of_mul_eq_one_right e2

end DworkFamily.DeterminantClassAllRanks

end
end
end
