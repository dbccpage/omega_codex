import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CongruentCaseStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.KummerCovers

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
open DworkFamily DworkFamily.M DworkFamily.M.MonodromyTraceIdentity

noncomputable section
namespace DworkFamily.Q.GeometricDetClass

theorem root_exists {n N M : ℕ} (hn : n.Prime) (hn2 : n ≠ 2) (hN : Odd N) (hnN : ¬ n ∣ N) (hM : 0 < M) :
    ∃ (s : G) (b : ℕ), s ∈ Gal (cyc N) ∧ (∀ ξ : Qb, ξ ^ M = 1 → s ξ = ξ ^ b) ∧ ¬ b ≡ 1 [MOD n] := by
  have hnM : 0 < n * M := Nat.mul_pos hn.pos hM
  have : NeZero (n * M) := ⟨hnM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * M)
  have hρ : IsPrimitiveRoot (ζ ^ M) n := hζ.pow hnM (mul_comm _ _)
  have hnot : ζ ^ M ∉ cyc N := fun hc => by
    have h1 := root_in_cyc hN hn.pos hρ.pow_eq_one hc
    have h2 := hρ.dvd_of_pow_eq_one _ h1
    rcases (Nat.Prime.dvd_mul hn).1 h2 with h | h
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hn Nat.prime_two).1 h)
    · exact hnN h
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ Gal (cyc N), s (ζ ^ M) ≠ ζ ^ M := by
    by_contra hc
    push Not at hc
    exact hnot (mem_cyc_of_fix hc)
  have h1 : (s ζ) ^ (n * M) = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨s, b, hs, fun ξ hξ => ?_, fun hb1 => hne ?_⟩
  · have h2 : ξ ^ (n * M) = 1 := by rw [mul_comm, pow_mul, hξ, one_pow]
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one h2
    rw [map_pow, ← hb, ← pow_mul, ← pow_mul, mul_comm]
  · rw [map_pow, ← hb, ← pow_mul, mul_comm, pow_mul, pow_eq_pow_mod b hρ.pow_eq_one, hb1,
      ← pow_eq_pow_mod 1 hρ.pow_eq_one, pow_one]

theorem over_inv {h : GK} {s : G} (ho : Over h s) : Over h⁻¹ s⁻¹ := fun x => by
  show h.symm _ = _
  rw [RingEquiv.symm_apply_eq, ho]
  show _ = kc (s (s⁻¹ x))
  simp

theorem geo_conj {g h : GK} {s : G} (hg : Geo g) (ho : Over h s) (ht : h tt = tt) : Geo (h * g * h⁻¹) := by
  have hi := over_inv ho
  refine ⟨fun x => ?_, ?_⟩
  · show h (g (h⁻¹ (kc x))) = _
    rw [hi, hg.1, ho]
    show kc (s (s⁻¹ x)) = _
    simp
  · show h (g (h.symm tt)) = tt
    have : h.symm tt = tt := by rw [RingEquiv.symm_apply_eq, ht]
    rw [this, hg.2, ht]

theorem geo_pow_apply {g : GK} (hg : Geo g) {y : Kb} {c : Qb} (h : g y = kc c * y) (b : ℕ) :
    (g ^ b) y = kc (c ^ b) * y := by
  induction b with
  | zero => simp [constant_one₃]
  | succ b ih =>
    rw [pow_succ']
    show g ((g ^ b) y) = _
    rw [ih, map_mul, hg.1, h, pow_succ, constant_mul₃]
    show kc (c ^ b) * (kc c * y) = _
    ring

theorem conj_apply {g h : GK} {s : G} {y f : Kb} {M b : ℕ} (hM : 0 < M) (hg : Geo g) (ho : Over h s)
    (hb : ∀ ξ : Qb, ξ ^ M = 1 → s ξ = ξ ^ b) (hy : y ^ M = f) (hf : h f = f) (hgf : g f = f) (hy0 : y ≠ 0) :
    (h * g * h⁻¹) y = (g ^ b) y := by
  have hy' : (h.symm y) ^ M = f := by
    rw [← map_pow, hy, RingEquiv.symm_apply_eq, hf]
  have hy0' : h.symm y ≠ 0 := fun h0 => hy0 (by simpa using h0)
  obtain ⟨c, hc, hgc⟩ := ratio_const hM hy0' hy' hgf
  have hx : (y / h.symm y) ^ M = 1 := by
    rw [div_pow, hy, hy', div_self]
    rw [← hy]
    exact pow_ne_zero _ hy0
  obtain ⟨e, he⟩ := KummerLagrangeResolvent.root_in_k (k := Qb) hM hx
  have hye : y = kc e * h.symm y := by
    show y = algebraMap Qb Kb e * _
    rw [he]
    field_simp
  have hgy : g y = kc c * y := by
    conv_lhs => rw [hye]
    rw [map_mul, hg.1, hgc]
    conv_rhs => rw [hye]
    show kc e * _ = _
    ring
  rw [geo_pow_apply hg hgy b]
  show h (g (h.symm y)) = _
  rw [hgc, map_mul, ho, hb c hc, RingEquiv.apply_symm_apply]

theorem char_triv {A : Type} [CommGroup A] {N n : ℕ} {L : GK → A} (hL : IsOpenMultiplicativeFunction N L) (hn : n.Prime) (hn2 : n ≠ 2)
    (hN : Odd N) (hnN : ¬ n ∣ N)
    (hun : ∀ (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ 1 → ∀ h, Geo h → (∀ z, h z ∈ p.O ↔ z ∈ p.O) → L h = 1)
    (hexp : ∀ g, Geo g → L g ^ n = 1) : ∀ g, Geo g → L g = 1 := by
  have hN0 : 0 < N := hN.pos
  have : NeZero N := ⟨hN0.ne'⟩
  obtain ⟨M, y, hM, hy, hfix⟩ := exists_kummer_roots_character_eq_one kummer_covers_holds hL (nthRootsFinset N (1 : Qb)) (fun a p ha h hh hs =>
    hun a p (fun h1 => ha ((mem_nthRootsFinset hN0 _).2 h1)) h hh hs)
  obtain ⟨s, b, hs, hb, hb1⟩ := root_exists (M := M) hn hn2 hN hnN hM
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨h, ho, ht1, -, -⟩ := exists_decomposition_elt_scaling p0 s 1 one_ne_zero (by simp)
  have ht : h tt = tt := by rw [ht1, constant_one₃, one_mul]
  have hh : IsOverCyclotomicGalois N h := ⟨s, hs, ho, 1, one_pow _, ht1⟩
  intro g hg
  have hcg := geo_conj hg ho ht
  have hpg := Geo_pow hg b
  have hw : Geo ((g ^ b)⁻¹ * (h * g * h⁻¹)) := Geo_mul (Geo_inv hpg) hcg
  have hL1 : L ((g ^ b)⁻¹ * (h * g * h⁻¹)) = 1 := by
    refine hfix _ hw fun a ha => ?_
    have ha1 : a ^ N = 1 := (mem_nthRootsFinset hN0 _).1 ha
    have hya := hy a ha
    have hy0 : y a ≠ 0 := fun h0 => (root_facts hM hya).1 (h0 ▸ isAlgebraic_zero)
    have hf : h (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, ht]
      show _ - h (kc a) = _
      rw [ho, fix_root hs ha1]
      rfl
    have hgf : g (tt - algebraMap Qb Kb a) = tt - algebraMap Qb Kb a := by
      rw [map_sub, hg.2]
      show _ - g (kc a) = _
      rw [hg.1]
      rfl
    show (g ^ b).symm ((h * g * h⁻¹) (y a)) = y a
    rw [conj_apply hM hg ho hb hya hf hgf hy0, RingEquiv.symm_apply_eq]
  rw [hL.mul _ _ (Gm_inv (Geo_gm hpg)) (Geo_gm hcg), hL.inv (Geo_gm hpg), hL.pow (Geo_gm hg),
    hL.conj hh (Geo_gm hg)] at hL1
  have hxb : L g ^ b = L g ^ 1 := by
    rw [pow_one]
    exact (inv_mul_eq_one.1 hL1)
  rcases (Nat.dvd_prime hn).1 (orderOf_dvd_of_pow_eq_one (hexp g hg)) with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · exact absurd (h1 ▸ pow_eq_pow_iff_modEq.1 hxb) hb1

section
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp)

omit [Fact p.Prime] in
theorem conj_mul_eq_conj_mul_conj {K : Type} [Field K] (X A B : GL (Fin n) K) : X * (A * B) * X⁻¹ = (X * A * X⁻¹) * (X * B * X⁻¹) := by
  group

include Fp in
theorem residualRep_inertia_eq_one (hpar : Par N n u) (a : Qb) (p' : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (h : GK) (hh : Geo h)
    (hs : ∀ z, h z ∈ p'.O ↔ z ∈ p'.O) : Fp.rhob h = 1 := by
  have hN0 : 0 < N := by have := hpar.three; omega
  have hG0 := Gm_G0 hpar (Geo_gm (N := N) hh)
  have hd : MoretBaillyTheory.DecOn p' h Set.univ (1 : G) := ⟨hs, fun x _ => hh.1 x⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain ⟨X, hX⟩ := Fp.spec0 p'
    have hv : Fp.V0 1 1 = 1 := by
      have := Fp.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
      rw [mul_one (1 : G), map_one, mul_one] at this
      exact mul_eq_left.1 this.symm
    rw [hX h 1 1 hG0 hd (by rw [hh.2, constant_one₃, one_mul]), hv, reductionGL_one, mul_one, mul_inv_cancel]
  · obtain ⟨X, hX⟩ := Fp.spec a p' ha0 ha
    have hfd := fd_K0 hN0 n u
    have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have hrep := Fp.rep (K0 N n u ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
      ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
      (inv_ne_zero (pow_ne_zero _ ha0))
      (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
    have h1 : Fp.R (a ^ N)⁻¹ 1 1 = 1 := by
      have := hrep.1 1 (one_mem _) 1 (one_mem _)
      rw [mul_one] at this
      exact mul_eq_left.1 this.symm
    have h2 : red (Fp.R (a ^ N)⁻¹ 1) 1 = 1 := by
      show Matrix.GeneralLinearGroup.map _ (Fp.R (a ^ N)⁻¹ 1 1) = 1
      rw [h1, map_one]
    rw [hX h 1 hG0 hd, h2, mul_one, mul_inv_cancel]
end
end DworkFamily.Q.GeometricDetClass

namespace DworkFamily.Q
open GeometricDetClass

theorem geometric_detClass_trivial : GeometricDetClassTrivial := by
  intro N n u p f' _ jp Jp Fp Xp hpar _ hnN _ _ _ hrat g hg c hc
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hn0 : 0 < n := hpar.np.pos
  have hodd := hpar.odd
  have hpr : ∀ g, ScalesParameterByRootOfUnity N n u g → IsProjectivelyRational (p ^ f') (Xp * Fp.rhob g * Xp⁻¹) := hrat
  let L : GK → (kl p)ˣ ⧸ Pw (kl p) n (p ^ f') := fun g => cl (p ^ f') (Xp * Fp.rhob g * Xp⁻¹)
  have hL : IsOpenMultiplicativeFunction N L := by
    refine ⟨fun g h hg hh => ?_, ?_⟩
    · have h1 := Gm_G0 hpar hg
      have h2 := Gm_G0 hpar hh
      show cl _ _ = cl _ _ * cl _ _
      rw [Fp.mul _ _ h1 h2, conj_mul_eq_conj_mul_conj, cl_mul hn0 (hpr _ h1) (hpr _ h2)]
    · obtain ⟨S, hS⟩ := Fp.cont
      refine ⟨S, fun g hg hf => ?_⟩
      show cl _ _ = 1
      rw [hS g 1 (Gm_G0 hpar hg) (Gm_G0 hpar (Gm_one N)) hf, residualRep_one Fp hpar, mul_one, mul_inv_cancel,
        cl_one hn0]
  have h1 : L g = 1 := char_triv hL hpar.np hpar.n2 hodd hnN (fun a p' ha h hh hs => by
      show cl _ _ = 1
      rw [residualRep_inertia_eq_one Fp hpar a p' ha h hh hs, mul_one, mul_inv_cancel, cl_one hn0])
    (fun g hg => cl_pow hn0 (hpr _ (Gm_G0 hpar (Geo_gm hg)))) g hg
  exact cl_triv hn0 hc h1
end DworkFamily.Q
