import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange

open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep
open AutomorphyLifting.E.HalfExponentBaseChange (sq sq_add sq_two sq_ne qc_ne)

variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def th (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : G → ℂ :=
  fun g => ι (gen R g).val.trace * ι (eps l g) ^ ((e : ℂ) / 2)

def th2 (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : G → ℂ := fun g => th ι e R g * th ι e R g⁻¹

lemma cz (q : ℕ) (h : 0 < q) (d : ℤ) (s : ℂ) : ((q : ℂ) ^ d) ^ s = ((q : ℂ) ^ s) ^ d := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have x0 : (0 : ℝ) < q := Nat.cast_pos.2 h
  have e1 : (q : ℂ) ^ d = (((q : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (q : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
  have lg : Complex.log ((q : ℂ) ^ d) = d * Complex.log q := by
    rw [e1, ← Complex.ofReal_log (zpow_nonneg x0.le d), Real.log_zpow, e2, ← Complex.ofReal_log x0.le]
    push_cast
    ring
  rw [Complex.cpow_def_of_ne_zero (zpow_ne_zero _ hq), lg, Complex.cpow_def_of_ne_zero hq, ← Complex.exp_int_mul]
  congr 1
  ring

lemma cyclotomic_half_pow_eq_on_weilGroup (ι : Ql l ≃+* ℂ) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ WW K P) :
    ι (eps l g) ^ ((e : ℂ) / 2) = sq K P e ^ deg K P g := by
  have := hP
  rw [eps_W P hP hl hg, map_zpow₀, map_natCast, cz _ (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P))]
  rfl

lemma th_W (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) (h : IsRep (Gal K) R) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hu : Unram K P R) {M : Multiset ℂ}
    (hc : (gen R (Phi K P)).val.charpoly.map ι.toRingHom = GaloisRepresentationBasics.pol M) {g : G} (hg : g ∈ WW K P) :
    th ι e R g = (M.map (· ^ (-deg K P g))).sum * sq K P e ^ deg K P g := by
  let x := PolarisedDeformation.pt K P hP
  have h1 := GaloisRepresentationBasics.rho_eq (x := x) (rho ι R x h) (rho_one h hu) ⟨g, hg⟩
  have h2 := GaloisRepresentationBasics.tr_zpow (charpoly_phi₂ (ι := ι) (x := x) h |>.trans hc) (-deg K P g)
  have h3 : (rho ι R x h ⟨g, hg⟩).trace = ι (gen R g).val.trace := by
    show (ι.toRingHom.mapMatrix (gen R g).val).trace = _
    simp [Matrix.trace, map_sum]
  have h4 : ι (gen R g).val.trace = (M.map (· ^ (-deg K P g))).sum := by
    rw [← h3, h1]
    exact h2
  rw [th, h4, cyclotomic_half_pow_eq_on_weilGroup ι e P hP hl hg]

variable {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)}

lemma hp_pol (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphyLifting.E.hp π e P hP = GaloisRepresentationBasics.pol ((sat (π.loc (PolarisedDeformation.pt K P hP).v)).map (sq K P e * ·)) := by
  simp [AutomorphyLifting.E.hp, GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def, AutomorphyLifting.E.HalfExponentBaseChange.sq]

lemma sum_scale (S : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) (d : ℤ) :
    ((S.map (c * ·)).map (· ^ (-d))).sum * c ^ d = (S.map (· ^ (-d))).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp_apply]
  rw [mul_zpow, mul_comm (c ^ (-d)), mul_assoc, ← zpow_add₀ hc]
  simp

theorem match_of_attached {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι e R) :
    MatchesAlmostEverywhere₂ {cf π hn} (th ι e R) := by
  obtain ⟨rep, B, hB⟩ := a
  refine ⟨fun x m => by rw [Multiset.mem_singleton.1 m]; exact u, insert l B, fun P hP o g hg => ?_⟩
  have oB : Off B P := fun p m => o p (Finset.mem_insert_of_mem m)
  have hl : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  obtain ⟨-, unr, fr⟩ := hB P hP oB
  have : P.IsMaximal := hP
  have hφ : IsFrob K P (Classical.epsilon (IsFrob K P)) := Classical.epsilon_spec (exists_frob K P)
  have hc := fr _ hφ
  rw [hp_pol] at hc
  rw [th_W ι e R rep P hP hl unr hc hg, sum_scale _ _ (sq_ne K hP e), DworkFamily.BrauerGaloisStep.isobaricSatake_cuspForm]

theorem attached_of_match {π : Cusp K (Fin n)} (hn : 0 < n) (rep : IsRep (Gal K) R) {B₀ B₁ : Finset ℕ}
    (unr : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → Unram K P R)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Sph π P) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι e R)) : AutomorphyLifting.E.IsAttachedHalfExponent π ι e R := by
  obtain ⟨-, Bm, hm⟩ := m
  refine ⟨rep, insert l (B₀ ∪ B₁ ∪ Bm), fun P hP o => ?_⟩
  have o0 : Off B₀ P := fun p m => o p (by simp [m])
  have o1 : Off B₁ P := fun p m => o p (by simp [m])
  have o2 : Off Bm P := fun p m => o p (by simp [m])
  have hl : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  have hu := unr P hP o0
  refine ⟨sph P hP o1, hu, fun φ hφ => ?_⟩
  let x := PolarisedDeformation.pt K P hP
  have spl : (gen R (Phi K P)).val.charpoly.map ι.toRingHom = GaloisRepresentationBasics.pol ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).roots := by
    have mon : ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).Monic :=
      (Matrix.charpoly_monic _).map _
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic mon
  set M := ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).roots with hM
  have s0 := sq_ne K hP e
  have key : M = (sat (π.loc (PolarisedDeformation.pt K P hP).v)).map (sq K P e * ·) := by
    refine psum_inj fun j => ?_
    obtain ⟨g, hg, d⟩ := SolubleTowers.InductionMatching.ex_deg (k := K) P hP (-(j : ℤ))
    have a1 := th_W ι e R rep P hP hl hu spl hg
    have a2 := hm P hP o2 g hg
    have a0 := sum_scale (sat (π.loc (PolarisedDeformation.pt K P hP).v)) _ s0 (deg K P g)
    rw [a2, DworkFamily.BrauerGaloisStep.isobaricSatake_cuspForm, ← a0] at a1
    have a3 := mul_right_cancel₀ (zpow_ne_zero _ s0) a1
    rw [d, neg_neg] at a3
    simpa only [zpow_natCast] using a3.symm
  rw [hp_pol, ← key, ← spl]
  have hd : deg x.k x.P φ⁻¹ = -1 := by
    have : deg K P φ⁻¹ = -1 := by rw [SolubleTowers.InductionMatching.deg_inv (k := K) P hP (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    exact this
  have h1 := GaloisRepresentationBasics.rho_eq (x := x) (rho ι R x rep) (rho_one rep hu) ⟨φ⁻¹, inv_mem (mem_weilGroup_of_isFrob hφ)⟩
  rw [hd, neg_neg, zpow_one] at h1
  have h2 : ((ι.toRingHom.mapMatrix (gen R φ⁻¹).val).charpoly) =
      (((rho ι R x rep).toHomUnits ⟨_, (weil.phi x).1⟩ : GL (Fin n) ℂ)).val.charpoly := congrArg _ h1
  rw [charpoly_phi₂, RingHom.mapMatrix_apply, Matrix.charpoly_map] at h2
  exact h2

lemma cyclotomicCharacter_conj₄ (c g : G) : eps l (c * g * c⁻¹) = eps l g := by
  rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, eps_inv, mul_comm (eps l c), mul_assoc, mul_inv_cancel₀ (DworkFamily.BrauerGaloisStep.eps_ne c), mul_one]

lemma th_conj {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) (e : ℤ) {u g : G} (hu : u ∈ H) (hg : g ∈ H) :
    th ι e R (u⁻¹ * g * u) = th ι e R g := by
  have h1 : (gen R (u⁻¹ * g * u)).val = (gen R u⁻¹).val * (gen R g).val * (gen R u).val := by
    rw [gen_mul' h (H.mul_mem (H.inv_mem hu) hg) hu, gen_mul' h (H.inv_mem hu) hg]
  have h2 : (gen R u).val * (gen R u⁻¹).val = 1 := by
    rw [← gen_mul' h hu (H.inv_mem hu), mul_inv_cancel, gen_one' h]
  have h3 : (gen R (u⁻¹ * g * u)).val.trace = (gen R g).val.trace := by
    rw [h1, Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul]
  have h4 : eps l (u⁻¹ * g * u) = eps l g := by
    rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, eps_inv, mul_comm (eps l u)⁻¹, mul_assoc, inv_mul_cancel₀ (DworkFamily.BrauerGaloisStep.eps_ne u), mul_one]
  rw [th, th, h3, h4]

lemma th2_conj {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) (e : ℤ) {u g : G} (hu : u ∈ H) (hg : g ∈ H) :
    th2 ι e R (u⁻¹ * g * u) = th2 ι e R g := by
  have : (u⁻¹ * g * u)⁻¹ = u⁻¹ * g⁻¹ * u := by group
  rw [th2, th2, this, th_conj h e hu hg, th_conj h e hu (H.inv_mem hg)]

lemma th_inv_eq_th_conj_on_weilGroup (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {c g : G} (hg : g ∈ WW K P)
    (p : eps l g ^ (n - 1) * (gen R (c * g * c⁻¹)).val.trace = (gen R g⁻¹).val.trace) :
    th ι (AutomorphyLifting.E.hf n) R g⁻¹ = th ι (AutomorphyLifting.E.hf n) R (c * g * c⁻¹) := by
  have s0 := sq_ne K hP (AutomorphyLifting.E.hf n)
  have q0 := qc_ne K hP
  have d1 : deg K P g⁻¹ = -deg K P g := SolubleTowers.InductionMatching.deg_inv P hP hg
  have e1 := cyclotomic_half_pow_eq_on_weilGroup ι (AutomorphyLifting.E.hf n) P hP hl (inv_mem hg)
  have e2 := cyclotomic_half_pow_eq_on_weilGroup ι (AutomorphyLifting.E.hf n) P hP hl hg
  have s2 : sq K P (AutomorphyLifting.E.hf n) * sq K P (AutomorphyLifting.E.hf n) = (GaloisComparison.qq K P : ℂ) ^ (AutomorphyLifting.E.hf n) := by
    rw [← sq_add K hP, ← two_mul, sq_two]
  have z : ι (eps l g) ^ (n - 1) = sq K P (AutomorphyLifting.E.hf n) ^ deg K P g * sq K P (AutomorphyLifting.E.hf n) ^ deg K P g := by
    rw [eps_W P hP hl hg, map_zpow₀, map_natCast, ← mul_zpow, s2, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [th, th, cyclotomicCharacter_conj₄, e1, e2, d1, ← p, map_mul, map_pow, z, zpow_neg]
  have := zpow_ne_zero (deg K P g) s0
  field_simp

theorem match_congr_on_weilGroup {A : Isob K} {θ θ' : G → ℂ} (h : MatchesAlmostEverywhere₂ A θ) (B : Finset ℕ)
    (e : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ WW K P, θ' g = θ g) : MatchesAlmostEverywhere₂ A θ' := by
  obtain ⟨u, B', hB⟩ := h
  exact ⟨u, B ∪ B', fun P hP o g hg => by
    rw [e P hP (fun p m => o p (Finset.mem_union_left _ m)) g hg]
    exact hB P hP (fun p m => o p (Finset.mem_union_right _ m)) g hg⟩

end DworkFamily.FontaineMazurAllRanks.ConjugateSelfDualDescent
