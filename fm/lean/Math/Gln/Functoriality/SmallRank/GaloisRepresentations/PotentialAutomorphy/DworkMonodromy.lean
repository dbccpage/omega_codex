import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DworkMonodromyLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
section
set_option linter.unusedSectionVars false
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity
section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)
theorem Th_hom₂ (hpar : Par₂ N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    IsHom (Gal (cyc N)) (Th F i) := fun a ha b hb => by
  have h := F.v0mul a b 1 1 (Gal_le N n u ha) (Gal_le N n u hb) (one_pow _) (one_pow _)
  rw [map_one, mul_one] at h
  unfold Th
  rw [h, reductionGL_mul, diagonalEntryUnit_mul (Dgl_V₂ F hpar hp he hv ha) (Dgl_V₂ F hpar hp he hv hb)]
theorem Th_sm₂ (hpar : Par₂ N n u) (i : Fin n) : Sm (Gal (cyc N)) (Th F i) := by
  have hN : 0 < N := by have := hpar.three; omega
  have hrep := F.rep (K0 N n u) 1 0 (fd_K0 hN n u) le_rfl (one_mem _) (zero_mem _) one_ne_zero
    (by rw [zero_pow hN.ne']; exact zero_ne_one)
  obtain ⟨M, fM, hM⟩ := PolarisedDeformation.th2.sm_red_of_isRep hrep
  refine ⟨M, fM, fun g hg hgM => ?_⟩
  have h1 := hM g (Gal_le N n u hg) hgM
  unfold Th
  have h2 : rd (F.V0 g 1) = 1 := by
    rw [F.v0R g (Gal_le N n u hg)]
    exact h1
  rw [h2, diagUnit_one]
theorem Th_key₂ (hpar : Par₂ N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n) :
    ∃ (T : G → (Ol p)ˣ) (τ : G), (∀ a ∈ Gal (cyc N), ∀ b ∈ Gal (cyc N), T (a * b) = T a * T b) ∧
      (∀ g ∈ Gal (cyc N), (Th F i g : kl p) = IsLocalRing.residue (Ol p) (T (τ⁻¹ * g * τ) : Ol p)) ∧
      ∀ x ∈ Gal (cyc N), ∀ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c →
        ((T x : Ol p) : Ql p) * ((T (c * x * c⁻¹) : Ol p) : Ql p) * eps p x ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN2 : 2 ≤ N := by have := hpar.three; omega
  obtain ⟨θ, b, e', hb, -, hrep, hθ, hind⟩ := F.fer (K0 N n u) 1 (fd_K0 hN n u) le_rfl (one_mem _) one_ne_zero
  obtain ⟨σ, hσ⟩ := sig_exists₂ hpar
  obtain ⟨W, hW, X, hX⟩ := hind σ (fun i => ⟨(hσ i).1, (hσ i).2.1⟩)
  have hsup : K0 N n u ⊔ cyc N = cyc N := sup_eq_right.2 (K0_le N n u)
  rw [hsup] at hrep hθ hW
  have hσr : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := fun i => (hσ i).2.2
  have hWd : ∀ g ∈ Gal (cyc N), ∀ a c : Fin n, a ≠ c → (W g).val a c = 0 := fun g hg a c hac => by
    rw [hW g (Gal_le N n u hg) a c, if_neg (off_diag₂ hpar hσr hg hac)]
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hWa : ∀ g ∈ Gal (cyc N), ∀ a : Fin n, (W g).val a a = (θ ((σ a)⁻¹ * g * σ a) : Ol p) := fun g hg a => by
    rw [hW g (Gal_le N n u hg) a a, if_pos (hmc g hg _)]
  have hWD : ∀ g ∈ Gal (cyc N), IsDiagonalGL (rd (W g)) := fun g hg a c hac => by
    show IsLocalRing.residue (Ol p) ((W g).val a c) = 0
    rw [hWd g hg a c hac, map_zero]
  obtain ⟨k, hk⟩ : ∃ k, (rd X).val i k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (rd X * (rd X)⁻¹).val i i = 1 := by rw [mul_inv_cancel]; simp
    have h2 : ((rd X).val * ((rd X)⁻¹).val) i i = 1 := h1
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun c _ => by rw [hcon c, zero_mul])] at h2
    exact zero_ne_one h2
  obtain ⟨e₀, he₀, hv₀⟩ := F.v0z
  have ha : ∀ q, ab N n u b q ≠ 0 := ab_ne₂ hpar hb
  have hsum := ab_sum₂ hpar b
  have hjrep := J.rep N N (ab N n u b) hN hp hN2 ha hsum
  have hT := c1_mul hjrep.1
  refine ⟨J.th N N (ab N n u b), σ k, hT, fun g hg => ?_, fun x hx c hc => ?_⟩
  · have hx := hmc g hg (σ k)
    have h1 : ((θ ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) = ((J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) : Ql p) := by
      have := hθ 1 (one_pow _) _ hx
      rw [map_one, div_one, map_one, one_pow, mul_one] at this
      exact this
    have h2 : (θ ((σ k)⁻¹ * g * σ k) : Ol p) = (J.th N N (ab N n u b) ((σ k)⁻¹ * g * σ k) : Ol p) := Subtype.ext h1
    rw [← h2, ← hWa g hg k]
    have h3 : rd (F.V0 g 1) * rd X = rd X * rd (W g) := by
      rw [F.v0R g (Gal_le N n u hg)]
      have := hX g (Gal_le N n u hg)
      show rd (F.R 1 0 g) * _ = _
      rw [this, reductionGL_mul, reductionGL_mul, show rd X⁻¹ = (rd X)⁻¹ from map_inv _ _]
      group
    have h4 : (rd (F.V0 g 1) * rd X).val i k = (rd X * rd (W g)).val i k := by rw [h3]
    rw [Dgl_mul_apply (Dgl_V₂ F hpar (hp) he hv hg), Dgl_mul_apply' (hWD g hg)] at h4
    have h5 : (Th F i g : kl p) = (rd (F.V0 g 1)).val i i := coe_diagonalEntryUnit (Dgl_V₂ F hpar hp he hv hg) i
    rw [h5]
    have h4' : (rd X).val i k * (rd (F.V0 g 1)).val i i = (rd X).val i k * (rd (W g)).val k k := by
      rw [mul_comm]; exact h4
    exact mul_left_cancel₀ hk h4'
  · have h1 := J.dual N N (ab N n u b) hN hp hN2 ha hsum x hx
    have h2 := J.conj N N (ab N n u b) hN hp hN2 ha hsum c hc x hx
    rw [h2] at h1
    exact h1
theorem Th_weight₂ (hpar : Par₂ N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val) (i : Fin n)
    (c : G) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (g : G) (hg : g ∈ Gal (cyc N)) :
    ((Th F i g * Th F i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1 := by
  have hN : 0 < N := by have := hpar.three; omega
  have hN3 : 0 < N - 2 := by have := hpar.three; omega
  obtain ⟨T, τ, hT, hres, hw⟩ := Th_key₂ F hpar hp he hv i
  have hmc : ∀ g ∈ Gal (cyc N), ∀ τ : G, τ⁻¹ * g * τ ∈ Gal (cyc N) := fun g hg τ => by
    have := mem_conj (N := N) hN τ⁻¹ hg
    rwa [inv_inv] at this
  have hcg := mem_conj (N := N) hN c hg
  have hx := hmc g hg τ
  have hA := hmc _ hcg τ
  obtain ⟨x, hxd⟩ : ∃ x, x = τ⁻¹ * g * τ := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A, A = τ⁻¹ * (c * g * c⁻¹) * τ := ⟨_, rfl⟩
  rw [← hxd] at hx
  rw [← hAd] at hA
  have hδ : c * τ⁻¹ * c⁻¹ * τ ∈ Gal (cyc N) := by
    have := comm_mem (N := N) hN c τ⁻¹
    rwa [inv_inv] at this
  have hB : T (c * x * c⁻¹) = T A := by
    have h1 : c * x * c⁻¹ = (c * τ⁻¹ * c⁻¹ * τ) * A * (c * τ⁻¹ * c⁻¹ * τ)⁻¹ := by
      rw [hxd, hAd]; group
    rw [h1]
    exact hom_conj hT hδ hA
  have h1 := hw x hx c hc
  rw [hB, hxd, eps_conj, ← hxd] at h1
  have hE : (Ol p).valuation (eps p g) = 1 := by
    refine val_root (Ol p) hN3 rfl ?_
    have h2 := congrArg (Ol p).valuation h1
    rw [map_mul, map_mul, ValuationSubring.valuation_unit, ValuationSubring.valuation_unit, one_mul, one_mul,
      map_one] at h2
    exact h2
  have hEO : eps p g ∈ Ol p := ((Ol p).valuation_le_one_iff _).1 hE.le
  have hr := congrArg (rs p) h1
  rw [residueMap_mul₂ (mul_mem (T x : Ol p).2 (T A : Ol p).2) (pow_mem hEO _), residueMap_mul₂ (T x : Ol p).2 (T A : Ol p).2,
    residueMap_pow₂ hEO, residueMap_one₂, residueMap_coe, residueMap_coe] at hr
  rw [Units.val_mul, hres g hg, hres _ hcg, ← hxd, ← hAd]
  exact hr
end
end DworkFamily.M.MonodromyTraceIdentity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
noncomputable section
namespace DworkFamily.M
namespace MonodromyTraceIdentity
end MonodromyTraceIdentity
open MonodromyTraceIdentity in
theorem trace_identity_rank_two_of_kummer (kum : KummerCoversOfLine) : TrId₂ := by
  intro N n u p _ j J F p0 X0 hpar hp _ hat hgeo
  have c : TraceIdentityDatumRankTwo F p0 X0 := ⟨hpar, hp, hat, hgeo⟩
  have hN0 := c.N0
  have hodd := hpar.odd
  have h2N : 0 < 2 * N := by omega
  haveI : NeZero N := ⟨hN0.ne'⟩
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  obtain ⟨e, he, hv⟩ := F.v0z
  obtain ⟨y, hy, hy0, hyO, hπ⟩ := exists_y p0 hN0
  obtain ⟨b, hb⟩ := Lc_all₂ c kum hy hy0 hyO hπ hv he
  refine ⟨Th F, fun i => -(e * (u : ZMod N) ^ i.val), fun i => -((b i : ℕ) : ZMod (2 * N)),
    {2, p} ∪ N.primeFactors, fun i => ⟨Th_hom₂ F hpar c.pN he hv i, Th_sm₂ F hpar i, ?_, ?_⟩, ?_⟩
  · exact neg_ne_zero.2 (he.mul ((u_unit₂ hpar).pow _)).ne_zero
  · exact fun c' hc' g hg => Th_weight₂ F hpar c.pN he hv i c' hc' g hg
  intro P φ hP hOff hQ hF s hs hs1
  have h2 : ((2 : ℕ) : Zb) ∉ P := hOff 2 (by simp) Nat.prime_two
  have hpP : (p : Zb) ∉ P := hOff p (by simp) Fact.out
  have hNP : (N : Zb) ∉ P := off_nat hP hN0 fun q hq hd =>
    hOff q (Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hN0.ne'⟩)) hq
  obtain ⟨c₀, t₀, ht0, hinv, hne, hmk, hcP, h1P, hzN, hzchr, hyc⟩ := spec_data hodd hP hF hQ h2 hNP hs hs1
  have hσ : φ⁻¹ ∈ Gal (cyc N) := inv_mem hF.1
  obtain ⟨z, hzd⟩ : ∃ z, z = φ⁻¹ t₀ / t₀ := ⟨_, rfl⟩
  rw [← hzd] at hzN hzchr
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow hN0.ne'] at hzN; exact zero_ne_one hzN
  obtain ⟨p1⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 t₀
  obtain ⟨g, ho, ht, hd, hπ1⟩ := exists_decomposition_elt_scaling p1 φ⁻¹ z hz0 (by rw [hzd]; field_simp)
  have hg : IsOverCyclotomicGalois N g := ⟨φ⁻¹, hσ, ho, z, hzN, ht⟩
  obtain ⟨X, hX⟩ := F.spec t₀ p1 ht0 hne
  have hX1 := hX g φ⁻¹ (inG0_of_isOverCyclotomicGalois hpar hg) hd
  rw [hinv] at hX1
  have hyv : p1.O.valuation y = 1 := by
    refine val_root _ h2N hy ?_
    rw [one_sub_alg]
    refine val_pol p1 _ ?_
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    exact sub_ne_zero.2 (Ne.symm hne)
  have hyO1 : y ∈ p1.O := (p1.O.valuation_le_one_iff _).1 hyv.le
  have hy1 : p1.π y ^ (2 * N) = 1 - t₀ ^ N := by
    rw [← pi_pow p1 hyO1, hy, one_sub_alg, (p1.pol _).2]
    simp
  obtain ⟨hc'1, hgy⟩ := kummerCocycle_spec₂ hN0 hy hy0 hg
  have hσy : φ⁻¹ (p1.π y) = ky y g * p1.π y := by
    rw [← hπ1 y hyO1, hgy, pi_mul p1 (constEmbed_mem_valuationRing p1 _) hyO1, residue_constEmbed]
  have hcchr := hyc _ _ hy1 hσy
  have hL := fun i => hb i g φ⁻¹ z (ky y g) hσ ho hzN ht hgy
  have hNdvd : GaloisComparison.qq (cyc N) P ≡ 1 [MOD N] :=
    ((Nat.modEq_iff_dvd' hQ.one_le).2 ((Dvd.intro_left 2 rfl).trans (Q_mod hodd hP hF hQ h2 hNP))).symm
  have hfr := F.frob (cyc N) (c₀ : Qb) 1 P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 φ 1 (MonodromyTraceIdentity.fd_cyc hN0) (K0_le N n u)
    (_root_.natCast_mem _ _) (one_mem _) hP hpP hNP ⟨(c₀ : Zb), 1, algebraicInteger_coe_natCast c₀, algebraicInteger_coe_one, hcP, h1P, hmk, map_one _⟩ hF
    one_pos (by rwa [pow_one])
  rw [pow_one, pow_one] at hfr
  have hlhs : rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
      (F.rhob g).val.trace := by
    rw [map_mul, map_pow, map_neg, map_one, ← hfr]
    show rs p (Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) _).val.trace = _
    rw [trace_red, hX1]
    show _ = (X.val * (red (F.R (c₀ : Qb) 1) φ⁻¹).val * (X⁻¹).val).trace
    exact (Matrix.trace_units_conj X _).symm
  rw [hlhs]
  have hsum : (F.rhob g).val.trace = ∑ i, (Lc F X0 i g : kl p) := by
    have h1 : (F.rhob g).val.trace = (X0⁻¹ * F.rhob g * X0).val.trace :=
      (Matrix.trace_units_conj' X0 _).symm
    rw [h1, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => (coe_diagonalEntryUnit (Dgl_gm₂ c hg) i).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : chr N P (GaloisComparison.qq (cyc N) P) s ^ N = 1 := by rw [← hzchr, inv_pow, hzN, inv_one]
  have hc2 : chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s) ^ (2 * N) = 1 := by
    rw [← hcchr, inv_pow, hc'1, inv_one]
  have h1 : ((iu j z ^ (e * (u : ZMod N) ^ i.val).val : (kl p)ˣ) : kl p) =
      io j (chr N P (GaloisComparison.qq (cyc N) P) s) ^ (-(e * (u : ZMod N) ^ i.val)).val := by
    have := coe_rootReductionUnit_inv_pow j hN0 hc1 (e * (u : ZMod N) ^ i.val).val
    have hz' : (chr N P (GaloisComparison.qq (cyc N) P) s)⁻¹ = z := by rw [← hzchr, inv_inv]
    rwa [ZMod.natCast_zmod_val, hz'] at this
  have h2 : ((iu j (ky y g) ^ b i : (kl p)ˣ) : kl p) =
      io j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s)) ^ (-((b i : ℕ) : ZMod (2 * N))).val := by
    have := coe_rootReductionUnit_inv_pow j h2N hc2 (b i)
    have hz' : (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))⁻¹ = ky y g := by rw [← hcchr, inv_inv]
    rwa [hz'] at this
  rw [hL i, Units.val_mul, Units.val_mul, h1, h2]
end DworkFamily.M
end
end
section
namespace DworkFamily.M
theorem caseI_of_traceIdentity₂ (tr : TrId₂) (kl : Kill₂) : CaseI₂ := by
  intro N n u p _ j J F p0 X0 hP hp hn h0 hd
  obtain ⟨θ, e, b, B, h1, h2⟩ := tr N n u p j J F p0 X0 hP hp hn h0 hd
  exact kl N n u p j J θ e b B hP hp hn h1 h2
theorem caseI₂ : CaseI₂ := caseI_of_traceIdentity₂ (trace_identity_rank_two_of_kummer kummer_covers_holds) (kill₂ sumB₂ sumC₂ powerResidueJacobiSumChar_holds art)
end DworkFamily.M
namespace DworkFamily
end DworkFamily
end
end
section
namespace TotallyRealModularity.D.n
theorem ne_one_of_seven {N : ℕ} (h : 7 ≤ N) : ((-1 : ZMod N)) ≠ 1 := by
  intro e
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    push_cast
    linear_combination -e
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff _ _).1 h2)
  omega
theorem dworkParameters_two_of_odd {N : ℕ} (hN : Odd N) (h7 : 7 ≤ N) : DworkFamily.Par₂ N 2 (N - 1) ∧ 7 ≤ N := by
  have hc : (((N - 1 : ℕ)) : ZMod N) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  refine ⟨⟨hN, by omega, Nat.prime_two, by omega, ?_, ?_⟩, h7⟩
  · rw [hc]
    have := orderOf_eq_prime (p := 2) (x := (-1 : ZMod N)) (hp := ⟨Nat.prime_two⟩) (by simp)
      (ne_one_of_seven h7)
    exact this
  · intro j h0 h2
    obtain rfl : j = 1 := by omega
    rw [hc]
    have h3 : ((1 : ZMod N) - (-1) ^ 1) = ((2 : ℕ) : ZMod N) := by push_cast; ring
    rw [h3, ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left).2 hN
end TotallyRealModularity.D.n
namespace TotallyRealModularity.D
open TotallyRealModularity.D.n in
theorem exists_modulus_of_order : ExistsAuxiliaryModulusOfOrder := by
  intro p a hp h2 ha
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpo : Odd p := hp.odd_of_ne_two h2
  obtain ⟨x, hx⟩ : ∃ x, x = p ^ a := ⟨_, rfl⟩
  have hxo : Odd x := hx ▸ hpo.pow
  have hx3 : 3 ≤ x := by
    rw [hx]
    exact hp3.trans (Nat.le_self_pow ha.ne' p)
  obtain ⟨N, hNd⟩ : ∃ N, N = x ^ 2 + x + 1 := ⟨_, rfl⟩
  have h7 : 7 ≤ N := by nlinarith
  have hNo : Odd N := by
    rw [hNd]
    exact Even.add_one (hxo.pow.add_odd hxo)
  have hpN : ¬ p ∣ N := by
    intro h
    have h1 : p ∣ x := hx ▸ dvd_pow_self p ha.ne'
    have h3 : p ∣ x ^ 2 + x := (dvd_pow h1 two_ne_zero).add h1
    rw [hNd] at h
    have := (Nat.dvd_add_right h3).1 h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hpow : ∀ i, (p : ZMod N) ^ i = ((p ^ i : ℕ) : ZMod N) := fun i => by push_cast; rfl
  have hle : ∀ i, 0 < i → (p : ZMod N) ^ i = 1 → N ≤ p ^ i - 1 := fun i hi e => by
    have h1 : 1 < p ^ i := Nat.one_lt_pow hi.ne' hp.one_lt
    have h3 : ((p ^ i - 1 : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_sub h1.le, ← hpow, e]
      simp
    exact Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  have hone : (p : ZMod N) ^ (3 * a) = 1 := by
    have h1 : (x : ZMod N) ^ 2 + x + 1 = 0 := by
      have : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
      rw [hNd] at this
      rw [hNd]
      exact_mod_cast this
    have h3 : (p : ZMod N) ^ (3 * a) = (x : ZMod N) ^ 3 := by
      rw [hx, mul_comm, pow_mul]
      push_cast
      rfl
    rw [h3]
    linear_combination ((x : ZMod N) - 1) * h1
  have hf : 0 < 3 * a := by omega
  have hord : orderOf (p : ZMod N) = 3 * a := by
    have hd := orderOf_dvd_of_pow_eq_one hone
    have ho : 0 < orderOf (p : ZMod N) := Nat.pos_of_dvd_of_pos hd hf
    have h1 := hle _ ho (pow_orderOf_eq_one _)
    have h3 : p ^ (2 * a) < p ^ orderOf (p : ZMod N) := by
      have h4 : p ^ (2 * a) = x ^ 2 := by rw [hx, mul_comm, pow_mul]
      rw [h4]
      have : x ^ 2 < N := by omega
      omega
    have h5 : 2 * a < orderOf (p : ZMod N) := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h3
    obtain ⟨c, hc⟩ := hd
    have hc1 : c = 1 := by
      rcases c with _ | _ | c
      · omega
      · rfl
      · nlinarith
    rw [hc, hc1, mul_one]
  refine ⟨N, 3 * a, dworkParameters_two_of_odd hNo h7, hpN, Dvd.intro_left 3 rfl, ⟨hord, hf, fun i e => ?_⟩⟩
  have e1 : (p : ZMod N) ^ (i % (3 * a)) = -1 := by
    rw [← e, ← hord]
    exact (pow_mod_orderOf _ _)
  obtain ⟨m, hm⟩ : ∃ m, m = i % (3 * a) := ⟨_, rfl⟩
  rw [← hm] at e1
  have hm3 : m < 3 * a := hm ▸ Nat.mod_lt _ hf
  have e2 : (p : ZMod N) ^ (2 * m) = 1 := by
    rw [mul_comm, pow_mul, e1]
    simp
  have hd := orderOf_dvd_of_pow_eq_one e2
  rw [hord] at hd
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra hcc
    have : 3 * a * 2 ≤ 3 * a * c := Nat.mul_le_mul_left _ (by omega)
    omega
  have hm2 : m < 2 * a := by
    interval_cases c <;> omega
  have hmz : m ≠ 0 := by
    rintro rfl
    exact ne_one_of_seven h7 (by rw [← e1, pow_zero])
  have h3 : ((p ^ m + 1 : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_add, ← hpow, e1]
    simp
  have h4 := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
  have h5 : p ^ m < p ^ (2 * a) := Nat.pow_lt_pow_right hp.one_lt hm2
  have h6 : p ^ (2 * a) = x ^ 2 := by rw [hx, mul_comm, pow_mul]
  omega
theorem caseI2 : CaseI2 := fun N p _ j J F p0 X0 hP hp norms_le_uniformBound h0 hD =>
  DworkFamily.M.caseI₂ N 2 (N - 1) p j J F p0 X0 hP.1 hp (by omega) h0 hD
end TotallyRealModularity.D
end
