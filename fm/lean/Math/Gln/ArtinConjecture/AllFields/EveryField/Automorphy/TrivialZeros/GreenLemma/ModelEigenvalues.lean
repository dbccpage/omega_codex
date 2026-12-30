import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.GreenClassDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Chebotarev
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
noncomputable section
namespace ArtinAllFields.EF.MC.GreenLemmaOverField.ModelEigenvalues
open ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {ι B k : Type} [Fintype ι] [DecidableEq ι] [CommRing B] [Field k] {M W : Matrix ι ι B} {I : Ideal B}

theorem eval_char (M : Matrix ι ι B) (t) : M.charpoly.eval t = (t • 1 - M).det := by rw [eval_charpoly, scalar_apply, smul_one_eq_diagonal]

theorem eval_der (M : Matrix ι ι B) (t) : M.charpoly.derivative.eval t = (t • 1 - M).adjugate.trace := by
  have a : M.charmatrix.map Polynomial.derivative = 1 := Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, one_apply]
  have b : t • 1 - M = (Polynomial.evalRingHom t).mapMatrix M.charmatrix := Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]
  rw [charpoly, ArtinSoluble.Newton.derivative_det, a, mul_one, b, ← RingHom.map_adjugate]
  exact Polynomial.eval_finsetSum ..

variable (I M) in
def Simple : Prop := M.det = 0 ∧ M.adjugate.trace ∉ I

theorem simple_iff {t : B} : Simple (t • 1 - M) I ↔ M.charpoly.IsRoot t ∧ M.charpoly.derivative.eval t ∉ I := by rw [Polynomial.IsRoot, eval_char, eval_der]; rfl
theorem simple_one : Simple (1 - M) I ↔ M.charpoly.IsRoot 1 ∧ M.charpoly.derivative.eval 1 ∉ I := by rw [← simple_iff, one_smul]

theorem Simple.smul (h : Simple M I) (u : Bˣ) : Simple (u.1 • M) I :=
  ⟨by rw [det_smul, h.1, mul_zero], by rw [adjugate_smul, trace_smul, smul_eq_mul, I.unit_mul_mem_iff_mem (u.isUnit.pow _)]; exact h.2⟩

theorem Simple.inv (h : Simple (1 - W) I) (e : M * W = 1) : Simple (1 - M) I := by
  have a : 1 - M = -M * (1 - W) := by simp [mul_sub, e, neg_add_eq_sub]
  have d : (1 - M).det = 0 := by rw [a, det_mul, h.1, mul_zero]
  have b := adjugate_mul (1 - M)
  rw [d, zero_smul, mul_sub, mul_one, sub_eq_zero] at b
  refine ⟨d, ?_⟩
  rw [← neg_mem_iff, ← trace_neg, b, ← mul_neg, a, adjugate_mul_distrib, mul_assoc, adjugate_mul, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul,
    I.unit_mul_mem_iff_mem (isUnit_det_of_right_inverse ((neg_mul_neg ..).trans e))]
  exact h.2

open Polynomial in
theorem adjugate_fix {e} (h : M *ᵥ e = e) (i) : (1 - M).adjugate i ⬝ᵥ e = M.charpoly.derivative.eval 1 * e i := by
  have a : M.charmatrix *ᵥ (Polynomial.C ∘ e) = (X - 1 : B[X]) • (Polynomial.C ∘ e) := funext fun j => by
    rw [charmatrix, sub_mulVec, Pi.sub_apply, RingHom.mapMatrix_apply, ← RingHom.map_mulVec, h, scalar_apply, mulVec_diagonal]
    exact (sub_one_mul ..).symm
  have a := congr((M.charmatrix.adjugate *ᵥ $a) i)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at a
  have b : 1 - M = (evalRingHom 1).mapMatrix M.charmatrix := Matrix.ext fun i j => by by_cases h : i = j <;> simp [h]
  rw [b, ← RingHom.map_adjugate]
  simpa [mulVec, dotProduct, eval_finsetSum, charpoly] using congr((derivative $a).eval 1).symm

theorem Simple.exists_vec (h : Simple (1 - M) I) (q : I.IsPrime) : ∃ e ℓ, M *ᵥ e = e ∧ ℓ ᵥ* M = ℓ ∧ ℓ ⬝ᵥ e ∉ I := by
  obtain ⟨i, n⟩ : ∃ i, (1 - M).adjugate i i ∉ I := not_forall.1 fun k => h.2 (sum_mem fun i _ => k i)
  have a := adjugate_mul (1 - M)
  have b := mul_adjugate (1 - M)
  simp only [h.1, zero_smul, mul_sub, sub_mul, mul_one, one_mul, sub_eq_zero] at a b
  have e : M *ᵥ ((1 - M).adjugate · i) = ((1 - M).adjugate · i) := funext fun j => congr($b j i).symm
  exact ⟨_, (1 - M).adjugate i, e, congr($a i).symm, adjugate_fix e i ▸ q.mul_notMem (simple_one.1 h).2 n⟩

open Polynomial in
theorem charpoly_pow {M : Matrix ι ι k} {a : ι → k} (r : ∀ i, M.charpoly.IsRoot (a i)) {e : ℕ} (inj : Function.Injective (a · ^ e)) :
    (M ^ e).charpoly = ∏ i, (X - Polynomial.C (a i ^ e)) :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C ..) (charpoly_monic _) (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun i =>
    dvd_iff_isRoot.2 (mem_spectrum_iff_isRoot_charpoly.1 (spectrum.pow_mem_pow _ _ (mem_spectrum_iff_isRoot_charpoly.2 (r i)))))
    (by rw [natDegree_finsetProd_X_sub_C_eq_card]; simp)

theorem map_eq_one : (Ideal.Quotient.mk I).mapMatrix M = 1 ↔ ∀ i j, (M - 1) i j ∈ I := by
  rw [← (Ideal.Quotient.mk I).mapMatrix.map_one, ← Matrix.ext_iff]
  exact forall₂_congr fun _ _ => Ideal.Quotient.eq

theorem pow_mem (hp : (p : B) ∈ I) (h : ∀ i j, (M - 1) i j ∈ I) (n : ℕ) : ∀ i j, (M ^ p ^ n - 1) i j ∈ I ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have z : (Ideal.Quotient.mk I).mapMatrix (∑ l ∈ .range p, (M ^ p ^ n) ^ l) = 0 := by
      have : (p : B ⧸ I) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hp
      simp only [map_sum, map_pow, map_eq_one.2 h, one_pow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul (B ⧸ I), this, zero_smul]
    have e : M ^ p ^ (n + 1) - 1 = (M ^ p ^ n - 1) * ∑ l ∈ .range p, (M ^ p ^ n) ^ l := by rw [mul_geom_sum, pow_succ, pow_mul]
    intro i j
    rw [congrFun₂ e i j, pow_succ]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_mul (ih i l) (Ideal.Quotient.eq_zero_iff_mem.1 congr($z l j))

theorem root_mem (q : I.IsPrime) (h : ∀ i j, (M - 1) i j ∈ I) {t} (r : M.charpoly.IsRoot t) : t - 1 ∈ I := by
  have := r.map (f := Ideal.Quotient.mk I)
  rw [← charpoly_map, ← RingHom.mapMatrix_apply, map_eq_one.2 h, charpoly_one, Polynomial.IsRoot, Polynomial.eval_pow] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using eq_zero_of_pow_eq_zero this)

open ArtinSoluble.Aux ArtinSoluble.Aux.AuxiliaryPrimeExistence₃ ArtinSoluble.DiscreteCohomology in
theorem uniform {K : LimitField p} {T : Set (Place p)} (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) :
    ∃ Q, IsPrimeSet K.toSubgroup Q ∧ (∀ w ∈ Q, w.IsDeep K) ∧ ∀ (q : Marked p) (hq : q.IsDeep K), q.w ∉ T → q.w ∉ Q → ∃ F : K.toSubgroup →ₜ* Multiplicative ℤ_[p],
      F ⟨q.τ, hq.isTau.1.2⟩ = .ofAdd 1 ∧ (∀ w ∈ T, ∀ g : K.toSubgroup, ↑g ∈ w.D → F g = 1) ∧ ∀ w ∉ T ∪ q.w.prime K ∪ Q, ∀ g : K.toSubgroup, ↑g ∈ w.I → F g = 1 := by
  obtain ⟨Q, hQ, hd, hk⟩ := exists_kills (𝒜 := .univ) hT (Generates.of_dense fun _ h => subset_closure ⟨trivial, h⟩)
  refine ⟨Q, hQ.primeSet, hd, fun q hq hqT hqQ => ?_⟩
  obtain ⟨k, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  have hu : IsReps K (q.w.prime K) fun _ : Unit => q.w := ⟨fun _ => Place.mem_prime_self _ _, fun w hw => ⟨(), hw⟩, fun _ _ _ _ _ => rfl⟩
  obtain ⟨f, hf⟩ := exists_tau_char hq
  obtain ⟨F, h1, h2⟩ := extend_padic hp hK (hT.union (q.w.isPrimeSet_prime _)) hQ.primeSet
    (.union_left hQ.disjoint (Set.disjoint_left.2 (by rintro _ ⟨g, hg, rfl⟩; rwa [hQ.primeSet.stable.smul_mem_iff hg])))
    (reps_sum hv hu hT.stable (Set.disjoint_right.2 (by rintro _ ⟨g, hg, rfl⟩; rwa [hT.stable.smul_mem_iff hg])))
    (Sum.elim (fun _ => .univ) fun _ => q.w.I) 1 (fun n h hh hB ho => hk n h ⟨hh.1, fun w hw x hx => by
      have hwp : w ∉ pPlaces p := fun e => hw (hT.pPlaces_subset e)
      by_cases hwq : w ∈ q.w.prime K
      · obtain ⟨g, hg, rfl⟩ := hwq
        lift g to K.toSubgroup using hg
        have e := mu_cocycle hh.1 g (g⁻¹ * x * g)
        rw [unram_of_orth hp hq (Z1_anti le_top hh.1) (ho (.inr ())) (g⁻¹ * x * g) (Place.mem_I_smul.1 hx),
          show g * (g⁻¹ * x * g) = x * g by group, mu_cocycle hh.1] at e
        simpa [epsMod_apply, Place.eps_eq_one_of_mem_I hwp hx] using e
      · exact hh.2 w (not_or_intro hw hwq) x hx⟩ hB) (Sum.rec (fun _ => 1) fun _ => f)
  simp only [pow_one] at h1
  refine ⟨F, (h1 (.inr ()) ⟨q.τ, hq.isTau.1.2⟩ (q.w.I_le_D hq.isTau.1.1) hq.isTau.1.1).trans (hf _), fun w hw x hx => ?_, h2⟩
  obtain ⟨i, g, hg, rfl⟩ := hv.surj w hw
  lift g to K.toSubgroup using hg
  have : F (g⁻¹ * x * g) = 1 := h1 (.inl i) (g⁻¹ * x * g) (Place.mem_D_smul.1 hx) trivial
  simpa using this

open Gal
variable {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {g φ : F.G} {q : F.Prime}

theorem exists_carry (S : F.Lev) : ∃ T₀, S.DeepLE T₀ ∧ ∀ T, T₀ ≤ T → ∀ q, Deep q → q ∉ T.primes →
    ∃ ξ : (T.add q.place).LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame S.set ∅ ξ ∧ ξ ((T.add q.place).toCl (tau q)) = .ofAdd 1 := by
  obtain ⟨Q, s, d, H⟩ := uniform (K := F.K) F.odd (E.complex.mono F.le) S.isLevel
  refine ⟨Annihilation.plus S s, ⟨fun _ => .inl, fun w a b => d w (Or.resolve_left a b)⟩, fun T l q dq o => ?_⟩
  rw [T.mem_primes] at o
  obtain ⟨f, a, b, c⟩ := H _ dq.marked (fun h => o (l (.inl h))) fun h => o (l (.inr h))
  obtain ⟨ξ, e⟩ := ArtinSoluble.Aux.exists_cl (S := (T.add q.place).set) f fun w h => c w (mt (by
    rintro ((m | m) | m)
    exacts [.inl (l (.inl m)), .inr m, .inl (l (.inr m))]) h)
  have e (g : F.G) := (congrArg ξ (cl_coe g)).symm.trans (e g g.2)
  exact ⟨ξ, ⟨fun w m g h => (e g).trans (b w m g h), nofun⟩, (e _).trans a⟩

theorem exists_adm (l : S ≤ T) (e : F.ε g = 1) : ∃ q, Adm S T g q := by
  obtain ⟨q, f, n⟩ := ChebotarevFrobenius.exists_near T e
  exact ⟨q, f.deep, f.notMem, isConj_iff_eq.1 (n.isConj T.toCl.toMonoidHom fun x h => (cl_coe x).symm.trans (cl_eq_one_of_mem_ramKer h)), fun G _ _ f _ c u =>
    n.isConj f fun x => mem_of_mem_ramKer (K := F.K) (H := f.ker) T.isLevel.stable (c.isClosed_fiber 1) fun _ h => u (inertiaOff_anti l h)⟩

theorem charpoly_conj [IsCNL B] {y : MatRep F.G ι B} (r : y.IsRep B S.set) (one : ∀ g i j, (y g - 1) i j ∈ maximalIdeal B)
    (h : ∀ (G : Type) [Group G] [Finite G] (f : F.G →* G), IsPGroup p G → IsLocallyConstant f → inertiaOff F.G S.set ≤ f.ker → IsConj (f φ) (f g)) (c : B) :
    (c • y φ).charpoly = (c • y g).charpoly := by
  ext j
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)).2 fun n => ?_
  rw [smul_eq_mul, Ideal.mul_top, SModEq.idealQuotientMk]
  let f := (y.map (Ideal.Quotient.mk (maximalIdeal B ^ n))).toHomUnits
  have lc : IsLocallyConstant f.rangeRestrict := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    choose N _ _ H using r.cont
    filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => H i j n g] with x m
    rw [ringJacobson_eq_maximalIdeal] at m
    exact Subtype.ext (Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.2 (Ideal.mul_le_inf (m i j)).1))
  have := Set.finite_univ_iff.1 (f.rangeRestrict_surjective.range_eq ▸ lc.range_finite)
  have ker {g} (h : ∀ i j, (y g - 1) i j ∈ maximalIdeal B ^ n) : f.rangeRestrict g = 1 := Subtype.ext (Units.ext (map_eq_one.2 h))
  obtain ⟨u, e⟩ := isConj_iff.1 (h _ f.rangeRestrict (f.rangeRestrict_surjective.forall.2 fun g =>
    ⟨n, (map_pow ..).symm.trans (ker (by rw [map_pow]; exact pow_mem r.p_mem (one g) n))⟩) lc fun g m => ker (by simp [r.unr g m]))
  have e : u.1.1 * (y φ).map (Ideal.Quotient.mk (maximalIdeal B ^ n)) * u.1⁻¹.1 = (y g).map (Ideal.Quotient.mk _) := congr($e.1.1)
  simp only [← Polynomial.coeff_map, ← charpoly_map, Matrix.map_smul' _ _ _ (RingHom.map_mul _)]
  rw [← e, ← Matrix.smul_mul, charpoly_mul_comm, Matrix.mul_smul, Units.inv_mul_cancel_left]

end ArtinAllFields.EF.MC.GreenLemmaOverField.ModelEigenvalues
