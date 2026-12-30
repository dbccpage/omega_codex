import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.CharacterDataExistence
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.InducedCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.DedekindZeta

open NumberField Filter
open QuaternionForms (WeilReal)
open QuaternionForms.WeilReal (phase)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open AlgEquiv (restrictNormalHom)
open IntermediateField (fixedField lift liftAlgEquiv)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.Local
namespace Conj

theorem outer {G : Type} [Group G] [TopologicalSpace G] [TotallyDisconnectedSpace G] (f : WeilReal →ₜ* G) :
    ∃ s : G, s * s = 1 ∧ ∀ w, f w = if phase w = 0 then s else 1 := by
  have inn (w : WeilReal) (h : w.1.1.imJ = 0 ∧ w.1.1.imK = 0) : f w = 1 := by
    have e : w = FiniteCoverTheory.toWeil (.mk0 ⟨w.1.1.re, w.1.1.imI⟩ fun z => w.1.ne_zero (by ext <;> simp_all [Complex.ext_iff])) :=
      Subtype.ext (Units.ext (Quaternion.ext _ _ rfl rfl h.1 h.2))
    rw [e]
    exact (TotallyDisconnectedSpace.eq_of_continuous _ (f.comp FiniteCoverTheory.toWeil).continuous _ 1).trans (map_one (f.comp FiniteCoverTheory.toWeil))
  let j : WeilReal := ⟨⟨⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, by ext <;> simp, by ext <;> simp⟩, .inr ⟨rfl, rfl⟩⟩
  have out (w : WeilReal) (h : w.1.1.re = 0 ∧ w.1.1.imI = 0) : f w * f j = 1 := by
    rw [← map_mul]
    refine inn _ ?_
    change (w.1.1 * ⟨0, 0, 1, 0⟩).imJ = 0 ∧ (w.1.1 * ⟨0, 0, 1, 0⟩).imK = 0
    simp [h]
  have iff (w : WeilReal) : phase w = 0 ↔ w.1.1.re = 0 ∧ w.1.1.imI = 0 := by
    rw [phase, div_eq_zero_iff, or_iff_left (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Units.ne_zero _)))]
    simp [Complex.ext_iff]
  refine ⟨f j, out j ⟨rfl, rfl⟩, fun w => ?_⟩
  split_ifs with h
  · exact mul_right_cancel ((out w ((iff w).1 h)).trans (out j ⟨rfl, rfl⟩).symm)
  · exact inn w (w.2.resolve_right (mt (iff w).2 h))

theorem shifts (a b : ℕ) : FiniteCoverTheory.HasShifts (fun w => if phase w = 0 then a - b else a + b) (.replicate a 0 + .replicate b 1) := by
  induction a with
  | zero =>
    induction b with
    | zero => simpa [Pi.zero_def] using FiniteCoverTheory.HasShifts.zero
    | succ b h =>
      convert (FiniteCoverTheory.HasShifts.sign 0).add h using 1
      · ext w; simp only [Pi.add_apply]; split_ifs <;> simp; ring
      · simp [Multiset.replicate_succ]
  | succ a h =>
    convert (FiniteCoverTheory.HasShifts.one 0).add h using 1
    · ext w; simp only [Pi.add_apply]; split_ifs <;> simp <;> ring
    · simp [Multiset.replicate_succ]

theorem trace_inv {A : GL (Fin 2) ℂ} (h : A * A = 1) : A.val.trace = if A = 1 then 2 else if Matrix.GeneralLinearGroup.det A = 1 then -2 else 0 := by
  have k : A.val * A.val = 1 := congrArg Units.val h
  have e (i j) := congrFun (congrFun k i) j
  have h0 := e 0 0; have h1 := e 0 1; have h2 := e 1 0; have h3 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne (zero_ne_one' (Fin 2)), Matrix.one_apply_ne (zero_ne_one' (Fin 2)).symm] at h0 h1 h2 h3
  simp only [Units.ext_iff (u := Matrix.GeneralLinearGroup.det A), Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two, Units.val_one]
  split_ifs with o d
  · simp [o]; norm_num
  · by_contra n
    have t : A.val 0 0 + A.val 1 1 = 2 := mul_left_cancel₀ (sub_ne_zero.2 n) (by linear_combination h0 + h3 + 2 * d)
    refine o (Units.ext (Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩))) <;> simp
    · linear_combination (h0 + d - A.val 0 0 * t) / 2
    · linear_combination (h1 - A.val 0 1 * t) / 2
    · linear_combination (h2 - A.val 1 0 * t) / 2
    · linear_combination (h3 + d - A.val 1 1 * t) / 2
  · exact mul_left_cancel₀ (sub_ne_zero.2 d) (by linear_combination A.val 1 1 * h0 + A.val 0 0 * h3 - A.val 1 0 * h1 - A.val 0 1 * h2)

theorem ps_down {K : Type} [Field K] [NumberField K] (γ : SatakeSystemBackground.Sys K) (p : Nat.Primes) (j : ℕ+) : LanglandsGroupStatements.FunctorialLifts₂.ps j (down γ p) = sm γ p j := by
  obtain ⟨e, he⟩ := Main.Top.rational_places_aux_one
  have h1 : {v : RamanujanSelberg.Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal} = {e p} := Set.eq_singleton_iff_unique_mem.2 ⟨((he p).2 p).1.2 dvd_rfl, fun v hv => by
    obtain ⟨l, rfl⟩ := e.surjective v
    exact congrArg e (Subtype.ext ((Nat.prime_dvd_prime_iff_eq l.2 p.2).1 (((he l).2 p).1.1 hv)))⟩
  have h2 : LanglandsGroupStatements.primeDegreeK (e p) = 1 := by rw [LanglandsGroupStatements.primeDegreeK, (he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
  rw [← LocalRootsTwistInduction.localSum_induced_eq, sm, down, h1, finsum_mem_singleton, finsum_mem_singleton, h2]
  simp

theorem real_iff {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] (H : Subgroup Gal(E/ℚ)) [H.Normal] {τ : E →+* ℂ} {c : Gal(E/ℚ)} (h : ∀ y, τ (c y) = conj (τ y)) :
    IsTotallyReal (fixedField H) ↔ c ∈ H := by
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H, IntermediateField.mem_fixingSubgroup_iff]
  let τ' : fixedField H →+* ℂ := τ.comp (algebraMap _ _)
  refine ⟨fun _ x m => τ.injective ((h x).trans congr($(ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal τ')) ⟨x, m⟩)), fun k => ⟨fun v => ?_⟩⟩
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ' v.embedding (Subsingleton.elim ..)
  rw [InfinitePlace.isReal_iff, ← e, ComplexEmbedding.isReal_iff]
  exact RingHom.ext fun x => (h _).symm.trans (congrArg τ (k _ (σ.symm x).2))

variable (B : Base)
theorem gal_real (t) : B.gal (B.Z.real t) = B.gal 1 :=
  (TotallyDisconnectedSpace.eq_of_continuous _ (B.gal.continuous.comp (Isometry.of_dist_eq B.Z.dist_real).continuous) t 0).trans
    (congrArg B.gal (mul_eq_left.1 ((B.Z.real_add 0 0).symm.trans (by rw [add_zero]))))

theorem fixes (hd : B.St_data) {s : GalQ} (ss : s * s = 1) (hs : ∀ w, B.gal (B.ι w) = if phase w = 0 then s else 1)
    (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] : s ∈ E.fixingSubgroup ↔ IsTotallyReal E := by
  have n := IsGalois.card_aut_eq_finrank ℚ E
  have ker (x : GalQ) : restrictNormalHom E x = 1 ↔ x ∈ E.fixingSubgroup := by rw [← E.restrictNormalHom_ker]; rfl
  obtain ⟨c, -⟩ := B.ind E ⊥ 1 (fun g => if g = 1 then Module.finrank ℚ E else 0) fun g => by
    have (x : Gal(E/ℚ)) : x⁻¹ * g * x = 1 ↔ g = 1 := by rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]
    simp [this, ← n]
  simp only [ker] at c
  obtain ⟨β, μ, a, ε, D⟩ := B.exists_data c
  obtain ⟨ev, st⟩ := hd _ _ _ _ _ _ c D
  replace st := (st fun t => by simp only [gal_real]).1
  obtain ⟨μ', eq, sum⟩ := dedekindZetaRootNumberOne_holds E
  replace eq := (eqnApi.down E _ _ _ _ eq.roots).1 eq
  obtain ⟨_, r1⟩ := D.2.1.roots
  obtain ⟨_, r2⟩ := eq.roots
  obtain rfl := (eqnApi.uniq D.2.1 eq ((ev.and (B.zeta E)).mono fun l ⟨x, y⟩ => Main.Top.vandermonde_moment_uniqueness.2 _ _
    (fun m => (Multiset.mem_add.1 m).elim (fun m => ((r1 l).2 0 m).1 rfl) fun m => ((r2 l).2 0 m).1 rfl) fun j hj =>
      (x j).symm.trans (((ps_down _ l ⟨j, hj⟩).trans ((y j hj).trans (by split_ifs <;> simp))).symm))).2.1
  rw [← nrComplexPlaces_eq_zero_iff]
  by_cases m : s ∈ E.fixingSubgroup
  · rw [← st _ (by convert shifts (Module.finrank ℚ E) 0 using 2 with w; by_cases k : phase w = 0 <;> simp [hs, k, m, -IntermediateField.mem_fixingSubgroup_iff])] at sum
    simpa [m] using sum.symm
  · obtain ⟨k, hk⟩ : 2 ∣ Module.finrank ℚ E := by
      rw [← n, ← orderOf_eq_prime (x := restrictNormalHom E s) (p := 2) (by rw [sq, ← map_mul, ss, map_one]) (mt (ker s).1 m)]
      exact orderOf_dvd_natCard _
    rw [← st _ (by convert shifts k k using 2 with w; by_cases k : phase w = 0 <;> simp [hs, k, m, hk, two_mul, -IntermediateField.mem_fixingSubgroup_iff])] at sum
    have : k = InfinitePlace.nrComplexPlaces E := by simpa using sum
    have := Module.finrank_pos (R := ℚ) (M := E)
    simp only [m, false_iff]
    omega

end Conj
open Conj

theorem s_conj (B : Base) (hd : B.St_data) (ha : B.St_artin) : B.St_conj := fun E _ _ r μ hμ => by
  obtain ⟨s, ss, hs⟩ := outer (B.gal.comp B.ι)
  replace hs : ∀ w, B.gal (B.ι w) = if phase w = 0 then s else 1 := hs
  obtain ⟨c, st, β, μ', a, ε, -, D⟩ := ha E 2 r
  replace st := ((hd _ _ _ _ _ _ c D).2 st).1
  obtain rfl := st _ hμ
  have t := trace_inv (A := r (restrictNormalHom E s)) (by rw [← map_mul, ← map_mul, ss, map_one, map_one])
  have sh (a b : ℕ) (e : a + b = 2) (k : (r (restrictNormalHom E s)).val.trace = a - b) : μ = .replicate a 0 + .replicate b 1 := by
    refine (st _ ?_).symm
    convert shifts a b using 2 with w
    rw [Function.comp, Base.ofGal, hs]
    split_ifs
    · exact k
    · simp [← Nat.cast_add, e]
  have key : (μ = {0, 0} ∨ μ = {0, 1} ∨ μ = {1, 1}) ∧ (r (restrictNormalHom E s)).val.trace = 2 - 2 * μ.sum := by
    split_ifs at t
    · obtain rfl := sh 2 0 rfl (by simp [t]); exact ⟨.inl rfl, by simp [t]⟩
    · obtain rfl := sh 0 2 rfl (by simp [t]); exact ⟨.inr (.inr rfl), by norm_num [t]⟩
    · obtain rfl := sh 1 1 rfl (by simp [t]); exact ⟨.inr (.inl rfl), by simp [t]⟩
  refine ⟨key.1, fun τ c h => ?_⟩
  have same (H : Subgroup Gal(E/ℚ)) [H.Normal] : c ∈ H ↔ restrictNormalHom E s ∈ H := by
    have := NumberField.of_ringEquiv _ _ (liftAlgEquiv (fixedField H)).toRingEquiv
    have := IsGalois.of_algEquiv (liftAlgEquiv (fixedField H))
    rw [← real_iff H h, ← RationalAutomorphy.mem_iff, fixes B hd ss hs]
    exact ⟨fun _ => .ofRingEquiv (liftAlgEquiv (fixedField H)).toRingEquiv, fun _ => .ofRingEquiv (liftAlgEquiv (fixedField H)).toRingEquiv.symm⟩
  have cc : c * c = 1 := AlgEquiv.ext fun y => τ.injective (by rw [AlgEquiv.mul_apply, h, h, Complex.conj_conj]; rfl)
  rw [← key.2, t, trace_inv (by rw [← map_mul, cc, map_one])]
  exact if_congr (same r.ker) rfl (if_congr (same (Matrix.GeneralLinearGroup.det.comp r).ker) rfl rfl)

end GeneralLinearForms.ClassicalNewforms
