import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.JetPairing
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
local notation:10000 n "!" => Nat.factorial n
namespace Res
open Symbol
open IsNilpotent (exp)
variable {I H B : Type} [Fintype I] [DecidableEq I] [CommRing H] [Algebra ℚ H]

theorem exp_sum {σ : Type} (s : Finset σ) {x : σ → H} (h : ∀ i, IsNilpotent (x i)) : exp (∑ i ∈ s, x i) = ∏ i ∈ s, exp (x i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih => rw [Finset.sum_cons, Finset.prod_cons, IsNilpotent.exp_add_of_commute (.all _ _) (h i) (isNilpotent_sum fun j _ => h j), ih]

theorem nil_mul [CommRing B] {x : B} (h : IsNilpotent x) (a : B) : IsNilpotent (a * x) := (nilradical B).mul_mem_left a h
theorem nil_dot [CommRing B] {x : I → B} (h : ∀ i, IsNilpotent (x i)) (a : I → B) : IsNilpotent (a ⬝ᵥ x) :=
  isNilpotent_sum fun j _ => nil_mul (h j) _

theorem exp_sub_one {x : H} (h : IsNilpotent x) (e : (exp x - 1) ^ 2 = 0) : exp x - 1 = x := by
  obtain ⟨s, hs⟩ : ∃ s, exp x - 1 = x * (1 + s * x) := by
    obtain ⟨n, hn⟩ := h
    refine ⟨∑ i ∈ .range n, ((i + 1 + 1)! : ℚ)⁻¹ • x ^ i, ?_⟩
    rw [IsNilpotent.exp_eq_sum (k := n + 1 + 1) (pow_eq_zero_of_le (by omega) hn), Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_succ, ← smul_mul_assoc, ← Finset.sum_mul]
    simp; ring
  rw [hs, mul_pow, ((nil_mul h s).isUnit_one_add.pow 2).mul_left_eq_zero] at e
  linear_combination hs + s * e

def IsLog (W ζ L : H) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℚ B] (π : H →+* B), IsNilpotent (π W - π ζ) → IsNilpotent (π L) ∧ π W = π ζ * exp (π L)

theorem IsLog.exists_div [CommRing B] [Algebra ℚ B] {W ζ L : H} (h : IsLog W ζ L) (hζ : IsUnit ζ) (j : H →+* B) {l : B}
    (hl : IsNilpotent l) : ∃ G, j L - l = G * (j W - j ζ * exp l) ∧ j W - j ζ * exp l ∣ G * j W - 1 := by
  obtain ⟨y, hy⟩ : (j W - j ζ * exp l) ^ 2 ∣ j ζ * exp l * (j L - l) - (j W - j ζ * exp l) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    have z := Ideal.Quotient.mk_singleton_self ((j W - j ζ * exp l) ^ 2)
    generalize Ideal.Quotient.mk (.span {(j W - j ζ * exp l) ^ 2}) = π at z
    simp only [map_pow, map_sub, map_mul, hl.map_exp] at z ⊢
    have nl := hl.map π
    obtain ⟨n, e⟩ := h _ (π.comp j) (by
      convert (Commute.all _ _).isNilpotent_add ⟨2, z⟩ (nil_mul nl.isNilpotent_exp_sub_one (π (j ζ))) using 1
      simp only [RingHom.comp_apply]; ring)
    simp only [RingHom.comp_apply] at n e
    have nd := (Commute.all _ _).isNilpotent_sub n nl
    have : π (j W) - π (j ζ) * exp (π l) = π (j ζ) * exp (π l) * (exp (π (j L) - π l) - 1) := by
      rw [mul_sub_one, mul_assoc, ← IsNilpotent.exp_add_of_commute (.all _ _) nl nd, add_sub_cancel, e]
    rw [this, mul_pow, ((((hζ.map j).map π).mul nl.isUnit_exp).pow 2).mul_right_eq_zero] at z
    rw [this, exp_sub_one nd z]
  obtain ⟨d, hd⟩ := ((hζ.map j).mul hl.isUnit_exp).exists_left_inv
  exact ⟨d * (1 + (j W - j ζ * exp l) * y), by linear_combination d * hy - (j L - l) * hd,
    d * (1 + y * j W), by linear_combination hd⟩

structure IsCut (W ζ f k₀ : I → H) (A : Matrix I I H) (W₀ e : H) (r : I →₀ ℕ) : Prop where
  unit : ∀ i, IsUnit (ζ i)
  log : ∀ i, IsLog (W i) (ζ i) ((A *ᵥ f) i)
  det : ∃ d, 1 - d * A.det ∈ Ideal.span (Set.range (W - ζ))
  cut : ∀ (B : Type) [CommRing B] [Algebra ℚ B] [IsLocalRing B] (π : H →+* B), (∀ i, π (f i) ^ (r i + 1) = 0) →
    (π e = 0 ∧ ∃ i, IsUnit (π (W i) - π (ζ i))) ∨
    (∀ i, IsNilpotent (π (W i) - π (ζ i))) ∧ π e = π W₀ * exp (π (k₀ ⬝ᵥ A *ᵥ f))

variable {W ζ f k₀ : I → H} {A : Matrix I I H} {W₀ e : H} {r : I →₀ ℕ}

theorem sub_mem_radical {J : Ideal H} {a b l : H} (hl : IsNilpotent l) (h : a - b * exp l ∈ J) : a - b ∈ J.radical := by
  rw [show a - b = a - b * exp l + b * (exp l - 1) by ring]
  exact add_mem (J.le_radical h) (Ideal.radical_mono (bot_le (a := J)) (nil_mul hl.isNilpotent_exp_sub_one b))

theorem IsCut.exists_matrix [CommRing B] [Algebra ℚ B] (h : IsCut W ζ f k₀ A W₀ e r) (j : H →+* B) {μ : I → B}
    (hμ : ∀ i, μ i ^ (r i + 1) = 0) : ∃ C : Matrix I I B,
    C *ᵥ (fun i => j (W i) - j (ζ i) * exp ((A.map j *ᵥ μ) i)) = j ∘ f - μ ∧
      j (A.det * (W₀ * ∏ i, W i)) * exp (j ∘ k₀ ⬝ᵥ A.map j *ᵥ μ) * C.det - j e ∈ Ideal.span (Set.range (j ∘ f - μ)) := by
  have nl (i) : IsNilpotent ((A.map j *ᵥ μ) i) := nil_dot (fun i => ⟨_, hμ i⟩) _
  choose G hG hG' using fun i => (h.log i).exists_div (h.unit i) j (nl i)
  have ed : (A.map j).det = j A.det := (j.map_det A).symm
  obtain ⟨C, hC, hd⟩ := two_lists (M := A.map j) (v := j ∘ f - μ) (G := G)
    (u := fun i => j (W i) - j (ζ i) * exp ((A.map j *ᵥ μ) i)) (fun i => by rw [← hG, mulVec_sub, j.map_mulVec]; rfl) (by
      obtain ⟨d, hd⟩ := h.det
      set J := Ideal.span (Set.range fun i => j (W i) - j (ζ i) * exp ((A.map j *ᵥ μ) i))
      obtain ⟨n, hn⟩ := (Ideal.span_le (I := J.radical.comap j)).2 (Set.range_subset_iff.2 fun i => by
        simpa using sub_mem_radical (J := J) (nl i) (Ideal.subset_span ⟨i, rfl⟩)) hd
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow] at hn
      have := IsNilpotent.isUnit_one_sub ⟨n, hn⟩
      simp only [map_sub, map_one, sub_sub_cancel, map_mul, IsUnit.mul_iff] at this
      exact ed ▸ this.2)
  refine ⟨C, hC, ?_⟩
  suffices key : ∀ (Q : Type) [CommRing Q] [IsLocalRing Q] (π : B →+* Q), Ideal.span (Set.range (j ∘ f - μ)) ≤ RingHom.ker π →
      π (j (A.det * (W₀ * ∏ i, W i)) * exp (j ∘ k₀ ⬝ᵥ A.map j *ᵥ μ) * C.det - j e) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.1 <| eq_zero_of_localization _ fun J _ =>
      key (Localization.AtPrime J) ((algebraMap _ _).comp (Ideal.Quotient.mk (Ideal.span (Set.range (j ∘ f - μ))))) fun x hx => by
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  intro Q _ _ π hπ
  have : Algebra ℚ Q := (π.comp (algebraMap ℚ B)).toAlgebra
  have ef (i) : π (j (f i)) = π (μ i) := (RingHom.sub_mem_ker_iff π).1 (hπ (Ideal.subset_span ⟨i, rfl⟩))
  have el (i) : π (j ((A *ᵥ f) i)) = π ((A.map j *ᵥ μ) i) := by simp [mulVec, dotProduct, ef]
  have ek : π (j ∘ k₀ ⬝ᵥ A.map j *ᵥ μ) = π (j (k₀ ⬝ᵥ A *ᵥ f)) := by simp [dotProduct, el]
  replace hd := (RingHom.sub_mem_ker_iff π).1 (hπ hd)
  suffices π (j W₀) * exp (π (j (k₀ ⬝ᵥ A *ᵥ f))) * ∏ i, π (G i) * π (j (W i)) = π (j e) by
    rw [Finset.prod_mul_distrib, ← map_prod, ← hd, ed] at this
    simp only [map_sub, map_mul, map_prod, (nil_dot nl _).map_exp, ek] at this ⊢
    linear_combination this
  rcases h.cut Q (π.comp j) (fun i => by rw [RingHom.comp_apply, ef, ← map_pow, hμ, map_zero]) with ⟨he, i, hi⟩ | ⟨hi, he⟩ <;>
    simp only [RingHom.comp_apply] at he hi
  · rw [he, Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    have hu : IsUnit (π (j (W i) - j (ζ i) * exp ((A.map j *ᵥ μ) i))) := by
      convert ((nil_mul (nl i).isNilpotent_exp_sub_one (-j (ζ i))).map π).isUnit_add_left_of_commute hi (.all _ _) using 1
      simp; ring
    have := congrArg π (hG i).symm
    rw [map_sub π (j ((A *ᵥ f) i)), el, sub_self, map_mul, hu.mul_left_eq_zero] at this
    rw [this, zero_mul]
  · rw [he, Finset.prod_eq_one fun i _ => ?_, mul_one]
    have e1 := (h.log i Q (π.comp j) (hi i)).2
    simp only [RingHom.comp_apply, el] at e1
    simpa only [map_sub, map_mul, (nl i).map_exp, ← e1, sub_self, zero_dvd_iff, sub_eq_zero, map_one] using map_dvd π (hG' i)

open MvPolynomial hiding C in
theorem exists_jets {L : Type} [CommRing L] (R : I → Subring L) (r : I →₀ ℕ) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra L B)
    (R' : I → Subring B) (top : B →ₗ[L] L) (μ : I → B), (∀ k, ∀ x ∈ R k, algebraMap L B x ∈ R' k) ∧ (∀ i k, μ i ∈ R' k) ∧
    (∀ x ∈ triv R', top x ∈ triv R) ∧ (∀ i, μ i ^ (r i + 1) = 0) ∧
    ∀ x : I → ℕ → L, top (∏ i, ∑ a ∈ .range (r i + 1), algebraMap L B (x i a) * μ i ^ a) = ∏ i, x i (r i) := by
  let J : Ideal (MvPolynomial I L) := .span (Set.range fun i => X i ^ (r i + 1))
  obtain ⟨top, ht⟩ : ∃ top : (MvPolynomial I L ⧸ J) →ₗ[L] L, ∀ P, top (Ideal.Quotient.mk J P) = P.coeff r :=
    ⟨(J.restrictScalars L).liftQ (lcoeff L r) fun P hP => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hP
      simp [X_pow_eq_monomial, coeff_mul_monomial', -Finsupp.single_add], fun _ => rfl⟩
  refine ⟨_, _, _, fun k => ((Ideal.Quotient.mk J).comp (MvPolynomial.map (R k).subtype)).range, top,
    fun i => Ideal.Quotient.mk J (X i), fun k x hx => ⟨.C ⟨x, hx⟩, by rw [RingHom.comp_apply, map_C]; rfl⟩, fun i k => ⟨X i, by simp⟩, fun x hx => ?_,
    fun i => (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)), fun x => ?_⟩
  · refine (iSup_le (fun k => ?_) : triv _ ≤ (triv R).comap top.toAddMonoidHom) hx
    rintro _ ⟨P, rfl⟩
    exact mem_triv (k := k) (by simp [ht, coeff_map])
  · have (a : I → ℕ) : ∏ i, algebraMap L _ (x i (a i)) * Ideal.Quotient.mk J (X i) ^ a i =
        Ideal.Quotient.mk J (monomial (Finsupp.equivFunOnFinite.symm a) (∏ i, x i (a i))) := by
      simp only [monomial_eq, Finsupp.prod_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]; rfl
    simp [Finset.prod_univ_sum, this, ht, Equiv.symm_apply_eq]

theorem pair_monomial [CommRing B] (𝔣 : (I →₀ ℕ) → B) (k) (a : B) : pair 𝔣 (MvPolynomial.monomial k a) = a * 𝔣 k := by
  rw [show MvPolynomial.monomial k a = a • MvPolynomial.basisMonomials I B k by simp [MvPolynomial.smul_monomial], map_smul, pair,
    Module.Basis.constr_basis, smul_eq_mul]

variable {L : Type} [NormedCommRing L] [IsUltrametricDist L] [CompleteSpace L] [NormOneClass L] {R : I → Subring L}
  (φ : H →+* L) (hφ : ∀ h k, φ h ∈ R k) {z : I → H} {c : Matrix I I L}

theorem jet_residue (hR : ∀ k, ∀ x : R k, ‖x.1‖ < 1 → IsUnit (1 - x)) (hc : IsCof R (φ ∘ (W - z)) c) {s C : ℝ} (hs : 0 < s)
    (hz : ∀ i, ‖φ (ζ i - z i)‖ ≤ s) (hC : 0 ≤ C) (hsC : s * C < 1) (hn : ∀ i j, ‖c i j‖ ≤ C) (k₀ : I → H) (A : Matrix I I H)
    (r : I →₀ ℕ) : ∃ Z, HasSum (fun m => φ (mahlerCoefficient z (fun k => mon ζ k * mon ((k₀ + fun i => (k i : H)) ᵥ* A) r) m) * kap c m) Z ∧
    (∀ i, W i - ζ i ∈ (ann φ hφ Z).radical) ∧ ∀ f W₀ e c', IsCut W ζ f k₀ A W₀ e r → IsCof R (φ ∘ fun i => f i ^ (r i + 1)) c' →
      φ (A.det * (W₀ * ∏ i, W i)) * Z - φ ((∏ i, ((r i)! : H)) * e) * c'.det ∈ triv R := by
  obtain ⟨B, _, _, R', top, μ₀, hR', hμR, htop, hμ₀, hprod⟩ := exists_jets R r
  obtain ⟨H', _, Φ, j, μ, hΦ, inj, hj, rfl⟩ : ∃ (H' : Type) (_ : CommRing H') (Φ : H' →+* B) (j : H →+* H') (μ : I → H'),
      (∀ h k, Φ h ∈ R' k) ∧ Injective Φ ∧ (∀ h, Φ (j h) = algebraMap L B (φ h)) ∧ μ₀ = fun i => Φ (μ i) :=
    ⟨(⨅ k, R' k : Subring B), inferInstance, Subring.subtype _,
      ((algebraMap L B).comp φ).codRestrict _ fun h => Subring.mem_iInf.2 fun k => hR' k _ (hφ h k),
      fun i => ⟨μ₀ i, Subring.mem_iInf.2 (hμR i)⟩, fun h => Subring.mem_iInf.1 h.2, Subtype.val_injective, fun _ => rfl, rfl⟩
  have : Algebra ℚ H' := (j.comp (algebraMap ℚ H)).toAlgebra
  have hμ (i) : μ i ^ (r i + 1) = 0 := inj (by simpa using hμ₀ i)
  have nl (i) : IsNilpotent ((A.map j *ᵥ μ) i) := nil_dot (fun i => ⟨_, hμ i⟩) _
  have tl (a b) : top (algebraMap L B a * b) = a * top b := by rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have tj (a b) : top (Φ (j a) * b) = φ a * top b := by rw [hj, tl]
  have tp (x : I → ℕ → H) : top (Φ (∏ i, ∑ a ∈ .range (r i + 1), j (x i a) * μ i ^ a)) = φ (∏ i, x i (r i)) := by
    simp only [map_prod, map_sum Φ, map_mul, map_pow, hj, hprod]
  let Y (i) := j (ζ i) * exp ((A.map j *ᵥ μ) i)
  let E := j (∏ i, ((r i)! : H)) * exp (j ∘ k₀ ⬝ᵥ A.map j *ᵥ μ)
  have hν (i) : IsNilpotent (Φ (Y i - j (z i)) - algebraMap L B (φ (ζ i - z i))) := by
    convert (nil_mul (nl i).isNilpotent_exp_sub_one (j (ζ i))).map Φ using 1
    simp [Y, hj, mul_sub]
  obtain ⟨w, hw, hsum⟩ := hasSum_jet hν hs hz hC hsC hn
  have cof : IsCof R' (Φ ∘ fun i => j (W i) - Y i) (.of fun i k => w i * algebraMap L B (c i k)) := by
    refine ⟨fun i l k hk => mul_mem ?_ (hR' _ _ (hc.mem i l k hk)), fun i => ?_⟩
    · let x : R k := ⟨∑ l, φ (ζ l - z l) * c i l, sum_mem fun l _ => mul_mem (hφ _ _) (hc.mem i l k hk)⟩
      let n : R' k := ⟨∑ l, algebraMap L B (c i l) * (Φ (Y l - j (z l)) - algebraMap L B (φ (ζ l - z l))),
        sum_mem fun l _ => mul_mem (hR' _ _ (hc.mem i l k hk)) (sub_mem (hΦ _ _) (hR' _ _ (hφ _ _)))⟩
      have h1 := (hR k x ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun l _ => norm_mul_le_of_le (hz l) (hn i l)).trans_lt hsC)).map ((algebraMap L B).restrict (R k) (R' k) (hR' k))
      have h2 : IsNilpotent n := (IsNilpotent.map_iff (f := (R' k).subtype) Subtype.val_injective).1 (nil_dot hν _)
      obtain ⟨y, hy⟩ := (h2.neg.isUnit_add_left_of_commute h1 (.all _ _)).exists_right_inv
      replace hy : (algebraMap L B (1 - x.1) + -n.1) * y.1 = 1 := congrArg Subtype.val hy
      rw [left_inv_eq_right_inv (hw i) (c := y.1) (Eq.trans (congrArg (· * y.1) (by
        simp [x, n, Algebra.smul_def, mul_sub, mul_comm])) hy)]
      exact y.2
    · have := (hc.map (algebraMap L B) hR').one i
      rw [← hw i, ← this, dotProduct, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp [hj, Algebra.smul_def]; ring
  have edet : c.det • ∏ i, w i = (Matrix.of fun i k => w i * algebraMap L B (c i k)).det := by
    rw [Algebra.smul_def, RingHom.map_det, mul_comm, ← det_mul_column]; rfl
  rw [edet] at hsum
  generalize (Matrix.of fun i k => w i * algebraMap L B (c i k)) = d at cof hsum
  refine ⟨top (Φ E * d.det), (hsum (top ∘ₗ LinearMap.mulLeft L (Φ E))).congr_fun fun m => congrArg (· * _) ?_, fun i => ?_, ?_⟩
  · suffices ∀ P, φ (pair (fun k => mon ζ k * mon ((k₀ + fun i => (k i : H)) ᵥ* A) r) P) = top (Φ (E * MvPolynomial.eval₂Hom j Y P)) by
      rw [mahlerCoefficient, this]; simp [mon]
    intro P
    induction P using MvPolynomial.induction_on' with
    | add P Q h k => simp only [map_add, mul_add, h, k]
    | monomial k a =>
      rw [pair_monomial, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_pow]
      have e1 : exp (j ∘ k₀ ⬝ᵥ A.map j *ᵥ μ) * ∏ i, exp ((A.map j *ᵥ μ) i) ^ k i =
          ∏ i, exp (j (((k₀ + fun i => (k i : H)) ᵥ* A) i) * μ i) := by
        have this (i) : exp ((A.map j *ᵥ μ) i) ^ k i = exp (k i * (A.map j *ᵥ μ) i) := by
          simpa using (exp_sum (.range (k i)) fun _ => nl i).symm
        simp only [this]
        rw [← exp_sum _ fun i => nil_mul (nl i) _, ← exp_sum _ fun i => nil_mul ⟨_, hμ i⟩ _]
        refine (IsNilpotent.exp_add_of_commute (.all _ _) (nil_dot nl _) (nil_dot nl _)).symm.trans (congrArg _ ?_)
        rw [← add_dotProduct, dotProduct_mulVec]
        simp [dotProduct, vecMul]
      generalize (k₀ + fun i => (k i : H)) ᵥ* A = x at e1
      have e2 (i) : exp (j (x i) * μ i) = ∑ a ∈ .range (r i + 1), j ((a ! : ℚ)⁻¹ • x i ^ a) * μ i ^ a := by
        rw [IsNilpotent.exp_eq_sum (k := r i + 1) (by rw [mul_pow, hμ, mul_zero])]
        simp [map_rat_smul, mul_pow]
      rw [show E * (j a * ∏ i, Y i ^ k i) = j (a * mon ζ k * ∏ i, ((r i)! : H)) * ∏ i, exp (j (x i) * μ i) by
        simp only [← e1, E, Y, mon, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]; ring, map_mul Φ, tj]
      simp only [e2]
      rw [tp, ← map_mul, mul_assoc, ← Finset.prod_mul_distrib, mul_assoc]
      congr 3
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
  · obtain ⟨n, hn⟩ := sub_mem_radical (J := ann Φ hΦ d.det) (nl i) (cof.mul_det i)
    refine ⟨n, ?_⟩
    rw [mem_ann, ← tj, mul_left_comm, map_pow j, map_sub j]
    exact htop _ (mul_mem_triv (hΦ _) hn)
  · intro f W₀ e c' h hc'
    obtain ⟨M, hM, hd⟩ := h.exists_matrix j hμ
    have tr {u v : I → H'} {M : Matrix I I H'} {c} (h : IsCof R' (Φ ∘ v) c) (e : M *ᵥ u = v) : IsCof R' (Φ ∘ u) (c * Φ.mapMatrix M) :=
      .mul (by convert h; ext i; rw [← e]; exact (Φ.map_mulVec M u i).symm) fun _ _ => hΦ _
    have c1 : IsCof R' (Φ ∘ fun i => j (f i) ^ (r i + 1)) ((algebraMap L B).mapMatrix c') := by
      simpa [Function.comp_def, hj] using hc'.map (algebraMap L B) hR'
    have c2 := tr (u := j ∘ f - μ) (M := diagonal fun i => ∑ a ∈ .range (r i + 1), j (f i ^ (r i - a)) * μ i ^ a) c1 (funext fun i => by
      have := geom_sum₂_mul (μ i) (j (f i)) (r i + 1)
      simp only [hμ, Nat.add_sub_cancel, mul_comm (μ i ^ _)] at this
      simp only [mulVec_diagonal, map_pow, Pi.sub_apply, Function.comp_apply]
      linear_combination -this)
    generalize hb : (algebraMap L B).mapMatrix c' * Φ.mapMatrix _ = b at c2
    have tb : top b.det = c'.det := by
      rw [← hb, det_mul, ← RingHom.map_det, ← RingHom.map_det, tl, det_diagonal, tp]; simp
    have h1 := cof.det_sub (tr c2 hM)
    have h2 := (mem_ann Φ hΦ).1 (span_le_ann Φ hΦ c2 hd)
    rw [← tb, ← tj, ← tj, ← map_sub]
    refine htop _ ?_
    convert add_mem (mul_mem_triv (hΦ (j (A.det * (W₀ * ∏ i, W i)) * E)) h1) (mul_mem_triv (hΦ (j (∏ i, ((r i)! : H)))) h2) using 1
    simp only [E, det_mul, ← RingHom.map_det, map_mul, map_sub]; ring

end Res

end ArtinSoluble.L.Vec
