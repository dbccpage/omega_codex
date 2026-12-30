import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointInvariantsBound

lemma two_unit {R : Type} [CommRing R] (p m : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h : (p : R) ^ m = 0) :
    ∃ u : R, u * 2 = 1 := by
  have hc : IsCoprime (2 : ℤ) ((p : ℤ) ^ m) := by
    apply IsCoprime.pow_right
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm h2)
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hc
  refine ⟨(a : R), ?_⟩
  have := congrArg (Int.cast : ℤ → R) hab
  push_cast at this
  rw [h, mul_zero, add_zero] at this
  exact this

lemma adM_of_apply_eq {n : ℕ} {A : Type} [CommRing A] {δ : Qb} (ρ : Rep n A) {g : G} (h : g δ = δ)
    (x : Matrix (Fin n) (Fin n) A) : adM δ ρ g x = (ρ g).val * x * (ρ g)⁻¹.val := by
  ext i j
  simp only [adM, if_pos h, Matrix.mul_apply, Finset.sum_mul, smul_eq_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

lemma adM_of_apply_ne {n : ℕ} {A : Type} [CommRing A] {δ : Qb} (ρ : Rep n A) {g : G} (h : g δ ≠ δ)
    (x : Matrix (Fin n) (Fin n) A) : adM δ ρ g x = -((ρ g).val * xᵀ * (ρ g)⁻¹.val) := by
  ext i j
  simp only [adM, if_neg h, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

lemma mem_gal_and_apply_eq_of_mem_gal_kF {δ : Qb} {F : Fld} {g : G} (hg : g ∈ Gal (kF δ F)) : g ∈ Gal F ∧ g δ = δ :=
  ⟨IntermediateField.fixingSubgroup_antitone le_sup_left hg,
   (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg δ
     ((le_sup_right : IntermediateField.adjoin ℚ {δ} ≤ kF δ F) (IntermediateField.mem_adjoin_simple_self ℚ δ))⟩

def TT {p : ℕ} [Fact p.Prime] {E : Cf p} (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) :
    Set (Matrix (Fin p) (Fin p) (OE E)) :=
  {X | ∃ g ∈ Gal (kF δ F), X = 1 - (r₀ g).val}

lemma span0 {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E} {r₀ r₁ : Rep p (OE S.E)}
    (h : Pts S x₀ x₁ r₀ r₁) (Y : Matrix (Fin p) (Fin p) (OE S.E)) :
    ∃ t ∈ Submodule.span (OE S.E) (TT S.δ S.F r₀), ∀ i j,
      2 * (p : OE S.E) ^ S.ν * Y i j - t i j ∈ Ideal.span {(p : OE S.E) ^ (2 * S.ν + 1)} := by
  classical
  set m0 := 2 * S.ν + 1 with hm0
  let A := S.B.R ⧸ Ideal.span {(p : S.B.R) ^ m0}
  let mk0 := Ideal.Quotient.mk (Ideal.span {(p : OE S.E) ^ m0})
  let φ : A →+* IntegersModPrimePow₃ S.E m0 := Ideal.Quotient.lift _ (mk0.comp (x₀ : S.B.R →+* OE S.E)) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  have hφ : ∀ b : S.B.R, φ (Ideal.Quotient.mk _ b) = mk0 (x₀ b) := fun b => rfl
  have hrb : ∀ g ∈ Gal S.F, ∀ i j, φ ((S.rb g).val i j) = mk0 ((r₀ g).val i j) := by
    intro g hg i j
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective ((S.r' g).val i j)
    have h0 := h.at0 g hg i j a ha
    have e : (S.rb g).val i j = Ideal.Quotient.factor (pa_add_le_span_pow p (2 * S.ν + 1) (2 * S.ν) S.𝔞) ((S.r' g).val i j) := rfl
    rw [e, ← ha, Ideal.Quotient.factor_mk, hφ]
    exact congrArg mk0 h0
  have surj : ∀ o : OE S.E, ∃ d, x₀ d = o := fun o => (h.onto o o rfl).imp fun d hd => hd.1
  let X : Matrix (Fin p) (Fin p) A := fun i j => Ideal.Quotient.mk _ (surj (Y i j)).choose
  have hX : ∀ i j, φ (X i j) = mk0 (Y i j) := fun i j => by
    simp only [X, hφ]; rw [(surj (Y i j)).choose_spec]
  have hsp := S.mod.span X
  have key : ∀ v ∈ Submodule.span A (InvolutionProjectors (Gal (kF S.δ S.F)) S.rb),
      ∃ t ∈ Submodule.span (OE S.E) (TT S.δ S.F r₀), ∀ i j, φ (2 * v i j) = mk0 (t i j) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, _, _, he⟩ := hv
      refine ⟨1 - (r₀ g).val, Submodule.subset_span ⟨g, hg, rfl⟩, fun i j => ?_⟩
      have e2 : (2 : A) * v i j = ((2 : A) • v) i j := rfl
      rw [e2, he, Matrix.sub_apply, map_sub, hrb g (mem_gal_and_apply_eq_of_mem_gal_kF hg).1 i j, Matrix.sub_apply, map_sub,
        Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    | zero => exact ⟨0, Submodule.zero_mem _, fun i j => by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨t, ht, htv⟩ := hv
      obtain ⟨t', ht', htw⟩ := hw
      exact ⟨t + t', Submodule.add_mem _ ht ht', fun i j => by
        rw [Matrix.add_apply, mul_add, map_add, htv, htw, Matrix.add_apply, map_add]⟩
    | smul c v _ hv =>
      obtain ⟨t, ht, htv⟩ := hv
      obtain ⟨c', hc'⟩ := Ideal.Quotient.mk_surjective (φ c)
      refine ⟨c' • t, Submodule.smul_mem _ _ ht, fun i j => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, mul_left_comm, map_mul, map_mul mk0,
        ← htv i j]
      exact congrArg (· * φ (2 * v i j)) hc'.symm
  obtain ⟨t, ht, htv⟩ := key _ hsp
  refine ⟨t, ht, fun i j => ?_⟩
  have e3 := htv i j
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, map_mul, map_mul, hX, map_pow, map_natCast,
    map_ofNat] at e3
  rw [← Ideal.Quotient.eq]
  rw [← e3, map_mul, map_mul, map_pow, map_natCast, map_ofNat]

lemma comm_span {S R : Type} [CommRing S] [CommRing R] {n : ℕ} (f : S →+* R) (T : Set (Matrix (Fin n) (Fin n) S))
    (x : Matrix (Fin n) (Fin n) R) (h : ∀ t ∈ T, t.map f * x = x * t.map f) :
    ∀ t ∈ Submodule.span S T, t.map f * x = x * t.map f := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem t ht => exact h t ht
  | zero => simp
  | add a b _ _ ha hb => rw [Matrix.map_add _ (map_add f), add_mul, mul_add, ha, hb]
  | smul c a _ ha =>
    have e : (c • a).map f = f c • a.map f := by
      ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [e, Matrix.smul_mul, Matrix.mul_smul, ha]

lemma core {R : Type} [CommRing R] {n : ℕ} (q u : R) (ν mm : ℕ) (hu : u * 2 = 1) (hq : q ^ mm = 0)
    (x P Pi : Matrix (Fin n) (Fin n) R) (hP : P * Pi = 1) (hmv : -(P * xᵀ * Pi) = x)
    (hdec : ∀ Y : Matrix (Fin n) (Fin n) R, ∃ t Z : Matrix (Fin n) (Fin n) R,
      ((2 : R) * q ^ ν) • Y = t + q ^ (2 * ν + 1) • Z ∧ t * x = x * t) : q ^ ν • x = 0 := by
  have hQ : ∀ j : ℕ, ∀ Y : Matrix (Fin n) (Fin n) R, ∃ W : Matrix (Fin n) (Fin n) R,
      q ^ ν • (x * Y - Y * x) = q ^ j • W := by
    intro j
    induction j with
    | zero => exact fun Y => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ j ih =>
      intro Y
      obtain ⟨t, Z, hY', htx⟩ := hdec Y
      have key : ((2 : R) * q ^ ν) • (x * Y - Y * x) = q ^ (2 * ν + 1) • (x * Z - Z * x) := by
        rw [smul_sub, ← Matrix.mul_smul, ← Matrix.smul_mul, hY', mul_add, add_mul, Matrix.mul_smul,
          Matrix.smul_mul, htx, smul_sub]
        abel
      obtain ⟨W, hW⟩ := ih Z
      refine ⟨(u * q ^ ν) • W, ?_⟩
      calc q ^ ν • (x * Y - Y * x)
          = u • (((2 : R) * q ^ ν) • (x * Y - Y * x)) := by
            rw [smul_smul, ← mul_assoc, hu, one_mul]
        _ = (u * q ^ (ν + 1)) • (q ^ ν • (x * Z - Z * x)) := by
            rw [key, smul_smul, smul_smul]; congr 1; ring
        _ = q ^ (j + 1) • ((u * q ^ ν) • W) := by
            rw [hW, smul_smul, smul_smul]; congr 1; ring
  set M := q ^ ν • x with hM
  have hcomm : ∀ Y : Matrix (Fin n) (Fin n) R, M * Y = Y * M := by
    intro Y
    obtain ⟨W, hW⟩ := hQ mm Y
    rw [hq, zero_smul, smul_sub, sub_eq_zero] at hW
    rw [hM, Matrix.smul_mul, Matrix.mul_smul, hW]
  obtain ⟨l, hl⟩ := Matrix.mem_range_scalar_of_commute_single (M := M) fun i j _ => (hcomm _).symm
  have e2 : -(P * Mᵀ * Pi) = M := by
    rw [hM, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, hmv]
  have hT : Mᵀ = M := by rw [← hl]; simp [Matrix.scalar_apply]
  have hRM : P * M * Pi = M := by
    rw [← hl, ← (Matrix.scalar_commute l (fun r' => Commute.all _ _) _).eq, Matrix.mul_assoc, hP, Matrix.mul_one]
  rw [hT, hRM] at e2
  have h2 : (2 : R) • M = 0 := by rw [two_smul]; nth_rewrite 1 [← e2]; exact neg_add_cancel M
  calc M = (u * 2) • M := by rw [hu, one_smul]
    _ = 0 := by rw [← smul_smul, h2, smul_zero]

end ArtinGaloisProofs.AdjointInvariantsBound
