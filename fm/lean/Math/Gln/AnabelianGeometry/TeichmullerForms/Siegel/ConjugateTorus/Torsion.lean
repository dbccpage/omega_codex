import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Isomorphism
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Conjugate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
open Matrix Prym Galois
open AbelianUniformBounds (ProfiniteIntegerRing)

variable {n : Type} [Fintype n] {N : ℕ}

def Takes (u : Matrix n n ProfiniteIntegerRing) (N : ℕ) (y y' : n → ℤ) : Prop :=
  ∀ i, (N : ProfiniteIntegerRing) ∣ (u *ᵥ fun j => (y j : ProfiniteIntegerRing)) i - y' i

section takes
variable {u v : Matrix n n ProfiniteIntegerRing} {y y' y'' : n → ℤ}

theorem takes_of_congr {U : Matrix n n ℤ} (h : Congr N u (ofInt ProfiniteIntegerRing U)) (y : n → ℤ) : Takes u N y (U *ᵥ y) :=
  fun i => by
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun j _ => (h i j).mul_right _

theorem Takes.exists_eq (h : Takes u N y y') (h' : Takes u N y y'') : ∃ l, y' = y'' + N • l := by
  choose l hl using fun i => dvd_intCast_sub_iff.1 (sub_sub_sub_cancel_left (G := ProfiniteIntegerRing) .. ▸ (h' i).sub (h i))
  exact ⟨l, funext fun i => by simp [← hl]⟩

theorem Takes.inverse [DecidableEq n] (h : Takes u N y y') (hv : v * u = 1) : Takes v N y' y := fun i => by
  have : (N : ProfiniteIntegerRing) ∣ (v *ᵥ ((u *ᵥ fun j => (y j : ProfiniteIntegerRing)) - fun j => (y' j : ProfiniteIntegerRing))) i :=
    Finset.dvd_sum fun j _ => (h j).mul_left _
  rw [mulVec_sub, mulVec_mulVec, hv, one_mulVec] at this
  exact dvd_sub_comm.1 this

theorem dvd_of_dvd_toPadic {p r : ℕ} [hp : Fact p.Prime] {x : ProfiniteIntegerRing} (h : (p : ℤ_[p]) ^ r ∣ toPadic p x) :
    ((p ^ r : ℕ) : ProfiniteIntegerRing) ∣ x := by
  obtain ⟨k, hk⟩ := exists_int x (pow_pos hp.out.pos r)
  have h₁ := map_dvd (toPadic p) hk
  rw [map_natCast, map_sub, map_intCast, Nat.cast_pow, dvd_sub_right h, PadicInt.pow_p_dvd_int_iff] at h₁
  refine (dvd_sub_left ?_).1 hk
  simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using intCast_dvd_iff.2 h₁

end takes

variable {σ : ℂ ≃+* ℂ} {τ τ' : Matrix n n ℂ} {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing} {y y' z z' : n ⊕ n → ℤ}

theorem map_e_pairing (hu : Scales (cyclotomic σ) u) (hN : 0 < N) (hy : Takes u N y y') (hz : Takes u N z z') :
    σ (e ((pairing y z : ℤ) / N)) = e ((pairing y' z' : ℤ) / N) := by
  obtain ⟨k, hk⟩ := exists_int (cyclotomic σ) hN
  have cast (y z : n ⊕ n → ℤ) : ((pairing y z : ℤ) : ProfiniteIntegerRing) = pairing (fun j => (y j : ProfiniteIntegerRing)) fun j => (z j : ProfiniteIntegerRing) :=
    Theta.map_pairing (Int.castRingHom ProfiniteIntegerRing) y z
  rw [map_e_div ((cyclotomic_spec hN).2 hk), e_div_eq_iff hN, ← dvd_intCast_sub_iff, Int.cast_mul,
    ← dvd_add_right (hk.mul_right ((pairing y z : ℤ) : ProfiniteIntegerRing)), sub_mul, sub_add_sub_cancel, cast, cast, ← hu,
    pairing, pairing, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [sub_sub_sub_comm]
  exact (dvd_mul_sub_mul (hy _) (hz _)).sub (dvd_mul_sub_mul (hy _) (hz _))

theorem halfTheta_torsion (hτ : τ.IsSymm) (hN : 0 < N) (y : n ⊕ n → ℤ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ c : n ⊕ n → ℤ,
    halfTheta τ c (torsion τ N y) = κ * (e ((pairing c y : ℤ) / (2 * N : ℕ)) *
      ratTheta τ fun i => ((4 • y + N • c : n ⊕ n → ℤ) i : ℚ) / (2 * N : ℕ)) := by
  refine (halfTheta_period hτ fun i => y i / N).imp fun κ h => ⟨h.1, fun c => ?_⟩
  rw [torsion_eq, h.2, ratTheta]
  refine congrArg (κ * ·) (congrArg₂ (e · * realTheta τ ·) ?_ (funext fun i => ?_))
  · simp only [pairing]
    push_cast
    simp only [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring

variable [DecidableEq n]

section families
variable {J : Type} {c c' : J → n ⊕ n → ℤ} (h : IsConjugate σ τ τ' u) (hc : ∀ j, Takes u 8 (c j) (c' j))
  (hf' : IsThetaEmbedding τ' 4 fun j => halfTheta τ' (c' j))
include h hc hf'

theorem carries_torsion (hN : 0 < N) (hy : Takes u N y y') :
    Carries σ (fun j => halfTheta τ (c j)) (fun j => halfTheta τ' (c' j)) (torsion τ N y) (torsion τ' N y') := by
  have h2 : 0 < 2 * N := by positivity
  obtain ⟨U, hU⟩ : ∃ U, Congr (2 * (2 * N) ^ 2) u (ofInt ProfiniteIntegerRing U) :=
    (exists_represents u).elim fun U k => ⟨_, k _ (by positivity)⟩
  obtain ⟨l, rfl⟩ := hy.exists_eq (takes_of_congr (hU.of_dvd ⟨8 * N, by ring⟩) y)
  refine Carries.congr_right ?_ hf' (mk_torsion_add τ' hN _ l).symm
  obtain ⟨κ, -, hκ⟩ := h.eq
  obtain ⟨r, -, hr⟩ := halfTheta_torsion h.source.1 hN y
  obtain ⟨r', h0, hr'⟩ := halfTheta_torsion h.target.1 hN (U *ᵥ y)
  refine ⟨σ r * κ / r', fun j => ?_⟩
  obtain ⟨l, hl⟩ := (hc j).exists_eq (takes_of_congr (hU.of_dvd ⟨N ^ 2, by ring⟩) _)
  have H := takes_of_congr (hU.of_dvd (M := 2 * N) ⟨4 * N, by ring⟩)
  dsimp only
  rw [hl, halfTheta_add h.target, hr, hr', map_mul, map_mul, map_e_pairing h.scales h2 (H _) (H _), hκ,
    adelicTheta_eq _ h2 _ hU, mulVec_add, mulVec_smul, mulVec_smul, ← mul_assoc _ r', div_mul_cancel₀ _ h0,
    mul_left_comm _ κ, mul_assoc]

theorem exists_carries_torsion (N : ℕ) (hN : 0 < N) : ∃ φ : (n ⊕ n → ℤ) →+ n → ℂ, ∀ y,
    Carries σ (fun j => halfTheta τ (c j)) (fun j => halfTheta τ' (c' j)) (torsion τ N y) (φ y) :=
  let ⟨U, hU⟩ := exists_represents u
  ⟨(torsion τ' N).comp (U N).mulVecLin.toAddMonoidHom, fun y =>
    carries_torsion h hc hf' hN (takes_of_congr (hU N hN) y)⟩

end families

theorem exists_isConjugation (h : IsConjugate σ τ τ' u) :
    ∃ Φ : Torus τ ≃+ Torus τ', IsConjugation σ Φ ∧ ∀ (p : ℕ) [Fact p.Prime], HasTateMatrix Φ (u.map (toPadic p)) := by
  obtain ⟨v, hvu, huv, h'⟩ := h.exists_inverse
  obtain ⟨U, hU⟩ := exists_represents u
  obtain ⟨V, hV⟩ := exists_represents v
  let c := Sum.elim representative fun b => V 8 *ᵥ representative b
  let c' := Sum.elim (fun b => U 8 *ᵥ representative b) representative
  have hc : ∀ j, Takes u 8 (c j) (c' j)
    | .inl _ => takes_of_congr (hU 8 (by simp)) _
    | .inr _ => (takes_of_congr (hV 8 (by simp)) _).inverse huv
  have hf := isThetaEmbedding_halfTheta h.source (c := c) .inl fun _ => rfl
  have hf' := isThetaEmbedding_halfTheta h.target (c := c') .inr fun _ => rfl
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv h.source h.target hf hf' (exists_carries_torsion h hc hf')
    (exists_carries_torsion h' (fun j => (hc j).inverse hvu) hf)
  refine ⟨Φ, ⟨4, _, inferInstance, _, _, four_pos, hf, hf', fun z z' => (hΦ z z').1⟩, fun p hp r y y' hy => ?_⟩
  rw [hΦ, ← Nat.cast_pow]
  refine carries_torsion h hc hf' (pow_pos hp.out.pos r) fun i => dvd_of_dvd_toPadic ?_
  simpa only [map_sub, map_intCast, RingHom.map_mulVec, Function.comp_def] using hy i

end MainClauses.AnabelianReciprocity.Forms.Siegel.ConjugateTorus
