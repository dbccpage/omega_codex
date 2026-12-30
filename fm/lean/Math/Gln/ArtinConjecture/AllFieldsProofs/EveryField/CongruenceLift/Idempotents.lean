import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftAlg
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
variable {n : ℕ} {R : Type} [CommRing R] {J J' : Ideal R}

def qm (J : Ideal R) : Mat n R →+* Mat n (R ⧸ J) := (Ideal.Quotient.mk J).mapMatrix

theorem quotientMatrix_eq_iff₂ {a b : Mat n R} : qm J a = qm J b ↔ ∀ i k, a i k - b i k ∈ J := by
  simp [qm, ← Matrix.ext_iff, Ideal.Quotient.eq]

theorem quotientMatrix_eq_mono (h : J ≤ J') {a b : Mat n R} (e : qm J a = qm J b) : qm J' a = qm J' b :=
  quotientMatrix_eq_iff₂.2 fun i k => h (quotientMatrix_eq_iff₂.1 e i k)

theorem matrixQuotientMap_surjective : Function.Surjective (qm (n := n) J) := fun a =>
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq Ideal.Quotient.mk_surjective _⟩

theorem mem_smul_top {m : Mat n R} : m ∈ (J • ⊤ : Submodule R (Mat n R)) ↔ ∀ i k, m i k ∈ J := by
  refine ⟨fun h i k => ?_, fun h => ?_⟩
  · revert i k
    refine Submodule.smul_induction_on h (fun r hr y _ i k => J.mul_mem_right _ hr) fun a b ha hb i k => ?_
    exact add_mem (ha i k) (hb i k)
  · rw [Matrix.matrix_eq_sum_single m]
    refine sum_mem fun i _ => sum_mem fun k _ => ?_
    rw [show Matrix.single i k (m i k) = m i k • Matrix.single i k (1 : R) by simp]
    exact Submodule.smul_mem_smul (h i k) trivial

theorem matrixQuotientMap_eq_zero_iff {m : Mat n R} : qm J m = 0 ↔ m ∈ (J • ⊤ : Submodule R (Mat n R)) := by
  rw [mem_smul_top, ← map_zero (qm J), quotientMatrix_eq_iff₂]; simp

theorem quotientMatrix_eq_of_congruent {a b : Mat n R} (h : Cong (J • ⊤) a b) : qm J a = qm J b := by
  obtain ⟨e, he, rfl⟩ := h; simp [matrixQuotientMap_eq_zero_iff.2 he]

theorem pow_entries (M : Mat n R) (h : ∀ i k, M i k ∈ J) : ∀ (N : ℕ) i k, (M ^ N) i k ∈ J ^ N
  | 0, i, k => by simp
  | N + 1, i, k => by
      rw [pow_succ M, Matrix.mul_apply, pow_succ J]
      exact sum_mem fun l _ => Ideal.mul_mem_mul (pow_entries M h N i l) (h l k)

theorem exists_idem [Finite R] (I : Ideal R) :
    ∃ e ∈ I, e * e = e ∧ ∀ N : ℕ, e ∈ I ^ N ∧ ∃ M, N ≤ M ∧ ∀ a ∈ I ^ M, ∃ b, a = b * e := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun N : ℕ => I ^ N
  wlog h : a < b generalizing a b
  · exact this b a hab.symm he.symm (by omega)
  have e1 : I ^ a = I ^ (a + 1) := le_antisymm (he.le.trans (Ideal.pow_le_pow_right h)) (Ideal.pow_le_pow_right (by omega))
  have st : ∀ m, I ^ a = I ^ (a + m) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, pow_succ, ← ih, ← pow_succ, ← e1]
  obtain ⟨e, hei, hs⟩ := (Ideal.isIdempotentElem_iff_of_fg (I ^ (a + 1)) (IsNoetherian.noetherian _)).1
    (show I ^ (a + 1) * I ^ (a + 1) = I ^ (a + 1) by rw [← pow_add, add_assoc a 1]; exact (st _).symm.trans e1)
  have hsp : ∀ x, x ∈ I ^ (a + 1) ↔ ∃ c, x = c * e := fun x => by
    rw [hs, Submodule.mem_span_singleton]; simp [eq_comm]
  have hme : e ∈ I ^ (a + 1) := (hsp e).2 ⟨1, by simp⟩
  refine ⟨e, Ideal.pow_le_self (by omega) hme, hei, fun N => ⟨?_, a + 1 + N, by omega, fun x hx =>
    (hsp x).1 (Ideal.pow_le_pow_right (by omega) hx)⟩⟩
  rw [← e1, st N] at hme
  exact Ideal.pow_le_pow_right (by omega) hme

theorem nilp {I : Ideal R} {e : R} (hei : e * e = e) (h : ∃ M, ∀ a ∈ I ^ M, ∃ b, a = b * e) {m : Mat n R}
    (hm : ∀ i k, m i k ∈ I) : IsNilpotent ((1 - e) • m) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M + 1, ?_⟩
  rw [smul_pow]
  refine Matrix.ext fun i k => ?_
  obtain ⟨b, hb⟩ := hM _ (Ideal.pow_le_pow_right (by omega) (pow_entries m hm (M + 1) i k))
  have : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hei, sub_self]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hb]
  rw [pow_succ, mul_assoc, show (1 - e) * (b * e) = b * ((1 - e) * e) by ring, this]; simp

structure Idem (I I' 𝔫 : Ideal R) (η θ : R) : Prop where
  ηI : η ∈ I
  ηI' : η ∈ I'
  θn : θ ∈ 𝔫
  θθ : θ * θ = θ
  ηη : η * η = η
  θη : θ * η = η
  θI : ∀ a ∈ I, θ * a ∈ I'
  nilI : ∀ m : Mat n R, (∀ i k, m i k ∈ I) → IsNilpotent ((1 - η) • m)
  isNilpotentCompl : ∀ m : Mat n R, (∀ i k, m i k ∈ 𝔫) → IsNilpotent ((1 - θ) • m)

theorem exists_idem' [Finite R] {I I' 𝔫 : Ideal R} (hIn : I ≤ 𝔫) (h : 𝔫 * I ≤ I') :
    ∃ η θ : R, Idem (n := n) I I' 𝔫 η θ := by
  obtain ⟨η, h1, h2, h3⟩ := exists_idem I
  obtain ⟨θ, t1, t2, t3⟩ := exists_idem 𝔫
  obtain ⟨M, -, hM⟩ := (t3 0).2
  obtain ⟨b, hb⟩ := hM η (Ideal.pow_right_mono hIn M (h3 M).1)
  obtain ⟨M', -, hM'⟩ := (h3 0).2
  exact ⟨η, θ, h1, h2 ▸ h (Ideal.mul_mem_mul (hIn h1) h1), t1, t2, h2,
    by rw [hb, mul_comm b, ← mul_assoc, t2], fun a ha => h (Ideal.mul_mem_mul t1 ha),
    fun m hm => nilp h2 ⟨M', hM'⟩ hm, fun m hm => nilp t2 ⟨M, hM⟩ hm⟩

variable {I I' 𝔫 : Ideal R} {η θ : R}

theorem cong_of (d : Idem (n := n) I I' 𝔫 η θ) (hJ : I' ≤ J) {a b u : Mat n R}
    (hq : qm J a = qm J b) (hb : qm 𝔫 b = 1) (hη : η • a = 0) (hu : ∀ i k, u i k ∈ I)
    (hν : (θ - η) • a = (θ - η) • ((1 + u) * b)) : Cong (J • ⊤) a b := by
  have hm : ∀ i k, (b - 1) i k ∈ 𝔫 := fun i k => by
    simpa using quotientMatrix_eq_iff₂.1 (hb.trans (map_one (qm 𝔫)).symm) i k
  obtain ⟨B, hB⟩ := (d.isNilpotentCompl _ hm).isUnit_one_add
  have eB : (1 - θ) • (B : Mat n R) = (1 - θ) • b := by
    rw [hB, smul_add, smul_smul, show (1 - θ) * (1 - θ) = 1 - θ by linear_combination d.θθ, smul_sub, add_sub_cancel]
  refine ⟨((1 - θ) • (a - b)) * ↑B⁻¹ + (θ - η) • u - η • 1, mem_smul_top.2 fun i k => ?_, ?_⟩
  · have hn : η ∈ J := hJ d.ηI'
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    refine sub_mem (add_mem (sum_mem fun l _ => J.mul_mem_right _ (J.mul_mem_left _ (quotientMatrix_eq_iff₂.1 hq i l))) ?_) (J.mul_mem_right _ hn)
    rw [sub_mul]
    exact sub_mem (hJ (d.θI _ (hu i k))) (J.mul_mem_right _ hn)
  · have hz : (1 - θ) • (a - b) * ↑B⁻¹ * b = (1 - θ) • (a - b) := by
      have h0 : (1 - θ) * (1 - θ) = 1 - θ := by linear_combination d.θθ
      calc (1 - θ) • (a - b) * ↑B⁻¹ * b = ((a - b) * ↑B⁻¹) * ((1 - θ) • b) := by rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
        _ = (1 - θ) • (a - b) := by rw [← eB, mul_smul_comm, mul_assoc, Units.inv_mul, mul_one]
    have hν' : (θ - η) • a = (θ - η) • b + (θ - η) • (u * b) := by rw [hν, add_mul, one_mul, smul_add]
    calc a = (1 - θ) • a + (θ - η) • a + η • a := by rw [← add_smul, ← add_smul]; simp
      _ = _ := by
        rw [hν', hη, add_mul, one_mul, sub_mul, add_mul, hz, smul_mul_assoc, smul_mul_assoc, one_mul]
        module

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.LiftAlg
