import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntegralWittVectors.Subring

namespace AbsoluteGrothendieck.WittFrames.IntegralWittVectors
noncomputable section
open WittVector

section Mat
variable {A : Type} [CommRing A] {h : ℕ}

def MatrixEntriesInSubring (T : Subring A) (M : Matrix (Fin h) (Fin h) A) : Prop := ∀ a b : Fin h, M a b ∈ T

theorem MatrixEntriesInSubring.mul {T : Subring A} {M N : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) (hN : MatrixEntriesInSubring T N) : MatrixEntriesInSubring T (M * N) :=
  fun a b => by rw [Matrix.mul_apply]; exact T.sum_mem fun c _ => T.mul_mem (hM a c) (hN c b)
theorem MatrixEntriesInSubring.add {T : Subring A} {M N : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) (hN : MatrixEntriesInSubring T N) : MatrixEntriesInSubring T (M + N) :=
  fun a b => T.add_mem (hM a b) (hN a b)
theorem MatrixEntriesInSubring.sub {T : Subring A} {M N : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) (hN : MatrixEntriesInSubring T N) : MatrixEntriesInSubring T (M - N) :=
  fun a b => T.sub_mem (hM a b) (hN a b)
theorem MatrixEntriesInSubring.smul {T : Subring A} {c : A} {M : Matrix (Fin h) (Fin h) A} (hc : c ∈ T) (hM : MatrixEntriesInSubring T M) :
    MatrixEntriesInSubring T (c • M) := fun a b => T.mul_mem hc (hM a b)
theorem MatrixEntriesInSubring.one (T : Subring A) : MatrixEntriesInSubring T (1 : Matrix (Fin h) (Fin h) A) := fun a b => by
  rw [Matrix.one_apply]; split_ifs
  · exact T.one_mem
  · exact T.zero_mem
theorem MatrixEntriesInSubring.lift {T : Subring A} {M : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) :
    ∃ N : Matrix (Fin h) (Fin h) T, T.subtype.mapMatrix N = M :=
  ⟨Matrix.of fun a b => ⟨M a b, hM a b⟩, rfl⟩
theorem MatrixEntriesInSubring.det {T : Subring A} {M : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) : M.det ∈ T := by
  obtain ⟨N, rfl⟩ := hM.lift
  rw [← RingHom.map_det]; exact N.det.2
theorem MatrixEntriesInSubring.adjugate {T : Subring A} {M : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) : MatrixEntriesInSubring T M.adjugate := by
  obtain ⟨N, rfl⟩ := hM.lift
  rw [← RingHom.map_adjugate]; exact fun a b => (N.adjugate a b).2
theorem MatrixEntriesInSubring.mono {T T' : Subring A} (hT : T ≤ T') {M : Matrix (Fin h) (Fin h) A} (hM : MatrixEntriesInSubring T M) : MatrixEntriesInSubring T' M :=
  fun a b => hT (hM a b)
end Mat

variable {p : ℕ} [Fact p.Prime]

section Lim
variable {K : Type} [CommRing K] {h : ℕ}

theorem matrix_MS_SN_congr_of_truncate_eq {S : Subring K} {ν : ℕ} {M N : Matrix (Fin h) (Fin h) (WittVector p K)}
    (hMN : M.map (truncate ν) = N.map (truncate ν)) : MatrixEntriesInSubring (WittSubringOfLowCoeffs p S ν) M ↔ MatrixEntriesInSubring (WittSubringOfLowCoeffs p S ν) N :=
  forall_congr' fun a => forall_congr' fun b => mem_wittSubringOfLowCoeffs_congr (congrFun (congrFun hMN a) b)

theorem matrix_MS_SW_iff_forall_MS_SN {S : Subring K} {M : Matrix (Fin h) (Fin h) (WittVector p K)} :
    MatrixEntriesInSubring (WittSubringOfCoeffs p S) M ↔ ∀ ν : ℕ, MatrixEntriesInSubring (WittSubringOfLowCoeffs p S ν) M :=
  ⟨fun hM ν => hM.mono (wittSubring_le_truncatedWittSubring S ν), fun hM a b => mem_wittSubringOfCoeffs_iff_forall_lowCoeffs.2 fun ν => hM ν a b⟩

theorem map_trunc_eq_iff (ν : ℕ) (M N : Matrix (Fin h) (Fin h) (WittVector p K)) :
    M.map (truncate ν) = N.map (truncate ν) ↔
      ∀ (a b : Fin h) (n : ℕ), n < ν → (M a b).coeff n = (N a b).coeff n :=
  ⟨fun H a b => (trunc_eq_iff ν _ _).1 (congrFun (congrFun H a) b),
    fun H => Matrix.ext fun a b => (trunc_eq_iff ν _ _).2 (H a b)⟩

theorem trunc_mul_left (ν : ℕ) (G : Matrix (Fin h) (Fin h) (WittVector p K))
    {M N : Matrix (Fin h) (Fin h) (WittVector p K)} (H : M.map (truncate ν) = N.map (truncate ν)) :
    (G * M).map (truncate ν) = (G * N).map (truncate ν) := by
  rw [Matrix.map_mul, Matrix.map_mul, H]

theorem det_coeff_zero_congr {ν : ℕ} {M N : Matrix (Fin h) (Fin h) (WittVector p K)}
    (H : M.map (truncate (ν + 1)) = N.map (truncate (ν + 1))) : M.det.coeff 0 = N.det.coeff 0 := by
  refine (trunc_eq_iff (ν + 1) _ _).1 ?_ 0 (Nat.succ_pos ν)
  rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, H]

theorem det_coeff_zero (M : Matrix (Fin h) (Fin h) (WittVector p K)) :
    M.det.coeff 0 = (M.map (constantCoeff : WittVector p K →+* K)).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

theorem exists_lim (P : ℕ → Matrix (Fin h) (Fin h) (WittVector p K) → Prop)
    (f₁ : Matrix (Fin h) (Fin h) (WittVector p K)) (h1 : P 1 f₁)
    (hs : ∀ (ν : ℕ) (f : Matrix (Fin h) (Fin h) (WittVector p K)), P (ν + 1) f →
      ∃ f' : Matrix (Fin h) (Fin h) (WittVector p K), P (ν + 2) f' ∧
        f'.map (truncate (ν + 1)) = f.map (truncate (ν + 1))) :
    ∃ f : Matrix (Fin h) (Fin h) (WittVector p K), f.map (truncate 1) = f₁.map (truncate 1) ∧ ∀ ν : ℕ,
      ∃ f' : Matrix (Fin h) (Fin h) (WittVector p K), P (ν + 1) f' ∧
        f.map (truncate (ν + 1)) = f'.map (truncate (ν + 1)) := by
  choose! s hs1 hs2 using hs
  let F : ℕ → Matrix (Fin h) (Fin h) (WittVector p K) := fun n => Nat.rec f₁ (fun ν f => s ν f) n
  have hP : ∀ ν : ℕ, P (ν + 1) (F ν) := fun ν => by
    induction ν with
    | zero => exact h1
    | succ n ih => exact hs1 n _ ih
  have hc : ∀ (a b : Fin h) (n d : ℕ), (F (n + d) a b).coeff n = (F n a b).coeff n := fun a b n d => by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← ih]
      exact (map_trunc_eq_iff _ _ _).1 (hs2 (n + d) _ (hP (n + d))) a b n (by omega)
  have key : ∀ ν : ℕ, (Matrix.of fun a b => WittVector.mk p fun n => (F n a b).coeff n).map (truncate (ν + 1))
      = (F ν).map (truncate (ν + 1)) := fun ν => by
    refine (map_trunc_eq_iff _ _ _).2 fun a b n hn => ?_
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, ν = n + d := ⟨ν - n, by omega⟩
    rw [hc]; rfl
  exact ⟨_, key 0, fun ν => ⟨F ν, hP ν, key ν⟩⟩
end Lim

theorem exists_inv {K : Type} [Field K] [CharP K p] {h : ℕ} (M : Matrix (Fin h) (Fin h) (WittVector p K))
    (hM : M.det.coeff 0 ≠ 0) : ∃ N : Matrix (Fin h) (Fin h) (WittVector p K), M * N = 1 :=
  ⟨M⁻¹, Matrix.mul_nonsing_inv M (isUnit_of_coeff_zero_ne_zero _ hM)⟩

section Norm
variable (K : Type) [NormedField K] [IsUltrametricDist K]

def OO : Subring K where
  carrier := {x : K | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by show ‖(1 : K)‖ ≤ 1; rw [norm_one]
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by show ‖(0 : K)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' := fun {a} ha => by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha

variable {K}
theorem mem_integers_iff_norm_le_one₄ {x : K} : x ∈ OO K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem pow_mem_integers_iff {x : K} {q : ℕ} (hq : q ≠ 0) : x ^ q ∈ OO K ↔ x ∈ OO K := by
  rw [mem_integers_iff_norm_le_one₄, mem_integers_iff_norm_le_one₄, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hq]

theorem isIntegralWittMatrix_iff {h : ℕ} {M : Matrix (Fin h) (Fin h) (WittVector p K)} : IsIntegralWittMatrix p M ↔ MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) M :=
  forall_congr' fun _ => forall_congr' fun _ => (mem_wittSubringOfCoeffs (S := OO K)).symm

theorem intF_iff {h : ℕ} {M : Matrix (Fin h) (Fin h) K} : IsIntegralMatrix M ↔ MatrixEntriesInSubring (OO K) M := Iff.rfl

theorem sat [CharP K p] [PerfectRing K p] (η : ℕ → WittVector p K) (hη : ∀ j : ℕ, η j ∈ WittSubringOfCoeffs p (OO K))
    (hl : Filter.Tendsto (fun j : ℕ => ‖(η j).coeff 0‖) Filter.atTop (nhds 1)) (x : WittVector p K)
    (hx : ∀ᶠ j : ℕ in Filter.atTop, η j * x ∈ WittSubringOfCoeffs p (OO K)) : x ∈ WittSubringOfCoeffs p (OO K) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_wittSubringOfCoeffs_iff_forall_lowCoeffs.2 fun ν => ?_
  induction ν generalizing x with
  | zero => exact mem_wittSubringOfLowCoeffs.2 fun n hn => absurd hn (Nat.not_lt_zero n)
  | succ ν ih =>
    have h0 : ‖x.coeff 0‖ ≤ 1 := by
      have := le_of_tendsto (hl.mul_const ‖x.coeff 0‖) (hx.mono fun j hj => by
        have := mem_wittSubringOfCoeffs.1 hj 0
        rwa [mul_coeff_zero, mem_integers_iff_norm_le_one₄, norm_mul] at this)
      rwa [one_mul] at this
    have ht : teichmuller p (x.coeff 0) ∈ WittSubringOfCoeffs p (OO K) := teichmuller_mem_wittSubringOfCoeffs h0
    obtain ⟨z, hz⟩ := exists_ppow_mul 1 (x - teichmuller p (x.coeff 0)) fun n hn => by
      obtain rfl : n = 0 := by omega
      show constantCoeff (x - teichmuller p (x.coeff 0)) = 0
      rw [map_sub]; exact sub_self _
    have hzν : z ∈ WittSubringOfLowCoeffs p (OO K) ν := ih z (hx.mono fun j hj => mem_wittSubringOfCoeffs.2 fun n => by
      have h1 : (p : WittVector p K) ^ 1 * (η j * z) ∈ WittSubringOfCoeffs p (OO K) := by
        rw [mul_left_comm, ← hz, mul_sub]
        exact sub_mem hj (mul_mem (hη j) ht)
      have h2 := mem_wittSubringOfCoeffs.1 h1 (n + 1)
      rwa [ppow_mul_coeff, pow_mem_integers_iff (pow_ne_zero 1 hp)] at h2)
    have hxe : x = teichmuller p (x.coeff 0) + (p : WittVector p K) ^ 1 * z := by rw [← hz, add_sub_cancel]
    rw [hxe]
    refine add_mem (wittSubring_le_truncatedWittSubring _ _ ht) (mem_wittSubringOfLowCoeffs.2 fun n hn => ?_)
    rcases n with _ | n
    · rw [ppow_mul_coeff_low 1 z 0 Nat.one_pos]; exact zero_mem _
    · rw [ppow_mul_coeff]; exact pow_mem (mem_wittSubringOfLowCoeffs.1 hzν n (by omega)) _

theorem integral_matrix_of_eventually_smul [CharP K p] [PerfectRing K p] {h : ℕ} (η : ℕ → WittVector p K) (hη : ∀ j : ℕ, η j ∈ WittSubringOfCoeffs p (OO K))
    (hl : Filter.Tendsto (fun j : ℕ => ‖(η j).coeff 0‖) Filter.atTop (nhds 1))
    (M : Matrix (Fin h) (Fin h) (WittVector p K))
    (hx : ∀ᶠ j : ℕ in Filter.atTop, MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) (η j • M)) : MatrixEntriesInSubring (WittSubringOfCoeffs p (OO K)) M :=
  fun a b => sat η hη hl (M a b) (hx.mono fun _ hj => hj a b)

end Norm
end
end AbsoluteGrothendieck.WittFrames.IntegralWittVectors
