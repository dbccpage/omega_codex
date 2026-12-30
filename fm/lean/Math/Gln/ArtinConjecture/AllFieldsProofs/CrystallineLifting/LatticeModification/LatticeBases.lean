import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.LatticeModification.Bounds

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂
open scoped TensorProduct Matrix

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} {s₁ : Γ p}

abbrev M2 (R : Type) := Matrix (Fin 2) (Fin 2) R

variable (K) in
def tk (n : ℤ) : K ⊗[ℤ_[p]] BdR p := 1 ⊗ₜ tt p n

theorem tPowTensor_mem_filtration (n : ℤ) : tk K n ∈ F K n := tmul_mem_F 1 (leadingTerm_tt_one n).mem

theorem tk_neg_mul_tk (n : ℤ) : tk K (-n) * tk K n = 1 := by
  rw [tk, tk, Algebra.TensorProduct.tmul_mul_tmul, one_mul, tt_neg]; rfl

theorem tk_add_eq_mul (n m : ℤ) : tk K (n + m) = tk K n * tk K m := by
  rw [tk, tk, tk, Algebra.TensorProduct.tmul_mul_tmul, one_mul, tt_add]

theorem component_one_tPowTensor (n : ℤ) : co K 1 (tk K n) = tt p n := by simp [tk, co_tmul]

theorem exists_mul_eq_one_bdR {x : BdR p} (h : x ≠ 0) : ∃ y, y * x = 1 := by
  obtain ⟨n, Ω, a, b⟩ := exists_hasLeadingTerm_ne_zero h
  exact ⟨_, (a.inv b).choose_spec.1⟩

theorem eventually_tPowTensor_mul_mem_filtration_zero (q : Quad K s₁) (x : K ⊗[ℤ_[p]] BdR p) : ∀ᶠ a : ℕ in atTop, tk K a * x ∈ F K 0 := by
  obtain ⟨a, ha⟩ := exists_fil (co K 1 x)
  obtain ⟨b, hb⟩ := exists_fil (co K s₁ x)
  filter_upwards [eventually_ge_atTop (max a b)] with n hn
  refine q.mem_F ?_ ?_
  · rw [map_mul]; exact fil_le (fil_mul (co_F (tPowTensor_mem_filtration (n : ℤ)) 1) ha) (by omega)
  · rw [map_mul]; exact fil_le (fil_mul (co_F (tPowTensor_mem_filtration (n : ℤ)) s₁) hb) (by omega)

theorem exists_inverse (q : Quad K s₁) (B : M2 (K ⊗[ℤ_[p]] BdR p)) (B' : M2 (ArtinSoluble.P.BdRScalarExtension p))
    (h : B.map (J K) * B' = 1) : ∃ Bt' : M2 (K ⊗[ℤ_[p]] BdR p), B * Bt' = 1 ∧ Bt' * B = 1 ∧ Bt'.map (J K) = B' := by
  have hu : J K B.det * B'.det = 1 := by
    rw [AlgHom.map_det, ← Matrix.det_mul, show (J K).mapMatrix B * B' = 1 from h, Matrix.det_one]
  have hne : ∀ s, co K s B.det ≠ 0 := fun s e => by
    have := congrArg (cp s) hu
    rw [map_mul, ← co_apply, e, zero_mul, map_one] at this
    exact zero_ne_one this
  obtain ⟨a, ha⟩ := exists_mul_eq_one_bdR (hne 1)
  obtain ⟨c, hc⟩ := exists_mul_eq_one_bdR (hne s₁)
  obtain ⟨k, hk⟩ := exists_fil a
  obtain ⟨l, hl⟩ := exists_fil c
  obtain ⟨x, -, hx, hx'⟩ := q.surj (fil_le hk (show -((max k l : ℕ) : ℤ) ≤ -(k : ℤ) by omega))
    (fil_le hl (show -((max k l : ℕ) : ℤ) ≤ -(l : ℤ) by omega))
  have hd : IsUnit B.det := IsUnit.of_mul_eq_one_right x <| q.ext
    (by rw [map_mul, hx, map_one, ha]) (by rw [map_mul, hx', map_one, hc])
  refine ⟨B⁻¹, Matrix.mul_nonsing_inv _ hd, Matrix.nonsing_inv_mul _ hd, ?_⟩
  have e : (B⁻¹).map (J K) * B.map (J K) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hd, Matrix.map_one _ (map_zero _) (map_one _)]
  exact left_inv_eq_right_inv e h

theorem fil_prod {A B : M2 (BdR p)} (hA : ∀ i j, A i j ∈ Fil p 0) (hB : ∀ i j, B i j ∈ Fil p 0) (i j : Fin 2) :
    (A * B) i j ∈ Fil p 0 := by
  rw [Matrix.mul_apply]; exact sum_mem fun l _ => fil_zero_mul_mem (hA i l) (hB l j)

theorem one_mem_fil_zero : (1 : BdR p) ∈ Fil p 0 := by simpa using p_pow_mem (p := p) 0

set_option maxHeartbeats 1600000 in
theorem build (q : Quad K s₁) (k : ℤ) (hk : 0 ≤ k) (y₀ : BdR p)
    (hl1 : ∀ m β : ℕ, 1 ≤ m → ∃ c : ℕ, ∀ (P P' η : M2 (K ⊗[ℤ_[p]] BdR p)) (j : ℕ),
      (∀ i l, P i l ∈ F K 0 ∧ P' i l ∈ F K 0 ∧ η i l ∈ F K 0) →
      P' * P = tk K m • (1 : M2 (K ⊗[ℤ_[p]] BdR p)) →
      (∀ i l, (p : K ⊗[ℤ_[p]] BdR p) ^ β * P i l ∈ IntegralPlusFiltrationSubmodule K (3 * m) ∧
        (p : K ⊗[ℤ_[p]] BdR p) ^ β * P' i l ∈ IntegralPlusFiltrationSubmodule K (3 * m)) →
      c < j → (∀ i l, ∃ y ∈ IntegralPlusFiltrationSubmodule K (3 * m), η i l = (p : K ⊗[ℤ_[p]] BdR p) ^ j * y) →
      ∃ X : M2 (K ⊗[ℤ_[p]] BdR p),
        (∀ i l, ∃ y ∈ BB K, X i l = (p : K ⊗[ℤ_[p]] BdR p) ^ (j - c) * y) ∧
        (∀ i l, (1 + tk K (-(m : ℤ)) • X) i l ∈ BeTensorSubmodule K) ∧
        (∃ A', (∀ i l, A' i l ∈ BeTensorSubmodule K) ∧ (1 + tk K (-(m : ℤ)) • X) * A' = 1) ∧
        (∀ i l, (tk K (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tk K (-(m : ℤ)) • X))) i l ∈ F K 0) ∧
        ∃ Q' : M2 (K ⊗[ℤ_[p]] BdR p), (∀ i l, Q' i l ∈ F K 0) ∧
          tk K (-(m : ℤ)) • (P * (1 + η) * P' * (1 + tk K (-(m : ℤ)) • X)) * Q' = 1)
    (Binf : M2 (ArtinSoluble.P.BdRScalarExtension p)) (hee : ∀ i j, Binf i j ∈ ee p)
    (hinv : ∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ Binf * B' = 1)
    (hK : ∀ i j, ∃ x, J K x = Binf i j)
    (h0 : ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ Binf.map (cp 1) * M' = 1)
    (h0' : ∀ i j, Binf.map (cp 1) i j ∈ Fil p 0)
    (U : M2 (BdR p)) (hU : ∀ i j, U i j ∈ Fil p 0) (U' : M2 (BdR p)) (hU' : ∀ i j, U' i j ∈ Fil p 0) (hUU : U * U' = 1)
    (h1 : Binf.map (cp s₁) = !![tt p k, -(tt p (-k) * y₀); 0, tt p (-k)] * U) :
    ∃ (c₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (y : BdR p) (j : ℕ), c₀ < j →
      (∃ (a : Ainf p) (d : BdR p), d ∈ Fil p (4 * k) ∧ y - y₀ = (p : BdR p) ^ j * ai a + d) →
      ∃ B : M2 (ArtinSoluble.P.BdRScalarExtension p),
        (∀ i j, B i j ∈ ee p) ∧ (∃ B' : M2 (ArtinSoluble.P.BdRScalarExtension p), (∀ i j, B' i j ∈ ee p) ∧ B * B' = 1) ∧
        (∀ i j, ∃ x, J K x = B i j) ∧
        ((∀ i j, B.map (cp 1) i j ∈ Fil p 0) ∧
          ∃ M' : M2 (BdR p), (∀ i j, M' i j ∈ Fil p 0) ∧ B.map (cp 1) * M' = 1) ∧
        (∃ V : M2 (BdR p), ((∀ i j, V i j ∈ Fil p 0) ∧
          ∃ V' : M2 (BdR p), (∀ i j, V' i j ∈ Fil p 0) ∧ V * V' = 1) ∧
          B.map (cp s₁) = !![tt p k, -(tt p (-k) * y); 0, tt p (-k)] * V) ∧
        ∃ D : M2 (BdR p), (∀ i j, D i j ∈ Fil p 0) ∧ B.map (cp 1) = Binf.map (cp 1) * (1 + D) ∧
          ∀ i l Ω, HasLeadingTerm₂ 0 (D i l) Ω → ‖Ω‖ ≤ C * ‖(p : ℂ_[p])‖ ^ j := by
  choose Bt hBt using hK
  let Bm : M2 (K ⊗[ℤ_[p]] BdR p) := Matrix.of Bt
  have eB : Bm.map (J K) = Binf := Matrix.ext hBt
  obtain ⟨Bi, hBi, hBB⟩ := hinv
  obtain ⟨Bm', e1, e2, e3⟩ := exists_inverse q Bm Bi (by rw [eB, hBB])
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (Filter.eventually_all.2 fun i : Fin 2 => Filter.eventually_all.2 fun l : Fin 2 =>
    (eventually_tPowTensor_mul_mem_filtration_zero q (Bm i l)).and (eventually_tPowTensor_mul_mem_filtration_zero q (Bm' i l)))
  have ha' := fun i l => ha (a + 1) (by omega) i l
  generalize hA : a + 1 = A at ha'
  let P := tk K A • Bm'
  let P' := tk K A • Bm
  let m := A + A
  have hP : ∀ i l, P i l ∈ F K 0 ∧ P' i l ∈ F K 0 := fun i l => ⟨(ha' i l).2, (ha' i l).1⟩
  have hPP : P' * P = tk K m • (1 : M2 (K ⊗[ℤ_[p]] BdR p)) := by
    simp only [P, P', m, smul_mul_assoc, mul_smul_comm, e1, smul_smul, Nat.cast_add, tk_add_eq_mul]
  obtain ⟨β, hβ⟩ := (Filter.eventually_all.2 fun i : Fin 2 => Filter.eventually_all.2 fun l : Fin 2 =>
    (show ∀ᶠ β : ℕ in atTop, (p : K ⊗[ℤ_[p]] BdR p) ^ β * P i l ∈ IntegralPlusFiltrationSubmodule K (3 * m) ∧
        (p : K ⊗[ℤ_[p]] BdR p) ^ β * P' i l ∈ IntegralPlusFiltrationSubmodule K (3 * m) from by
      obtain ⟨b, hb⟩ := exists_bounded_denominator (hP i l).1 (3 * m)
      obtain ⟨b', hb'⟩ := exists_bounded_denominator (hP i l).2 (3 * m)
      push_cast at hb hb'
      filter_upwards [eventually_ge_atTop (max b b')] with n hn
      exact ⟨prime_pow_mul_mem_integralPlusFiltrationSubmodule_of_le hb (le_trans (le_max_left _ _) hn), prime_pow_mul_mem_integralPlusFiltrationSubmodule_of_le hb' (le_trans (le_max_right _ _) hn)⟩)).exists
  obtain ⟨c, hc⟩ := hl1 m β (by omega)
  obtain ⟨d₀, z₀, hsplit⟩ := q.split
  obtain ⟨γ, hγ⟩ := splitting_bounded_denominator d₀ z₀ (3 * m)
  push_cast at hγ
  obtain ⟨γb, hγb⟩ := exists_bounded_denominator_component_one (K := K) q.fd (m + 1)
  obtain ⟨C, hC, hlead⟩ := lead_bound (p := p) m
  have hp0 : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out (p := p.Prime)).ne_zero)
  refine ⟨c + γ, C / ‖(p : ℂ_[p])‖ ^ (γb + (c + γ)), by positivity, fun y j hj => ?_⟩
  rintro ⟨r, d, hd, hy⟩
  let e : K ⊗[ℤ_[p]] BdR p := (d₀ * z₀) ⊗ₜ ai (σA s₁⁻¹ r) - d₀ ⊗ₜ (al (z₀ : Qp p) * ai (σA s₁⁻¹ r))
  have heF : e ∈ F K 0 :=
    sub_mem (tmul_mem_F _ (ai_mem _)) (tmul_mem_F _ (fil_zero_mul_mem (algebraic_mem_fil_zero _) (ai_mem _)))
  let η : M2 (K ⊗[ℤ_[p]] BdR p) := !![0, (p : K ⊗[ℤ_[p]] BdR p) ^ j * e; 0, 0]
  have hη : ∀ i l, η i l ∈ F K 0 := by
    intro i l; fin_cases i <;> fin_cases l <;> first | exact zero_mem _ | skip
    change (p : K ⊗[ℤ_[p]] BdR p) ^ j * e ∈ F K 0
    rw [p_pow_smul]; exact Submodule.smul_mem _ _ heF
  have hη' : ∀ i l, ∃ v ∈ IntegralPlusFiltrationSubmodule K (3 * (m : ℤ)), η i l = (p : K ⊗[ℤ_[p]] BdR p) ^ (j - γ) * v := by
    intro i l; fin_cases i <;> fin_cases l <;> first | exact ⟨0, zero_mem _, (mul_zero _).symm⟩ | skip
    refine ⟨_, hγ (σA s₁⁻¹ r), ?_⟩
    change (p : K ⊗[ℤ_[p]] BdR p) ^ j * e = _
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : γ ≤ j)]
  obtain ⟨X, hX, hN, ⟨N', hN', hNN⟩, hM, Q, hQ, hMQ⟩ :=
    hc P P' η (j - γ) (fun i l => ⟨(hP i l).1, (hP i l).2, hη i l⟩) hPP hβ (by omega) hη'
  set N := 1 + tk K (-(m : ℤ)) • X with hNdef
  have hsc : tk K (-(m : ℤ)) • (P * (1 + η) * P' * N) = Bm' * (1 + η) * Bm * N := by
    simp only [P, P', smul_mul_assoc, mul_smul_comm, smul_smul, ← tk_add_eq_mul]
    rw [show (-(m : ℤ) + ((A : ℤ) + A)) = 0 by simp [m]]
    simp [tk, ← Algebra.TensorProduct.one_def]
  rw [hsc] at hM hMQ
  set M₀ := Bm' * (1 + η) * Bm * N with hM₀
  have hBM : Bm * M₀ = (1 + η) * (Bm * N) := by
    simp only [hM₀, ← Matrix.mul_assoc, e1, Matrix.one_mul]
  let B := (Bm * N).map (J K)
  have eco : ∀ s, B.map (cp s) = Binf.map (cp s) * N.map (co K s) := fun s => by
    rw [← eB]
    simp only [B, Matrix.map_map]
    exact Matrix.map_mul (f := co K s)
  have eco' : ∀ s, Binf.map (cp s) * M₀.map (co K s) = (1 + η).map (co K s) * B.map (cp s) := fun s => by
    have := congrArg (fun Z : M2 (K ⊗[ℤ_[p]] BdR p) => Z.map (co K s)) hBM
    simp only [Matrix.map_mul] at this
    rw [eco, ← eB, Matrix.map_map]
    exact this
  have eη1 : (1 + η).map (co K 1) = (1 : M2 (BdR p)) := by
    have he : co K 1 ((p : K ⊗[ℤ_[p]] BdR p) ^ j * e) = 0 := by
      rw [map_mul, show co K 1 e = 0 from (hsplit _).1, mul_zero]
    ext i l; fin_cases i <;> fin_cases l <;> simp [η, -map_mul, -map_pow, he]
  have gl : ∀ s, (∀ i l, M₀.map (co K s) i l ∈ Fil p 0) ∧ (∀ i l, Q.map (co K s) i l ∈ Fil p 0) ∧
      M₀.map (co K s) * Q.map (co K s) = 1 := fun s =>
    ⟨fun i l => co_F (hM i l) s, fun i l => co_F (hQ i l) s, by
      rw [← Matrix.map_mul, hMQ, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  obtain ⟨B0', hB0', hB0⟩ := h0
  have hcomponentOneEq : B.map (cp 1) = Binf.map (cp 1) * M₀.map (co K 1) := by rw [eco', eη1, Matrix.one_mul]
  refine ⟨B, ?_, ⟨(N' * Bm').map (J K), ?_, ?_⟩, fun i l => ⟨_, rfl⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i l
    simp only [B, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    exact sum_mem fun v _ => mul_mem (hBt i v ▸ hee i v) (map_mem_be_of_mem_beTensorSubmodule (hN v l))
  · intro i l
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    refine sum_mem fun v _ => mul_mem (map_mem_be_of_mem_beTensorSubmodule (hN' i v)) ?_
    rw [show J K (Bm' v l) = Bi v l from congrFun (congrFun e3 v) l]
    exact hBi v l
  · rw [← Matrix.map_mul, Matrix.mul_assoc Bm, ← Matrix.mul_assoc N, hNN, Matrix.one_mul, e1,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [hcomponentOneEq]; exact fun i l => fil_prod h0' (gl 1).1 i l
  · refine ⟨Q.map (co K 1) * B0', fil_prod (gl 1).2.1 hB0', ?_⟩
    rw [hcomponentOneEq, Matrix.mul_assoc, ← Matrix.mul_assoc (M₀.map (co K 1)), (gl 1).2.2, Matrix.one_mul, hB0]
  · let x := tt p (-k) * tt p (-k) * d
    have hx : x ∈ Fil p 0 := fil_le (fil_mul (fil_mul (leadingTerm_tt_one (-k)).mem (leadingTerm_tt_one (-k)).mem) hd) (by omega)
    let T : M2 (BdR p) := !![1, x; 0, 1]
    let T' : M2 (BdR p) := !![1, -x; 0, 1]
    have hT : (∀ i l, T i l ∈ Fil p 0) ∧ ∀ i l, T' i l ∈ Fil p 0 := by
      constructor <;> intro i l <;> fin_cases i <;> fin_cases l <;>
        first | exact one_mem_fil_zero | exact zero_mem _ | exact hx | exact neg_mem hx
    have hTT : T * T' = 1 := by
      ext i l; fin_cases i <;> fin_cases l <;> simp [T, T', Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨T * U * M₀.map (co K s₁), ⟨fil_prod (fil_prod hT.1 hU) (gl s₁).1,
      Q.map (co K s₁) * (U' * T'), fil_prod (gl s₁).2.1 (fil_prod hU' hT.2), ?_⟩, ?_⟩
    · rw [Matrix.mul_assoc (T * U), ← Matrix.mul_assoc (M₀.map (co K s₁)), (gl s₁).2.2, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hTT]
    · let E : BdR p := (p : BdR p) ^ j * ai r
      have he : co K s₁ e = ai r := by
        rw [show co K s₁ e = σD s₁ (ai (σA s₁⁻¹ r)) from (hsplit _).2, ← galois_ainf_image, σD_inv]
      have hE : co K s₁ ((p : K ⊗[ℤ_[p]] BdR p) ^ j * e) = E := by rw [map_mul, map_pow, map_natCast, he]
      have eη : (1 + η).map (co K s₁) = !![1, E; 0, 1] := by
        ext i l; fin_cases i <;> fin_cases l <;> simp [η, -map_mul, -map_pow, hE]
      have hinvE : (!![1, -E; 0, 1] : M2 (BdR p)) * !![1, E; 0, 1] = 1 := by
        ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h := eco' s₁
      rw [h1, eη] at h
      have h' := congrArg (fun Z => (!![1, -E; 0, 1] : M2 (BdR p)) * Z) h
      simp only [← Matrix.mul_assoc, hinvE, Matrix.one_mul] at h'
      rw [← h']
      simp only [← Matrix.mul_assoc]
      congr 2
      have htt : tt p (-k) * tt p k = 1 := tt_neg k
      ext i l; fin_cases i <;> fin_cases l <;> simp [T, E, x, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination tt p (-k) * hy - tt p (-k) * d * htt
  · refine ⟨(tk K (-(m : ℤ)) • X).map (co K 1), ?_, ?_, ?_⟩
    · have : N.map (co K 1) = M₀.map (co K 1) := by
        have h2 := (eco 1).symm.trans hcomponentOneEq
        have hl : B0' * Binf.map (cp 1) = 1 := mul_eq_one_comm.1 hB0
        simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using congrArg (fun Z => B0' * Z) h2
      intro i l
      have h3 : co K 1 (N i l) ∈ Fil p 0 := by
        rw [show co K 1 (N i l) = M₀.map (co K 1) i l from congrFun (congrFun this i) l]; exact (gl 1).1 i l
      rw [hNdef, Matrix.add_apply, map_add] at h3
      have h4 : co K 1 ((1 : M2 (K ⊗[ℤ_[p]] BdR p)) i l) ∈ Fil p 0 := by
        rw [Matrix.one_apply]; split_ifs
        · rw [map_one]; exact one_mem_fil_zero
        · rw [map_zero]; exact zero_mem _
      simpa using sub_mem h3 h4
    · rw [eco]; congr 1
      rw [hNdef, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)]
    · intro i l Ω hΩ
      obtain ⟨v, hv, hXv⟩ := hX i l
      have h5 := (leadingTerm_tt_one (p := p) m).mul hΩ
      rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, component_one_tPowTensor, ← mul_assoc,
        ← tt_add, add_neg_cancel, tt_zero, one_mul, one_mul, add_zero, hXv, map_mul, map_pow, map_natCast (co K 1) p] at h5
      obtain ⟨rv, hrv⟩ := hγb v hv
      set i₀ := j - γ - c
      have hpi : al ((((p : Qp p) ^ i₀)⁻¹)) * (p : BdR p) ^ i₀ = 1 := by
        rw [← map_natCast (al (p := p)), ← map_pow, ← map_mul,
          inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out (p := p.Prime)).ne_zero)), map_one]
      have h6 := h5.smul (((p : Qp p) ^ i₀)⁻¹)
      rw [← mul_assoc, hpi, one_mul, map_inv₀, map_pow, map_natCast] at h6
      have h7 := hlead γb _ rv _ h6 (by simpa using hrv)
      simp only [norm_mul, norm_pow, norm_inv] at h7
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc ‖Ω‖ * ‖(p : ℂ_[p])‖ ^ (γb + (c + γ))
          = ‖(p : ℂ_[p])‖ ^ γb * ((‖(p : ℂ_[p])‖ ^ i₀)⁻¹ * ‖Ω‖) * ‖(p : ℂ_[p])‖ ^ (c + γ + i₀) := by
            rw [pow_add _ γb, pow_add _ (c + γ)]; field_simp
        _ ≤ C * ‖(p : ℂ_[p])‖ ^ (c + γ + i₀) := by gcongr
        _ = C * ‖(p : ℂ_[p])‖ ^ j := by rw [show c + γ + i₀ = j by omega]

end ArtinAllFieldsProofs.LatticeModification
