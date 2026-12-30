import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
section
open Matrix
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
variable {ι : Type} [Fintype ι] [LinearOrder ι]

theorem num_apply (r : ι) (v : Finset ι → ℂ) (P : Finset ι) :
    ((eps ℂ r * (eps ℂ r)ᵀ) *ᵥ v) P = if r ∈ P then v P else 0 := by
  have hd : eps ℂ r * (eps ℂ r)ᵀ = diagonal fun P => if r ∈ P then (1 : ℂ) else 0 := by
    ext S T
    rw [ExteriorMultiplicationMatrices.eps_mul_apply, diagonal_apply]
    by_cases hS : r ∈ S
    · rw [if_pos hS, transpose_apply, ExteriorMultiplicationMatrices.eps_apply]
      by_cases hST : S = T
      · subst hST
        have e : (-1 : ℂ) ^ (S.filter (· < r)).card * (-1) ^ ((S.erase r).filter (· < r)).card = 1 := by
          rw [ExteriorMultiplicationMatrices.filter_lt_erase_self, ← mul_pow]; simp
        simp [hS, Finset.insert_erase, e]
      · rw [if_neg hST, if_neg, mul_zero]
        rintro ⟨_, h⟩
        exact hST (by rw [h, Finset.insert_erase hS])
    · rw [if_neg hS]
      split_ifs <;> simp_all
  rw [hd, mulVec_diagonal]
  split_ifs <;> simp

def exteriorDerivationLinear : Matrix ι ι ℂ →ₗ[ℂ] Matrix (Finset ι) (Finset ι) ℂ where
  toFun := dLam
  map_add' a b := by simp [dLam, add_smul, Finset.sum_add_distrib]
  map_smul' s a := by simp [dLam, Finset.smul_sum, smul_smul]
theorem exteriorDerivationLinear_apply (a : Matrix ι ι ℂ) : exteriorDerivationLinear a = dLam a := rfl

theorem exteriorDerivation_vecMulVec (u v : ι → ℂ) : dLam (vecMulVec u v) = (∑ s, u s • eps ℂ s) * ∑ t, v t • (eps ℂ t)ᵀ := by
  rw [Finset.sum_mul_sum]
  simp only [dLam, vecMulVec_apply, smul_mul_smul_comm]

theorem dLam_single (r s : ι) : dLam (single r s (1 : ℂ)) = eps ℂ r * (eps ℂ s)ᵀ := by
  have : single r s (1 : ℂ) = vecMulVec (Pi.single r 1) (Pi.single s 1) := by
    ext a b
    simp [vecMulVec_apply, single_apply, Pi.single_apply, ite_and, eq_comm]
    split_ifs <;> rfl
  rw [this, exteriorDerivation_vecMulVec]
  simp [Pi.single_apply, ite_smul]

theorem T_Lam (G : Matrix ι ι ℂ) (s : ι) : (eps ℂ s)ᵀ * Lam G = Lam G * ∑ k, G s k • (eps ℂ k)ᵀ := by
  have := congrArg transpose (Lam_eps Gᵀ s)
  rw [transpose_mul, transpose_mul, ← Lam_transpose, transpose_transpose] at this
  simpa [transpose_sum, transpose_smul] using this

theorem exteriorMap_mul_contraction_of_leftInverse {G F : Matrix ι ι ℂ} (h : F * G = 1) (i : ι) :
    Lam G * (eps ℂ i)ᵀ = (∑ s, F i s • (eps ℂ s)ᵀ) * Lam G := by
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc, T_Lam, ← mul_smul_comm, ← Finset.mul_sum]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ k, ∑ s, F i s * G s k = (1 : Matrix ι ι ℂ) i k := fun k => by rw [← h, mul_apply]
  simp [e, one_apply, ite_smul]

theorem Lam_dLam {G F : Matrix ι ι ℂ} (h : F * G = 1) (M : Matrix ι ι ℂ) :
    Lam G * dLam M = dLam (G * M * F) * Lam G := by
  have e : G * M * F = ∑ i, ∑ j, M i j • vecMulVec (fun s => G s i) (fun t => F j t) := by
    ext s t
    simp only [mul_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : dLam (G * M * F) = ∑ i, ∑ j, M i j • dLam (vecMulVec (fun s => G s i) fun t => F j t) := by
    rw [e, ← exteriorDerivationLinear_apply]
    simp only [map_sum, map_smul, exteriorDerivationLinear_apply]
  have key : ∀ i j, Lam G * (eps ℂ i * (eps ℂ j)ᵀ) =
      ((∑ s, G s i • eps ℂ s) * ∑ t, F j t • (eps ℂ t)ᵀ) * Lam G := fun i j => by
    rw [← mul_assoc, Lam_eps, mul_assoc, exteriorMap_mul_contraction_of_leftInverse h, mul_assoc]
  rw [e2]
  simp only [exteriorDerivation_vecMulVec]
  calc Lam G * dLam M = ∑ i, ∑ j, M i j • (Lam G * (eps ℂ i * (eps ℂ j)ᵀ)) := by
        simp only [dLam, Finset.mul_sum, mul_smul_comm]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, key]

theorem dLam_map_ofReal (C : Matrix ι ι ℝ) : (dLam C).map Complex.ofReal = dLam (C.map Complex.ofReal) := by
  have e : ∀ i j : ι, (Matrix.map (eps ℝ i * (eps ℝ j)ᵀ) Complex.ofReal) = eps ℂ i * (eps ℂ j)ᵀ := fun i j => by
    have := Matrix.map_mul (L := eps ℝ i) (M := (eps ℝ j)ᵀ) (f := Complex.ofRealHom)
    have h2 := eps_map Complex.ofRealHom (R := ℝ) (i := i)
    have h3 := eps_map Complex.ofRealHom (R := ℝ) (i := j)
    rw [← h2, ← h3, ← Matrix.transpose_map]
    exact this
  ext P Q
  simp only [dLam, map_apply, Matrix.sum_apply, Matrix.smul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun (e i j) P) Q
  simp only [map_apply] at this
  rw [← this]
  simp

variable {h p m : ι}

theorem core (hp : h ≠ p) (hm : h ≠ m) (hpm : p ≠ m) (a c : Finset ι → ℂ)
    (e1 : eps ℂ h *ᵥ ((2 : ℂ) • a) + eps ℂ p *ᵥ (((2 : ℂ) • (eps ℂ h * (eps ℂ p)ᵀ) - eps ℂ m * (eps ℂ h)ᵀ) *ᵥ c) -
      eps ℂ m *ᵥ ((eps ℂ p * (eps ℂ h)ᵀ - (2 : ℂ) • (eps ℂ h * (eps ℂ m)ᵀ)) *ᵥ c) = 0)
    (e2 : (eps ℂ h)ᵀ *ᵥ a + (eps ℂ m)ᵀ *ᵥ (((2 : ℂ) • (eps ℂ h * (eps ℂ p)ᵀ) - eps ℂ m * (eps ℂ h)ᵀ) *ᵥ c) -
      (eps ℂ p)ᵀ *ᵥ ((eps ℂ p * (eps ℂ h)ᵀ - (2 : ℂ) • (eps ℂ h * (eps ℂ m)ᵀ)) *ᵥ c) = 0) (P : Finset ι) :
    a P = (if h ∈ P then 2 - ((if p ∈ P then 1 else 0) + (if m ∈ P then 1 else 0))
      else (if p ∈ P then 1 else 0) + (if m ∈ P then 1 else 0)) * c P := by
  set Eh := eps ℂ h with hEh
  set Ep := eps ℂ p with hEp
  set Em := eps ℂ m with hEm
  set Ih := (eps ℂ h)ᵀ with hIh
  set Ip := (eps ℂ p)ᵀ with hIp
  set Im := (eps ℂ m)ᵀ with hIm
  have ee : ∀ i j : ι, eps ℂ j * eps ℂ i = -(eps ℂ i * eps ℂ j) := fun i j =>
    eq_neg_of_add_eq_zero_right (eps_eps (R := ℂ) i j)
  have ii : ∀ i j : ι, (eps ℂ i)ᵀ * (eps ℂ j)ᵀ = -((eps ℂ j)ᵀ * (eps ℂ i)ᵀ) := fun i j => by
    have := congrArg transpose (ee i j)
    simpa [transpose_mul] using this
  have ie : ∀ {i j : ι}, i ≠ j → (eps ℂ j)ᵀ * eps ℂ i = -(eps ℂ i * (eps ℂ j)ᵀ) := fun {i j} hij => by
    have := eps_iota (R := ℂ) i j
    rw [if_neg hij] at this
    exact eq_neg_of_add_eq_zero_right this
  have ie' : ∀ i : ι, (eps ℂ i)ᵀ * eps ℂ i = 1 - eps ℂ i * (eps ℂ i)ᵀ := fun i => by
    have := eps_iota (R := ℂ) i i
    rw [if_pos rfl] at this
    exact eq_sub_of_add_eq' this
  have hsq : ∀ i : ι, eps ℂ i * eps ℂ i = 0 := eps_sq
  have a1 : Ep * (Eh * Ip) = -(Eh * (Ep * Ip)) := by rw [← mul_assoc, hEp, hEh, ee h p, neg_mul, mul_assoc]
  have a2 : Em * (Ep * Ih) = -(Ep * (Em * Ih)) := by rw [← mul_assoc, hEp, hEm, ee p m, neg_mul, mul_assoc]
  have a3 : Em * (Eh * Im) = -(Eh * (Em * Im)) := by rw [← mul_assoc, hEm, hEh, ee h m, neg_mul, mul_assoc]
  have I1 : Ep * ((2 : ℂ) • (Eh * Ip) - Em * Ih) - Em * (Ep * Ih - (2 : ℂ) • (Eh * Im)) =
      -(2 : ℂ) • (Eh * (Ep * Ip + Em * Im)) := by
    simp only [mul_sub, mul_smul_comm, a1, a2, a3, mul_add, ← mul_assoc Ep Em Ih]
    simp only [mul_assoc]
    module
  have b1 : Im * (Eh * Ip) = -(Eh * (Im * Ip)) := by rw [← mul_assoc, ie hm, neg_mul, mul_assoc]
  have b2 : Ip * (Eh * Im) = -(Eh * (Ip * Im)) := by rw [← mul_assoc, ie hp, neg_mul, mul_assoc]
  have b3 : Ip * Im = -(Im * Ip) := ii p m
  have I2 : Im * ((2 : ℂ) • (Eh * Ip) - Em * Ih) - Ip * (Ep * Ih - (2 : ℂ) • (Eh * Im)) =
      -((Im * Em + Ip * Ep) * Ih) := by
    simp only [mul_sub, mul_smul_comm, b1, b2, b3, add_mul, mul_neg, mul_assoc]
    module
  rw [add_sub_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, I1] at e1
  rw [add_sub_assoc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, I2] at e2
  have np : ∀ (r : ι) (v : Finset ι → ℂ), ((eps ℂ r * (eps ℂ r)ᵀ) *ᵥ v) P = if r ∈ P then v P else 0 := fun r v => num_apply r v P
  by_cases hP : h ∈ P
  · rw [if_pos hP]
    have c1 : ∀ r : ι, h ≠ r → Eh * (eps ℂ r * (eps ℂ r)ᵀ) = (eps ℂ r * (eps ℂ r)ᵀ) * Eh := fun r hr => by
      have s1 : Eh * (eps ℂ r)ᵀ = -((eps ℂ r)ᵀ * Eh) := by simp [ie hr, hEh]
      rw [← mul_assoc, hEh, ee r h, neg_mul, mul_assoc, ← hEh, s1, mul_neg, neg_neg, mul_assoc]
    have c2 : ∀ r : ι, h ≠ r → Eh * ((eps ℂ r * (eps ℂ r)ᵀ) * Ih) = (eps ℂ r * (eps ℂ r)ᵀ) * (Eh * Ih) := fun r hr => by
      rw [← mul_assoc, c1 r hr, mul_assoc]
    have hQ : Eh * ((Im * Em + Ip * Ep) * Ih) =
        (2 : ℂ) • (Eh * Ih) - (Em * Im) * (Eh * Ih) - (Ep * Ip) * (Eh * Ih) := by
      rw [hIm, hEm, hIp, hEp, ie' m, ie' p]
      simp only [add_mul, sub_mul, one_mul, mul_add, mul_sub, c2 m hm, c2 p hp]
      module
    rw [Matrix.neg_mulVec] at e2
    have e3 : Ih *ᵥ a = ((Im * Em + Ip * Ep) * Ih) *ᵥ c := by
      simpa [add_neg_eq_zero] using e2
    have f := congrArg (fun v => Eh *ᵥ v) e3
    simp only [Matrix.mulVec_mulVec, hQ, Matrix.sub_mulVec, Matrix.smul_mulVec] at f
    have g := congrFun f P
    have nh : ∀ v, ((Eh * Ih) *ᵥ v) P = v P := fun v => by
      have := np h v
      rwa [if_pos hP] at this
    have nn : ∀ r : ι, ((eps ℂ r * (eps ℂ r)ᵀ * (Eh * Ih)) *ᵥ c) P = if r ∈ P then c P else 0 := fun r => by
      rw [← Matrix.mulVec_mulVec, np, nh]
    simp only [Pi.sub_apply, Pi.smul_apply] at g
    rw [nh, nh, nn m, nn p] at g
    rw [g]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  · rw [if_neg hP]
    have e3 : Eh *ᵥ ((2 : ℂ) • a - (2 : ℂ) • ((Ep * Ip + Em * Im) *ᵥ c)) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      rw [neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul] at e1
      rwa [sub_eq_add_neg]
    have f := congrArg (fun v => Ih *ᵥ v) e3
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at f
    rw [hIh, hEh, ie' h, Matrix.sub_mulVec, Matrix.one_mulVec] at f
    have g := congrFun f P
    rw [Pi.sub_apply, np, if_neg hP, sub_zero, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Matrix.add_mulVec, Pi.add_apply,
      hEp, hIp, hEm, hIm, np, np] at g
    have g2 : (2 : ℂ) * a P - 2 * ((if p ∈ P then c P else 0) + if m ∈ P then c P else 0) = 0 := g
    have g3 : a P = (if p ∈ P then c P else 0) + if m ∈ P then c P else 0 := by linear_combination (1 / 2 : ℂ) * g2
    rw [g3]
    split_ifs <;> ring
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open Matrix UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace CliffordFockStar
variable {ι : Type} [Fintype ι] [LinearOrder ι]

abbrev Mx (ι : Type) [Fintype ι] [LinearOrder ι] := Matrix (Finset ι) (Finset ι) ℝ

def cliff (i : ι) : Mx ι := eps ℝ i + (eps ℝ i)ᵀ
def cliffordSkew (i : ι) : Mx ι := eps ℝ i - (eps ℝ i)ᵀ

theorem contraction_anticomm (i j : ι) : (eps ℝ i)ᵀ * (eps ℝ j)ᵀ + (eps ℝ j)ᵀ * (eps ℝ i)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (eps_eps (R := ℝ) j i)
  simpa [Matrix.transpose_add, Matrix.transpose_mul] using h

theorem contraction_mul_self (i : ι) : (eps ℝ i)ᵀ * (eps ℝ i)ᵀ = 0 := by
  have h := congrArg Matrix.transpose (eps_sq (R := ℝ) i)
  simpa [Matrix.transpose_mul] using h

theorem cliff_sq (i : ι) : cliff i * cliff i = 1 := by
  have h := eps_iota (R := ℝ) i i
  simp only [if_true] at h
  have e : cliff i * cliff i = eps ℝ i * eps ℝ i + (eps ℝ i * (eps ℝ i)ᵀ + (eps ℝ i)ᵀ * eps ℝ i) + (eps ℝ i)ᵀ * (eps ℝ i)ᵀ := by
    simp only [cliff, add_mul, mul_add]; abel
  rw [e, eps_sq, contraction_mul_self, h]; simp

theorem cliff_anti (i j : ι) (h : i ≠ j) : cliff i * cliff j = -(cliff j * cliff i) := by
  have h1 := eps_iota (R := ℝ) i j
  have h2 := eps_iota (R := ℝ) j i
  simp only [if_neg h, if_neg h.symm] at h1 h2
  have e : cliff i * cliff j + cliff j * cliff i = (eps ℝ i * eps ℝ j + eps ℝ j * eps ℝ i) +
      (eps ℝ i * (eps ℝ j)ᵀ + (eps ℝ j)ᵀ * eps ℝ i) + (eps ℝ j * (eps ℝ i)ᵀ + (eps ℝ i)ᵀ * eps ℝ j) +
      ((eps ℝ i)ᵀ * (eps ℝ j)ᵀ + (eps ℝ j)ᵀ * (eps ℝ i)ᵀ) := by
    simp only [cliff, add_mul, mul_add]; abel
  rw [eps_eps, contraction_anticomm, h1, h2] at e
  simp only [add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem cliff_cliffordSkew (i j : ι) : cliff i * cliffordSkew j = -(cliffordSkew j * cliff i) := by
  have h1 := eps_iota (R := ℝ) i j
  have h2 := eps_iota (R := ℝ) j i
  have e : cliff i * cliffordSkew j + cliffordSkew j * cliff i = (eps ℝ i * eps ℝ j + eps ℝ j * eps ℝ i) -
      (eps ℝ i * (eps ℝ j)ᵀ + (eps ℝ j)ᵀ * eps ℝ i) + (eps ℝ j * (eps ℝ i)ᵀ + (eps ℝ i)ᵀ * eps ℝ j) -
      ((eps ℝ i)ᵀ * (eps ℝ j)ᵀ + (eps ℝ j)ᵀ * (eps ℝ i)ᵀ) := by
    simp only [cliff, cliffordSkew, add_mul, mul_add, sub_mul, mul_sub]; abel
  rw [eps_eps, contraction_anticomm, h1, h2] at e
  have e' : cliff i * cliffordSkew j + cliffordSkew j * cliff i = 0 := by
    rw [e]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  exact eq_neg_of_add_eq_zero_left e'

def pr (L : List ι) : Mx ι := (L.map cliff).prod

theorem cliffordProduct_cons (a : ι) (L : List ι) : pr (a :: L) = cliff a * pr L := by simp [pr]

theorem cliffordProduct_mul_of_anticomm (x : Mx ι) : ∀ L : List ι, (∀ i ∈ L, cliff i * x = -(x * cliff i)) →
    pr L * x = (-1 : ℝ) ^ L.length • (x * pr L)
  | [], _ => by simp [pr]
  | a :: L, h => by
    have ih := cliffordProduct_mul_of_anticomm x L (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have ha := h a (by simp)
    rw [cliffordProduct_cons, mul_assoc, ih, Matrix.mul_smul, ← mul_assoc, ha]
    simp [pow_succ, mul_assoc]

theorem cliffordProduct_mul_generator_of_mem (j : ι) : ∀ L : List ι, L.Nodup → j ∈ L →
    pr L * cliff j = (-1 : ℝ) ^ (L.length + 1) • (cliff j * pr L)
  | [], _, h => by simp at h
  | a :: L, hn, h => by
    rw [List.nodup_cons] at hn
    by_cases e : a = j
    · subst e
      have := cliffordProduct_mul_of_anticomm (cliff a) L (fun i hi => cliff_anti i a (fun q => hn.1 (q ▸ hi)))
      rw [cliffordProduct_cons, mul_assoc, this, Matrix.mul_smul, ← mul_assoc, cliff_sq]
      simp [pow_succ]
    · have hj : j ∈ L := by simpa [Ne.symm e] using h
      rw [cliffordProduct_cons, mul_assoc, cliffordProduct_mul_generator_of_mem j L hn.2 hj, Matrix.mul_smul, ← mul_assoc, cliff_anti a j e]
      simp [pow_succ, mul_assoc]

theorem cliffordProduct_transpose_mul_self : ∀ L : List ι, (pr L)ᵀ * pr L = 1
  | [] => by simp [pr]
  | a :: L => by
    have hc : (cliff a)ᵀ = cliff a := by simp [cliff, add_comm]
    rw [cliffordProduct_cons, Matrix.transpose_mul, hc, mul_assoc, ← mul_assoc (cliff a), cliff_sq, one_mul, cliffordProduct_transpose_mul_self L]

theorem cliff_supp (a : ι) (P R : Finset ι) (h : cliff a P R ≠ 0) :
    (∀ x, x ≠ a → (x ∈ P ↔ x ∈ R)) ∧ (a ∈ P ↔ a ∉ R) := by
  by_cases h1 : a ∉ R ∧ P = insert a R
  · obtain ⟨h1, rfl⟩ := h1
    exact ⟨fun x hx => by simp [hx], by simp [h1]⟩
  by_cases h2 : a ∉ P ∧ R = insert a P
  · obtain ⟨h2, rfl⟩ := h2
    exact ⟨fun x hx => by simp [hx], by simp [h2]⟩
  exfalso
  apply h
  simp [cliff, Matrix.add_apply, Matrix.transpose_apply, ExteriorMultiplicationMatrices.eps_apply, h1, h2]

theorem mem_iff_of_pr_ne_zero : ∀ L : List ι, L.Nodup → ∀ P Q, pr L P Q ≠ 0 → ∀ x, x ∈ P ↔ ¬(x ∈ L ↔ x ∈ Q)
  | [], _, P, Q, h, x => by
    have e : P = Q := by
      by_contra q
      exact h (by simp [pr, Matrix.one_apply_ne q])
    simp [e]
  | a :: L, hn, P, Q, h, x => by
    rw [List.nodup_cons] at hn
    rw [cliffordProduct_cons, Matrix.mul_apply] at h
    obtain ⟨R, _, hR⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨c1, c2⟩ := cliff_supp a P R (left_ne_zero_of_mul hR)
    have ih := mem_iff_of_pr_ne_zero L hn.2 R Q (right_ne_zero_of_mul hR)
    by_cases hx : x = a
    · subst hx
      have := ih x
      simp only [hn.1, false_iff] at this
      simp only [List.mem_cons, true_or, true_iff]
      tauto
    · have := ih x
      have c := c1 x hx
      simp only [List.mem_cons, hx, false_or]
      tauto

def stM (ι : Type) [Fintype ι] [LinearOrder ι] : Mx ι := pr (Finset.univ : Finset ι).toList

def negOnePowCardSucc (ι : Type) [Fintype ι] [LinearOrder ι] : ℝ := (-1 : ℝ) ^ ((Finset.univ : Finset ι).toList.length + 1)

theorem negOnePowCardSucc_mul_self : negOnePowCardSucc ι * negOnePowCardSucc ι = 1 := by
  rw [negOnePowCardSucc, ← mul_pow]; simp

theorem st_cliff (j : ι) : stM ι * cliff j = negOnePowCardSucc ι • (cliff j * stM ι) :=
  cliffordProduct_mul_generator_of_mem j _ (Finset.nodup_toList _) (by simp)

theorem starMatrix_mul_cliffordSkew (j : ι) : stM ι * cliffordSkew j = (-negOnePowCardSucc ι) • (cliffordSkew j * stM ι) := by
  have h := cliffordProduct_mul_of_anticomm (cliffordSkew j) (Finset.univ : Finset ι).toList (fun i _ => cliff_cliffordSkew i j)
  rw [stM, h, negOnePowCardSucc, pow_succ]; simp

theorem eps_half (i : ι) : eps ℝ i = (1 / 2 : ℝ) • (cliff i + cliffordSkew i) := by
  have e : cliff i + cliffordSkew i = (2 : ℝ) • eps ℝ i := by simp only [cliff, cliffordSkew]; module
  rw [e, smul_smul]; norm_num

theorem contraction_eq_half_cliff_sub_cliffordSkew (i : ι) : (eps ℝ i)ᵀ = (1 / 2 : ℝ) • (cliff i - cliffordSkew i) := by
  have e : cliff i - cliffordSkew i = (2 : ℝ) • (eps ℝ i)ᵀ := by simp only [cliff, cliffordSkew]; module
  rw [e, smul_smul]; norm_num

theorem st_eps (i : ι) : stM ι * eps ℝ i = negOnePowCardSucc ι • ((eps ℝ i)ᵀ * stM ι) := by
  rw [contraction_eq_half_cliff_sub_cliffordSkew, eps_half, Matrix.mul_smul, mul_add, st_cliff, starMatrix_mul_cliffordSkew, Matrix.smul_mul, sub_mul]
  module

theorem starMatrix_mul_contraction (i : ι) : stM ι * (eps ℝ i)ᵀ = negOnePowCardSucc ι • (eps ℝ i * stM ι) := by
  rw [contraction_eq_half_cliff_sub_cliffordSkew, eps_half, Matrix.mul_smul, mul_sub, st_cliff, starMatrix_mul_cliffordSkew, Matrix.smul_mul, add_mul]
  module

theorem st_supp (P Q : Finset ι) (h : stM ι P Q ≠ 0) : P = Qᶜ := by
  ext x
  have := mem_iff_of_pr_ne_zero _ (Finset.nodup_toList _) P Q h x
  simpa using this

theorem contraction_mul_exteriorMap (a : Matrix ι ι ℝ) (j : ι) : (eps ℝ j)ᵀ * Lam a = Lam a * ∑ i, a j i • (eps ℝ i)ᵀ := by
  have h := congrArg Matrix.transpose (Lam_eps (R := ℝ) aᵀ j)
  have l : (Lam aᵀ)ᵀ = Lam a := by rw [Lam_transpose, Matrix.transpose_transpose]
  simp only [Matrix.transpose_mul, l, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_apply] at h
  exact h

theorem exteriorMap_mul_contraction_of_orthogonal (a : Matrix ι ι ℝ) (ha : aᵀ * a = 1) (k : ι) :
    Lam a * (eps ℝ k)ᵀ = (∑ i, a i k • (eps ℝ i)ᵀ) * Lam a := by
  have o : ∀ i, ∑ j, a j k * a j i = (1 : Matrix ι ι ℝ) k i := by
    intro i
    rw [← ha, Matrix.mul_apply]
    rfl
  symm
  calc (∑ j, a j k • (eps ℝ j)ᵀ) * Lam a = ∑ j, a j k • ((eps ℝ j)ᵀ * Lam a) := by
        rw [Finset.sum_mul]; simp only [Matrix.smul_mul]
    _ = ∑ j, a j k • (Lam a * ∑ i, a j i • (eps ℝ i)ᵀ) := by simp only [contraction_mul_exteriorMap]
    _ = Lam a * ∑ j, ∑ i, (a j k * a j i) • (eps ℝ i)ᵀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Matrix.mul_smul, Finset.smul_sum]
        simp only [smul_smul]
    _ = Lam a * ∑ i, (∑ j, a j k * a j i) • (eps ℝ i)ᵀ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = Lam a * (eps ℝ k)ᵀ := by
        simp only [o, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem st_sum (a : Matrix ι ι ℝ) (j : ι) :
    stM ι * (∑ i, a i j • eps ℝ i) = (negOnePowCardSucc ι • ∑ i, a i j • (eps ℝ i)ᵀ) * stM ι := by
  rw [Finset.mul_sum, Matrix.smul_mul, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, st_eps, Matrix.smul_mul, smul_comm]

theorem st_Lam (a : Matrix ι ι ℝ) (ha : aᵀ * a = 1) (hd : a.det = 1) : stM ι * Lam a = Lam a * stM ι := by
  refine ext_eps _ _ (fun j => negOnePowCardSucc ι • ∑ i, a i j • (eps ℝ i)ᵀ) (fun j => ?_) (fun j => ?_) (fun P => ?_)
  · rw [mul_assoc, Lam_eps, ← mul_assoc, st_sum, mul_assoc]
  · rw [mul_assoc, st_eps, Matrix.mul_smul, ← mul_assoc, exteriorMap_mul_contraction_of_orthogonal a ha, Matrix.smul_mul, mul_assoc]
  · have l : (stM ι * Lam a) P ∅ = stM ι P ∅ := by
      simp [Matrix.mul_apply, ExteriorMultiplicationMatrices.Lam_col]
    rw [l, Matrix.mul_apply, Finset.sum_eq_single Finset.univ]
    · by_cases hP : P = Finset.univ
      · subst hP
        rw [Lam_univ, hd, one_mul]
      · have c : P.card ≠ (Finset.univ : Finset ι).card := fun q =>
          hP (Finset.eq_univ_of_card _ (by simpa using q))
        rw [Lam_deg a _ _ c, zero_mul]
        by_contra q
        exact hP (by simpa using st_supp P ∅ q)
    · intro R _ hR
      have : stM ι R ∅ = 0 := by
        by_contra q
        exact hR (by simpa using st_supp R ∅ q)
      rw [this, mul_zero]
    · simp

theorem star_core (ι : Type) [Fintype ι] [LinearOrder ι] :
    ∃ st : Matrix (Finset ι) (Finset ι) ℝ, stᵀ * st = 1 ∧
    (∀ P Q, st P Q ≠ 0 → P = Qᶜ) ∧ (∀ a : Matrix ι ι ℝ, aᵀ * a = 1 → a.det = 1 → st * Lam a = Lam a * st) ∧
    ∃ s : ℝ, s * s = 1 ∧ ∀ i, st * eps ℝ i = s • ((eps ℝ i)ᵀ * st) ∧ st * (eps ℝ i)ᵀ = s • (eps ℝ i * st) :=
  ⟨stM ι, cliffordProduct_transpose_mul_self _, st_supp, st_Lam, negOnePowCardSucc ι, negOnePowCardSucc_mul_self, fun i => ⟨st_eps i, starMatrix_mul_contraction i⟩⟩

end CliffordFockStar
end LocallySymmetricDeRham
end
end
