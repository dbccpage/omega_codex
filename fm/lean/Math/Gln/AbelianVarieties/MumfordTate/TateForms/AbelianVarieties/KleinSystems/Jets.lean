import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.BasePoint

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

def AnalyticEverywhere (f : (Fin g → ℂ) → ℂ) : Prop := ∀ z, AnalyticAt ℂ f z

section
variable {f h : (Fin g → ℂ) → ℂ}

theorem AnalyticEverywhere.pd (hf : AnalyticEverywhere f) (k) : AnalyticEverywhere (pd k f) := fun z =>
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : Fin g → ℂ)).analyticAt _).comp
    (hf z).fderiv

theorem AnalyticEverywhere.has (hf : AnalyticEverywhere f) (z) : HasFDerivAt f (fderiv ℂ f z) z :=
  (hf z).differentiableAt.hasFDerivAt

theorem partialDeriv_mul {z} (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) (k) :
    pd k (fun c => f c * h c) z = pd k f z * h z + f z * pd k h z := by
  unfold pd
  rw [fderiv_fun_mul hf hh]; simp; ring

theorem partialDeriv_sub {z} (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) (k) :
    pd k (fun c => f c - h c) z = pd k f z - pd k h z := by
  unfold pd
  rw [fderiv_fun_sub hf hh]; simp

theorem partialDeriv_add {z} (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) (k) :
    pd k (fun c => f c + h c) z = pd k f z + pd k h z := by
  unfold pd
  rw [fderiv_fun_add hf hh]; simp

theorem partialDeriv_comm₂ (hf : AnalyticEverywhere f) (k l z) : pd k (pd l f) z = pd l (pd k f) z := by
  have key : ∀ k l, pd k (pd l f) z
      = fderiv ℂ (fderiv ℂ f) z (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    have := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single l (1 : ℂ) : Fin g → ℂ)).hasFDerivAt.comp z
      (hf z).fderiv.differentiableAt.hasFDerivAt).fderiv
    have e : pd l f = (ContinuousLinearMap.apply ℂ ℂ (Pi.single l (1 : ℂ) : Fin g → ℂ))
      ∘ fderiv ℂ f := rfl
    rw [e]; unfold pd; rw [this]; rfl
  rw [key, key]
  exact ((hf z).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega _ _

def reflectedProduct (f h : (Fin g → ℂ) → ℂ) (z c : Fin g → ℂ) : ℂ := f (z + c) * h (z - c)

theorem analyticEverywhere_reflectedProduct (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (z) : AnalyticEverywhere (reflectedProduct f h z) := fun c =>
  ((hf (z + c)).comp (f := fun c => z + c) (analyticAt_const.add analyticAt_id)).mul
    ((hh (z - c)).comp (f := fun c => z - c) (analyticAt_const.sub analyticAt_id))

theorem partialDeriv_reflectedProduct (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (z k) :
    pd k (reflectedProduct f h z) = fun c => reflectedProduct (pd k f) h z c - reflectedProduct f (pd k h) z c := by
  funext c
  have h1 := (hf.has (z + c)).comp c ((hasFDerivAt_id c).const_add z)
  have h2 := (hh.has (z - c)).comp c ((hasFDerivAt_id c).const_sub z)
  have h3 : HasFDerivAt (reflectedProduct f h z) _ c := h1.mul h2
  unfold pd
  rw [h3.fderiv]; simp [reflectedProduct]; ring

theorem partialDeriv_reflectedProduct_zero (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (z k) :
    pd k (reflectedProduct f h z) 0 = pd k f z * h z - f z * pd k h z := by
  simp [partialDeriv_reflectedProduct hf hh, reflectedProduct]

theorem partialDeriv_partialDeriv_reflectedProduct_zero (hf : AnalyticEverywhere f) (hh : AnalyticEverywhere h) (z k l) :
    pd k (pd l (reflectedProduct f h z)) 0 = pd k (pd l f) z * h z - pd l f z * pd k h z
      - (pd k f z * pd l h z - f z * pd k (pd l h) z) := by
  rw [partialDeriv_reflectedProduct hf hh, partialDeriv_sub (analyticEverywhere_reflectedProduct (hf.pd l) hh z 0).differentiableAt
    (analyticEverywhere_reflectedProduct hf (hh.pd l) z 0).differentiableAt, partialDeriv_reflectedProduct_zero (hf.pd l) hh, partialDeriv_reflectedProduct_zero hf (hh.pd l)]

theorem partialDeriv_linearRelation {J : Type} [Fintype J] {G : J → (Fin g → ℂ) → ℂ} {B : J → ℂ} {A : ℂ}
    (hf : AnalyticEverywhere f) (hG : ∀ j, AnalyticEverywhere (G j)) (e : ∀ c, f c * A = ∑ j, B j * G j c) (k c) :
    pd k f c * A = ∑ j, B j * pd k (G j) c := by
  have h1 := (hf.has c).mul_const A
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((hG j).has c).const_mul (B j)
  rw [funext e] at h1
  have := congrArg (fun L => L (Pi.single k 1)) (h1.unique h2)
  simpa [pd, mul_comm A] using this
end

theorem Klein.analyticEverywhere_klein_theta (Θ : Klein K n g ι Rel) (i) : AnalyticEverywhere (Θ.θ i) := fun z => Θ.an i z trivial

theorem Klein.jets_op (Θ : Klein K n g ι Rel) {a : Fin g → ℂ} (ho : Θ.θ Θ.o a ≠ 0)
    (hz : ∀ i, Θ.θ i 0 ≠ 0 → Θ.θ i a ≠ 0) (x : ι → K) (hx : ∀ i, Θ.θ i a = x i * Θ.θ Θ.o a)
    (D : ((Fin g → ℂ) → ℂ) → ℂ)
    (hD : ∀ (f : (Fin g → ℂ) → ℂ) (G : ι × ι × ι × ι → (Fin g → ℂ) → ℂ) (B : ι × ι × ι × ι → ℂ)
      (A : ℂ), AnalyticEverywhere f → (∀ j, AnalyticEverywhere (G j)) → (∀ c, f c * A = ∑ j, B j * G j c) →
      D f * A = ∑ j, B j * D (G j))
    (d : ι → ι → K) (hd : ∀ t u, D (reflectedProduct (Θ.θ t) (Θ.θ u) a) = d t u * Θ.θ Θ.o a ^ 2) (i j) :
    ∃ W : ι → ι → K, ∀ z, D (reflectedProduct (Θ.θ i) (Θ.θ j) z)
      = ∑ p, ∑ q, (W p q : ℂ) * (Θ.θ p z * Θ.θ q z) := by
  obtain ⟨p, q, κ, hp, hq, e⟩ := Θ.riemannTheta₂ i j
  have hp' := hz p hp
  have hq' := hz q hq
  have xp : (x p : ℂ) ≠ 0 := fun h => hp' (by rw [hx, h, zero_mul])
  have xq : (x q : ℂ) ≠ 0 := fun h => hq' (by rw [hx, h, zero_mul])
  refine ⟨fun r s => ∑ t, ∑ u, κ r s t u * d t u / (x p * x q), fun z => ?_⟩
  have := hD (reflectedProduct (Θ.θ i) (Θ.θ j) z) (fun w => reflectedProduct (Θ.θ w.2.2.1) (Θ.θ w.2.2.2) a)
    (fun w => κ w.1 w.2.1 w.2.2.1 w.2.2.2 * (Θ.θ w.1 z * Θ.θ w.2.1 z)) (Θ.θ p a * Θ.θ q a)
    (analyticEverywhere_reflectedProduct (Θ.analyticEverywhere_klein_theta _) (Θ.analyticEverywhere_klein_theta _) _) (fun _ => analyticEverywhere_reflectedProduct (Θ.analyticEverywhere_klein_theta _) (Θ.analyticEverywhere_klein_theta _) _)
    (fun c => by
      simp only [reflectedProduct, Fintype.sum_prod_type]
      rw [e z c a]; simp only [mul_assoc])
  apply mul_right_cancel₀ (mul_ne_zero hp' hq')
  rw [this]
  simp only [Fintype.sum_prod_type, hd]
  push_cast
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hx p, hx q]
  field_simp

theorem Klein.jets_of (Θ : Klein K n g ι Rel) {a : Fin g → ℂ} (ho : Θ.θ Θ.o a ≠ 0)
    (hz : ∀ i, Θ.θ i 0 ≠ 0 → Θ.θ i a ≠ 0)
    (h : ∀ i, Θ.θ i a / Θ.θ Θ.o a ∈ K ∧ ∀ k, pd k (fun z => Θ.θ i z / Θ.θ Θ.o z) a ∈ K)
    (hH : ∀ k l, Θ.θ Θ.o a * pd k (pd l (Θ.θ Θ.o)) a = pd k (Θ.θ Θ.o) a * pd l (Θ.θ Θ.o) a) :
    Θ.Jets := by
  have an := Θ.analyticEverywhere_klein_theta
  have df : ∀ i z, DifferentiableAt ℂ (Θ.θ i) z := fun i z => (an i z).differentiableAt
  have df' : ∀ i l z, DifferentiableAt ℂ (pd l (Θ.θ i)) z := fun i l z =>
    ((an i).pd l z).differentiableAt
  obtain ⟨x, hx⟩ : ∃ x : ι → K, ∀ i, Θ.θ i a = x i * Θ.θ Θ.o a :=
    ⟨fun i => ⟨_, (h i).1⟩, fun i => (div_mul_cancel₀ _ ho).symm⟩
  obtain ⟨y, hy⟩ : ∃ y : ι → Fin g → K, ∀ i k,
      pd k (Θ.θ i) a = y i k * Θ.θ Θ.o a + x i * pd k (Θ.θ Θ.o) a := by
    refine ⟨fun i k => ⟨_, (h i).2 k⟩, fun i k => ?_⟩
    have ev : Θ.θ i =ᶠ[nhds a] fun z => Θ.θ i z / Θ.θ Θ.o z * Θ.θ Θ.o z := by
      filter_upwards [(df Θ.o a).continuousAt.eventually_ne ho] with z hz
      exact (div_mul_cancel₀ _ hz).symm
    have e1 : pd k (Θ.θ i) a = pd k (fun z => Θ.θ i z / Θ.θ Θ.o z * Θ.θ Θ.o z) a := by
      unfold pd; rw [← ev.fderiv_eq]
    have hd : DifferentiableAt ℂ (fun z => Θ.θ i z / Θ.θ Θ.o z) a :=
      ((an i a).div (an Θ.o a) ho).differentiableAt
    rw [e1, partialDeriv_mul hd (df _ _), hx i, mul_div_cancel_right₀ _ ho]
  have wr : ∀ k i j, ∃ W : ι → ι → K, ∀ z, pd k (Θ.θ i) z * Θ.θ j z - Θ.θ i z * pd k (Θ.θ j) z
      = ∑ p, ∑ q, (W p q : ℂ) * (Θ.θ p z * Θ.θ q z) := by
    intro k i j
    obtain ⟨W, hW⟩ := Θ.jets_op ho hz x hx (fun f => pd k f 0)
      (fun f G B A hf hG e => partialDeriv_linearRelation hf hG e k 0) (fun t u => y t k * x u - x t * y u k)
      (fun t u => by
        rw [partialDeriv_reflectedProduct_zero (an t) (an u), hy t, hy u, hx t, hx u]; push_cast; ring) i j
    exact ⟨W, fun z => by rw [← hW z, partialDeriv_reflectedProduct_zero (an i) (an j)]⟩
  refine ⟨wr, fun k l => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ι → K, ∀ t, pd k (pd l (Θ.θ t)) a = m t * Θ.θ Θ.o a
      + y t l * pd k (Θ.θ Θ.o) a + y t k * pd l (Θ.θ Θ.o) a + x t * pd k (pd l (Θ.θ Θ.o)) a := by
    choose W hW using fun t => wr l t Θ.o
    refine ⟨fun t => ∑ p, ∑ q, W t p q * (y p k * x q + x p * y q k), fun t => ?_⟩
    have e1 := partialDeriv_linearRelation (J := ι × ι) (A := 1) (B := fun w => (W t w.1 w.2 : ℂ))
      (G := fun w z => Θ.θ w.1 z * Θ.θ w.2 z)
      (f := fun z => pd l (Θ.θ t) z * Θ.θ Θ.o z - Θ.θ t z * pd l (Θ.θ Θ.o) z)
      (fun z => (((an t).pd l z).mul (an _ z)).sub ((an t z).mul ((an _).pd l z)))
      (fun w z => (an _ z).mul (an _ z))
      (fun c => by rw [mul_one, hW t c, Fintype.sum_prod_type]) k a
    rw [mul_one, partialDeriv_sub ((df' _ _ _).fun_mul (df _ _)) ((df _ _).fun_mul (df' _ _ _)),
      partialDeriv_mul (df' _ _ _) (df _ _), partialDeriv_mul (df _ _) (df' _ _ _),
      Fintype.sum_prod_type] at e1
    have e2 : (∑ p, ∑ q, (W t p q : ℂ) * pd k (fun z => Θ.θ p z * Θ.θ q z) a) * Θ.θ Θ.o a
        = (∑ p, ∑ q, (W t p q : ℂ) * (y p k * x q + x p * y q k)) * Θ.θ Θ.o a ^ 3
          + (∑ p, ∑ q, (W t p q : ℂ) * (Θ.θ p a * Θ.θ q a)) * (2 * pd k (Θ.θ Θ.o) a) := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [partialDeriv_mul (df _ _) (df _ _), hy p, hy q, hx p, hx q]; ring
    rw [← e1, ← hW t a, hy t, hy t, hx t] at e2
    apply mul_right_cancel₀ (pow_ne_zero 2 ho)
    push_cast
    linear_combination e2
  obtain ⟨W, hW⟩ := Θ.jets_op ho hz x hx (fun f => pd k (pd l f) 0)
    (fun f G B A hf hG e => partialDeriv_linearRelation (hf.pd l) (fun j => (hG j).pd l)
      (partialDeriv_linearRelation hf hG e l) k 0)
    (fun t u => m t * x u + x t * m u - y t l * y u k - y t k * y u l)
    (fun t u => by
      rw [partialDeriv_partialDeriv_reflectedProduct_zero (an t) (an u), hm t, hm u, hy t, hy t, hy u, hy u, hx t, hx u]
      push_cast
      linear_combination (2 * (x t : ℂ) * x u) * hH k l) Θ.o Θ.o
  refine ⟨fun p q => W p q / 2, fun z => ?_⟩
  have := hW z
  rw [partialDeriv_partialDeriv_reflectedProduct_zero (an _) (an _)] at this
  have e : ∑ p, ∑ q, ((W p q / 2 : K) : ℂ) * (Θ.θ p z * Θ.θ q z)
      = (∑ p, ∑ q, (W p q : ℂ) * (Θ.θ p z * Θ.θ q z)) / 2 := by
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have : ((2 : K) : ℂ) = 2 := by norm_cast
    push_cast; rw [this]; ring
  rw [e, ← this]; ring

theorem analyticEverywhere_coordinate (j : Fin g) : AnalyticEverywhere fun z => z j := fun z =>
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) j).analyticAt z

theorem analyticEverywhere_mulVec (Q : Matrix (Fin g) (Fin g) ℂ) (l) : AnalyticEverywhere fun z => (Q *ᵥ z) l := fun z => by
  simp only [mulVec, dotProduct]
  exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticEverywhere_coordinate j z)

theorem jets_coord (j k : Fin g) (z) : pd k (fun z => z j) z = (Pi.single k 1 : Fin g → ℂ) j := by
  unfold pd; rw [(hasFDerivAt_apply j z).fderiv]; rfl

theorem partialDeriv_mulVec (Q : Matrix (Fin g) (Fin g) ℂ) (l k z) :
    pd k (fun z => (Q *ᵥ z) l) z = Q l k := by
  have := partialDeriv_linearRelation (A := 1) (B := Q l) (G := fun j z => z j) (analyticEverywhere_mulVec Q l)
    analyticEverywhere_coordinate (fun c => by simp [mulVec, dotProduct]) k z
  simpa [jets_coord, Pi.single_apply] using this

theorem analyticEverywhere_quadraticForm (Q : Matrix (Fin g) (Fin g) ℂ) : AnalyticEverywhere fun z => z ⬝ᵥ Q *ᵥ z := fun z =>
  Finset.analyticAt_fun_sum _ fun j _ => (analyticEverywhere_coordinate j z).mul (analyticEverywhere_mulVec Q j z)

theorem partialDeriv_exp_quadraticForm {Q : Matrix (Fin g) (Fin g) ℂ} (hQ : Q.IsSymm) (k z) :
    pd k (fun z => exp (z ⬝ᵥ Q *ᵥ z)) z = exp (z ⬝ᵥ Q *ᵥ z) * ((Q *ᵥ z) k + (Q *ᵥ z) k) := by
  have h1 := partialDeriv_linearRelation (A := 1) (B := fun _ => 1) (G := fun j z => z j * (Q *ᵥ z) j)
    (analyticEverywhere_quadraticForm Q) (fun j z => (analyticEverywhere_coordinate j z).mul (analyticEverywhere_mulVec Q j z))
    (fun c => by simp [dotProduct]) k z
  have h2 : ∀ j, pd k (fun z => z j * (Q *ᵥ z) j) z
      = (Pi.single k 1 : Fin g → ℂ) j * (Q *ᵥ z) j + Q k j * z j := fun j => by
    rw [partialDeriv_mul (by fun_prop) (analyticEverywhere_mulVec Q j z).differentiableAt, jets_coord, partialDeriv_mulVec,
      hQ.apply k j, mul_comm (z j)]
  have h3 : pd k (fun z => z ⬝ᵥ Q *ᵥ z) z = (Q *ᵥ z) k + (Q *ᵥ z) k := by
    simp only [mul_one, one_mul, h2, Finset.sum_add_distrib] at h1
    rw [h1]; congr 1
    simp [Pi.single_apply]
  rw [← h3]; unfold pd
  rw [((analyticEverywhere_quadraticForm Q).has z).cexp.fderiv]; simp

theorem jets_twist {f : (Fin g → ℂ) → ℂ} (hf : AnalyticEverywhere f) {Q : Matrix (Fin g) (Fin g) ℂ}
    (hQ : Q.IsSymm) (k l a) {F : (Fin g → ℂ) → ℂ} (hF : F = fun z => exp (z ⬝ᵥ Q *ᵥ z) * f z)
    (h : 2 * Q l k * f a ^ 2 = pd k f a * pd l f a - f a * pd k (pd l f) a) :
    F a * pd k (pd l F) a = pd k F a * pd l F a := by
  have de : ∀ z, DifferentiableAt ℂ (fun z : Fin g → ℂ => exp (z ⬝ᵥ Q *ᵥ z)) z := fun z =>
    (analyticEverywhere_quadraticForm Q z).differentiableAt.cexp
  have df := fun z => (hf z).differentiableAt
  have dl := fun z => (analyticEverywhere_mulVec Q l z).differentiableAt
  have h1 : ∀ l, pd l F = fun z => exp (z ⬝ᵥ Q *ᵥ z) * ((Q *ᵥ z) l + (Q *ᵥ z) l) * f z
      + exp (z ⬝ᵥ Q *ᵥ z) * pd l f z := fun l => funext fun z => by
    rw [hF, partialDeriv_mul (de z) (df z), partialDeriv_exp_quadraticForm hQ]
  have d2 := (hf.pd l a).differentiableAt
  rw [h1 l, h1 k, partialDeriv_add (((de a).fun_mul ((dl a).fun_add (dl a))).fun_mul (df a))
    ((de a).fun_mul d2), partialDeriv_mul ((de a).fun_mul ((dl a).fun_add (dl a))) (df a),
    partialDeriv_mul (de a) ((dl a).fun_add (dl a)), partialDeriv_mul (de a) d2, partialDeriv_add (dl a) (dl a),
    partialDeriv_exp_quadraticForm hQ, partialDeriv_mulVec, hF]
  linear_combination exp (a ⬝ᵥ Q *ᵥ a) ^ 2 * h

theorem Klein.exists_jets [NumberField K] (Θ : Klein K n g ι Rel) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (Θ' : Klein K' n g ι Rel),
      K ≤ K' ∧ Θ'.Jets := by
  obtain ⟨K', nf, T, a, le, ho, hz, h⟩ := Θ.exists_base
  let Q : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun l k =>
    (pd k (T.θ T.o) a * pd l (T.θ T.o) a - T.θ T.o a * pd k (pd l (T.θ T.o)) a)
      / (2 * T.θ T.o a ^ 2)
  have hQ : Q.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Q, Matrix.of_apply]
    rw [partialDeriv_comm₂ (T.analyticEverywhere_klein_theta _) i j, mul_comm (pd i _ a)]
  obtain ⟨S, hS, oS, -⟩ := T.quadratic Q hQ
  have rat : ∀ i z, S.θ i z / S.θ S.o z = T.θ i z / T.θ T.o z := fun i z => by
    rw [hS, hS, oS, mul_div_mul_left _ _ (exp_ne_zero _)]
  refine ⟨K', nf, S, le, S.jets_of (a := a) ?_ ?_ ?_ ?_⟩
  · rw [hS, oS]; exact mul_ne_zero (exp_ne_zero _) ho
  · intro i hi
    rw [hS] at hi ⊢
    exact mul_ne_zero (exp_ne_zero _) (hz i (right_ne_zero_of_mul hi))
  · simpa only [rat] using h
  · intro k l
    refine jets_twist (T.analyticEverywhere_klein_theta T.o) hQ k l a (funext fun z => by rw [hS, oS]) ?_
    simp only [Q, Matrix.of_apply]
    field_simp

end MumfordTateTateForms
