import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.FlatTranslations
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.FockAnticommutation

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset
open scoped ContDiff

variable {n : ℕ} (e e' : Bool)

attribute [-simp] Fintype.sum_sum_type

def ac {A : Type*} [Ring A] (a b : A) : A := a * b + b * a

lemma ac_comm {A : Type*} [Ring A] (a b : A) : ac a b = ac b a := add_comm _ _

lemma ac_sum {A ι κ : Type*} [Ring A] [Fintype ι] [Fintype κ] (a : ι → A) (b : κ → A) :
    ac (∑ i, a i) (∑ j, b j) = ∑ i, ∑ j, ac (a i) (b j) := by
  simp only [ac, sum_mul_sum, sum_add_distrib]; rw [sum_comm (γ := κ)]

lemma ac_wedge (a b : Idx n) : ac (wedge a) (wedge b) = 0 := by
  ext1 w; simp [ac, ExteriorFockSpace.wedge_wedge a b]

lemma ac_contract (a b : Idx n) : ac (contract a) (contract b) = 0 := by
  ext1 w; simp [ac, ExteriorFockSpace.contract_contract a b]

lemma ac_wedge_contract (a b : Idx n) : ac (wedge a) (contract b) = if b = a then 1 else 0 := by
  ext1 w; rw [ac_comm]; refine (ExteriorFockSpace.contract_wedge b a w).trans ?_; split_ifs <;> rfl

lemma ac_mul_cliff (h k : Coef n) (A B) : ac (mul h * cliff A) (mul k * cliff B) = mul (h * k) * cliff (ac A B) :=
  FormOperator.ext fun W x _ => by simp [ac, smul_comm (h x) (k x)]

lemma ac_wd_mul (X : SmoothVectorField n) (k : Coef n) (A B) : ac (cliff A * wd e X) (mul k * cliff B) =
    mul k * cliff (ac A B) * wd e X + mul (k.der e X) * cliff (A * B) := by
  rw [ac, mul_assoc, ← mul_assoc (wd e X), wd_mul, add_mul, mul_assoc _ (wd e X), wd_cliff]
  exact FormOperator.ext fun W x _ => by simp [ac]; abel

lemma wedgeOp_apply (h : Period n → Coef n) (W : Forms n) (x) :
    wedgeOp e h W x = ∑ a, tw e (h a x) • wedge (idx e a) (W x) := by simp [wedgeOp]

lemma contractOp_apply (h : Period n → Coef n) (W : Forms n) (x) :
    contractOp e h W x = ∑ a, tw e (h a x) • contract (idx e a) (W x) := by simp [contractOp]

variable (h k : Period n → Coef n)

lemma ac_wedgeOp : ac (wedgeOp e h) (wedgeOp e' k) = 0 := by simp [wedgeOp, ac_sum, ac_mul_cliff, ac_wedge]

lemma ac_contractOp : ac (contractOp e h) (contractOp e' k) = 0 := by
  simp [contractOp, ac_sum, ac_mul_cliff, ac_contract]

lemma ac_wedgeOp_contractOp :
    ac (wedgeOp e h) (contractOp e' k) = if e' = e then mul ((∑ a, h a * k a).bar e) else 0 := by
  simp only [wedgeOp, contractOp, ac_sum, ac_mul_cliff, ac_wedge_contract, idx_inj]
  split_ifs with c
  · subst c; simp only [true_and, apply_ite cliff, map_one, map_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact FormOperator.ext fun W x _ => by simp [sum_smul, mul_smul]
  · simp [c]

def dd (X : Period n → SmoothVectorField n) : FormOperator n := ∑ a, cliff (wedge (idx e a)) * wd e (X a)

lemma del_eq : del e = dd e fun a : Period n => constV (dir a) := rfl
lemma theta_eq : theta e = dd e (slideVectorField (n := n)) := rfl

lemma differential_apply₂ (X : Period n → SmoothVectorField n) (W : Forms n) {x} (hx : x ∈ dom n) :
    dd e X W x = ∑ a, wedge (idx e a) (wirtingerDeriv e W x (X a x)) := by simp [dd, wd_apply hx]

lemma anticommutator_differential_eq_zero {X Y : Period n → SmoothVectorField n} (L M : Period n → Point n → Point n)
    (l : ∀ a x u (t : ℂ), X a (x + t • u) = X a x + t • L a u)
    (m : ∀ a x u (t : ℂ), Y a (x + t • u) = Y a x + t • M a u)
    (s : ∀ a b x, M b (X a x) - L a (Y b x) = M a (X b x) - L b (Y a x)) : ac (dd e X) (dd e' Y) = 0 := by
  have k (a b : Idx n) (X Y : SmoothVectorField n) : ac (cliff (wedge a) * wd e X) (cliff (wedge b) * wd e' Y) =
      cliff (wedge a) * cliff (wedge b) * (wd e X * wd e' Y - wd e' Y * wd e X) := by
    rw [ac, mul_assoc, ← mul_assoc (wd e X), wd_cliff, mul_assoc _ (wd e' Y), ← mul_assoc (wd e' Y), wd_cliff]
    exact FormOperator.ext fun W x _ => by simp [ExteriorFockSpace.wedge_wedge b a, sub_eq_add_neg]
  simp only [dd, ac_sum, k, wd_wd]
  refine FormOperator.ext fun W x hx => ?_
  simp only [LinearMap.sum_apply, Forms.sum_apply, Module.End.mul_apply, cliff_apply, LinearMap.sub_apply,
    Forms.sub_apply, wd_apply hx, SmoothVectorField.der_apply, wirtinger_of_affine_on_line ((X _).smooth.diff hx) (l _ _ _),
    wirtinger_of_affine_on_line ((Y _).smooth.diff hx) (m _ _ _), LinearMap.zero_apply, Forms.zero_apply]
  by_cases c : e = e'
  · subst c
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ← wirtinger_sub_right]
    refine self_eq_neg.1 ?_
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [s, ExteriorFockSpace.wedge_wedge]
  · simp [c, Ne.symm c]

lemma slide_affine (a : Period n) (x u : Point n) (t : ℂ) : slideVectorField a (x + t • u) = slideVectorField a x + t • slide u a := by
  cases a <;> ext <;> simp [slide] <;> ring

lemma ac_del_del : ac (del e) (del e' : FormOperator n) = 0 :=
  anticommutator_differential_eq_zero e e' (X := fun a => constV (dir a)) (Y := fun a => constV (dir a)) 0 0 (by simp) (by simp) (by simp)

lemma ac_del_theta : ac (del e) (theta e' : FormOperator n) = 0 :=
  anticommutator_differential_eq_zero e e' (X := fun a => constV (dir a)) 0 (fun a u => slide u a) (by simp) slide_affine fun a b x => by
    cases a <;> cases b <;> simp [slide, dir]

lemma ac_theta_theta : ac (theta e) (theta e' : FormOperator n) = 0 :=
  anticommutator_differential_eq_zero e e' (fun a u => slide u a) (fun a u => slide u a) slide_affine slide_affine fun a b x => by
    cases a <;> cases b <;> simp [slide]

lemma ac_add_left {A : Type*} [Ring A] (a b c : A) : ac (a + b) c = ac a c + ac b c := by
  unfold ac; noncomm_ring
lemma ac_add_right {A : Type*} [Ring A] (a b c : A) : ac c (a + b) = ac c a + ac c b := by
  unfold ac; noncomm_ring
lemma ac_sub_left {A : Type*} [Ring A] (a b c : A) : ac (a - b) c = ac a c - ac b c := by
  unfold ac; noncomm_ring
lemma ac_sub_right {A : Type*} [Ring A] (a b c : A) : ac c (a - b) = ac c a - ac c b := by
  unfold ac; noncomm_ring

lemma sq_of_ac {A : FormOperator n} (h : ac A A = 0) : A * A = 0 := by
  rw [ac, ← two_smul ℂ] at h; simpa using h

theorem d₁_d₁ : d₁ * d₁ = (0 : FormOperator n) := sq_of_ac <| by
  simp only [d₁, ac_add_left, ac_add_right, ac_comm (theta _) (del _), ac_del_del, ac_del_theta,
    ac_theta_theta, add_zero]

theorem d₂_d₂ : d₂ * d₂ = (0 : FormOperator n) := sq_of_ac <| by
  simp only [d₂, ac_sub_left, ac_sub_right, ac_comm (theta _) (del _), ac_del_del, ac_del_theta,
    ac_theta_theta, sub_zero]

theorem d₂_d₁ : d₂ * d₁ = -(d₁ * d₂ : FormOperator n) := eq_neg_of_add_eq_zero_left <| show ac d₂ d₁ = 0 by
  simp only [d₁, d₂, ac_sub_left, ac_add_right, ac_comm (theta _) (del _), ac_del_del, ac_del_theta,
    ac_theta_theta, sub_zero, add_zero]

@[simp] lemma d₁_d₁_apply (W : Forms n) : d₁ (d₁ W) = 0 := congr($d₁_d₁ W)
@[simp] lemma d₂_d₂_apply (W : Forms n) : d₂ (d₂ W) = 0 := congr($d₂_d₂ W)
lemma d₂_d₁_apply (W : Forms n) : d₂ (d₁ W) = -d₁ (d₂ W) := congr($d₂_d₁ W)

theorem d₁_hat (K : FormOperator n) : Commute d₁ (hat K) := LinearMap.ext fun W => by simp [hat, d₂_d₁_apply]
theorem d₂_hat (K : FormOperator n) : Commute d₂ (hat K) := LinearMap.ext fun W => by simp [hat, d₂_d₁_apply]

def invs (n : ℕ) : Subalgebra ℂ (Coef n) where
  carrier := {h | ∀ e, mul (h.bar e) ∈ ops n}
  mul_mem' {h k} a b e := by
    rw [mul_congr (k := h.bar e * k.bar e) (by simp), map_mul]; exact mul_mem (a e) (b e)
  add_mem' {h k} a b e := by
    rw [mul_congr (k := h.bar e + k.bar e) (by simp), map_add]; exact add_mem (a e) (b e)
  algebraMap_mem' c e := by
    rw [mul_congr (k := algebraMap ℂ _ (tw e c)) (by simp), AlgHom.commutes]; exact algebraMap_mem _ _

lemma mem_invariants_congr {h k : Coef n} (a : k ∈ invs n) (c : ∀ x ∈ dom n, h x = k x) : h ∈ invs n := fun e => by
  rw [mul_congr (k := k.bar e) fun x hx => by simp [c x hx]]; exact a e

lemma bar_mem {h : Coef n} (a : h ∈ invs n) : h.bar e ∈ invs n := fun e' => by
  rw [mul_congr (k := h.bar (e' != e)) (by simp)]; exact a _

lemma mul_mem_ops {h : Coef n} (a : h ∈ invs n) : mul h ∈ ops n := a false

lemma IsBase.mem {h : Coef n} (b : IsBase h) : h ∈ invs n := fun e => by
  obtain ⟨H, s, c⟩ := b
  exact IsGen.mem (.base ⟨fun z => tw e (H z), fun z p q => (contDiff_tw e).contDiffAt.comp z (s z p q),
    fun x hx => by simp [c x hx]⟩)

lemma isBase_pCoord (i : Fin n) : IsBase (pC i) := ⟨fun z => z.1 i, fun _ _ _ => by fun_prop, fun _ _ => rfl⟩
lemma isBase_detCoef : IsBase (detCoef : Coef n) := ⟨fun z => z.2.1, fun _ _ _ => by fun_prop, fun _ _ => rfl⟩
lemma isBase_yCoord : IsBase (yC : Coef n) := ⟨fun z => z.2.2, fun _ _ _ => by fun_prop, fun _ _ => yC_apply_eq_yAt _⟩
lemma isBase_ellCoef (a j : Fin n) : IsBase (ellCoef a j) := ⟨fun z => ell z.1 a j,
  fun z p _ => ContDiffAt.comp (g := fun p => ell p a j) z (contDiffAt_ell p a j) contDiffAt_fst, fun _ _ => rfl⟩
lemma isBase_reciprocalLengthCoef : IsBase (reciprocalLengthCoef : Coef n) := ⟨fun z => (len z.1 : ℂ)⁻¹,
  fun z p _ => ContDiffAt.comp (g := fun p => (len p : ℂ)⁻¹) z (contDiffAt_len_inv p) contDiffAt_fst, fun _ _ => rfl⟩
lemma βC_mem (i : Fin n) : βC i ∈ invs n := fun e => IsGen.mem (.beta e i)

variable {h k}

lemma wedgeOp_mem (c : Period n → Coef n) (i : ∀ b, c b ∈ invs n)
    (s : ∀ x ∈ dom n, ∀ a, h a x = ∑ b, c b x * coframe b a x) : wedgeOp e h ∈ ops n := by
  convert sum_mem (t := univ) fun b _ => mul_mem (i b e) (IsGen.wedge e b).mem
  refine FormOperator.ext fun W x hx => ?_
  simp [wedgeOp_apply, s x hx, sum_smul, smul_sum, mul_smul]; exact sum_comm

lemma contractOp_mem (c : Period n → Coef n) (i : ∀ b, c b ∈ invs n)
    (s : ∀ x ∈ dom n, ∀ a, h a x = ∑ b, c b x * dualFrame b a x) : contractOp e h ∈ ops n := by
  convert sum_mem (t := univ) fun b _ => mul_mem (i b e) (IsGen.contract e b).mem
  refine FormOperator.ext fun W x hx => ?_
  simp [contractOp_apply, s x hx, sum_smul, smul_sum, mul_smul]; exact sum_comm

abbrev CoordinateIndex (n : ℕ) := (Fin n × Fin n) ⊕ Period n

def coord (ξ : Point n) : CoordinateIndex n → ℂ := Sum.elim (fun a => ξ.1 a.1 a.2) (Sum.elim ξ.2.1 ξ.2.2)

def axis : CoordinateIndex n → Point n := Sum.elim (fun a => (fun i j => if (i, j) = a then 1 else 0, 0, 0)) dir

lemma sum_axis (ξ : Point n) : ∑ a, coord ξ a • axis a = ξ := by
  ext <;> simp [Fintype.sum_sum_type, coord, axis, dir, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

lemma wirtinger_frameAt (F : Point n → ExteriorFockSpace (Idx n)) (x ξ : Point n) :
    wirtingerDeriv e F x (frameAt x ξ) = ∑ a, tw e (coord ξ a) • wirtingerDeriv e F x (frameAt x (axis a)) := by
  conv_lhs => rw [← sum_axis ξ]
  simp only [frameAt_sum, frameAt_smul, wirtinger_sum_right, wirtinger_smul_right]

lemma wd_mem {X : SmoothVectorField n} (A : Fin n → Fin n → Coef n) (c s : Fin n → Coef n) (hA : ∀ i j, A i j ∈ invs n)
    (hc : ∀ i, c i ∈ invs n) (hs : ∀ i, s i ∈ invs n)
    (k : ∀ x ∈ dom n, X x = frameAt x (fun i j => A i j x, fun i => c i x, fun i => s i x)) : wd e X ∈ ops n := by
  let h : CoordinateIndex n → Coef n := Sum.elim (fun a => A a.1 a.2) (Sum.elim c s)
  have i (a) : h a ∈ invs n := by rcases a with a | a | a; exacts [hA _ _, hc _, hs _]
  convert sum_mem (t := univ) fun a _ => mul_mem (i a e) (IsGen.der e (axis a)).mem
  refine wd_eq_sum e _ _ fun x hx => ?_
  simp only [k x hx, frameV_apply, ← frameAt_smul, ← frameAt_sum]
  refine congrArg _ ((sum_axis _).symm.trans (sum_congr rfl fun a _ => ?_))
  rcases a with a | a | a <;> rfl

theorem flatDeriv_mem_ops (v : Flat n) : flatDeriv e v ∈ ops n := by
  have i (f : Fin n → Period n) (j) : ∑ a, v (f a) • ellCoef a j ∈ invs n :=
    sum_mem fun a _ => Subalgebra.smul_mem _ (isBase_ellCoef a j).mem _
  exact wd_mem e (fun i j => pC i * ∑ a, v (.inl a) • ellCoef a j) 0 _ (fun _ _ => mul_mem (isBase_pCoord _).mem (i _ _))
    (fun _ => zero_mem _) (i .inr) fun x _ => by simp [flatVectorField_apply, gen, proj, frameAt, Pi.zero_def]

lemma sum_inv_mul {x : Point n} (hx : x ∈ dom n) (k l : Fin n) :
    ∑ i, (Matrix.of x.1)⁻¹ k i * x.1 i l = if k = l then 1 else 0 := congr($(inv_mul hx) k l)

lemma sum_mul_inv {x : Point n} (hx : x ∈ dom n) (i j : Fin n) :
    ∑ k, x.1 i k * (Matrix.of x.1)⁻¹ k j = if i = j then 1 else 0 := congr($(mul_inv hx) i j)

lemma sum_βC_mul {x : Point n} (hx : x ∈ dom n) (k : Fin n) : ∑ i, βC i x * x.1 i k = x.2.2 k := by
  simp only [βC, Coef.sum_apply, sum_mul]; rw [sum_comm]; simp [mul_assoc, ← mul_sum, sum_inv_mul hx]

lemma differential_mem_ops {X : Period n → SmoothVectorField n} (Y : Period n → SmoothVectorField n) (m : ∀ b, wd e (Y b) ∈ ops n)
    (k : ∀ x ∈ dom n, ∀ a, X a x = ∑ b, coframe b a x • Y b x) : dd e X ∈ ops n := by
  convert sum_mem (t := univ) fun b _ => mul_mem (IsGen.wedge e b).mem (m b)
  refine FormOperator.ext fun W x hx => ?_
  simp [differential_apply₂ _ _ _ hx, k x hx, wedgeOp_apply, wirtinger_sum_right, wirtinger_smul_right, wd_apply hx]; exact sum_comm

lemma single_apply' (i j : Fin n) (x : Point n) : (Pi.single i 1 : Fin n → Coef n) j x = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [h]

lemma coframe_inl (i : Fin n) (a) (x : Point n) : coframe (.inl i) a x = if a = .inl i then 1 else 0 := by
  cases a <;> simp only [coframe, Sum.elim_inl, Sum.elim_inr, single_apply'] <;> simp

lemma dualFrame_inl (i : Fin n) (a) (x : Point n) : dualFrame (.inl i) a x = if a = .inl i then 1 else 0 :=
  coframe_inl i a x

lemma del_mem : del e ∈ ops n :=
  differential_mem_ops e (X := fun a => constV (dir a)) (fun b => frameV (dir b)) (fun _ => (IsGen.der e _).mem) fun x hx a => by
    cases a <;> ext <;> simp only [Fintype.sum_sum_type, coframe, Sum.elim_inl, single_apply'] <;>
      simp [dir, frameAt, Prod.fst_sum, Prod.snd_sum, Pi.single_apply, sum_inv_mul hx, eq_comm]

lemma theta_mem : theta e ∈ ops n := by
  refine differential_mem_ops e (Sum.elim (fun i => slideVectorField (.inl i)) fun j => (slideVectorField (.inr j)).frame) ?_ fun x hx a => ?_
  · rintro (i | j)
    · exact wd_mem e (fun a b => (Pi.single i 1 : Fin n → ℂ) a • βC b) 0 0 (fun _ _ => Subalgebra.smul_mem _ (βC_mem _) _)
        (fun _ => zero_mem _) (fun _ => zero_mem _) fun x hx => by
          ext <;> simp [slide, frameAt, mul_assoc, ← mul_sum, sum_βC_mul hx]
    · exact wd_mem e (fun a b => (Pi.single j 1 : Fin n → ℂ) b • pC a) 0 0
        (fun _ _ => Subalgebra.smul_mem _ (isBase_pCoord _).mem _)
        (fun _ => zero_mem _) (fun _ => zero_mem _) fun x hx => by
          simp only [Coef.smul_apply]; ext <;> simp [slide, frameAt, SmoothVectorField.frame, Pi.single_apply]
  · cases a <;> simp only [Fintype.sum_sum_type, coframe, Sum.elim_inl, single_apply']
    · simp
    ext <;> simp [slide, frameAt, SmoothVectorField.frame, Prod.fst_sum, Prod.snd_sum, Pi.single_apply,
      mul_left_comm _ (x.2.1 _), ← mul_sum, sum_inv_mul hx, eq_comm]

theorem d₁_mem : d₁ ∈ ops n := add_mem (del_mem _) (theta_mem _)
theorem d₂_mem : d₂ ∈ ops n := sub_mem (del_mem _) (theta_mem _)

end FormsAsCovers.Infinity.Newton
