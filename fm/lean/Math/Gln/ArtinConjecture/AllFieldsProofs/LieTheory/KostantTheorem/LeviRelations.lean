import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.LeviRelationsStatement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.KostantLeviRelations
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

section ring
variable {R : Type*} [Ring R]

theorem pairRel {κ : Type*} [DecidableEq κ] (e f : κ → R) (hee : ∀ i j, e i * e j = -(e j * e i))
    (hff : ∀ i j, f i * f j = -(f j * f i)) (hef : ∀ i j, e i * f j + f j * e i = if i = j then 1 else 0)
    (i j k l : κ) :
    e i * f j * (e k * f l) - e k * f l * (e i * f j) =
      (if j = k then e i * f l else 0) - (if l = i then e k * f j else 0) := by
  have hfe : ∀ p q, f p * e q = (if p = q then 1 else 0) - e q * f p := by
    intro p q
    rw [if_congr (eq_comm (a := p)) rfl rfl, ← hef q p]
    abel
  have h1 : ∀ i j k l, e i * f j * (e k * f l) =
      (if j = k then e i * f l else 0) - e i * e k * (f j * f l) := by
    intro i j k l
    calc e i * f j * (e k * f l) = e i * (f j * e k) * f l := by simp only [mul_assoc]
      _ = _ := by
        rw [hfe]
        split_ifs <;> simp [mul_sub, sub_mul, mul_assoc]
  rw [h1, h1, hee k i, hff l j, neg_mul_neg]
  abel

theorem sumRel {κ α β : Type*} [DecidableEq κ] [DecidableEq α] [Fintype β] [DecidableEq β] (N : κ → κ → R)
    (hN : ∀ i j k l, N i j * N k l - N k l * N i j = (if j = k then N i l else 0) - (if l = i then N k j else 0))
    (m : α → β → κ) (hm : ∀ p q y z, m p y = m q z ↔ p = q ∧ y = z) (p q u v : α) :
    (∑ y, N (m p y) (m q y)) * (∑ z, N (m u z) (m v z)) - (∑ z, N (m u z) (m v z)) * (∑ y, N (m p y) (m q y)) =
      (if q = u then ∑ y, N (m p y) (m v y) else 0) - (if v = p then ∑ y, N (m u y) (m q y) else 0) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib, hN, hm]
  simp only [Finset.sum_sub_distrib, ite_and]
  congr 1
  · by_cases h : q = u <;> simp [h]
  · by_cases h : v = p <;> simp [h]

theorem subRel {ι : Type*} [DecidableEq ι] (A B : ι → ι → R)
    (hA : ∀ p q u v, A p q * A u v - A u v * A p q = (if q = u then A p v else 0) - (if v = p then A u q else 0))
    (hB : ∀ p q u v, B p q * B u v - B u v * B p q = (if q = u then B p v else 0) - (if v = p then B u q else 0))
    (hAB : ∀ p q u v, A p q * B u v = B u v * A p q) (p q u v : ι) :
    (A p q - B q p) * (A u v - B v u) - (A u v - B v u) * (A p q - B q p) =
      (if q = u then A p v - B v p else 0) - (if v = p then A u q - B q u else 0) := by
  have e : (A p q - B q p) * (A u v - B v u) - (A u v - B v u) * (A p q - B q p) =
      (A p q * A u v - A u v * A p q) + (B q p * B v u - B v u * B q p) := by
    simp only [mul_sub, sub_mul, hAB]
    abel
  rw [e, hA, hB, if_congr (eq_comm (a := p)) rfl rfl, if_congr (eq_comm (a := u)) rfl rfl]
  split_ifs <;> abel

theorem addRel {ι : Type*} [DecidableEq ι] (A B : ι → ι → R)
    (hA : ∀ p q u v, A p q * A u v - A u v * A p q = (if q = u then A p v else 0) - (if v = p then A u q else 0))
    (hB : ∀ p q u v, B p q * B u v - B u v * B p q = (if q = u then B p v else 0) - (if v = p then B u q else 0))
    (hAB : ∀ p q u v, A p q * B u v = B u v * A p q) (p q u v : ι) :
    (A p q + B p q) * (A u v + B u v) - (A u v + B u v) * (A p q + B p q) =
      (if q = u then A p v + B p v else 0) - (if v = p then A u q + B u q else 0) := by
  have e : (A p q + B p q) * (A u v + B u v) - (A u v + B u v) * (A p q + B p q) =
      (A p q * A u v - A u v * A p q) + (B p q * B u v - B u v * B p q) := by
    simp only [mul_add, add_mul, hAB]
    abel
  rw [e, hA, hB]
  split_ifs <;> abel

end ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def epsL {d : ℕ} (j : Fin d) : Module.End ℂ (Finset (Fin d) → V) where
  toFun := eps j
  map_add' φ ψ := by funext S; simp only [eps, Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by
    funext S; simp only [eps, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm c]

def contractionLinearMap {d : ℕ} (j : Fin d) : Module.End ℂ (Finset (Fin d) → V) where
  toFun := iota j
  map_add' φ ψ := by funext S; simp only [iota, Pi.add_apply]; split_ifs <;> simp
  map_smul' c φ := by
    funext S; simp only [iota, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm c]

def pwL {d : ℕ} (A : Module.End ℂ V) : Module.End ℂ (Finset (Fin d) → V) where
  toFun := pw A
  map_add' φ ψ := by funext S; simp [pw]
  map_smul' c φ := by funext S; simp [pw]

theorem rootVectorIndex_inj {r a b : ℕ} (t : Fin r) (x x' : Fin a) (y y' : Fin b) :
    rootVectorIndex t x y = rootVectorIndex t x' y' ↔ x = x' ∧ y = y' := by
  simp [rootVectorIndex]

theorem wedge_contraction_pair_commutator (hCAR : CanonicalAnticommutationRelations) {d : ℕ} (i j k l : Fin d) :
    epsL i * contractionLinearMap j * (epsL k * contractionLinearMap l) - epsL k * contractionLinearMap l * (epsL i * contractionLinearMap j) =
      (if j = k then (epsL i * contractionLinearMap l : Module.End ℂ (Finset (Fin d) → V)) else 0) -
        (if l = i then epsL k * contractionLinearMap j else 0) := by
  refine pairRel epsL contractionLinearMap ?_ ?_ ?_ i j k l
  · exact fun i j => LinearMap.ext fun φ => (hCAR.1 V d i j φ 1).1
  · exact fun i j => LinearMap.ext fun φ => (hCAR.1 V d i j φ 1).2.1
  · intro i j
    refine LinearMap.ext fun φ => ((hCAR.1 V d i j φ 1).2.2.1).trans ?_
    split_ifs <;> rfl

theorem pointwise_comm_wedge_contraction (hCAR : CanonicalAnticommutationRelations) {d : ℕ} (A : Module.End ℂ V) (i j : Fin d) :
    pwL A * (epsL i * contractionLinearMap j) = epsL i * contractionLinearMap j * pwL A := by
  refine LinearMap.ext fun φ => ?_
  show pw A (eps i (iota j φ)) = eps i (iota j (pw A φ))
  rw [(hCAR.1 V d j j φ A).2.2.2.2.1, (hCAR.1 V d i i (iota j φ) A).2.2.2.1]

theorem pointwise_gl_commutator {n d : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (h : GlRel E) (k l m p : Fin n) :
    (pwL (E k l) * pwL (E m p) - pwL (E m p) * pwL (E k l) : Module.End ℂ (Finset (Fin d) → V)) =
      (if l = m then pwL (E k p) else 0) - (if p = k then pwL (E m l) else 0) := by
  refine LinearMap.ext fun φ => funext fun S => (LinearMap.congr_fun (h k l m p) (φ S)).trans ?_
  split_ifs <;> rfl

variable {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)

theorem firstLeviOperator_eq (x x' : Fin a) (φ : Finset (Fin (r * (a * b))) → V) :
    GxM E t x x' φ = (pwL (E t (Fin.castAdd b x) (Fin.castAdd b x')) -
      ∑ y : Fin b, epsL (rootVectorIndex t x' y) * contractionLinearMap (rootVectorIndex t x y)) φ := by
  funext S
  simp [GxM, pwL, pw, epsL, contractionLinearMap, LinearMap.sum_apply, Finset.sum_apply]

theorem secondLeviOperator_eq (y y' : Fin b) (φ : Finset (Fin (r * (a * b))) → V) :
    GyM E t y y' φ = (pwL (E t (Fin.natAdd a y) (Fin.natAdd a y')) +
      ∑ x : Fin a, epsL (rootVectorIndex t x y) * contractionLinearMap (rootVectorIndex t x y')) φ := by
  funext S
  simp [GyM, pwL, pw, epsL, contractionLinearMap, LinearMap.sum_apply, Finset.sum_apply]

theorem firstLeviOperator_commutator (hCAR : CanonicalAnticommutationRelations) (h : GlRel (E t)) (x1 x2 x3 x4 : Fin a) (φ : Finset (Fin (r * (a * b))) → V) :
    GxM E t x1 x2 (GxM E t x3 x4 φ) - GxM E t x3 x4 (GxM E t x1 x2 φ) =
      (if x2 = x3 then GxM E t x1 x4 φ else 0) - (if x4 = x1 then GxM E t x3 x2 φ else 0) := by
  have key := subRel (R := Module.End ℂ (Finset (Fin (r * (a * b))) → V))
    (fun (p q : Fin a) => pwL (E t (Fin.castAdd b p) (Fin.castAdd b q)))
    (fun p q => ∑ y : Fin b, epsL (rootVectorIndex t p y) * contractionLinearMap (rootVectorIndex t q y))
    (fun i j k l => by
      have hr := pointwise_gl_commutator (d := r * (a * b)) (E t) h (Fin.castAdd b i) (Fin.castAdd b j) (Fin.castAdd b k) (Fin.castAdd b l)
      simp only [Fin.castAdd_inj] at hr
      exact hr)
    (sumRel (fun i j => (epsL i * contractionLinearMap j : Module.End ℂ (Finset (Fin (r * (a * b))) → V))) (wedge_contraction_pair_commutator hCAR)
      (fun p y => rootVectorIndex t p y) (fun p q y z => rootVectorIndex_inj t p q y z))
    (fun p q u v => by simp only [Finset.mul_sum, Finset.sum_mul, pointwise_comm_wedge_contraction hCAR]) x1 x2 x3 x4
  simp only [firstLeviOperator_eq]
  refine (LinearMap.congr_fun key φ).trans ?_
  split_ifs <;> rfl

theorem secondLeviOperator_commutator (hCAR : CanonicalAnticommutationRelations) (h : GlRel (E t)) (y1 y2 y3 y4 : Fin b) (φ : Finset (Fin (r * (a * b))) → V) :
    GyM E t y1 y2 (GyM E t y3 y4 φ) - GyM E t y3 y4 (GyM E t y1 y2 φ) =
      (if y2 = y3 then GyM E t y1 y4 φ else 0) - (if y4 = y1 then GyM E t y3 y2 φ else 0) := by
  have key := addRel (R := Module.End ℂ (Finset (Fin (r * (a * b))) → V))
    (fun (p q : Fin b) => pwL (E t (Fin.natAdd a p) (Fin.natAdd a q)))
    (fun p q => ∑ x : Fin a, epsL (rootVectorIndex t x p) * contractionLinearMap (rootVectorIndex t x q))
    (fun i j k l => by
      have hr := pointwise_gl_commutator (d := r * (a * b)) (E t) h (Fin.natAdd a i) (Fin.natAdd a j) (Fin.natAdd a k) (Fin.natAdd a l)
      simp only [Fin.natAdd_inj] at hr
      exact hr)
    (sumRel (fun i j => (epsL i * contractionLinearMap j : Module.End ℂ (Finset (Fin (r * (a * b))) → V))) (wedge_contraction_pair_commutator hCAR)
      (fun p x => rootVectorIndex t x p) (fun p q y z => (rootVectorIndex_inj t y z p q).trans and_comm))
    (fun p q u v => by simp only [Finset.mul_sum, Finset.sum_mul, pointwise_comm_wedge_contraction hCAR]) y1 y2 y3 y4
  simp only [secondLeviOperator_eq]
  refine (LinearMap.congr_fun key φ).trans ?_
  split_ifs <;> rfl

end ArtinAllFieldsLemmas.KostantLeviRelations

theorem ArtinAllFieldsProofs.P3_11.kosLeviM_holds : ArtinAllFieldsProofs.P3_11.KosLeviM := by
  unfold ArtinAllFieldsProofs.P3_11.KosLeviM
  intro hCAR V _ _ r a b E t h φ
  exact ⟨fun x1 x2 x3 x4 => ArtinAllFieldsLemmas.KostantLeviRelations.firstLeviOperator_commutator E t hCAR h x1 x2 x3 x4 φ,
    fun y1 y2 y3 y4 => ArtinAllFieldsLemmas.KostantLeviRelations.secondLeviOperator_commutator E t hCAR h y1 y2 y3 y4 φ⟩
