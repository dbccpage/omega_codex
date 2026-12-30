import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.FirstOrderTraces.Relations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceCharacterZeroPairing
open ArtinAllFields.EisensteinLadder

variable {n : ℕ} {Ω Γ : Type} [Field Ω] [Monoid Γ]

theorem span_levi {x : ConeRepresentation n Γ Ω} (hx : ∃ f, frameDet (full x) f ≠ 0) :
    Submodule.span Ω (Set.range (levi x)) = ⊤ := by
  obtain ⟨f, hf⟩ := hx
  refine Submodule.eq_top_iff'.mpr fun t => ?_
  obtain ⟨v, hv⟩ := vecMul_frame (full x) f hf (fun a => if h : Same a.1 a.2 then t ⟨a, h⟩ else 0)
  have : t = ∑ a, v a • levi x (f a) := by
    funext b
    have := congrFun hv b.1
    simp only [Finset.sum_apply, Pi.smul_apply, full, dif_pos b.2] at this
    simpa [Finset.sum_apply, levi] using this.symm
  rw [this]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem exists_levi_frame {x : ConeRepresentation n Γ Ω} (hx : ∃ f, frameDet (full x) f ≠ 0) :
    ∃ f, frameDet (levi x) f ≠ 0 := exists_frame _ (span_levi hx)

def lin (x : ConeRepresentation n Γ Ω) : MonoidAlgebra Ω Γ →ₐ[Ω] Cone n (0 : Ω) := MonoidAlgebra.lift Ω _ Γ x

@[simp] theorem lin_of (x : ConeRepresentation n Γ Ω) (g : Γ) : lin x (MonoidAlgebra.of Ω Γ g) = x g :=
  MonoidAlgebra.lift_of _ g

@[simp] theorem lin_single (x : ConeRepresentation n Γ Ω) (g : Γ) : lin x (MonoidAlgebra.single g 1) = x g :=
  lin_of x g

theorem lin_surjective {x : ConeRepresentation n Γ Ω} (hx : ∃ f, frameDet (full x) f ≠ 0) : Function.Surjective (lin x) := by
  obtain ⟨f, hf⟩ := hx
  intro M
  obtain ⟨v, hv⟩ := vecMul_frame (full x) f hf (fun a => M.m a.1 a.2)
  refine ⟨∑ a, v a • MonoidAlgebra.of Ω Γ (f a), ?_⟩
  have hm : ∀ (s : Finset (Full n)) (w : Full n → Cone n (0 : Ω)), (∑ a ∈ s, w a).m = ∑ a ∈ s, (w a).m := fun s w =>
    map_sum (⟨⟨fun y => y.m, rfl⟩, fun _ _ => rfl⟩ : Cone n (0 : Ω) →+ _) w s
  ext i k
  have := congrFun hv (i, k)
  simp only [map_sum, map_smul, lin_of, hm, Matrix.sum_apply]
  simpa [Finset.sum_apply, full] using this

def leviLin (x : ConeRepresentation n Γ Ω) : MonoidAlgebra Ω Γ →ₗ[Ω] (Levi n → Ω) where
  toFun z a := (lin x z).m a.1.1 a.1.2
  map_add' z w := by funext a; simp
  map_smul' r z := by funext a; simp

theorem span_of : Submodule.span Ω (Set.range (MonoidAlgebra.of Ω Γ)) = ⊤ :=
  Submodule.eq_top_iff'.mpr fun z => by
    induction z using MonoidAlgebra.induction_on with
    | of g => exact Submodule.subset_span ⟨g, rfl⟩
    | add p q hp hq => exact Submodule.add_mem _ hp hq
    | smul r p hp => exact Submodule.smul_mem _ _ hp

def Zero' (a : Cone n (0 : Ω)) : Prop := ∀ i k, Same i k → a.m i k = 0

def Proj (a : Cone n (0 : Ω)) : Prop := ∀ i k, Same i k → a.m i k = if i = Fin.last n then 1 else 0

theorem mul_same (a b : Cone n (0 : Ω)) {i k : Fin (n+1)} (h : Same i k) :
    (a * b).m i k = ∑ j, if Same i j then a.m i j * b.m j k else 0 := by
  rw [Cone.mul_m]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : Same i j <;> simp [coneStructureConst, h, hj]

theorem Proj.mul_left {z : Cone n (0 : Ω)} (hz : Proj z) (a : Cone n (0 : Ω)) {i k : Fin (n+1)}
    (h : Same i k) : (z * a).m i k = if i = Fin.last n then a.m i k else 0 := by
  rw [mul_same z a h]
  by_cases hi : i = Fin.last n
  · rw [if_pos hi, Finset.sum_eq_single i]
    · rw [if_pos (show Same _ _ from Iff.rfl), hz i i Iff.rfl, if_pos hi, one_mul]
    · intro j _ hj
      rw [if_neg]
      intro hs
      exact hj ((hs.mp hi).trans hi.symm)
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hs
    · simp [hz i j hs, hi]
    · rfl

theorem Proj.mul_right {z : Cone n (0 : Ω)} (hz : Proj z) (a : Cone n (0 : Ω)) {i k : Fin (n+1)}
    (h : Same i k) : (a * z).m i k = if i = Fin.last n then a.m i k else 0 := by
  rw [mul_same a z h]
  by_cases hi : i = Fin.last n
  · obtain rfl : k = i := (h.mp hi).trans hi.symm
    rw [if_pos hi, Finset.sum_eq_single k]
    · rw [if_pos (show Same _ _ from Iff.rfl), hz k k Iff.rfl, if_pos hi, mul_one]
    · intro j _ hj
      rw [if_neg]
      intro hs
      exact hj ((hs.mp hi).trans hi.symm)
    · simp
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hs
    · have hj : ¬ j = Fin.last n := fun hj => hi (hs.mpr hj)
      have hjk : Same j k := ⟨fun hj' => absurd hj' hj, fun hk => absurd (h.mpr hk) hi⟩
      simp [hz j k hjk, hj]
    · rfl

theorem nn_mul (a b : Cone n (0 : Ω)) : (a * b).m (Fin.last n) (Fin.last n) =
    a.m (Fin.last n) (Fin.last n) * b.m (Fin.last n) (Fin.last n) := by
  rw [mul_same a b Iff.rfl, Finset.sum_eq_single (Fin.last n)]
  · rw [if_pos (show Same _ _ from Iff.rfl)]
  · intro j _ hj
    rw [if_neg]
    intro hs
    exact hj (hs.mp rfl)
  · simp

def rho (a : Cone n (0 : Ω)) : Matrix (Fin (n+1)) (Fin (n+1)) Ω :=
  Matrix.of fun i k => if Same i k ∧ i ≠ Fin.last n then a.m i k else 0

theorem rho_mul (a b : Cone n (0 : Ω)) : rho (a * b) = rho a * rho b := by
  ext i k
  simp only [rho, Matrix.mul_apply, Matrix.of_apply]
  by_cases hi : i = Fin.last n
  · simp [hi]
  by_cases hk : k = Fin.last n
  · have : ¬ Same i k := fun h => hi (h.mpr hk)
    rw [if_neg (fun h => this h.1)]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    by_cases hj : j = Fin.last n <;> simp [Same, hi, hj, hk]
  have h : Same i k := by simp [Same, hi, hk]
  rw [if_pos ⟨h, hi⟩, mul_same a b h]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = Fin.last n <;> simp [Same, hi, hj, hk]

theorem rho_trace (a : Cone n (0 : Ω)) :
    (rho a).trace = a.m.trace - a.m (Fin.last n) (Fin.last n) := by
  rw [eq_sub_iff_add_eq, Matrix.trace, Matrix.trace, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [rho, Same, Fin.castSucc_ne_last]

def nn : Cone n (0 : Ω) →ₐ[Ω] Ω where
  toFun a := a.m (Fin.last n) (Fin.last n)
  map_one' := by simp
  map_mul' := nn_mul
  map_zero' := by simp
  map_add' a b := by simp
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

theorem nn_apply (a : Cone n (0 : Ω)) : nn a = a.m (Fin.last n) (Fin.last n) := rfl

theorem proj_one_iff (a : Cone n (0 : Ω)) : Proj a ↔ rho a = 0 ∧ nn a = 1 := by
  constructor
  · intro h
    refine ⟨?_, by simp [nn_apply, h _ _ Iff.rfl]⟩
    ext i k
    simp only [rho, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hh
    · simp [h i k hh.1, hh.2]
    · rfl
  · rintro ⟨h1, h2⟩ i k h
    by_cases hi : i = Fin.last n
    · simp [hi, h.mp hi, ← nn_apply, h2]
    · simpa [rho, h, hi] using congrFun (congrFun h1 i) k

theorem Proj.poly {y : Cone n (0 : Ω)} (hy : Proj y) : Proj (3 • (y * y) - 2 • (y * y * y)) := by
  intro i k h
  rw [Cone.sub_m, Cone.smul_m, Cone.smul_m, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    hy.mul_right (y * y) h, hy.mul_right y h, hy i k h]
  split_ifs <;> simp <;> norm_num

section
variable {A : Type} [Ring A] [Algebra Ω A] (X : A →ₐ[Ω] Cone n (0 : Ω)) (E : A →ₗ[Ω] Ω)

theorem sq_sub (y : A) :
    (3 • (y * y) - 2 • (y * y * y)) * (3 • (y * y) - 2 • (y * y * y)) - (3 • (y * y) - 2 • (y * y * y)) =
      (y * y - y) * ((y * y - y) * (4 • (y * y - y) - 3 • 1)) := by
  noncomm_ring

def Trivial' : Prop := ∀ a b : A, Zero' (X a) → Zero' (X b) → E (a * b) = 0

theorem zero_mul_of {z : A} (hz : Zero' (X z)) (b : A) : Zero' (X (z * b)) := by
  intro i k h
  rw [map_mul, mul_same _ _ h]
  exact Finset.sum_eq_zero fun j _ => by
    by_cases hs : Same i j <;> simp [hs, hz i j]

theorem sq_kill (hE : Trivial' X E) {y : A} (hy : Proj (X y)) (b : A) :
    E (((3 • (y * y) - 2 • (y * y * y)) * (3 • (y * y) - 2 • (y * y * y)) -
      (3 • (y * y) - 2 • (y * y * y))) * b) = 0 := by
  have hu : Zero' (X (y * y - y)) := fun i k h => by
    rw [map_sub, map_mul, Cone.sub_m, Matrix.sub_apply, hy.mul_left _ h, hy i k h]
    split_ifs <;> simp
  rw [sq_sub, mul_assoc]
  exact hE _ _ hu (zero_mul_of X (zero_mul_of X hu _) b)

variable (hE : Trivial' X E) (ht : ∀ a b, E (a * b) = E (b * a))
include hE ht

theorem additive {ε a b : A} (hε : Proj (X ε)) (he : ∀ c, E ((ε * ε - ε) * c) = 0)
    (ha : (X a).m (Fin.last n) (Fin.last n) = 0) (hb : (X b).m (Fin.last n) (Fin.last n) = 0) :
    E (ε * (a * b)) = 0 := by
  have hl : ∀ c : A, (X c).m (Fin.last n) (Fin.last n) = 0 → Zero' (X (ε * c)) ∧ Zero' (X (c * ε)) := by
    intro c hc
    constructor <;> intro i k h <;> rw [map_mul]
    · rw [hε.mul_left _ h]; split_ifs with hi
      · rw [hi, h.mp hi, hc]
      · rfl
    · rw [hε.mul_right _ h]; split_ifs with hi
      · rw [hi, h.mp hi, hc]
      · rfl
  have h1 : E ((ε * a) * (ε * b)) = 0 := hE _ _ (hl a ha).1 (hl b hb).1
  have hc : Zero' (X (a * ε - ε * a)) := fun i k h => by
    rw [map_sub, map_mul, map_mul, Cone.sub_m, Matrix.sub_apply, hε.mul_left _ h, hε.mul_right _ h, sub_self]
  have h2 : E (ε * ((a * ε - ε * a) * b)) = 0 := by
    rw [ht, mul_assoc]
    exact hE _ _ hc (hl b hb).2
  have h3 : E (ε * a * (ε * b)) - E (ε * ((a * ε - ε * a) * b)) - E ((ε * ε - ε) * (a * b)) =
      E (ε * (a * b)) := by
    rw [← map_sub, ← map_sub]; congr 1; noncomm_ring
  rw [← h3, h1, h2, he]; simp

theorem indep {ε ε' : A} (hε : Proj (X ε)) (hε' : Proj (X ε')) (he : ∀ c, E ((ε * ε - ε) * c) = 0)
    (he' : ∀ c, E ((ε' * ε' - ε') * c) = 0) (g : A) : E (ε' * g) = E (ε * g) := by
  obtain ⟨δ, rfl⟩ : ∃ δ, ε' = ε + δ := ⟨ε' - ε, by abel⟩
  have hδ : Zero' (X δ) := fun i k h => by
    have := hε' i k h
    rwa [map_add, Cone.add_m, Matrix.add_apply, hε i k h, add_eq_left] at this
  have hd : ∀ c, E (δ * c) = E (ε * δ * c) + E (δ * ε * c) := fun c => by
    have h1 := he' c
    have h2 : E (δ * δ * c) = 0 := by rw [mul_assoc]; exact hE _ _ hδ (zero_mul_of X hδ c)
    have h3 := he c
    have : E (((ε + δ) * (ε + δ) - (ε + δ)) * c) =
        E ((ε * ε - ε) * c) + E (ε * δ * c) + E (δ * ε * c) + E (δ * δ * c) - E (δ * c) := by
      simp only [← map_add, ← map_sub]; congr 1; noncomm_ring
    rw [h1, h3, h2] at this
    linear_combination this
  have hm : ∀ c, E (ε * δ * ε * c) = 0 := fun c => by
    have h1 := hd (c * ε)
    rw [ht δ (c * ε), ht (ε * δ) (c * ε), ht (δ * ε) (c * ε)] at h1
    have a1 : E (c * ε * (ε * δ)) = E (c * ε * δ) := by
      have := he (δ * c)
      rw [ht, sub_eq_add_neg] at this
      have e : E (δ * c * (ε * ε + -ε)) = 0 := this
      rw [mul_assoc δ c, ht δ] at e
      rw [← sub_eq_zero, ← map_sub, ← e]; congr 1; noncomm_ring
    rw [a1] at h1
    have a2 : E (c * ε * (δ * ε)) = 0 := by linear_combination -h1
    rw [ht] at a2
    rw [show ε * δ * ε * c = ε * (δ * ε * c) by noncomm_ring, ht]
    rw [show δ * ε * c * ε = δ * ε * (c * ε) by noncomm_ring]
    exact a2
  have hz : Zero' (X (g * ε - ε * g * ε)) := fun i k h => by
    rw [map_sub, map_mul, map_mul, map_mul, Cone.sub_m, Matrix.sub_apply, hε.mul_right _ h, hε.mul_right _ h,
      hε.mul_left _ h]
    split_ifs <;> simp
  have hz' : Zero' (X (ε * g - ε * g * ε)) := fun i k h => by
    rw [map_sub, map_mul, map_mul, Cone.sub_m, Matrix.sub_apply, hε.mul_right _ h, map_mul, hε.mul_left _ h]
    split_ifs <;> simp
  have k1 : E (ε * δ * g) = E (δ * (ε * g * ε)) := by
    have := hE _ _ hδ hz
    rw [mul_assoc, ht, mul_assoc]
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  have k2 : E (δ * ε * g) = E (δ * (ε * g * ε)) := by
    have := hE _ _ hδ hz'
    rw [mul_assoc]
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  have k3 : E (δ * (ε * g * ε)) = 0 := by
    rw [show δ * (ε * g * ε) = (δ * ε * g) * ε by noncomm_ring, ht, ← hm g]
    congr 1; noncomm_ring
  rw [add_mul, map_add, hd g, k1, k2, k3]; simp

end

variable [CharZero Ω]

theorem exists_character (x : ConeRepresentation n Γ Ω) (hu : ∀ g, IsUnit (x g))
    (hx : ∃ f, frameDet (full x) f ≠ 0) {e : Γ → Ω} (he : IsTrace e)
    (h : ∀ g h, pairing (levi x) e g h = 0) :
    ∃ ω : Γ → Ω, (∀ g h, ω (g * h) = ω g + ω h) ∧
      ∀ {D : Type} [Monoid D] (j : D →* Γ) (χ : Fin (n+1) → D →* Ω) (d : Fin (n+1) → D → Ω),
        Function.Injective χ → (∀ i g h, d i (g * h) = χ i g * d i h + d i g * χ i h) →
        (∀ g, (x (j g)).m.trace = ∑ i, χ i g) → (∀ g, (x (j g)).m (Fin.last n) (Fin.last n) = χ (Fin.last n) g) →
        (∀ g, e (j g) = ∑ i, d i g) → ∀ g, d (Fin.last n) g = χ (Fin.last n) g * ω (j g) := by
  let of := MonoidAlgebra.of Ω Γ
  let X := lin x
  let E : MonoidAlgebra Ω Γ →ₗ[Ω] Ω := (MonoidAlgebra.basis Γ Ω).constr Ω e
  have hEof : ∀ g, E (of g) = e g := fun g => by
    have := (MonoidAlgebra.basis Γ Ω).constr_basis Ω e g
    simpa [E, of] using this
  let B : MonoidAlgebra Ω Γ →ₗ[Ω] MonoidAlgebra Ω Γ →ₗ[Ω] Ω :=
    (LinearMap.mul Ω (MonoidAlgebra Ω Γ)).compr₂ E
  have ht : ∀ a b, E (a * b) = E (b * a) := by
    intro a b
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      induction b using MonoidAlgebra.induction_on with
      | of g' => rw [← map_mul, ← map_mul]; exact (hEof _).trans ((he g g').trans (hEof _).symm)
      | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
      | smul r p hp => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hp]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
    | smul r p hp => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hp]
  obtain ⟨f, hf⟩ := exists_levi_frame hx
  have hE : Trivial' X E := by
    intro a b ha hb
    refine bilin_kernel (levi x) (MonoidAlgebra.of Ω Γ) span_of (leviLin x)
      (fun g => by funext a; simp [leviLin, levi]) f hf B (fun g g' => ?_) a b
      (funext fun i => ha _ _ i.2) (funext fun i => hb _ _ i.2)
    rw [← h g g']
    unfold pairing
    congr 1
    funext u w
    simp only [B, LinearMap.compr₂_apply, LinearMap.mul_apply']
    rw [← map_mul]
    exact hEof _
  obtain ⟨y, hy⟩ := lin_surjective hx ⟨Matrix.single (Fin.last n) (Fin.last n) 1⟩
  have hyP : Proj (X y) := fun i k hs => by
    simp only [X, hy, Matrix.single_apply]
    by_cases hi : i = Fin.last n
    · simp [hi, hs.mp hi]
    · simp [hi, Ne.symm hi]
  let ε := 3 • (y * y) - 2 • (y * y * y)
  have hεP : Proj (X ε) := by
    simp only [ε, map_sub, map_nsmul, map_mul]; exact hyP.poly
  have hεe : ∀ c, E ((ε * ε - ε) * c) = 0 := sq_kill X E hE hyP
  let χ₀ : Γ → Ω := fun g => nn (x g)
  have hχ : ∀ g, χ₀ g ≠ 0 := fun g => ((hu g).map nn).ne_zero
  refine ⟨fun g => E (ε * of g) / χ₀ g - E ε, fun g g' => ?_, ?_⟩
  · have := additive X E hE ht hεP hεe (a := of g - χ₀ g • 1) (b := of g' - χ₀ g' • 1)
      (by simp [X, of, χ₀, nn_apply]) (by simp [X, of, χ₀, nn_apply])
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul,
      smul_eq_mul, ← map_mul of] at this
    have hm : χ₀ (g * g') = χ₀ g * χ₀ g' := by simp [χ₀]
    have := hχ g
    have := hχ g'
    simp only [hm]
    field_simp
    grind
  intro D _ j χ d hinj hd htr hNN hed g
  let J : MonoidAlgebra Ω D →ₐ[Ω] MonoidAlgebra Ω Γ := MonoidAlgebra.lift Ω _ D (of.comp j)
  have hJ : ∀ u, J (MonoidAlgebra.of Ω D u) = of (j u) := fun u => MonoidAlgebra.lift_of _ u
  have hd1 : ∀ i, d i 1 = 0 := fun i => by
    have := hd i 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  let φ : Fin (n+1) → D →* DualNumber Ω := fun i =>
    { toFun := fun u => TrivSqZeroExt.inl (χ i u) + TrivSqZeroExt.inr (d i u)
      map_one' := by ext <;> simp [hd1]
      map_mul' := fun u u' => by ext <;> simp [hd, mul_comm] }
  let Φ : Fin (n+1) → MonoidAlgebra Ω D →ₐ[Ω] DualNumber Ω := fun i => MonoidAlgebra.lift Ω _ D (φ i)
  let Ψ : MonoidAlgebra Ω D →ₗ[Ω] (Fin (n+1) → Ω) :=
    LinearMap.pi fun i => ((TrivSqZeroExt.fstHom Ω Ω Ω).comp (Φ i)).toLinearMap
  have hΨof : ∀ u, Ψ (MonoidAlgebra.of Ω D u) = fun i => χ i u := fun u => by
    funext i; simp [Ψ, Φ, φ]
  have hΨ : Function.Surjective Ψ := by
    have hli : LinearIndependent Ω fun i => ⇑(χ i) := (linearIndependent_monoidHom D Ω).comp χ hinj
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    apply hl0
    have := Fintype.linearIndependent_iff.mp hli (fun i => l (Pi.single i 1)) (by
      funext u
      have h0 : l (fun i => χ i u) = 0 := hl ⟨_, hΨof u⟩
      rw [show (fun i => χ i u) = ∑ i, χ i u • (Pi.single i (1 : Ω) : Fin (n+1) → Ω) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum] at h0
      simpa [Finset.sum_apply, mul_comm] using h0)
    exact LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simpa using this i)
  obtain ⟨y₀, hy₀⟩ := hΨ (Pi.single (Fin.last n) 1)
  have hXtr : ∀ b, (X (J b)).m.trace = ∑ i, (Φ i b).fst ∧ nn (X (J b)) = (Φ (Fin.last n) b).fst := by
    intro b
    induction b using MonoidAlgebra.induction_on with
    | of u => rw [hJ]; simp [X, of, Φ, φ, nn_apply, htr, hNN]
    | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
    | smul r p hp => simp [hp, Finset.mul_sum]
  have hE' : ∀ b, E (J b) = ∑ i, (Φ i b).snd := by
    intro b
    induction b using MonoidAlgebra.induction_on with
    | of u => rw [hJ, hEof, hed]; simp [Φ, φ]
    | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
    | smul r p hp => simp [hp, Finset.mul_sum]
  have hy₀' : ∀ i, (Φ i y₀).fst = if i = Fin.last n then 1 else 0 := fun i => by
    have := congrFun hy₀ i
    simpa [Ψ, Pi.single_apply] using this
  have hpow : ∀ k i, (Φ i (y₀ ^ (k+1))).fst = if i = Fin.last n then 1 else 0 := fun k i => by
    rw [map_pow, TrivSqZeroExt.fst_pow, hy₀']; split_ifs <;> simp
  have hrp : ∀ k, rho (X (J (y₀ ^ (k+1)))) = rho (X (J y₀)) ^ (k+1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ y₀, map_mul, map_mul, rho_mul, ih, ← pow_succ]
  obtain ⟨a, ha⟩ : IsNilpotent (rho (X (J y₀))) := by
    refine isNilpotent_of_trace _ fun k => ?_
    rw [← hrp, rho_trace, (hXtr _).1, ← nn_apply, (hXtr _).2]
    simp [-map_pow, hpow]
  let y' := y₀ ^ (a+1)
  have hy'P : Proj (X (J y')) := by
    rw [proj_one_iff]
    refine ⟨?_, ?_⟩
    · rw [hrp, pow_succ, ha, zero_mul]
    · rw [(hXtr _).2, hpow, if_pos rfl]
  let ε' := 3 • (y' * y') - 2 • (y' * y' * y')
  have hε'J : J ε' = 3 • (J y' * J y') - 2 • (J y' * J y' * J y') := by simp only [ε', map_sub, map_nsmul, map_mul]
  have hε'P : Proj (X (J ε')) := by
    simp only [hε'J, map_sub, map_nsmul, map_mul]; exact hy'P.poly
  have hε'e : ∀ c, E ((J ε' * J ε' - J ε') * c) = 0 := by
    rw [hε'J]; exact sq_kill X E hE hy'P
  have hΦε : ∀ i, Φ i ε' = if i = Fin.last n then 1 else 0 := fun i => by
    have h0 : (Φ i y').fst = if i = Fin.last n then 1 else 0 := hpow a i
    simp only [ε', map_sub, map_nsmul, map_mul]
    by_cases hi : i = Fin.last n
    · rw [if_pos hi] at h0 ⊢
      ext
      · simp only [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one, h0]
        norm_num
      · simp only [TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_smul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul,
          TrivSqZeroExt.snd_one, h0]
        simp only [nsmul_eq_mul]
        ring
    · rw [if_neg hi] at h0 ⊢
      ext <;> simp [h0]
  have hind : ∀ c, E (ε * c) = E (J ε' * c) := fun c => indep X E hE ht hε'P hεP hε'e hεe c
  have hE1 : E ε = 0 := by
    rw [← mul_one ε, hind, mul_one, hE']
    exact Finset.sum_eq_zero fun i _ => by rw [hΦε]; split_ifs <;> simp
  have hEg : E (ε * of (j g)) = d (Fin.last n) g := by
    rw [hind, ← hJ, ← map_mul, hE', Finset.sum_eq_single (Fin.last n)]
    · rw [map_mul, hΦε, if_pos rfl, one_mul]; simp [Φ, φ]
    · intro i _ hi
      rw [map_mul, hΦε, if_neg hi, zero_mul, TrivSqZeroExt.snd_zero]
    · simp
  have hN : χ₀ (j g) = χ (Fin.last n) g := hNN g
  have := hχ (j g)
  rw [hN] at this
  simp only [hE1, hEg, hN, sub_zero]
  field_simp

end ArtinAllFieldsProofs.TraceCharacterZeroPairing
