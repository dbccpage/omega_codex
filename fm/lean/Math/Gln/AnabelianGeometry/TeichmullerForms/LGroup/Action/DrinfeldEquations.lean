import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
open Function SurfaceGroup

variable {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [TotallyDisconnectedSpace Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R]
  [TotallyDisconnectedSpace R] {u v u' v' z : Q} {f w : Tripod}
  {m : Completion (Multiplicative ℤ)} {φ : Aut Tripod}

theorem word_mem {S : Subgroup Q} (hS : IsClosed (S : Set Q)) (hu : u ∈ S) (hv : v ∈ S) :
    word u v w ∈ S := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have e : (word (P := S) ⟨u, hu⟩ ⟨v, hv⟩ w).1 = word u v w :=
    map_word (⟨S.subtype, continuous_subtype_val⟩ : S →ₜ* Q) ..
  exact e ▸ Subtype.prop _

theorem power_mem {S : Subgroup Q} (hS : IsClosed (S : Set Q)) (hu : u ∈ S) : power u m ∈ S := by
  simpa using word_mem (w := power (η (c 0)) m) hS hu hu

theorem word_prod (p q : Q × R) : word p q w = (word p.1 q.1 w, word p.2 q.2 w) :=
  Prod.ext (map_word (ContinuousMonoidHom.fst Q R) ..) (map_word (ContinuousMonoidHom.snd Q R) ..)

theorem word_conj (z u v : Q) (w) : word (z * u * z⁻¹) (z * v * z⁻¹) w = z * word u v w * z⁻¹ :=
  (map_word (inn z) u v w).symm

theorem power_conj (z u : Q) (m) : power (z * u * z⁻¹) m = z * power u m * z⁻¹ :=
  (map_power (inn z) u m).symm

theorem semiconj_word (hu : SemiconjBy z u u') (hv : SemiconjBy z v v') :
    SemiconjBy z (word u v w) (word u' v' w) := by
  rw [← mul_inv_eq_of_eq_mul hu, ← mul_inv_eq_of_eq_mul hv, word_conj]
  exact .conj_mk ..

theorem semiconj_power (hu : SemiconjBy z u u') : SemiconjBy z (power u m) (power u' m) := by
  simpa using semiconj_word (w := power (η (c 0)) m) hu hu

theorem commute_word (hu : Commute z u) (hv : Commute z v) : Commute z (word u v w) :=
  semiconj_word hu hv

theorem word_commute (hu : Commute u z) (hv : Commute v z) : Commute (word u v w) z :=
  (commute_word hu.symm hv.symm).symm

theorem commute_power (hu : Commute z u) : Commute z (power u m) := semiconj_power hu

theorem power_commute (hu : Commute u z) : Commute (power u m) z := (commute_power hu.symm).symm

theorem one_power : ∀ m, power (1 : Q) m = 1 := Completion.ext (by simp)

theorem inv_power (u : Q) : ∀ m, power u⁻¹ m = (power u m)⁻¹ := Completion.ext (by simp)

theorem mul_power (h : Commute u v) : ∀ m, power (u * v) m = power u m * power v m :=
  Completion.ext (by simp [h.mul_zpow])

theorem word_mul (h : ∀ w w', Commute (word u v w) (word u' v' w')) :
    word (u * u') (v * v') w = word u v w * word u' v' w :=
  congr($(Tripod.hom_ext (f := word (u * u') (v * v'))
    (f' := ⟨.mk' (fun w => word u v w * word u' v' w) fun _ _ => by
      simp only [map_mul, (h ..).mul_mul_mul_comm], (map_continuous _).mul (map_continuous _)⟩)
    (show _ = word u v _ * word u' v' _ by simp) (show _ = word u v _ * word u' v' _ by simp)) w)

section commutator
variable (hf : f ∈ (commutator Tripod).topologicalClosure)
include hf

theorem word_eq_one (h : Commute u v) : word u v f = 1 :=
  Subgroup.topologicalClosure_minimal _ (t := (word u v).1.ker) (Subgroup.commutator_le.2 fun _ _ _ _ =>
    (map_commutatorElement ..).trans
      (word_commute (commute_word (.refl _) h) (commute_word h.symm (.refl _))).commutator_eq)
    (isClosed_singleton.preimage (word u v).continuous) hf

theorem word_central_left (hu : Commute z u) (hv : Commute z v) : word (z * u) v f = word u v f := by
  simpa [word_eq_one hf] using word_mul (u := z) (v := 1) (u' := u) (v' := v) (w := f) fun _ _ =>
    word_commute (commute_word hu hv) (.one_left _)

theorem word_central_right (hu : Commute z u) (hv : Commute z v) : word u (z * v) f = word u v f := by
  simpa [word_eq_one hf] using word_mul (u := 1) (v := z) (u' := u) (v' := v) (w := f) fun _ _ =>
    word_commute (.one_left _) (commute_word hu hv)

end commutator

def exponent (m : Completion (Multiplicative ℤ)) := m ^ 2 * η (Multiplicative.ofAdd (1 : ℤ))

theorem power_exponent (u : Q) : power u (exponent m) = power u m ^ 2 * u := by simp [exponent]

theorem inv_word (h : IsDrinfeldPair m f φ) (u v : Q) : (word u v f)⁻¹ = word v u f :=
  inv_eq_of_mul_eq_one_right (by simpa using congrArg (word u v) h.twoCycle)

theorem hexagon (h : IsDrinfeldPair m f φ) {x y z : Q} (e : x * y * z = 1) :
    word z x f * power z m * word y z f * power y m * word x y f * power x m = 1 := by
  obtain rfl := eq_inv_of_mul_eq_one_right e
  simpa only [map_mul, map_inv, map_one, map_word, map_power, word_x, word_y] using
    congrArg (word x y) (h.hexagon (η (c 0)) (η (c 1)) _ (mul_inv_cancel _))

theorem third_cusp (h : IsDrinfeldPair m f φ) (x y : Q) :
    inn (word (x * y)⁻¹ x f) (power (x * y) (exponent m)) =
      power x (exponent m) * inn ((power x m)⁻¹ * word y x f) (power y (exponent m)) := by
  obtain ⟨z, hz⟩ : ∃ z, x * y = z⁻¹ := ⟨_, (inv_inv _).symm⟩
  obtain hy := eq_inv_mul_of_mul_eq hz
  have h₁ := hexagon h (x := x) (y := y) (z := z) (by simp [hz])
  have h₂ := hexagon h (x := x) (y := z) (z := x * y * x⁻¹) (by simp [hz])
  have e₁ : word (x * y * x⁻¹) x f = x * word y x f * x⁻¹ := by simp [← word_conj]
  have e₂ : word z (x * y * x⁻¹) f = x * y * word z y f * z := by
    simpa [hy, mul_assoc] using word_conj z⁻¹ z y f
  rw [e₁, e₂, power_conj, ← inv_word h y z, ← inv_word h z x] at h₂
  rw [← inv_word h y x] at h₁
  have split (u : Q) : power u (exponent m) = power u m * u * power u m := by
    rw [power_exponent, sq, (power_commute (.refl u)).right_comm]
  rw [hz, inv_inv, inv_power, split, split, split]
  have k₁ : power y m * (word y x f)⁻¹ * power x m = (word z x f * power z m * word y z f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using h₁)
  have k₂ : x * word y x f * power y m * y =
      ((word y z f)⁻¹ * (power z m * z) * (word z x f)⁻¹ * power x m)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← h₂, (power_commute (.refl z)).eq]; group)
  trans power x m * (x * word y x f * power y m * y) * (power y m * (word y x f)⁻¹ * power x m)
  · rw [k₁, k₂, ← (power_commute (m := m) (.refl z)).right_comm]
    simp [mul_assoc]
  · simp [mul_assoc]

section hurwitz
variable {G : Type} [Group G]

def move (g : G) (x : G × Option G) : G × Option G := (g * x.1 * g⁻¹, x.2.map (g * ·))

def hurwitz (Y : Type) : Equiv.Perm ((G × Option G) × (G × Option G) × Y) where
  toFun p := (move p.1.1 p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, move p.2.1.1⁻¹ p.1, p.2.2)
  left_inv _ := by simp [move, mul_assoc, comp_def]
  right_inv _ := by simp [move, mul_assoc, comp_def]

def intertwined {X : Type} (ψ : G → X) : Subgroup (Equiv.Perm X × G) where
  carrier := {p | ∀ g, p.1 (ψ g) = ψ (p.2 * g)}
  one_mem' := by simp
  mul_mem' hp hq g := by simp [hq g, hp _, mul_assoc]
  inv_mem' {p} hp g := p.1.injective (by simp [hp _])

end hurwitz

structure AreTwists (x y z t S T : Q) : Prop where
  prod : x * y * z * t = 1
  Sx : Commute (x * y * S) x
  Sy : Commute (x * y * S) y
  CommuteSZ : Commute S z
  St : Commute S t
  CommuteTX : Commute T x
  CommuteMulTY : Commute (y * z * T) y
  CommuteMulTZ : Commute (y * z * T) z
  Tt : Commute T t

theorem pentagon_finite [Finite Q] (h : IsDrinfeldPair m f φ) {x y z t S T : Q}
    (H : AreTwists x y z t S T) : word x (t * T⁻¹) f * word (y * S) T f =
      word S T f * word (x * y) (S⁻¹ * t) f * word x S f := by
  let X := Q × Option Q
  let B := Equiv.Perm (X × X × X × X × Unit)
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  let σ₁ : B := hurwitz _
  let σ₂ : B := .prodCongr (.refl _) (hurwitz _)
  let σ₃ : B := .prodCongr (.refl _) (.prodCongr (.refl _) (hurwitz _))
  let ψ (g : Q × Q) : X × X × X × X × Unit := ((1, some (g.1⁻¹ * g.2)), (g.1⁻¹ * x * g.1, none),
    (g.1⁻¹ * y * g.1, none), (g.1⁻¹ * z * g.1, none), ())
  have conj {e U v : Q} (hv : Commute (e * U) v) (he : Commute (e * U) e) (g : Q) :
      U⁻¹ * (v * (U * g)) = e * (v * (e⁻¹ * g)) := by
    have : e * U = U * e := by simpa [mul_assoc] using he.eq.symm
    rw [this] at hv
    conv_lhs => rw [← hv.mul_inv_cancel]
    group
  obtain ⟨r₁, r₂, r₃, x₁₂, x₁₃, x₂₃, x₃₄, centre⟩ : σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ ∧
      σ₂ * σ₃ * σ₂ = σ₃ * σ₂ * σ₃ ∧ σ₁ * σ₃ = σ₃ * σ₁ ∧ (σ₁ ^ 2, 1, x) ∈ intertwined ψ ∧
      (σ₂ * σ₁ ^ 2 * σ₂⁻¹, 1, y) ∈ intertwined ψ ∧ (σ₂ ^ 2, S, S) ∈ intertwined ψ ∧
      (σ₃ ^ 2, T, T) ∈ intertwined ψ ∧ (σ₂ ^ 2 * (σ₃ * σ₂ ^ 2 * σ₃⁻¹) * σ₃ ^ 2, t, t) ∈ intertwined ψ := by
    simp [B, X, Equiv.ext_iff, intertwined, σ₁, σ₂, σ₃, ψ, hurwitz, move, mul_assoc, comp_def, sq,
      conj H.Sx (H.Sx.mul_right H.Sy), conj H.Sy (H.Sx.mul_right H.Sy), H.CommuteSZ.inv_left.left_comm,
      conj H.CommuteMulTY (H.CommuteMulTY.mul_right H.CommuteMulTZ), conj H.CommuteMulTZ (H.CommuteMulTY.mul_right H.CommuteMulTZ), H.CommuteTX.inv_left.left_comm,
      eq_inv_of_mul_eq_one_right H.prod]
  have W {p q} (hp : p ∈ intertwined ψ) (hq : q ∈ intertwined ψ) :=
    word_mem (w := f) (Set.toFinite _).isClosed hp hq
  have left := mul_mem (W x₁₂ (mul_mem centre (inv_mem x₃₄))) (W (mul_mem x₁₃ x₂₃) x₃₄) 1
  have right := mul_mem (mul_mem (W x₂₃ x₃₄) (W (mul_mem x₁₂ x₁₃) (mul_mem (inv_mem x₂₃) centre)))
    (W x₁₂ x₂₃) 1
  have := left.symm.trans (.trans (DFunLike.congr_fun ?_ _) right)
  · simpa [ψ, word_prod, word_eq_one h.commutator] using congr(($this).1.2)
  · simp only [word_prod, Prod.fst_mul, Prod.fst_inv, mul_inv_cancel_right]
    rw [mul_assoc (σ₂ ^ 2), inv_mul_cancel_left]
    exact h.pentagon (.of B) σ₁ σ₂ σ₃ r₁ r₂ r₃

theorem pentagon (h : IsDrinfeldPair m f φ) {x y z t S T : Q} (H : AreTwists x y z t S T) :
    word x t f * word (x * y * S) T f = word S T f * word (x * y) t f * word x (x * y)⁻¹ f := by
  have hS : Commute S (x * y) := by
    simpa [commute_iff_eq, mul_assoc] using H.Sx.mul_right H.Sy
  have hx : Commute x (y * S) := by simpa [commute_iff_eq, mul_assoc] using H.Sx.symm
  rw [← word_central_right h.commutator H.CommuteTX.inv_left H.Tt.inv_left, H.Tt.inv_left.eq,
    ← word_central_right h.commutator hS.inv_left H.St.inv_left,
    ← word_central_right h.commutator H.Sx (H.Sx.mul_right H.Sy).inv_right, hS.symm.mul_inv_cancel,
    mul_assoc x, word_central_left h.commutator hx H.CommuteTX.symm]
  refine eq_of_finite_quotients fun G _ _ _ _ q _ => ?_
  simpa using pentagon_finite h (z := q z) ⟨by simpa using congrArg q H.prod,
    by simpa using H.Sx.map q, by simpa using H.Sy.map q, H.CommuteSZ.map q, H.St.map q, H.CommuteTX.map q,
    by simpa using H.CommuteMulTY.map q, by simpa using H.CommuteMulTZ.map q, H.Tt.map q⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
