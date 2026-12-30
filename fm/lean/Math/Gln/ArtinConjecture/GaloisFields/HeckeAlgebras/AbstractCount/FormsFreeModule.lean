import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.PadicRankBound
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical Matrix Topology
open AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.UnitaryFormCount
noncomputable section
namespace ArtinGaloisProofs.B3abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Γ₁ Γ' κ : Type} [Group Γ₁] [Group Γ'] [Fintype κ] [DecidableEq κ]

abbrev Fn (p : ℕ) [Fact p.Prime] (Γ₁ Γ' κ : Type) := Γ₁ × Γ' → κ → Ql p

theorem up_mul (A B : Matrix κ κ (OE E)) : up (A * B) = up A * up B := Matrix.map_mul (f := (OE E).subtype)
theorem up_one : up (1 : Matrix κ κ (OE E)) = 1 := Matrix.map_one _ rfl rfl
theorem up_mv (A B : Matrix κ κ (OE E)) (v : κ → Ql p) : up A *ᵥ up B *ᵥ v = up (A * B) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, up_mul]

omit [DecidableEq κ] in
theorem mv_int (A : Matrix κ κ (OE E)) {v : κ → Ql p} (hv : ∀ i, v i ∈ OE E) (i : κ) : (up A *ᵥ v) i ∈ OE E :=
  sum_mem fun j _ => mul_mem (A i j).2 (hv j)
omit [DecidableEq κ] in
theorem mv_bd (A : Matrix κ κ (OE E)) {v : κ → Ql p} {B : ℝ} (h0 : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ B) (i : κ) :
    ‖(up A *ᵥ v) i‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (nle _)).trans (hv j)

def IsInt (E : Cf p) (f : Fn p Γ₁ Γ' κ) : Prop := ∀ x i, f x i ∈ OE E
def Bd (B : ℝ) (f : Fn p Γ₁ Γ' κ) : Prop := ∀ x i, ‖f x i‖ ≤ B

def T (J : Finset Γ') (cf : Γ' → Matrix κ κ (OE E)) : Module.End (Ql p) (Fn p Γ₁ Γ' κ) where
  toFun f := IntegralOperator J cf f
  map_add' f g := by funext x; simp [IntegralOperator, Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [IntegralOperator, Matrix.mulVec_smul, Finset.smul_sum]

omit [DecidableEq κ] in
theorem T_int (J : Finset Γ') (cf : Γ' → Matrix κ κ (OE E)) {f : Fn p Γ₁ Γ' κ} (h : IsInt E f) : IsInt E (T J cf f) :=
  fun x i => by
    show (∑ j ∈ J, up (cf j) *ᵥ f (x * (1, j))) i ∈ OE E
    rw [Finset.sum_apply]; exact sum_mem fun j _ => mv_int _ (h _) i
omit [DecidableEq κ] in
theorem T_bd (J : Finset Γ') (cf : Γ' → Matrix κ κ (OE E)) {f : Fn p Γ₁ Γ' κ} {B : ℝ} (h0 : 0 ≤ B) (h : Bd B f) :
    Bd B (T J cf f) := fun x i => by
  show ‖(∑ j ∈ J, up (cf j) *ᵥ f (x * (1, j))) i‖ ≤ B
  rw [Finset.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun j _ => mv_bd _ h0 (h _) i

def act (τ₁ : Γ₁ → Matrix κ κ (OE E)) (a : Γ₁) : Module.End (Ql p) (Fn p Γ₁ Γ' κ) where
  toFun f x := up (τ₁ a) *ᵥ f (x * (a, 1))
  map_add' f g := by funext x; simp [Matrix.mulVec_add]
  map_smul' c f := by funext x; simp [Matrix.mulVec_smul]

structure Cx (Δ : Subgroup (Γ₁ × Γ')) (K K₁ : Subgroup Γ₁) (U' : Subgroup Γ')
    (τ₁ : Γ₁ → Matrix κ κ (OE E)) (τ' : Γ' → Matrix κ κ (OE E)) : Prop where
  le : K ≤ K₁
  nor : ∀ g ∈ K₁, ∀ k ∈ K, g * k * g⁻¹ ∈ K
  t1 : τ₁ 1 = 1
  tm : ∀ a ∈ K₁, ∀ b ∈ K₁, τ₁ (a * b) = τ₁ a * τ₁ b
  u1 : τ' 1 = 1
  um : ∀ a ∈ U', ∀ b ∈ U', τ' (a * b) = τ' a * τ' b
  actionsCommute : ∀ a ∈ K₁, ∀ b ∈ U', Commute (τ₁ a) (τ' b)
  free : ∀ x, ∀ δ ∈ Δ, x⁻¹ * δ * x ∈ K₁.prod U' → δ = 1

variable {Δ : Subgroup (Γ₁ × Γ')} {K K₁ : Subgroup Γ₁} {U' : Subgroup Γ'}
  {τ₁ : Γ₁ → Matrix κ κ (OE E)} {τ' : Γ' → Matrix κ κ (OE E)}

def M (Δ : Subgroup (Γ₁ × Γ')) (K : Subgroup Γ₁) (U' : Subgroup Γ') (τ₁ : Γ₁ → Matrix κ κ (OE E))
    (τ' : Γ' → Matrix κ κ (OE E)) : Submodule (Ql p) (Fn p Γ₁ Γ' κ) where
  carrier := {f | IsIntegralForm₂ Δ K U' τ₁ τ' 1 f}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  add_mem' := fun {f g} hf hg => ⟨fun δ hδ x => by simp [hf.1 δ hδ x, hg.1 δ hδ x], fun u hu v hv x => by
    simp [Matrix.mulVec_add, hf.2 u hu v hv x, hg.2 u hu v hv x]⟩
  smul_mem' := fun c f hf => ⟨fun δ hδ x => by simp [hf.1 δ hδ x], fun u hu v hv x => by
    simp [Matrix.mulVec_smul, hf.2 u hu v hv x]⟩

namespace Cx
variable (C : Cx Δ K K₁ U' τ₁ τ')
include C

theorem normal : (K.subgroupOf K₁).Normal := ⟨fun n hn g => C.nor g g.2 n hn⟩

theorem v_inv {v : Γ'} (hv : v ∈ U') : τ' v⁻¹ * τ' v = 1 := by
  rw [← C.um _ (inv_mem hv) _ hv, inv_mul_cancel, C.u1]
theorem a_inv {a : Γ₁} (ha : a ∈ K₁) : τ₁ a⁻¹ * τ₁ a = 1 := by
  rw [← C.tm _ (inv_mem ha) _ ha, inv_mul_cancel, C.t1]
theorem a_inv' {a : Γ₁} (ha : a ∈ K₁) : τ₁ a * τ₁ a⁻¹ = 1 := by
  rw [← C.tm _ ha _ (inv_mem ha), mul_inv_cancel, C.t1]

theorem act_mul {a b : Γ₁} (ha : a ∈ K₁) (hb : b ∈ K₁) (f : Fn p Γ₁ Γ' κ) :
    act τ₁ a (act τ₁ b f) = act τ₁ (a * b) f := by
  funext x
  show up (τ₁ a) *ᵥ up (τ₁ b) *ᵥ f (x * (a, 1) * (b, 1)) = up (τ₁ (a * b)) *ᵥ f (x * (a * b, 1))
  rw [up_mv, C.tm a ha b hb, show (a * b, (1 : Γ')) = (a, 1) * (b, 1) by simp, mul_assoc]

theorem act_one (f : Fn p Γ₁ Γ' κ) : act τ₁ 1 f = f := by
  funext x
  show up (τ₁ 1) *ᵥ f (x * (1, 1)) = f x
  rw [C.t1, up_one, Matrix.one_mulVec, Prod.mk_one_one, mul_one]

theorem act_mem {a : Γ₁} (ha : a ∈ K₁) {f : Fn p Γ₁ Γ' κ} (hf : f ∈ M Δ K U' τ₁ τ') :
    act τ₁ a f ∈ M Δ K U' τ₁ τ' := by
  refine ⟨fun δ hδ x => ?_, fun u hu v hv x => ?_⟩
  · show up (τ₁ a) *ᵥ f (δ * x * (a, 1)) = up (τ₁ a) *ᵥ f (x * (a, 1))
    rw [mul_assoc δ, hf.1 δ hδ]
  · have h1 : a⁻¹ * u * a ∈ K := by simpa using C.nor a⁻¹ (inv_mem ha) u hu
    have h2 := hf.2 _ h1 v hv (x * (a, 1))
    simp only [Pi.one_apply, OneMemClass.coe_one, one_smul] at h2 ⊢
    show up (τ₁ u * τ' v) *ᵥ up (τ₁ a) *ᵥ f (x * (u, v) * (a, 1)) = up (τ₁ a) *ᵥ f (x * (a, 1))
    have e : x * (u, v) * (a, 1) = x * (a, 1) * (a⁻¹ * u * a, v) := by
      simp only [mul_assoc, Prod.mk_mul_mk, one_mul, mul_one, mul_inv_cancel_left]
    have e2 : τ₁ u * τ' v * τ₁ a = τ₁ a * (τ₁ (a⁻¹ * u * a) * τ' v) := by
      rw [mul_assoc, ← (C.actionsCommute a ha v hv).eq, ← mul_assoc, ← mul_assoc, ← C.tm u (C.le hu) a ha,
        ← C.tm a ha _ (C.le h1)]
      simp [mul_assoc]
    rw [up_mv, e2, ← up_mv, e, h2]

theorem act_id {k : Γ₁} (hk : k ∈ K) {f : Fn p Γ₁ Γ' κ} (hf : f ∈ M Δ K U' τ₁ τ') : act τ₁ k f = f := by
  funext x
  have := hf.2 k hk 1 (one_mem U') x
  simpa [C.u1, act] using this

theorem act_mk {a b : K₁} (h : QuotientGroup.mk (s := K.subgroupOf K₁) a = QuotientGroup.mk b)
    {f : Fn p Γ₁ Γ' κ} (hf : f ∈ M Δ K U' τ₁ τ') : act τ₁ (a : Γ₁) f = act τ₁ (b : Γ₁) f := by
  have h1 : (a : Γ₁)⁻¹ * b ∈ K := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
  conv_rhs => rw [show (b : Γ₁) = a * ((a : Γ₁)⁻¹ * b) by simp]
  rw [← C.act_mul a.2 (C.le h1), C.act_id h1 hf]

theorem right (f : Fn p Γ₁ Γ' κ) (hf : f ∈ M Δ K U' τ₁ τ') {v : Γ'} (hv : v ∈ U') (x : Γ₁ × Γ') :
    f (x * (1, v)) = up (τ' v⁻¹) *ᵥ f x := by
  have h := hf.2 1 (one_mem K) v hv x
  simp only [Pi.one_apply, OneMemClass.coe_one, one_smul, C.t1, one_mul] at h
  conv_rhs => rw [← h, up_mv, C.v_inv hv, up_one, Matrix.one_mulVec]

end Cx

abbrev LevelDoubleCosetQuotient (Δ : Subgroup (Γ₁ × Γ')) (K₁ : Subgroup Γ₁) (U' : Subgroup Γ') :=
  _root_.Quotient (DoubleCoset.setoid (Δ : Set (Γ₁ × Γ')) (K₁.prod U' : Set (Γ₁ × Γ')))

theorem dec (Δ : Subgroup (Γ₁ × Γ')) (K₁ : Subgroup Γ₁) (U' : Subgroup Γ') (x : Γ₁ × Γ') :
    ∃ z : Δ × K₁ × U', x = (z.1 : Γ₁ × Γ') * (DoubleCoset.mk Δ (K₁.prod U') x).out * ((z.2.1 : Γ₁), (z.2.2 : Γ')) := by
  obtain ⟨h, hh, k, hk, e⟩ := (CompatibilityTheory.DoubleCoset.eq Δ (K₁.prod U') _ x).1 (CompatibilityTheory.DoubleCoset.out_eq' _ _ (DoubleCoset.mk Δ (K₁.prod U') x))
  exact ⟨(⟨h, hh⟩, ⟨k.1, hk.1⟩, ⟨k.2, hk.2⟩), e⟩

variable (Δ K K₁ U' τ₁ τ')
def ext : (LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p) →ₗ[Ql p] Fn p Γ₁ Γ' κ where
  toFun a x := up (τ₁ ((dec Δ K₁ U' x).choose.2.1 : Γ₁)⁻¹ * τ' ((dec Δ K₁ U' x).choose.2.2 : Γ')⁻¹) *ᵥ
    a (DoubleCoset.mk Δ (K₁.prod U') x) (QuotientGroup.mk (dec Δ K₁ U' x).choose.2.1)
  map_add' a b := by funext x; simp [Matrix.mulVec_add]
  map_smul' c a := by funext x; simp [Matrix.mulVec_smul]
def co : Fn p Γ₁ Γ' κ →ₗ[Ql p] (LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p) where
  toFun f q g := act τ₁ ((g.out : K₁) : Γ₁) f q.out
  map_add' a b := by funext q g; simp
  map_smul' c a := by funext q g; simp
variable {Δ K K₁ U' τ₁ τ'}

namespace Cx
variable (C : Cx Δ K K₁ U' τ₁ τ')
include C

theorem ext_eq (a : LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p) {δ : Γ₁ × Γ'} (hδ : δ ∈ Δ)
    (q : LevelDoubleCosetQuotient Δ K₁ U') (k : K₁) (v : U') :
    ext Δ K K₁ U' τ₁ τ' a (δ * q.out * ((k : Γ₁), (v : Γ'))) =
      up (τ₁ (k : Γ₁)⁻¹ * τ' (v : Γ')⁻¹) *ᵥ a q (QuotientGroup.mk k) := by
  generalize hx : δ * q.out * ((k : Γ₁), (v : Γ')) = x
  have hq : DoubleCoset.mk Δ (K₁.prod U') x = q := by
    conv_rhs => rw [← CompatibilityTheory.DoubleCoset.out_eq' Δ (K₁.prod U') q]
    exact ((CompatibilityTheory.DoubleCoset.eq _ _ _ _).2 ⟨δ, hδ, ((k : Γ₁), (v : Γ')), Subgroup.mem_prod.2 ⟨k.2, v.2⟩, hx.symm⟩).symm
  have h := (dec Δ K₁ U' x).choose_spec
  show up (τ₁ ((dec Δ K₁ U' x).choose.2.1 : Γ₁)⁻¹ * τ' ((dec Δ K₁ U' x).choose.2.2 : Γ')⁻¹) *ᵥ
    a (DoubleCoset.mk Δ (K₁.prod U') x) (QuotientGroup.mk (dec Δ K₁ U' x).choose.2.1) = _
  generalize (dec Δ K₁ U' x).choose = z at h ⊢
  obtain ⟨⟨d, hd⟩, k0, v0⟩ := z
  rw [hq] at h ⊢
  dsimp only at h ⊢
  have h0 : δ * q.out * ((k : Γ₁), (v : Γ')) = d * q.out * ((k0 : Γ₁), (v0 : Γ')) := hx.trans h
  have h1 : q.out⁻¹ * (d⁻¹ * δ) * q.out = ((k0 : Γ₁), (v0 : Γ')) * ((k : Γ₁), (v : Γ'))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    simp only [mul_assoc] at h0 ⊢
    rw [h0, inv_mul_cancel_left, inv_mul_cancel_left]
  have h2 := C.free q.out _ (mul_mem (inv_mem hd) hδ)
    (h1 ▸ mul_mem (Subgroup.mem_prod.2 ⟨k0.2, v0.2⟩) (inv_mem (Subgroup.mem_prod.2 ⟨k.2, v.2⟩)))
  rw [inv_mul_eq_one] at h2
  subst h2
  have h3 := mul_left_cancel h0
  simp only [Prod.mk.injEq, Subtype.coe_inj] at h3
  rw [h3.1, h3.2]

theorem exists_dec (x : Γ₁ × Γ') : ∃ δ ∈ Δ, ∃ (q : LevelDoubleCosetQuotient Δ K₁ U') (k : K₁) (v : U'),
    x = δ * q.out * ((k : Γ₁), (v : Γ')) :=
  let ⟨z, e⟩ := dec Δ K₁ U' x; ⟨_, z.1.2, _, z.2.1, z.2.2, e⟩

theorem ext_mem (a : LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p) :
    ext Δ K K₁ U' τ₁ τ' a ∈ M Δ K U' τ₁ τ' := by
  refine ⟨fun d hd x => ?_, fun u hu w hw x => ?_⟩
  · obtain ⟨δ, hδ, q, k, v, rfl⟩ := C.exists_dec x
    rw [← mul_assoc, ← mul_assoc, C.ext_eq a (mul_mem hd hδ), C.ext_eq a hδ]
  · obtain ⟨δ, hδ, q, k, v, rfl⟩ := C.exists_dec x
    rw [mul_assoc (δ * q.out), C.ext_eq a hδ,
      show ((k : Γ₁), (v : Γ')) * (u, w) = (((k * ⟨u, C.le hu⟩ : K₁) : Γ₁), ((v * ⟨w, hw⟩ : U') : Γ')) from rfl,
      C.ext_eq a hδ, up_mv]
    have e : QuotientGroup.mk (s := K.subgroupOf K₁) (k * ⟨u, C.le hu⟩) = QuotientGroup.mk k :=
      QuotientGroup.mk_mul_of_mem k hu
    simp only [Pi.one_apply, OneMemClass.coe_one, one_smul, e, Subgroup.coe_mul, mul_inv_rev]
    congr 2
    rw [C.tm _ (inv_mem (C.le hu)) _ (inv_mem k.2), C.um _ (inv_mem hw) _ (inv_mem v.2)]
    have c1 := (C.actionsCommute _ (inv_mem (C.le hu)) w hw).eq
    have c2 := (C.actionsCommute _ (inv_mem k.2) w hw).eq
    calc τ₁ u * τ' w * (τ₁ u⁻¹ * τ₁ (k : Γ₁)⁻¹ * (τ' w⁻¹ * τ' (v : Γ')⁻¹))
        = τ₁ u * (τ' w * τ₁ u⁻¹) * τ₁ (k : Γ₁)⁻¹ * τ' w⁻¹ * τ' (v : Γ')⁻¹ := by simp only [mul_assoc]
      _ = (τ₁ u * τ₁ u⁻¹) * (τ' w * τ₁ (k : Γ₁)⁻¹) * τ' w⁻¹ * τ' (v : Γ')⁻¹ := by
          rw [← c1]; simp only [mul_assoc]
      _ = τ₁ (k : Γ₁)⁻¹ * (τ' w * τ' w⁻¹) * τ' (v : Γ')⁻¹ := by
          rw [C.a_inv' (C.le hu), one_mul, ← c2]; simp only [mul_assoc]
      _ = _ := by rw [← C.um _ hw _ (inv_mem hw), mul_inv_cancel, C.u1, mul_one]

theorem co_ext (a : LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p) :
    co Δ K K₁ U' τ₁ (ext Δ K K₁ U' τ₁ τ' a) = a := by
  funext q g
  show up (τ₁ ((g.out : K₁) : Γ₁)) *ᵥ ext Δ K K₁ U' τ₁ τ' a (q.out * (((g.out : K₁) : Γ₁), 1)) = _
  have := C.ext_eq a (one_mem Δ) q g.out 1
  rw [one_mul, OneMemClass.coe_one] at this
  rw [this, up_mv, inv_one, C.u1, mul_one, C.a_inv' g.out.2, up_one, Matrix.one_mulVec, QuotientGroup.out_eq']

theorem ext_co {f : Fn p Γ₁ Γ' κ} (hf : f ∈ M Δ K U' τ₁ τ') :
    ext Δ K K₁ U' τ₁ τ' (co Δ K K₁ U' τ₁ f) = f := by
  funext x
  obtain ⟨δ, hδ, q, k, v, rfl⟩ := C.exists_dec x
  rw [C.ext_eq _ hδ, mul_assoc δ, hf.1 δ hδ]
  have e : ((k : Γ₁), (v : Γ')) = ((k : Γ₁), (1 : Γ')) * (1, (v : Γ')) := by simp
  rw [e, ← mul_assoc, C.right f hf v.2]
  show up (τ₁ (k : Γ₁)⁻¹ * τ' (v : Γ')⁻¹) *ᵥ act τ₁ _ f q.out = _
  rw [C.act_mk (QuotientGroup.out_eq' (QuotientGroup.mk k)) hf]
  show _ *ᵥ up (τ₁ (k : Γ₁)) *ᵥ f (q.out * ((k : Γ₁), 1)) = _
  rw [up_mv, mul_assoc, ← (C.actionsCommute _ k.2 _ (inv_mem v.2)).eq, ← mul_assoc, C.a_inv k.2, one_mul]

theorem ext_int {a : LevelDoubleCosetQuotient Δ K₁ U' → (↥K₁ ⧸ K.subgroupOf K₁) → κ → Ql p} (h : ∀ q g i, a q g i ∈ OE E) :
    IsInt E (ext Δ K K₁ U' τ₁ τ' a) := fun x i => mv_int _ (h _ _) i
theorem co_int {f : Fn p Γ₁ Γ' κ} (h : IsInt E f) (q : LevelDoubleCosetQuotient Δ K₁ U') (g : ↥K₁ ⧸ K.subgroupOf K₁) (i : κ) :
    co Δ K K₁ U' τ₁ f q g i ∈ OE E := mv_int _ (h _) i

end Cx
end ArtinGaloisProofs.B3abs
