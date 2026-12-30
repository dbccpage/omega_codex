import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ConvolutionFunctions
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.ZetaCoefficients
open Ch ArtinAllFields.Cx Lc
variable {p N : ℕ} {K R A W M Y : Type} [Field K] [NumberField K] [CommRing A] [CommRing R] [Algebra R A] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M] {X : Side p K} {S T : Set (Pl K)} {U U₁ U₂ : Subgroup (GA K N)}

variable (R A W) in
def CoinducedModule₃ : Type := A →ₗ[R] W

instance : AddCommGroup (CoinducedModule₃ R A W) := inferInstanceAs (AddCommGroup (A →ₗ[R] W))

def CoinducedModule₃.lm (F : CoinducedModule₃ R A W) : A →ₗ[R] W := F

def evAt (a : A) : CoinducedModule₃ R A W →+ W := .mk' (·.lm a) fun _ _ => rfl

@[ext] theorem CoinducedModule₃.ext {F G : CoinducedModule₃ R A W} (e : ∀ a, evAt a F = evAt a G) : F = G := LinearMap.ext e

instance : SMul A (CoinducedModule₃ R A W) := ⟨fun a F => F.lm ∘ₗ LinearMap.mulRight R a⟩

@[simp] theorem evAt_smul (a b : A) (F : CoinducedModule₃ R A W) : evAt b (a • F) = evAt (b * a) F := rfl
@[simp] theorem zero_evAt (F : CoinducedModule₃ R A W) : evAt 0 F = 0 := F.lm.map_zero
@[simp] theorem add_evAt (a b : A) (F : CoinducedModule₃ R A W) : evAt (a + b) F = evAt a F + evAt b F := F.lm.map_add a b
@[simp] theorem smul_evAt (r : R) (a : A) (F : CoinducedModule₃ R A W) : evAt (r • a) F = r • evAt a F := F.lm.map_smul r a

theorem evAt_alg (r : R) (a : A) (F : CoinducedModule₃ R A W) : evAt a (algebraMap R A r • F) = r • evAt a F := by
  rw [evAt_smul, mul_comm, ← Algebra.smul_def, smul_evAt]

instance : Module A (CoinducedModule₃ R A W) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [mul_add]
  zero_smul _ := by ext; simp

variable (ℓ : A →ₗ[R] R)

def inc : W →ₛₗ[algebraMap R A] CoinducedModule₃ R A W where
  toFun := ℓ.smulRight
  map_add' v w := CoinducedModule₃.ext fun a => smul_add (ℓ a) v w
  map_smul' r w := CoinducedModule₃.ext fun a => (smul_comm (ℓ a) r w).trans (evAt_alg r a (ℓ.smulRight w)).symm

@[simp] theorem evAt_inc (a) (w : W) : evAt a (inc ℓ w) = ℓ a • w := rfl

variable (A) in
def coSub (π : Submodule R (Y → W)) : Submodule A (Y → CoinducedModule₃ R A W) where
  carrier := {F | ∀ a, evAt a ∘ F ∈ π}
  zero_mem' _ := π.zero_mem
  add_mem' f g a := π.add_mem (f a) (g a)
  smul_mem' b _ f a := f (a * b)

theorem coSub_vanish (Z : Set Y) : vanish A (CoinducedModule₃ R A W) Z = coSub A (vanish R W Z) :=
  Submodule.ext fun _ => ⟨fun m a => mem_vanish.2 fun y h => by simp [mem_vanish.1 m y h], fun m y h => CoinducedModule₃.ext fun a => m a y h⟩

variable (R A) in
def coMap (φ : (Y → W) → M) (F : Y → CoinducedModule₃ R A W) : CoinducedModule₃ R A M := Classical.epsilon fun G => ∀ a, evAt a G = φ (evAt a ∘ F)

theorem evAt_coMap {π : Submodule R (Y → W)} {φ : (Y → W) → M} (l : LinOn π φ) {F} (m : F ∈ coSub A π) : ∀ a, evAt a (coMap R A φ F) = φ (evAt a ∘ F) :=
  Classical.epsilon_spec (p := fun G : CoinducedModule₃ R A M => ∀ a, evAt a G = φ (evAt a ∘ F))
    ⟨(⟨⟨fun a => φ (evAt a ∘ F), fun a b => (congrArg φ (by ext; simp)).trans (l.add _ (m a) _ (m b))⟩,
      fun r a => (congrArg φ (by ext; simp)).trans (l.smul r _ (m a))⟩ : A →ₗ[R] M), fun _ => rfl⟩

theorem linOn_coMap {π : Submodule R (Y → W)} {φ : (Y → W) → M} (l : LinOn π φ) : LinOn (coSub A π) (coMap R A φ) :=
  ⟨fun _ f _ g => CoinducedModule₃.ext fun a => by rw [map_add, evAt_coMap l f, evAt_coMap l g, evAt_coMap l (add_mem f g)]; exact l.add _ (f a) _ (g a),
    fun b _ f => CoinducedModule₃.ext fun a => by rw [evAt_smul, evAt_coMap l f, evAt_coMap l (Submodule.smul_mem _ b f)]; rfl⟩

theorem mem_coef_co {π : Submodule R (GA K N → W)} {F} : F ∈ coef S U (coSub A π) ↔ F ∈ coef (R := A) S U ⊤ ∧ F ∈ coSub A (coef S U π) :=
  ⟨fun m => ⟨⟨fun _ => trivial, m.2⟩, fun b => ⟨fun x => m.1 x b, fun u h a => congrArg (evAt b) (m.2.1 u h a), m.2.2.1.mono fun _ e a => congrArg (evAt b) (e a),
    m.2.2.2.imp fun _ => .imp_right fun e a n => congrArg (evAt b) (e a n)⟩⟩, fun m => ⟨fun x b => (m.2 b).1 x, m.1.2⟩⟩

variable (Ψ Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W) (Θ : OrdinaryCoefficientSystem N K A (CoinducedModule₃ R A W)) {Θ₂ Θ₁ : OrdinaryCoefficientSystem N K A (CoinducedModule₃ R A W)}

variable (X S U) in
structure IsLift : Prop where
  valid : Ψ.Valid
  valid' : Θ.Valid
  le : ∀ s, Ψ.sub s ≤ coef S U ⊤
  sub : ∀ {s F}, F ∈ Θ.sub s ↔ F ∈ coef (R := A) S U ⊤ ∧ F ∈ coSub A (Ψ.sub s)
  null : ∀ s, Θ.null s = coSub A (Ψ.null s)
  act : Ψ.act = Θ.act
  ρ : Ψ.ρ = fun γ f a => f ((X.emb γ)⁻¹ * a)
  ρ' : Θ.ρ = fun γ f a => f ((X.emb γ)⁻¹ * a)

def down : Θ.Ch →+ Ψ.Ch := (evAt 1).comp (Θ.desc fun s => coMap R A (Ψ.of s)).toAddMonoidHom

def operatorCoefficient : (Θ₂.Ch →ₗ[A] Θ₁.Ch) →+ Ψ₂.Ch →ₗ[R] Ψ₁.Ch := .mk' (fun T =>
  { toFun x := down Ψ₁ Θ₁ (T (change (inc ℓ) Ψ₂ Θ₂ x))
    map_add' := by simp
    map_smul' r x := by simp only [down, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.map_smulₛₗ, RingHom.id_apply, evAt_alg] })
  fun _ _ => LinearMap.ext fun _ => (down Ψ₁ Θ₁).map_add _ _

theorem operatorCoefficient_apply (T : Θ₂.Ch →ₗ[A] Θ₁.Ch) (x) : operatorCoefficient ℓ Ψ₂ Ψ₁ T x = down Ψ₁ Θ₁ (T (change (inc ℓ) Ψ₂ Θ₂ x)) := rfl

variable {Ψ Ψ₂ Ψ₁ Θ} {Ψ' : OrdinaryCoefficientSystem N K R M} {Θ' : OrdinaryCoefficientSystem N K A (CoinducedModule₃ R A M)}

structure Over (F : Ψ.Ch →ₗ[R] Ψ'.Ch) (G : Θ.Ch →ₗ[A] Θ'.Ch) : Prop where
  up : ∀ (ℓ : A →ₗ[R] R) x, change (inc ℓ) Ψ' Θ' (F x) = G (change (inc ℓ) Ψ Θ x)
  down : ∀ x, F (down Ψ Θ x) = down Ψ' Θ' (G x)

theorem Over.square {Ψ₂' Ψ₁' : OrdinaryCoefficientSystem N K R M} {Θ₂' Θ₁' : OrdinaryCoefficientSystem N K A (CoinducedModule₃ R A M)} {T : Θ₂.Ch →ₗ[A] Θ₁.Ch} {T' : Θ₂'.Ch →ₗ[A] Θ₁'.Ch} {F₂ F₁ G₂ G₁}
    (o₂ : Over F₂ G₂) (o₁ : Over F₁ G₁) (e : T' ∘ₗ G₂ = G₁ ∘ₗ T) : operatorCoefficient ℓ Ψ₂' Ψ₁' T' ∘ₗ F₂ = F₁ ∘ₗ operatorCoefficient ℓ Ψ₂ Ψ₁ T := by
  ext x
  simp only [LinearMap.comp_apply, operatorCoefficient_apply, o₂.up, o₁.down]
  exact congrArg _ (LinearMap.congr_fun e _)

theorem Over.mul {F : Module.End R Ψ.Ch} {G : Module.End A Θ.Ch} (o : Over F G) (T) :
    operatorCoefficient ℓ Ψ Ψ (G * T) = F * operatorCoefficient ℓ Ψ Ψ T ∧ operatorCoefficient ℓ Ψ Ψ (T * G) = operatorCoefficient ℓ Ψ Ψ T * F := by
  constructor <;> ext <;> simp only [Module.End.mul_apply, operatorCoefficient_apply, o.up, o.down]

namespace IsLift
variable (L : IsLift X S U Ψ Θ)
include L

theorem isChange : IsChange (inc ℓ) Ψ Θ :=
  ⟨L.act, fun _ _ => by rw [L.ρ, L.ρ']; rfl, fun s f k => have m := L.le s k; L.sub.2
    ⟨⟨fun _ => trivial, fun u h a => congrArg (inc ℓ) (m.2.1 u h a), m.2.2.1.mono fun _ e a => congrArg (inc ℓ) (e a),
      m.2.2.2.imp fun _ => .imp_right fun e a n => by simp [e a n]⟩, fun a => Submodule.smul_mem _ (ℓ a) k⟩,
    fun s _ m => (L.null s).ge fun a => Submodule.smul_mem _ (ℓ a) m⟩

theorem linOn {s} {φ : (GA K N → W) → M} (l : LinOn (Ψ.sub s) φ) : LinOn (Θ.sub s) (coMap R A φ) :=
  ⟨fun _ f _ g => (linOn_coMap l).add _ (L.sub.1 f).2 _ (L.sub.1 g).2, fun b _ f => (linOn_coMap l).smul b _ (L.sub.1 f).2⟩

theorem down_of (s F) (m : F ∈ Θ.sub s) : down Ψ Θ (Θ.of s F) = Ψ.of s (evAt 1 ∘ F) := by
  have e {s F} (m : F ∈ Θ.sub s) := evAt_coMap (Ψ.isCo_of.lin s) (L.sub.1 m).2
  refine (congrArg (evAt 1) (Sys.IsCo.desc_of ⟨fun F => CoinducedModule₃.ext fun a => ?_, fun s => L.linOn (Ψ.isCo_of.lin s),
    fun s F m n => CoinducedModule₃.ext fun a => (e m a).trans (Sys.of_null ((L.null s).le n a)), fun γ s F m m' => CoinducedModule₃.ext fun a => ?_⟩ m)).trans (e m 1)
  · exact (evAt_coMap (π := ⊤) (φ := Ψ.of []) ⟨by simp, by simp⟩ (fun _ => trivial) a).trans Sys.of_nil
  have k := (L.sub.1 m).2 a
  rw [e m, e m', ← Ψ.isCo_of.inv γ s _ k (L.valid.sub_act γ s _ k), L.act, L.ρ, L.ρ']; rfl

theorem isHom_down : IsHom 0 (down Ψ Θ) := by
  refine ⟨fun n _ => Sys.mem_of_deg _ fun s F m l => L.down_of s F m ▸ Sys.of_mem (by omega),
    Sys.Ch.ind (fun s F m => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  rw [L.down_of s F m, L.valid'.d_of m, L.valid.d_of ((L.sub.1 m).2 1), ArtinSoluble.Z.K.map_cob]
  refine ArtinSoluble.Z.K.cob_congr fun t le _ => ?_
  obtain rfl | ne := eq_or_ne t []
  · simp
  exact (L.down_of t F (L.valid'.sub_anti ne le m)).symm

theorem isHom_up : IsHom 0 (change (inc ℓ) Ψ Θ) := (L.isChange ℓ).isHom L.valid L.valid'

theorem over_map (L' : IsLift X S U₁ Ψ' Θ') {θ θ'} (m : Ψ.IsMap Ψ' id id θ) (m' : Θ.IsMap Θ' id id θ')
    (e : ∀ s ≠ [], ∀ F ∈ Θ.sub s, ∀ a, evAt a ∘ θ' F = θ (evAt a ∘ F)) : Over (Ψ.map Ψ' id θ) (Θ.map Θ' id θ') := by
  refine ⟨fun ℓ => Sys.Ch.ind (fun s f k => ?_) fun x y a b => by simp only [map_add, a, b],
    Sys.Ch.ind (fun s f k => ?_) fun x y a b => by simp only [map_add, a, b]⟩ <;> obtain rfl | ne := eq_or_ne s []
  · simp
  · have k' := (L.isChange ℓ).sub s f k
    rw [m.map_of k, (L.isChange ℓ).of k, m'.map_of k', (L'.isChange ℓ).of (m.sub s ne f k)]
    exact congrArg _ (funext fun x => CoinducedModule₃.ext fun a => (congrFun ((e s ne _ k' a).trans ((m.lin s ne).smul (ℓ a) f k)) x).symm)
  · simp
  · rw [m'.map_of k, L.down_of s f k, L'.down_of _ _ (m'.sub s ne f k), m.map_of ((L.sub.1 k).2 1), e s ne f k]

theorem over_locOp (L' : IsLift X S U Ψ' Θ') (le : T ⊆ S) {φ} (m : Ψ.IsMap Ψ' id id (locOp T φ)) :
    Θ.IsMap Θ' id id (locOp T (coMap R A φ)) ∧ Over (Ψ.map Ψ' id (locOp T φ)) (Θ.map Θ' id (locOp T (coMap R A φ))) := by
  have l {s} (ne : s ≠ []) x : LinOn (Ψ.sub s) (locOp T φ · x) :=
    ⟨fun _ f _ g => congrFun ((m.lin s ne).add _ f _ g) x, fun r _ f => congrFun ((m.lin s ne).smul r _ f) x⟩
  have e s (ne : s ≠ []) F (k : F ∈ Θ.sub s) a : evAt a ∘ locOp T (coMap R A φ) F = locOp T φ (evAt a ∘ F) :=
    funext fun x => evAt_coMap (l ne x) (L.sub.1 k).2 a
  suffices m' : _ from ⟨m', L.over_map L' m m' e⟩
  refine ⟨L.act ▸ L'.act ▸ m.act, fun s ne => ⟨fun _ f _ g => funext fun x => (L.linOn (l ne x)).add _ f _ g, fun r _ f => funext fun x => (L.linOn (l ne x)).smul r _ f⟩,
    fun _ _ _ _ _ => funext fun _ => by simp only [L.ρ', L'.ρ', locOp, id, mul_assoc],
    fun s ne F k => L'.sub.2 ⟨?_, fun a => e s ne F k a ▸ m.sub s ne _ ((L.sub.1 k).2 a)⟩,
    fun s ne F k n => (L'.null _).ge fun a => e s ne F k a ▸ m.null s ne _ ((L.sub.1 k).2 a) ((L.null s).le n a)⟩
  obtain ⟨-, a, b, C, c, z⟩ := (L.sub.1 k).1
  have dj := disjoint_compl_left.mono_right le
  refine ⟨fun _ => trivial, fun u h x => ?_, b.mono fun _ e _ => by simp only [locOp, mul_assoc, e], C, c, fun x n => ?_⟩
  · simp only [locOp, ← Cx.Cv.off_comm (S := T) (g := part Sᶜ u) (by simp [part_part, dj.symm.inter_eq]), a u h]
  · exact (congrArg (coMap R A φ) (funext fun g => z _ (by simpa [part_part, dj.inter_eq]))).trans (L.linOn (l ne x)).zero

variable (L₁ : IsLift X S U₁ Ψ₁ Θ₁) {Z Z' H : Θ.Ch →ₗ[A] Θ₁.Ch}
include L₁

theorem isHom (h : IsHom 0 Z) : IsHom 0 (operatorCoefficient ℓ Ψ Ψ₁ Z) := by
  rw [show ⇑(operatorCoefficient ℓ Ψ Ψ₁ Z) = _ from funext (operatorCoefficient_apply _ _ _ _)]
  exact (L₁.isHom_down.comp (h.comp (L.isHom_up ℓ))).cast (by simp)

theorem sand_homotopy (h : Deg 1 H ∧ ∀ x, Z x - Z' x = d (H x) + H (d x)) :
    Deg 1 (operatorCoefficient ℓ Ψ Ψ₁ H) ∧ ∀ x, operatorCoefficient ℓ Ψ Ψ₁ Z x - operatorCoefficient ℓ Ψ Ψ₁ Z' x = d (operatorCoefficient ℓ Ψ Ψ₁ H x) + operatorCoefficient ℓ Ψ Ψ₁ H (d x) :=
  ⟨fun n x m => by simpa only [add_zero, operatorCoefficient_apply] using L₁.isHom_down.deg (h.1 ((L.isHom_up ℓ).deg m)), fun x => by
    simp only [operatorCoefficient_apply]
    rw [← (down Ψ₁ Θ₁).map_sub, h.2, map_add, L₁.isHom_down.comm, (L.isHom_up ℓ).comm]⟩

theorem htpy : Htpy A 0 Z Z' → Htpy R 0 (operatorCoefficient ℓ Ψ Ψ₁ Z) (operatorCoefficient ℓ Ψ Ψ₁ Z') := fun ⟨_, h⟩ => ⟨_, L.sand_homotopy ℓ L₁ h⟩
end IsLift

variable [Fact p.Prime]

variable (A X S U) in
theorem isLift_sys (π : Submodule R (GA K N → W)) (B) : IsLift X S U (X.sys (coef S U π) B) (X.sys (coef S U (coSub A π)) B) :=
  ⟨X.valid_sys, X.valid_sys, fun _ _ m => ⟨fun _ => trivial, m.2⟩, mem_coef_co, fun _ => coSub_vanish _, rfl, rfl, rfl⟩

variable (A X S U) in
theorem isLift_rel (π : Submodule R (GA K N → W)) (B₀ B) : IsLift X S U (X.rel (coef S U π) B₀ B) (X.rel (coef S U (coSub A π)) B₀ B) :=
  ⟨X.valid_rel, X.valid_rel, fun _ _ m => ⟨fun _ => trivial, m.1.2⟩,
    ((mem_coef_co.and (SetLike.ext_iff.1 (coSub_vanish _) _)).trans and_assoc).trans (and_congr_right' forall_and.symm), fun _ => coSub_vanish _, rfl, rfl, rfl⟩

variable (A) in
theorem exists_lift (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) : ∃ Θ : _ → OrdinaryCoefficientSystem N K A (CoinducedModule₃ R A W),
    X.IsPair' S T U₁ U₂ (Θ U₂) (Θ U₁) ∧ IsLift X S U₂ Ψ₂ (Θ U₂) ∧ IsLift X S U₁ Ψ₁ (Θ U₁) := by
  obtain ⟨π, B, h⟩ | ⟨π, B₀, B, h₀, h⟩ := k
  · exact ⟨fun U => X.sys (coef S U (coSub A π)) B, .sys _ _ h, isLift_sys .., isLift_sys ..⟩
  · exact ⟨fun U => X.rel (coef S U (coSub A π)) B₀ B, .rel _ _ _ h₀ h, isLift_rel .., isLift_rel ..⟩

variable (A) in
abbrev coCoef (C : X.Coef N R S) : X.Coef N A S := ⟨CoinducedModule₃ R A C.W, coSub A C.π, C.A, C.supp⟩

theorem natHtpy {Z Z' : ∀ C : X.Coef N A S, (C.sys U₂).Ch →ₗ[A] (C.sys U₁).Ch} (h : NatHtpy Z Z') {F F' : ∀ C : X.Coef N R S, (C.sys U₂).Ch →ₗ[R] (C.sys U₁).Ch}
    (e : ∀ C, F C = operatorCoefficient ℓ _ _ (Z (coCoef A C)) ∧ F' C = operatorCoefficient ℓ _ _ (Z' (coCoef A C))) : NatHtpy F F' := by
  obtain ⟨H, n, h⟩ := h
  have L U (C : X.Coef N R S) := isLift_sys A X S U C.π C.A
  refine ⟨fun C => operatorCoefficient ℓ _ _ (H (coCoef A C)), fun C C' φ m₂ m₁ => ?_, fun C => ?_⟩
  · obtain ⟨m₂, o₂⟩ := (L U₂ C).over_locOp (L U₂ C') subset_rfl m₂
    obtain ⟨m₁, o₁⟩ := (L U₁ C).over_locOp (L U₁ C') subset_rfl m₁
    exact o₂.square ℓ o₁ (n (coCoef A C) (coCoef A C') _ m₂ m₁)
  · rw [(e C).1, (e C).2]; exact (L U₂ C).sand_homotopy ℓ (L U₁ C) (h (coCoef A C))

end ArtinAllFields.EF.Op.ZetaCoefficients
