import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.RowDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStageDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
noncomputable section
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Sh.PatchedKunneth.Row
open CategoryTheory Ch _root_.ArtinAllFields.Cx
variable {p N n n' : ℕ} [Fact p.Prime] {K R A : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing A] [Algebra ℤ_[p] A] {X : Side p K}
  {S : Set (Pl K)} {φ : R →+* A} {t : A}

section
variable {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module A W'] (T : Oper N R X S) {π : Submodule R (GA K N → W)} {𝒜 𝒜' : Set (Pos K)}

theorem supp_empty : X.IsSupp S ∅ := fun _ h => h.elim

theorem lin_spec (h : X.IsSupp S 𝒜) : IsHom 0 (T.lin π 𝒜) ∧ T.on π 𝒜 = IsDifferentialGraded.toHom _ _ (T.lin π 𝒜) :=
  Classical.epsilon_spec (p := fun F : Module.End R (X.sys (coef S (cong p K N) π) 𝒜).Ch => IsHom 0 F ∧ T.on π 𝒜 = IsDifferentialGraded.toHom _ _ F)
    ⟨T.ch ⟨W, π, 𝒜, h⟩, T.isHom_zero_operator_ch ⟨W, π, 𝒜, h⟩, (dif_pos h).trans (T.toHom_chainMap ⟨W, π, 𝒜, h⟩).symm⟩

theorem lin_eq (C : X.Coef N R S) : T.lin C.π C.A = T.ch C := ExactFreeChains.val_ext (ExactFreeChains.dg C) fun i x => by
  rw [T.chainMap_val, ← show T.on C.π C.A = T.1 C from dif_pos C.supp, (lin_spec T C.supp).2]
  exact (IsDifferentialGraded.val_toHom _ _ (lin_spec T C.supp).1 x).symm

theorem lin_change {π' : Submodule A (GA K N → W')} {w : W →ₛₗ[φ] W'} (h : X.IsSupp S 𝒜) (h' : X.IsSupp S 𝒜')
    (c : IsChange w (X.sys (coef S (cong p K N) π) 𝒜) (X.sys (coef S (cong p K N) π') 𝒜')) (x) :
    (T.push φ S).lin π' 𝒜' (change w _ _ x) = change w _ _ (T.lin π 𝒜 x) := by
  rw [lin_eq T ⟨W, π, 𝒜, h⟩, lin_eq _ ⟨W', π', 𝒜', h'⟩]
  exact T.ov_ch_push_ch φ le_rfl ⟨W, π, 𝒜, h⟩ ⟨W', π', 𝒜', h'⟩ w c x

theorem push_self : T.push (.id R) S = T := T.push_eq _ le_rfl fun C C' w k x => by
  have e : locOp (N := N) S (fun f => w (f 1)) = (w ∘ ·) := by ext; simp [locOp]
  have m := isMap_change k
  rw [← e] at m
  rw [← map_eq_change k, ← e]
  exact LinearMap.congr_fun (T.isNat_operator_ch C C' _ m m) x

theorem on_linear (h : X.IsSupp S 𝒜) : IsLinearMap R fun T : Oper N R X S => T.on π 𝒜 := by
  simp only [Oper.on, dif_pos h]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
end

theorem isHom_lim {ι : Type*} {𝔉 : Filter ι} [𝔉.NeBot] {L : Type} [AddCommGroup L] [DifferentialGrading L] {f : ι → L → L} {g : L → L} (h : ∀ t, IsHom 0 (f t))
    (e : ∀ x, ∀ᶠ t in 𝔉, f t x = g x) : IsHom 0 g := by
  choose t a b using fun x => ((e x).and (e (d x))).exists
  exact ⟨fun _ x m => by rw [← a x]; exact (h _).deg m, fun x => by rw [← a x, ← b x, (h _).comm]⟩

theorem Pres.Lies.lim {ι : Type*} {𝔉 : Filter ι} {M : ℤ → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module R (M a)] [∀ a, DifferentialGrading (M a)] {δ : ∀ a, M a →ₗ[R] M (a + 1)} {s Y}
    {P : Pres s δ 0 Y} {f : ι → ∀ a, M a → M a} {F : ι → (Y ⟶ Y)} {g G} (l : P.Lies P g G) (l' : ∀ t, P.Lies P (f t) (F t))
    (e : ∀ a x, ∀ᶠ t in 𝔉, f t a x = g a x) (k v) : ∀ᶠ t in 𝔉, ((F t).f k).hom v = (G.f k).hom v := by
  let Q : Submodule R (Y.X k) := ⟨⟨⟨{v | ∀ᶠ t in 𝔉, ((F t).f k).hom v = (G.f k).hom v}, fun a b => Filter.Eventually.mono (.and a b) fun _ h => by
    rw [map_add, map_add, h.1, h.2]⟩, Filter.Eventually.of_forall fun _ => by rw [map_zero, map_zero]⟩, fun _ _ a => Filter.Eventually.mono a fun _ h => by rw [map_smul, map_smul, h]⟩
  have : Q.mkQ = 0 := P.ext fun a x m => (Submodule.Quotient.mk_eq_zero Q).2 ((e a x).mono fun t h => by rw [(l m).2, (l' t m).2, h])
  exact (Submodule.Quotient.mk_eq_zero Q).1 (LinearMap.congr_fun this v)

variable (n n' R X S) in
structure Dat where
  {W W₁ W₂ : Type}
  [a : AddCommGroup W] [m : Module R W] [a₁ : AddCommGroup W₁] [m₁ : Module R W₁] [a₂ : AddCommGroup W₂] [m₂ : Module R W₂]
  π : Submodule R (GA K (n + n') → W)
  π₀ : Submodule R (GA K n → W₁)
  π₂ : Submodule R (GA K n' → W₂)
  μ : W₁ →ₗ[R] W₂ →ₗ[R] W
  {σ : Submodule R (Face.LeviGroup n n' (Af K) → W)}
  step : Face.IsStep X S π σ
  {π₁ : Submodule R (GA K n → W₁)}
  prod : Face.IsProd p S σ μ π₁ π₂
  std : Face.IsStdProd X S σ μ π₁ π₂
  tw : Face.twSub X S n' π₀ = π₁

attribute [local instance] Dat.a Dat.m Dat.a₁ Dat.m₁ Dat.a₂ Dat.m₂

namespace Dat
variable (D : Dat n n' R X S) (b : Bool)

abbrev Z : Type := (Face.ends X S D.π {b}).Ch
abbrev Y (E : Set Bool) : Type := (Face.high X S D.π E).Ch
abbrev T : Type := (Face.low X S D.π₀).Ch ⊗[R] (Face.low X S D.π₂).Ch

theorem dgZ : IsDifferentialGraded R (D.Z b) := X.valid_rel.isDifferentialGraded₂
theorem dgT : IsDifferentialGraded R D.T := X.valid_sys.isDifferentialGraded₂.tensor X.valid_sys.isDifferentialGraded₂

def e : D.Z b →ₗ[R] D.T := Face.faceMap X S b D.π D.σ D.μ D.π₁ D.π₂ D.π₀ {b}
def i : D.Z b →ₗ[R] D.Y {b} := Sys.map _ _ id id
def r : D.Y {b} →ₗ[R] D.Y ∅ := Sys.map _ _ id id

theorem bij : Set.BijOn (Face.tw n' R X) (coef S (cong p K n) D.π₁) (coef S (cong p K n) D.π₀ : Set (GA K n → D.W₁)) := by
  rw [← D.tw]; exact Face.bijOn_twSub D.step.lev D.step.nil

theorem isEquiv : Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) (D.e b) := D.step.isEquiv_faceMap D.prod D.bij b

theorem exact : IsHom 0 (D.i b) ∧ IsHom 0 (D.r b) ∧ Function.Injective (D.i b) ∧ Function.Exact (D.i b) (D.r b) ∧ Function.Surjective (D.r b) :=
  X.exact_rel (Face.allow_mono (Set.empty_subset _))

theorem ci : IsChange (LinearMap.id (R := R)) (Face.ends X S D.π {b}) (Face.high X S D.π {b}) := ⟨rfl, fun _ _ => rfl, fun _ _ m => m.1, fun _ _ => id⟩

theorem i_eq : D.i b = change .id _ _ := map_eq_change (D.ci b)

theorem exists_op (T : Oper (n + n') R X S) : ∃ F : D.Z b →ₗ[R] D.Z b, ∀ x, D.i b (F x) = T.lin D.π _ (D.i b x) := by
  have c : IsChange (LinearMap.id (R := R)) (Face.high X S D.π {b}) (Face.high X S D.π ∅) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun _ _ z a m => z a (Face.survivingSet_mono (Set.empty_subset _) m)⟩
  have h := lin_change T (X.isSupp_allow D.step.lev) (X.isSupp_allow D.step.lev) c
  rw [← show D.r b = change .id _ _ from map_eq_change c] at h
  obtain ⟨-, -, inj, ex, -⟩ := D.exact b
  choose F e using fun x => (ex (T.lin D.π _ (D.i b x))).1 (by rw [← h, ex.apply_apply_eq_zero, map_zero])
  exact ⟨⟨⟨F, fun _ _ => inj (by simp only [e, map_add])⟩, fun _ _ => inj (by simp only [e, map_smul, RingHom.id_apply])⟩, e⟩

def op (T : Oper (n + n') R X S) : D.Z b →ₗ[R] D.Z b := (D.exists_op b T).choose

theorem i_op (T x) : D.i b (D.op b T x) = T.lin D.π _ (D.i b x) := (D.exists_op b T).choose_spec x

theorem isHom_op (T) : IsHom 0 (D.op b T) := by
  obtain ⟨h, -, inj, -⟩ := D.exact b
  have l := (lin_spec T (π := D.π) (𝒜 := X.allow S (Face.types n n' {b})) (X.isSupp_allow D.step.lev)).1
  exact ⟨fun n x m => mem_of_inj (D.dgZ b) X.valid_sys.isDifferentialGraded₂ (D.i b) h.deg inj (by simpa only [i_op, add_zero] using l.deg (h.deg m)),
    fun x => inj (by rw [← h.comm, i_op, i_op, l.comm, h.comm])⟩

def op₂ (T₁ : Oper n R X S) (T₂ : Oper n' R X S) : D.T →ₗ[R] D.T := TensorProduct.map (T₁.lin D.π₀ ∅) (T₂.lin D.π₂ ∅)

variable (φ) in
def sum (D : Dat n n' A X S) (t : BdVal n n' R X S) : D.T →ₗ[A] D.T := ∑ a ∈ Finset.range t.1, D.op₂ ((t.2.1 a).push φ S) ((t.2.2 a).push φ S)

theorem isHom_sum (D : Dat n n' A X S) (t) : IsHom 0 (D.sum φ t) := by
  rw [show ⇑(D.sum φ t) = _ from funext (LinearMap.sum_apply _ _)]
  exact .sum fun _ _ => isHom_tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (lin_spec _ supp_empty).1 (lin_spec _ supp_empty).1

theorem bd (D : Dat n n' A X S) {b 𝒵₁ 𝒵₂} {T : Oper (n + n') R X S} {𝔉} (h : T.HasBdLoc b 𝒵₁ 𝒵₂ 𝔉) (c₁ : HasCen X S D.π₀ (Prod.map id φ '' 𝒵₁))
    (c₂ : HasCen X S D.π₂ (Prod.map id φ '' 𝒵₂)) : ∃ G : D.T →ₗ[A] D.T, Htpy A (-(deg K * (n * n') : ℕ)) (D.e b ∘ₗ D.op b (T.push φ S)) (G ∘ₗ D.e b) ∧
      ∀ c, ∀ᶠ t in 𝔉, D.sum φ t c = G c :=
  h A D.W D.W₁ D.W₂ φ D.π D.σ D.μ D.π₀ _ D.π₂ _ D.step D.prod D.std rfl D.bij c₁ c₂ _ (LinearMap.ext (D.i_op b _))
end Dat

variable {D D₀ D₂ D₃ : Dat n n' R X S} {D' : Dat n n' A X S}

variable (φ D D') in
structure Mor where
  w : D.W →ₛₗ[φ] D'.W
  w₁ : D.W₁ →ₛₗ[φ] D'.W₁
  w₂ : D.W₂ →ₛₗ[φ] D'.W₂
  μ : ∀ x y, w (D.μ x y) = D'.μ (w₁ x) (w₂ y)
  π : ∀ f ∈ D.π, w ∘ f ∈ D'.π
  π₀ : ∀ f ∈ D.π₀, w₁ ∘ f ∈ D'.π₀
  π₂ : ∀ f ∈ D.π₂, w₂ ∘ f ∈ D'.π₂

namespace Mor
variable (m : Mor φ D D') (b : Bool)

def one : Mor (.id R) D D := ⟨.id, .id, .id, fun _ _ => rfl, fun _ => id, fun _ => id, fun _ => id⟩
def zero : Mor (.id R) D D := ⟨0, 0, .id, by simp, fun _ _ => D.π.zero_mem, fun _ _ => D.π₀.zero_mem, fun _ => id⟩

theorem cy (E) : IsChange m.w (Face.high X S D.π E) (Face.high X S D'.π E) := Face.isChange_sys _ m.π _
theorem c₁ : IsChange m.w₁ (Face.low X S D.π₀) (Face.low X S D'.π₀) := Face.isChange_sys _ m.π₀ _
theorem c₂ : IsChange m.w₂ (Face.low X S D.π₂) (Face.low X S D'.π₂) := Face.isChange_sys _ m.π₂ _
theorem cz : IsChange m.w (Face.ends X S D.π {b}) (Face.ends X S D'.π {b}) :=
  ⟨rfl, fun _ _ => rfl, fun s f k => ⟨(m.cy ∅).sub s f k.1, (m.cy ∅).null s f k.2⟩, (m.cy _).null⟩

def z : D.Z b →ₛₗ[φ] D'.Z b := change m.w _ _
def y (E) : D.Y E →ₛₗ[φ] D'.Y E := change m.w _ _
def tn : D.T →ₛₗ[φ] D'.T := TensorProduct.map (change m.w₁ _ _) (change m.w₂ _ _)

theorem tn_tmul_eq_change_tmul (x y) : m.tn (x ⊗ₜ y) = change m.w₁ _ _ x ⊗ₜ change m.w₂ _ _ y := rfl

theorem hz : IsHom 0 (m.z b) := (m.cz b).isHom X.valid_rel X.valid_rel
theorem ht : IsHom 0 m.tn :=
  isHom_tensor X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (m.c₁.isHom X.valid_sys X.valid_sys) (m.c₂.isHom X.valid_sys X.valid_sys)

theorem one_z : (one (D := D)).z b = .id := change_id
theorem one_tensor₂ : (one (D := D)).tn = .id := (congrArg₂ TensorProduct.map change_id change_id).trans TensorProduct.map_id

theorem e_z (x) : D'.e b (m.z b x) = m.tn (D.e b x) := by
  refine D.step.faceMap_change D.prod D.bij D'.step D'.prod D'.bij (Set.mem_singleton b)
    m.w m.w₁ m.w₂ m.μ m.π (fun f h => D'.tw.le (Face.mem_twSub.2 ?_)) m.π₂ x
  have he (z : (Af K)ˣ) : φ (eps p S R z) = eps p S A z := EndMap.map_padic D'.step.nil φ _
  simpa only [Function.comp_def, Units.smul_def, Units.val_pow_eq_pow_val, map_smulₛₗ, map_pow, he] using m.π₀ _ (Face.mem_twSub.1 (D.tw.ge h))

theorem i_z (x) : D'.i b (m.z b x) = m.y _ (D.i b x) := by
  rw [D.i_eq, D'.i_eq, z, y]
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f k => rw [(m.cz b).of k, (D.ci b).of k, (D'.ci b).of ((m.cz b).sub s f k), (m.cy _).of ((D.ci b).sub s f k)]; rfl

theorem op_z (T : Oper (n + n') R X S) (x) : m.z b (D.op b T x) = D'.op b (T.push φ S) (m.z b x) := (D'.exact b).2.2.1 <| by
  simp only [i_z, Dat.i_op]
  exact (lin_change T (X.isSupp_allow D.step.lev) (X.isSupp_allow D.step.lev) (m.cy _) _).symm

theorem tensor_operator_comm (T₁ T₂ x) : m.tn (D.op₂ T₁ T₂ x) = D'.op₂ (T₁.push φ S) (T₂.push φ S) (m.tn x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | tmul x y => simp only [Dat.op₂, tn_tmul_eq_change_tmul, TensorProduct.map_tmul, lin_change _ supp_empty supp_empty m.c₁, lin_change _ supp_empty supp_empty m.c₂]
end Mor

def Square (u : Mor (.id R) D D₂) (v : Mor φ D₂ D') (t : A) (u' : Mor (.id R) D D₃) (v' : Mor φ D₃ D') : Prop := (∀ x, v.w (u.w x) = t • v'.w (u'.w x)) ∧
  ∃ t₁ t₂, t₁ * t₂ = t ∧ (∀ x, v.w₁ (u.w₁ x) = t₁ • v'.w₁ (u'.w₁ x)) ∧ ∀ x, v.w₂ (u.w₂ x) = t₂ • v'.w₂ (u'.w₂ x)

section
variable {u : Mor (.id R) D D₂} {v : Mor φ D₂ D'} {u' : Mor (.id R) D D₃} {v' : Mor φ D₃ D'}

theorem Square.z (h : Square u v t u' v') (b x) : v.z b (u.z b x) = t • v'.z b (u'.z b x) := change_sq (u.cz b) (v.cz b) (u'.cz b) (v'.cz b) h.1 x

theorem Square.tn (h : Square u v t u' v') (x) : v.tn (u.tn x) = t • v'.tn (u'.tn x) := by
  obtain ⟨-, t₁, t₂, rfl, h₁, h₂⟩ := h
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y a b => simp only [map_add, a, b, smul_add]
  | tmul x y =>
    simp only [Mor.tn_tmul_eq_change_tmul]
    rw [change_sq u.c₁ v.c₁ u'.c₁ v'.c₁ h₁, change_sq u.c₂ v.c₂ u'.c₂ v'.c₂ h₂, TensorProduct.smul_tmul_smul]
end

variable {D : ℤ → Dat n n' R X S} {u : ∀ a, Mor (.id R) (D a) (D (a + 1))}

variable (φ t D₀ D' u) in
structure Big where
  j : ∀ a, Mor (.id R) (D a) D₀
  q : ∀ a, Mor (.id R) D₀ (D a)
  U : Mor (.id R) D₀ D₀
  m : Mor φ D₀ D'
  qj : ∀ a, Square (j a) (q a) 1 .one .one
  ju : ∀ a, Square (u a) (j _) 1 (j a) U
  squareQU : ∀ a, Square U (q _) 1 (q a) (u a)
  mU : Square U m t .one m
  bz : ∀ b, Function.Bijective (m.z b)
  bt : Function.Bijective m.tn

theorem Big.diagZ (B : Big φ t D₀ D' u) (b) : ∃ Δ : Diag (M := fun a => (D a).Z b) φ t (fun a => (u a).z b) (D'.Z b),
    (∀ a x, Δ.i a x = B.m.z b ((B.j a).z b x)) ∧ ∀ a y, Δ.p a (B.m.z b y) = (B.q a).z b y :=
  exists_diag (D₀.dgZ b) (D'.dgZ b) (fun a => (B.j a).z b) (fun a => (B.q a).z b) (B.U.z b) (B.m.z b) (B.bz b) (fun _ => Mor.hz ..) (fun _ => Mor.hz ..) (Mor.hz ..)
    (fun a x => by rw [(B.qj a).z, Mor.one_z, one_smul]; rfl) (fun a x => ((B.ju a).z b x).trans (one_smul ..)) (fun a x => ((B.squareQU a).z b x).trans (one_smul ..))
    fun x => by rw [B.mU.z, Mor.one_z]; rfl

theorem Big.diagT (B : Big φ t D₀ D' u) : ∃ Δ : Diag (M := fun a => (D a).T) φ t (fun a => (u a).tn) D'.T,
    (∀ a x, Δ.i a x = B.m.tn ((B.j a).tn x)) ∧ ∀ a y, Δ.p a (B.m.tn y) = (B.q a).tn y :=
  exists_diag D₀.dgT D'.dgT (fun a => (B.j a).tn) (fun a => (B.q a).tn) B.U.tn B.m.tn B.bt (fun _ => Mor.ht _) (fun _ => Mor.ht _) (Mor.ht _)
    (fun a x => by rw [(B.qj a).tn, Mor.one_tensor₂, one_smul]; rfl) (fun a x => ((B.ju a).tn x).trans (one_smul ..)) (fun a x => ((B.squareQU a).tn x).trans (one_smul ..))
    fun x => by rw [B.mU.tn, Mor.one_tensor₂]; rfl

set_option maxHeartbeats 600000 in
open MonoidalCategory in
theorem Big.stage (B : Big φ t D₀ D' u) {b 𝒵₁ 𝒵₂} (c₁ : HasCen X S D'.π₀ (Prod.map id φ '' 𝒵₁)) (c₂ : HasCen X S D'.π₂ (Prod.map id φ '' 𝒵₂)) {s}
    {Z Y Y' P Q : ArtinAllFields.OperatorCalculus.Cx R} (PZ : Pres (M := fun a => (D a).Z b) s (fun a => (u a).z b) 0 Z) (PY : Pres (M := fun a => (D a).Y {b}) s (fun a => (u a).y _) 0 Y)
    (PY' : Pres (M := fun a => (D a).Y ∅) s (fun a => (u a).y _) 0 Y') (PT : Pres (M := fun a => (D a).T) s (fun a => (u a).tn) 0 (tensorObj P Q))
    {res} {op : Oper (n + n') R X S → (Y ⟶ Y)} {op₁ : Oper n R X S → (P ⟶ P)} {op₂ : Oper n' R X S → (Q ⟶ Q)} (hres : PY.Lies PY' (fun a => (D a).r b) res)
    (hop : ∀ T : Oper (n + n') R X S, PY.Lies PY (fun a => T.lin (D a).π _) (op T)) (ht : ∀ T₁ T₂, PT.Lies PT (fun a => (D a).op₂ T₁ T₂) (op₁ T₁ ⊗ₘ op₂ T₂))
    (lin₁ : IsLinearMap R op₁) (lin₂ : IsLinearMap R op₂) (proj : ∀ k, Module.Projective R (P.X k) ∧ Module.Projective R (Q.X k) ∧ Module.Projective R (Y'.X k))
    {Bd : Oper (n + n') R X S → ℕ → (ℕ → Oper n R X S) → (ℕ → Oper n' R X S) → Prop}
    (hb : ∀ T len T₁ T₂, Bd T len T₁ T₂ → Htpy A (-(deg K * (n * n') : ℕ)) (D'.e b ∘ₗ D'.op b (T.push φ S)) (D'.sum φ (len, T₁, T₂) ∘ₗ D'.e b)) :
    IsStage n n' X S b res op op₁ op₂ 𝒵₁ 𝒵₂ Bd := by
  obtain ⟨Δ, hi, hp⟩ := B.diagZ b
  obtain ⟨Δ', hi', hp'⟩ := B.diagT
  obtain ⟨PS, sh⟩ := PT.shift (deg K * (n * n') : ℤ)
  have q : (deg K * (n * n') : ℤ) + -(deg K * (n * n') : ℕ) = 0 := by simp
  obtain ⟨ι, lι⟩ := PZ.exists_lies PY (fun a => (D a).i b) (fun a => ((D a).exact b).1) rfl fun a => (u a).i_z b
  obtain ⟨_, le⟩ := PZ.exists_lies PS (fun a => (D a).e b) (fun a => ((D a).isEquiv b).1) q fun a => (u a).e_z b
  obtain ⟨E, rfl⟩ := Δ.equiv Δ' le (D'.isEquiv b) q (fun a x => by rw [hi, hi', Mor.e_z, Mor.e_z]) fun a y => by
    obtain ⟨y, rfl⟩ := (B.bz b).2 y
    rw [hp, Mor.e_z, Mor.e_z, hp']
  refine ⟨lin₁, lin₂, proj, Z, ι, E.inv, ⟨E.symm, rfl⟩, Pres.exact lι hres fun a => (D a).exact b, fun T => ?_⟩
  obtain ⟨f, lf⟩ := PZ.exists_lies PZ (fun a => (D a).op b T) (fun a => (D a).isHom_op b T) rfl fun a x => by rw [Mor.op_z, push_self]
  have ls (t : BdVal n n' R X S) := Pres.Lies.sum (fun k => ht (t.2.1 k) (t.2.2 k)) (Finset.range t.1)
  have ef (a x) : (D a).e b ((D a).op b T x) = Δ'.p a ((D'.e b ∘ₗ D'.op b (T.push φ S)) (Δ.i a x)) := by
    refine (Δ'.pi a _).symm.trans (congrArg _ ?_)
    rw [hi, hi', ← Mor.e_z, ← Mor.e_z, Mor.op_z, Mor.op_z, push_self, LinearMap.comp_apply]
  have es (t : BdVal n n' R X S) (a x) : ∑ k ∈ Finset.range t.1, (D a).op₂ (t.2.1 k) (t.2.2 k) x = Δ'.p a (D'.sum φ t (Δ'.i a x)) := by
    refine (Δ'.pi a _).symm.trans (congrArg _ ?_)
    rw [Dat.sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hi', hi', Mor.tensor_operator_comm, Mor.tensor_operator_comm, push_self, push_self]
  have ei (G : D'.T →ₗ[A] D'.T) (a x) : Δ'.p a (G (Δ'.i a ((D a).e b x))) = Δ'.p a ((G ∘ₗ D'.e b) (Δ.i a x)) := by
    rw [LinearMap.comp_apply, hi, hi', Mor.e_z, Mor.e_z]
  refine ⟨f, (lf.comp lι).unique ((lι.comp (hop T)).congr fun a => (D a).i_op b T), fun len T₁ T₂ h => htpy_inv E ?_, fun 𝔉 _ h => ?_⟩
  · exact Δ.htpy Δ' (lf.comp le) (le.comp (sh _ _ (ls (len, T₁, T₂)))) (hb _ _ _ _ h) q ef fun a x => (es (len, T₁, T₂) a _).trans (ei _ a x)
  obtain ⟨g, H, ev⟩ := D'.bd h c₁ c₂
  have hg : IsHom 0 g := isHom_lim (f := fun t => D'.sum φ t) D'.isHom_sum ev
  obtain ⟨G, lg⟩ := PT.exists_lies PT (Δ'.cut Δ' g) (fun a => (Δ'.hp a).comp (hg.comp (Δ'.hi a))) rfl (Δ'.cut_δ Δ' g)
  exact ⟨G, htpy_inv E (Δ.htpy Δ' (lf.comp le) (le.comp (sh _ _ lg)) H q ef (ei g)),
    lg.lim ls fun a x => (ev (Δ'.i a x)).mono fun t h => (es t a x).trans (congrArg (Δ'.p a) h)⟩

end ArtinAllFields.EF.Sh.PatchedKunneth.Row
