import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.EndDefs
noncomputable section
open scoped Classical TensorProduct
open Matrix Topology
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx
export ArtinAllFields.EF.Op (levi blk)
variable {p n n' : ℕ} [Fact p.Prime] {K R W W₁ W₂ M B : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂] [AddCommGroup M] [CommRing B] (X : Side p K) (S : Set (Pl K)) (b : Bool)

variable (n n' B) in
abbrev LeviGroup : Type := GL (Fin n) B × GL (Fin n') B

def mat : (Fin n × Fin n' → B) ≃ₗ[B] Matrix (Fin n) (Fin n') B := (LinearEquiv.curry B B _ _).trans (ofLinearEquiv B)
@[simp] theorem mat_apply (w : Fin n × Fin n' → B) (i j) : mat w i j = w (i, j) := rfl

def radMat (w : Fin n × Fin n' → B) : Matrix (Fin (n + n')) (Fin (n + n')) B := blk (if b then fromBlocks 1 (mat w) 0 1 else fromBlocks 1 0 (mat w)ᵀ 1)
theorem radMat_mul (w w' : Fin n × Fin n' → B) : radMat b w * radMat b w' = radMat b (w + w') := by
  cases b <;> simp [radMat, ← map_mul, fromBlocks_multiply, add_comm]
@[simp] theorem radMat_zero : radMat b (0 : Fin n × Fin n' → B) = 1 := by simp [radMat]

def rad (w : Fin n × Fin n' → B) : GL (Fin (n + n')) B := ⟨radMat b w, radMat b (-w), by simp [radMat_mul], by simp [radMat_mul]⟩

def split (g : GL (Fin (n + n')) B) : (Fin n × Fin n' → B) × LeviGroup n n' B := Classical.epsilon fun x => g = rad b x.1 * levi x.2

variable (n n') in
def endType : Finset ℕ := if b then .range n else .Ico n (n + n')

variable (n n' K) in
def endSub : CoordSubspace K (n + n') := .pi {i | i.1 ∉ endType n n' b} fun _ => ⊥

def projectionDatum : CoordSubspace K (n + n') →o CoordSubspace K n × CoordSubspace K n' :=
  ⟨fun F => (F.map (LinearMap.funLeft K K (Fin.castAdd n')), F.map (LinearMap.funLeft K K (Fin.natAdd n))), fun _ _ h => ⟨Submodule.map_mono h, Submodule.map_mono h⟩⟩

def faceVertexRetraction (v : SubspaceFlagVertex K (n + n')) : SubspaceFlagVertex K (n + n') :=
  ⟨v.g, if endSub n n' K b ∈ v.fl then v.fl else {endSub n n' K b}, by split_ifs; exacts [v.chain, .singleton]⟩

def leviVertex (v : SubspaceFlagVertex K (n + n')) : SubspaceFlagVertex K n × SubspaceFlagVertex K n' :=
  ((faceVertexRetraction b v).map (fun g => (split b (toPar (endSub n n' K b) g)).2.1) (OrderHom.fst.comp projectionDatum),
    (faceVertexRetraction b v).map (fun g => (split b (toPar (endSub n n' K b) g)).2.2) (OrderHom.snd.comp projectionDatum))

variable (R) in
def cellWt : LeviGroup n n' (Af K) →* R := (Units.coeHom R).comp <|
  (eps p (if b then X.P ∪ Sᶜ else X.P) R).comp (X.cls.comp (.snd _ _) ^ n / X.cls.comp (.fst _ _) ^ n')

def pm : LeviGroup n n' (Af K) →* LeviGroup n n' (Af K) := (part S).prodMap (part S)

def pair (π₁ : Submodule R (GA K n → W)) (π₂ : Submodule R (GA K n' → W)) : Submodule R (LeviGroup n n' (Af K) → W) where
  carrier := {h | (∀ y, (fun x => h (x, y)) ∈ π₁) ∧ ∀ x, (fun y => h (x, y)) ∈ π₂}
  zero_mem' := ⟨fun _ => π₁.zero_mem, fun _ => π₂.zero_mem⟩
  add_mem' f g := ⟨fun y => π₁.add_mem (f.1 y) (g.1 y), fun x => π₂.add_mem (f.2 x) (g.2 x)⟩
  smul_mem' r _ f := ⟨fun y => π₁.smul_mem r (f.1 y), fun x => π₂.smul_mem r (f.2 x)⟩

variable (π : Submodule R (GA K (n + n') → W)) (σ : Submodule R (LeviGroup n n' (Af K) → W)) (μ : W₁ →ₗ[R] W₂ →ₗ[R] W)
  (π₁ : Submodule R (GA K n → W₁)) (π₂ : Submodule R (GA K n' → W₂))

def ind : Submodule R (GA K (n + n') → W) where
  carrier := {f | ∀ a, (∀ w, f (a * part S (rad true w)) = f a) ∧ (fun m => cellWt R X S false m • f (a * part S (levi m))) ∈ σ}
  zero_mem' _ := ⟨by simp, by simp only [Pi.zero_apply, smul_zero]; exact σ.zero_mem⟩
  add_mem' f g a := ⟨by simp [(f a).1, (g a).1], by simp only [Pi.add_apply, smul_add]; exact σ.add_mem (f a).2 (g a).2⟩
  smul_mem' r _ f a := ⟨by simp [(f a).1], by simp only [Pi.smul_apply, ← smul_comm r]; exact σ.smul_mem r (f a).2⟩

variable (p) in
def lcoef : Submodule R (LeviGroup n n' (Af K) → W) where
  carrier := {f | (∀ x, (fun a => f (x * pm S a)) ∈ σ) ∧ (∀ u ∈ (cong p K n).prod (cong p K n'), ∀ a, f (a * pm Sᶜ u) = f a) ∧
    (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) ∧ ∃ C, IsCompact C ∧ ∀ a, pm Sᶜ a ∉ C → f a = 0}
  zero_mem' := ⟨fun _ => σ.zero_mem, by simp, by simp, ∅, by simp⟩
  add_mem' := fun ⟨a, b, c, C, k, e⟩ ⟨a', b', c', C', k', e'⟩ => ⟨fun x => σ.add_mem (a x) (a' x), fun u h _ => by simp [b u h, b' u h],
    (c.and c').mono fun _ h _ => by simp [h.1, h.2], _, k.union k', by simp +contextual [e, e']⟩
  smul_mem' := fun r _ ⟨a, b, c, C, k, e⟩ => ⟨fun x => σ.smul_mem r (a x), fun u h _ => by simp [b u h],
    c.mono fun _ h _ => by simp [h], _, k, by simp +contextual [e]⟩

structure IsStep : Prop where
  lev : IsLev p S
  nil : IsNilpotent (p : R)
  pos : n ≠ 0
  pos' : n' ≠ 0
  eq : coef S (cong p K _) π = coef S (cong p K _) (ind X S σ)

def box {Y Y' : Type} : (Y → W₁) →ₗ[R] (Y' → W₂) →ₗ[R] Y × Y' → W := .mk₂ R (fun f g a => μ (f a.1) (g a.2))
  (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp) (by intros; ext; simp)
@[simp] theorem box_apply {Y Y' : Type} (f : Y → W₁) (g : Y' → W₂) (a) : box μ f g a = μ (f a.1) (g a.2) := rfl

variable (p) in
def IsProd : Prop := ∃ e : coef S (cong p K n) π₁ ⊗[R] coef S (cong p K n') π₂ ≃ₗ[R] lcoef p S σ, ∀ f g, (e (f ⊗ₜ g)).1 = box μ f.1 g.1

variable (n n') in
def types (E : Set Bool) : Types := ⟨.range (endType n n'), endType n n' '' E⟩

abbrev high (E : Set Bool) : OrdinaryCoefficientSystem (n + n') K R W := X.sys (coef S (cong p K _) π) (X.allow S (types n n' E))

abbrev ends (E : Set Bool) : OrdinaryCoefficientSystem (n + n') K R W := X.rel (coef S (cong p K _) π) (X.allow S (types n n' ∅)) (X.allow S (types n n' E))

abbrev low : OrdinaryCoefficientSystem n K R W₁ := X.sys (coef S (cong p K n) π₁) ∅

abbrev endPart : OrdinaryCoefficientSystem (n + n') K R W := X.rel (coef S (cong p K _) π) (X.allow S (types n n' {!b})) (X.allow S (types n n' .univ))

def endIn (Ψ : OrdinaryCoefficientSystem (n + n') K R W) : (ends X S π {b}).Ch →ₗ[R] Ψ.Ch :=
  Classical.epsilon fun F => ∀ x, F ((endPart X S b π).map _ id id x) = (endPart X S b π).map Ψ id id x

def parCoef : Submodule R (GA K (n + n') → W) := coef S (cong p K _) π ⊓ vanish R W {a | X.Allows (X.allow S (types n n' ∅)) (endSub n n' K b) a}

def parSys : Sys R (Ch.par (endSub n n' K b)) (SubspaceFlagVertex K (n + n')) (GA K (n + n') → W) :=
  { (high X S π {b}).res Subtype.val with sub := fun s => if Shares s (endSub n n' K b) then parCoef X S b π else ⊥ }

def Inner (s : List (SubspaceFlagVertex K n)) : Prop := ∀ F, Shares s F → F = ⊥ ∨ F = ⊤

def leviSys : Sys R (LeviGroup n n' K) (SubspaceFlagVertex K n × SubspaceFlagVertex K n') (LeviGroup n n' (Af K) → W) where
  act γ := Prod.map (γ.1 • ·) (γ.2 • ·)
  ρ γ h a := h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)
  sub r := lcoef p S σ ⊔ vanish R W {_a | Inner (r.map Prod.fst) ∧ Inner (r.map Prod.snd)}
  null r := vanish R W {_a | Inner (r.map Prod.fst) ∧ Inner (r.map Prod.snd)}

def IsAlexanderWhitney (F : (leviSys X S σ).Ch →ₗ[R] (low X S π₁).Ch ⊗[R] (low X S π₂).Ch) : Prop :=
  ∀ r, ∀ f ∈ coef S (cong p K n) π₁, ∀ g ∈ coef S (cong p K n') π₂, F (Sys.of _ r (box μ f g)) =
    ∑ k ∈ Finset.range r.length, Sys.of _ ((r.take (k + 1)).map Prod.fst) f ⊗ₜ Sys.of _ ((r.drop k).map Prod.snd) g

def leviAlexanderWhitney := Classical.epsilon (IsAlexanderWhitney X S σ μ π₁ π₂)

def cell (w : Fin n × Fin n' → Af K) (a : LeviGroup n n' (Af K)) : GA K (n + n') := X.nat (rad b w) * levi a

variable (n n' R) in
def cellSite : Kron.Site (GeneralLinearOver K (n + n')) (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) R where
  allowed _ := True
  dom := .univ
  supp _ := .univ
  sym := Set.range fun γ : Ch.par (endSub n n' K b) =>
    ((γ.1 * ·), fun w => toSupportedOnPlaces _ (split b (rat γ.1 * rad b w.1)).1, cellWt R X S b ((split b γ.1).2.map X.emb X.emb))

variable (tr : List (GeneralLinearOver K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R)

structure IsParTrace (T : List (GA K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → ℤ_[p]) : Prop where
  dist : ∀ s, Kron.IsDist .univ (T s)
  len : ∀ s U, s.length ≠ deg K * (n * n') + 1 → T s U = 0
  closed : ∀ s U, Kron.IsTest .univ U → cob (T · U) s = 0
  cont : ∀ U, Kron.IsTest .univ U →
    Continuous fun v : Fin (deg K * (n * n') + 1) → (Fin n × Fin n' → Af K) × GA K n × GA K n' => T (.ofFn fun i => X.nat (rad b (v i).1 * levi (v i).2)) U
  atWild : ∀ s, (∀ a ∈ s, ∃ w m, a = X.nat (rad b w * levi m)) → T s = T (s.map (part (wild p K)))
  sym : ∀ s, (∀ a ∈ s, ∃ w m, a = X.nat (rad b w * levi m)) → ∀ w (m : GA K n × GA K n') U, Kron.IsTest .univ U →
    T s U = eps p (X.cellPlaces S b) ℤ_[p] (if b then (m.2.det ^ n / m.1.det ^ n')⁻¹ else m.2.det ^ n / m.1.det ^ n')⁻¹ *
      T (s.map (X.nat (rad b w * levi m) * ·)) ((fun z => toSupportedOnPlaces _ (split b (rad b w * levi m * rad b z.1)).1) '' U)

def cellFr (g : GeneralLinearOver K (n + n')) : GA K (n + n') := X.emb (toPar (endSub n n' K b) g * (toPar (endSub n n' K b) 1)⁻¹)

structure IsCellTrace : Prop where
  cocycle : (cellSite n n' R X S b).IsCocycle (deg K * (n * n')) tr
  tame : ∀ s U w, Kron.IsTest .univ U → idem (wild p K) • w = 0 → tr s ((w + ·) '' U) = tr s U
  unit : ∃ (t : Fin (deg K * (n * n')) → Fin n × Fin n' → K) (U : _), Kron.IsTest .univ U ∧ (∀ i, (toSupportedOnPlaces _ (algebraMap K _ ∘ t i) + ·) '' U = U) ∧
    Kron.kuhn (tr · U) (fun T => rad b (∑ i ∈ T, t i)) = 1
  smooth : ∃ T, IsParTrace X S b T ∧ ∀ s U, tr s U = algebraMap ℤ_[p] R (T (s.map (cellFr X b)) U)

variable (n n' R) in
def cellTr (s : List (GeneralLinearOver K (n + n'))) (U : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))) : R :=
  algebraMap ℤ_[p] R (Classical.epsilon (IsCellTrace X S b) s U)

def endCap (s : List (SubspaceFlagVertex K (n + n'))) (f : GA K (n + n') → W) (a : LeviGroup n n' (Af K)) : W :=
  cellWt R X S b a • integ (tr (s.map Vx.g)) fun w => f (cell X b w.1 a)

def endCo (η : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n') → (LeviGroup n n' (Af K) → W) → M) (s : List (SubspaceFlagVertex K (n + n'))) (f : GA K (n + n') → W) : M :=
  if h : ∃ γ : GeneralLinearOver K (n + n'), Shares (s.map (γ • ·)) (endSub n n' K b) then
    cup (deg K * (n * n')) (fun t => η (t.map (leviVertex b))) (endCap X S b tr) (s.map (h.choose • ·)) fun a => f ((X.emb h.choose)⁻¹ * a)
  else 0

def toLevi (E : Set Bool) : (ends X S π E).Ch →ₗ[R] (leviSys X S σ).Ch := Sys.desc _ (endCo X S b (cellTr n n' R X S b) (Sys.of _))

def endMap (E : Set Bool) := leviAlexanderWhitney X S σ μ π₁ π₂ ∘ₗ toLevi X S b π σ E

variable (p) in
def fstChar (δ : Fin (n + n') → (Af K)ˣ →* Rˣ) (i : Fin n) : (Af K)ˣ →* Rˣ := eps p .univ R ^ n' * δ (i.castAdd n')

end ArtinAllFields.EF.Sh.Face
