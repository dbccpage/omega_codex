import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
noncomputable section
open scoped Classical TensorProduct
open Matrix
namespace ArtinAllFields.Cx
open Ch
variable {p n : ℕ} [Fact p.Prime] {K R W M B : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [CommRing B] (X : Side p K) (S : Set (Pl K)) (b : Bool)

def blocks : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) B ≃ₐ[B] Matrix (Fin (n + 1)) (Fin (n + 1)) B := reindexAlgEquiv B B finSumFinEquiv

def levi : GL (Fin n) B × GL (Fin 1) B →* GL (Fin (n + 1)) B := MonoidHom.toHomUnits
  ⟨⟨fun a => blocks (fromBlocks a.1.val 0 0 a.2.val), by simp⟩, fun _ _ => by simp [← map_mul, fromBlocks_multiply]⟩

def radMat (w : Fin n → B) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  blocks (if b then fromBlocks 1 (replicateCol _ w) 0 1 else fromBlocks 1 0 (replicateRow _ w) 1)

theorem radMat_mul (w w' : Fin n → B) : radMat b w * radMat b w' = radMat b (w + w') := by
  cases b <;> simp [radMat, ← map_mul, fromBlocks_multiply, add_comm]

@[simp] theorem radMat_zero : radMat b (0 : Fin n → B) = 1 := by simp [radMat]

def rad (w : Fin n → B) : GL (Fin (n + 1)) B := ⟨radMat b w, radMat b (-w), by simp [radMat_mul], by simp [radMat_mul]⟩

def split (g : GL (Fin (n + 1)) B) : (Fin n → B) × GL (Fin n) B × GL (Fin 1) B := Classical.epsilon fun x => g = rad b x.1 * levi x.2

variable (n K) in
def endSub : CoordSubspace K (n + 1) := .pi {i | i.1 ∉ endType n b} fun _ => ⊥

def toPar (F : CoordSubspace K n) (g : GeneralLinearOver K n) : GeneralLinearOver K n := g * ((g⁻¹ : GeneralLinearOver K n) : GeneralLinearOver K n ⧸ par F).out

def leviVertex₂ (v : SubspaceFlagVertex K (n + 1)) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 :=
  let m := (split b (toPar (endSub n K b) v.g)).2
  (v.map (fun _ => m.1) (if endSub n K b ∈ v.fl then ⟨Submodule.map (LinearMap.funLeft K K Fin.castSucc), fun _ _ => Submodule.map_mono⟩ else ⊥),
    .plain m.2)

def Side.ind (π : Submodule R (GA K n → W)) (χ : (Af K)ˣ →* Rˣ) : Submodule R (GA K (n + 1) → W) where
  carrier := {f | ∀ a, (∀ w, f (a * part S (rad true w)) = f a) ∧
    (∀ h, f (a * part S (levi (1, h))) = ((χ * eps p X.P R ^ n)⁻¹ (part S (X.cls h)) : R) • f a) ∧
    (fun g => (eps p X.P R (X.cls g)⁻¹ : R) • f (a * part S (levi (g, 1)))) ∈ π}
  zero_mem' _ := ⟨by simp, by simp, by simp only [Pi.zero_apply, smul_zero]; exact π.zero_mem⟩
  add_mem' f g a := ⟨by simp [(f a).1, (g a).1], by simp [(f a).2.1, (g a).2.1],
    by simp only [Pi.add_apply, smul_add]; exact π.add_mem (f a).2.2 (g a).2.2⟩
  smul_mem' r _ f a := ⟨by simp [(f a).1], fun _ => by simp only [Pi.smul_apply, (f a).2.1, smul_comm r],
    by simp only [Pi.smul_apply, ← smul_comm r]; exact π.smul_mem r (f a).2.2⟩

variable (π : Submodule R (GA K n → W)) (χ : (Af K)ˣ →* Rˣ) (𝓘 : Types)

structure Side.IsStep : Prop extends IsChar p S fun _ : Fin 1 => χ where
  pos : n ≠ 0
  proper : IsProper n 𝓘
  cut : (∃ δ, π = X.principalSeriesAt W S δ) ∨ 𝓘.all = ∅

abbrev Side.low : OrdinaryCoefficientSystem n K R W := X.sys (coef S (cong p K n) π) (X.allow S 𝓘)

abbrev Side.one : OrdinaryCoefficientSystem 1 K R R := X.ord S (fun _ => χ) .univ R

abbrev Side.high (E : Set Bool) : OrdinaryCoefficientSystem (n + 1) K R W := X.sys (coef S (cong p K _) (X.ind S π χ)) (X.allow S (step n 𝓘 E))

abbrev Side.ends (E : Set Bool) : OrdinaryCoefficientSystem (n + 1) K R W :=
  X.rel (coef S (cong p K _) (X.ind S π χ)) (X.allow S (step n 𝓘 ∅)) (X.allow S (step n 𝓘 E))

def Side.parSys : Sys R (par (endSub n K b)) (SubspaceFlagVertex K (n + 1)) (GA K (n + 1) → W) :=
  { (X.high S π χ 𝓘 {b}).res Subtype.val with
    sub := fun s => if Shares s (endSub n K b) then
      coef S (cong p K _) (X.ind S π χ) ⊓ vanish R W {a | X.Allows (X.allow S (step n 𝓘 ∅)) (endSub n K b) a} else ⊥ }

def Side.leviSys : Sys R (GeneralLinearOver K n × GeneralLinearOver K 1) (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (GA K n × GA K 1 → W) where
  act γ := Prod.map (γ.1 • ·) (γ.2 • ·)
  ρ γ h a := h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)
  sub r := .span R {h | ∃ f ∈ coef S (cong p K n) π, ∃ g ∈ X.ps R S fun _ : Fin 1 => χ, h = fun a => g a.2 • f a.1} ⊔
    vanish R W {a | a.1 ∈ X.alive (X.allow S 𝓘) (r.map Prod.fst)}
  null r := vanish R W {a | a.1 ∈ X.alive (X.allow S 𝓘) (r.map Prod.fst)}

def Side.IsAlexanderWhitney₂ (F : (X.leviSys S π χ 𝓘).Ch →ₗ[R] (X.low S π 𝓘).Ch ⊗[R] (X.one S χ).Ch) : Prop :=
  ∀ r, ∀ f ∈ coef S (cong p K n) π, ∀ g ∈ X.ps R S fun _ : Fin 1 => χ, F (Sys.of _ r fun a => g a.2 • f a.1) =
    ∑ k ∈ Finset.range r.length, Sys.of _ ((r.take (k + 1)).map Prod.fst) f ⊗ₜ Sys.of _ ((r.drop k).map Prod.snd) g

def Side.leviAlexanderWhitney₂ := Classical.epsilon (X.IsAlexanderWhitney₂ S π χ 𝓘)

def Side.cellPlaces : Set (Pl K) := if b then X.P ∪ Sᶜ else X.Pᶜ

def Side.cell (w : Fin n → Af K) (a : GA K n × GA K 1) : GA K (n + 1) := X.nat (rad b w) * levi a

variable (R) in
def Side.cellWt (a : GA K n × GA K 1) : R := eps p (if b then X.P ∪ Sᶜ else X.P) R (X.cls a.2 ^ n / X.cls a.1)

def supportedOnPlaces (J : Type) (T : Set (Pl K)) : Submodule (Af K) (J → Af K) := LinearMap.range (idem T • LinearMap.id : (J → Af K) →ₗ[Af K] _)

def toSupportedOnPlaces {J : Type} (T : Set (Pl K)) : (J → Af K) →ₗ[Af K] supportedOnPlaces J T := LinearMap.rangeRestrict _

variable (n R) in
def Side.cellSite : Kron.Site (GeneralLinearOver K (n + 1)) (supportedOnPlaces (Fin n) (X.cellPlaces S b)) R where
  allowed _ := True
  dom := .univ
  supp _ := .univ
  sym := Set.range fun γ : par (endSub n K b) =>
    ((γ.1 * ·), fun w => toSupportedOnPlaces _ (split b (rat γ.1 * rad b w.1)).1, X.cellWt R S b ((split b γ.1).2.map X.emb X.emb))

variable (tr : List (GeneralLinearOver K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R)

structure Side.IsParTrace (T : List (GA K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → ℤ_[p]) : Prop where
  dist : ∀ s, Kron.IsDist .univ (T s)
  len : ∀ s U, s.length ≠ deg K * n + 1 → T s U = 0
  closed : ∀ s U, Kron.IsTest .univ U → cob (T · U) s = 0
  cont : ∀ U, Kron.IsTest .univ U →
    Continuous fun v : Fin (deg K * n + 1) → (Fin n → Af K) × GA K n × GA K 1 => T (.ofFn fun i => X.nat (rad b (v i).1 * levi (v i).2)) U
  atWild : ∀ s, (∀ a ∈ s, ∃ w m, a = X.nat (rad b w * levi m)) → T s = T (s.map (part (wild p K)))
  sym : ∀ s, (∀ a ∈ s, ∃ w m, a = X.nat (rad b w * levi m)) → ∀ w (m : GA K n × GA K 1) U, Kron.IsTest .univ U →
    T s U = eps p (X.cellPlaces S b) ℤ_[p] (if b then (m.2.det ^ n / m.1.det)⁻¹ else m.2.det ^ n / m.1.det)⁻¹ *
      T (s.map (X.nat (rad b w * levi m) * ·)) ((fun z => toSupportedOnPlaces _ (split b (rad b w * levi m * rad b z.1)).1) '' U)

def Side.cellFr (g : GeneralLinearOver K (n + 1)) : GA K (n + 1) := X.emb (toPar (endSub n K b) g * (toPar (endSub n K b) 1)⁻¹)

structure Side.IsCellTrace : Prop where
  cocycle : (X.cellSite n R S b).IsCocycle (deg K * n) tr
  tame : ∀ s U w, Kron.IsTest .univ U → idem (wild p K) • w = 0 → tr s ((w + ·) '' U) = tr s U
  unit : ∃ (t : Fin (deg K * n) → Fin n → K) (U : _), Kron.IsTest .univ U ∧ (∀ i, (toSupportedOnPlaces _ (algebraMap K _ ∘ t i) + ·) '' U = U) ∧
    Kron.kuhn (tr · U) (fun T => rad b (∑ i ∈ T, t i)) = 1
  smooth : ∃ T, X.IsParTrace S b T ∧ ∀ s U, tr s U = algebraMap ℤ_[p] R (T (s.map (X.cellFr b)) U)

variable (n R) in
def Side.cellTr (s : List (GeneralLinearOver K (n + 1))) (U : Set (supportedOnPlaces (Fin n) (X.cellPlaces S b))) : R :=
  algebraMap ℤ_[p] R (Classical.epsilon (X.IsCellTrace S b) s U)

def Side.endCap (s : List (SubspaceFlagVertex K (n + 1))) (f : GA K (n + 1) → W) (a : GA K n × GA K 1) : W :=
  X.cellWt R S b a • integ (tr (s.map Vx.g)) fun w => f (X.cell b w.1 a)

def Side.endCo (η : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (GA K n × GA K 1 → W) → M) (s : List (SubspaceFlagVertex K (n + 1))) (f : GA K (n + 1) → W) : M :=
  if h : ∃ γ : GeneralLinearOver K (n + 1), Shares (s.map (γ • ·)) (endSub n K b) then
    cup (deg K * n) (fun t => η (t.map (leviVertex₂ b))) (X.endCap S b tr) (s.map (h.choose • ·)) fun a => f ((X.emb h.choose)⁻¹ * a)
  else 0

def Side.toLevi (E : Set Bool) : (X.ends S π χ 𝓘 E).Ch →ₗ[R] (X.leviSys S π χ 𝓘).Ch :=
  Sys.desc _ (X.endCo S b (X.cellTr n R S b) (Sys.of _))

def Side.endMap (E : Set Bool) := X.leviAlexanderWhitney₂ S π χ 𝓘 ∘ₗ X.toLevi S b π χ 𝓘 E

def change {Γ I Y R' W' : Type} [CommRing R'] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'} (w : W →ₛₗ[φ] W') (Ψ : Sys R Γ I (Y → W))
    (Ψ' : Sys R' Γ I (Y → W')) : Ψ.Ch →ₛₗ[φ] Ψ'.Ch := Classical.epsilon fun F => ∀ s, ∀ f ∈ Ψ.sub s, F (Ψ.of s f) = Ψ'.of s (w ∘ f)

end ArtinAllFields.Cx
