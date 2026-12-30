import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}

variable (K 𝒦 𝒱) in
abbrev Kern : Type := Ker K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d)

variable (X)

def atP (v : P) : GL (Fin N) (𝒦 v) →* FiniteAdelicGeneralLinear₂ K N := (MonoidHom.mk' (finitePlaceInclusion₂ (X.pl v)) fun _ _ => by
  rw [finitePlaceInclusion₂, MonoidHom.map_mul]; exact MonoidHom.map_mul _ _ _).comp (GeneralLinearGroup.map (X.iso v).symm.toRingHom)

def shift (g : FiniteAdelicGeneralLinear₂ K N) (η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) := fun s a => η s (a * g) ᵥ* X.rep 𝒱 g⁻¹

def kernelTranslate : Bool → FiniteAdelicGeneralLinear₂ K N → Kern K 𝒦 𝒱 → Kern K 𝒦 𝒱
  | true, g, k => fun τ a a' => k τ (a * g) a' * X.rep 𝒱 g⁻¹
  | false, g, k => fun τ a a' => X.rep 𝒱 g⁻¹ * k τ a (a' * g⁻¹)

def kernelLineProj {v : P} (Λ : Line (𝒦 v) N) (k : Kern K 𝒦 𝒱) : Kern K 𝒦 𝒱 :=
  Λ.mean fun g => kernelTranslate X true (atP X v g) (Λ.mean fun g => kernelTranslate X false (atP X v g) k)

variable (ϰ S) in
structure IsZeta (k : Kern K 𝒦 𝒱) : Prop where
  deg : ∀ τ, τ.length ≠ top K N → k τ = 0
  rel : ∀ τ, ¬ Spans (τ.map Prod.snd) → k τ = 0
  left : ∀ γ τ a a', k (τ.map (γ * ·)) (iK K N (Prod.fst γ) * a) (iK K N (Prod.snd γ) * a') = k τ a a'
  closed : cob k = 0
  right : ∀ s (u : U), part (tame p K) u.1 = u.1 → kernelTranslate X s u.1 k = (ϰ u : ℂ_[p]) • k
  sph : ∀ w ∈ tame p K \ S, ∀ (y : GL (Fin N) (w.adicCompletion K)) τ a a',
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N), k τ (a * finitePlaceInclusion₂ w h.out) a' =
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((y⁻¹ : GL _ _) : _ ⧸ RamanujanSelberg.KO w N), k τ a (a' * finitePlaceInclusion₂ w h.out)

variable (𝒱 hU ϰ S) in
structure Fits (Λ : ∀ v, Line (𝒦 v) N) : Prop where
  finite : S.Finite
  std : (X.level 𝒱 hU ϰ).IsStd p S ϰ
  mem : ∀ a : FiniteAdelicGeneralLinear₂ K N, part (tame p K)ᶜ a ∈ U ↔ ∀ v, a.map (X.π v) ∈ (Λ v).J
  neb : ∀ v (g : (Λ v).J), ∃ u : U, u.1 = atP X v g ∧ ϰ u = (Λ v).ϰ g

variable (hU ϰ) in
abbrev ClassOf (π : Z.Form) (η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) : Prop :=
  IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K π w).map 𝔰.Q.ι) η

variable (𝒱) in
def HasSph (π : Z.Form) {v : P} (Λ : Line (𝒦 v) N) (ω : GL (Fin N) (𝒦 v) → ℂ_[p]) : Prop :=
  ∀ (U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : IsNeat U) (hU' : IsNeat U') (ϰ : U →* ℂ_[p]ˣ) (ϰ' : U' →* ℂ_[p]ˣ), IsLocallyConstant ϰ →
    IsLocallyConstant ϰ' → ∀ η : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d), ClassOf X hU ϰ π η → ∀ s x, Rel s ω x →
    let e (θ : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) := Λ.mean fun g => shift X (atP X v g) θ
    let T (θ : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)) := comb x fun g => shift X (atP X v g) θ
    let θ := cond s (e (T η)) (T (e η))
    (X.level 𝒱 hU' ϰ').IsCo θ → Exact (X.level 𝒱 hU' ϰ').IsCo θ

variable {X}

variable (p S) in
structure IsFun (f : (FiniteAdeles₈ K)ˣ → ℂ_[p]) : Prop where
  global : ∀ y (x : Kˣ), f (y * x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = f y
  ray : IsRay S f
  unr : ∀ y u : (FiniteAdeles₈ K)ˣ, (∀ w, ‖u.val w‖ = 1) → f (y * part (tame p K \ S) u) = f y

variable (ϰ) in
def kerOf (Z : Zeta F N 𝔰.𝔭 X) (A : Op.Aux p K) (f : (FiniteAdeles₈ K)ˣ → ℂ_[p]) (t : ∀ v, EndValuedBanachSpace (F v) 𝒱) : Kern K 𝒦 𝒱 :=
  Z.ker A.cut A.S f (A.fn ϰ) (Op.tprod (𝒱 := 𝒱) fun v α => .of fun x y => t v x y α)

end ArtinSoluble.L.Multivectors
