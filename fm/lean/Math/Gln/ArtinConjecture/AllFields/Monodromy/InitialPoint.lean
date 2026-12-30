import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Defs
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {N : ℕ} {O R : Type} [CommRing O] [CommRing R]

abbrev Λ : Type := Iwasawa ℤ_[p] S.LevelClassGroup
def zeta : S.Λ := C.xi ℤ_[p] E F.G S.set
def int (μ : Iwasawa R S.LevelClassGroup) (f : F.G → ℤ_[p]) : R := measureIntegral μ (f ∘ S.out)
def der (μ : Iwasawa R S.LevelClassGroup) (η : F.G → ZMod p) : R := S.int μ fun g => (η g).val
def zetaMul (f : F.G → ℤ_[p]) : S.Λ := S.int ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor S.zeta) f
abbrev zeta' : S.Λ := S.zetaMul F.dε
abbrev zetaDifferential (η : F.G → ZMod p) : S.Λ := S.zetaMul fun g => (η g).val

def L2 : Prop := S.zeta ∉ Ideal.span {(p : S.Λ)} ⊔ tors ℤ_[p] S.LevelClassGroup ⊔ augIdeal ℤ_[p] Set.univ ^ (S.primes.card - 1)

structure Full : Prop where
  witness : ∃ w ∈ E.P, F.IsWitness w
  witnessBar : ∃ w ∈ E.ConjugatePlaces, F.IsWitness w
  l1 : S.L1

structure Large : Prop extends S.Full where
  l2 : S.L2

def Collides (𝔭 : Ideal S.Λ) (w : Place p) : Prop := ∀ g : F.G, ↑g ∈ w.D → of ℤ_[p] (S.toCl g) - 1 ∈ 𝔭

structure IsZero (𝔭 : Ideal S.Λ) : Prop where
  prime : 𝔭.IsPrime
  p_mem : (p : S.Λ) ∈ 𝔭
  free : ∀ w ∈ S, ¬ S.Collides 𝔭 w
  zeta_mem : S.zeta ∈ 𝔭

structure IsLink (𝔭 : Ideal S.Λ) : Prop extends S.IsZero 𝔭 where
  zeta'_mem : S.zeta' ∈ 𝔭
  smooth : ∀ (a b c : S.Λ) (g : F.G),
    (∀ η ∈ S.homs ℤ_[p], a * S.zetaMul η + b * S.zetaMul (F.dε * η) + c * algebraMap ℤ_[p] S.Λ (η g) ∈ 𝔭) → a ∈ 𝔭 ∧ b ∈ 𝔭

def IsSeed (ℓ : Fin N → Fin N → Ideal S.Λ) : Prop :=
  ∀ j : Fin N, 0 < j.1 → ∃ i < j, S.IsLink (ℓ i j) ∧ ∀ k < j, S.zeta ∈ ℓ k j → k = i
def IsChain (ℓ : Fin N → Fin N → Ideal S.Λ) : Prop := ∀ i j : Fin N, i.1 + 1 = j.1 → S.zeta ∈ ℓ i j
def IsStrict (ℓ : Fin N → Fin N → Ideal S.Λ) : Prop := ∀ i j, j < i → S.zeta ∉ ℓ i j
def IsTransverse (ℓ : Fin N → Fin N → Ideal S.Λ) (ψ : F.G → ZMod p) : Prop :=
  ∀ i j, i < j → S.zeta ∈ ℓ i j → S.zetaDifferential ψ ∉ ℓ i j

def ev [PComplete p R] (ℓ : F.G →* Rˣ) : Pt ℤ_[p] S.LevelClassGroup R := Pt.ofChr (padicIntHom p R) (S.desc ℓ)
abbrev spot [PComplete p R] (ℓ : F.G →* Rˣ) (𝔭 : Ideal R) : Ideal S.Λ := 𝔭.comap (S.ev ℓ)
abbrev characterRatioIdeals [PComplete p R] (χ : Fin N → F.G →* Rˣ) (𝔭 : Ideal R) (i j : Fin N) : Ideal S.Λ := S.spot (χ i / χ j) 𝔭

def sec : S.LevelClassGroup →ₜ* S.H := Classical.epsilon fun s : S.LevelClassGroup →ₜ* S.H => ∀ c, S.art (s c) = c
def emb (i : Fin N) : S.H →ₜ* S.Tor N :=
  ⟨MonoidHom.mulSingle (fun _ : Fin N => S.H) i, continuous_mulSingle (A := fun _ : Fin N => S.H) i⟩
def glob (i : Fin N) : S.LevelClassGroup →ₜ* S.Tor N := (S.emb i).comp S.sec
def trunc (N : ℕ) : S.Tor N →ₜ* S.Tor (N + 1) :=
  ⟨.mk' (fun t => Fin.snoc t 1) fun a b => funext fun i => by induction i using Fin.lastCases <;> simp,
    continuous_id.finSnoc (A := fun _ => S.H) continuous_const⟩

variable (O) in
abbrev 𝔸 (N : ℕ) : Type := Iwasawa O (S.Tor N)
variable (O) in
def GlobalCharacterIdeal (i : Fin N) : Ideal (S.𝔸 O N) := augIdeal O (S.emb i '' S.U)
variable (O) in
def eis (N : ℕ) : Ideal (S.𝔸 O N) := Ideal.span {(p : S.𝔸 O N)} ⊔ ⨆ i, S.GlobalCharacterIdeal O i
variable (O) in
def famIdeal (I : S.primes → Finset (Fin N)) : Ideal (S.𝔸 O N) := augIdeal O (S.torusElementOfFamily I '' S.U)
variable (O) in
def bdry (N : ℕ) : Ideal (S.𝔸 O N) := ∏ I : Finset (Fin N) with I ≠ ∅ ∧ I ≠ .univ, S.famIdeal O fun _ => I
def IsRegularPt (𝔰 : Ideal (S.𝔸 O N)) : Prop := ∀ I, S.IsFamily I → S.famIdeal O I ≤ 𝔰 → ∀ u v, I u = I v

variable [PComplete p O]
abbrev ratios (𝔰 : Ideal (S.𝔸 O N)) (i j : Fin N) : Ideal S.Λ :=
  𝔰.comap ((Pt.univ O (S.Tor N)).pull (S.glob i / S.glob j)).zp

structure IsSeedPt (𝔰 : Ideal (S.𝔸 O N)) : Prop where
  prime : 𝔰.IsPrime
  eis_le : S.eis O N ≤ 𝔰
  seed : S.IsSeed (S.ratios 𝔰)

structure Near [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  complete : IsAdicComplete ((S.eis O N).map x) R
  seed : S.IsSeedPt x.centre

def Unr (S₀ : F.Lev) (x : Pt O (S.Tor N) R) : Prop := ∀ w ∉ S₀, ∀ g ∈ w.I, ∀ i, x.chr (S.emb i (S.loc w g)) = 1
abbrev toTor {F' : Fld E} (S' : F'.Lev) (N : ℕ) (h : F ≤ F') : S.Tor N →ₜ* S'.Tor N := torMap N (S.mapH S' h)
abbrev lower {S T : F.Lev} (h : S ≤ T) : T.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le_rfl h
def mulTw {S T : F.Lev} (h : S ≤ T) (i : Fin N) : T.LevelClassGroup →ₜ* S.Tor N × T.LevelClassGroup := ((S.glob i).comp (lower h)).prod (.id _)
def divTw (T : F.Lev) (N : ℕ) : S.Tor N × T.LevelClassGroup →ₜ* T.Tor (N + 1) × T.LevelClassGroup :=
  (((T.trunc N).comp (S.toTor T N le_rfl)).coprod (T.glob (Fin.last N))⁻¹).prod (.snd _ _)

end ArtinAllFields.Fld.Lev
