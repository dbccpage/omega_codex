import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.SheetDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.CompletedUltrapower
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [PComplete p O] (Th : Theory E O)
  (S : F.Lev) {n : ℕ} (j : Fin (n + 1))

def head (k N : ℕ) : S.Tor k →ₜ* S.Tor N :=
  ⟨.mk' (fun t i => if h : i.1 < k then t ⟨i, h⟩ else 1) fun a b => funext fun i => by by_cases h : i.1 < k <;> simp [h],
    continuous_pi fun i => by
      by_cases h : i.1 < k
      · simpa [h] using continuous_apply _
      · simpa [h] using continuous_const⟩

structure IsRegularChainOffColumn (ℓ : Fin (n + 2) → Fin (n + 2) → Ideal S.Λ) : Prop where
  link : ∀ a c : Fin (n + 2), a.1 + 1 = c.1 → c ≠ j.succ → S.IsLink (ℓ a c)
  zeta : ∀ a c : Fin (n + 2), a.1 + 1 < c.1 → c ≠ j.succ → S.zeta ∉ ℓ a c

def IsMoved {A K : Type} [CommRing A] [Field K] (z : A →+* K) : Prop :=
  ∃ (K₀ : Type) (_ : Field K₀) (_ : IsAlgClosed K₀) (z₀ : A →+* K₀) (g : UltraRing K₀ →+* K), ∀ a, z a = g (algebraMap K₀ _ (z₀ a))

variable {S} in
def lowIdeal {B : Type} [CommRing B] [IsLocalRing B] (δ : Pt O (S.Tor (n + 2)) B) : Ideal B :=
  Th.sheet (δ.pull (head S (j + 1) _)) ⊔ (tors O _ ⊔ ⨆ i ≥ j.succ, S.GlobalCharacterIdeal O i).map δ

structure Spot : Type 1 where
  B : Type
  Λ : Type
  [ringB : CommRing B]
  [completeNoetherianLocalRing : IsCNL B]
  [closed : IsAlgClosed (ResidueField B)]
  [ringΛ : CommRing Λ]
  [isCompleteNoetherianLocal_lambda : IsCNL Λ]
  δ : Pt O (S.Tor (n + 2)) B
  π : B →+* Λ
  θ : S.BoundedMeasures (δ.pull (head S (j + 1) _)).centre
  eis : Eis Λ S.U₀
  f1 : F.F1
  deep : S.IsDeep
  large : S.Large
  stalk : IsStalk p δ (residue B)
  moved : IsMoved (δ.map (residue B))
  eis_le : S.eis O _ ≤ δ.centre
  sp1 : IsRegularChainOffColumn S j (S.ratios δ.centre)
  onto : Function.Surjective π
  ker : RingHom.ker π = lowIdeal Th j δ ⊔
    ⨆ i > j, (Ideal.span {S.zeta, S.zeta'}).map (δ.pull (S.glob i.castSucc / S.glob i.succ)).zp
  katz : Th.IsKatz θ
  p_eq : eis.p = p
  q_eq : eis.q = F.q
  L_eq : eis.L = π (aug B _ (θ.L (δ.pull (head S (j + 1 + 1) _))))
  L'_eq : eis.L' = π (S.int (θ.L (δ.pull (head S (j + 1 + 1) _))) F.dε)
  der_eq : ∀ (a : S.U₀) i h g, S.art h = S.toCl g →
    (p : Λ) ∣ eis.der a (π (δ.chr (S.emb i h))) + if j.succ ≤ i then (S.kummerClass a g).val * π (δ.chr (S.emb i h)) else 0
attribute [instance] Spot.ringB Spot.completeNoetherianLocalRing Spot.closed Spot.ringΛ Spot.isCompleteNoetherianLocal_lambda

namespace Spot
variable {Th S j} (σ : Spot Th S j)

def u (i : Fin (n + 2)) (a : S.H) : σ.B := σ.δ.chr (S.emb i a) - 1
def I : Ideal σ.B := (S.GlobalCharacterIdeal O j.succ).map σ.δ
def subsequentParameterIdeal : Ideal σ.B := (⨆ i > j.succ, S.GlobalCharacterIdeal O i).map σ.δ
def coll (v : S.primes) (i : Fin (n + 2)) : Ideal σ.B := ideal fun h => σ.u i (S.incl v.1 h) - σ.u j.succ (S.incl v.1 h)
def Off (k : ℕ) (𝔭 : Ideal σ.B) : Prop := ¬ (S.bdry O k).map (σ.δ.pull (head S k _)) ≤ 𝔭

structure IsReflectionTransition (v : S.primes) (i : Fin (n + 2)) (s : σ.B →+* σ.B) : Prop where
  lt : i < j.succ
  map : σ.δ.map s = σ.δ.pull (S.perm v (Equiv.swap i j.succ))
  res : ∀ b, s b - b ∈ maximalIdeal σ.B
  only : ∀ (w : S.primes) a c, a < c → S.Collides (S.ratios σ.δ.centre a c) w.1.place → w = v ∧ a = i ∧ c = j.succ
  families : ∀ I, S.IsFamily I → S.famIdeal O I ≤ σ.δ.centre → ∃ J, ∀ w, I w = J ∨ w = v ∧ I w = J.image (Equiv.swap i j.succ)
  l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S, F.prime w ≠ v → w.IsDeep F.G → ∀ g : F.G, ↑g ∈ w.D → η g = 0) → ∃ c : ZMod p, η = c • F.σ
  base : ∃ A, F.IsBase (n + 2) A

structure Crossing (v : S.primes) (i : Fin (n + 2)) (𝔶 : Ideal σ.Λ) (y : σ.Λ) : Prop where
  off : σ.Off (j + 1) (𝔶.comap σ.π)
  dL : ∃ a, σ.eis.dL a ∉ 𝔶
  mem : Ideal.span {σ.eis.L, σ.eis.L', y} ≤ (σ.coll v i).map σ.π
  le : (σ.coll v i).map σ.π ≤ 𝔶
  coord : ∃ s ∉ 𝔶, ∃ g, s * σ.eis.L' - y * g ∈ Ideal.span {(p : σ.Λ), σ.eis.L} ∧ CoordAt 𝔶 ![(p : σ.Λ), σ.eis.L, y, g] ∧
    ∃ a b, σ.eis.dL a * σ.eis.der b g - σ.eis.dL b * σ.eis.der a g ∉ 𝔶

structure Seed : Type 1 where
  X : Type
  D : Type
  [ringX : CommRing X]
  [localX : IsLocalRing X]
  [ringD : CommRing D]
  [localD : IsLocalRing D]
  φ : σ.B →+* X
  ρ : X →+* D
  ψ : σ.Λ →+* D
  sheet : Th.IsSheet σ.δ φ
  chain : S.IsChain (S.ratios (σ.δ.map φ).centre)
  onto : Function.Surjective ρ
  ker : RingHom.ker ρ = (σ.I ⊔ σ.subsequentParameterIdeal).map φ
  comm : ∀ b, ρ (φ b) = ψ (σ.π b)
attribute [instance] Seed.ringX Seed.localX Seed.ringD Seed.localD

namespace Seed
variable {σ} (e : σ.Seed)

def 𝔪 : Ideal e.X := (Ideal.span {(p : e.D)}).comap e.ρ
def 𝔢 : Ideal σ.Λ := (Ideal.span {(p : e.D)}).comap e.ψ
abbrev Adm : Subring e.X := Th.Adm (σ.δ.map e.φ) .univ

def GoodMoves : Prop := ∀ 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 →
  (∀ f ∈ e.Adm, RegAt e.φ e.𝔪 (𝔤.comap σ.π) f) ∧ ∀ a, σ.eis.dL a ∉ 𝔤 → ∀ b, σ.π b ∈ σ.eis.J →
    ∀ (r : ℕ) (ι : Fin r ≃ Set.Ioi j) (c : Fin r → S.H), (∀ i, c i ∈ S.U ∧ ∀ l < (ι i).1.succ,
      S.zeta ∈ S.ratios σ.δ.centre l (ι i).1.succ → S.zetaDifferential (S.kummerClass (c i)) ∉ S.ratios σ.δ.centre l (ι i).1.succ) →
    InAt e.φ e.𝔪 (𝔤.comap σ.π) (Ideal.span {(p : σ.B), σ.u j.succ a} ⊔ ideal fun i => σ.u (ι i).1.succ (c i)) (e.φ b)

def ThickMoves : Prop := ∀ (R : Type) [CommRing R] [IsCNL R] (f : σ.B →+* R), f.Flat →
  (maximalIdeal R).comap f = (maximalIdeal e.X).comap e.φ → ∀ 𝔑, 𝔑 = Th.T (σ.δ.map f) ⊔ (RingHom.ker σ.π * σ.I).map f →
  (∀ r, (∀ b ∈ σ.I, r * f b ∈ 𝔑) ↔ r ∈ (σ.eis.plus.comap σ.π).map f) ∧
  (∀ a ∈ S.U₀, ∀ b ∈ S.U₀, letI μ := σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))
    f (σ.u j.succ a * S.der μ (S.kummerClass b) - σ.u j.succ b * S.der μ (S.kummerClass a)) ∈ 𝔑 ⊔ (Ideal.span {(p : σ.B)} * σ.I).map f) ∧
  ∀ 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 → ∀ a, σ.eis.dL a ∉ 𝔤 → ∀ b ∈ σ.I, ∀ k : ℕ, ∃ s ∉ 𝔤.comap σ.π, ∃ r,
    f (s * b - r * σ.u j.succ a) ∈ 𝔑 ⊔ (Ideal.span {(p : σ.B) ^ k} * σ.I).map f

def DeepMoves : Prop := ∀ v i s, σ.IsReflectionTransition v i s → v.1.place.IsDeep F.G → ∀ 𝔶 y, σ.Crossing v i 𝔶 y → e.𝔢 ≤ 𝔶 →
  ∀ a : S.U₀, S.proj v a = 1 → (j ≠ Fin.last n → S.zetaDifferential (S.kummerClass a) ∉ S.ratios σ.δ.centre (Fin.last n).castSucc (Fin.last _)) →
  (j = Fin.last n → ∃ c ∉ 𝔶, ∃ c' ∉ 𝔶, c * σ.eis.dL a - c' * y ∈ Ideal.span {(p : σ.Λ), σ.eis.L}) →
  ∀ (m : ℕ) f₀, e.φ (σ.u (Fin.last _) a) ^ m * f₀ ∈ e.Adm → letI inv := (s.eqLocus (.id _)).subtype
    RegAt (e.φ.comp inv) e.𝔪 (𝔶.comap (σ.π.comp inv)) f₀

open Classical in
def CurveMoves : Prop := ∀ v s, σ.IsReflectionTransition v j.castSucc s → v.1.place ∈ pPlaces p →
  ∀ μ L, μ = σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _)) → L = aug σ.B _ μ + (if v.1.place ∈ E.P then 0 else F.q * S.int μ F.dε) →
  ∀ (h : ℕ) (y : Fin h → σ.Λ) r, ideal y = (σ.coll v j.castSucc).map σ.π → IsCoord (Sum.elim y ![(p : σ.Λ), r]) →
  ∀ 𝔳, 𝔳 = ideal y ⊔ Ideal.span {r} → σ.π L ∈ 𝔳 → (∀ x ∈ 𝔳, σ.eis.q * x ∈ ideal y ⊔ Ideal.span {σ.π L}) →
  ∀ 𝔤, σ.eis.Good 𝔤 → e.𝔢 ⊔ 𝔳 ≤ 𝔤 → σ.Off (j + 1) (𝔤.comap σ.π) →
    ∃ 𝔠 : Ideal σ.B, 𝔠.IsPrime ∧ (σ.subsequentParameterIdeal.map e.φ).comap e.φ ≤ 𝔠 ∧ ¬ σ.I ≤ 𝔠 ∧ 𝔠 ≤ 𝔳.comap σ.π ∧
      lowIdeal Th j σ.δ ⊔ Ideal.span {L} ≤ 𝔠.comap s

def TangentMoves : Prop := ∀ v s, σ.IsReflectionTransition v j.castSucc s → v.1.place ∈ pPlaces p → ∀ 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 →
  (∀ (m : ℕ) b, e.φ b ∈ e.𝔪 ^ m → MemAt (𝔤.comap σ.π) (RingHom.ker e.φ ⊔ 𝔤.comap σ.π ^ m) b) →
  (∃ T : σ.B, ∀ b, ∃ P : Polynomial σ.B, P.map s = P ∧ e.φ b = e.φ (P.eval T)) →
  ∀ (h : ℕ) (y : Fin h → σ.B), v.1.place.locDeg F.G < h → ideal y ⊔ (tors O _).map σ.δ = σ.coll v j.castSucc ⊔ (tors O _).map σ.δ →
  ∀ 𝔓 : Ideal σ.B, 𝔓.IsPrime → RingHom.ker e.φ ⊔ ideal y ≤ 𝔓 → 𝔓 ≤ 𝔤.comap σ.π → (p : σ.B) ∉ 𝔓 → σ.Off (n + 2) 𝔓 →
  CoordAt (𝔓.map (Ideal.Quotient.mk (RingHom.ker e.φ))) (Ideal.Quotient.mk (RingHom.ker e.φ) ∘ y) →
  (∀ b ∈ 𝔓, MemAt 𝔓 (RingHom.ker e.φ ⊔ ideal y) b) → ∀ f, e.φ f ∈ e.Adm → Kills e.φ s 𝔓 f

end Seed
end Spot

structure _root_.ArtinAllFields.Theory.Moves : Prop where
  good : ∀ {F : Fld E} {S : F.Lev} {n} {j : Fin (n + 1)} {σ : Spot Th S j} (e : σ.Seed), e.GoodMoves
  thick : ∀ {F : Fld E} {S : F.Lev} {n} {σ : Spot Th S (Fin.last n)} (e : σ.Seed), e.ThickMoves
  deep : ∀ {F : Fld E} {S : F.Lev} {n} {j : Fin (n + 1)} {σ : Spot Th S j} (e : σ.Seed), e.DeepMoves
  curve : ∀ {F : Fld E} {S : F.Lev} {n} {j : Fin (n + 1)} {σ : Spot Th S j} (e : σ.Seed), e.CurveMoves
  tangent : ∀ {F : Fld E} {S : F.Lev} {n} {j : Fin (n + 1)} {σ : Spot Th S j} (e : σ.Seed), e.TangentMoves

end ArtinAllFields.EisensteinContinuation₃
