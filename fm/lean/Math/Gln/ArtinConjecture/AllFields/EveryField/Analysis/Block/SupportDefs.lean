import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.EigenvarietyDefs
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory Sh
variable {p : ℕ} [Fact p.Prime]

def LocalMonoidModule.rows' {N : ℕ} {R : Type} [CommRing R] {L : PField p} [FiniteDimensional ℚ_[p] L] (𝒲 : Emb p L → Weight N) (k : ℤ) (j : NormalClosureIntegers L →+* R) : LocalMonoidModule N R L :=
  ⟨(∀ σ, (𝒲 σ).d) → R, fun x => j (normUnitPart (x.val.det ^ k)) •
    Matrix.vecMulLinear (.of fun u v : ∀ σ, (𝒲 σ).d => j (∏ σ, (𝒲 σ).ρ (x.val.map (integralEmbedding σ)) (u σ) (v σ)))⟩

structure Block (D : Setting p) (𝔫 : Sh.Num D.K) extends Places p 𝔫.K where
  idx : ι ≃ EveryFieldAutomorphy.InV D
  pl_eq : ∀ u m, 𝔫.pl (idx u).1.1 m = pl u
  s_eq : ∀ u, s u = Gal.up (idx u).1.1
  root : ∀ u (x : 𝔫.fld), x.1 = D.B.root → (π u (algebraMap 𝔫.K _ x) : PadicAlgCl p) = D.B.j D.B.root
  eqCompletion : ∀ u, ∃ v : D.B.PrimesAboveP D.K.K, D.K.prime (D.B.place v.emb) = (idx u).1.1 ∧ 𝒦 u = v.K ∧
    ∀ x : 𝔫.fld, (π u (algebraMap 𝔫.K _ x) : PadicAlgCl p) = D.B.j (ArtinSoluble.toAbsoluteGalois p v.emb x.1)
  𝒱 : Weight D.N
  wt : 𝒱.wt = D.h

namespace Block
variable {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {R : Type} [CommRing R]

def k (u : V.ι) : ℤ := cond (V.s u) V.𝒱.shift V.𝒱.low

abbrev critTest (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) (e : ℕ) (x : V.ι → Fin D.N → R) := V.test (V.crit V.𝒱 V.k j w) e fun u i => x u (i - 1)

abbrev alg' (𝒱' : Weight D.N) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (u) : LocalMonoidModule D.N R (V.𝒦 u) := .rows' (fun σ => if ArtinSoluble.L.side σ = V.s u then V.𝒱 else 𝒱') (V.k u) (j u)

def blk : Sh.Blk D.N D.N 𝔫.K := ⟨V.set, 0, by simp⟩

variable (S : D.K.Lev) (δ : EveryFieldAutomorphy.Chars D (PadicAlgCl p)) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) (η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p)

structure Lift where
  E : PField p
  B : EveryFieldAutomorphy.Dom E
  [alg : Algebra ℤ_[p] B]
  b : B.Pt
  f : OO B →+* PadicAlgCl p
  f_eq : ∀ a, f (Pat.ultraLimitHom B fun _ => a) = b.f a
  j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* B
  j_eq : ∀ u a, b.f (j u a) = a
  y : Datum D.N B S
  small : y.Small
  δ_eq : ∀ (v : EveryFieldAutomorphy.PrimeOutsideSet D) (g : Gal.Dec v.1.1) i, b.f (y.δ i (S.loc v.1.1.place g.1)) = δ v g i
  tame : ∀ (v : Tame S) (v' : RankInduction₂.TamePrime D.K), v'.1 = v.1.1 → ∀ i, b.f (y.η v i) = η v' i ∧
    b.f (y.s v i) = (-1) ^ (i.1 + 1) * (ρ (Gal.frob v'.1)).charpolyRev.coeff (i + 1)

attribute [instance] Lift.alg

variable {V S δ ρ η} in
def Lift.HeckePolynomialsOccur (L : V.Lift S δ ρ η) (π : ∀ (R : Type) [CommRing R], (L.B →+* R) → RepCochainComplex R (ArtinAllFields.Cx.GA 𝔫.K D.N)) : Prop :=
  let x := L.f.comp (Sh.lim L.B)
  let T := (𝔫.sharp L.y.st).obj ((𝔫.blkWild L.y.st V.blk).obj fun i => π (TruncatedStageRing L.B i.1) (algebraMap _ _))
  ∃ (n : ℤ) (h : ((𝔫.cx S x ⊥).obj T).homology n), h ≠ 0 ∧ ∀ v ∉ S.primes, ∀ i,
    (HomologicalComplex.homologyMap ((𝔫.op x ⊥ (𝔫.hecke D.N S _ v i)).app T) n).hom h = (ρ (Gal.frob v)).charpolyRev.coeff i • h

def Φ : EveryFieldAutomorphy.Sup₁ D := fun w z δ ρ η => ∃ (L : V.Lift S δ ρ η) (w' : L.B) (e c : ℕ) (x : V.ι → Fin D.N → L.B), L.b.f w' = w ∧
  (∀ u i, x u i ∣ p ^ c ∧ L.b.f (x u i) * z (V.idx u) i = p ^ e * V.q u ^ (V.𝒱.hw i + i.rev)) ∧
  L.HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (L.j u)) (r w') e fun u i => r (x u i)

def Ψ (𝒱' : Weight D.N) : EveryFieldAutomorphy.Sup₂ D := fun δ ρ η => ∃ L : V.Lift S δ ρ η, L.HeckePolynomialsOccur fun _ _ r => Sh.one.obj (V.ind (V.alg' 𝒱' fun u => r.comp (L.j u)))

end Block
end ArtinAllFields.EF.An
