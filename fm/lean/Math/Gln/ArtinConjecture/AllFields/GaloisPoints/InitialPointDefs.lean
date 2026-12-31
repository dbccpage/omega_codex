import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (n : ℕ) (b : Frame F) (S : F.Lev)

abbrev Y0 : Type := Y n b S ⧸ I0 n b S
instance : IsCNL (Y0 n b S) :=
  have : Nontrivial (Y0 n b S) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top I0_le_max)
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
theorem Y0.p_eq : (p : Y0 n b S) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 p_mem_I0
theorem Y0.t_eq : Ideal.Quotient.mk (I0 n b S) ∘ (upt n b S).t = 0 :=
  funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr ⟨j, rfl⟩))
instance : PComplete p (Y n b S) := .of_mem (maximalIdeal _) (isLocPt_universalPoint n b S).p_mem
instance : PComplete p (Y0 n b S) := .of_mem (maximalIdeal _) (by rw [Y0.p_eq]; exact zero_mem _)

variable {n} in
theorem triangularAlgebraMul_zero_diag {R : Type} [CommRing R] (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ h => by rw [cst_zero, if_neg (by omega)]; simp) (by simp)]; simp

def Y0.chars (i : Fin (n + 1)) : F.G →* (Y0 n b S)ˣ := MonoidHom.toHomUnits
  { toFun g := ((upt n b S).x g).y.map (Ideal.Quotient.mk _) i i
    map_one' := by simp [(isLocPt_universalPoint n b S).one]
    map_mul' g h := by rw [(isLocPt_universalPoint n b S).mul, groupMul_y_eq_algebraMul, map_orderMul, Y0.t_eq, triangularAlgebraMul_zero_diag] }
theorem Y0.coe_chars (i g) : (Y0.chars n b S i g).1 = Ideal.Quotient.mk _ ((upt n b S).χ i g) := rfl
def Y0.torus : Pt ℤ_[p] (S.Tor (n + 1)) (Y0 n b S) := .ofChr (padicIntHom p _) (S.sum (Y0.chars n b S))

variable {n b S} (z : Point (Y n b S))
def Point.specialFibrePrime : Ideal (Y0 n b S) := z.ker.map (Ideal.Quotient.mk _)
def Point.characterRatioPrimes : Fin (n + 1) → Fin (n + 1) → Ideal S.Λ := S.characterRatioIdeals (Y0.chars n b S) z.specialFibrePrime
def Point.Contributes (I : S.primes → Finset (Fin (n + 1))) : Prop :=
  S.IsFamily I ∧ S.famIdeal ℤ_[p] I ≤ z.specialFibrePrime.comap (Y0.torus n b S)

def GPt.Apart {k : Type} [Field k] (P : GPt F n k) (v : F.Prime) : Prop := ∀ I I' : Finset (Fin (n + 1)), I.card = I'.card →
  (∀ g ∈ Dec v, F.ε g = 1 → ∏ i ∈ I, P.δ v i g = ∏ i ∈ I', P.δ v i g) → I = I'

structure Point.IsSeed : Prop where
  le : I0 n b S ≤ z.ker
  seed : S.IsSeed z.characterRatioPrimes
  chain : S.IsChain z.characterRatioPrimes
  apart : ∀ v ∈ S.primes, z.pt.Apart v
  regular : ∀ I, z.Contributes I → ∀ u v, I u = I v

variable (n b S) in
structure Seeded : Prop extends Clean n b S where
  seed : ∀ z : Point (Y n b S), z.ker = I0 n b S → z.IsSeed

structure Point.Mild (V : Finset F.Prime) (i k : Fin (n + 1)) : Prop where
  le : I0 n b S ≤ z.ker
  lt : i < k
  spans : z.pt.Spans
  card : V.card ≤ 1
  collides : ∀ v ∈ V, v ∈ S.primes ∧ z.pt.OnlyRel v i k
  apart : ∀ v ∈ S.primes, v ∉ V → z.pt.Apart v
  indep : ∀ v, Wild v → v ∉ V → z.pt.Indep v
  corank : ∀ a c, a < c → (a, c) ≠ (i, k) → z.corank a c = if a.1 + 1 = c.1 then 1 else 0
  corank_le : z.corank i k ≤ if i.1 + 1 = k.1 then 2 else 1

structure Point.Special (V : Finset F.Prime) (i k : Fin (n + 1)) : Prop extends z.Mild V i k where
  link : ∀ a c : Fin (n + 1), a.1 + 1 = c.1 → (a, c) ≠ (i, k) → S.IsLink (z.characterRatioPrimes a c)
  zeta : ∀ a c : Fin (n + 1), a.1 + 1 < c.1 → (a, c) ≠ (i, k) → S.zeta ∉ z.characterRatioPrimes a c
  families : ∀ I, z.Contributes I → ∃ J, ∀ v, I v = J ∨ v.1 ∈ V ∧ I v = J.image (Equiv.swap i k)
  l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S.primes \ V, Deep w → ∀ g ∈ Dec w, η g = 0) → ∃ c : ZMod p, η = c • F.σ
  free : IsFree V z
  unit : ∀ j, ∃ a ∈ S.U₀, (∀ v : S.primes, v.1 ∈ V → S.proj v a = 1) ∧ z.pt.tripleAt S j a ≠ 0

def Point.IsApartAtNewDeepPrimes (T : F.Lev) : Prop := ∀ w ∈ T.primes \ S.primes, Deep w ∧ z.pt.Apart w

end ArtinAllFields.Gal
