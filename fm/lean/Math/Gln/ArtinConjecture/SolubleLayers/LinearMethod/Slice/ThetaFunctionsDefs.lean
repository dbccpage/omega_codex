import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Hypotheses
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open KuriharaNumbers
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O σ : Type} [CommRing O] [Fintype σ]

variable (D) in
@[ext] structure Fld where
  U : LimitField p
  reached : G.Reached D.toR U

theorem Fld.le_K (L : Fld D) : L.U ≤ D.K := by
  obtain ⟨U, h⟩ := L
  induction h with
  | K => exact le_rfl
  | Kω => exact (⊤ : D.Layer).le_K
  | step _ g _ _ ih => exact fun _ h => ih (g.1 h)

instance (L : Fld D) : D.B.Over L.U.toSubgroup := D.isOver (L.le_K.trans D.K_le_kF)
instance : D.B.Over D.Kω.toSubgroup := inferInstanceAs (D.B.Over (⊤ : D.Layer).U.toSubgroup)

abbrev Fld.K : Fld D := ⟨D.K, .K⟩
abbrev Fld.Kω : Fld D := ⟨D.Kω, .Kω⟩

structure Dual (L L' : LimitField p) (η : σ → 𝔾 p → O) : Prop where
  le : L' ≤ L
  degree : ∃ k, Fintype.card σ = p ^ k
  card : Fintype.card σ = L'.toSubgroup.relIndex L
  mul : ∀ s, ∀ g ∈ L, ∀ h ∈ L, η s (g * h) = η s g * η s h
  triv : ∀ s, ∀ g ∈ L', η s g = 1
  inj : ∀ s s', (∀ g ∈ L, η s g = η s' g) → s = s'

variable (X) in
structure Meas where
  Θ : Bool → Bool → ∀ (L : Fld D) (T : KuriharaLevel L.U), Rg D.B X.Λ T
  H : Fld D → Place p → Polynomial X.Λ

namespace Meas
variable (M : Meas X)

def sys (t b : Bool) (L : Fld D) : Sys D.B L.U X.Λ := ⟨M.Θ t b L, fun w => D.eulerPoly b (D.someFrob L.U L.le_K w) (M.H L w)⟩

structure Laws : Prop where
  H_K : M.H .K = X.H
  H_coeff_zero : ∀ w ∉ D.pR, (X.H w).coeff 0 = 1
  H_natDegree : ∀ w ∉ D.pR, (X.H w).natDegree ≤ p
  H_smul : ∀ w ∉ D.pR, ∀ g ∈ D.K, X.H (g • w) = X.H w
  H_c : ∀ w ∉ D.pR, (X.H w).reflect p = .C ((X.H w).coeff p) * X.H (D.c • w)
  H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev
  roots : ∀ L, ∀ w ∉ D.pR, ∀ (B : Type) [Field B] (j : X.Λ →+* B) (α : ZMod p → B), Function.Injective j →
    (X.H w).map j = ∏ i, (1 - .C (α i) * .X) → (M.H L w).map j = ∏ i, (1 - .C (α i ^ (w.resDeg L.U / w.resDeg D.K)) * .X)
  normRel : ∀ t b L, (b = true → L = .K) → (M.sys t b L).NormRel D.pR
  conj : ∀ t (L : Fld D), ∀ g ∈ D.K, ∀ (hg : ∀ x ∈ L.U.toSubgroup, g * x * g⁻¹ ∈ L.U.toSubgroup) (T : KuriharaLevel L.U)
    (hT : ∀ w, g • w ∈ T.S → w ∈ T.S), IsLevel D.K T.S → D.R ⊆ T.S →
    Associated (M.Θ t false L T) (Edge.map (Fam.isHom_conj D.B g hg hT) (.id X.Λ) (M.Θ t false L T))
  artin : ∀ t (L L' : Fld D) (O : Type) [CommRing O] [IsDomain O] (x : BoundaryTwist D.B L.U X.Λ O) (σ : Type) [Fintype σ] (η : σ → 𝔾 p → O)
    (h : Dual L.U L'.U η), Function.Injective x.coef → IsLevel D.K x.T.S → D.R ⊆ x.T.S → UnramOutside D.K L'.U x.T.S →
    Associated (∏ s, (M.sys t false L).val (x.mul (η s))) ((M.sys t false L').val (x.res h.le))
  artinω : ∀ t (T : KuriharaLevel D.K), D.R ⊆ T.S →
    Associated (M.Θ t false .K T * M.Θ t true .K T) (KuriharaNumbers.norm T (Fld.le_K .Kω) (M.Θ t false .Kω _))
  fe : ∀ t (L : Fld D) (hL : ∀ g ∈ L.U.toSubgroup, D.c * g * D.c⁻¹ ∈ L.U.toSubgroup) (T : KuriharaLevel L.U) (hT : ∀ w, D.c • w ∈ T.S → w ∈ T.S),
    G.DeepLevel D.toR D.K T.S → Associated (M.Θ t false L T) (Edge.map (Fam.isHom_conj_inv D.B D.c hL hT) (.id X.Λ) (M.Θ t false L T))

def Sign : Prop := ∀ t b (T : KuriharaLevel D.K) (q : D.Probe), G.DeepLevel D.toR D.K T.S → q.w ∈ T.S →
  (∀ w ∈ T.S, G.Inert D.toR D.K w → w ∈ q.w.prime D.K) → ∀ [IsFiniteZpModule p (D.T T.S)] (E : Edge p (D.T T.S))
    (h : (Fam.edge D.B D.K T.S).IsHom E (D.classGroupToMinusQuotient T.S)), Edge.map h (.id X.Λ) (M.Θ t b .K T) = 0

end Meas
end ArtinSoluble.L.SliceTheory
