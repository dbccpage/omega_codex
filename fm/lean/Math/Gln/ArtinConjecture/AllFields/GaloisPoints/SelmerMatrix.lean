import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Arrows
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Transpose
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Kummer
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.Versality
import Gln.ArtinConjecture.AllFields.GaloisPoints.Representability.LocalRingPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A ι m m' : Type} [CommRing A]
  [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype m']
open Matrix

set_option linter.unusedSectionVars false
variable [IsCNL A] [PComplete p A]

section
variable {R : Type} [CommRing R] [Algebra A R] {ρ : MatRep F.G ι R} {b c : F.G → ι → R} {s s' : F.Prime → ι → R} {e e' : F.G → R}
  (hρ : ρ.IsRep A S.set) (hb : IsArrow A S ρ b s false) (hc : IsArrow A S ρ.dual c s' true)
include hρ hb hc

theorem IsArrow.exists_corner (hF : F.F1) (hS : S.L1) : ∃ e, IsCorner A S b c e :=
  (Mx.corner_in hF hS hρ.p_mem hb hc ⊤ (by simp) (by simp)).imp fun _ => And.left

variable (he : IsCorner A S b c e)
include he
theorem triple_mul (a a') : triple S b c s s' e (a * a') = triple S b c s s' e a + triple S b c s s' e a' := by
  obtain ⟨T, h, -⟩ := Mx.triple_hom hρ hb hc he
  simp [h]
theorem triple_loc {v} (hv : v ∈ S.primes) {g} (hg : g ∈ Dec v) : triple S b c s s' e (S.loc v.place g) = thetaAt b c s s' e v g :=
  let ⟨_, h, l⟩ := Mx.triple_hom hρ hb hc he; (h _).trans (l v hv g hg)
theorem triple_congr (x y : ι → R) {s₁ s₁'} (h₁ : ∀ v ∈ S.primes, if up v then s₁' v = s' v + y else s₁ v = s v + x)
    (he' : IsCorner A S (fun g => b g + (ρ g *ᵥ x - x)) (fun g => c g + (ρ.dual g *ᵥ y - y)) e') {a} (ha : a ∈ S.U) :
    triple S (fun g => b g + (ρ g *ᵥ x - x)) (fun g => c g + (ρ.dual g *ᵥ y - y)) s₁ s₁' e' a = triple S b c s s' e a :=
  Mx.congr hρ hb hc he x y h₁ he' ha
theorem triple_pull {F' : Fld E} {S' : F'.Lev} (γ : 𝔾 p) (hγ : ∀ x ∈ F'.G, γ * x * γ⁻¹ ∈ F.G) (π : F'.G →* F.G)
    (hπ : ∀ x, (π x : 𝔾 p) = γ * x * γ⁻¹) (hS : ∀ w, w ∈ S' ↔ γ • w ∈ S) (hE : γ ∈ E.E) (h : F'.Prime → F.G)
    (hh : ∀ v, (h v : 𝔾 p) • (F.prime (γ • v.place)).place = γ • v.place) :
    let s₁ v := ρ (h v) *ᵥ s (F.prime (γ • v.place)) - b (h v)
    let s₁' v := ρ.dual (h v) *ᵥ s' (F.prime (γ • v.place)) - c (h v)
    IsArrow A S' (ρ.comp π) (b ∘ π) s₁ false ∧ IsArrow A S' (MatRep.dual (ρ.comp π)) (c ∘ π) s₁' true ∧ IsCorner A S' (b ∘ π) (c ∘ π) (e ∘ π) ∧
      ∀ a, triple S' (b ∘ π) (c ∘ π) s₁ s₁' (e ∘ π) a = triple S b c s s' e (S'.levelConjugationHom S γ hγ a) :=
  Mx.pull hρ hb hc he γ hγ π hπ hS hE h hh
end

variable {ρ : MatRep F.G ι A} (hρ : ρ.IsRep A S.set) {B : Matrix m m A}
include hρ

theorem exists_selmerMatrix : ∃ (m : ℕ) (B : Matrix (Fin m) (Fin m) A) (u : _), Presents (ρ.H1 A S.set (S.set \ E.P)) B u ∧
    ρ.selmerDetIdeal A S.set (S.set \ E.P) = .span {B.det} :=
  let ⟨m, B, u, _, h, _⟩ := hρ.exists_square (.xi F.le S.isLevel); ⟨m, B, u, h, h.symbolIdeal_eq⟩
theorem exists_arrowsBy {u} (h : Presents (ρ.H1 A S.set (S.set \ E.P)) B u) : ∃ u s, ArrowsBy S ρ false B u s :=
  Mx.arrowsBy hρ h (fun w => by simp [← Mx.up_prime (F := F)]) (E.nonempty_Pbar.mono (IsBalanced.xi F.le S.isLevel).lower)
theorem exists_arrowsBy_dual {ρ₁ : MatRep F.G ι A} (h₁ : ∀ g, ρ₁ g = padicIntHom p A (F.ε g) • ρ g) {u}
    (h : Presents (ρ₁.H1 A S.set (S.set \ E.P)) B u) : ∃ u s, ArrowsBy S ρ.dual true Bᵀ u s := by
  obtain rfl : ρ₁ = ρ.dual.tate A := MonoidHom.ext fun g => by
    rw [h₁, MatRep.tate_apply, epsChar_eq hρ.p_mem (padicIntHom p A), MatRep.dual_apply, inv_inv]; rfl
  obtain ⟨_, D, _, _, a, b⟩ := (hρ.dual.tate S.isLevel.2).exists_square (.xi F.le S.isLevel)
  obtain ⟨u, h⟩ := Mx.presents_transpose h a b
  rw [MatRep.tate_tate] at h
  exact Mx.arrowsBy hρ.dual h (fun w => by simp [Mx.up_prime]) (E.P_nonempty.mono fun w h => ⟨S.isLevel.2 (E.P_subset h), fun n => n.2 h⟩)

variable {u : F.G → Matrix ι m A} {s : F.Prime → Matrix ι m A}

theorem exists_tripleMatrix (hF : F.F1) (hS : S.L1) (h : ArrowsBy S ρ false B u s) {B' : Matrix m' m' A} {u' s'}
    (h' : ArrowsBy S ρ.dual true B' u' s') : ∃ P : S.H → Matrix m' m A,
    ∀ (R : Type) [CommRing R] [Algebra A R] (x : m → R) (y : m' → R) e, mvec B x = 0 → mvec B' y = 0 →
      IsCorner A S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) e → ∀ a ∈ S.U,
      triple S (fun g => mvec (u g) x) (fun g => mvec (u' g) y) (fun v => mvec (s v) x) (fun v => mvec (s' v) y) e a = y ⬝ᵥ mvec (P a) x :=
  Mx.tripleMatrix hρ hF hS h h'

variable [PerfectField (ResidueField A)] {k : Type} [Field k] [CharP k p] [Algebra A k]

omit hρ [PComplete p A] in
variable (p) in
include p in
theorem Mx.bdd (d : Derivation ℤ A k) : Mx.Bdd d :=
  have := FFinite.of_completeNoetherianLocal p A
  (Univ.der_fg (p := p) (by simp) d).imp fun _ h => ⟨h.1, h.2.1⟩

theorem lifts_iff_triple (hF : F.F1) (hS : S.L1) (h : ArrowsBy S ρ false B u s) {σ : Type} [Fintype σ] (r : σ → k) (a : σ → S.H)
    (ha : ∀ i, a i ∈ S.U) {d} (hd : d ∈ Der (algebraMap A k) ∅)
    (hξ : ∀ g, (ρ g).map d = (∑ i, r i * (S.kummerClass (a i) g).val) • ρ.base k g) {x : m → k} (hx : mvec B x = 0) :
    (∃ x', B.map d *ᵥ x = mvec B x') ↔ ∀ c s' e, IsArrow A S (ρ.base k).dual c s' true → IsCorner A S (fun g => mvec (u g) x) c e →
      ∑ i, r i * triple S (fun g => mvec (u g) x) c (fun v => mvec (s v) x) s' e (a i) = 0 :=
  Mx.lifts_triple (BaseChange₃.hypU_of_full ⟨E.P_nonempty.imp fun w h => ⟨h, hF w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, hF w h.1⟩, hS⟩)
    r a ha hρ h (Mx.bdd p (Univ.toDer hd)) hξ hx (Field.toIsField k)

theorem IsVersal.matrix {Z} (hv : IsVersal A S (ρ.base k) Z) {u} (h : Presents (ρ.H1 A S.set (S.set \ E.P)) B u) {U : Type}
    (der : U → Derivation ℤ A A) (ξ : U → F.G → k) (hξ : ∀ a g, ((ρ g).map (der a)).map (algebraMap A k) = ξ a g • ρ.base k g)
    (sp : ∀ x ∈ S.homs k, (∀ g ∈ Z, x g = 0) → x ∈ Submodule.span k (Set.range ξ)) (dσ : Derivation ℤ A A) {B' : Matrix m m A}
    (hσ : ∀ g i l, (p : A) ∣ dσ (ρ g i l) - sigma F A g * ρ g i l) (hB : ∀ i l, (p : A) ∣ dσ (B i l) - B' i l) :
    EisensteinContinuation₃.Versal (algebraMap A k) der B B' := fun C C' a b c d o =>
  Prod.mk_eq_zero.1 (Mx.versal (Mx.bdd p) hv h (fun a => Mx.push k (der a)) ξ (fun a g => congrFun₂ (hξ a g)) sp dσ hσ hB (C := (C, C'))
    ⟨a, b, (add_comm ..).trans c, (add_comm ..).trans d⟩ o)

end ArtinAllFields.Gal
