import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.KuriharaVanishing
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ}

namespace Zeta
variable (Z 𝒯) (s : Seq Y)

def cst : Lim C := Lim.mk fun t => Z.const L (𝒯.twist (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1)) (Z.n t) / Z.scale L t

def Φ (f : 𝒯.Λ →+* Val p C) (B W : Finset (Marked p)) (b : Marked p → 𝒯.Λ) : Lim C :=
  ∑ q ∈ W, f (b q) * (Z.cst 𝒯 * (Z.flat 𝒯 s 1).raw 𝒯.S (insert q B)) ^ 2

theorem cst_eq : Z.cst 𝒯 = BoundaryPointRing.cst Z 𝒯 1 := by simp only [cst, BoundaryPointRing.cst, mul_one]

theorem Φ_eq (f b) : Z.Φ 𝒯 s f B W b = BoundaryPointRing.Φ Z 𝒯 𝒯.S W (insert · B) b s f := by rw [Φ, BoundaryPointRing.Φ, cst_eq]

end Zeta

theorem Imports.val_bound (I : Imports Z) (x : Y.Pt) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) (hη : L.IsReal η) {T} (hT : IsLevel L.K T)
    (s : 𝒯.S ∪ L.ram η ⊆ T) : ∃ M : ℝ, ∀ F : L.G → Qp p, L.OnTame T F → ∀ r, (∀ g, ‖F g‖ ≤ r) →
      ‖Z.val L τ x (𝒯.twist ξ * η) T F‖ ≤ M * r := BoundaryPointRing.val_bound I x hξ hη hT s

namespace Imports
variable (I : Imports Z) (h𝒯 : 𝒯.Full)
include I h𝒯

theorem cst_mul_mem (hJ : Y.Probes L J) (s) : Z.cst 𝒯 * (Z.flat 𝒯 s 1).raw 𝒯.S J ∈ Val p C := by
  rw [Z.cst_eq]; exact BoundaryPointRing.cst_mul_flat_raw_mem_valuationSubring I h𝒯 hJ s

theorem exists_generic (hJ : Y.Probes L J) {s : Seq Y} (hs : s.Monomial) : ∃ s' : Seq Y, s'.Generic ∧
    (Val p C).valuation ((Z.flat 𝒯 s 1).raw 𝒯.S J) ≤ (Val p C).valuation ((Z.flat 𝒯 s' 1).raw 𝒯.S J) := BoundaryPointRing.exists_generic_valuation_raw_le I h𝒯 hJ hs

theorem coeff_le (h : 𝒯.IsTorusEnlargement 𝒯') (hJ : Y.Probes L J) {s : Seq Y} (hs : s.Monomial) (hη : L.IsCyc η) {x} (hx : IsDual L.K 𝒯'.S J x)
    {i : Fin 𝒯'.k} (hi : 𝒯.k ≤ i) {c : ℕ → Lim C}
    (hc : ∀ n, c n = (Z.flat 𝒯 s η).m (lev L.K 𝒯'.S J) ((∏ q ∈ J, up (x q)) * up fun g => Ring.choose (𝒯'.l i g) n))
    {n : ℕ} (h0 : ∀ j < n, c j = 0) : (Val p C).valuation (c n) ≤ (Val p C).valuation ((Z.flat 𝒯' s η).raw 𝒯'.S J) := 
  BoundaryPointRing.coeff_le I s h hJ hη hx hc hi h0

theorem valuation_kuriharaNumber_le_enlargement (h : 𝒯.TorusEnlargement 𝒯') (hJ : Y.Probes L J) {s : Seq Y} (hs : s.Monomial) (hη : L.IsCyc η) :
    (Val p C).valuation ((Z.flat 𝒯 s η).raw 𝒯.S J) ≤ (Val p C).valuation ((Z.flat 𝒯' s η).raw 𝒯'.S J) := BoundaryPointRing.valuation_kuriharaNumber_le I s h𝒯 h hJ hη

theorem Φ_le (h : 𝒯.TorusEnlargement 𝒯') (hW : ∀ q ∈ W, Y.Probes L (insert q B)) {s : Seq Y} (hs : s.Generic) {f f'} (hf : Z.IsBd 𝒯 s f)
    (hf' : Z.IsBd 𝒯' s f') (b) :
    (Val p C).valuation (Z.Φ 𝒯 s f B W (h.le.proj ∘ b)) ≤ (Val p C).valuation (Z.Φ 𝒯' s f' B W b) := by
  rw [Z.Φ_eq, Z.Φ_eq]; exact BoundaryPointRing.Φ_le I s h𝒯 h hW hf _ _ b hf'

theorem eq_zero_of_Φ (hS : 𝒯.Spans) (hW : ∀ q ∈ W, Y.Probes L (insert q B)) {b}
    (h : ∀ m : ℕ, ∃ (s : Seq Y) (f : _), s.Generic ∧ Z.IsBd 𝒯 s f ∧ (Val p C).valuation (Z.Φ 𝒯 s f B W b) ≤ (Val p C).valuation (p ^ m))
    (A : Y.Jet) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) {f} (hf : 𝒯.IsPoint f A.x fun g => algebraMap (Qp p) _ (ξ g)) :
    ∑ q ∈ W, f (b q) • (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S (insert q B) ^ 2 = 0 := 
  BoundaryPointRing.eq_zero_of_Φ I h𝒯 hS hW (by simpa only [Z.Φ_eq] using h) A hξ hf

theorem kuriharaNumber_eq_zero_of_odd_card (hS : 𝒯.Spans) (hJ : Y.Probes L J) (ho : Odd J.card) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) :
    (∀ x, (Z.sys L τ x (𝒯.twist ξ)).raw 𝒯.S J = 0) ∧ ∀ A, (Z.jet L τ A (𝒯.twist ξ)).raw 𝒯.S J = 0 := BoundaryPointRing.kuriharaNumber_eq_zero_of_odd I h𝒯 hS hJ ho hξ

end Imports
end ArtinSoluble.D
