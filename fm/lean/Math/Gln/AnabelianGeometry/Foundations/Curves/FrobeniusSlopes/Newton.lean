import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.LineExpansions

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

structure Cu (O k R E W Z : Type) [CommRing O] [CommRing R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] where
  (pb : PowerBasis R W) (f : O[X][X]) (F : W →ₐ[O] W) (δ : Derivation O W W) (β : Finset k) (x y : Z → k) (fr : Z ≃ Z) (l : Z → (W →ₐ[O] E))
section
variable {O k R E W Z : Type} [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] (Λ : LineExpansionData O k R E) (c : Cu O k R E W Z)
def IsFixedByFrobeniusPower (b : k) : Prop := ∃ n ≥ 1, b ^ Λ.p ^ n = b
def IsAdmissiblePlaneModel (f : O[X][X]) (β : Finset k) : Prop := f.Monic ∧ Irreducible (f.map (mapRingHom Λ.r)) ∧ (∀ i j, Λ.r ((f.coeff i).coeff j) ^ Λ.p ^ Λ.f = Λ.r ((f.coeff i).coeff j)) ∧
  β.image (· ^ Λ.p ^ Λ.f) = β ∧ ∀ b ∉ β, (f.map (eval₂RingHom Λ.r b)).Separable
def Cu.IsValidLineCover : Prop := IsAdmissiblePlaneModel Λ c.f c.β ∧ minpoly R c.pb.gen = c.f.map (aeval Λ.t).toRingHom ∧ (∀ a, c.F (algebraMap R W a) = algebraMap R W (Λ.F a) ∧ c.δ (algebraMap R W a) = algebraMap R W (Λ.δ a)) ∧
  algebraMap O W Λ.π ∣ c.F c.pb.gen - c.pb.gen ^ Λ.p ^ Λ.f ∧ (∀ a b, (∃! z, c.x z = a ∧ c.y z = b) ↔ a ∉ c.β ∧ IsFixedByFrobeniusPower Λ a ∧ (c.f.map (eval₂RingHom Λ.r a)).IsRoot b) ∧ (∀ z z', c.x z = c.x z' → c.y z = c.y z' → z = z') ∧
  ∀ z, c.x (c.fr z) = c.x z ^ Λ.p ^ Λ.f ∧ c.y (c.fr z) = c.y z ^ Λ.p ^ Λ.f ∧ (∀ a, c.l z (algebraMap R W a) = Λ.lb (some (c.x z)) a) ∧ Λ.HasPoleBoundModPower 0 0 (c.l z c.pb.gen) ∧ Λ.r (Λ.co 0 (c.l z c.pb.gen)) = c.y z
def Cu.HasPoleBoundsOnCover (β : Finset k) (e d : ℕ) (h : W) : Prop := (∀ b ∈ β, IsFixedByFrobeniusPower Λ b) ∧ ∀ i, Λ.HasPoleBoundsOnLine β e d (c.pb.basis.repr h i)
def IsModelOfLineCover (B : Subalgebra O W) (M : TwistedRootModel O Z B) : Prop := (∀ h, h ∈ B ↔ ∃ β e d, Cu.HasPoleBoundsOnCover Λ c β e d h) ∧ M.π = Λ.π ∧ M.p = Λ.p ∧ M.f = Λ.f ∧ M.fr = c.fr ∧ (M.t : W) = algebraMap R W Λ.t ∧
  (∀ h : B, (M.F h : W) = c.F h ∧ (∀ d, h ∈ M.G d ↔ ∃ β, Cu.HasPoleBoundsOnCover Λ c β 0 d h) ∧ ∀ z, (h ∈ M.rg z ↔ Λ.HasPoleBoundModPower 0 0 (c.l z h)) ∧ M.ev z h = Λ.co 0 (c.l z h)) ∧ ∑ i, M.ea i * M.eb i = 1 ∧
  ∃ C, ∀ z, (∀ i, M.ea i ∈ M.rg z ∧ M.eb i ∈ M.rg z) ∧ M.ps z ∈ M.G C ∧ (∀ z' ≠ z, M.ps z ∈ M.rg z') ∧ (M.t - algebraMap O B (M.ev z M.t)) * M.ps z = ∑ i, M.ev z (M.eb i) • M.ea i
end
def ForallLineCoverData (P : ∀ (O k R E W Z : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] [CommRing W] [Algebra O W] [Algebra R W] (_ : LineExpansionData O k R E) (_ : Cu O k R E W Z), Prop) : Prop :=
  ForallLineExpansionData fun O k R E _ _ _ _ _ _ Λ => ∀ (W Z : Type) [CommRing W] [Algebra O W] [Algebra R W] [IsScalarTower O R W] (c : Cu O k R E W Z), Cu.IsValidLineCover Λ c → P O k R E W Z Λ c
def CuE : Prop := ForallLineExpansionData fun O k R E _ _ _ _ _ _ Λ => ∀ f β, IsAdmissiblePlaneModel Λ f β → ∃ (W Z : Type) (_ : CommRing W) (_ : Algebra O W) (_ : Algebra R W) (_ : IsScalarTower O R W) (c : Cu O k R E W Z), Cu.IsValidLineCover Λ c ∧ c.f = f ∧ c.β = β
def C1 : Prop := ForallLineCoverData fun _ _ R _ W _ _ _ _ _ _ _ _ _ _ Λ c => ∀ b ∉ c.β, IsFixedByFrobeniusPower Λ b → (∀ e d h, (∀ z, c.x z = b → Λ.HasPoleBoundModPower e d (c.l z h)) ↔ ∀ i, Λ.HasPoleBoundModPower e d (Λ.lb (some b) (c.pb.basis.repr h i))) ∧
  (∀ h, Λ.lb (some b) (Algebra.trace R W h) = ∑ᶠ (z) (_ : c.x z = b), c.l z h ∧ Λ.lb (some b) (Algebra.norm R h) = ∏ᶠ (z) (_ : c.x z = b), c.l z h) ∧ ∀ z, c.x z = b →
    (∀ d v, Λ.HasPoleBoundModPower 0 d v → ∃ h, Cu.HasPoleBoundsOnCover Λ c {b} 0 d h ∧ Λ.HasPoleBoundModPower 0 0 (c.l z h - v) ∧ ∀ z' ≠ z, Λ.HasPoleBoundModPower 0 0 (c.l z' h)) ∧ ∀ h (n : ℤ), Λ.co n (c.l z (c.δ h)) = (n + 1) * Λ.co (n + 1) (c.l z h)
def C2 : Prop := ForallLineCoverData fun O _ R _ W _ _ _ _ _ _ _ _ _ _ Λ c => Prime (algebraMap O W Λ.π) ∧ ∃ C, Cu.HasPoleBoundsOnCover Λ c c.β C C (c.δ c.pb.gen) ∧ ∀ i : Fin c.pb.dim, Cu.HasPoleBoundsOnCover Λ c c.β C C (c.F c.pb.gen ^ (i : ℕ)) ∧
  ∃ a : Fin c.pb.dim → R, (∀ j, Λ.HasPoleBoundsOnLine c.β C C (a j)) ∧ c.pb.gen ^ (i : ℕ) = ∑ j, a j • c.F c.pb.gen ^ (j : ℕ)
def MoE : Prop := ForallLineCoverData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Λ c => ∀ N, ∃ B M, IsModelOfLineCover Λ c B M ∧ M.N = N
def GmX : Prop := ForallLineCoverData fun O _ _ _ _ _ _ _ _ _ _ _ _ _ _ Λ c => ∀ (K : Type) [Field K] [Algebra O K] B M, IsModelOfLineCover Λ c B M → 1 ≤ M.N → M.ModelRingsAndDegrees K

end FrobeniusSlopes
end G
end PadicSections
