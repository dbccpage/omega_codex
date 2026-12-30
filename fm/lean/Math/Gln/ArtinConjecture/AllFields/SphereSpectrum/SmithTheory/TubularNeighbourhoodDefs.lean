import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LayerDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G K]
  [MulSemiringAction G L] (X : Side p K) (T : Set (Pl K)) (Y : Side p L) (S : Set (Pl L)) (i : K →+* L) (σ : G)

variable (N K G) in
structure BuildingTube where
  P : Type
  [order : PartialOrder P]
  act : GeneralLinearOver K N →* P ≃o P
  gal : G →* P ≃o P
  comm : ∀ τ γ x, gal τ (act γ x) = act (generalLinearEmbeddingMap (ArtinAllFields.Cx.gal K τ) γ) (gal τ x)
  triv : ∀ τ : G, (∀ a : K, τ • a = a) → gal τ = 1

attribute [instance] BuildingTube.order

namespace BuildingTube
variable (B : BuildingTube N K G)

abbrev V : Type := Vx (GeneralLinearOver K N) B.P

def actVx (γ : GeneralLinearOver K N) : B.V → B.V := Vx.map (γ * ·) (B.act γ).toOrderEmbedding.toOrderHom

def galoisActVertex (τ : G) : B.V → B.V := Vx.map (generalLinearEmbeddingMap (ArtinAllFields.Cx.gal K τ)) (B.gal τ).toOrderEmbedding.toOrderHom

@[simps] def sys (e : GeneralLinearOver K N → GA L N) (U : B.P → GA L N → Q → Prop) (𝒮 : Submodule R (GA L N → Q → R)) : Sys R (GeneralLinearOver K N) B.V (GA L N → Q → R) where
  act := B.actVx
  ρ γ f a := f ((e γ)⁻¹ * a)
  sub s := 𝒮 ⊓ .pi .univ fun a => vanish R R {q | ¬ ∃ x, Shares s x ∧ U x a q}
  null _ := ⊥

omit [NumberField K] [MulSemiringAction G L] in
theorem mem_sub {e : GeneralLinearOver K N → GA L N} {U} {𝒮 : Submodule R (GA L N → Q → R)} {s f} :
    f ∈ (B.sys e U 𝒮).sub s ↔ f ∈ 𝒮 ∧ ∀ a q, f a q ≠ 0 → ∃ x, Shares s x ∧ U x a q :=
  and_congr_right fun _ => ⟨fun h a q => not_imp_comm.1 (h a trivial q), fun h a _ q => not_imp_comm.1 (h a q)⟩

variable (U : B.P → GA L N → Q → Prop) (𝒮 : Submodule R (GA L N → Q → R)) (𝒮₀ : Submodule R (GA K N → Q₀ → R)) (m : Q₀ → Q) (n : Equiv.Perm Q)

abbrev tube := B.sys (fun γ => Y.emb (generalLinearEmbeddingMap i γ)) U 𝒮

abbrev core := B.sys X.emb (fun _ _ _ => True) 𝒮₀

abbrev galTube : Module.End R (B.tube Y i U 𝒮).Ch := Sys.map _ _ (B.galoisActVertex σ) (galFn σ (· ∘ n.symm))
abbrev brauerOnTube := (B.tube Y i U 𝒮).map (B.core X 𝒮₀) id (pullFn 1 i m)
abbrev aug := (B.core X 𝒮₀).map (X.sys 𝒮₀ .univ) (fun v => .plain v.g) id

abbrev down := (B.tube Y i U 𝒮).map (X.sys 𝒮₀ .univ) (fun v => .plain v.g) (pullFn 1 i m)
abbrev up := (B.tube Y i U 𝒮).map (Y.sys 𝒮 .univ) (fun v => .plain (generalLinearEmbeddingMap i v.g)) id

structure IsGood (r : ℕ) : Prop where
  rank : ∃ c : B.P → Fin r, StrictMono c ∧ ∀ γ x, c (B.act γ x) = c x
  bounded : ∀ x, ∃ C, IsCompact C ∧ ∀ γ, B.act γ x = x → part T (X.emb γ) ∈ C
  equiv : ∀ (R Q : Type) [CommRing R] (π : Submodule R (GA K N → Q → R)), Module.Projective R (coef T (cong p K N) π) →
    IsEquiv R 0 (B.aug X (coef T (cong p K N) π))

structure IsTube (θ : Torus N L →* Equiv.Perm Q) : Prop where
  clopen : ∀ x, ∃ V, IsClopen V ∧ ∀ a q, Space.mk Y S θ a q ∈ V ↔ U x a q
  act : ∀ γ x a q, U (B.act γ x) (Y.emb (generalLinearEmbeddingMap i γ) * a) q ↔ U x a q
  triv : B.gal σ = 1
  gal : ∀ x a q, U x (adelicGeneralLinearMap (ArtinAllFields.Cx.gal L σ) a) (n q) ↔ U x a q
  fixed : ∀ x a q, Space.mk Y S θ (adelicGeneralLinearMap (ArtinAllFields.Cx.gal L σ) a) (n q) = .mk Y S θ a q → U x a q
  free : ∀ γ x a q, B.act γ x = x → γ ^ p = 1 → U x a q →
    Space.mk Y S θ (Y.emb (generalLinearEmbeddingMap i γ) * adelicGeneralLinearMap (ArtinAllFields.Cx.gal L σ) a) (n q) = .mk Y S θ a q → γ = 1

end ArtinAllFields.SphereSpectrum.SmithTheory.BuildingTube
