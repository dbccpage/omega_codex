import Gln.ArtinConjecture.AllFields.GammaSpaces.Equivariant.RepresentationSphere
import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.TateLifting
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Lim

attribute [local irreducible] H IsTateEquivalence diagramTwistedChains

theorem Rho.exists_roof_tateEquivalence {p N : ℕ} [Fact p.Prime] {G Γ κ I α : Type} [Group G] [Group Γ] [Field κ] [SmallCategory I] (ρ : Rho G N)
    (q : I ⥤ SingleObj G) {u : α → SingleObj Γ ⥤ I} (hu : ∀ a, (u a ⋙ q).Faithful) {X Y : KSp κ I} (hX : IsMod p X) (h : Linked p u X Y)
    (lift : ∀ {Y Z : KSp κ I} (f : Y ⟶ Z), IsMod p Y → IsMod p Z →
      (∀ n < N, ∀ i, IsZero ((H (ZMod p) n).obj (Y.obj i)) ∧ IsZero ((H (ZMod p) n).obj (Z.obj i))) → (∀ a, TateEqv p (u a) f) →
      ∀ φ : (toHo p _).obj X ⟶ (toHo p _).obj Z, ∃ ψ, ψ ≫ (toHo p _).map f = φ) :
    ∃ (Z : KSp κ I) (f : X ⟶ Z) (s : (twistAlong ρ.E q).obj Y ⟶ Z), stableHomologyEquivalences p _ s ∧ ∀ a, TateEqv p (u a) f := by
  choose L hL using fun a => SphereStraightening.exists_tateFunctor p κ (u a)
  have c {a} {Y Z : KSp κ I} {f : Y ⟶ Z} (t : TateEqv p (u a) f) (φ : (toHo p _).obj X ⟶ _) :
      DerivedConeFiniteProjDim ((L a).map (φ ≫ (toHo p _).map f)) ↔ DerivedConeFiniteProjDim ((L a).map φ) := by
    rw [Functor.map_comp, ((hL a f).2 t).comp_iff_left]
  let P (Y : KSp κ I) : Prop := ∃ φ : (toHo p _).obj X ⟶ (toHo p _).obj ((twistAlong ρ.E q).obj Y), ∀ a, DerivedConeFiniteProjDim ((L a).map φ)
  have k {Y Z} (h : Linked p u Y Z) : P Y ↔ P Z := by
    induction h with
    | refl => rfl
    | symm _ _ _ a => exact a.symm
    | trans _ _ _ _ _ a b => exact a.trans b
    | rel Y Z h =>
      obtain ⟨hY, hZ, f, t⟩ := h
      replace t (a) := (ρ.tateEqv_map q _ f).2 (t a)
      refine ⟨fun ⟨φ, h⟩ => ⟨_, fun a => (c (t a) φ).2 (h a)⟩, fun ⟨φ, h⟩ => ?_⟩
      obtain ⟨ψ, e⟩ := lift _ (ρ.isMod q hY) (ρ.isMod q hZ) (fun n hn i => ⟨(ρ.sh_tw _ p Y).low n hn i, (ρ.sh_tw _ p Z).low n hn i⟩) t φ
      exact ⟨ψ, fun a => (c (t a) ψ).1 (e ▸ h a)⟩
  obtain ⟨φ, hφ⟩ := (k h).1 ⟨_, fun a => (hL a _).2 (ρ.tateEqv_euler q _ (hu a) hX)⟩
  obtain ⟨Z, f, s, -, hs, e⟩ := GammaSpaceModel.exists_roof φ
  refine ⟨Z, f, s, hs, fun a => ?_⟩
  rw [← hL, ← e]
  exact (c ((tateEqv_def _ s).2 (.of_weakEquiv fun _ => hs _)) φ).2 (hφ a)

theorem exists_twistBound (p : ℕ) [Fact p.Prime] (S : Type) [Finite S] (k : ℕ) : ∃ r,
    ∀ (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] {X Y : KSp κ (ℕ × SingleObj (Mid S (step p k)))} {d N : ℕ}
      (ρ : Rho (Multiplicative (ZMod (p ^ (k + 1)))) N), IsMod p X → (∀ n, d < n → ∀ i, IsZero ((H (ZMod p) n).obj (X.obj i))) →
      d + r < N → Linked p (fun c : ℕ => cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) X Y →
      ∃ (Z : KSp κ _) (f : X ⟶ Z) (s : (twistAlong ρ.E (CategoryTheory.Prod.snd _ _ ⋙ SemidirectProduct.rightHom.toFunctor)).obj Y ⟶ Z),
        stableHomologyEquivalences p _ s ∧ ∀ c : ℕ, TateEqv p (cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) f := by
  obtain ⟨r, hr⟩ := SphereStraightening.exists_liftBound p S k
  refine ⟨r, fun κ _ _ _ X Y d N ρ hX top lt h => ρ.exists_roof_tateEquivalence _ (fun _ => ?_) hX h
    fun f hY hZ low => hr κ f d hX hY hZ top fun n hn => low n (by omega)⟩
  exact Mid.faithful_cyc S (step p k)

theorem exists_cospan (p : ℕ) [Fact p.Prime] (S : Type) [Finite S] (k w : ℕ) : ∃ w', w ≤ w' ∧
    ∀ (κ : Type) [Field κ] [CharP κ p] [PerfectRing κ p] (X Y : KSp κ (ℕ × SingleObj (Mid S (step p k)))) (a : ℕ),
      IsMod p X → IsMod p Y → InRange p X a w → InRange p Y a w →
      Linked p (fun c : ℕ => cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) X Y →
      ∃ (Z : KSp κ _) (f : X ⟶ Z) (g : Y ⟶ Z), IsMod p Z ∧ InRange p Z a w' ∧
        ∀ c : ℕ, TateEqv p (cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) f ∧ TateEqv p (cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _) g := by
  obtain ⟨r, hr⟩ := exists_twistBound p S k
  obtain ⟨ρ⟩ := nonempty_rho_mul (Multiplicative (ZMod (p ^ (k + 1)))) (w + r + 1)
  refine ⟨w + 2 * (w + r + 1), by omega, fun κ _ _ _ X Y a hX hY rX rY h => ?_⟩
  obtain ⟨Z, f, s, hs, t⟩ := hr κ ρ hX (fun n hn => rX n (.inr hn)) (by omega) h
  have sh := (ρ.sh_tw _ p Y).trans (IsHomologyShift.of_eqv s hs)
  refine ⟨Z, f, ρ.euler _ Y ≫ s, sh.isMod_iff.1 hY, sh.inRange rY (by omega) (by omega), fun c => ⟨t c, ?_⟩⟩
  rw [tateEqv_def, Functor.whiskerLeft_comp, IsTateEquivalence.comp_iff_left, ← tateEqv_def]
  · refine ρ.tateEqv_euler _ _ ?_ hY
    exact Mid.faithful_cyc S (step p k)
  · exact .of_weakEquiv fun _ => hs _

end ArtinAllFields.GammaSpaceModel
