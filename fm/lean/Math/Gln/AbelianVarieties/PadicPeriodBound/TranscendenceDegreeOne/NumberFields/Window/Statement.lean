import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Lattices.LengthsOfValues.Statement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.MostPlaces
import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.ResidueRings.Defs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.LU (Fr Red)

variable {O : Type} [CommRing O]
def eL {L : Type} [Field L] [NumberField L] (ρ : 𝓞 L →+* O) (ι : Type) : Matrix ι (ι × B L) O :=
  fun i x => if x.1 = i then ρ (RingOfIntegers.basis L x.2) else 0
structure W0 (A : Arith) (P : Nat.Primes) (r : ℕ) {M : FiniteLengthSystem.{0} O} (α : FiniteLengthSystem.Act (GG Name) M) where
  mass : M.mass = 1
  z : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o M.Sub ι
  length_z : ∀ ι [Fintype ι] S, lg (z ι S) = lg S
  z_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℤ) S, (z ι S).map (intCastMatrix₂ O θ) ≤ z κ (Arith.img θ S)
  z_act : ∀ ι [Fintype ι] g S, z ι (rn (W := A.toLeveledPartitionPartyModel) g S) = (α.hom g).app ι (z ι S)
  d_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι ℤ) S, A.Word S →
    r * (lg (Arith.img θ S) - lg ((z ι S).map (intCastMatrix₂ O θ) : M.Sub κ)) ≤ A.tauAt P θ S
structure WindowAtLevel (A : Arith) (P : Nat.Primes) (r : ℕ) {M : FiniteLengthSystem.{0} O} (α : FiniteLengthSystem.Act (GG Name) M) extends W0 A P r α where
  fin : Finite O
  pur : ∀ U, A.Word U → Pur (z Unit U)
  rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι O), lg ((⊤ : M.Sub ι).map θ : M.Sub κ) =
    Real.log (Nat.card (LinearMap.range θ.mulVecLin)) / Real.log (Nat.card O)
  ker : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (u : Matrix ι ι ℤ) (a : Matrix κ ι O) (S : A.M.Sub ι), A.Word S →
    (∀ y : ι → ℤ, a *ᵥ (fun i => (y i : O)) = 0 → ∃ y', y = u *ᵥ y') →
    A.tau u (S.comap (intCastMatrix₂ ℚ u)) ≤ Real.log (Nat.card O) * lg ((z ι S).map a : M.Sub κ)
  plc : ∀ {L ι : Type} [Field L] [NumberField L] [Fintype ι] (ρ : 𝓞 L →+* O) (S : A.M.Sub (ι × B L)), Fr (P.1 ^ r) ρ → Stable S →
    card (B L) * lg ((z _ S).map (eL ρ ι) : M.Sub ι) = lg S
def WindowFirstProperty : Prop := ∀ (A : Arith) (_ : Degree A) (P : Nat.Primes) (r : ℕ) (O : Type) [CommRing O], 0 < r → Nontrivial O → Fr (P.1 ^ r) (Int.castRingHom O) →
  (∀ a : ℤ, (a : O) = 0 → (P.1 ^ r : ℤ) ∣ a) → ∃ (M : FiniteLengthSystem.{0} O) (α : FiniteLengthSystem.Act (GG Name) M), Nonempty (WindowAtLevel A P r α)
def NumberFieldGivesPlace : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) r (V : Subring ℂ_[p]) (O : Type) [CommRing O] (π : V →+* O), Red k r V π →
  Nat.card O = p ^ (r * Module.finrank ℚ_[p] k) ∧ ∀ (L : Type) [Field L] [NumberField L] (io : L →+* ℂ_[p]), (∀ x, io x ∈ k) →
    ∃ ρ : 𝓞 L →+* O, Fr (p ^ r) ρ ∧ ∀ x : 𝓞 L, ∃ h, ρ x = π ⟨io x, h⟩
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}
structure WindowLaws₂ (w : FixedPlaceWindow m o) where
  red : ∀ j, Red (o.k j) (r j) _ (o.π j)
  fr : ∀ j, Fr (p ^ r j) (o.ρ₀ j)
  Z : ∀ j, WindowAtLevel A ⟨p, Fact.out⟩ (r j) (w.S.a j)
  r_eq : ∀ j ι [Fintype ι] x, w.D.r j ι x = ((Z j).z _ ((m.mo j).ε ι x)).map (eL (o.ρ₀ j) ι)
  r_up : ∀ j U, w.D.r j Unit ((m.mo j).up U) = (Z j).z Unit U
  d_map : ∀ j {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι (𝓞 K)) x, A.Word ((m.mo j).ε ι x) →
    r j * Real.log p * (lg (x.map (up θ) : (m.mo j).M.Sub κ) - lg ((w.D.r j ι x).map (θ.map (o.ρ₀ j)) : (w.S.M j).Sub κ)) ≤
      A.tau (PeriodBoundJetGap.Lq.zM θ) ((m.mo j).ε ι x)
  d_sup : ∀ C, HtLaws dg C → ∀ j ι [Fintype ι] x y, A.Word ((m.mo j).ε ι x) → A.Word ((m.mo j).ε ι y) →
    r j * Real.log p * (lg (x ⊔ y) - lg (w.D.r j ι x ⊔ w.D.r j ι y)) + HeightForForm dg ((m.mo j).ε ι (x ⊔ y)) (EmbeddingNormSqForm K ι) + HeightForForm dg ((m.mo j).ε ι (x ⊓ y)) (EmbeddingNormSqForm K ι) ≤
      HeightForForm dg ((m.mo j).ε ι x) (EmbeddingNormSqForm K ι) + HeightForForm dg ((m.mo j).ε ι y) (EmbeddingNormSqForm K ι) + 40 * C * mu (card (ι × B K))
  d_gr : ∀ C, HtLaws dg C → ∀ j ι [Fintype ι] (d : ι → ℕ) (s : ι → GG Name) x, (∀ a a', d a = d a' → s a = s a') → A.Word ((m.mo j).ε ι x) →
    r j * Real.log p * ValLat.d1 (gradedTranslateSubmodule (w.S.a j) d s (w.D.r j ι x)) (w.D.r j ι (gradedTranslateSubmodule (m.mo j).a d s x)) + 2 * HeightForForm dg ((m.mo j).ε ι (gradedTranslateSubmodule (m.mo j).a d 1 x)) (EmbeddingNormSqForm K ι) ≤
      2 * HeightForForm dg ((m.mo j).ε ι x) (EmbeddingNormSqForm K ι) + 4 * (Nat.log 2 (card ι) + 1 : ℕ) * (C * mu (2 * card (ι × B K)))
  idx : ∀ j, Idx (m.mo j) (o.ρ₀ j) (w.D.r j)
def WindowSecondProperty : Prop := AllC fun {_ _ _ K _ _ _} m => ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (o : Pw io r), ∃ w : FixedPlaceWindow m o, Nonempty (WindowLaws₂ w)
def WgStmt : Prop := ∃ c, AllC fun {_ _ _ K _ _ _} m => ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) r (o : Pw io r) (w : FixedPlaceWindow m o), WindowLaws₂ w → w.Gen c
theorem freeGeneratorClaim_of_lemmas (h : WindowSecondProperty) (g : WgStmt) : FixedPlaceWindowProperty := g.imp fun _ g A dg b K _ _ W m l p _ io r o =>
  (h A dg b K W m l p io r o).imp fun w f => g A dg b K W m l p io r o w f.some

end TranscendenceDegreeOne.E
