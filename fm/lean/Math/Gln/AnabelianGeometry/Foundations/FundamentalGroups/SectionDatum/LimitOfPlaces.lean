import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Part05
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (k : FinitePadicSubfield l)
def ClosedCommutatorSubgroup (l : ℕ) : Subgroup (MarkedLineGaloisGroup l a3) := (commutator (MarkedLineGaloisGroup l a3)).topologicalClosure
def LevelFixingSubgroup (ρ : PruferNode l 2 → MarkedLineTower l a3) (N : ℕ) : Set (MarkedLineGaloisGroup l a3) := {g | ∀ x, l ^ N • x = 0 → g (ρ x) = ρ x}
def IsUnramifiedCharacter₄ {A : Type} [AddCommGroup A] [TopologicalSpace A] (H : Set (MarkedLineGaloisGroup l a3)) (n : MarkedLineGaloisGroup l a3 → A) : Prop :=
  (∀ g ∈ H, ∀ h ∈ H, n (g * h) = n g + n h) ∧ ContinuousOn n H ∧ ∀ W : PuncturedLineTowerPlace l a3, ∀ g ∈ H, g ∈ twStab W → n g = 0
def Spl (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) (c : Au l → MarkedLineGaloisGroup l a3) : Prop := ∃ v : (MarkedLineGaloisGroup l a3 → ℂ_[l]) →ₗ[ℂ_[l]] ℂ_[l],
  ∀ σ, IsIsometryFixingField k σ → c σ ∈ H ∧ ∀ n n', IsUnramifiedCharacter₄ H n → IsUnramifiedCharacter₄ H n' →
    (∀ f ∈ H, ∀ f', twIsConj (s σ) f f' → n f' = σ (n' f)) → n (c σ) = σ (v n') - v n
def tw (c : MarkedLineGaloisGroup l a3) (π : TripodTowerAut l) : TripodTowerAut l := c.toRingEquiv * π
def Cyc (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) {N : ℕ} (n : Fin N → ℤ) (P : Fin N → Pc ι) (w : Au l → Equiv.Perm (Fin N))
    (g : Au l → Fin N → MarkedLineGaloisGroup l a3) : Prop := (HoldsOnOpenSubgroup₂ fun σ => w σ = 1) ∧ ∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → w (σ * τ) = w σ * w τ) ∧
  ∀ j, n (w σ j) = n j ∧ g σ j ∈ H ∧ Kq (P j) (P (w σ j)) (tw (g σ j) (s σ)) σ
def IsTowerLayer₄ (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) {L : Type} [Field L] [Algebra Qb L] (j : L →+* MarkedLineTower l a3)
    (sL : Au l → B.ConstantPreservingAut₃ Qb L) : Prop := (∀ c, j (algebraMap Qb L c) = cM l a3 c) ∧ (∀ z, z ∈ j.range ↔ ∀ g ∈ H, g z = z) ∧
  ∀ σ, IsIsometryFixingField k σ → ∀ z, j ((sL σ).σ z) = s σ (j z)
def IsSectionFixedPlace (s : Au l → TripodTowerAut l) (P : Pc ι) : Prop := HoldsOnOpenSubgroup₂ fun σ => ∃ c ∈ ClosedCommutatorSubgroup l, Kq P P (tw c (s σ)) σ
def HasRationalKummerClasses (ρ : PruferNode l 2 → MarkedLineTower l a3) (s : Au l → TripodTowerAut l) : Prop := ∃ (d : ℕ) (a : Fin 2 → ℂ_[l]) (γ : PruferNode l 2 → ℂ_[l]),
  ¬ l ∣ d ∧ (∀ j, a j ∈ k.1 ∧ a j ≠ 0) ∧ Rts a γ ∧ ∀ σ κ, IsIsometryFixingField k σ → IsKummerCharacter₄ e ρ (s σ) κ → ∀ x, σ (γ x) = E.1 (κ ![d • x 0, x 1]) * γ x
def DiffersBySplitClassAtAllLevels (ρ : PruferNode l 2 → MarkedLineTower l a3) (s : Au l → TripodTowerAut l) : Prop := ∀ N (k' : FinitePadicSubfield l) (c : Au l → MarkedLineGaloisGroup l a3), k.1 ≤ k'.1 →
  (∀ σ, IsIsometryFixingField k' σ → c σ ∈ LevelFixingSubgroup ρ N) → Sec ι k' (fun σ => tw (c σ) (s σ)) → IsPt ι k' (fun σ => tw (c σ) (s σ)) → Spl k' s (LevelFixingSubgroup ρ N) c
def IsPointOrCuspSectionFamily (s : Au l → TripodTowerAut l) {N : ℕ} (P : Fin N → Pc ι) (γ : Fin N → Au l → MarkedLineGaloisGroup l a3) : Prop :=
  (∀ r, Sec ι k (fun σ => tw (γ r σ) (s σ)) ∧ ∀ σ, IsIsometryFixingField k σ → γ r σ ∈ ClosedCommutatorSubgroup l ∧ Kq (P r) (P r) (tw (γ r σ) (s σ)) σ) ∧
  ∀ P', IsSectionFixedPlace ι s P' → ∃! r, ∃ f ∈ ClosedCommutatorSubgroup l, Kq (P r) P' f.toRingEquiv 1
def Mean (s : Au l → TripodTowerAut l) {N : ℕ} (γ : Fin N → Au l → MarkedLineGaloisGroup l a3) (c : Fin N → ℤ_[l]) : Prop := ∑ r, c r = 1 ∧
  ∃ f ∈ ClosedCommutatorSubgroup l, ∀ σ, IsIsometryFixingField k σ → ∀ f', twIsConj (s σ) f f' → ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) n →
    ∑ r, zc (c r) * n (γ r σ) = n f - n f'
end D
def BlochKatoFermatCurves : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (ι : Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (M : ℕ),
  Rts (q3 l) ρ → Sec ι k s → DiffersBySplitClassAtAllLevels ι k ρ s → 1 ≤ M →
  (IsPt ι k s → ∀ c, Spl k s (LevelFixingSubgroup ρ M) c → ∃ (N : ℕ) (n : Fin N → ℤ) (P : Fin N → Pc ι) (w : _) (g : _), Cyc ι k s (LevelFixingSubgroup ρ M) n P w g ∧
    ∑ j, n j = 0 ∧ ∀ σ, IsIsometryFixingField k σ → ∀ m : MarkedLineGaloisGroup l a3 → ZMod l, IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m → ∑ j, n j • m (g σ j) = m (c σ)) ∧
  ∀ (L : Type) [Field L] [Algebra Qb L] (j : L →+* MarkedLineTower l a3) sL, IsTowerLayer₄ k s (LevelFixingSubgroup ρ M) j sL →
    ∃ D : B.HDiv Qb L, ¬ (l : ℤ) ∣ B.HDiv.deg D ∧ ∀ σ, IsIsometryFixingField k σ → B.HDiv.push (sL σ) D - D ∈ B.Prin Qb L
def SectionTheoremOfBlochKato : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb), (∀ y, ι (e y) = E.1 y) →
  ∀ (X : F4 E e) (U : TripodTowerAut l → NodeMatrixFamily l 3), IsRelativeHomologyAction E e X U → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) →
  ∃ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _) (c : _), k.1 ≤ k'.1 ∧
    Module.finrank ℚ_[l] k'.1 ∣ 2 * Module.finrank ℚ_[l] k.1 ∧ IsPointOrCuspSectionFamily ι k' s P γ ∧ Mean k' s γ c
def AA {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) : Prop :=
  ∀ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _), k.1 ≤ k'.1 → IsPointOrCuspSectionFamily ι k' s P γ → ∃ c, Mean k' s γ c
def TowerRootsFirstProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U →
  ∃ (Y : F3 E e) (u : PruferNode l 2 → ℂ_[l]), IsIwasawaFunction₂ E u ∧ ‖u 0‖ = 1 ∧ ∀ (c : MarkedLineGaloisGroup l a3) x, c (ρ x) = ρ x →
    U c.toRingEquiv (w3 x) = !![1, U c.toRingEquiv (w3 x) 0 1; 0, 1] ∧
    S E (x 0 + x 1) * U c.toRingEquiv (w3 x) 0 1 = u x * S E (x 0) * S E (x 1) * Y.d c (-x) 0
def TowerRootsSecondProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ Y : F3 E e,
  (∀ c, c ∈ ClosedCommutatorSubgroup l ↔ ∀ x, c (ρ x) = ρ x) ∧ (∀ y, IsIwasawaFunction₂ E y → ∃ c ∈ ClosedCommutatorSubgroup l, ∀ x, Y.d c x 0 = S E (x 0 + x 1) * y x) ∧
  (∀ c ∈ ClosedCommutatorSubgroup l, Y.d c = 0 → c ∈ Fpp l) ∧ ∀ W : PuncturedLineTowerPlace l a3, ∀ c ∈ ClosedCommutatorSubgroup l, c ∈ twStab W → c = 1
def TowerRootsThirdProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (Y : F3 E e) (N : ℕ),
  (∀ x, l ^ N • x = 0 → ¬ OnTripodLines x → IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) fun c => Y.d c x 0) ∧ ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n →
    ∃! a : PruferNode l 2 →₀ ℂ_[l], (∀ x ∈ a.support, l ^ N • x = 0 ∧ ¬ OnTripodLines x) ∧ ∀ c ∈ LevelFixingSubgroup ρ N, n c = a.sum fun x v => v * Y.d c x 0
def TowerRootsFourthProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → l ≠ 2 → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) → ∀ x, ∃ z, ∀ σ, IsIsometryFixingField k σ →
  U (s σ) (w3 x) 0 1 = U (s σ) (w3 x) 0 0 * σ z - z * U (s σ) (w3 x) 1 1
def TowerRootsFifthProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → l ≠ 2 → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) → DiffersBySplitClassAtAllLevels ι k ρ s
def KdL : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → ∀ A (n : ℕ) (p : ℤ), IsKummerValuationPair E e k s A 0 → 0 < n → (∀ y, n • A y = p • y) → HasRationalKummerClasses E e k ρ s
def CompatibleRootsTorsion : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l), ∃ M : ℕ, ¬ l ∣ M ∧ ∀ z : ℕ → ℂ_[l],
  (∀ n, z n ∈ k.1 ∧ z n ≠ 0 ∧ z (n + 1) ^ l = z n) → ∀ n, z n ^ M = 1
def PlacesAgreeingOnAbelianLayer : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s →
  (∀ P P' : Pc ι, (∀ z, (∀ c ∈ ClosedCommutatorSubgroup l, c z = z) → (z ∈ P.W ↔ z ∈ P'.W) ∧ ∀ h h', P.f ⟨z, h⟩ = P'.f ⟨z, h'⟩) →
    ∃ f ∈ ClosedCommutatorSubgroup l, Kq P P' f.toRingEquiv 1) ∧
  ∀ (P : Pc ι) (γ : Au l → MarkedLineGaloisGroup l a3), (∀ σ, IsIsometryFixingField k σ → γ σ ∈ ClosedCommutatorSubgroup l ∧ Kq P P (tw (γ σ) (s σ)) σ) → Sec ι k fun σ => tw (γ σ) (s σ)
def TowerRootsSixthProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → ∃ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _), k.1 ≤ k'.1 ∧
  Module.finrank ℚ_[l] k'.1 ∣ 2 * Module.finrank ℚ_[l] k.1 ∧ IsPointOrCuspSectionFamily ι k' s P γ
def Sup : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → HasRationalKummerClasses E e k ρ s →
  ∀ (N : ℕ) (k₂ : FinitePadicSubfield l) (T T' : Type) [AddCommGroup T] [AddCommGroup T'] [TopologicalSpace T] [DiscreteTopology T]
    (τ : Au l → T →+ T) (τ' : Au l → T' →+ T') (π : T' →+ T) (n : MarkedLineGaloisGroup l a3 → T) (z : Au l → T), Fmo k k₂ τ' →
    Function.Surjective π → (∀ σ, IsIsometryFixingField k σ → ∀ t, π (τ' σ t) = τ σ (π t)) → IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → IsCrossedHomOn (IsIsometryFixingField k) τ z →
    (∀ σ, IsIsometryFixingField k₂ σ → z σ = 0) → (∀ σ, IsIsometryFixingField k σ → ∀ f ∈ LevelFixingSubgroup ρ N, ∀ f', twIsConj (s σ) f f' → n f' = τ σ (n f)) →
  ∃ M ≥ N, ∀ (L : FinitePadicSubfield l) (P : Pc ι) (g : Au l → MarkedLineGaloisGroup l a3), k.1 ≤ L.1 →
    (∀ σ, IsIsometryFixingField L σ → g σ ∈ LevelFixingSubgroup ρ M ∧ Kq P P (tw (g σ) (s σ)) σ) → CocycleLiftsAlong L τ' π (fun σ => n (g σ) + z σ) ∨
    ∃ P', IsSectionFixedPlace ι s P' ∧ ∀ σ, IsIsometryFixingField L σ → ∀ c ∈ ClosedCommutatorSubgroup l, Kq P' P' (tw c (s σ)) σ → n (g σ) = n c
def Lw : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (C : Type) [NormedField C] (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C)
    (P : ℕ → Pc ι), Big l C → IsUltralimit₂ U lm → ∃ (W : ValuationSubring (MarkedLineTower l a3)) (f : W →+* C), IsLocalHom f ∧ ∀ z,
  (z ∈ W ↔ ∃ K, ∀ᶠ i in U, ∃ h : z ∈ (P i).W, ‖(P i).f ⟨z, h⟩‖ ≤ K) ∧ ∀ (h : z ∈ W) x, IsBoundedPadicSequence x →
    (∀ᶠ i in U, ∃ h : z ∈ (P i).W, (P i).f ⟨z, h⟩ = x i) → f ⟨z, h⟩ = lm x
def LayerAutomorphismStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (L : Type) [Field L] [Algebra Qb L] (s : Au l → B.ConstantPreservingAut₃ Qb L)
    (g : ℤ) (D : B.HDiv Qb L), B.IsFunField Qb L → B.IsGenus Qb L g → (l : ℤ) ∣ g - 1 → ¬ (l : ℤ) ∣ B.HDiv.deg D →
    (∀ z, HoldsOnOpenSubgroup₂ fun σ => (s σ).σ z = z) → (∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → (s (σ * τ)).σ = (s σ).σ * (s τ).σ) ∧
      (∀ c c', σ (ι c) = ι c' → (s σ).σ (algebraMap Qb L c) = algebraMap Qb L c') ∧ B.HDiv.push (s σ) D - D ∈ B.Prin Qb L) →
  ∃ (k' : FinitePadicSubfield l) (d : ℕ) (V : B.HPlace Qb L), k.1 ≤ k'.1 ∧ ¬ l ∣ d ∧ Module.finrank ℚ_[l] k'.1 = d * Module.finrank ℚ_[l] k.1 ∧
    ∀ σ, IsIsometryFixingField k' σ → B.HPlace.push (s σ) V = V
def LimitOfPlacesGaloisStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → ∀ N ≥ 1, ∃ (L : Type) (_ : Field L) (_ : Algebra Qb L) (j : L →+* MarkedLineTower l a3) (sL : _) (g : ℤ),
  IsTowerLayer₄ k s (LevelFixingSubgroup ρ N) j sL ∧ B.IsFunField Qb L ∧ B.IsGenus Qb L g ∧ (l : ℤ) ∣ g - 1
def TowerRootsPropertyOfBlochKato : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → HasRationalKummerClasses E e k ρ s → DiffersBySplitClassAtAllLevels ι k ρ s → ∃ P, IsSectionFixedPlace ι s P
def A1 : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → HasRationalKummerClasses E e k ρ s → DiffersBySplitClassAtAllLevels ι k ρ s → IsPt ι k s →
  ∀ (N : ℕ) (P : Fin N → Pc ι) γ c, IsPointOrCuspSectionFamily ι k s P γ → (∀ M, Spl k s (LevelFixingSubgroup ρ M) c) → ∀ M, ∃ n : Fin N → ZMod l, ∃ f ∈ ClosedCommutatorSubgroup l,
    ∀ σ, IsIsometryFixingField k σ → ∀ f', twIsConj (s σ) f f' → ∀ m : MarkedLineGaloisGroup l a3 → ZMod l, IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m →
      m (c σ) = ∑ r, n r * m (γ r σ) + m f' - m f
def Tq : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ c ∈ ClosedCommutatorSubgroup l, (∀ M (m : MarkedLineGaloisGroup l a3 → ZMod l), IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m → m c = 0) →
  ∃ c' ∈ ClosedCommutatorSubgroup l, c * (c' ^ l)⁻¹ ∈ Fpp l
def A2 : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → HasRationalKummerClasses E e k ρ s → DiffersBySplitClassAtAllLevels ι k ρ s → AA ι k s
def TowerRootsSeventhProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s →
  (∃ m : TripodTowerAut l, m (tM l a3) = 1 - tM l a3 ∧ ∀ c, m (cM l a3 c) = cM l a3 c) ∧ ∀ m : TripodTowerAut l, (∀ c, m (cM l a3 c) = cM l a3 c) →
    (m (tM l a3) = 1 - tM l a3 ∨ m (tM l a3) = (tM l a3)⁻¹ → AA ι k (fun σ => m * s σ * m⁻¹) → AA ι k s) ∧
    (m (tM l a3) = 1 - tM l a3 → Sec ι k (fun σ => m * s σ * m⁻¹) ∧ (DiffersBySplitClassAtAllLevels ι k ρ s → DiffersBySplitClassAtAllLevels ι k ρ fun σ => m * s σ * m⁻¹) ∧
      ∀ A B, IsKummerValuationPair E e k s A B → IsKummerValuationPair E e k (fun σ => m * s σ * m⁻¹) B A)
def BoundedFunctionNormProfile : Prop := ∀ (l e : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (A : PruferGroup l →+ PruferGroup l) (g : PruferNode l 1 → ℂ_[l]) (h : ℝ → ℝ), 0 < e → HasGrowthOrder E 0 g → g ≠ 0 →
  (∀ x, x 0 ≠ 0 → g x ≠ 0 → ∃ z : ℤ, ‖g x‖ = (l : ℝ) ^ ((z + fr (A (x 0))) / e + h ‖S E (x 0)‖)) → A = 0
def Kb : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (g : PruferNode l 1 → ℂ_[l]) (κ : Au l → PruferNode l 1 →+ PruferGroup l), HasGrowthOrder E 0 g →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, E.1 (κ σ x) * σ (g x) = g x) → ∃ η : PruferNode l 1 →+ PruferGroup l, ∀ x, g x = g 0 * E.1 (η x)
def Z7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (U : Fam l 3) (A B : PruferGroup l →+ PruferGroup l), RankTwoModuleDatum E k U A B → H0 U →
  Good A B 1 → ∃ Z, HasGrowthOrder E 0 Z ∧ ∀ σ, IsIsometryFixingField k σ → ∀ x, U σ (w3 x) 0 1 = U σ (w3 x) 0 0 * σ (Z x) - Z x * U σ (w3 x) 1 1
def A7 : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (X : F4 E e) U, IsRelativeHomologyAction E e X U → l ≠ 2 → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → H0 (fun σ => U (s σ)) → ∀ A B, IsKummerValuationPair E e k s A B → Good A B 1 → AA ι k s
end PadicSections.G.SectionDatumSenTheory
