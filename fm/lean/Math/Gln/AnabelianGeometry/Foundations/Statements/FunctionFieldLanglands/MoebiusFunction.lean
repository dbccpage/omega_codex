import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
def PosetMoebiusVanishing : Prop := ∀ (s : ℕ) (PP : Type) [PartialOrder PP] [AddAction (Fin s → ℤ) PP] (mu : PP → PP → ℤ) (v : PP → Fin s → ℤ) (ell : PP → ℤ) (f : Fin s → ℤ) (L₀ : PP), 1 ≤ s →
  (∀ a L' L, mu (a +ᵥ L') ((a : Fin s → ℤ) +ᵥ L) = mu L' L) → (∀ (a : Fin s → ℤ) L, v (a +ᵥ L) = a + v L ∧ ell (a +ᵥ L) = ell L + ∑ i, f i * a i) →
  (∀ (a : Fin s → ℤ) L, L ≤ a +ᵥ L₀ ↔ a ≤ v L) → {L | v L = 0}.Finite → (∀ L' L, mu L' L ≠ 0 → L' ≤ L) →
  (∀ L, {L' | mu L' L ≠ 0}.Finite ∧ {L' | mu L L' ≠ 0}.Finite ∧ ∑ᶠ L', mu L' L = 0 ∧ ∑ᶠ L', mu L L' = 0) →
  (∀ L' M, L' ≤ M → ∑ᶠ (L) (_ : L ≤ M), mu L' L = if L' = M then 1 else 0) →
  -∑ᶠ (L) (_ : v L = 0), ∑ᶠ L', mu L' L * (ell L' - ell L) = if s = 1 then ∑ i, f i else 0
def SubspaceMoebiusSum : Prop := ∀ (k V : Type) [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V] [Nontrivial V],
  ∑ᶠ W : Submodule k V, (-1 : ℤ) ^ Module.finrank k (V ⧸ W) * (Nat.card k : ℤ) ^ (Module.finrank k (V ⧸ W)).choose 2 = 0
def Dom {k : ℕ} (a : Fin k → ℤ) : Prop := Antitone a
def IsSch {R : Type} [Field R] {k : ℕ} (A : Multiset R) (s : (Fin k → ℤ) → R) : Prop := s 0 = 1 ∧ (∀ a, ¬ Dom a → s a = 0) ∧
  ∀ a, Dom a → ∀ j, ∑ I ∈ Finset.powersetCard j Finset.univ, s (a + fun i => if i ∈ I then 1 else 0) = A.esymm j * s a
def SchurFunctionExistsUnique : Prop := ∀ (R : Type) [Field R] (k : ℕ) (A : Multiset R), A.card = k → 0 ∉ A → ∃! s : (Fin k → ℤ) → R, IsSch A s
def Cauchy : Prop := ∀ (R : Type) [Field R] (k' m : ℕ) (A A' : Multiset R) (s : (Fin (k' + m) → ℤ) → R) (s' : (Fin k' → ℤ) → R),
  A.card = k' + m → A'.card = k' → 0 ∉ A → 0 ∉ A' → IsSch A s → IsSch A' s' →
  (PowerSeries.mk fun n => ∑ᶠ (a : Fin k' → ℤ) (_ : 0 ≤ a ∧ ∑ i, a i = n), s (Fin.append a 0) * s' a) *
    (A.bind fun x => A'.map fun y => 1 - PowerSeries.C (x * y) * PowerSeries.X).prod = 1
def PadicUnitPowerSumProperty : Prop := ∀ (r : ℕ) [Fact r.Prime] (N : ℕ) (c : Fin N → PadicAlgCl r) (ga : Fin N → PadicAlgCl r), (∀ i, ‖ga i‖ = 1) → ∃ d, 1 ≤ d ∧ ∀ a,
  {j | ∑ i, c i * ga i ^ (a + d * j) = 0}.Infinite → ∀ j, ∑ i, c i * ga i ^ (a + d * j) = 0
def Div : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Z : Subring K) (De de : MonoidAlgebra Z Kˣ), De ≠ 0 →
  (∀ x ∈ De.coeff.support, IsUnit (De.coeff x) ∧ ∀ y ∈ De.coeff.support, IsOfFinOrder (x / y) → x = y) →
  (∃ d, 1 ≤ d ∧ ∀ a, ∃ m : Kˣ →₀ K, ∀ j : ℕ, (de.coeff.sum fun x c => (c : K) * (x : K) ^ (a + d * j)) =
    (De.coeff.sum fun x c => (c : K) * (x : K) ^ (a + d * j)) * m.sum fun x c => c * (x : K) ^ j) → De ∣ de
def FreeProLCompatibleFamily : Prop := ∀ (l : ℕ) [Fact l.Prime] (O : Subalgebra ℤ_[l] (PadicAlgCl l)) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (dg : G →* Multiplicative ℤ_[l]) (r : ℕ) (x : Fin r → dg.ker) (u : (N : OpenNormalSubgroup G) → MonoidAlgebra O (G ⧸ N.toSubgroup)),
  Module.Finite ℤ_[l] O → IsIntegrallyClosed O → Continuous dg → Function.Surjective dg → (∀ N : OpenNormalSubgroup G, IsPGroup l (G ⧸ N.toSubgroup)) →
  (∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ y : Fin r → P, ∃! f : dg.ker →* P, IsOpen (f.ker : Set dg.ker) ∧ ∀ i, f (x i) = y i) →
  (∀ g, ∀ h ∈ dg.ker, Commute g h → h = 1 ∨ g ∈ dg.ker) →
  (∀ χ : G →* Multiplicative ℤ_[l], Continuous χ → dg.ker ≤ χ.ker) →
  (∀ N N' (h : N.toSubgroup ≤ N'.toSubgroup), MonoidAlgebra.mapDomainRingHom O (QuotientGroup.map _ _ (MonoidHom.id G) h) (u N) = u N') →
  (∀ N, ((u N).coeff.sum fun _ c => c) = 1 ∧ ∀ g ∈ (u N).coeff.support, g ∈ dg.ker.map (QuotientGroup.mk' N.toSubgroup)) →
  (∀ N d (τ : G ⧸ N.toSubgroup →* GL (Fin d) (PadicAlgCl l)), ((u N).coeff.sum fun g c => (c : PadicAlgCl l) • (τ g).val).det = 1) →
  ∀ N (R : Type) [CommRing R] [Algebra O R] [Finite R] d (ρ : G ⧸ N.toSubgroup →* GL (Fin d) R), IsNilpotent (l : R) → ((u N).coeff.sum fun g c => c • (ρ g).val).det = 1
def Slope : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (si : O ≃+* O) (π : O)
  (Φ : ℕ → ℕ → O) (b : ℕ), Irreducible π → si π = π → (∀ c, ∃ h, ∀ u, h ≤ u → ∀ w, π ^ c ∣ Φ u w ∧ π ^ c ∣ Φ w u) →
  ∃ e, 1 ≤ e ∧ ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [IsAdicComplete (IsLocalRing.maximalIdeal O') O'] [Algebra O O'] (si' : O' ≃+* O') (π' : O'),
    Irreducible π' → π' ^ e = algebraMap O O' π → si' π' = π' → (∀ x, si' (algebraMap O O' x) = algebraMap O O' (si x)) →
    ∃ (h c D : ℕ) (hD : D ≤ h) (P P' : Matrix (Fin h) (Fin h) O') (sl : Fin h → ℕ) (U : Matrix (Fin h) (Fin h) O'), P * P' = π' ^ c • 1 ∧
      (∀ u, h ≤ u → ∀ w, π' ^ (2 * c + e * b + 2) ∣ algebraMap O O' (Φ u w) ∧ π' ^ (2 * c + e * b + 2) ∣ algebraMap O O' (Φ w u)) ∧
      P' * (Matrix.of fun u w : Fin h => algebraMap O O' (Φ u w)) * P.map si' = π' ^ c • (Matrix.diagonal (fun i => π' ^ sl i) * U) ∧
      (∀ i : Fin h, (D ≤ i → sl i = e * b + 1) ∧ ((i : ℕ) < D → sl i ≤ e * b)) ∧ (∀ i j, sl i ≠ sl j → π' ∣ U i j) ∧
      IsUnit (U.submatrix (Fin.castLE hD) (Fin.castLE hD)).det
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
