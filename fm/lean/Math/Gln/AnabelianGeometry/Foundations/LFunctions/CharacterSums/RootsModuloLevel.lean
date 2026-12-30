import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace CharacterSumRootsModLevel

open KummerReductionSourceData AddL

variable {p : ℕ} [Fact p.Prime] (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (om : TeichmullerMapData k p)
def AreCharacterSumRootsModLevel (S : Set (ValuationSubring K)) (Q : ℕ) (b : K) {r : ℕ} (α : Fin r → PadicAlgCl p) : Prop :=
  (∀ i, ‖α i‖ ≤ 1) ∧ ∀ m, 1 ≤ m → ‖sm k om S Q m b + ∑ i, α i ^ m‖ ≤ ‖(Q : PadicAlgCl p)‖
def MatchedCharacterSumRoots (SV : Set (ValuationSubring (RatFunc k))) (bV : RatFunc k) (S : Set (ValuationSubring K)) (bU : K) (Q r M : ℕ) : Prop :=
  ∃ αV αU : Fin r → PadicAlgCl p, AreCharacterSumRootsModLevel k om SV Q bV αV ∧ AreCharacterSumRootsModLevel k om S Q bU αU ∧
    ∀ j, ‖(Q : PadicAlgCl p)‖ < ‖αV j‖ → αV j ^ M = 1 ∨ ∃ i, αV j ^ M = αU i ^ M
def hv {F : Type} [Field F] : Option F → Fin 2 → F := fun t => t.elim ![1, 0] fun c => ![c, 1]
def Mob {F T : Type} [Field F] (ξ ξ' : T → Option F) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) F, γ.det ≠ 0 ∧ ∀ t, ∃ c : F, γ.mulVec (hv (ξ t)) = c • hv (ξ' t)
def IsCompatibleAtPrimePowerLevels (l : ℕ) (m : ℕ → ℕ) (x : ∀ n, ZMod (m n)) : Prop := ∀ i j, i ≤ j → ZMod.cast (x (l ^ j)) = x (l ^ i)
structure LinePointClassData (K₀ : Type) [Field K₀] where
  (l q M₀ ρ τ : ℕ)
  ξ : Fin τ → Option (HE.Cl K₀)
  S : Set (ValuationSubring K₀)
  g : Fin ρ → K₀
  s : Fin τ → Fin ρ → ∀ n : ℕ, ZMod (q ^ n - 1)
variable {K₀ : Type} [Field K₀] (W : LinePointClassData K₀)
def LinePointClassData.IsAdmissiblePointClassData (p : ℕ) : Prop := W.l.Prime ∧ p ≠ W.l ∧ (∃ f, 1 ≤ f ∧ W.q = p ^ f) ∧ W.M₀ ∣ W.q - 1 ∧ Function.Injective W.ξ ∧
  (∃ ξ', Mob W.ξ ξ' ∧ ∀ t c, ξ' t = some c → c ^ W.q = c) ∧ W.S.Finite ∧ W.S.Nonempty ∧ ⊤ ∉ W.S ∧
  (∀ j, W.g j ≠ 0 ∧ ∀ v ∉ W.S, v.valuation (W.g j) = 1) ∧ (∀ e : Fin W.ρ → ℤ, ∏ j, W.g j ^ e j = 1 → e = 0) ∧
  ∀ t j, IsCompatibleAtPrimePowerLevels W.l (fun n => W.q ^ n - 1) (W.s t j)
def HypT (p : ℕ) [Fact p.Prime] : Prop := ∀ (K : IntermediateField K₀ (HE.Cl K₀)) (k : Type) [Field k] [Finite k] [Algebra k K] (d : ℕ),
  FiniteDimensional K₀ K → B.IsFunField k K → Nat.card k = W.q ^ d → ∀ S : Set (ValuationSubring K), S.Finite →
  (∀ v ∉ S, v.comap (algebraMap K₀ K) ∉ W.S) → ∀ om : TeichmullerMapData k p, IsAdditiveModMaximalIdeal om → ∀ (n : ℕ) (e : Fin n → Fin W.τ) (ξ : Fin n → Option k),
  2 ≤ n → Function.Injective e → none ∈ Set.range ξ → (∀ w c, ξ w = some c → c ^ W.q = c) →
  Mob (W.ξ ∘ e) (fun w => (ξ w).map fun c => ((algebraMap k K c : K) : HE.Cl K₀)) → ∃ r M i₀ : ℕ, 1 ≤ M ∧ ∀ i, i₀ ≤ i →
    ∀ a : Fin n → ZMod (W.q ^ W.l ^ i - 1), ∑ w, a w = 0 → (∀ w, W.M₀ ∣ (a w).val) →
    let ν := (Nat.card k ^ W.l ^ i - 1) / (W.q ^ W.l ^ i - 1)
    MatchedCharacterSumRoots k om {v | ∃ w, v.valuation (lin k (ξ w)) ≠ 1} ((∏ w, lin k (ξ w) ^ (a w).val) ^ ν) S
      ((∏ j, algebraMap K₀ K (W.g j) ^ (∑ w, a w * W.s (e w) j (W.l ^ i)).val) ^ ν) (Nat.card k ^ W.l ^ i) r M
def HTw (P : ∀ (p : ℕ) (K₀ : Type) [Field K₀] (_ : LinePointClassData K₀), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ka K₀ : Type) [Field ka] [Finite ka] [CharP ka p]
  [Field K₀] [Algebra ka K₀], B.IsFunField ka K₀ → ∀ W : LinePointClassData K₀, W.IsAdmissiblePointClassData p → HypT W p → P p K₀ W
def ExponentDifferenceShape (t t' : Fin W.τ) (la : ∀ n, ZMod n) (N : ℕ) (H : Fin W.ρ → ℤ) : Prop := ∀ i j,
  (N : ZMod (W.q ^ W.l ^ i - 1)) * (W.s t j (W.l ^ i) - W.s t' j (W.l ^ i)) = (W.q : ZMod (W.q ^ W.l ^ i - 1)) ^ (la (W.l ^ i)).val * (H j : ZMod (W.q ^ W.l ^ i - 1))
def ExponentDifferenceShapeExists : Prop := HTw fun _ _ _ W => 4 ≤ W.τ → ∀ t t', t ≠ t' → ∃ la N H, IsCompatibleAtPrimePowerLevels W.l (fun n => n) la ∧ 1 ≤ N ∧ H ≠ 0 ∧ ExponentDifferenceShape W t t' la N H
def ATc (la : ∀ n, ZMod n) (N : ℕ) (H : Fin W.τ → Fin W.ρ → ℤ) : Prop :=
  IsCompatibleAtPrimePowerLevels W.l (fun n => n) la ∧ 1 ≤ N ∧ Function.Injective H ∧ ∀ t t', ExponentDifferenceShape W t t' la N (H t - H t')
def ExponentLimitExistsStatement : Prop := HTw fun _ _ _ W => 4 ≤ W.τ → ∃ la N H, ATc W la N H
def ExponentDifferenceReduction : Prop := ExponentDifferenceShapeExists → ExponentLimitExistsStatement


end CharacterSumRootsModLevel
end G
end PadicSections
