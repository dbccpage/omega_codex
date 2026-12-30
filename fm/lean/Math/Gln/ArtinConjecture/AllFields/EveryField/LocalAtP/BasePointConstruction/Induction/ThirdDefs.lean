import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Sum.Class
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Part01
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable (O) in
def rootChi (s : Seeds D) (a n M : ℕ) (x : Fin (n + 1)) (g : 𝔾 p) : RootPowerSeriesRing O n :=
  MvPowerSeries.C (chr O (kindOf s (a + x.1) g) (fv D a n M x))

variable (O) in
def rootEntry (s : Seeds D) (Eu : Bool → Bool → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ) (x y : Fin (n + 1))
    (g : 𝔾 p) : RootPowerSeriesRing O n :=
  MvPowerSeries.X (x, y) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) (Eu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) g)) -
    MvPowerSeries.X (y, x) * MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) (Eu (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) (complexConjugation p * g * (complexConjugation p)⁻¹))) *
      rootChi O s a n M x g * rootChi O s a n M y g

variable (O) in
def rootTrivialisingElement (s : Seeds D) (zu zc : Bool → Bool → WildPrime D.K → MvPowerSeries (Fin 2) (ResidueField O)) (a n M : ℕ) (v : WildPrime D.K)
    (x y : Fin (n + 1)) : RootPowerSeriesRing O n :=
  MvPowerSeries.X (x, y) * MvPowerSeries.C (sub2 (fv D a n M x) (fv D a n M y) (zu (decide (a + x.1 < 3 * D.N)) (decide (a + y.1 < 3 * D.N)) v)) -
    MvPowerSeries.X (y, x) * MvPowerSeries.C (sub2 (fv D a n M y) (fv D a n M x) (zc (decide (a + y.1 < 3 * D.N)) (decide (a + x.1 < 3 * D.N)) v))

variable (O) in
def M0 (s : Seeds D) (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) : ℕ := (exists_M (O := O) s h a n).choose

variable (O) in
def RootBound₂ (s : Seeds D) (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) : ℕ :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).sup fun ck => if ck.1 + ck.2 ≤ n then M0 O s h (a + ck.1) ck.2 else 0

theorem M0_le_rootBound (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    M0 O s h a n ≤ RootBound₂ O s h a n := by
  unfold RootBound₂
  have m : ((0 : ℕ), n) ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) := by simp
  have := Finset.le_sup (f := fun ck : ℕ × ℕ => if ck.1 + ck.2 ≤ n then M0 O s h (a + ck.1) ck.2 else 0) m
  simpa using this

theorem Mr_summand_le (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) {a n c k : ℕ}
    (hck : c + k ≤ n) : RootBound₂ O s h (a + c) k ≤ RootBound₂ O s h a n := by
  unfold RootBound₂
  refine Finset.sup_le fun ck hm => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hm
  split_ifs with hc
  · have m : (c + ck.1, ck.2) ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)) := by
      simp only [Finset.mem_product, Finset.mem_range]; omega
    have := Finset.le_sup (f := fun ck : ℕ × ℕ => if ck.1 + ck.2 ≤ n then M0 O s h (a + ck.1) ck.2 else 0) m
    simp only [show c + ck.1 + ck.2 ≤ n by omega, if_true, ← add_assoc] at this
    exact this
  · exact Nat.zero_le _

variable (O) in
def rootCharts (s : Seeds D) (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (v : TamePrime D.K) : Fin (n + 1) → R0 O n :=
  ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose

variable (O) in
def rootPt (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    Pl D Unit n (RootPowerSeriesRing O n) :=
  mkPt D (rootChi O s a n (RootBound₂ O s h a n)) (rootEntry O s (exists_cocycle_conj_local_eq (O := O) s l h).choose a n (RootBound₂ O s h a n))
    (fun v i => MvPowerSeries.C (rootCharts O s h a n v i))
    (rootTrivialisingElement O s (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose a n
      (RootBound₂ O s h a n)) 0

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

variable (O) in
def deformedCharacterImage (s : Seeds D) (a n M : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (R : Type) [CommRing R]
    [Algebra (FirstStepSeriesRing O n T) R] (x : Fin (n + 1)) (g : 𝔾 p) : R :=
  algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n M) T γ x g)

variable (O) in
def familyChart (s : Seeds D) (a n M : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (R : Type) [CommRing R]
    [Algebra (FirstStepSeriesRing O n T) R] (v : TamePrime D.K) : Fin (n + 1) → R :=
  if ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F' then
    Classical.epsilon fun η : Fin (n + 1) → R => ∀ x, deformedCharacterImage O s a n M T γ R x (tau v.1) =
      1 + ∑ i, η i * (deformedCharacterImage O s a n M T γ R x (frob v.1) - 1) ^ i.1
  else 0

def trivializingElement {S : Type} [Ring S] {n : ℕ} (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → S) (v : WildPrime D.K) (x y : Fin (n + 1)) : S :=
  if x < y then z v x y else -zc v y x

variable (O) in
def deformationFamily (s : Seeds D) (a n M : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (R : Type) [CommRing R]
    [Algebra (FirstStepSeriesRing O n T) R] (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) :
    Pl D Unit n (MvPowerSeries (Fin n ⊕ Unit) R) :=
  mkPt D (fun x g => MvPowerSeries.C (deformedCharacterImage O s a n M T γ R x g)) (fun x y g => MvPowerSeries.X (.inr ()) * MvPowerSeries.C (E x y g))
    (fun v i => MvPowerSeries.C (familyChart O s a n M T γ R v i))
    (fun v x y => MvPowerSeries.X (.inr ()) * MvPowerSeries.C (trivializingElement z zc v x y)) (fun j => MvPowerSeries.X (.inl j))

variable (O) in
def quotientSeriesPoint (s : Seeds D) (a n M : ℕ) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (R : Type) [CommRing R]
    [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R)
    (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) : Pl D Unit n (MvPowerSeries Unit (R ⧸ 𝔮)) :=
  mkPt D (fun x g => MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (deformedCharacterImage O s a n M T γ R x g)))
    (fun x y g => MvPowerSeries.X () * MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (E x y g)))
    (fun v i => MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (familyChart O s a n M T γ R v i)))
    (fun v x y => MvPowerSeries.X () * MvPowerSeries.C (Ideal.Quotient.mk 𝔮 (trivializingElement z zc v x y))) 0

variable (O) in
abbrev algebraViaPowerSeriesRing (n : ℕ) (T : Finset D.K.Prime) (R : Type) [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] : Algebra O R :=
  ((algebraMap (FirstStepSeriesRing O n T) R).comp (algebraMap O (FirstStepSeriesRing O n T))).toAlgebra

variable (O) in
abbrev baseAlgebraQuotientPowerSeries (n : ℕ) (T : Finset D.K.Prime) (R : Type) [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R) :
    Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) :=
  (MvPowerSeries.C.comp ((Ideal.Quotient.mk 𝔮).comp ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))).toAlgebra

variable (O) in
abbrev coeffAlgebraQuotientPowerSeries (n : ℕ) (T : Finset D.K.Prime) (R : Type) [CommRing R] [Algebra (FirstStepSeriesRing O n T) R] (𝔮 : Ideal R) :
    Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) :=
  ((MvPowerSeries.C.comp ((Ideal.Quotient.mk 𝔮).comp ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))).comp
    (algebraMap O (R0 O n))).toAlgebra

end ArtinAllFieldsProofs.GrowthAtP
end
end
