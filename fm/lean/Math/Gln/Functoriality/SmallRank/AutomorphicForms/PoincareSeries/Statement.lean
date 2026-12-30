import Mathlib
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
abbrev Pl := HeightOneSpectrum (𝓞 F)
abbrev Fv (v : Pl F) := v.adicCompletion F
variable (S0 : Finset (Pl F)) (n : ℕ)
abbrev SIntegerRing : Subalgebra (𝓞 F) F := (S0 : Set (Pl F)).integer F
abbrev Rn := (InfinitePlace F → Fin n → ℝ) × ((v : S0) → Fin n → Fv F v)
abbrev Mat (R : Type) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R
abbrev Sp (R : Type) [CommRing R] := Matrix.symplecticGroup (Fin n) R
abbrev GS := (v : S0) → Sp n (Fv F v)
abbrev SAdicSymplecticGroup := (InfinitePlace F → Sp n ℝ) × GS F S0 n
abbrev SAdicGeneralLinearGroup := (InfinitePlace F → GL (Fin n) ℝ) × ((v : S0) → GL (Fin n) (Fv F v))
variable {F S0 n}
def re (w : InfinitePlace F) : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
def toV (v : Pl F) : F →+* Fv F v := algebraMap F (Fv F v)
def finitePlaceNormalisedAbs (v : Pl F) (x : F) : ℝ := ‖toV v x‖
def absR (S0 : Finset (Pl F)) (x : F) : ℝ := (∏ w : InfinitePlace F, w x) * ∏ v ∈ S0, finitePlaceNormalisedAbs v x
def finiteAbsAway (S0 : Finset (Pl F)) (x : F) : ℝ := ∏ᶠ v : {v : Pl F // v ∉ S0}, finitePlaceNormalisedAbs v.1 x
def PrimeTo (S0 : Finset (Pl F)) (D : 𝓞 F) : Prop := D ≠ 0 ∧ ∀ v ∈ S0, D ∉ v.asIdeal
def Balanced (S0 : Finset (Pl F)) (C0 : ℝ) (D : 𝓞 F) : Prop := PrimeTo S0 D ∧ ∀ w : InfinitePlace F,
  C0⁻¹ * absR S0 (D : F) ^ (1 / (Module.finrank ℚ F : ℝ)) ≤ w (D : F) ∧
  w (D : F) ≤ C0 * absR S0 (D : F) ^ (1 / (Module.finrank ℚ F : ℝ))
def HasBalancedUnitMultiples (S0 : Finset (Pl F)) (C0 : ℝ) : Prop :=
  1 ≤ C0 ∧ ∀ D, PrimeTo S0 D → ∃ η : (𝓞 F)ˣ, Balanced S0 C0 (η * D)
def emb (S0 : Finset (Pl F)) (r : Fin n → F) : Rn F S0 n :=
  (fun w i => re w (r i), fun v i => toV v.1 (r i))
def nrm (𝔞 : Ideal (SIntegerRing F S0)) : ℝ := Nat.card (SIntegerRing F S0 ⧸ 𝔞)
def InInv (𝔮 : Ideal (SIntegerRing F S0)) (y : Fin n → F) : Prop :=
  ∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing F S0
def den (S0 : Finset (Pl F)) (β : Matrix (Fin n) (Fin n) F) : Ideal (SIntegerRing F S0) where
  carrier := {a | ∀ i j, (a : F) * β i j ∈ SIntegerRing F S0}
  zero_mem' := by intro i j; simp
  add_mem' := by
    intro a b ha hb i j; simpa [add_mul] using (SIntegerRing F S0).add_mem (ha i j) (hb i j)
  smul_mem' := by
    intro c a ha i j; simpa [mul_assoc] using (SIntegerRing F S0).mul_mem c.2 (ha i j)
def per (φ : (Fin n → SIntegerRing F S0) → ℂ) : Ideal (SIntegerRing F S0) where
  carrier := {a | ∀ z z', φ (z + a • z') = φ z}
  zero_mem' := by intro z z'; simp
  add_mem' := by
    intro a b ha hb z z'; rw [add_smul, ← add_assoc, hb, ha]
  smul_mem' := by
    intro c a ha z z'; rw [smul_eq_mul, mul_comm, mul_smul, ha]
def hatInt (φ : (Fin n → SIntegerRing F S0) → ℂ) : ℂ :=
  (Nat.card (Fin n → SIntegerRing F S0 ⧸ per φ) : ℂ)⁻¹ *
    ∑ᶠ z : Fin n → SIntegerRing F S0 ⧸ per φ, φ (fun i => Quotient.out (z i))
def matrixEntrySupNorm {m k R : Type} [Fintype m] [Fintype k] [NormedRing R] (A : Matrix m k R) : ℝ :=
  ‖(fun i j => A i j : m → k → R)‖
def ht (g : SAdicSymplecticGroup F S0 n) : ℝ :=
  ⨆ w, max (matrixEntrySupNorm (g.1 w : Mat n ℝ)) (matrixEntrySupNorm (((g.1 w)⁻¹ : Sp n ℝ) : Mat n ℝ))
def InBoundedRegion (ω0 : S0 → ℝ) (Λ : ℝ) (x : Rn F S0 n) : Prop := ‖x.1‖ ≤ Λ ∧ ∀ v, ‖x.2 v‖ ≤ ω0 v
def Adm (𝒦 : Set (GS F S0 n)) (Λ : ℝ) (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : Prop :=
  g.2 ∈ 𝒦 ∧ 0 < u ∧ 2 ≤ Λ ∧ ht g ≤ Λ ∧ u ≤ Λ ∧ u⁻¹ ≤ Λ

def PoincareCoefficientBounds (c : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ) (C0 : ℝ) (K : ℕ) (ς b'' M : ℝ)
    (𝒦 : Set (GS F S0 n)) (C C2 C3 : ℝ) (ω0 : S0 → ℝ) : Prop :=
  (∀ r g u, g.2 ∈ 𝒦 → 0 < u → c r g u ≠ 0 → ∀ v, ‖(emb S0 r).2 v‖ ≤ ω0 v) ∧
  ∀ D ν : 𝓞 F, Balanced S0 C0 D → PrimeTo S0 ν → absR S0 (ν : F) ≤ absR S0 (D : F) →
  ∀ Y : ℝ, 1 ≤ Y →
  ∃ (Θ : Finset (AddChar (Fin n → SIntegerRing F S0) ℂ))
    (G : AddChar (Fin n → SIntegerRing F S0) ℂ → Rn F S0 n → SAdicSymplecticGroup F S0 n → ℝ → ℂ),
    (∀ θ ∈ Θ, ContinuousOn (fun p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ => G θ p.1 p.2.1 p.2.2)
        {p | p.2.1.2 ∈ 𝒦 ∧ 0 < p.2.2}) ∧
    (∀ θ ∈ Θ, ∀ xS g u, g.2 ∈ 𝒦 → 0 < u → ContDiff ℝ K (fun x => G θ (x, xS) g u)) ∧
    (∀ Λ g u, Adm 𝒦 Λ g u → ∀ ζ : Fin n → SIntegerRing F S0,
        InBoundedRegion ω0 Λ (emb S0 fun i => (ζ i : F) / D) →
        ‖c (fun i => (ζ i : F) / D) g u - ∑ θ ∈ Θ, θ ζ * G θ (emb S0 fun i => (ζ i : F) / D) g u‖
          ≤ C * Λ ^ M * (absR S0 (D : F) ^ b'' * (Y ^ (-ς / 2) + absR S0 (D : F) ^ (-ς)))) ∧
    (∀ Λ g u, Adm 𝒦 Λ g u → ∃ B : AddChar (Fin n → SIntegerRing F S0) ℂ → ℝ,
        (∀ θ ∈ Θ, ∀ k ≤ K, ∀ x, InBoundedRegion ω0 Λ x →
          ‖iteratedFDeriv ℝ k (fun x' => G θ (x', x.2) g u) x.1‖ ≤ B θ) ∧
        ∑ θ ∈ Θ, B θ ≤ C * Λ ^ M * absR S0 (D : F) ^ b'') ∧
    (∀ θ ∈ Θ, ∃ β : Matrix (Fin n) (Fin n) F, β.IsSymm ∧ nrm (den S0 β) ≤ C2 * Y ∧
        per θ ∣ den S0 ((ν : F) • β)) ∧
    (∀ θ ∈ Θ, ∀ x : Rn F S0 n, ∀ t, ∀ g u, g.2 ∈ 𝒦 → 0 < u → (∀ v, ‖x.2 v‖ ≤ ω0 v) →
        (∀ v, ‖t v‖ ≤ (C3 * Y)⁻¹) → G θ (x.1, x.2 + t) g u = G θ x g u)

def PoincareCoefficientExtension (c : (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ) (M : ℝ) : Prop :=
  ∃ Cf : Rn F S0 n → SAdicSymplecticGroup F S0 n → ℝ → ℂ,
    ContinuousOn (fun p : Rn F S0 n × SAdicSymplecticGroup F S0 n × ℝ => Cf p.1 p.2.1 p.2.2) {p | 0 < p.2.2} ∧
    (∀ r g u, 0 < u → Cf (emb S0 r) g u = c r g u) ∧
    ∀ 𝒦, IsCompact 𝒦 → ∃ C : ℝ, ∀ x g u, g.2 ∈ 𝒦 → 0 < u →
      ‖Cf x g u‖ ≤ C * (2 + ‖x.1‖ + ht g + u + u⁻¹) ^ M



section mats
variable {R : Type} [Field R]
def siegelLeviBlockMatrix (a : GL (Fin n) R) : Mat n R := fromBlocks a.val 0 0 (a⁻¹).valᵀ
def siegelUnipotentMatrix (b : Matrix (Fin n) (Fin n) R) : Mat n R := fromBlocks 1 b 0 1
def scalarLeviMatrix (n : ℕ) (R : Type) [Field R] (T : ℕ) : Mat n R :=
  fromBlocks ((T : R) • 1) 0 0 ((T : R)⁻¹ • 1)
def UpperUni (ν : Matrix (Fin n) (Fin n) R) : Prop := (∀ i, ν i i = 1) ∧ ∀ i j, j < i → ν i j = 0
def MemMaximalUnipotent (x : Mat n R) : Prop :=
  ∃ (ν : GL (Fin n) R) (b : Matrix (Fin n) (Fin n) R), UpperUni ν.val ∧ b.IsSymm ∧ x = siegelLeviBlockMatrix ν * siegelUnipotentMatrix b
def IsDiag' (t : GL (Fin n) R) : Prop := ∀ i j, i ≠ j → t.val i j = 0
end mats
def InRealMaxCompactSp (k : Mat n ℝ) : Prop := k ∈ Sp n ℝ ∧ k * kᵀ = 1
def InLocalMaxCompactSp {v : Pl F} (k : Mat n (Fv F v)) : Prop := k ∈ Sp n (Fv F v) ∧ ∀ i j, ‖k i j‖ ≤ 1
def pl (g : Mat n F) (σ : Fin n → Fin n ⊕ Fin n) : F := (Matrix.of fun i j => g (Sum.inr i) (σ j)).det
def nc (σ : Fin n → Fin n ⊕ Fin n) : ℤ := (Finset.univ.filter fun j => (σ j).isLeft).card
def hH (g : Mat n F) : ℝ := ∏ w : InfinitePlace F, ⨆ σ, w (pl g σ)
def hδ (g : Mat n F) : ℝ := ∏ w : InfinitePlace F, w g.toBlocks₂₁.det
def hA (g : Mat n F) (T : ℕ) : ℝ := ∏ w : InfinitePlace F, ⨆ σ, w (pl g σ) * (T : ℝ) ^ (2 * nc σ)
def hB (g : Mat n F) (T : ℕ) : ℝ :=
  ∏ w : InfinitePlace F, ⨆ σ, w (pl g σ) * (T : ℝ) ^ (2 * nc σ - 2 * n)
def betaOf (g : Mat n F) : Matrix (Fin n) (Fin n) F := g.toBlocks₂₁⁻¹ * g.toBlocks₂₂
structure Frames (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) where
  ι : Type
  [fin : Finite ι]
  cls : ι → Pl F → GL (Fin n) F
  cls_fin : ∀ i, {v | cls i v ≠ 1}.Finite
  cls_S0 : ∀ i, ∀ v ∈ S0, cls i v = 1
  Lag : Type
  g : Lag → Mat n F
  mem : ∀ L, g L ∈ Sp n F
  cl : Lag → ι
  frame : ∀ L v, ∃ (b : Matrix (Fin n) (Fin n) F) (k : Mat n F), b.IsSymm ∧ InLocalMaxCompactSp (k.map (toV v)) ∧
    g L = siegelUnipotentMatrix b * siegelLeviBlockMatrix (cls (cl L) v) * k
  bij : ∀ γ ∈ Sp n F, ∃! L, ∃ a : GL (Fin n) F, γ.toRows₂ = a.val * (g L).toRows₂
  X : Lag
  gX : g X = 1
def IsSiegelLeviPart (gL : Mat n F) (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (a : SAdicGeneralLinearGroup F S0 n) : Prop :=
  (∀ w, ∃ b k, b.IsSymm ∧ InRealMaxCompactSp k ∧ gL.map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val = siegelUnipotentMatrix b * siegelLeviBlockMatrix (a.1 w) * k) ∧
  ∀ v : S0, ∃ b k, b.IsSymm ∧ InLocalMaxCompactSp k ∧
    gL.map (toV v.1) * scalarLeviMatrix n _ T * (g.2 v).val = siegelUnipotentMatrix b * siegelLeviBlockMatrix (a.2 v) * k
def hT (a : SAdicGeneralLinearGroup F S0 n) : ℝ :=
  ((∏ w, |(a.1 w).val.det|) * ∏ v, ‖(a.2 v).val.det‖)⁻¹
def br (y : Fin n → F) (a : SAdicGeneralLinearGroup F S0 n) : ℝ :=
  ∏ w, (1 + ‖(fun i => re w (y i)) ᵥ* (a.1 w).val‖)
def IsPrimeToPlaces (S0 : Finset (Pl F)) (T : ℕ) : Prop := PrimeTo S0 (T : 𝓞 F)
def hQ (gL : Mat n F) (T : ℕ) (𝔮 : Ideal (SIntegerRing F S0)) (g : SAdicSymplecticGroup F S0 n) : ℝ :=
  hH gL * absR S0 (T : F) * nrm 𝔮 * ht g
def LeviPartRealBound (𝓕 : Frames F S0 n) : Prop := ∃ C : ℝ, ∀ L T (g : SAdicSymplecticGroup F S0 n) a, IsPrimeToPlaces S0 T →
  IsSiegelLeviPart (𝓕.g L) T g a → ∀ w, matrixEntrySupNorm (a.1 w).val ≤ C * (hH (𝓕.g L) * T * ht g) ∧
    matrixEntrySupNorm ((a.1 w)⁻¹).val ≤ C * (hH (𝓕.g L) * T * ht g)
def FrameHeightCountBound (𝓕 : Frames F S0 n) (C1 : ℝ) : Prop := ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
  {L | hH (𝓕.g L) ≤ Y}.Finite ∧ (Set.ncard {L | hH (𝓕.g L) ≤ Y} : ℝ) ≤ C * Y ^ C1

def lastBasisVector (n : ℕ) (R : Type) [Field R] : Fin n → R := fun i => if (i : ℕ) + 1 = n then 1 else 0
def CellCoefficientProperties (𝓕 : Frames F S0 n) (c : 𝓕.Lag → ℕ → (Fin n → F) → SAdicSymplecticGroup F S0 n → ℝ → ℂ) (sg : ℤ)
    (ς b : ℝ) : Prop :=
  (∀ L T y, IsPrimeToPlaces S0 T → y ≠ 0 →
    ContinuousOn (fun p : SAdicSymplecticGroup F S0 n × ℝ => c L T y p.1 p.2) {p | 0 < p.2}) ∧
  ∀ 𝒦 : Set (GS F S0 n), IsCompact 𝒦 →
    (∃ ρ : ℝ, 1 ≤ ρ ∧ ∀ L T y (g : SAdicSymplecticGroup F S0 n) u, IsPrimeToPlaces S0 T → y ≠ 0 → g.2 ∈ 𝒦 → 0 < u →
      c L T y g u ≠ 0 → ∀ v, ρ⁻¹ ≤ ‖(emb S0 y).2 v‖ ∧ ‖(emb S0 y).2 v‖ ≤ ρ) ∧
    ∀ A' : ℝ, 0 ≤ A' → ∃ C : ℝ, ∀ L T y (g : SAdicSymplecticGroup F S0 n) u a 𝔮, IsPrimeToPlaces S0 T → y ≠ 0 → g.2 ∈ 𝒦 →
      0 < u → IsSiegelLeviPart (𝓕.g L) T g a → 𝔮 ≠ ⊥ → InInv 𝔮 y →
      ‖c L T y g u‖ ≤ C * ((u * (absR S0 (T : F) ^ n)⁻¹) ^ sg / hT a) ^ ς *
        hQ (𝓕.g L) T 𝔮 g ^ b * br y a ^ (-A')
def FrameSumBoundOnCompacts (𝓕 : Frames F S0 n) (bs : ℝ) : Prop :=
  ∀ 𝒦 : Set (GS F S0 n), IsCompact 𝒦 → ∀ ρ : ℝ, ∃ C : ℝ, ∀ L T (g : SAdicSymplecticGroup F S0 n) a 𝔮,
    IsPrimeToPlaces S0 T → g.2 ∈ 𝒦 → IsSiegelLeviPart (𝓕.g L) T g a → 𝔮 ≠ ⊥ → ∀ s : Finset (Fin n → F),
    (∀ y ∈ s, InInv 𝔮 y ∧ ∀ v, ‖(emb S0 y).2 v‖ ≤ ρ) →
    ∑ y ∈ s, br y a ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) ≤ C * hQ (𝓕.g L) T 𝔮 g ^ bs
def W1 (𝓕 : Frames F S0 n) (W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ) (b1 : ℝ) : Prop :=
  ∃ (Cv : Pl F → ℝ) (C : ℝ), {v | Cv v ≠ 1}.Finite ∧
  ∀ L τ a (t : Pl F → Fin n → F),
    (∀ v ∉ S0, ∃ (ν : Matrix (Fin n) (Fin n) F) (κ : GL (Fin n) F), UpperUni ν ∧
      (∀ i j, finitePlaceNormalisedAbs v (κ.val i j) ≤ 1 ∧ finitePlaceNormalisedAbs v ((κ⁻¹).val i j) ≤ 1) ∧
      (a * 𝓕.cls (𝓕.cl L) v).val = ν * diagonal (t v) * κ.val) →
    (W L τ a ≠ 0 → ∀ v ∉ S0, ∀ i j : Fin n, (j : ℕ) = i + 1 → finitePlaceNormalisedAbs v (t v i / t v j) ≤ Cv v) ∧
    ‖W L τ a‖ ≤ C * ∏ᶠ v : {v : Pl F // v ∉ S0},
      ∏ i, max (finitePlaceNormalisedAbs v.1 (t v.1 i)) (finitePlaceNormalisedAbs v.1 (t v.1 i))⁻¹ ^ b1
def RealTorusDecayBound (w : Mat n ℝ → ℂ) (κ : ℝ) : Prop := ContinuousOn w (Sp n ℝ) ∧
  ∀ κ' < κ, ∀ A' : ℝ, ∃ C : ℝ, ∀ x (t : GL (Fin n) ℝ) k, MemMaximalUnipotent x → IsDiag' t → InRealMaxCompactSp k →
    ‖w (x * siegelLeviBlockMatrix t * k)‖ ≤ C * (∏ i : Fin n, |t.val i i| ^ (n - (i : ℕ))) *
      (∏ i, min |t.val i i| |t.val i i|⁻¹ ^ κ') * (1 + ‖lastBasisVector n ℝ ᵥ* t.val‖) ^ (-A')
def LocalWhittakerBound {v : Pl F} (w : Mat n (Fv F v) → ℂ) : Prop := ContinuousOn w (Sp n (Fv F v)) ∧
  ∃ C : ℝ, ∀ x (t : GL (Fin n) (Fv F v)) k, MemMaximalUnipotent x → IsDiag' t → InLocalMaxCompactSp k →
    ‖w (x * siegelLeviBlockMatrix t * k)‖ ≤ C ∧ (w (x * siegelLeviBlockMatrix t * k) ≠ 0 → ∀ i, ‖t.val i i‖ ≤ C ∧ ‖t.val i i‖⁻¹ ≤ C)
def IsReps (Rep : (Fin n → F) → Set (GL (Fin n) F)) : Prop := ∀ y,
  (∀ a ∈ Rep y, lastBasisVector n F ᵥ* a.val = y) ∧ ∀ a : GL (Fin n) F, lastBasisVector n F ᵥ* a.val = y →
    ∃! a', a' ∈ Rep y ∧ ∃ ν, UpperUni ν ∧ a.val = ν * a'.val
def term (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (gL : Mat n F) (WL : ℝ → GL (Fin n) F → ℂ) (sg : ℤ) (ς : ℝ) (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (τ : ℝ)
    (a : GL (Fin n) F) : ℂ :=
  (∏ w, wre w ((siegelLeviBlockMatrix a * gL).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val)) *
  (∏ v, wS v ((siegelLeviBlockMatrix a * gL).map (toV v.1) * scalarLeviMatrix n _ T * (g.2 v).val)) *
  (finiteAbsAway S0 a.val.det : ℂ) ^ (sg * (sg * ς + τ * Complex.I) + 1 + n / 2 : ℂ) * WL τ a
def coeff (𝓕 : Frames F S0 n) (Rep : (Fin n → F) → Set (GL (Fin n) F))
    (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (W : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ) (γ : ℝ → ℂ) (sg : ℤ) (ς : ℝ)
    (L : 𝓕.Lag) (T : ℕ) (y : Fin n → F) (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, Complex.exp ((sg * ς + τ * Complex.I) ^ 2) *
    ((u * (absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (sg * ς + τ * Complex.I : ℂ) * γ τ *
    ∑' a : Rep y, term wre wS (𝓕.g L) (W L) sg ς T g τ a
def exponentBound (n d : ℕ) (b1 : ℝ) : ℝ := n * b1 * (n * d + n + 1) + 2 * n ^ 2 + 2 ^ (n + 1) * n * d + 1

structure Psi (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) where
  α : InfinitePlace F → ℝ
  ψS : (v : S0) → AddChar (Fv F v) Circle
  cont : ∀ v, Continuous (ψS v)
  triv : ∀ q ∈ SIntegerRing F S0, Complex.exp (2 * Real.pi * Complex.I * (∑ w, α w * re w q : ℝ)) *
    ∏ v, (ψS v (toV v.1 q) : ℂ) = 1
def Psi.f (ψ : Psi F S0) (q : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ w, ψ.α w * re w (-q) : ℝ)) *
    ∏ v, (ψ.ψS v (toV v.1 (-q)) : ℂ)
def gaussFourierIntegral (ψ : Psi F S0) (β : Matrix (Fin n) (Fin n) F) (r' : Fin n → F) (N : 𝓞 F)
    (y : Fin n → F) : ℂ :=
  ((absR S0 (N : F) ^ n)⁻¹ : ℝ) * hatInt fun z : Fin n → SIntegerRing F S0 =>
    let x : Fin n → F := fun i => r' i + (N : F) * z i
    ψ.f ((x ᵥ* β) ⬝ᵥ x / 2 + x ⬝ᵥ y)
def WeilRepIndicatorProperties (𝓕 : Frames F S0 n) (Ω : 𝓕.Lag → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) : Prop :=
  ∃ (e0 : 𝓞 F) (C : ℝ), PrimeTo S0 e0 ∧ ∀ N N' : 𝓞 F, PrimeTo S0 N' → N ∣ N' →
    ∀ r' : Fin n → F, (∀ i, (N' : F) * r' i ∈ SIntegerRing F S0) → ∀ L y,
    (Ω L r' N y ≠ 0 → ∀ i, (e0 : F) * N' * y i ∈ SIntegerRing F S0) ∧
    ‖Ω L r' N y‖ ≤ C * (absR S0 (N' : F) / absR S0 (N : F)) ^ (n / 2 : ℝ)
open Classical in
structure Data (𝓕 : Frames F S0 n) (b0 b1 ς κ : ℝ) where
  ψ : Psi F S0
  ψ_cond : ∃ f0 : SIntegerRing F S0, f0 ≠ 0 ∧ ∀ y : F, (∀ z ∈ SIntegerRing F S0, ψ.f (y * z) = 1) → (f0 : F) * y ∈ SIntegerRing F S0
  Rep : (Fin n → F) → Set (GL (Fin n) F)
  hRep : IsReps Rep
  wre : InfinitePlace F → Mat n ℝ → ℂ
  wS : (v : S0) → Mat n (Fv F v) → ℂ
  WA : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ
  WB : 𝓕.Lag → ℝ → GL (Fin n) F → ℂ
  γ : ℝ → ℂ
  w1A : W1 𝓕 WA b1
  w1B : W1 𝓕 WB b1
  contA : ∀ L a, Continuous fun τ => WA L τ a
  contB : ∀ L a, Continuous fun τ => WB L τ a
  realTorusDecay : ∀ w, RealTorusDecayBound (wre w) κ
  w2fin : ∀ v, LocalWhittakerBound (wS v)
  γ_cont : Continuous γ
  γ_growth : ∃ C m : ℝ, ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m
  Ω : 𝓕.Lag → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ
  ΩX : ∀ r' N y, PrimeTo S0 N →
    Ω 𝓕.X r' N y = if ∀ i, (y i - r' i) / (N : F) ∈ SIntegerRing F S0 then 1 else 0
  l43 : WeilRepIndicatorProperties 𝓕 Ω
  ωf : ℕ → ℂ
  ωf_bd : ∀ T, IsPrimeToPlaces S0 T → ωf T ≠ 0 ∧ ‖ωf T‖ ≤ absR S0 (T : F) ^ (n * b0) ∧
    ‖ωf T‖⁻¹ ≤ absR S0 (T : F) ^ (n * b0)
  primeToPlacesIdentity : ∀ T r g u, IsPrimeToPlaces S0 T → r ≠ 0 → 0 < u →
    coeff 𝓕 Rep wre wS WA 1 1 ς 𝓕.X T (fun i => r i / T) g u =
    (absR S0 (T : F) ^ (n * (1 + n / 2) : ℝ) : ℝ) * (ωf T)⁻¹ * coeff 𝓕 Rep wre wS WA 1 1 ς 𝓕.X 1 r g u
  γ0 : ℂ
  ph : 𝓕.Lag → (Fin n → F) → ℂ
  phaseNormEqOne : ∀ L y, ‖ph L y‖ = 1
  AB : ∀ T g u r' N, IsPrimeToPlaces S0 T → 0 < u → PrimeTo S0 N →
    ∑' L, ∑' y : {y : Fin n → F // y ≠ 0}, Ω L r' N y * coeff 𝓕 Rep wre wS WA 1 1 ς L T y g u =
    ∑' L : {L // (𝓕.g L).toBlocks₂₁.det ≠ 0}, ∑' y : {y : Fin n → F // y ≠ 0},
      γ0 * gaussFourierIntegral ψ (betaOf (𝓕.g L)) r' N y * (ph L y *
        (finiteAbsAway S0 (𝓕.g L).toBlocks₂₁.det ^ (-1 / 2 : ℝ) : ℝ) *
        coeff 𝓕 Rep wre wS WB γ (-1) ς L T (-(y.1 ᵥ* (𝓕.g L).toBlocks₂₁ᵀ)) g u)
open Classical in
def Data.c {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ} (𝒟 : Data 𝓕 b0 b1 ς κ) (r : Fin n → F)
    (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  if r = 0 then 0 else coeff 𝓕 𝒟.Rep 𝒟.wre 𝒟.wS 𝒟.WA 1 1 ς 𝓕.X 1 r g u
end AdelicSymplecticBasics
namespace AdelicSymplecticBasics
def PoincareSeriesProperties : Prop :=
  ∀ (n d n0 : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 →
    ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 M : ℝ, ∀ κ ≥ κ0,
      ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
      Module.finrank ℚ F = d → S0.card = n0 → ∀ (𝓕 : Frames F S0 n), LeviPartRealBound 𝓕 →
      ∀ 𝒟 : Data 𝓕 b0 b1 ς κ,
        DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) ∧ PoincareCoefficientExtension 𝒟.c M
def FramesExist : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ), 1 ≤ n →
    ∃ 𝓕 : Frames F S0 n, LeviPartRealBound 𝓕
end AdelicSymplecticBasics
