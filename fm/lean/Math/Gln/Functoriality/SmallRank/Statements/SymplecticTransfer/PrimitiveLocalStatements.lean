import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ) (𝔣 : Fam n v)
def HeisLoc : Prop := ∀ x (Φ Φ' : SchwartzBruhatSpace n v) a, Φ'.1 = localHeisenbergAction ψ a Φ.1 →
  (M.ω x Φ').1 = localHeisenbergAction ψ (a ᵥ* ((M.pr x)⁻¹).val) (M.ω x Φ).1
def Can (x : M.G) : Prop := ∃ y, IsNilpotent ((M.pr y).val - 1) ∧ x = y * y
def can (u : Sp n (Fv F v)) : M.G := Classical.epsilon fun x => M.pr x = u ∧ Can M x
def IsGam (x : M.G) (c : ℂ) : Prop := ∃ a, (x = M.mt a ∧ c = M.γψ a.val.det) ∨
  (x = M.zz * M.mt a ∧ c = -M.γψ a.val.det)
def StTop : Prop := ∃ τ : TopologicalSpace M.G, @IsTopologicalGroup M.G τ _ ∧ @T2Space _ τ ∧
  @SecondCountableTopology _ τ ∧ @Topology.IsOpenEmbedding _ _ _ τ M.s ∧
  @IsLocalHomeomorph _ _ τ _ M.pr
def StLift : Prop := M.zz ≠ 1 ∧
  (∀ u : Sp n (Fv F v), IsNilpotent (u.val - 1) → ∃! x, M.pr x = u ∧ Can M x) ∧
  (∀ x y, Can M x → Can M (y * x * y⁻¹)) ∧ (∀ b, Can M (M.nt b)) ∧
  (∀ lam : Fin n → ℤ, (∀ u ∈ localUnipotentRadicalSp v lam, ∀ u' ∈ localUnipotentRadicalSp v lam, can M (u * u') = can M u * can M u') ∧
    {k : M.K' | k.1 ∈ localUnipotentRadicalSp v lam → can M k.1 = M.s k} ∈ nhds (1 : M.K')) ∧
  (∀ x c c', IsGam M x c → IsGam M x c' → c = c') ∧
  (∀ x y c c', IsGam M x c → IsGam M y c' → IsGam M (x * y) (c * c')) ∧
  (∀ x a, Can M x → M.pr x = mS a → IsGam M x 1) ∧
  {k : M.K' | ∀ a, k.1 = mS a → IsGam M (M.s k) 1} ∈ nhds (1 : M.K') ∧
  (∀ w y c a', IsSignedPermutation v (M.pr w) → IsGam M y c → M.pr (w * y * w⁻¹) = mS a' → IsGam M (w * y * w⁻¹) c) ∧
  (OddUnram v ψ → ∀ k : M.K', IsNilpotent (k.1.val - 1) → Can M (M.s k))
def StMod (n : ℕ) (v : Pl F) : Prop :=
  (∀ (lam l₁ l₂ μ : Fin n → ℤ), ∃ c, IsMod (localUnipotentRadicalSp v lam ⊓ parabolicSp v l₁ ⊓ leviSp v l₂) (mS (tμ n v μ)) c ∧
    (c : ℝ) ^ 2 = ∏ a, ∏ b, if wtL lam b < wtL lam a ∧ wtL l₁ b ≤ wtL l₁ a ∧ wtL l₂ a = wtL l₂ b then
      qv v ^ (-(wtL μ a - wtL μ b) * (if b = a.swap then 2 else 1)) else 1) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (μ : ι → ℤ) (t : GL ι (Fv F v)),
    t.val = diagonal (fun a => (unif v ^ μ a).val) → ∃ c, IsMod (unipotentRadicalGL μ (Fv F v)) t c ∧
      (c : ℝ) = ∏ a, ∏ b, if μ b < μ a then qv v ^ (-(μ a - μ b)) else 1
abbrev Fam.Ch := Fin 𝔣.β.r → ℤ
def Fam.Reg (l : 𝔣.Ch) : Prop := ∀ i j, l i + l j ≠ 0 ∧ (i ≠ j → l i ≠ l j)
def Fam.up (l : 𝔣.Ch) : Fin n → ℤ := fun a => l (𝔣.β.blk a)
def Fam.rhoL (l : 𝔣.Ch) (i : Fin 𝔣.β.r) : ℂ :=
  ((∑ a ∈ Finset.univ.filter fun a => 𝔣.β.blk a ≠ i,
    ((l i - 𝔣.up l a).sign + (l i + 𝔣.up l a).sign) +
    (l i).sign * (Fintype.card (𝔣.β.B i) + 1) : ℤ) : ℂ) / 2
def IsGenuineInducedSection (l : 𝔣.Ch) (z : 𝔣.Z) (f : M.G → 𝔣.Y) : Prop := (∀ x, f (M.zz * x) = -f x) ∧
  (∀ b p x, 𝔣.β.HasLeviComponent b p → (∀ i j, 𝔣.β.blk i ≠ 𝔣.β.blk j → p.val i j = 0) → f (M.mt p * x) =
    (M.γψ p.val.det * ∏ i, (‖(b i).val.det‖ : ℂ) ^ (z i + 𝔣.rhoL l i)) •
      PiTensorProduct.map (fun i => (𝔣.δ i).π (b i)) (f x)) ∧
  (∀ u ∈ localUnipotentRadicalSp v (𝔣.up l), ∀ x, f (can M u * x) = f x) ∧ IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}
def GSp (l : 𝔣.Ch) (z : 𝔣.Z) : Submodule ℂ (M.G → 𝔣.Y) := Submodule.span ℂ {f | IsGenuineInducedSection M 𝔣 l z f}
def IsFlatGenuineSection (l : 𝔣.Ch) (f : 𝔣.Z → M.G → 𝔣.Y) : Prop := (∀ z, IsGenuineInducedSection M 𝔣 l z (f z)) ∧
  ∀ z z' x, M.pr x ∈ Kv n v → f z x = f z' x
def Fam.cof (x : ∀ i, (𝔣.δ i).V) : 𝔣.Y →ₗ[ℂ] ℂ := PiTensorProduct.lift
  ((MultilinearMap.mkPiAlgebra ℂ _ ℂ).compLinearMap fun i => (𝔣.δ i).ip (x i))
abbrev Fam.S (l l' : 𝔣.Ch) : Subgroup (Sp n (Fv F v)) := localUnipotentRadicalSp v (𝔣.up l') ⊓ localUnipotentRadicalSp v (-𝔣.up l)
def IsIntertwiningIntegral (l l' : 𝔣.Ch) (D : ℂ) (f g : M.G → 𝔣.Y) : Prop := ∀ x y,
  Integrable (fun u : 𝔣.S l l' => 𝔣.cof y (f (can M u.1 * x))) (normalizedHaar _ {u | u.1 ∈ Kv n v}) ∧
  D * ∫ u : 𝔣.S l l', 𝔣.cof y (f (can M u.1 * x)) ∂normalizedHaar _ {u | u.1 ∈ Kv n v} = 𝔣.cof y (g x)
def Fam.Far (l l' : 𝔣.Ch) (X : ℝ) (z : 𝔣.Z) : Prop := ∀ a b, wtL l b < wtL l a → wtL l' a < wtL l' b →
  X ≤ (wtL z a - wtL z b).re
def IsRationalIntertwiner (l l' : 𝔣.Ch) (D : 𝔣.Z → ℂ) (A : 𝔣.Z → (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y)) : Prop :=
  LocalFactorsTheory.Laurent (qv v) D ∧ NonzeroOnDiagonalLines D ∧
  (∀ z f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l' z (A z f) ∧ ∀ x, A z (rt x f) = rt x (A z f)) ∧
  (∀ f, IsFlatGenuineSection M 𝔣 l f → ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Y),
    (∀ j, LocalFactorsTheory.Laurent (qv v) (ρ j) ∧ IsFlatGenuineSection M 𝔣 l' (f' j)) ∧ ∀ z, A z (f z) = ∑ j, ρ j z • f' j z) ∧
  ∃ X : ℝ, ∀ z, 𝔣.Far l l' X z → ∀ f, IsGenuineInducedSection M 𝔣 l z f → IsIntertwiningIntegral M 𝔣 l l' (D z) f (A z f)
def Fam.Adj (i j : Fin 𝔣.β.r) (l l' : 𝔣.Ch) : Prop := 𝔣.Reg l ∧ 𝔣.Reg l' ∧
  (∀ a b, l a < l b ↔ l' a < l' b) ∧ (0 < l i + l j ↔ l' i + l' j < 0) ∧
  ∀ a b, s(a, b) ≠ s(i, j) → (0 < l a + l b ↔ 0 < l' a + l' b)
def Fam.l0 (du : Bool) : 𝔣.Ch := fun i => if du then -((i : ℤ) + 1) else (𝔣.β.r : ℤ) - i
def toG (du : Bool) (f : M.G → 𝔣.Fn) : M.G → 𝔣.Y := fun x => f (if du then w0 M * x else x) 1
def StStage : Prop := (∀ y : 𝔣.Y, (∀ x, 𝔣.cof x y = 0) → y = 0) ∧ ∀ du,
  (∀ z, (∀ f, IsInducedSection M 𝔣 du z f → IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z (toG M 𝔣 du f)) ∧
    ∀ g, IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z g → ∃! f, IsInducedSection M 𝔣 du z f ∧ toG M 𝔣 du f = g) ∧
  ∀ f, (∀ z, IsInducedSection M 𝔣 du z (f z)) → (FlatSec M 𝔣 du f ↔ IsFlatGenuineSection M 𝔣 (𝔣.l0 du) fun z => toG M 𝔣 du (f z))
def StIrrG : Prop := ∀ l, 𝔣.Reg l → ∃ G : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) G ∧ G ≠ 0 ∧ ∀ z, G z ≠ 0 →
  (∀ T : (M.G → 𝔣.Y) →ₗ[ℂ] (M.G → 𝔣.Y), (∀ f, IsGenuineInducedSection M 𝔣 l z f → IsGenuineInducedSection M 𝔣 l z (T f) ∧
    ∀ x, T (rt x f) = rt x (T f)) → ∃ c : ℂ, ∀ f, IsGenuineInducedSection M 𝔣 l z f → T f = c • f) ∧
  ((∀ i, (z i).re = 0) → ∀ W ≤ GSp M 𝔣 l z, IsRightInvariantSpace W → W = ⊥ ∨ W = GSp M 𝔣 l z)
def StRank1 : Prop := ∀ i j l l', 𝔣.Adj i j l l' → ∃ D A, IsRationalIntertwiner M 𝔣 l l' D A ∧
  ∀ z z' : 𝔣.Z, z i + z j = z' i + z' j → D z = D z' ∧
    ∀ f, IsFlatGenuineSection M 𝔣 l f → ∀ x, M.pr x ∈ Kv n v → A z (f z) x = A z' (f z') x
def StMu : Prop := ∀ i j l l' D A D' A', 𝔣.Adj i j l l' → IsRationalIntertwiner M 𝔣 l l' D A → IsRationalIntertwiner M 𝔣 l' l D' A' →
  ∃ a : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) a ∧ NonzeroOnDiagonalLines a ∧ ∀ z f, IsGenuineInducedSection M 𝔣 l z f → A' z (A z f) = a z • f
def StFact : Prop := ∀ du, ∃ (N : ℕ) (l : ℕ → 𝔣.Ch) (e : Fin N ≃ {p : Fin 𝔣.β.r × Fin 𝔣.β.r // p.1 ≤ p.2}),
  l 0 = 𝔣.l0 du ∧ l N = 𝔣.l0 (!du) ∧ (∀ k : Fin N, 𝔣.Adj (e k).1.1 (e k).1.2 (l k) (l (k + 1))) ∧
  ∃ X : ℝ, ∀ z, 𝔣.Far (l 0) (l N) X z → ∀ (D : ℕ → ℂ) (f : ℕ → M.G → 𝔣.Y),
    (∀ k ≤ N, IsGenuineInducedSection M 𝔣 (l k) z (f k)) → (∀ k < N, IsIntertwiningIntegral M 𝔣 (l k) (l (k + 1)) (D k) (f k) (f (k + 1))) →
    IsIntertwiningIntegral M 𝔣 (l 0) (l N) (∏ k ∈ Finset.range N, D k) (f 0) (f N)
def WhittakerIntertwiningConvergence : Prop := ∀ Λ, 𝔣.Jac ψ Λ → ∀ du, ∃ (c : ℂ) (X : ℝ), c ≠ 0 ∧ (du = false → c = 1) ∧ ∀ z : 𝔣.Z,
  (∀ i, X < (if du then -1 else 1) * (z i).re) → ∀ (D : ℂ) f g, IsInducedSection M 𝔣 du z f → IsInducedSection M 𝔣 (!du) z g →
  IsIntertwiningIntegral M 𝔣 (𝔣.l0 du) (𝔣.l0 (!du)) D (toG M 𝔣 du f) (toG M 𝔣 (!du) g) → ∀ x a,
    Integrable (fun b => Λ z (rt a (f ((w0 M)⁻¹ * M.nt b * x)))) (volU n v) ∧
    D * ∫ b, Λ z (rt a (f ((w0 M)⁻¹ * M.nt b * x))) ∂volU n v = c * Λ z (rt a (g x))
def MetaplecticBasicProperties : Prop := StTop M ∧ StLift M ∧ StMod n v ∧ ∀ 𝔣 : Fam n v, StStage M 𝔣
end loc
def ForAllPrimitiveFamilies (Q : ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (ψ : AddChar (Fv F v) Circle),
    Mp n v ψ → Fam n v → Prop) : Prop :=
  ForAllPlaces fun F _ _ n v ψ M => PrimitiveLocalInputs v n → MetaplecticBasicProperties M → ∀ 𝔣, InAdm 𝔣 → Q F n v ψ M 𝔣
def GeometricObligation : Prop := InGeo
def T5Base : Prop := ForAllPlaces fun _ _ _ _ _ _ M => HeisLoc M → MetaplecticBasicProperties M
def T5ExpGL : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ _ _ 𝔣 => InExpGL 𝔣
def T5ExpG : Prop := ForAllPlaces fun F _ _ n v _ _ => PrimitiveLocalInputs v n → StMod n v →
  ∀ (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) θ, SubInd v 𝒲 θ → JacquetExponentBoundSp 𝒲 θ
def IrreducibilityObligation : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ _ M 𝔣 => StIrrG M 𝔣 ∧ InIrr M 𝔣
def T5Rank1 : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ _ M 𝔣 => StRank1 M 𝔣
def T5Fact : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ _ M 𝔣 => StFact M 𝔣
def WhittakerOfRankOneFactorization : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ ψ M 𝔣 => SecAll M → InExpGL 𝔣 → WhittakerBoundGL 𝔣 ψ → StRank1 M 𝔣 →
  StFact M 𝔣 → WhittakerIntertwiningConvergence M 𝔣
def IntertwinerInversionObligation : Prop := ForAllPrimitiveFamilies fun _ _ _ _ _ ψ M 𝔣 => SecAll M → InJac 𝔣 ψ → StIrrG M 𝔣 → StRank1 M 𝔣 →
  StFact M 𝔣 → WhittakerIntertwiningConvergence M 𝔣 → StMu M 𝔣 ∧ InRat M 𝔣 ∧ InInv2 M 𝔣
def GindikinKarpelevichOfRankOne : Prop := ForAllPrimitiveFamilies fun _ _ _ n _ ψ M 𝔣 => SecAll M → InSchurBd n → InSchurDual n → InJac 𝔣 ψ →
  CasselmanShalikaGL 𝔣 ψ → StRank1 M 𝔣 → StFact M 𝔣 → WhittakerIntertwiningConvergence M 𝔣 → GindikinKarpelevichFactorisation M 𝔣
theorem inputsLoc_of (s : SectionObligation) (mt : MatrixObligation) (b : T5Base) (e1 : T5ExpGL) (e2 : T5ExpG) (ir : IrreducibilityObligation)
    (r1 : T5Rank1) (fa : T5Fact) (wh : WhittakerOfRankOneFactorization) (iv : IntertwinerInversionObligation) (gk : GindikinKarpelevichOfRankOne)
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (hn : 1 ≤ n)
    (hH : InHeis ψ n) (I : InputsLoc5 ψ m σ0 ℒ M) : InputsLoc ψ m σ0 ℒ M := by
  obtain ⟨h1, h2, h3, ck, cs, L⟩ := I
  have B : ∀ v, MetaplecticBasicProperties (M v) := fun v =>
    b F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) (L v).1 (hH M v)
  refine ⟨h1, h2, h3, fun σ 𝒲 hσ h𝒲 v => ?_, cs, fun v => ⟨(L v).1, fun 𝔣 => ?_⟩⟩
  · obtain ⟨θ, hθ, h⟩ := ck σ 𝒲 hσ h𝒲 v
    exact ⟨θ, hθ, e2 F n v.1 _ (M v) hn (ψ.loc_cont v) (ψ.ne v) (L v).1 (L v).2.1 (B v).2.2.1 _ θ h⟩
  · obtain ⟨iw, i5, L'⟩ := L v
    obtain ⟨ja, ad, ki, cg, su⟩ := L' 𝔣
    have c := ψ.loc_cont v
    have ne := ψ.ne v
    have se := s F n v.1 _ (M v) hn c ne iw
    have ma := mt F n v.1 _ (M v) hn c ne iw se
    have e1 := e1 F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad
    have ir := ir F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad
    have r1 := r1 F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad
    have fa := fa F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad
    have wh := wh F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad se e1 (ma.2 𝔣).2 r1 fa
    have iv := iv F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad se ja ir.1 r1 fa wh
    exact ⟨ja, ad, e1, ki, cg, iv.2.1, iv.2.2, ir.2, su,
      gk F n v.1 _ (M v) hn c ne iw i5 (B v) 𝔣 ad se h2 h3 ja cg r1 fa wh⟩
end SymplecticTransfer
