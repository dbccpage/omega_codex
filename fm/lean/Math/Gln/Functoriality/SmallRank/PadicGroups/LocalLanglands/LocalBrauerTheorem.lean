import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.BrauerInduction
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HighlyRamifiedCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open scoped NumberField Classical Topology Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.X IsDedekindDomain NumberField Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.sl
theorem brauerF (hB : T.Brauer0) (x : Pt) {n} (ρ : x.D →* Mat n ℂ) {N₀ : Fld} (h0 : FiniteDimensional ℚ N₀)
    (h : ∀ g : x.D, (g : G) ∈ Gal N₀ → ρ g = 1) : ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (y : I → Pt)
    (θ : I → G → ℂ), (∀ i, x.IsLocalExtension (y i) ∧ IsCh (y i).k (y i).P 1 (θ i) ∧ ∃ N : ℕ, 0 < N ∧ ∀ g ∈ (y i).W, θ i g ^ N = 1) ∧
      restrictConjCharacter x.W 1 (ch ρ) - n • triv x.W = ∑ i, m i • (induceCharacter x.W (y i).W (θ i) - induceCharacter x.W (y i).W (triv (y i).W)) := by
  obtain ⟨N, hN, hn, l1, l2⟩ := exists_normal_gal_le_gal h0 x.fd
  have := gal_fi hN
  let U := (Gal N).subgroupOf x.D
  let ρ' : x.D ⧸ U →* Mat n ℂ := QuotientGroup.lift U ρ fun g hg => h g (l1 hg)
  obtain ⟨I, _, m, H, χ, e⟩ := hB (x.D ⧸ U) n ρ'
  choose y y1 y2 using fun i => E.exists_sub x hN hn l2 (((H i).comap (QuotientGroup.mk' U)).map x.D.subtype)
    (Subgroup.map_subtype_le _) fun g hg => ⟨⟨g, hg.1⟩, by
      have : (QuotientGroup.mk' U) ⟨g, hg.1⟩ = 1 := (QuotientGroup.eq_one_iff _).2 hg.2
      exact Subgroup.mem_comap.2 (this ▸ one_mem _), rfl⟩
  let j : x.W →* x.D ⧸ U := (QuotientGroup.mk' U).comp (Subgroup.inclusion (weil.le x).2)
  have hj : ∀ i (g : x.W), (g : G) ∈ (y i).W ↔ j g ∈ H i := fun i g => by
    rw [E.memW (y1 i), y2]
    exact ⟨fun ⟨_, a, b, c⟩ => by
      have : a = Subgroup.inclusion (weil.le x).2 g := Subtype.ext c
      subst this; exact b, fun a => ⟨g.2, _, a, rfl⟩⟩
  let c : ∀ i, (H i →* ℂˣ) → (y i).W →* ℂˣ := fun i χ => χ.comp
    ((j.comp (Subgroup.inclusion (leW (y1 i)))).codRestrict _ fun g => (hj i _).1 g.2)
  have hc : ∀ i χ, IsCh (y i).k (y i).P 1 (subgroupExtendByZero₃ fun g => (c i χ g : ℂ)) := fun i χ =>
    ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp (c i χ)), ⟨N, hN, fun g _ b => by
      have : c i χ g = χ 1 := congrArg χ (Subtype.ext ((QuotientGroup.eq_one_iff _).2 b))
      simp [this]⟩, by simp [ch]⟩
  have hf : ∀ i (χ : H i →* ℂˣ), ∃ N : ℕ, 0 < N ∧ ∀ g ∈ (y i).W, (subgroupExtendByZero₃ fun g => (c i χ g : ℂ)) g ^ N = 1 := fun i χ =>
    ⟨Nat.card (H i), Nat.card_pos, fun g hg => by
      rw [subgroupExtendByZero_of_mem₂ _ hg, ← Units.val_pow_eq_pow_val]
      have : c i χ ⟨g, hg⟩ ^ Nat.card (H i) = 1 := by
        simp only [c, MonoidHom.comp_apply, ← map_pow, pow_card_eq_one', map_one]
      simp [this]⟩
  refine ⟨I, inferInstance, m, y, _, fun i => ⟨y1 i, hc i (χ i), hf i (χ i)⟩, funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  swap; · simp [restrictConjCharacter_of_not_mem hg, ind_not hg, triv, subgroupExtendByZero_of_not_mem _ hg]
  have js : Function.Surjective j := fun t => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective t
    obtain ⟨w, hw, e⟩ := weil.dense x N hN d d.2
    exact ⟨⟨w, hw⟩, QuotientGroup.eq.2 e⟩
  have key : ∀ i χ, SymmetricPowerDeduction.indChar (H i) χ (j ⟨g, hg⟩) = induceCharacter x.W (y i).W (subgroupExtendByZero₃ fun g => (c i χ g : ℂ)) g := fun i χ => by
    choose r hr using fun t : (x.D ⧸ U) ⧸ H i => js t.out
    have : Fintype ((x.D ⧸ U) ⧸ H i) := Fintype.ofFinite _
    have R : Reps x.W (y i).W fun t => (r t : G) := ⟨fun t => (r t).2, fun s hs => ⟨j ⟨s, hs⟩,
      (hj i ((r _)⁻¹ * ⟨s, hs⟩)).2 (by
        rw [map_mul, map_inv, hr]; exact QuotientGroup.eq.1 (Quotient.out_eq _))⟩, fun t t' e => by
      have := (hj i ((r t)⁻¹ * r t')).1 e
      rw [map_mul, map_inv, hr, hr, ← QuotientGroup.eq] at this
      simpa using this⟩
    rw [induceCharacter_eq_sum R _ (fun u _ hu g => cls (hc i χ) hu g) hg, SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype]
    refine sum_congr rfl fun t _ => ?_
    have e2 : t.out⁻¹ * j ⟨g, hg⟩ * t.out = j ((r t)⁻¹ * ⟨g, hg⟩ * r t) := by rw [map_mul, map_mul, map_inv, hr]
    have e3 : (r t : G)⁻¹ * g * r t = (((r t)⁻¹ * ⟨g, hg⟩ * r t : x.W) : G) := by simp
    rw [e3]
    generalize (r t)⁻¹ * ⟨g, hg⟩ * r t = u at e2
    generalize t.out⁻¹ * j ⟨g, hg⟩ * t.out = u' at e2
    subst e2
    split_ifs with h3
    · rw [subgroupExtendByZero_of_mem₂ _ ((hj i u).2 h3)]; rfl
    · rw [subgroupExtendByZero_of_not_mem _ (mt (hj i u).1 h3)]
  rw [Pi.sub_apply, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, ch, subgroupExtendByZero_of_mem₂ _ ((weil.le x).2 hg), Finset.sum_apply,
    Pi.smul_apply, triv, subgroupExtendByZero_of_mem₂ _ hg, nsmul_eq_mul, mul_one]
  refine (e (j ⟨g, hg⟩)).symm.trans (sum_congr rfl fun i _ => ?_)
  rw [Pi.smul_apply, zsmul_eq_mul, key, key]; rfl
end LocalLanglandsCorrespondence.sl
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section defs
variable {x : Pt}
def dv (θ : G → ℂ) : G → ℂ := fun g => θ g⁻¹
def gD (x : Pt) (ψ : AddChar x.K Circle) (θ : G → ℂ) (s : ℂ) : ℂ :=
  epsPsi x ψ (parameterOfCharacter x θ) s * ParameterLFactorInv (parameterOfCharacter x θ) s / ParameterLFactorInv (parameterOfCharacter x (dv θ)) (1 - s)
abbrev IC (x : Pt) (n : ℕ) (θ : G → ℂ) : Prop := IsCh x.k x.P n θ
def IrC (x : Pt) (n : ℕ) (θ : G → ℂ) : Prop := ∃ σ : x.W →* Mat n ℂ, Smooth σ ∧ Irred σ ∧ WeilDeligneTheory.ch σ = θ
def m1 (x : Pt) (θ : G → ℂ) : ℕ := (dec x.k x.P θ).count (trivialIrreducibleWeilCharacter x.k x.P, 0)
abbrev SupportCharacterPair (x : Pt) : Type 1 := Multiset (Cl x) × (G → ℂ)
def Ok (p : SupportCharacterPair x) : Prop := AllCuspidal p.1 ∧ IC x (rk p.1) p.2
def twP (μ : Chr x) (p : SupportCharacterPair x) : SupportCharacterPair x := (p.1.map (tw μ), p.2 * chQ x μ)
def duP (p : SupportCharacterPair x) : SupportCharacterPair x := (p.1.map mirrorClass, dv p.2)
def GammaAgreeUpToConstant (ψ : AddChar x.K Circle) (p q : SupportCharacterPair x) : Prop := ∃ c : ℂ, c ≠ 0 ∧ ∀ μ : Chr x, Continuous μ →
  MeromorphicEq (multisetGammaFactor (p.1.map (tw μ)) q.1 ψ) fun s => c * gD x ψ (p.2 * q.2 * chQ x μ) s
inductive Sp (𝓑 : Set (SupportCharacterPair x)) : SupportCharacterPair x → Prop
  | base (p) : p ∈ 𝓑 → Sp 𝓑 p
  | zero : Sp 𝓑 0
  | add (p q) : Sp 𝓑 p → Sp 𝓑 q → Sp 𝓑 (p + q)
  | tw (p) (μ : Chr x) : Continuous μ → Sp 𝓑 p → Sp 𝓑 (twP μ p)
  | canc (p q) : Sp 𝓑 (p + q) → Sp 𝓑 q → Ok p → Sp 𝓑 p
structure Pre (ψ : AddChar x.K Circle) (𝓑 : Set (SupportCharacterPair x)) : Prop where
  good : GoodPsi x ψ
  ok : ∀ p ∈ 𝓑, Ok p
  du : ∀ p ∈ 𝓑, duP p ∈ 𝓑
  one : (({BaseChangeAndInduction.ch 1}, chQ x 1) : SupportCharacterPair x) ∈ 𝓑
  gam : ∀ p ∈ 𝓑, ∀ q ∈ 𝓑, GammaAgreeUpToConstant ψ p q
def Span (𝓑 : Set (SupportCharacterPair x)) : Prop := ∀ n θ, IrC x n θ → ∃ p q, Sp 𝓑 p ∧ Sp 𝓑 q ∧ p.2 = θ + q.2
def Tot (𝓑 : Set (SupportCharacterPair x)) : Prop := ∀ a, Cu a → ∃ θ, Sp 𝓑 ({a}, θ)
def Gen (𝓑 : Set (SupportCharacterPair x)) : Prop := ∀ (y : Pt) (θ : G → ℂ) (N : ℕ), x.IsLocalExtension y → IC y 1 θ → 0 < N → (∀ g ∈ y.W, θ g ^ N = 1) →
  ∃ p q, Sp 𝓑 p ∧ Sp 𝓑 q ∧ p.2 + induceCharacter x.W y.W (WeilDeligneTheory.triv y.W) = q.2 + induceCharacter x.W y.W θ
def Good (x : Pt) : Prop := ∃ (ψ : AddChar x.K Circle) (𝓑 : Set (SupportCharacterPair x)), Pre ψ 𝓑 ∧ Span 𝓑 ∧ Tot 𝓑
end defs
def GaloisWeilCharacterProperties : Prop := ∀ (x : Pt) (n n' : ℕ) (θ θ' : G → ℂ),
  (IC x n θ → θ 1 = n ∧ (∀ g ∉ x.W, θ g = 0) ∧ IC x n (dv θ) ∧
    (∃ M : Multiset (ℕ × (G → ℂ)), (∀ a ∈ M, IrC x a.1 a.2) ∧ (M.map Prod.snd).sum = θ ∧ (M.map Prod.fst).sum = n) ∧
    (IC x n' θ' → IC x (n + n') (θ + θ') ∧ IC x (n * n') (θ * θ') ∧ m1 x (θ + θ') = m1 x θ + m1 x θ') ∧
    (m1 x (θ * dv θ) = 1 → IrC x n θ) ∧ m1 x (dv θ) = m1 x θ ∧ θ * chQ x 1 = θ) ∧
  (IrC x n θ → 0 < n ∧ IC x n θ ∧ IrC x n (dv θ) ∧ (∀ μ : Chr x, Continuous μ → IrC x n (θ * chQ x μ)) ∧
    (IrC x n' θ' → m1 x (θ * dv θ') = if θ = θ' then 1 else 0)) ∧
  IC x 0 0 ∧ m1 x 0 = 0 ∧ (∀ μ ν : Chr x, Continuous μ → IrC x 1 (chQ x μ) ∧ chQ x (μ * ν) = chQ x μ * chQ x ν ∧
    dv (chQ x μ) = chQ x μ⁻¹) ∧ chQ x 1 = WeilDeligneTheory.triv x.W ∧
  (IC x 1 θ → ∃ μ : Chr x, Continuous μ ∧ θ = chQ x μ) ∧
  ∀ y : Pt, x.IsLocalExtension y → (IC x n θ → IC y n (restrictConjCharacter y.W 1 θ)) ∧
    (∀ μ : Chr x, ∀ h : x.k ≤ y.k, restrictConjCharacter y.W 1 (chQ x μ) = chQ y (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP x y h))) ∧
    (IrC y n' θ' → ∃ m φ, IrC x m φ ∧ m1 y (restrictConjCharacter y.W 1 φ * dv θ') ≠ 0)
def GaloisDeligneFactorProperties : Prop := ∀ (x : Pt) (ψ : AddChar x.K Circle) (n : ℕ) (θ : G → ℂ), GoodPsi x ψ → IC x n θ →
  (∀ n' θ', IC x n' θ' → gD x ψ (θ + θ') = gD x ψ θ * gD x ψ θ') ∧ gD x ψ 0 = 1 ∧
  (∀ z s, gD x ψ (θ * chQ x (nu x z)) s = gD x ψ θ (s + z)) ∧ MeromorphicOn (gD x ψ θ) Set.univ ∧
  (∀ s, meromorphicOrderAt (gD x ψ θ) s =
    ((m1 x (θ * chQ x (nu x s)) : ℤ) - (m1 x (θ * chQ x (nu x (s - 1))) : ℤ) : ℤ)) ∧
  (∃ B : ℝ, ∀ s, m1 x (θ * chQ x (nu x s)) ≠ 0 → |s.re| ≤ B) ∧
  (∃ Q : Polynomial ℂ, Q.eval 0 = 1 ∧ ∀ s, evq x.v Q s = ParameterLFactorInv (parameterOfCharacter x θ) s ∧
    Q.rootMultiplicity ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = m1 x (θ * chQ x (nu x s))) ∧
  Differentiable ℂ (epsPsi x ψ (parameterOfCharacter x θ))
def Loc (P : ∀ (x : Pt), AddChar x.K Circle → Set (SupportCharacterPair x) → Prop) : Prop := ∀ x ψ 𝓑, Pre ψ 𝓑 → P x ψ 𝓑
def Iso : Prop := Loc fun x ψ 𝓑 => ∀ p, Sp 𝓑 p → Ok p ∧ Sp 𝓑 (duP p) ∧
  ∀ q, Sp 𝓑 q → GammaAgreeUpToConstant ψ p q ∧ ip p.1 q.1 = m1 x (p.2 * dv q.2)
def IrreducibleCharSingleClass : Prop := Loc fun x _ 𝓑 => Span 𝓑 → (∀ n θ, IrC x n θ → ∃ a, Sp 𝓑 ({a}, θ) ∧ dm a = n) ∧
  ∀ p, Sp 𝓑 p → ∃ f : Cl x → G → ℂ, (∀ a ∈ p.1, Sp 𝓑 ({a}, f a) ∧ IrC x (dm a) (f a)) ∧ (p.1.map f).sum = p.2
def Cst : Prop := Loc fun x ψ 𝓑 => ∀ a θ, Sp 𝓑 ({a}, θ) →
  (∀ σ : x.W →* Mat (dm a) ℂ, Smooth σ → WeilDeligneTheory.ch σ = θ → ∀ w, (σ w).det = cc a (weilReciprocityMap x w)) ∧
  ∀ b θ', Sp 𝓑 ({b}, θ') → MeromorphicEq (gam a b ψ) (gD x ψ (θ * θ'))
def AddCharChange : Prop := ∀ (x : Pt) (ψ ψ' : AddChar x.K Circle) (a b : Cl x) (σ : x.W →* Mat (dm a) ℂ) (σ' : x.W →* Mat (dm b) ℂ),
  GoodPsi x ψ → GoodPsi x ψ' → Cu a → Cu b → Smooth σ → Smooth σ' → (∀ w, (σ w).det = cc a (weilReciprocityMap x w)) →
  (∀ w, (σ' w).det = cc b (weilReciprocityMap x w)) → MeromorphicEq (gam a b ψ) (gD x ψ (WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ')) →
  MeromorphicEq (gam a b ψ') (gD x ψ' (WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ'))
def Asm : Prop := Loc fun x _ 𝓑 => Span 𝓑 → Tot 𝓑 → ∃ s, IsSch x s ∧ ∀ n ρ, SC ρ → Sp 𝓑 ({cl ρ}, WeilDeligneTheory.ch (s n ρ))
def BrauerInductionSpan₂ : Prop := Loc fun _ _ 𝓑 => Gen 𝓑 → Span 𝓑
def TowerStepSurjectivity : Prop := Loc fun x _ 𝓑 => ∀ (y : Pt) (ψ' : AddChar y.K Circle) (𝓗 : Set (SupportCharacterPair y)) (h : x.IsLocalExtension y)
  (B : Cl x → Multiset (Cl y)), Span 𝓑 → Pre ψ' 𝓗 → (∀ p ∈ 𝓑, Sp 𝓗 (p.1.bind B, restrictConjCharacter y.W 1 p.2)) →
  (∀ a, Cu a → AllCuspidal (B a) ∧ rk (B a) = dm a ∧
    ∀ μ : Chr x, Continuous μ → B (tw μ a) = (B a).map (tw (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP x y h.1)))) →
  (∀ p, Sp 𝓑 p → Sp 𝓗 (p.1.bind B, restrictConjCharacter y.W 1 p.2)) ∧
  ((∀ a b, Cu a → Cu b → ip (B a) (B b) ≠ 0 → ∃ η : Chr x, Continuous η ∧ a = tw η b) →
    ∀ a, Cu a → (∃ b ∈ B a, ∃ θ, Sp 𝓗 ({b}, θ)) → ∃ θ, Sp 𝓑 ({a}, θ))
def TrG : Prop := ∀ x y : Pt, x.IsLocalExtension y → x.D = y.D → (Good x ↔ Good y)
end LocalLanglandsCorrespondence
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.tr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement

def ChG (W I : Subgroup G) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ ρ : W →* Mat n ℂ, (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : W, (g : G) ∈ I → (g : G) ∈ Gal N → ρ g = 1) ∧
    θ = ch ρ
def IsIrreducibleViaWeilInertia (W I : Subgroup G) (θ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : W →* Mat n ℂ), (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : W, (g : G) ∈ I → (g : G) ∈ Gal N → ρ g = 1) ∧
    Irred ρ ∧ Bdd ρ ∧ θ = ch ρ
def IsIrreducibleCharOfWeilPair (W I : Subgroup G) (n : ℕ) (θ : G → ℂ) : Prop :=
  ∃ σ : W →* Mat n ℂ, (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : W, (g : G) ∈ I → (g : G) ∈ Gal N → σ g = 1) ∧
    Irred σ ∧ WeilDeligneTheory.ch σ = θ
theorem isCh_eq_chG (k : Fld) (P : Ideal Zb) : IsCh k P = ChG (WW k P) (LocalInertiaGroup k P) := rfl
theorem isIrr_eq (k : Fld) (P : Ideal Zb) : IsIrr k P = IsIrreducibleViaWeilInertia (WW k P) (LocalInertiaGroup k P) := rfl
theorem isIrredWeilChar_eq_ofWeilPair (x : Pt) : IrC x = IsIrreducibleCharOfWeilPair (WW x.k x.P) (LocalInertiaGroup x.k x.P) := rfl

def abstractDecomposition (I : (G → ℂ) → Prop) (N : ℂ → G → ℂ) (θ : G → ℂ) : Multiset ({f // I f} × ℝ) :=
  Classical.epsilon fun M => (M.map fun a => a.1.1 * N a.2).sum = θ
def m1G (I : (G → ℂ) → Prop) (N : ℂ → G → ℂ) (t : G → ℂ) (ht : I t) (θ : G → ℂ) : ℕ :=
  (abstractDecomposition I N θ).count (⟨t, ht⟩, 0)
theorem m1_eq (x : Pt) (θ : G → ℂ) :
    m1 x θ = m1G (IsIrr x.k x.P) (nrm x.k x.P) (triv (WW x.k x.P)) (isIrr_triv _ _) θ := by
  unfold m1 m1G; congr
theorem abstractTrivialMult_congr {I I' : (G → ℂ) → Prop} {N N' : ℂ → G → ℂ} {t t' : G → ℂ} {ht : I t} {ht' : I' t'} {θ : G → ℂ}
    (h1 : I = I') (h2 : N = N') (h3 : t = t') : m1G I N t ht θ = m1G I' N' t' ht' θ := by
  subst h1 h2 h3; rfl

def abstractParameter (I : (G → ℂ) → Prop) (N : ℂ → G → ℂ) (θ : G → ℂ) : Multiset (({f // I f} × ℕ) × ℝ) :=
  (abstractDecomposition I N θ).map fun c => ((c.1, 0), c.2)
def abstractSegmentChar (N : ℂ → G → ℂ) (j : ℕ) (s : ℂ) : G → ℂ := ∑ i ∈ Finset.range (j + 1), N (s + (j : ℂ) / 2 - i)
def abstractEpsilonFactor (I : (G → ℂ) → Prop) (N : ℂ → G → ℂ) (Ph : G) (Ii : Subgroup G) (q : ℕ) (E : (G → ℂ) → ℂ)
    (a : {f // I f} × ℕ) (s : ℂ) : ℂ :=
  E (a.1.1 * abstractSegmentChar N a.2 s) * if (∀ g ∈ Ii, a.1.1 g = 1) then
    ∏ i ∈ Finset.range a.2, -(a.1.1 Ph * (q : ℂ) ^ (-(s + (a.2 : ℂ) / 2 - (i + 1 : ℕ)))) else 1
def abstractInverseLFactor (I : (G → ℂ) → Prop) (Ph : G) (Ii : Subgroup G) (q : ℕ) (a : {f // I f} × ℕ) (s : ℂ) : ℂ :=
  if (∀ g ∈ Ii, a.1.1 g = 1) then 1 - a.1.1 Ph * (q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1
def abstractDeligneGamma (I : (G → ℂ) → Prop) (N : ℂ → G → ℂ) (Ph : G) (Ii : Subgroup G) (q : ℕ) (E : (G → ℂ) → ℂ)
    (θ : G → ℂ) (s : ℂ) : ℂ :=
  ((abstractParameter I N θ).map fun a => abstractEpsilonFactor I N Ph Ii q E a.1 (s + a.2)).prod *
    ((abstractParameter I N θ).map fun a => abstractInverseLFactor I Ph Ii q a.1 (s + a.2)).prod /
    ((abstractParameter I N (dv θ)).map fun a => abstractInverseLFactor I Ph Ii q a.1 ((1 - s) + a.2)).prod
theorem deligneGamma_eq_abstract (x : Pt) (ψ : AddChar x.K Circle) (θ : G → ℂ) :
    gD x ψ θ = abstractDeligneGamma (IsIrr x.k x.P) (nrm x.k x.P) (Phi x.k x.P) (LocalInertiaGroup x.k x.P) x.q (deligneEpsilon x ψ (sd x ψ)) θ := rfl
theorem abstractDeligneGamma_congr {I : (G → ℂ) → Prop} {N : ℂ → G → ℂ} {Ph : G} {Ii : Subgroup G} {q : ℕ} {E E' : (G → ℂ) → ℂ}
    (h : ∀ f, I f → ∀ s, E (f * abstractSegmentChar N 0 s) = E' (f * abstractSegmentChar N 0 s)) :
    abstractDeligneGamma I N Ph Ii q E = abstractDeligneGamma I N Ph Ii q E' := by
  funext θ s
  have e : ∀ θ', ((abstractParameter I N θ').map fun a => abstractEpsilonFactor I N Ph Ii q E a.1 (s + a.2)) =
      (abstractParameter I N θ').map fun a => abstractEpsilonFactor I N Ph Ii q E' a.1 (s + a.2) := fun θ' => by
    simp only [abstractParameter, Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [abstractEpsilonFactor, h _ c.1.2]
  simp only [abstractDeligneGamma, e]

end LocalLanglandsCorrespondence.tr
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalLanglandsCorrespondence.tr
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x y : Pt}

theorem W_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : WW x.k x.P = WW y.k y.P := by
  ext g
  change g ∈ x.W ↔ g ∈ y.W
  rw [WeilDeligneTheory.E.memW h]
  exact ⟨fun hg => ⟨hg, hD ▸ (weil.le x).2 hg⟩, fun hg => hg.1⟩

theorem f_one (h : x.IsLocalExtension y) (hD : x.D = y.D) : y.q = x.q ∧ ∀ g ∈ y.W, deg x.k x.P g = deg y.k y.P g := by
  obtain ⟨-, f, -, hq, hdeg, -, hidx⟩ := weil.sub x y h
  have hw : y.W = x.W := (W_eq h hD).symm
  rw [hw, Subgroup.relIndex_self] at hidx
  have f1 : f = 1 := Nat.eq_one_of_mul_eq_one_left hidx.symm
  subst f1
  exact ⟨by rw [hq, pow_one], fun g hg => by rw [hdeg g hg]; simp⟩

theorem isDeg_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : IsDeg x.k x.P = IsDeg y.k y.P := by
  have hW := W_eq h hD
  obtain ⟨-, hdeg⟩ := f_one h hD
  funext g n
  apply propext
  by_cases hg : g ∈ x.W
  · have hg' : g ∈ y.W := by change g ∈ WW y.k y.P; rw [← hW]; exact hg
    have ix : IsDeg x.k x.P g n ↔ deg x.k x.P g = n := ⟨weil.uniq x g n, fun e => by
      obtain ⟨m, hm⟩ := (weil.mem x g).1 hg
      rw [← e, weil.uniq x g m hm]; exact hm⟩
    have iy : IsDeg y.k y.P g n ↔ deg y.k y.P g = n := ⟨weil.uniq y g n, fun e => by
      obtain ⟨m, hm⟩ := (weil.mem y g).1 hg'
      rw [← e, weil.uniq y g m hm]; exact hm⟩
    rw [ix, iy, hdeg g hg']
  · have hg' : g ∉ y.W := by change g ∉ WW y.k y.P; rw [← hW]; exact hg
    exact ⟨fun k => absurd ((weil.mem x g).2 ⟨n, k⟩) hg, fun k => absurd ((weil.mem y g).2 ⟨n, k⟩) hg'⟩

theorem deg_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : deg x.k x.P = deg y.k y.P := by
  funext g
  show Classical.epsilon (IsDeg x.k x.P g) = Classical.epsilon (IsDeg y.k y.P g)
  rw [isDeg_eq h hD]

theorem q_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : x.q = y.q := (f_one h hD).1.symm

theorem nrm_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : nrm x.k x.P = nrm y.k y.P := by
  funext s g
  have e : GaloisComparison.qq x.k x.P = GaloisComparison.qq y.k y.P := q_eq h hD
  simp only [nrm, e, deg_eq h hD]

theorem inertia_eq_of_decomposition_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : LocalInertiaGroup x.k x.P = LocalInertiaGroup y.k y.P := by
  have hW := W_eq h hD
  have hd := deg_eq h hD
  ext g
  constructor
  · intro hg
    have gx : g ∈ x.W := (weil.le x).1 hg
    have gy : g ∈ y.W := by change g ∈ WW y.k y.P; rw [← hW]; exact gx
    exact ((weil.ker y g gy).1).1 (by rw [← hd]; exact ((weil.ker x g gx).1).2 hg)
  · intro hg
    have gy : g ∈ y.W := (weil.le y).1 hg
    have gx : g ∈ x.W := by change g ∈ WW x.k x.P; rw [hW]; exact gy
    exact ((weil.ker x g gx).1).1 (by rw [hd]; exact ((weil.ker y g gy).1).2 hg)

theorem frob_mem {k : Fld} {P : Ideal Zb} {g : G} (hg : IsFrob k P g) : g ∈ WW k P := Subgroup.subset_closure hg

theorem isFrob_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : IsFrob x.k x.P = IsFrob y.k y.P := by
  have hW := W_eq h hD
  have hd := deg_eq h hD
  funext g
  apply propext
  constructor
  · intro hg
    have gx : g ∈ x.W := frob_mem hg
    have gy : g ∈ y.W := by change g ∈ WW y.k y.P; rw [← hW]; exact gx
    exact ((weil.ker y g gy).2).1 (by rw [← hd]; exact ((weil.ker x g gx).2).2 hg)
  · intro hg
    have gy : g ∈ y.W := frob_mem hg
    have gx : g ∈ x.W := by change g ∈ WW x.k x.P; rw [hW]; exact gy
    exact ((weil.ker x g gx).2).1 (by rw [hd]; exact ((weil.ker y g gy).2).2 hg)

theorem Phi_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : Phi x.k x.P = Phi y.k y.P := by
  show (Classical.epsilon (IsFrob x.k x.P))⁻¹ = (Classical.epsilon (IsFrob y.k y.P))⁻¹
  rw [isFrob_eq h hD]

theorem isCh_eq_of_le (h : x.IsLocalExtension y) (hD : x.D = y.D) : IsCh x.k x.P = IsCh y.k y.P := by
  rw [isCh_eq_chG, isCh_eq_chG, W_eq h hD, inertia_eq_of_decomposition_eq h hD]
theorem isIrr_eq' (h : x.IsLocalExtension y) (hD : x.D = y.D) : IsIrr x.k x.P = IsIrr y.k y.P := by
  rw [isIrr_eq, isIrr_eq, W_eq h hD, inertia_eq_of_decomposition_eq h hD]
theorem isIrredWeilChar_eq_of_decomposition_eq (h : x.IsLocalExtension y) (hD : x.D = y.D) : IrC x = IrC y := by
  rw [isIrredWeilChar_eq_ofWeilPair, isIrredWeilChar_eq_ofWeilPair, W_eq h hD, inertia_eq_of_decomposition_eq h hD]
theorem m1_eq' (h : x.IsLocalExtension y) (hD : x.D = y.D) (θ : G → ℂ) : LocalLanglandsCorrespondence.m1 x θ = LocalLanglandsCorrespondence.m1 y θ := by
  rw [m1_eq, m1_eq]
  exact abstractTrivialMult_congr (isIrr_eq' h hD) (nrm_eq h hD) (by rw [W_eq h hD])

end LocalLanglandsCorrespondence.tr
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace iso
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {n n' : ℕ} {θ θ' : G → ℂ} {p p' q : SupportCharacterPair x}
theorem dim_eq_apply_one_of_properties (A : GaloisWeilCharacterProperties) (h : IC x n θ) : θ 1 = n := ((A x n 0 θ 0).1 h).1
theorem isWeilChar_dual_of_properties (A : GaloisWeilCharacterProperties) (h : IC x n θ) : IC x n (dv θ) := ((A x n 0 θ 0).1 h).2.2.1
theorem isWeilChar_add_of_properties (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : IC x (n + n') (θ + θ') := (((A x n n' θ θ').1 h).2.2.2.2.1 h').1
theorem isWeilChar_mul_of_properties (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : IC x (n * n') (θ * θ') := (((A x n n' θ θ').1 h).2.2.2.2.1 h').2.1
theorem m1_add (A : GaloisWeilCharacterProperties) (h : IC x n θ) (h' : IC x n' θ') : m1 x (θ + θ') = m1 x θ + m1 x θ' := (((A x n n' θ θ').1 h).2.2.2.2.1 h').2.2
theorem mul_trivialChar_of_properties (A : GaloisWeilCharacterProperties) (h : IC x n θ) : θ * chQ x 1 = θ := ((A x n 0 θ 0).1 h).2.2.2.2.2.2.2
theorem isWeilChar_zero_of_properties (A : GaloisWeilCharacterProperties) : IC x 0 0 := (A x 0 0 0 0).2.2.1
theorem irC_one_chQ (A : GaloisWeilCharacterProperties) {μ : Chr x} (k : Continuous μ) : IrC x 1 (chQ x μ) := ((A x 0 0 0 0).2.2.2.2.1 μ 1 k).1
theorem ic_of_irC_of_galA (A : GaloisWeilCharacterProperties) (h : IrC x n θ) : IC x n θ := ((A x n 0 θ 0).2.1 h).2.1
theorem dim_pos_of_irred_of_properties (A : GaloisWeilCharacterProperties) (h : IrC x n θ) : 0 < n := ((A x n 0 θ 0).2.1 h).1
theorem trivialMult_irred_mul_dual_of_properties (A : GaloisWeilCharacterProperties) (h : IrC x n θ) (h' : IrC x n' θ') : m1 x (θ * dv θ') = if θ = θ' then 1 else 0 :=
  ((A x n n' θ θ').2.1 h).2.2.2.2 h'
theorem isWeilChar_reciprocityChar (A : GaloisWeilCharacterProperties) {μ : Chr x} (k : Continuous μ) : IC x 1 (chQ x μ) := ic_of_irC_of_galA A (irC_one_chQ A k)
theorem reciprocityChar_mul_of_continuous (A : GaloisWeilCharacterProperties) {μ : Chr x} (ν : Chr x) (k : Continuous μ) : chQ x (μ * ν) = chQ x μ * chQ x ν := ((A x 0 0 0 0).2.2.2.2.1 μ ν k).2.1
theorem dual_reciprocityChar_of_continuous (A : GaloisWeilCharacterProperties) {μ : Chr x} (k : Continuous μ) : dv (chQ x μ) = chQ x μ⁻¹ := ((A x 0 0 0 0).2.2.2.2.1 μ 1 k).2.2
theorem dualChar_mul : dv (θ * θ') = dv θ * dv θ' := rfl
theorem dualChar_add : dv (θ + θ') = dv θ + dv θ' := rfl
theorem dualChar_zero : dv (0 : G → ℂ) = 0 := rfl
theorem dualChar_dualChar : dv (dv θ) = θ := funext fun g => by simp [dv]
theorem isCuspidalCharacterPair_zero (A : GaloisWeilCharacterProperties) : Ok (0 : SupportCharacterPair x) := ⟨fun a m => by simp at m, by simpa using isWeilChar_zero_of_properties A⟩
theorem isCuspidalCharacterPair_add (A : GaloisWeilCharacterProperties) (h : Ok p) (h' : Ok q) : Ok (p + q) := ⟨AllCuspidal.add h.1 h'.1, by
  simpa using isWeilChar_add_of_properties A h.2 h'.2⟩
theorem isCuspidalCharacterPair_twist (A : GaloisWeilCharacterProperties) (h : Ok p) {μ : Chr x} (k : Continuous μ) : Ok (twP μ p) := ⟨AllCuspidal.tw h.1 k, by
  simpa [twP, rk_tw k] using isWeilChar_mul_of_properties A h.2 (isWeilChar_reciprocityChar A k)⟩
theorem ok_duP (A : GaloisWeilCharacterProperties) (h : Ok p) : Ok (duP p) := ⟨AllCuspidal.map_dualClass_allCuspidal h.1, by simpa [duP, rk_map_classDual] using isWeilChar_dual_of_properties A h.2⟩
theorem ok_of_sp (A : GaloisWeilCharacterProperties) (P : Pre ψ 𝓑) {p} (h : Sp 𝓑 p) : Ok p := by
  induction h with
  | base p m => exact P.ok p m
  | zero => exact isCuspidalCharacterPair_zero A
  | add p q _ _ ih ih' => exact isCuspidalCharacterPair_add A ih ih'
  | tw p μ k _ ih => exact isCuspidalCharacterPair_twist A ih k
  | canc p q _ _ o _ _ => exact o
theorem dualPair_add : duP (p + q) = duP p + duP q := by simp [duP, dualChar_add]
theorem dualPair_twist (A : GaloisWeilCharacterProperties) {μ : Chr x} (k : Continuous μ) : duP (twP μ p) = twP μ⁻¹ (duP p) := by
  simp [duP, twP, dualChar_mul, dual_reciprocityChar_of_continuous A k, Multiset.map_map, classDual_twist]
theorem sp_duP (A : GaloisWeilCharacterProperties) (P : Pre ψ 𝓑) {p} (h : Sp 𝓑 p) : Sp 𝓑 (duP p) := by
  induction h with
  | base p m => exact .base _ (P.du p m)
  | zero => rw [show duP (0 : SupportCharacterPair x) = 0 from Prod.ext (by simp [duP]) dualChar_zero]; exact .zero
  | add p q _ _ ih ih' => rw [dualPair_add]; exact .add _ _ ih ih'
  | tw p μ k _ ih => rw [dualPair_twist A k]; exact .tw _ _ k.inv ih
  | canc p q _ _ o ih ih' => rw [dualPair_add] at ih; exact .canc _ _ ih ih' (ok_duP A o)
theorem gammaMultiset_add_left (S S' T : Multiset (Cl x)) : multisetGammaFactor (S + S') T ψ = fun s => multisetGammaFactor S T ψ s * multisetGammaFactor S' T ψ s := by
  funext s; simp [multisetGammaFactor]
theorem gr_symm (g : GoodPsi x ψ) (hp : AllCuspidal p.1) (hq : AllCuspidal q.1) : GammaAgreeUpToConstant ψ p q → GammaAgreeUpToConstant ψ q p := fun ⟨c, c0, h⟩ => ⟨c, c0, fun μ k => by
  have := h μ k
  rw [BaseChangeAndInduction.multisetGamma_map_twist_comm g k hp hq, BaseChangeAndInduction.multisetGamma_comm g hp (AllCuspidal.tw hq k), mul_comm p.2] at this
  exact this⟩
theorem deligneGamma_add (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (h : IC x n θ) (h' : IC x n' θ') : gD x ψ (θ + θ') = gD x ψ θ * gD x ψ θ' :=
  (B x ψ n θ g h).1 n' θ' h'
theorem character_mul_twist_of_isCuspidalCharacterPair (A : GaloisWeilCharacterProperties) (h : Ok p) (h' : Ok q) {μ : Chr x} (k : Continuous μ) : IC x (rk p.1 * rk q.1 * 1) (p.2 * q.2 * chQ x μ) :=
  isWeilChar_mul_of_properties A (isWeilChar_mul_of_properties A h.2 h'.2) (isWeilChar_reciprocityChar A k)
theorem mer_gD₂ (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (h : IC x n θ) : IsMeromorphicNowhereLocallyZero (gD x ψ θ) :=
  ⟨(B x ψ n θ g h).2.2.2.1, fun s => by rw [(B x ψ n θ g h).2.2.2.2.1 s]; exact WithTop.coe_ne_top⟩
theorem gr_zero (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) : GammaAgreeUpToConstant ψ (0 : SupportCharacterPair x) q := ⟨1, one_ne_zero, fun μ k => by
  have := (B x ψ 0 0 g (isWeilChar_zero_of_properties A)).2.1
  refine MeromorphicEq.of_eq fun s => ?_
  simp [multisetGammaFactor, this]⟩
theorem gr_add (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (hp : Ok p) (hp' : Ok p') (hq : Ok q) :
    GammaAgreeUpToConstant ψ p q → GammaAgreeUpToConstant ψ p' q → GammaAgreeUpToConstant ψ (p + p') q := fun ⟨c, c0, h⟩ ⟨c', c0', h'⟩ => ⟨c * c', mul_ne_zero c0 c0', fun μ k => by
  have e : (p + p').2 * q.2 * chQ x μ = p.2 * q.2 * chQ x μ + p'.2 * q.2 * chQ x μ := by simp only [Prod.snd_add]; ring
  rw [e, deligneGamma_add B g (character_mul_twist_of_isCuspidalCharacterPair A hp hq k) (character_mul_twist_of_isCuspidalCharacterPair A hp' hq k)]
  simp only [Prod.fst_add, Multiset.map_add, gammaMultiset_add_left]
  exact ((h μ k).mul (h' μ k)).trans (MeromorphicEq.of_eq fun s => by simp only [Pi.mul_apply]; ring)⟩
theorem gr_tw (A : GaloisWeilCharacterProperties) {ν : Chr x} (kν : Continuous ν) : GammaAgreeUpToConstant ψ p q → GammaAgreeUpToConstant ψ (twP ν p) q := fun ⟨c, c0, h⟩ => ⟨c, c0, fun μ k => by
  have := h (μ * ν) (k.mul kν)
  have e : (twP ν p).2 * q.2 * chQ x μ = p.2 * q.2 * chQ x (μ * ν) := by
    rw [reciprocityChar_mul_of_continuous A ν k]; simp only [twP]; ring
  have e' : (twP ν p).1.map (tw μ) = p.1.map (tw (μ * ν)) := by simp [twP, Multiset.map_map, tw_tw]
  rw [e, e']; exact this⟩
theorem gr_of_gr_add (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (hp : Ok p) (hp' : Ok p') (hq : Ok q) :
    GammaAgreeUpToConstant ψ (p + p') q → GammaAgreeUpToConstant ψ p' q → GammaAgreeUpToConstant ψ p q := fun ⟨c, c0, h⟩ ⟨c', c0', h'⟩ => ⟨c / c', div_ne_zero c0 c0', fun μ k => by
  have h1 := h μ k
  have h2 := h' μ k
  have e : (p + p').2 * q.2 * chQ x μ = p.2 * q.2 * chQ x μ + p'.2 * q.2 * chQ x μ := by simp only [Prod.snd_add]; ring
  rw [e, deligneGamma_add B g (character_mul_twist_of_isCuspidalCharacterPair A hp hq k) (character_mul_twist_of_isCuspidalCharacterPair A hp' hq k)] at h1
  simp only [Prod.fst_add, Multiset.map_add, gammaMultiset_add_left] at h1
  refine MeromorphicEq.cancel_right (BaseChangeAndInduction.meromorphic_gamM_of_cuspidal g (AllCuspidal.tw hp'.1 k) hq.1) (h1.trans ?_)
  refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) ((MeromorphicEq.rfl (f := fun s => c / c' * gD x ψ (p.2 * q.2 * chQ x μ) s)).mul h2.symm)
  simp only [Pi.mul_apply]; field_simp⟩
theorem gr_left (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (P : Pre ψ 𝓑) (hq : Ok q) (hb : ∀ b ∈ 𝓑, GammaAgreeUpToConstant ψ b q) {p} (h : Sp 𝓑 p) : GammaAgreeUpToConstant ψ p q := by
  induction h with
  | base p m => exact hb p m
  | zero => exact gr_zero A B P.good
  | add p p' u u' ih ih' => exact gr_add A B P.good (ok_of_sp A P u) (ok_of_sp A P u') hq ih ih'
  | tw p μ k _ ih => exact gr_tw A k ih
  | canc p p' _ u o ih ih' => exact gr_of_gr_add A B P.good o (ok_of_sp A P u) hq ih ih'
theorem gammaAgreeUpToConstant_of_span (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (P : Pre ψ 𝓑) {p q} (h : Sp 𝓑 p) (h' : Sp 𝓑 q) : GammaAgreeUpToConstant ψ p q :=
  gr_left A B P (ok_of_sp A P h') (fun b m => gr_symm P.good (ok_of_sp A P h').1 (P.ok b m).1
    (gr_left A B P (P.ok b m) (fun b' m' => P.gam b' m' b m) h')) h
theorem order_c (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (h : IC x n θ) {c : ℂ} (c0 : c ≠ 0) (s : ℂ) :
    meromorphicOrderAt (fun s => c * gD x ψ θ s) s = meromorphicOrderAt (gD x ψ θ) s := by
  rw [IsMeromorphicNowhereLocallyZero.order_mul (isMeromorphicNowhereLocallyZero_const c0) (mer_gD₂ B g h), meromorphicOrderAt_const]
  simp [c0]
theorem ip_eq_m1_of_gr_duP (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (hp : Ok p) (hq : Ok q) (h : GammaAgreeUpToConstant ψ p (duP q)) :
    ip p.1 q.1 = m1 x (p.2 * dv q.2) := by
  obtain ⟨c, c0, e⟩ := h
  have hθ := isWeilChar_mul_of_properties A hp.2 (isWeilChar_dual_of_properties A hq.2)
  have e1 := e 1 continuous_const
  have t1 : p.1.map (tw (1 : Chr x)) = p.1 := by simp [funext tw_one]
  have t2 : p.2 * (duP q).2 * chQ x 1 = p.2 * dv q.2 := mul_trivialChar_of_properties A hθ
  rw [t1, t2] at e1
  obtain ⟨D1, D2, -, -⟩ := divLoc x ψ p.1 (q.1.map mirrorClass) g hp.1 (AllCuspidal.map_dualClass_allCuspidal hq.1)
  have b := B x ψ _ _ g hθ
  have key := eq_of_sub_shift_eq_of_bounded_support D2 b.2.2.2.2.2.1 fun s => by
    have o := D1 s
    rw [show q.1.map mirrorClass = (duP q).1 from rfl, e1.order s, order_c B g hθ c0, b.2.2.2.2.1 s] at o
    exact (WithTop.coe_injective o).symm
  have k0 := congrFun key 0
  rw [rankinSelbergPoleOrder_zero, Multiset.map_map] at k0
  simpa [funext LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass, nu_zero, mul_trivialChar_of_properties A hθ] using k0
end iso
theorem iso (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) : Iso := fun _ _ _ P _ h =>
  ⟨iso.ok_of_sp A P h, iso.sp_duP A P h, fun _ h' => ⟨iso.gammaAgreeUpToConstant_of_span A B P h h',
    iso.ip_eq_m1_of_gr_duP A B P.good (iso.ok_of_sp A P h) (iso.ok_of_sp A P h') (iso.gammaAgreeUpToConstant_of_span A B P h (iso.sp_duP A P h'))⟩⟩
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
namespace iso
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {n n' : ℕ} {θ θ' : G → ℂ}
theorem exists_cons_eq_of_inner_add_eq (P Q : Multiset (Cl x)) (h : ip P P + ip Q Q = 2 * ip P Q + 1) : ∃ a, P = a ::ₘ Q ∨ Q = a ::ₘ P := by
  obtain ⟨s, hs⟩ : ∃ s, s = P.toFinset ∪ Q.toFinset := ⟨_, rfl⟩
  have sP : P.toFinset ⊆ s := hs ▸ Finset.subset_union_left
  have sQ : Q.toFinset ⊆ s := hs ▸ Finset.subset_union_right
  have h1 : ip P P = ∑ a ∈ s, P.count a * P.count a := classScalarProduct_eq_sum sP
  have h2 : ip Q Q = ∑ a ∈ s, Q.count a * Q.count a := classScalarProduct_eq_sum sQ
  have h3 : ip P Q = ∑ a ∈ s, P.count a * Q.count a := classScalarProduct_eq_sum sP
  obtain ⟨d, hd⟩ : ∃ d : Cl x → ℤ, ∀ a, d a = (P.count a : ℤ) - Q.count a := ⟨_, fun _ => rfl⟩
  have e : ∑ a ∈ s, d a ^ 2 = 1 := by
    have t : ((ip P P : ℤ) + ip Q Q) = 2 * ip P Q + 1 := by exact_mod_cast h
    rw [h1, h2, h3] at t
    push_cast at t
    have u : ∑ a ∈ s, d a ^ 2 = ∑ a ∈ s, ((P.count a : ℤ) * P.count a) + ∑ a ∈ s, ((Q.count a : ℤ) * Q.count a)
        - 2 * ∑ a ∈ s, ((P.count a : ℤ) * Q.count a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hd]; ring
    linarith
  obtain ⟨a, m, ha⟩ : ∃ a ∈ s, d a ≠ 0 := by
    by_contra c
    push Not at c
    rw [Finset.sum_eq_zero fun a m => by rw [c a m]; simp] at e
    exact absurd e (by norm_num)
  have o : ∀ b, b ≠ a → d b = 0 := by
    intro b hb
    by_contra c
    have mb : b ∈ s := by
      by_contra nb
      apply c
      have n1 : b ∉ P := fun k => nb (sP (Multiset.mem_toFinset.2 k))
      have n2 : b ∉ Q := fun k => nb (sQ (Multiset.mem_toFinset.2 k))
      rw [hd, Multiset.count_eq_zero_of_notMem n1, Multiset.count_eq_zero_of_notMem n2]; simp
    have t : ∑ i ∈ {a, b}, d i ^ 2 ≤ ∑ i ∈ s, d i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact m
        · rw [Finset.mem_singleton.1 hi]; exact mb) fun _ _ _ => sq_nonneg _
    rw [Finset.sum_pair hb.symm, e] at t
    have t1 : 0 < d a ^ 2 := by positivity
    have t2 : 0 < d b ^ 2 := by positivity
    linarith
  have da : d a * d a = 1 := by
    rw [Finset.sum_eq_single_of_mem a m fun b _ hb => by rw [o b hb]; simp] at e
    rw [← sq]; exact e
  refine ⟨a, ?_⟩
  rcases mul_self_eq_one_iff.1 da with u | u
  · refine .inl (Multiset.ext.2 fun b => ?_)
    by_cases hb : b = a
    · subst hb
      rw [Multiset.count_cons_self]
      have := hd b
      omega
    · rw [Multiset.count_cons_of_ne hb]
      have := hd b
      have := o b hb
      omega
  · refine .inr (Multiset.ext.2 fun b => ?_)
    by_cases hb : b = a
    · subst hb
      rw [Multiset.count_cons_self]
      have := hd b
      omega
    · rw [Multiset.count_cons_of_ne hb]
      have := hd b
      have := o b hb
      omega
theorem exists_sp_of_irC (A : GaloisWeilCharacterProperties) (I : Iso) (P : Pre ψ 𝓑) (S : Span 𝓑) (h : IrC x n θ) : ∃ a, Sp 𝓑 ({a}, θ) ∧ dm a = n := by
  obtain ⟨p, q, hp, hq, e⟩ := S n θ h
  obtain ⟨op, -, fp⟩ := I x ψ 𝓑 P p hp
  obtain ⟨oq, -, fq⟩ := I x ψ 𝓑 P q hq
  have hθ := ic_of_irC_of_galA A h
  have ht := oq.2
  have dθ := isWeilChar_dual_of_properties A hθ
  have dt := isWeilChar_dual_of_properties A ht
  have c1 := isWeilChar_mul_of_properties A hθ dθ
  have c2 := isWeilChar_mul_of_properties A hθ dt
  have c3 := isWeilChar_mul_of_properties A ht dθ
  have c4 := isWeilChar_mul_of_properties A ht dt
  have ipp := (fp p hp).2
  have ipq := (fp q hq).2
  have iqp := (fq p hp).2
  have iqq := (fq q hq).2
  rw [e, dualChar_add] at ipp iqp
  rw [e] at ipq
  have r1 : (θ + q.2) * (dv θ + dv q.2) = (θ * dv θ + θ * dv q.2) + (q.2 * dv θ + q.2 * dv q.2) := by ring
  have r2 : (θ + q.2) * dv q.2 = θ * dv q.2 + q.2 * dv q.2 := by ring
  have r3 : q.2 * (dv θ + dv q.2) = q.2 * dv θ + q.2 * dv q.2 := by ring
  rw [r1, m1_add A (isWeilChar_add_of_properties A c1 c2) (isWeilChar_add_of_properties A c3 c4), m1_add A c1 c2, m1_add A c3 c4, trivialMult_irred_mul_dual_of_properties A h h, if_pos rfl] at ipp
  rw [r2, m1_add A c2 c4] at ipq
  rw [r3, m1_add A c3 c4] at iqp
  have cm := classScalarProduct_comm (S := p.1) (T := q.1)
  obtain ⟨a, u | u⟩ := exists_cons_eq_of_inner_add_eq p.1 q.1 (by omega)
  · have dp := dim_eq_apply_one_of_properties A op.2
    have dq := dim_eq_apply_one_of_properties A oq.2
    have dh := dim_eq_apply_one_of_properties A hθ
    have r : rk p.1 = n + rk q.1 := by
      have : ((rk p.1 : ℕ) : ℂ) = n + rk q.1 := by rw [← dp, e, Pi.add_apply, dh, dq]
      exact_mod_cast this
    rw [u, rk_cons] at r
    have da : dm a = n := by omega
    refine ⟨a, .canc _ q ?_ hq ⟨fun b m => ?_, by simpa [da] using hθ⟩, da⟩
    · have : (({a}, θ) : SupportCharacterPair x) + q = p := Prod.ext (by simp [u]) e.symm
      rw [this]; exact hp
    · rw [Multiset.mem_singleton.1 m]
      exact op.1 a (u ▸ Multiset.mem_cons_self a _)
  · exfalso
    have dp := dim_eq_apply_one_of_properties A op.2
    have dq := dim_eq_apply_one_of_properties A oq.2
    have dh := dim_eq_apply_one_of_properties A hθ
    have r : rk p.1 = n + rk q.1 := by
      have : ((rk p.1 : ℕ) : ℂ) = n + rk q.1 := by rw [← dp, e, Pi.add_apply, dh, dq]
      exact_mod_cast this
    rw [u, rk_cons] at r
    have := dim_pos_of_irred_of_properties A h
    omega
theorem cl_uniq (A : GaloisWeilCharacterProperties) (I : Iso) (P : Pre ψ 𝓑) {a : Cl x} (h : Sp 𝓑 ({a}, θ)) (h' : Sp 𝓑 ({a}, θ'))
    (i : IrC x n θ) (i' : IrC x n' θ') : θ = θ' := by
  have t := ((I x ψ 𝓑 P _ h).2.2 _ h').2
  rw [show ((({a}, θ') : SupportCharacterPair x)).2 = θ' from rfl, show ((({a}, θ) : SupportCharacterPair x)).2 = θ from rfl, trivialMult_irred_mul_dual_of_properties A i i'] at t
  by_contra c
  simp [c, scalarProduct_singleton_left] at t
end iso
theorem corE (A : GaloisWeilCharacterProperties) (I : Iso) : IrreducibleCharSingleClass := fun x ψ 𝓑 P S => ⟨fun _ _ h => iso.exists_sp_of_irC A I P S h, fun p h => by
  obtain ⟨f, hf⟩ : ∃ f : Cl x → G → ℂ, ∀ a θ, Sp 𝓑 ({a}, θ) → IrC x (dm a) θ → Sp 𝓑 ({a}, f a) ∧ IrC x (dm a) (f a) :=
    ⟨fun a => Classical.epsilon fun θ => Sp 𝓑 ({a}, θ) ∧ IrC x (dm a) θ, fun a θ u v => Classical.epsilon_spec (p := fun θ => Sp 𝓑 ({a}, θ) ∧ IrC x (dm a) θ) ⟨θ, u, v⟩⟩
  have step : ∀ M : Multiset (ℕ × (G → ℂ)), (∀ e ∈ M, IrC x e.1 e.2) → ∃ L : Multiset (Cl x),
      Sp 𝓑 (L, (M.map Prod.snd).sum) ∧ (∀ a ∈ L, Sp 𝓑 ({a}, f a) ∧ IrC x (dm a) (f a)) ∧ (L.map f).sum = (M.map Prod.snd).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, by rw [Multiset.map_zero, Multiset.sum_zero]; exact Sp.zero, by simp, by simp⟩
    | cons e M ih =>
      intro hM
      obtain ⟨L, l0, l1, l2⟩ := ih fun e' m => hM e' (Multiset.mem_cons_of_mem m)
      have he := hM e (Multiset.mem_cons_self e M)
      obtain ⟨a, sa, da⟩ := iso.exists_sp_of_irC A I P S he
      have he' : IrC x (dm a) e.2 := da ▸ he
      have fa := hf a e.2 sa he'
      have ea : f a = e.2 := iso.cl_uniq A I P fa.1 sa fa.2 he'
      refine ⟨a ::ₘ L, ?_, fun b m => ?_, ?_⟩
      · have := Sp.add _ _ sa l0
        simpa [Prod.mk_add_mk, Multiset.singleton_add] using this
      · rcases Multiset.mem_cons.1 m with rfl | m
        · exact fa
        · exact l1 b m
      · simp [l2, ea]
  obtain ⟨ok, -, fp⟩ := I x ψ 𝓑 P p h
  obtain ⟨M, hM, e, -⟩ := ((A x (rk p.1) 0 p.2 0).1 ok.2).2.2.2.1
  obtain ⟨L, l0, l1, l2⟩ := step M hM
  rw [e] at l0 l2
  have u1 := (fp p h).2
  have u2 := (fp _ l0).2
  have u3 := ((I x ψ 𝓑 P _ l0).2.2 _ l0).2
  have : p.1 = L := eq_of_classScalarProduct_eq (u1.trans u2.symm) (u2.trans u3.symm)
  exact ⟨f, this ▸ l1, this ▸ l2⟩⟩
end LocalLanglandsCorrespondence
end
end
section
set_option autoImplicit false
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X Filter WithZero SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.cst
open AutomorphicRepresentationsGL BaseChangeAndInduction LocalCoefficients.Stab
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
open LocalCoefficients (chr)
variable {x : Pt} {ψ : AddChar x.K Circle} {n : ℕ}
theorem eps_det (g : GoodPsi x ψ) {σ : x.W →* Mat n ℂ} (h : Smooth σ) : ∀ᶠ N : ℕ in atTop, ∀ α : x.Kˣ →* ℂˣ,
    Continuous α → N ≤ cond x α → ∀ w, IsAdditiveLinearisation ψ α (weilReciprocityMap x w) → ∀ s,
    epsPsi x ψ (parameterOfCharacter x (WeilDeligneTheory.ch σ * chQ x α)) s = (σ w).det * tate x (α * E.om x s) ψ (sd x ψ) ^ n := by
  filter_upwards [deligne_epsilon_twist_eq_det_mul_tate_pow g h, eventually_ge_atTop 1] with N H N1 α c hN w hw s
  rw [epsilon_parameter_eq_epsilon_mul_norm g (isCharacter_twist h c), mul_assoc, ← E.character_mul_normQuasicharacter (rec' classFieldTheory_of_reciprocity weil), H _ (c.mul (E.continuous_normQuasicharacter s)) (by rwa [E.conductor_mul_normQuasicharacter]) w
    (fun u hu => ?_) _ (psi'.sd x ψ g).1]
  rw [E.conductor_mul_normQuasicharacter] at hu
  have : od u = 0 := by
    have := (ClassFieldsTheory.H.add_eq_iff (a := (1 : x.K)) (ClassFieldsTheory.H.exp_lt (ClassFieldsTheory.H.sq_le.1 hu) (n := 0) (by omega))).2 (map_one _)
    rw [add_sub_cancel] at this
    exact completion_ord_eq_iff.2 this
  rw [MonoidHom.mul_apply, Units.val_mul, hw u hu, coe_normCharacter_eq_cpow, this]; simp
theorem gs (G : GoodPsi x ψ) {a : Cl x} (ha : Cu a) (σ : x.W →* Mat (dm a) ℂ) (hs : Smooth σ)
    (hd : ∀ w, (σ w).det = cc a (weilReciprocityMap x w)) : ∃ N : ℕ, ∀ α : Chr x, Continuous α → N ≤ cond x α →
    gam a (BaseChangeAndInduction.ch α) ψ = fun s => epsPsi x ψ (parameterOfCharacter x (WeilDeligneTheory.ch σ * chQ x α)) s := by
  have p := ha.pos
  have k := ha.gp G
  obtain ⟨g, e⟩ := out_good p
  have c := cl_out a
  generalize hq : a.out = q at g e c
  obtain ⟨n, ρ⟩ := q
  dsimp only at g e c
  generalize hd0 : dm a = d at σ hs hd e ⊢
  subst e
  obtain ⟨N, hN⟩ := LocalCoefficients.stab d (by omega) x ρ (cc a) σ ψ g (by rw [← c]; exact cc_spec g) hs hd G
  refine ⟨N, fun α cα l => ?_⟩
  have i : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric ψ ρ := BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [c]; exact p) (by rw [c]; exact k)
  have cu := cuspidal_charClass (x := x) cα
  have i' : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (chr x α) := BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class cu.pos (cu.gp G)
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE i.1 i'.1 (BaseChangeAndInduction.G.wt G i) (BaseChangeAndInduction.G.wt G i')
  obtain ⟨rfl, rfl, hε⟩ := (hN α (chr x α) cα l ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩).2 P Pd ε L
  rw [show BaseChangeAndInduction.ch α = cl (chr x α) from rfl, BaseChangeAndInduction.G.IsClassRankinSelbergData.gam G ⟨_, _, _, _, i, i', c, rfl, L⟩]
  funext s; simp [hε, evq]
theorem eventually_gD_eq_epsPsi (A : GaloisWeilCharacterProperties) {σ : x.W →* Mat n ℂ} (h : Smooth σ) : ∀ᶠ N : ℕ in atTop, ∀ α : Chr x, Continuous α →
    N ≤ cond x α → gD x ψ (WeilDeligneTheory.ch σ * chQ x α) = epsPsi x ψ (parameterOfCharacter x (WeilDeligneTheory.ch σ * chQ x α)) := by
  filter_upwards [L_stab h, L_stab h.dual] with N H H' α c l
  have d : dv (WeilDeligneTheory.ch σ * chQ x α) = WeilDeligneTheory.ch (dualMatrixRep₅ σ) * chQ x α⁻¹ := by
    rw [← ((A x 0 0 0 0).2.2.2.2.1 α 1 c).2.2]; funext g; simp only [dv, Pi.mul_apply, character_dualMatrixRep]
  funext s
  rw [gD, H α c l, d, H' α⁻¹ c.inv (by rwa [ClassFieldsTheory.H.cond_inv]), div_one, mul_one]
end LocalLanglandsCorrespondence.cst
end
end
section
set_option autoImplicit false
open scoped NumberField Classical Topology Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory Filter
noncomputable section
namespace LocalLanglandsCorrespondence.cst
open AutomorphicRepresentationsGL BaseChangeAndInduction
variable {x : Pt} {n m : ℕ}
def dg (χ : Chr x) (n : ℕ) : x.W →* Mat n ℂ where
  toFun w := Matrix.diagonal fun i => if i.val = 0 then (χ (weilReciprocityMap x w) : ℂ) else 1
  map_one' := by simp only [map_one, Units.val_one, ite_self]; exact Matrix.diagonal_one
  map_mul' v w := by rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> simp
theorem det_diagCharRep (χ : Chr x) (hn : 0 < n) (w : x.W) : (dg χ n w).det = χ (weilReciprocityMap x w) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [dg, Matrix.det_diagonal]
theorem trace_diagCharRep (χ : Chr x) (hn : 0 < n) (w : x.W) : (dg χ n w).trace = χ (weilReciprocityMap x w) + ((n - 1 : ℕ) : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [dg, Matrix.trace_diagonal, Fin.sum_univ_succ]
theorem ch_dg_eq_add_smul_triv (χ : Chr x) (hn : 0 < n) : WeilDeligneTheory.ch (dg χ n) = chQ x χ + ((n - 1 : ℕ) : ℂ) • WeilDeligneTheory.triv x.W := by
  funext g; by_cases h : g ∈ x.W
  · simp [WeilDeligneTheory.ch, subgroupExtendByZero₃, chQ, WeilDeligneTheory.triv, h, trace_diagCharRep χ hn]
  · simp [WeilDeligneTheory.ch, subgroupExtendByZero₃, chQ, WeilDeligneTheory.triv, h]
theorem rec_smooth (A : GaloisWeilCharacterProperties) {χ : Chr x} (c : Continuous χ) : ∃ N : Fld, FiniteDimensional ℚ N ∧
    ∀ g : x.W, (g : G) ∈ LocalInertiaGroup x.k x.P → (g : G) ∈ Gal N → χ (weilReciprocityMap x g) = 1 := by
  obtain ⟨σ, hs, -, e⟩ := ((A x 0 0 0 0).2.2.2.2.1 χ 1 c).1
  obtain ⟨N, fd, hN⟩ := hs
  refine ⟨N, fd, fun g a b => Units.ext ?_⟩
  have := congrFun e g
  simp [WeilDeligneTheory.ch, subgroupExtendByZero₃, chQ, g.2, hN g a b] at this
  simpa using this.symm
theorem smooth_dg (A : GaloisWeilCharacterProperties) {χ : Chr x} (c : Continuous χ) (n : ℕ) : Smooth (dg χ n) := by
  obtain ⟨N, fd, h⟩ := rec_smooth A c
  exact ⟨N, fd, fun g a b => by simp [dg, h g a b]⟩
def reindexedKronecker (σ : x.W →* Mat n ℂ) (σ' : x.W →* Mat m ℂ) : x.W →* Mat (n * m) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toMonoidHom.comp (WeilDeligneTheory.kron σ σ')
variable {σ : x.W →* Mat n ℂ} {σ' : x.W →* Mat m ℂ}
theorem det_reindexedKronecker (w : x.W) : (reindexedKronecker σ σ' w).det = (σ w).det ^ m * (σ' w).det ^ n := by
  simp [reindexedKronecker, WeilDeligneTheory.kron, Matrix.det_kronecker]
theorem trace_reindexedKronecker (w : x.W) : (reindexedKronecker σ σ' w).trace = (σ w).trace * (σ' w).trace := by
  rw [← Matrix.trace_kronecker]
  show Matrix.trace (Matrix.reindex finProdFinEquiv finProdFinEquiv (σ w ⊗ₖ σ' w)) = _
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp finProdFinEquiv.symm fun i => (σ w ⊗ₖ σ' w) i i
theorem ch_reindexedKronecker : WeilDeligneTheory.ch (reindexedKronecker σ σ') = WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ' := by
  funext g; by_cases h : g ∈ x.W <;> simp [WeilDeligneTheory.ch, subgroupExtendByZero₃, h, trace_reindexedKronecker]
theorem smooth_reindexedKronecker (hs : Smooth σ) (hs' : Smooth σ') : Smooth (reindexedKronecker σ σ') := by
  obtain ⟨N1, f1, h1⟩ := hs
  obtain ⟨N2, f2, h2⟩ := hs'
  obtain ⟨N, f, -, l1, l2⟩ := exists_normal_gal_le_gal f1 f2
  exact ⟨N, f, fun g a b => by simp [reindexedKronecker, WeilDeligneTheory.kron, h1 g a (l1 b), h2 g a (l2 b)]⟩
end LocalLanglandsCorrespondence.cst
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement

theorem proj {x y : Pt} (h : x.IsLocalExtension y) (θ φ : G → ℂ) (hθ : ∀ g ∉ y.W, θ g = 0)
    (hφ : ∀ g ∈ x.W, ∀ t ∈ x.W, φ (t⁻¹ * g * t) = φ g) :
    induceCharacter x.W y.W (θ * restrictConjCharacter y.W 1 φ) = induceCharacter x.W y.W θ * φ := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [induceCharacter, Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg]
    have key : ∀ c : x.W ⧸ y.W.subgroupOf x.W,
        θ ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) * restrictConjCharacter y.W 1 φ ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) =
        θ ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) * φ g := fun c => by
      by_cases hm : ((c.out⁻¹ * ⟨g, hg⟩ * c.out : x.W) : G) ∈ y.W
      · rw [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ hm]
        simp only [inv_one, one_mul, mul_one, Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hφ g hg _ c.out.2]
      · rw [hθ _ hm, zero_mul, zero_mul]
    rw [finsum_congr key]
    exact (finsum_mul _ _).symm
  · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]

theorem W_le_gal (a : Pt) : a.W ≤ Gal a.k := fun _ hg => ((weil.le a).2 hg).2

theorem isWeilChar_of_weilGroup_eq {a b : Pt} (e : a.P = b.P) (hW : a.W = b.W) {n : ℕ} {θ : G → ℂ} (h : IC a n θ) : IC b n θ := by
  obtain ⟨ρ, ⟨N, hN, hρ⟩, rfl⟩ := h
  refine ⟨ρ.comp (MulEquiv.subgroupCongr hW.symm).toMonoidHom, ⟨N, hN, fun g h1 h2 => ?_⟩, ?_⟩
  · refine hρ _ ?_ h2
    show (g : G) ∈ LocalInertiaGroup a.k a.P
    exact ⟨by rw [e]; exact h1.1, W_le_gal a (by rw [hW]; exact g.2)⟩
  · funext g
    by_cases hg : g ∈ b.W
    · simp only [ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (hW ▸ hg)]; rfl
    · simp only [ch, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (hW ▸ hg : g ∉ a.W)]

theorem congr {y y' : Pt} (e : y.P = y'.P) (e' : y.D = y'.D) :
    y.W = y'.W ∧ ∀ n θ, IC y n θ ↔ IC y' n θ := by
  obtain ⟨t, l, l', hD⟩ := ClassFieldsTheory.Loc.ex_sup e
  have hW : ∀ a : Pt, a.IsLocalExtension t → a.D ≤ t.D → t.W = a.W := fun a la hle => by
    rw [(weil.sub a t la).1]
    exact inf_eq_left.2 fun g hg => ((hle ((weil.le a).2 hg)).2)
  have w : y.W = y'.W := (hW y l (by rw [hD, ← e', inf_idem])).symm.trans
    (hW y' l' (by rw [hD, ← e', inf_idem]))
  exact ⟨w, fun n θ => ⟨isWeilChar_of_weilGroup_eq e w, isWeilChar_of_weilGroup_eq e.symm w.symm⟩⟩

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}

theorem rc : T.Rec := LocalCoefficients.Loc.WeilGroupRankOne.rc

theorem isWeilChar_apply_one (h : IC x n θ) : θ 1 = n := (isWeilCharacter_iff.1 h).one
theorem isWeilChar_eq_zero_of_not_mem (h : IC x n θ) {g : G} (hg : g ∉ x.W) : θ g = 0 := (isWeilCharacter_iff.1 h).not_mem hg
theorem isWeilChar_dual (h : IC x n θ) : IC x n (dv θ) := by
  obtain ⟨ρ, s, rfl⟩ := h
  exact ⟨dualMatrixRep₅ ρ, s.dual, (character_dualMatrixRep ρ).symm⟩
theorem isWeilChar_add (h : IC x n θ) (h' : IC x n' θ') : IC x (n + n') (θ + θ') :=
  isWeilCharacter_iff.2 ((isWeilCharacter_iff.1 h).add (isWeilCharacter_iff.1 h'))
theorem isWeilChar_mul (h : IC x n θ) (h' : IC x n' θ') : IC x (n * n') (θ * θ') :=
  isWeilCharacter_iff.2 ((isWeilCharacter_iff.1 h).mul (isWeilCharacter_iff.1 h'))
theorem isWeilChar_zero : IC x 0 0 := isWeilCharacter_iff.2 IsSmoothCharacterBounded.zero

theorem ic_of_irC (h : IrC x n θ) : IC x n θ := let ⟨σ, s, _, e⟩ := h; ⟨σ, s, e.symm⟩
theorem dim_pos_of_isIrredWeilChar (h : IrC x n θ) : 0 < n := let ⟨_, _, i, _⟩ := h; i.1
theorem irC_dv_of_irC (h : IrC x n θ) : IrC x n (dv θ) := by
  obtain ⟨σ, s, i, rfl⟩ := h
  exact ⟨dualMatrixRep₅ σ, s.dual, i.dual, character_dualMatrixRep σ⟩

def chi (x : Pt) (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : G → ℂ := p.1.1 * nrm x.k x.P p.2

theorem exists_isIrredWeilChar_chi (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : ∃ d, IrC x d (chi x p) := by
  obtain ⟨d, ρ, h1, h2, -, h4⟩ := p.1.2
  exact ⟨d, _, h1.tw weil _, h2.tw _, by rw [character_twist_weilNormHom, ← h4]; rfl⟩

theorem exists_eq_chi_of_isIrredWeilChar (h : IrC x n θ) : ∃ p, θ = chi x p := by
  obtain ⟨σ, s, i, rfl⟩ := h
  exact irr_form' weil s i

theorem isIrredWeilChar_mul_of_dim_one (h : IrC x n θ) (h' : IC x 1 θ') : IrC x n (θ * θ') := by
  obtain ⟨σ, ⟨N, hN, s⟩, i, rfl⟩ := h
  obtain ⟨ρ, ⟨N', hN', s'⟩, rfl⟩ := h'
  obtain ⟨L, l1, -, l3, l4⟩ := exists_normal_gal_le_gal hN hN'
  refine ⟨twR (Matrix.detMonoidHom.comp ρ) σ, ⟨L, l1, fun g a b => ?_⟩, i.tw _, ?_⟩
  · simp [twistRep_apply₅, s g a (l3 b), s' g a (l4 b)]
  · funext g
    by_cases hg : g ∈ x.W
    · simp only [ch, Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, twistRep_apply₅, Matrix.trace_smul, MonoidHom.comp_apply,
        Matrix.coe_detMonoidHom, Matrix.det_fin_one, Matrix.trace_fin_one, smul_eq_mul, mul_comm]
    · simp [ch, subgroupExtendByZero_of_not_mem _ hg]

theorem isCharacter_chQ {μ : x.Kˣ →* ℂˣ} (hμ : Continuous μ) : IC x 1 (chQ x μ) := (rc.ch1 x _).2 ⟨μ, hμ, rfl⟩
theorem isIrredWeilChar_reciprocityChar {μ : x.Kˣ →* ℂˣ} (hμ : Continuous μ) : IrC x 1 (chQ x μ) := by
  obtain ⟨ρ, s, e⟩ := isCharacter_chQ hμ
  exact ⟨ρ, s, irred_one ρ, e.symm⟩
theorem reciprocityChar_mul (μ ν : x.Kˣ →* ℂˣ) : chQ x (μ * ν) = chQ x μ * chQ x ν := by
  funext g
  by_cases hg : g ∈ x.W
  · simp [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem dual_reciprocityChar (μ : x.Kˣ →* ℂˣ) : dv (chQ x μ) = chQ x μ⁻¹ := by
  funext g
  by_cases hg : g ∈ x.W
  · have : (⟨g⁻¹, inv_mem hg⟩ : x.W) = (⟨g, hg⟩ : x.W)⁻¹ := rfl
    simp only [dv, chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (inv_mem hg), this, map_inv, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val]
  · have : g⁻¹ ∉ x.W := fun e => hg (by simpa using inv_mem e)
    simp [dv, chQ, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ this]
theorem reciprocityChar_one_eq_triv (x : Pt) : chQ x 1 = WeilDeligneTheory.triv x.W := by
  funext g
  by_cases hg : g ∈ x.W
  · simp [chQ, WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [chQ, WeilDeligneTheory.triv, subgroupExtendByZero_of_not_mem _ hg]
theorem mul_reciprocityChar_one (h : IC x n θ) : θ * chQ x 1 = θ := by
  funext g
  by_cases hg : g ∈ x.W
  · simp [reciprocityChar_one_eq_triv, WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [isWeilChar_eq_zero_of_not_mem h hg]
theorem ic1 (h : IC x 1 θ) : ∃ μ : x.Kˣ →* ℂˣ, Continuous μ ∧ θ = chQ x μ := (rc.ch1 x θ).1 h

theorem isWeilChar_restrict {y : Pt} (l : x.IsLocalExtension y) (h : IC x n θ) : IC y n (restrictConjCharacter y.W 1 θ) := by
  have s := (weil.sub x y l).1
  refine ((isWeilCharacter_iff.1 h).res (fun g hg => ?_) (fun g hg => ?_)).isWeilCharacter₂
  · have : g ∈ y.W := hg
    rw [s] at this; simpa using this.1
  · refine ⟨by rw [l.2]; simpa using hg.1, ?_⟩
    simpa using Gal_anti l.1 hg.2
theorem restrict_reciprocityChar_eq_comp_norm {y : Pt} (l : x.IsLocalExtension y) (μ : x.Kˣ →* ℂˣ) (h : x.k ≤ y.k) :
    restrictConjCharacter y.W 1 (chQ x μ) = chQ y (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP x y h)) := by
  funext g
  by_cases hg : g ∈ y.W
  · have hx : g ∈ x.W := by have := (weil.sub x y l).1 ▸ hg; exact this.1
    rw [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ hg]
    simp only [inv_one, one_mul, mul_one, chQ, subgroupExtendByZero_of_mem₂ _ hx, subgroupExtendByZero_of_mem₂ _ hg, MonoidHom.comp_apply]
    congr 2
    exact Units.ext ((rc.norm x y l ⟨g, hx⟩ ⟨g, hg⟩ rfl).trans (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).symm)
  · simp [restrictConjCharacter, chQ, subgroupExtendByZero_of_not_mem _ hg]

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}

theorem dec_sum (h : IC x n θ) : ((dec x.k x.P θ).map (chi x)).sum = θ := character_decomposition.ex x n θ h
theorem dec_eq (h : IC x n θ) {M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)} (hM : (M.map (chi x)).sum = θ) :
    dec x.k x.P θ = M :=
  character_decomposition.inj x ((dec_sum h).trans hM.symm)

theorem m1_add (h : IC x n θ) (h' : IC x n' θ') : m1 x (θ + θ') = m1 x θ + m1 x θ' := by
  unfold m1
  rw [dec_eq (isWeilChar_add h h') (M := dec x.k x.P θ + dec x.k x.P θ')
    (by rw [Multiset.map_add, Multiset.sum_add, dec_sum h, dec_sum h']), Multiset.count_add]
theorem m1_zero : m1 x 0 = 0 := by
  unfold m1; rw [dec_eq isWeilChar_zero (M := 0) (by simp)]; simp

theorem exists_ic_multiset_sum (M : Multiset (G → ℂ)) (hM : ∀ c ∈ M, ∃ n, IC x n c) : ∃ n, IC x n M.sum := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using isWeilChar_zero⟩
  | cons a M ih =>
    obtain ⟨m, hm⟩ := ih fun c hc => hM c (Multiset.mem_cons_of_mem hc)
    obtain ⟨k, hk⟩ := hM a (Multiset.mem_cons_self _ _)
    exact ⟨k + m, by simpa using isWeilChar_add hk hm⟩
theorem m1_multiset_sum (M : Multiset (G → ℂ)) (hM : ∀ c ∈ M, ∃ n, IC x n c) :
    m1 x M.sum = (M.map (m1 x)).sum := by
  induction M using Multiset.induction_on with
  | empty => simpa using m1_zero
  | cons a M ih =>
    have hM' : ∀ c ∈ M, ∃ n, IC x n c := fun c hc => hM c (Multiset.mem_cons_of_mem hc)
    obtain ⟨m, hm⟩ := exists_ic_multiset_sum M hM'
    obtain ⟨k, hk⟩ := hM a (Multiset.mem_cons_self _ _)
    rw [Multiset.sum_cons, m1_add hk hm, ih hM', Multiset.map_cons, Multiset.sum_cons]

theorem dv_multiset_sum {α : Type} (M : Multiset α) (f : α → G → ℂ) :
    dv (M.map f).sum = (M.map fun a => dv (f a)).sum := by
  funext g; simp only [dv, multiset_map_sum_apply₃]
theorem resC_multiset_sum {α : Type} (H : Subgroup G) (M : Multiset α) (f : α → G → ℂ) :
    restrictConjCharacter H 1 (M.map f).sum = (M.map fun a => restrictConjCharacter H 1 (f a)).sum := by
  funext g
  by_cases hg : g ∈ H
  · simp only [restrictConjCharacter, multiset_map_sum_apply₃, subgroupExtendByZero_of_mem₂ _ hg]
  · simp only [restrictConjCharacter, multiset_map_sum_apply₃, subgroupExtendByZero_of_not_mem _ hg, Multiset.map_const', Multiset.sum_replicate, smul_zero]

def dl (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : BoundedIrreducibleWeilCharacter x.k x.P × ℝ := (⟨fun g => p.1.1 g⁻¹, isIrr_dual p.1⟩, -p.2)
theorem dualIndex_dualIndex (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : dl (dl p) = p := by
  obtain ⟨a, s⟩ := p
  simp only [dl, inv_inv, neg_neg]
  rfl
theorem dualIndex_injective : Function.Injective (dl (x := x)) := fun p q e => by rw [← dualIndex_dualIndex p, e, dualIndex_dualIndex]
theorem chi_dualIndex (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : chi x (dl p) = dv (chi x p) := by
  funext g
  by_cases hg : g ∈ x.W
  · simp only [chi, dl, dv, Pi.mul_apply, nrm_inv weil x _ hg, Complex.ofReal_neg]
  · have : g⁻¹ ∉ x.W := fun e => hg (by simpa using inv_mem e)
    simp [chi, dl, dv, BoundedIrreducibleWeilCharacter.not_mem _ this]
theorem dualIndex_trivial : dl (trivialIrreducibleWeilCharacter x.k x.P, 0) = (trivialIrreducibleWeilCharacter x.k x.P, 0) := by
  simp only [dl, neg_zero]
  refine Prod.ext (Subtype.ext ?_) rfl
  funext g
  by_cases hg : g ∈ x.W
  · simp [trivialIrreducibleWeilCharacter, WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (inv_mem hg)]
  · have : g⁻¹ ∉ x.W := fun e => hg (by simpa using inv_mem e)
    simp [trivialIrreducibleWeilCharacter, WeilDeligneTheory.triv, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ this]
theorem decomposition_dualChar (h : IC x n θ) : dec x.k x.P (dv θ) = (dec x.k x.P θ).map dl :=
  dec_eq (isWeilChar_dual h) (by
    rw [Multiset.map_map]
    conv_rhs => rw [← dec_sum h, dv_multiset_sum]
    simp only [Function.comp_def, chi_dualIndex])
theorem trivialMult_dualChar (h : IC x n θ) : m1 x (dv θ) = m1 x θ := by
  unfold m1
  rw [decomposition_dualChar h, ← dualIndex_trivial, Multiset.count_map_eq_count' _ _ dualIndex_injective, dualIndex_trivial]

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement Complex
variable {x : Pt}

theorem nrm_mul_neg (z : ℂ) (g : G) : nrm x.k x.P z g * nrm x.k x.P (-z) g = 1 := by
  rw [← Pi.mul_apply, ← nrm_add weil, add_neg_cancel, nrm_zero]; rfl

theorem count_trivial_mul_dual_irred (a b : BoundedIrreducibleWeilCharacter x.k x.P) :
    (boundedConstituents x.k x.P (a.1 * fun g => b.1 g⁻¹)).count (trivialIrreducibleWeilCharacter x.k x.P) = if a = b then 1 else 0 := by
  obtain ⟨n, N, t, ρ, h1, h2, h3, h4⟩ := a.fin weil
  obtain ⟨n', N', t', ρ', h1', h2', h3', h4'⟩ := b.fin weil
  obtain ⟨L, l1, l2, l3, l4⟩ := exists_normal_gal_le_gal h1 h1'
  have := gal_fi l1
  let U := (Gal L).subgroupOf x.W
  have hα : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) (trc ρ) := ⟨n, ρ, coef_leftInvariantFunctions_iff.2 fun u hu => h2 u (l3 hu), h3, rfl⟩
  have hβ : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) (trc ρ') := ⟨n', ρ', coef_leftInvariantFunctions_iff.2 fun u hu => h2' u (l4 hu), h3', rfl⟩
  have key : ∀ (M : Multiset (x.W → ℂ)) (s : ℝ), (∀ m ∈ M, IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) m) →
      (boundedConstituents x.k x.P (subgroupExtendByZero₃ M.sum * nrm x.k x.P (s * I))).map (·.1) =
        M.map fun m => subgroupExtendByZero₃ m * nrm x.k x.P (s * I) := fun M s hM => by
    obtain ⟨M', e⟩ := exists_multiset_map_eq₂ (fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.1)
      (M.map fun m => subgroupExtendByZero₃ m * nrm x.k x.P (s * I)) fun b hb => by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hb
        obtain ⟨n, σ, k1, k2, rfl⟩ := hM m hm
        rw [coef_leftInvariantFunctions_iff] at k1
        exact ⟨⟨_, isIrr_tw weil ⟨_, n, σ, ⟨L, l1, fun g _ hg => k1 g hg⟩, k2, bdd_fin U k1, rfl⟩
          (by simp)⟩, rfl⟩
    rw [boundedConstituents_eq_of_sum_eq weil (M := M'), e]
    rw [e, Multiset.sum_map_mul_right, subgroupExtendByZero_sum]
  obtain ⟨_, c1⟩ := hα.ch
  obtain ⟨_, c3⟩ := hβ.dual_fin.ch
  obtain ⟨M, m1, m2, -⟩ := (c1.mul c3).dec
  set s : ℝ := t - t'
  have hs : (t : ℂ) * I + -((t' : ℂ) * I) = (s : ℂ) * I := by simp only [s]; push_cast; ring
  have e1 : a.1 * (fun g => b.1 g⁻¹) = subgroupExtendByZero₃ M.sum * nrm x.k x.P (s * I) := by
    rw [h4, h4', m2]
    funext g
    by_cases hg : g ∈ x.W
    · have k := congrFun (nrm_add weil x ((t : ℂ) * I) (-((t' : ℂ) * I))) g
      rw [hs] at k
      simp only [Pi.mul_apply, ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (inv_mem hg), nrm_inv weil x _ hg, k]
      simp only [trc]
      rw [show (⟨g⁻¹, inv_mem hg⟩ : x.W) = ⟨g, hg⟩⁻¹ from rfl]; ring
    · simp [ch, subgroupExtendByZero_of_not_mem _ hg]
  set ε : x.W → ℂ := fun w => nrm x.k x.P (-(s * I)) w
  have hF : ∀ m : x.W → ℂ, (WeilDeligneTheory.triv x.W = subgroupExtendByZero₃ m * nrm x.k x.P (s * I)) ↔ ε = m := fun m => by
    constructor
    · intro e; funext w
      have := congrFun e w
      simp only [WeilDeligneTheory.triv, Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ w.2] at this
      have k := nrm_mul_neg (x := x) ((s : ℂ) * I) w
      simp only [ε]
      calc _ = m w * nrm x.k x.P (↑s * I) w * nrm x.k x.P (-(↑s * I)) w := by rw [← this, one_mul]
        _ = m w := by rw [mul_assoc, k, mul_one]
    · rintro rfl; funext g
      by_cases hg : g ∈ x.W
      · simp only [WeilDeligneTheory.triv, Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, ε]
        rw [mul_comm, nrm_mul_neg]
      · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_not_mem _ hg]
  have hc : (boundedConstituents x.k x.P (a.1 * fun g => b.1 g⁻¹)).count (trivialIrreducibleWeilCharacter x.k x.P) = M.count ε := by
    rw [← Multiset.count_map_eq_count' (fun a : BoundedIrreducibleWeilCharacter x.k x.P => a.1) _ Subtype.val_injective, e1, key M s m1,
      Multiset.count_map, Multiset.count_eq_card_filter_eq]
    exact congrArg _ (Multiset.filter_congr fun m _ => hF m)
  rw [hc]
  set χε : x.W →* ℂ := weilNormHom weil x (-(s * I))
  have hb : b.1 = subgroupExtendByZero₃ (trc (twR χε ρ')) * nrm x.k x.P (t * I) := by
    rw [h4']; funext g
    by_cases hg : g ∈ x.W
    · simp only [Pi.mul_apply, ch, subgroupExtendByZero_of_mem₂ _ hg, trc, twistRep_apply₅, Matrix.trace_smul, smul_eq_mul]
      have k := congrFun (nrm_add weil x (-((s : ℂ) * I)) ((t : ℂ) * I)) g
      rw [show -((s : ℂ) * I) + (t : ℂ) * I = (t' : ℂ) * I by simp only [s]; push_cast; ring] at k
      rw [k]
      show _ = nrm x.k x.P (-(↑s * I)) g * _ * _
      simp only [Pi.mul_apply]; ring
    · simp [ch, subgroupExtendByZero_of_not_mem _ hg]
  have hab : a = b ↔ trc ρ = trc (twR χε ρ') := by
    constructor
    · intro e; funext w
      have := congrFun (congrArg Subtype.val e) w
      rw [h4, hb] at this
      simp only [Pi.mul_apply, ch, subgroupExtendByZero_of_mem₂ _ w.2] at this
      exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (nrm_mul_neg (x := x) ((t : ℂ) * I) w)) this
    · intro e; apply Subtype.ext; rw [h4, hb, ← e]; rfl
  by_cases hε : ∀ u ∈ U, ε u = 1
  · have hγ : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) (trc (twR χε ρ')) := ⟨n', _, coef_leftInvariantFunctions_iff.2 fun u hu => by
      simp [twistRep_apply₅, h2' u (l4 hu), show χε u = 1 from hε u hu], h3'.tw _, rfl⟩
    have hεA : IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) ε := ⟨1, (Matrix.scalar (Fin 1) : ℂ →+* Mat 1 ℂ).toMonoidHom.comp χε,
      coef_leftInvariantFunctions_iff.2 fun u hu => by simp [show χε u = 1 from hε u hu], irred_one _, by
        funext w; simp [trc, Matrix.trace_fin_one, ε, χε, weilNormHom]⟩
    obtain ⟨T, _, r, hr⟩ := exists_reps ⊤ U inferInstance
    haveI : Nonempty T := ⟨(hr.ex 1 (Subgroup.mem_top _)).choose⟩
    have o1 := sum_mul_inv_eq_count_mul_card hr hεA M m1
    have o2 := orth hr hα hγ
    have e3 : ∀ w, M.sum w * ε w⁻¹ = trc ρ w * trc (twR χε ρ') w⁻¹ := fun w => by
      rw [m2]; show _ * χε w⁻¹ = _
      simp only [Pi.mul_apply, trc, twistRep_apply₅, Matrix.trace_smul, smul_eq_mul]; ring
    simp only [e3] at o1
    rw [o1] at o2
    have hT : (Fintype.card T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    by_cases hh : a = b
    · rw [if_pos (hab.1 hh)] at o2
      rw [if_pos hh]
      exact_mod_cast mul_right_cancel₀ hT (o2.trans (one_mul _).symm)
    · rw [if_neg (fun e => hh (hab.2 e))] at o2
      rw [if_neg hh]
      exact_mod_cast (mul_eq_zero.1 o2).resolve_right hT
  · push_neg at hε
    obtain ⟨u, hu, hne⟩ := hε
    have e1' : ε 1 = 1 := map_one χε
    have h0 : M.count ε = 0 := Multiset.count_eq_zero.2 fun hm => hne (by
      have := ((m1 ε hm).fin hu 1).1
      rwa [one_mul, e1'] at this)
    rw [h0, if_neg]
    intro e
    apply hne
    have k1 := congrFun (hab.1 e) u
    have k2 := congrFun (hab.1 e) 1
    simp only [trc, twistRep_apply₅, Matrix.trace_smul, smul_eq_mul, h2 u (l3 hu), h2' u (l4 hu), map_one,
      Matrix.trace_one, Fintype.card_fin, mul_one, one_mul] at k1 k2
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h3.1.ne'
    show χε u = 1
    have : (χε u - 1) * n = 0 := by rw [k2] at k1 ⊢; linear_combination -k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hn)

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}

theorem chi_inj : Function.Injective (chi x) := fun p q e => by
  have := character_decomposition.inj x (a₁ := {p}) (a₂ := {q})
    (by simp only [Multiset.map_singleton, Multiset.sum_singleton]; exact e)
  simpa using this

theorem m1_chi (p q : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : m1 x (chi x p * dv (chi x q)) = if p = q then 1 else 0 := by
  obtain ⟨dp, hp⟩ := exists_isIrredWeilChar_chi p
  obtain ⟨dq, hq⟩ := exists_isIrredWeilChar_chi q
  set c : G → ℂ := p.1.1 * (dl q).1.1
  obtain ⟨k1, -, b1⟩ := BoundedIrreducibleWeilCharacter.isB (b := True) p.1
  obtain ⟨k2, -, b2⟩ := BoundedIrreducibleWeilCharacter.isB (b := True) (dl q).1
  have hd := (b1.mul b2).sum_boundedConstituents
  have e : chi x p * dv (chi x q) = (((boundedConstituents x.k x.P c).map fun d => (d, p.2 - q.2)).map (chi x)).sum := by
    rw [← chi_dualIndex, Multiset.map_map]
    simp only [Function.comp_def, chi]
    rw [Multiset.sum_map_mul_right, hd]
    simp only [chi, dl]
    rw [mul_mul_mul_comm, ← nrm_add weil]
    push_cast; ring_nf
  unfold m1
  rw [dec_eq (isWeilChar_mul (ic_of_irC hp) (isWeilChar_dual (ic_of_irC hq))) e.symm]
  by_cases h2 : p.2 = q.2
  · rw [show p.2 - q.2 = 0 by rw [h2, sub_self]]
    rw [Multiset.count_map_eq_count' (fun d => (d, (0 : ℝ))) _ (fun _ _ e => congrArg Prod.fst e)]
    show Multiset.count _ (boundedConstituents x.k x.P (p.1.1 * fun g => q.1.1 g⁻¹)) = _
    rw [count_trivial_mul_dual_irred]
    by_cases h1 : p.1 = q.1
    · rw [if_pos h1, if_pos (Prod.ext h1 h2)]
    · rw [if_neg h1, if_neg fun e => h1 (congrArg Prod.fst e)]
  · rw [if_neg fun e => h2 (congrArg Prod.snd e), Multiset.count_eq_zero]
    intro hm
    obtain ⟨d, -, hd⟩ := Multiset.mem_map.1 hm
    exact h2 (sub_eq_zero.1 (congrArg Prod.snd hd))

theorem trivialMult_irred_mul_dual (h : IrC x n θ) (h' : IrC x n' θ') : m1 x (θ * dv θ') = if θ = θ' then 1 else 0 := by
  obtain ⟨p, rfl⟩ := exists_eq_chi_of_isIrredWeilChar h
  obtain ⟨q, rfl⟩ := exists_eq_chi_of_isIrredWeilChar h'
  rw [m1_chi]
  by_cases e : p = q
  · rw [if_pos e, if_pos (congrArg _ e)]
  · rw [if_neg e, if_neg fun e' => e (chi_inj e')]

theorem exists_isWeilChar_chi (p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) : ∃ d, IC x d (chi x p) :=
  let ⟨d, h⟩ := exists_isIrredWeilChar_chi p; ⟨d, ic_of_irC h⟩

theorem of_m1 (h : IC x n θ) (h1 : m1 x (θ * dv θ) = 1) : IrC x n θ := by
  set D := dec x.k x.P θ
  have hD := dec_sum h
  have eθ : θ * dv θ = (D.map fun p => (D.map fun q => chi x p * dv (chi x q)).sum).sum := by
    conv_lhs => rw [← hD, dv_multiset_sum]
    rw [← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [← Multiset.sum_map_mul_left]
  have hin : ∀ p, ∃ d, IC x d ((D.map fun q => chi x p * dv (chi x q)).sum) := fun p =>
    exists_ic_multiset_sum _ fun c hc => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hc
      obtain ⟨d, hd⟩ := exists_isWeilChar_chi p
      obtain ⟨d', hd'⟩ := exists_isWeilChar_chi q
      exact ⟨_, isWeilChar_mul hd (isWeilChar_dual hd')⟩
  have hm : m1 x (θ * dv θ) = (D.map fun p => (D.map fun q => if p = q then 1 else 0).sum).sum := by
    rw [eθ, m1_multiset_sum _ fun c hc => by obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hc; exact hin p,
      Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, m1_multiset_sum _ fun c hc => by
      obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hc
      obtain ⟨d, hd⟩ := exists_isWeilChar_chi p
      obtain ⟨d', hd'⟩ := exists_isWeilChar_chi q
      exact ⟨_, isWeilChar_mul hd (isWeilChar_dual hd')⟩, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun q _ => m1_chi p q
  rw [hm] at h1
  have lb : Multiset.card D • 1 ≤ (D.map fun p => (D.map fun q => if p = q then 1 else 0).sum).sum := by
    rw [← Multiset.card_map (fun p => (D.map fun q => if p = q then 1 else 0).sum) D]
    refine Multiset.card_nsmul_le_sum fun s hs => ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hs
    have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun q => if p = q then 1 else 0) hp)
    simpa using this
  rw [h1, smul_eq_mul, mul_one] at lb
  have hne : D ≠ 0 := fun e => by rw [e] at h1; simp at h1
  obtain ⟨p, hp⟩ := Multiset.card_eq_one.1 (le_antisymm lb (Multiset.card_pos.2 hne))
  have hD' : (D.map (chi x)).sum = θ := hD
  rw [hp, Multiset.map_singleton, Multiset.sum_singleton] at hD'
  obtain ⟨d, hd⟩ := exists_isIrredWeilChar_chi p
  rw [hD'] at hd
  have : d = n := by exact_mod_cast (isWeilChar_apply_one (ic_of_irC hd)).symm.trans (isWeilChar_apply_one h)
  rw [← this]; exact hd

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}

theorem exists_irred_decomposition_of_isWeilChar (h : IC x n θ) : ∃ M : Multiset (ℕ × (G → ℂ)), (∀ a ∈ M, IrC x a.1 a.2) ∧
    (M.map Prod.snd).sum = θ ∧ (M.map Prod.fst).sum = n := by
  let d : BoundedIrreducibleWeilCharacter x.k x.P × ℝ → ℕ := fun p => (exists_isIrredWeilChar_chi p).choose
  have hd : ∀ p, IrC x (d p) (chi x p) := fun p => (exists_isIrredWeilChar_chi p).choose_spec
  refine ⟨(dec x.k x.P θ).map fun p => (d p, chi x p), fun a ha => ?_, ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 ha; exact hd p
  · rw [Multiset.map_map]; exact dec_sum h
  · apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_multiset_sum, Multiset.map_map, Multiset.map_map, ← isWeilChar_apply_one h]
    conv_rhs => rw [← dec_sum h, multiset_map_sum_apply₃]
    congr 1
    exact Multiset.map_congr rfl fun p _ => (isWeilChar_apply_one (ic_of_irC (hd p))).symm

section blk
variable {T : Type} [Fintype T] {S U : Subgroup G} {r : T → G} (hr : Reps S U r) (hUS : U ≤ S) {m : ℕ}
  (σ : U →* Mat m ℂ) (t0 : T)
def blk (van : ∀ (g : U) (p q : T × Fin m), p.1 ≠ t0 → q.1 = t0 → inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g) p q = 0) :
    U →* Matrix {p : T × Fin m // p.1 ≠ t0} {p : T × Fin m // p.1 ≠ t0} ℂ where
  toFun g := Matrix.of fun i j => inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g) i.1 j.1
  map_one' := by
    ext i j
    simp only [map_one, Matrix.of_apply, Matrix.one_apply, Subtype.ext_iff]
  map_mul' g g' := by
    ext i j
    simp only [map_mul, Matrix.of_apply, Matrix.mul_apply]
    conv_lhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun s : T × Fin m => s.1 ≠ t0)]
    have : ∑ s : {s : T × Fin m // ¬ s.1 ≠ t0}, inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g) i.1 s.1 *
        inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g') s.1 j.1 = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [van g i.1 s.1 i.2 (not_not.1 s.2), zero_mul]
    rw [this, add_zero]

theorem blk_trace (van : ∀ (g : U) (p q : T × Fin m), p.1 ≠ t0 → q.1 = t0 →
    inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g) p q = 0) (h0 : r t0 ∈ U) (g : U) :
    (inducedMatrixRep₃ hr σ (Subgroup.inclusion hUS g)).trace = ch σ g + (blk hr hUS σ t0 van g).trace := by
  rw [Matrix.trace, ← Fintype.sum_subtype_add_sum_subtype (fun s : T × Fin m => s.1 ≠ t0), add_comm]
  congr 1
  let e : {p : T × Fin m // ¬ p.1 ≠ t0} ≃ Fin m :=
    { toFun := fun p => p.1.2
      invFun := fun i => ⟨(t0, i), not_not.2 rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨t, i⟩, hp⟩ := p
        have : t = t0 := not_not.1 hp
        subst this; rfl
      right_inv := fun i => rfl }
  rw [← Equiv.sum_comp e.symm]
  have := character_conj₃ σ h0 g
  rw [character_eq_trace_extendByZero₂] at this
  rw [← this, Matrix.trace]
  rfl
end blk

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence.ga
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
variable {n' : ℕ} {θ' : G → ℂ}

theorem mackey {x y : Pt} (l : x.IsLocalExtension y) (h : IC y n' θ') :
    ∃ k R, IC y k R ∧ restrictConjCharacter y.W 1 (induceCharacter x.W y.W θ') = θ' + R := by
  obtain ⟨σ, ⟨N, hN, a'⟩, rfl⟩ := h
  obtain ⟨f, -, -, -, hfi, -⟩ := (weil.sub x y l).2
  have hyx : y.W ≤ x.W := fun g hg => by
    have := hg; rw [(weil.sub x y l).1] at this; exact this.1
  obtain ⟨T, _, r, hr⟩ := exists_reps x.W y.W hfi
  obtain ⟨t0, ht0⟩ := hr.ex 1 (one_mem _)
  have h0 : r t0 ∈ y.W := by simpa using inv_mem ht0
  have van : ∀ (g : y.W) (p q : T × Fin n'), p.1 ≠ t0 → q.1 = t0 →
      inducedMatrixRep₃ hr σ (Subgroup.inclusion hyx g) p q = 0 := by
    intro g p q hp hq
    simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply]
    rw [subgroupExtendByZero_of_not_mem]; · rfl
    intro hm
    rw [hq, Subgroup.coe_inclusion] at hm
    apply hp
    apply hr.inj
    have := y.W.mul_mem hm (y.W.mul_mem (y.W.mul_mem (inv_mem h0) (inv_mem g.2)) h0)
    simpa [mul_assoc] using this
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_normal_gal_le_gal hN y.fd
  have triv : ∀ g : y.W, (g : G) ∈ LocalInertiaGroup y.k y.P → (g : G) ∈ Gal M →
      inducedMatrixRep₃ hr σ (Subgroup.inclusion hyx g) = 1 := by
    intro g u v
    rw [← map_one (inducedMatrixRep₃ hr σ)]
    ext p q
    have k1 : (r p.1)⁻¹ * g * r p.1 ∈ Gal M := by simpa using m2.conj_mem _ v (r p.1)⁻¹
    have u1 : (g : G) ∈ Ine x.P := by rw [l.2]; exact u.1
    have k2 : (r p.1)⁻¹ * g * r p.1 ∈ LocalInertiaGroup y.k y.P := ⟨by
      show _ ∈ Ine y.P
      rw [← l.2, ← mem_Ine_smul, mem_Dec.1 ((weil.le x).2 (hr.mem _)).1]; exact u1, m4 k1⟩
    have := subgroupExtendByZero_coe_mul σ ⟨_, (weil.le y).1 k2⟩ ((r p.1)⁻¹ * r q.1)
    rw [a' _ k2 (m3 k1), one_mul] at this
    simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one,
      Subgroup.coe_inclusion, ← this]
    simp [mul_assoc]
  obtain ⟨ρ', e, h1, h2, h3⟩ := exists_fin (blk hr hyx σ t0 van)
    (m := Fintype.card {p : T × Fin n' // p.1 ≠ t0}) rfl
  refine ⟨_, ch ρ', ⟨ρ', ⟨M, m1, fun g u v => h2 g ?_⟩, rfl⟩, ?_⟩
  · ext i j
    show inducedMatrixRep₃ hr σ (Subgroup.inclusion hyx g) i.1 j.1 = (1 : Matrix _ _ ℂ) i j
    rw [triv g u v]
    simp [Matrix.one_apply, Subtype.ext_iff]
  · funext g
    by_cases hg : g ∈ y.W
    · rw [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ hg, Pi.add_apply, show ch ρ' g = (ρ' ⟨g, hg⟩).trace from subgroupExtendByZero_of_mem₂ _ hg, h3]
      simp only [inv_one, one_mul, mul_one]
      rw [induceCharacter_eq_sum hr _ (fun u _ hu => character_conj₃ σ hu) (hyx hg)]
      have := blk_trace hr hyx σ t0 van h0 ⟨g, hg⟩
      rw [trace_inducedMatrixRep₂] at this
      exact this
    · simp [restrictConjCharacter, ch, subgroupExtendByZero_of_not_mem _ hg]

theorem constituent {x y : Pt} (l : x.IsLocalExtension y) (h : IrC y n' θ') :
    ∃ m φ, IrC x m φ ∧ m1 y (restrictConjCharacter y.W 1 φ * dv θ') ≠ 0 := by
  obtain ⟨k, R, hR, eR⟩ := mackey l (ic_of_irC h)
  have hI := (IsSmoothCharacterBounded.ind weil l (isWeilCharacter_iff.1 (ic_of_irC h))).isWeilCharacter₂
  obtain ⟨M, hM, hs, -⟩ := exists_irred_decomposition_of_isWeilChar hI
  by_contra hc
  push_neg at hc
  have tot : m1 y (restrictConjCharacter y.W 1 (induceCharacter x.W y.W θ') * dv θ') = 0 := by
    rw [← hs, resC_multiset_sum, ← Multiset.sum_map_mul_right, m1_multiset_sum]
    · rw [Multiset.map_map]
      exact Multiset.sum_eq_zero fun c hc' => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc'
        exact hc a.1 a.2 (hM a ha)
    · intro c hc'
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hc'
      exact ⟨_, isWeilChar_mul (isWeilChar_restrict l (ic_of_irC (hM a ha))) (isWeilChar_dual (ic_of_irC h))⟩
  rw [eR, add_mul, m1_add (isWeilChar_mul (ic_of_irC h) (isWeilChar_dual (ic_of_irC h))) (isWeilChar_mul hR (isWeilChar_dual (ic_of_irC h))),
    trivialMult_irred_mul_dual h h, if_pos rfl] at tot
  omega

end LocalLanglandsCorrespondence.ga
end
end
section
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
namespace ga
variable {x : Pt} {n n' : ℕ} {θ θ' : G → ℂ}

theorem isWeilChar_properties (h : IC x n θ) : θ 1 = n ∧ (∀ g ∉ x.W, θ g = 0) ∧ IC x n (dv θ) ∧
    (∃ M : Multiset (ℕ × (G → ℂ)), (∀ a ∈ M, IrC x a.1 a.2) ∧ (M.map Prod.snd).sum = θ ∧
      (M.map Prod.fst).sum = n) ∧
    (IC x n' θ' → IC x (n + n') (θ + θ') ∧ IC x (n * n') (θ * θ') ∧ m1 x (θ + θ') = m1 x θ + m1 x θ') ∧
    (m1 x (θ * dv θ) = 1 → IrC x n θ) ∧ m1 x (dv θ) = m1 x θ ∧ θ * chQ x 1 = θ :=
  ⟨isWeilChar_apply_one h, fun _ hg => isWeilChar_eq_zero_of_not_mem h hg, isWeilChar_dual h, exists_irred_decomposition_of_isWeilChar h,
    fun h' => ⟨isWeilChar_add h h', isWeilChar_mul h h', m1_add h h'⟩, of_m1 h, trivialMult_dualChar h, mul_reciprocityChar_one h⟩

theorem isIrredWeilChar_properties (h : IrC x n θ) : 0 < n ∧ IC x n θ ∧ IrC x n (dv θ) ∧
    (∀ μ : BaseChangeAndInduction.Chr x, Continuous μ → IrC x n (θ * chQ x μ)) ∧
    (IrC x n' θ' → m1 x (θ * dv θ') = if θ = θ' then 1 else 0) :=
  ⟨dim_pos_of_isIrredWeilChar h, ic_of_irC h, irC_dv_of_irC h, fun _ hμ => isIrredWeilChar_mul_of_dim_one h (isCharacter_chQ hμ), trivialMult_irred_mul_dual h⟩

theorem reciprocityChar_properties (μ ν : BaseChangeAndInduction.Chr x) (hμ : Continuous μ) : IrC x 1 (chQ x μ) ∧
    chQ x (μ * ν) = chQ x μ * chQ x ν ∧ dv (chQ x μ) = chQ x μ⁻¹ :=
  ⟨isIrredWeilChar_reciprocityChar hμ, reciprocityChar_mul μ ν, dual_reciprocityChar μ⟩

theorem clause_res {y : Pt} (l : x.IsLocalExtension y) : (IC x n θ → IC y n (restrictConjCharacter y.W 1 θ)) ∧
    (∀ μ : BaseChangeAndInduction.Chr x, ∀ h : x.k ≤ y.k, restrictConjCharacter y.W 1 (chQ x μ) = chQ y (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP x y h))) ∧
    (IrC y n' θ' → ∃ m φ, IrC x m φ ∧ m1 y (restrictConjCharacter y.W 1 φ * dv θ') ≠ 0) :=
  ⟨isWeilChar_restrict l, restrict_reciprocityChar_eq_comp_norm l, constituent l⟩
end ga

theorem galA : GaloisWeilCharacterProperties := fun _ _ _ _ _ =>
  ⟨ga.isWeilChar_properties, ga.isIrredWeilChar_properties, ga.isWeilChar_zero, ga.m1_zero, ga.reciprocityChar_properties, ga.reciprocityChar_one_eq_triv _, ga.ic1,
    fun _ l => ga.clause_res l⟩

end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace sl
variable {x y : Pt}
lemma res_zero : restrictConjCharacter y.W 1 (0 : G → ℂ) = 0 := funext fun g => by
  by_cases hg : g ∈ y.W
  · simp [restrictConjCharacter_of_mem hg]
  · simp [restrictConjCharacter_of_not_mem hg]
lemma res_add (f f' : G → ℂ) : restrictConjCharacter y.W 1 (f + f') = restrictConjCharacter y.W 1 f + restrictConjCharacter y.W 1 f' := funext fun g => by
  by_cases hg : g ∈ y.W
  · simp [restrictConjCharacter_of_mem hg]
  · simp [restrictConjCharacter_of_not_mem hg]
lemma res_mul (f f' : G → ℂ) : restrictConjCharacter y.W 1 (f * f') = restrictConjCharacter y.W 1 f * restrictConjCharacter y.W 1 f' := funext fun g => by
  by_cases hg : g ∈ y.W
  · simp [restrictConjCharacter_of_mem hg]
  · simp [restrictConjCharacter_of_not_mem hg]
lemma rk_bind (B : Cl x → Multiset (Cl y)) (S : Multiset (Cl x)) (h : ∀ a ∈ S, rk (B a) = dm a) : rk (S.bind B) = rk S := by
  simp only [rk, Multiset.map_bind, Multiset.sum_bind]
  exact congrArg _ (Multiset.map_congr rfl h)
lemma innerProd_ne_zero_of_mem {S T : Multiset (Cl x)} {b : Cl x} (h : b ∈ S) (h' : b ∈ T) : ip S T ≠ 0 := by
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem h
  rw [classScalarProduct_cons_left]
  have := Multiset.count_pos.2 h'
  omega
end sl
theorem towerStepSurjectivity_holds (A : GaloisWeilCharacterProperties) (I : Iso) (E : IrreducibleCharSingleClass) : TowerStepSurjectivity := fun x ψ 𝓑 P y ψ' 𝓗 h B S P' hB hC => by
  have tail : ∀ (n n' : ℕ) (θ θ' : G → ℂ), _ := fun n n' θ θ' => (A x n n' θ θ').2.2.2.2.2.2.2 y h
  have first : ∀ p, LocalLanglandsCorrespondence.Sp 𝓑 p → LocalLanglandsCorrespondence.Sp 𝓗 (p.1.bind B, restrictConjCharacter y.W 1 p.2) := by
    intro p hp
    induction hp with
    | base p m => exact hB p m
    | zero =>
      have e : (((0 : SupportCharacterPair x).1.bind B, restrictConjCharacter y.W 1 (0 : SupportCharacterPair x).2) : SupportCharacterPair y) = 0 := Prod.ext (by simp) sl.res_zero
      rw [e]; exact .zero
    | add p q _ _ iha ihb =>
      have e : (((p + q).1.bind B, restrictConjCharacter y.W 1 (p + q).2) : SupportCharacterPair y) =
          (p.1.bind B, restrictConjCharacter y.W 1 p.2) + (q.1.bind B, restrictConjCharacter y.W 1 q.2) :=
        Prod.ext (by simp) (sl.res_add _ _)
      rw [e]; exact .add _ _ iha ihb
    | tw p μ k a ih =>
      have cu : AllCuspidal p.1 := (iso.ok_of_sp A P a).1
      have e : (((twP μ p).1.bind B, restrictConjCharacter y.W 1 (twP μ p).2) : SupportCharacterPair y) =
          twP (μ.comp (LocalCoefficients.BaseChangeRankOne.nmP x y h.1)) (p.1.bind B, restrictConjCharacter y.W 1 p.2) := Prod.ext (by
        change (p.1.map (tw μ)).bind B = (p.1.bind B).map _
        rw [Multiset.map_bind, Multiset.bind, Multiset.bind, Multiset.map_map]
        exact congrArg _ (Multiset.map_congr rfl fun a m => (hC a (cu a m)).2.2 μ k)) (by
        change restrictConjCharacter y.W 1 (p.2 * chQ x μ) = restrictConjCharacter y.W 1 p.2 * chQ y _
        rw [sl.res_mul, ((tail 0 0 0 0).2.1 μ h.1)])
      rw [e]; exact .tw _ _ (k.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP h)) ih
    | canc p q _ _ ok iha ihb =>
      have e : (((p + q).1.bind B, restrictConjCharacter y.W 1 (p + q).2) : SupportCharacterPair y) =
          (p.1.bind B, restrictConjCharacter y.W 1 p.2) + (q.1.bind B, restrictConjCharacter y.W 1 q.2) :=
        Prod.ext (by simp) (sl.res_add _ _)
      rw [e] at iha
      refine .canc _ _ iha ihb ⟨fun c m => ?_, ?_⟩
      · obtain ⟨a, am, cm⟩ := Multiset.mem_bind.1 m
        exact (hC a (ok.1 a am)).1 c cm
      · change IC y (rk (p.1.bind B)) (restrictConjCharacter y.W 1 p.2)
        rw [sl.rk_bind B p.1 fun a m => (hC a (ok.1 a m)).2.1]
        exact (tail _ 0 p.2 0).1 ok.2
  refine ⟨first, fun hyp a ca ⟨b, bm, θ, hs⟩ => ?_⟩
  have IH := I y ψ' 𝓗 P'
  have e1 : ip {b} {b} = m1 y (θ * dv θ) := ((IH _ hs).2.2 _ hs).2
  have ic : IC y (dm b) θ := by simpa [rk] using (IH _ hs).1.2
  have ir : IrC y (dm b) θ := ((A y (dm b) 0 θ 0).1 ic).2.2.2.2.2.1 (by rw [← e1]; simp [ip])
  obtain ⟨m, φ, hφ, hne⟩ := (tail 0 (dm b) 0 θ).2.2 ir
  obtain ⟨a0, s0, -⟩ := (E x ψ 𝓑 P S).1 m φ hφ
  have s1 := first _ s0
  have e2 : ip (B a0) {b} = m1 y (restrictConjCharacter y.W 1 φ * dv θ) := by
    simpa using ((IH _ s1).2.2 _ hs).2
  have bm0 : b ∈ B a0 := by
    rw [← e2, classScalarProduct_comm, scalarProduct_singleton_left] at hne
    exact Multiset.count_ne_zero.1 hne
  have ca0 : Cu a0 := (I x ψ 𝓑 P _ s0).1.1 a0 (by simp)
  obtain ⟨η, k, rfl⟩ := hyp a a0 ca ca0 (sl.innerProd_ne_zero_of_mem bm bm0)
  exact ⟨_, by simpa [twP] using LocalLanglandsCorrespondence.Sp.tw _ η k s0⟩
end LocalLanglandsCorrespondence
end
end
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology Valued
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X IsDedekindDomain NumberField Finset Filter MeasureTheory WithZero SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.psi
open LocalCoefficients.Stab
variable {x : Pt} {ψ ψ' : AddChar x.K Circle} {n : ℕ}
lemma val_psi (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W)
    (hw : weilReciprocityMap x w = a) {θ z} (v : Val x ψ θ z) : ∃ d, Val x ψ' θ (z * d) ∧ VirtualCharacterHasDet w θ d := by
  refine v.induct (fun θ z => ∃ d, Val x ψ' θ (z * d) ∧ VirtualCharacterHasDet w θ d) ?_ ?_ ?_ ?_
  · rintro y χ χ' ψy dy ⟨l, c, c', e, d⟩
    obtain ⟨f, hf, uf⟩ := F.ext x y l
    have u : Up x y (weilReciprocityMap x w) (Units.map f.toMonoidHom (weilReciprocityMap x w)) := fun f' h => by rw [uf f' h]; rfl
    generalize Units.map f.toMonoidHom (weilReciprocityMap x w) = b at u
    obtain ⟨c0, c00, H⟩ := exists_det_induced_local_eq_mul classFieldTheory_of_reciprocity (globVer classFieldTheory_of_reciprocity wa openSub) l w
    have gy := good_tr l g e
    have e' : ∀ t, ψy.mulShift b t = ψ' (x.tr y t) := fun t => by
      have := tr_div l u ((b : y.K) * t)
      rw [mul_div_cancel_left₀ _ b.ne_zero] at this
      rw [AddChar.mulShift_apply, e, h, ← hw, this, mul_div_cancel₀ _ (weilReciprocityMap x w).ne_zero]
    have gy' := good_tr l g' e'
    have t1 := tate_psi (χ := χ) (dx := dy) gy gy' (a := b) (fun _ => rfl) c
    have t2 := tate_psi (χ := χ') (dx := dy) gy gy' (a := b) (fun _ => rfl) c'
    have n1 := tateNe _ _ _ _ gy d c'
    have n2 : ((χ' b : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    have n3 : ((y.q : ℂ) ^ od b) ≠ 0 := zpow_ne_zero _ (ClassFieldsTheory.H.q_ne y)
    refine ⟨(χ b : ℂ) / χ' b, ?_, _, _, _, _, H χ c b u, H χ' c' b u, by simp [c00], fun k => rfl, by field_simp⟩
    have := Val.gen g' ⟨l, c, c', e', d⟩
    rw [t1, t2] at this
    convert this using 1
    field_simp
  · exact ⟨1, by simpa using Val.zero, 0, 0, 1, 1, eig_zero, eig_zero, one_ne_zero, by simp, by simp⟩
  · rintro a _ c _ ⟨d, v, A, B, p, p', a1, a2, a3, a4, a5⟩ ⟨d', v', A', B', q, q', b1, b2, b3, b4, b5⟩
    refine ⟨d * d', ?_, _, _, _, _, a1.add b1, a2.add b2, mul_ne_zero a3 b3,
      fun k => by simp only [Pi.add_apply, a4, b4]; ring, by rw [a5, b5]; ring⟩
    convert v.add v' using 1; ring
  · rintro a _ ⟨d, v, A, B, p, p', a1, a2, a3, a4, a5⟩
    have := right_ne_zero_of_mul v.ne
    refine ⟨d⁻¹, ?_, _, _, _, _, a2, a1, a5 ▸ mul_ne_zero this a3,
      fun k => by simp only [Pi.neg_apply, a4]; ring, by rw [a5]; field_simp⟩
    convert v.neg using 1; rw [mul_inv]
theorem eps_psi (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W)
    (hw : weilReciprocityMap x w = a) {θ : G → ℂ} (hθ : IsCh x.k x.P n θ) {D : ℂ} (hD : Eig (fun k : ℕ => θ (w ^ k)) D)
    {dx dx' : Measure x.K} (d : dx.IsAddHaarMeasure) (d' : dx'.IsAddHaarMeasure) :
    deligneEpsilon x ψ' dx' θ = D * (tate x 1 ψ' dx' / tate x 1 ψ dx) ^ n * deligneEpsilon x ψ dx θ := by
  obtain ⟨z, v⟩ := ex_val classFieldTheory_of_reciprocity brauer0 g hθ
  obtain ⟨e, v', A, B, p, p', a1, a2, a3, a4, a5⟩ := val_psi g g' h w hw v
  have t : Eig (fun k : ℕ => n • WeilDeligneTheory.triv x.W (w ^ k)) (1 ^ n) := Eig.nsmul ⟨{1}, fun k => by
    simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ (pow_mem w.2 k)], by simp⟩ n
  have := (hD.add a2).uniq ((a1.add t).congr fun k => by
    have := a4 k
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply] at this ⊢
    linear_combination this)
  rw [a5, one_pow, mul_one] at this
  obtain rfl := mul_right_cancel₀ a3 this
  have T := tateNe _ _ _ _ g d (c1 x)
  rw [eps_eq classFieldTheory_of_reciprocity (E.isEps deligne41) g' d' hθ v', eps_eq classFieldTheory_of_reciprocity (E.isEps deligne41) g d hθ v, div_pow]
  field_simp
lemma reciprocityChar_pow (χ : x.Kˣ →* ℂˣ) (w : x.W) (k : ℕ) : chQ x χ (w ^ k) = (χ (weilReciprocityMap x w) : ℂ) ^ k := by
  rw [chQ, subgroupExtendByZero_of_mem₂ _ (pow_mem w.2 k), show (⟨(w : G) ^ k, pow_mem w.2 k⟩ : x.W) = w ^ k from Subtype.ext (by simp),
    map_pow, map_pow, Units.val_pow_eq_pow_val]
theorem gD_change_additive_character (g : GoodPsi x ψ) (g' : GoodPsi x ψ') {a : x.Kˣ} (h : ∀ u, ψ' u = ψ (a * u)) (w : x.W)
    (hw : weilReciprocityMap x w = a) {θ : G → ℂ} (hθ : IsCh x.k x.P n θ) (h1 : θ * chQ x 1 = θ) {D : ℂ}
    (hD : Eig (fun k : ℕ => θ (w ^ k)) D) (s : ℂ) : gD x ψ' θ s =
      D * ((E.om x s a : ℂ) * (tate x 1 ψ' (sd x ψ') / tate x 1 ψ (sd x ψ))) ^ n * gD x ψ θ s := by
  have e1 : θ * nrm x.k x.P s = θ * chQ x (E.om x s) := by
    rw [← one_mul (E.om x s), E.character_mul_normQuasicharacter (rec' classFieldTheory_of_reciprocity weil), ← mul_assoc, h1]
  have c := E.continuous_normQuasicharacter (x := x) s
  have hθ' : IsCh x.k x.P n (θ * chQ x (E.om x s)) := by
    simpa using ((isWeilCharacter_iff.1 hθ).mul (isWeilCharacter_iff.1 (isCh_one_chQ_of_continuous classFieldTheory_of_reciprocity c))).isWeilCharacter₂
  have hD' : Eig (fun k : ℕ => (θ * chQ x (E.om x s)) (w ^ k)) (D * (E.om x s a : ℂ) ^ n) := by
    refine (hD.tw (d := n) (by simpa using (isWeilCharacter_iff.1 hθ).one) (E.om x s a : ℂ)).congr fun k => ?_
    rw [Pi.mul_apply, reciprocityChar_pow, hw]
  simp only [gD]
  rw [epsilon_parameter_eq_epsilon_mul_norm g' hθ, epsilon_parameter_eq_epsilon_mul_norm g hθ, e1, eps_psi g g' h w hw hθ' hD' (psi'.sd x ψ g).1 (psi'.sd x ψ' g').1, mul_pow]
  ring
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
noncomputable section
namespace LocalLanglandsCorrespondence.psi
def TateRatio : Prop := ∀ (x : Pt) (ψ ψ' : AddChar x.K Circle) (α : x.Kˣ), GoodPsi x ψ → GoodPsi x ψ' →
  (∀ u, ψ' u = ψ (α * u)) → ∀ s : ℂ,
    (E.om x s α : ℂ) * (tate x 1 ψ' (sd x ψ') / tate x 1 ψ (sd x ψ)) = ((‖(α : x.K)‖ : ℝ) : ℂ) ^ (s - 1 / 2)
end LocalLanglandsCorrespondence.psi
end
end
section
set_option autoImplicit false
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F
noncomputable section
namespace LocalLanglandsCorrespondence.psi
lemma tate_one_cpow (x : Pt) (ψ : AddChar x.K Circle) (g : GoodPsi x ψ) :
    tate x 1 ψ (sd x ψ) = (x.q : ℂ) ^ ((nPsi x ψ : ℂ) / 2) := by
  have c0 : cond x 1 = 0 := Nat.sInf_eq_zero.2 (Or.inl fun u _ _ => rfl)
  rw [tate, if_pos c0, (psi'.sd x ψ g).2, Complex.ofReal_cpow (ClassFieldsTheory.H.q_pos x).le]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul, Complex.ofReal_natCast]
  rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ (ClassFieldsTheory.H.q_ne x)]
  congr 1; push_cast; ring
theorem tateRatio : TateRatio := fun x ψ ψ' α g g' h s => by
  have q := ClassFieldsTheory.H.q_ne x
  have e : ‖(α : x.K)‖ = (x.q : ℝ) ^ (-od α) := by rw [SymplecticTransfer.norm_of_val _ (completion_valued_eq_exp_neg_ord₂ α), ClassFieldsTheory.H.residueCard_cast_eq]
  have e' : ((‖(α : x.K)‖ : ℝ) : ℂ) ^ (s - 1 / 2) = (x.q : ℂ) ^ (((-od α : ℤ) : ℂ) * (s - 1 / 2)) := by
    rw [e, ← Real.rpow_intCast, Complex.cpow_def_of_ne_zero q, Real.rpow_def_of_pos (ClassFieldsTheory.H.q_pos x),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, ← Complex.natCast_log]
    congr 1; push_cast; ring
  have o : (E.om x s α : ℂ) = (x.q : ℂ) ^ (-(od α : ℂ) * s) := rfl
  rw [e', o, tate_one_cpow x ψ g, tate_one_cpow x ψ' g', ClassFieldsTheory.X.nPsi_eq_nPsi_add_od g g' h, ← Complex.cpow_sub _ _ q,
    ← Complex.cpow_add _ _ q]
  congr 1; push_cast; ring
end LocalLanglandsCorrespondence.psi
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace virtualInductionSum_of_inputs
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)} {n n' : ℕ} {θ θ' : G → ℂ}
open iso
theorem trivialMult_eq_of_deligneGamma_proportional (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) (h : IC x n θ) (h' : IC x n' θ') {a b : ℂ} (a0 : a ≠ 0) (b0 : b ≠ 0)
    (e : MeromorphicEq (fun s => a * gD x ψ θ s) fun s => b * gD x ψ θ' s) : m1 x θ = m1 x θ' := by
  have p := B x ψ _ _ g h
  have p' := B x ψ _ _ g h'
  have key := eq_of_sub_shift_eq_of_bounded_support p.2.2.2.2.2.1 p'.2.2.2.2.2.1 fun s => by
    have o := e.order s
    rw [order_c B g h a0, order_c B g h' b0, p.2.2.2.2.1 s, p'.2.2.2.2.1 s] at o
    exact WithTop.coe_injective o
  have k0 := congrFun key 0
  simpa [nu_zero, mul_trivialChar_of_properties A h, mul_trivialChar_of_properties A h'] using k0
theorem pairing_eq_of_span (A : GaloisWeilCharacterProperties) (P : Pre ψ 𝓑) (h : IC x n θ) (h' : IC x n' θ')
    (hb : ∀ p ∈ 𝓑, ∀ μ : Chr x, Continuous μ → m1 x (θ * p.2 * chQ x μ) = m1 x (θ' * p.2 * chQ x μ)) {p : SupportCharacterPair x} (s : Sp 𝓑 p) :
    ∀ μ : Chr x, Continuous μ → m1 x (θ * p.2 * chQ x μ) = m1 x (θ' * p.2 * chQ x μ) := by
  have ic3 : ∀ {m : ℕ} {ϑ : G → ℂ} (_ : IC x m ϑ) (q : SupportCharacterPair x) (_ : Ok q) (μ : Chr x) (_ : Continuous μ), ∃ r, IC x r (ϑ * q.2 * chQ x μ) :=
    fun i q o μ k => ⟨_, isWeilChar_mul_of_properties A (isWeilChar_mul_of_properties A i o.2) (isWeilChar_reciprocityChar A k)⟩
  have split : ∀ (ϑ : G → ℂ) {m : ℕ} (_ : IC x m ϑ) (q r : SupportCharacterPair x) (_ : Ok q) (_ : Ok r) (μ : Chr x) (_ : Continuous μ),
      m1 x (ϑ * (q + r).2 * chQ x μ) = m1 x (ϑ * q.2 * chQ x μ) + m1 x (ϑ * r.2 * chQ x μ) := fun ϑ _ i q r o o' μ k => by
    obtain ⟨_, a⟩ := ic3 i q o μ k
    obtain ⟨_, b⟩ := ic3 i r o' μ k
    rw [← m1_add A a b]
    congr 1
    show ϑ * (q.2 + r.2) * chQ x μ = _
    ring
  induction s with
  | base p m => exact hb p m
  | zero =>
    intro μ _
    show m1 x (θ * 0 * chQ x μ) = m1 x (θ' * 0 * chQ x μ)
    simp
  | add p q sp sq ip iq =>
    intro μ k
    rw [split θ h p q (ok_of_sp A P sp) (ok_of_sp A P sq) μ k, split θ' h' p q (ok_of_sp A P sp) (ok_of_sp A P sq) μ k, ip μ k, iq μ k]
  | tw p ν kν sp ip =>
    intro μ k
    have e : ∀ ϑ : G → ℂ, ϑ * (twP ν p).2 * chQ x μ = ϑ * p.2 * chQ x (ν * μ) := fun ϑ => by
      rw [reciprocityChar_mul_of_continuous A μ kν]
      show ϑ * (p.2 * chQ x ν) * chQ x μ = _
      ring
    rw [e, e]
    exact ip _ (kν.mul k)
  | canc p q spq sq o ipq iq =>
    intro μ k
    have a := ipq μ k
    rw [split θ h p q o (ok_of_sp A P sq) μ k, split θ' h' p q o (ok_of_sp A P sq) μ k, iq μ k] at a
    exact Nat.add_right_cancel a
theorem m1_count (A : GaloisWeilCharacterProperties) {σ : G → ℂ} (hσ : IrC x n σ) (M : Multiset (ℕ × (G → ℂ))) (hM : ∀ a ∈ M, IrC x a.1 a.2) :
    (∃ d, IC x d (M.map Prod.snd).sum) ∧ m1 x ((M.map Prod.snd).sum * dv σ) = (M.map Prod.snd).count σ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨⟨0, by simpa using isWeilChar_zero_of_properties A⟩, by simpa using (A x 0 0 0 0).2.2.2.1⟩
  | cons a M ih =>
    obtain ⟨⟨d, id⟩, e⟩ := ih fun b m => hM b (Multiset.mem_cons_of_mem m)
    have ia := hM a (Multiset.mem_cons_self _ _)
    have iσ := isWeilChar_dual_of_properties A (ic_of_irC_of_galA A hσ)
    refine ⟨⟨_, by simpa using isWeilChar_add_of_properties A (ic_of_irC_of_galA A ia) id⟩, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, add_mul, m1_add A (isWeilChar_mul_of_properties A (ic_of_irC_of_galA A ia) iσ) (isWeilChar_mul_of_properties A id iσ), e, trivialMult_irred_mul_dual_of_properties A ia hσ,
      Multiset.count_cons, add_comm]
    congr 1
    simp [eq_comm]
theorem eq_of_pair (A : GaloisWeilCharacterProperties) (P : Pre ψ 𝓑) (S : Span 𝓑) (h : IC x n θ) (h' : IC x n' θ')
    (hb : ∀ p ∈ 𝓑, ∀ μ : Chr x, Continuous μ → m1 x (θ * p.2 * chQ x μ) = m1 x (θ' * p.2 * chQ x μ)) : θ = θ' := by
  obtain ⟨M, hM, e, -⟩ := ((A x n 0 θ 0).1 h).2.2.2.1
  obtain ⟨M', hM', e', -⟩ := ((A x n' 0 θ' 0).1 h').2.2.2.1
  have one : ∀ {ϑ : G → ℂ}, (∃ r, IC x r ϑ) → ϑ * chQ x 1 = ϑ := fun ⟨_, i⟩ => mul_trivialChar_of_properties A i
  have key : ∀ (m : ℕ) (σ : G → ℂ), IrC x m σ → m1 x (θ * dv σ) = m1 x (θ' * dv σ) := fun m σ hσ => by
    have iv := ((A x m 0 σ 0).2.1 hσ).2.2.1
    obtain ⟨p, q, sp, sq, pq⟩ := S m (dv σ) iv
    have c : Continuous (1 : Chr x) := continuous_const
    have a := pairing_eq_of_span A P h h' hb sp 1 c
    have b := pairing_eq_of_span A P h h' hb sq 1 c
    have oq := (ok_of_sp A P sq).2
    have iv' := ic_of_irC_of_galA A iv
    have s1 : ∀ {m : ℕ} {ϑ : G → ℂ}, IC x m ϑ → m1 x (ϑ * p.2 * chQ x 1) = m1 x (ϑ * dv σ) + m1 x (ϑ * q.2 * chQ x 1) := fun i => by
      rw [one ⟨_, isWeilChar_mul_of_properties A i (ok_of_sp A P sp).2⟩, one ⟨_, isWeilChar_mul_of_properties A i oq⟩, ← m1_add A (isWeilChar_mul_of_properties A i iv') (isWeilChar_mul_of_properties A i oq), pq, mul_add]
    rw [s1 h, s1 h', b] at a
    exact Nat.add_right_cancel a
  have cnt : M.map Prod.snd = M'.map Prod.snd := Multiset.ext.2 fun σ => by
    by_cases ir : ∃ m, IrC x m σ
    · obtain ⟨m, hσ⟩ := ir
      have a := (m1_count A hσ M hM).2
      have b := (m1_count A hσ M' hM').2
      rw [e] at a
      rw [e'] at b
      rw [← a, ← b]
      exact key m σ hσ
    · have z : ∀ (N : Multiset (ℕ × (G → ℂ))), (∀ a ∈ N, IrC x a.1 a.2) → (N.map Prod.snd).count σ = 0 := fun N hN => by
        refine Multiset.count_eq_zero.2 fun m => ?_
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
        exact ir ⟨_, hN a ha⟩
      rw [z M hM, z M' hM']
  rw [← e, ← e', cnt]
end virtualInductionSum_of_inputs
end LocalLanglandsCorrespondence
end
end
section
set_option autoImplicit false
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.cst
open AutomorphicRepresentationsGL BaseChangeAndInduction LocalCoefficients.Stab
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)}
theorem cl1 (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (P : Pre ψ 𝓑) {a : Cl x} {θ : G → ℂ} (h : Sp 𝓑 ({a}, θ))
    (σ : x.W →* Mat (dm a) ℂ) (hs : Smooth σ) (hc : WeilDeligneTheory.ch σ = θ) (w : x.W) :
    (σ w).det = BaseChangeAndInduction.cc a (weilReciprocityMap x w) := by
  have G := P.good
  obtain ⟨⟨cu, ic⟩, -, H⟩ := I x ψ 𝓑 P _ h
  have ha : Cu a := cu a (Multiset.mem_singleton_self a)
  have n0 := ha.pos
  obtain ⟨c, -, hc'⟩ := (H _ (Sp.base _ P.one)).1
  have s0 := smooth_dg A (cc_cont n0) (dm a)
  obtain ⟨N1, h1⟩ := gs G ha _ s0 (det_diagCharRep _ n0)
  obtain ⟨N, ⟨⟨e1, e2⟩, e3⟩, l1⟩ := (((eps_det G hs).and (eps_det G s0)).and (eventually_gD_eq_epsPsi (ψ := ψ) A hs)).and
    (eventually_ge_atTop N1) |>.exists
  have t1 : θ * chQ x 1 = θ := ((A x _ 0 θ 0).1 ic).2.2.2.2.2.2.2
  have key : ∀ w : x.W, ∀ m : ℕ, N + 2 ≤ m → od (weilReciprocityMap x w) = m + nPsi x ψ →
      c * (σ w).det = BaseChangeAndInduction.cc a (weilReciprocityMap x w) := by
    intro w m hm e
    obtain ⟨α, cα, cm, gm⟩ := ex_gm G (by omega) e
    have l : N ≤ cond x α := by omega
    have o := gamOps x ψ a (BaseChangeAndInduction.ch 1) G n0 (cuspidal_charClass (c1 x)).pos (ha.gp G) ((cuspidal_charClass (c1 x)).gp G)
    have q := ((MeromorphicEq.of_eq fun s => by simp [multisetGammaFactor]).trans ((o.2.1 α cα).trans (MeromorphicEq.of_eq (g := fun s => epsPsi x ψ (parameterOfCharacter x (WeilDeligneTheory.ch (dg (BaseChangeAndInduction.cc a) (dm a)) * chQ x α)) s)
      fun s => by rw [twist_charClass, show α * (1 : Chr x) = α from mul_one α, h1 α cα (by omega)]))).symm.trans (hc' α cα)
    have t1' : WeilDeligneTheory.ch σ * chQ x 1 = WeilDeligneTheory.ch σ := hc ▸ t1
    simp only [← hc, t1', e3 α cα l] at q
    have d0 := (B x ψ _ _ G (isCharacter_twist s0 cα)).2.2.2.2.2.2.2
    have d1 := (B x ψ _ _ G (isCharacter_twist hs cα)).2.2.2.2.2.2.2
    have q0 := congrFun (q.eq_of_cont d0.continuous (continuous_const.mul d1.continuous)) 0
    rw [e2 α cα l w gm 0, e1 α cα l w gm 0, det_diagCharRep _ n0] at q0
    have T0 : tate x (α * E.om x 0) ψ (sd x ψ) ^ dm a ≠ 0 :=
      pow_ne_zero _ (ClassFieldsTheory.tateNe x ψ _ _ G (psi'.sd x ψ G).1 (cα.mul (E.continuous_normQuasicharacter 0)))
    exact mul_right_cancel₀ T0 (by linear_combination q0.symm)
  obtain ⟨π, hπ⟩ := ex_pi x.v
  set K : ℤ := N + 2 + |nPsi x ψ| + |od (weilReciprocityMap x w)|
  obtain ⟨w1, e1⟩ := rec_surj classFieldTheory_of_reciprocity x (π ^ K)
  have o1 : od (weilReciprocityMap x w1) = K := by rw [e1, completion_ord_zpow, hπ, mul_one]
  have := le_abs_self (nPsi x ψ)
  have := neg_abs_le (nPsi x ψ)
  have := le_abs_self (od (weilReciprocityMap x w))
  have := neg_abs_le (od (weilReciprocityMap x w))
  have k1 := key w1 (K - nPsi x ψ).toNat (by omega) (by omega)
  have k2 := key (w * w1) (od (weilReciprocityMap x w) + K - nPsi x ψ).toNat (by omega) (by rw [map_mul, completion_ord_mul]; omega)
  rw [map_mul, Matrix.det_mul, map_mul, map_mul, Units.val_mul] at k2
  refine mul_right_cancel₀ (Units.ne_zero (BaseChangeAndInduction.cc a (weilReciprocityMap x w1))) ?_
  linear_combination k2 - (σ w).det * k1
end LocalLanglandsCorrespondence.cst
end
end
section
set_option autoImplicit false
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.cst
open AutomorphicRepresentationsGL BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem deligneGamma_add_nsmul (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (g : GoodPsi x ψ) {d1 d2 : ℕ} {Θ1 Θ2 : G → ℂ} (h1 : IC x d1 Θ1)
    (h2 : IC x d2 Θ2) (k : ℕ) : IC x (d1 + k * d2) (Θ1 + (k : ℂ) • Θ2) ∧
    gD x ψ (Θ1 + (k : ℂ) • Θ2) = fun s => gD x ψ Θ1 s * gD x ψ Θ2 s ^ k := by
  induction k with
  | zero => exact ⟨by simpa using h1, by funext s; simp⟩
  | succ k ih =>
    have e : Θ1 + ((k + 1 : ℕ) : ℂ) • Θ2 = (Θ1 + (k : ℂ) • Θ2) + Θ2 := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [e]
    refine ⟨by simpa [Nat.succ_mul, add_assoc] using (((A x _ d2 _ Θ2).1 ih.1).2.2.2.2.1 h2).1, ?_⟩
    rw [(B x ψ _ _ g ih.1).1 d2 Θ2 h2, ih.2]; funext s; simp [pow_succ, mul_assoc]
def s0 (a : Cl x) : Multiset (Cl x) := BaseChangeAndInduction.ch (BaseChangeAndInduction.cc a) ::ₘ Multiset.replicate (dm a - 1) (BaseChangeAndInduction.ch 1)
variable {a b : Cl x}
theorem cus_s0 (h : 0 < dm a) : AllCuspidal (s0 a) := fun c hc => by
  simp only [s0, Multiset.mem_cons, Multiset.mem_replicate] at hc
  rcases hc with rfl | ⟨-, rfl⟩
  · exact cuspidal_charClass (cc_cont h)
  · exact cuspidal_charClass (c1 x)
theorem s0_rk (h : 0 < dm a) : rk ({a} : Multiset (Cl x)) = rk (s0 a) := by
  simp [rk, s0, dim_charClass (cc_cont h), dim_charClass (c1 x)]; omega
theorem s0_cc (h : 0 < dm a) : ccM ({a} : Multiset (Cl x)) = ccM (s0 a) := by
  simp [ccM, s0, centralChar_charClass (cc_cont h), centralChar_charClass (c1 x)]
  exact one_pow (M := Chr x) _
theorem s0_gam (μ : Chr x) (s : ℂ) : multisetGammaFactor ((s0 a).map (tw μ)) {b} ψ s =
    gam (BaseChangeAndInduction.ch (μ * BaseChangeAndInduction.cc a)) b ψ s * gam (BaseChangeAndInduction.ch μ) b ψ s ^ (dm a - 1) := by
  simp [s0, multisetGammaFactor, Multiset.map_replicate, twist_charClass]
  left; rw [show μ * (1 : Chr x) = μ from mul_one μ]
end LocalLanglandsCorrespondence.cst
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction SymmetricPowerDeduction.Loc ClassFieldsTheory ClassFieldsTheory.X
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace sl
variable {x : Pt} {𝓑 : Set (SupportCharacterPair x)}
def SpanCharacterDifferences (𝓑 : Set (SupportCharacterPair x)) : AddSubgroup (G → ℂ) where
  carrier := {θ | ∃ p q, LocalLanglandsCorrespondence.Sp 𝓑 p ∧ LocalLanglandsCorrespondence.Sp 𝓑 q ∧ p.2 = θ + q.2}
  zero_mem' := ⟨0, 0, .zero, .zero, by simp⟩
  add_mem' := fun {θ θ'} ⟨p, q, a, b, e⟩ ⟨p', q', a', b', e'⟩ => ⟨p + p', q + q', .add _ _ a a', .add _ _ b b', by
    simp only [Prod.snd_add, e, e']; abel⟩
  neg_mem' := fun {θ} ⟨p, q, a, b, e⟩ => ⟨q, p, b, a, by simp [e]⟩
lemma df_tw {θ : G → ℂ} {μ : Chr x} (k : Continuous μ) : θ ∈ SpanCharacterDifferences 𝓑 → θ * chQ x μ ∈ SpanCharacterDifferences 𝓑 := fun ⟨p, q, a, b, e⟩ =>
  ⟨twP μ p, twP μ q, .tw _ _ k a, .tw _ _ k b, by simp [twP, e, add_mul]⟩
lemma res_triv (f : G → ℂ) : restrictConjCharacter x.W 1 f * WeilDeligneTheory.triv x.W = restrictConjCharacter x.W 1 f := funext fun g => by
  by_cases hg : g ∈ x.W
  · simp [WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg]
  · simp [restrictConjCharacter_of_not_mem hg]
lemma mem_spanCharacterDifferences_of_isChar {ψ : AddChar x.K Circle} (P : Pre ψ 𝓑) (Ge : Gen 𝓑) {n : ℕ} {θ : G → ℂ} (h : IsCh x.k x.P n θ) : θ ∈ SpanCharacterDifferences 𝓑 := by
  have tr : WeilDeligneTheory.triv x.W ∈ SpanCharacterDifferences 𝓑 := ⟨_, 0, .base _ P.one, .zero, by simp [triv_eq]⟩
  rw [← (isWeilCharacter_iff.1 h).dec weil]
  refine Multiset.sum_induction (· ∈ SpanCharacterDifferences 𝓑) _ (fun _ _ => add_mem) (zero_mem _) fun _ h => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h
  obtain ⟨n, ρ, N, t, h1, h2, e⟩ := a.1.art weil
  obtain ⟨I, _, m, y, η, k1, k2⟩ := brauerF brauer0 x ρ h1 h2
  rw [e, mul_assoc, ← nrm_add weil]
  generalize (t * Complex.I + a.2 : ℂ) = s
  have t1 : restrictConjCharacter x.W 1 (ch ρ) ∈ SpanCharacterDifferences 𝓑 := by
    rw [← sub_add_cancel (restrictConjCharacter x.W 1 (ch ρ)) (n • WeilDeligneTheory.triv x.W), k2]
    refine add_mem (sum_mem fun i _ => zsmul_mem ?_ _) (nsmul_mem tr _)
    obtain ⟨l, c, N, N0, f⟩ := k1 i
    obtain ⟨p, q, a, b, e⟩ := Ge (y i) (η i) N l c N0 f
    exact ⟨p, q, a, b, by rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, e, add_comm]⟩
  have := df_tw (𝓑 := 𝓑) (E.continuous_normQuasicharacter s) t1
  rwa [← one_mul (E.om x s), E.character_mul_normQuasicharacter (rec' classFieldTheory_of_reciprocity weil), ← triv_eq, ← mul_assoc, res_triv] at this
end sl
theorem spanL (A : GaloisWeilCharacterProperties) (I : Iso) : BrauerInductionSpan₂ := fun _ _ _ P Ge _ _ ⟨σ, s, _, e⟩ => by
  obtain ⟨p, q, a, b, e'⟩ := sl.mem_spanCharacterDifferences_of_isChar P Ge ⟨σ, s, e.symm⟩
  exact ⟨p, q, a, b, e'⟩
end LocalLanglandsCorrespondence
end
end
