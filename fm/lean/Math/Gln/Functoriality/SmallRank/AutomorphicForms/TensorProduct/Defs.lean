import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Basic
import Gln.Functoriality.SmallRank.Statements.MaassForms.ModerateGrowth
import Gln.Functoriality.SmallRank.Statements.MaassForms.RealPlace
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {k : Fld} [NumberField k]
def Fin0 (χ : Hecke k) : Prop := IsOfFinOrder χ.χ ∧ ∀ x, χ.χ (x, 1) = 1
def IsRationalInResiduePower (v : Pl k) (f : ℂ → ℂ) : Prop := ∃ A B : Polynomial ℂ, A ≠ 0 ∧ B ≠ 0 ∧ MeromorphicEq f fun s => evq v A s / evq v B s
def isobaricTwistedLocalGamma (A B : Isob k) (v : Pl k) (χ : Chr (ptV k v)) : ℂ → ℂ := multisetGammaFactor ((isobaricSupport A v).map (tw χ)) (isobaricSupport B v) (ψv v)
def IsIsobaricArchimedeanGamma (A B : Isob k) (g : ℂ → ℂ) : Prop := ∃ a b : CF k → CF k → ℂ → ℂ,
  (∀ π ∈ A, ∀ π' ∈ B, RankinSelbergTheory.Gam π.f π'.f (a π π') (b π π')) ∧
  g = fun s => (A.map fun π => (B.map fun π' => a π π' s / b π π' s).prod).prod
def oneI [Fact CharCusp] (k : Fld) [NumberField k] : Isob k := {cf (Hecke.one k).cusp one_pos}
end
def Sep : Prop := ∀ (k : Fld) [NumberField k] (S : Finset (Pl k)) (q : ∀ v : Pl k, Chr (ptV k v) → ℂ → ℂ) (R : ℂ → ℂ),
  (∀ v ∈ S, ∀ χ : Chr (ptV k v), Continuous χ → IsRationalInResiduePower v (q v χ) ∧ ∀ z, MeromorphicEq (q v (χ * nu _ z)) fun s => q v χ (s + z)) →
  (∀ χ : Hecke k, Fin0 χ → MeromorphicEq (fun s => ∏ v ∈ S, q v (χ.loc v) s) R) →
  ∃ c : Pl k → ℂ, (∀ v ∈ S, c v ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (q v χ) fun _ => c v) ∧ MeromorphicEq R fun _ => ∏ v ∈ S, c v
def GammaComparisonOfEqualSatake : Prop := ∀ (k : Fld) [NumberField k] (A B A' B' : Isob k), Unit A → Unit B → Unit A' → Unit B' →
  (∀ᶠ v in cofinite, tens (satI A v) (satI B v) = tens (satI A' v) (satI B' v)) →
  ∃ (c : Pl k → ℂ) (S : Finset (Pl k)), (∀ v, c v ≠ 0) ∧ (∀ v ∉ S, c v = 1) ∧
    (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A B v χ) fun s => c v * isobaricTwistedLocalGamma A' B' v χ s) ∧
    ∀ (μ : Hecke k) g g', (∀ x, ‖(μ.χ x : ℂ)‖ = 1) → IsIsobaricArchimedeanGamma (twI μ A) B g → IsIsobaricArchimedeanGamma (twI μ A') B' g' →
      MeromorphicEq (fun s => (∏ v ∈ S, c v) * g s) g'
def SupportCharsFromGamma : Prop := ∀ (x : Pt) ψ (S T T' : Multiset (Cl x)) (c : ℂ), GoodPsi x ψ → AllCuspidal S → AllCuspidal T → AllCuspidal T' → c ≠ 0 →
  (∀ χ : Chr x, Continuous χ → MeromorphicEq (multisetGammaFactor (S.map (tw χ)) {ch 1} ψ) fun s => c * multisetGammaFactor (T.map (tw χ)) T' ψ s) →
  ∀ χ : Chr x, Continuous χ → S.count (ch χ⁻¹) = FF (T.map (tw χ)) T' 0
def Deg {k : Fld} [NumberField k] {v : Pl k} {n m : ℕ} (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)) (d : ℕ) : Prop :=
  ∀ P, LF ρ ρ' (ψv v) P → P.natDegree = d
def Hook {n : ℕ} (β : SymplecticTransfer.Blocks n) (d : ℕ) : Prop := sz β 0 = d ∧ ∀ i, 0 < i → sz β i ≤ 1
def IwA : Prop := ∀ (k : Fld) [NumberField k] (v : Pl k) (n m : ℕ) (ρ : Rp (GLv (Fin n) v)) (ρ' : Rp (GLv (Fin m) v)),
  0 < n → 0 < m → ρ.Good → ρ'.Good → Generic ρ (ψv v) → Generic ρ' (ψv v) → Fixes ρ (Iw v n) → Fixes ρ' (Iw v m) →
  ∃ β β', Antitone (sz β) ∧ Antitone (sz β') ∧ Fixes ρ (Par v β) ∧ Fixes ρ' (Par v β') ∧
    Deg ρ ρ' (∑ i ∈ Finset.range n, sz β i * sz β' i)
def IwB : Prop := ∀ (k : Fld) [NumberField k] (v : Pl k) (n d e : ℕ) (ρ : Rp (GLv (Fin n) v)) β, 0 < n → ρ.Good →
  Generic ρ (ψv v) → Hook β d → Fixes ρ (Par v β) → Deg ρ (LocalCoefficients.chr (ptV k v) 1) e → d ≤ e
def HasUnlinkedSegmentLengths {k : Fld} [NumberField k] {v : Pl k} {n r : ℕ} (ρ : Rp (GLv (Fin n) v)) (l : Fin r → ℕ) : Prop :=
  ∃ (β : SymplecticTransfer.Blocks n) (π : _) (Δ : Fin β.r → Sg v) (e : Fin r ≃ Fin β.r), IsSegmentQuotientFamily β π Δ ∧ (∀ i j, ¬ (Δ i).Linked (Δ j)) ∧
    IsIsomorphicRep (parabolicProduct β π) ρ ∧ ∀ j, l j = (Δ (e j)).k + 1
def IwP : Prop := ∀ (k : Fld) [NumberField k] (v : Pl k) (n r : ℕ) (ρ : Rp (GLv (Fin n) v)) (l : Fin r → ℕ) (β : SymplecticTransfer.Blocks n),
  0 < n → ρ.Good → HasUnlinkedSegmentLengths ρ l → Fixes ρ (Iw v n) → (Fixes ρ (Par v β) ↔ ∃ M : Fin r → Finset (Fin β.r),
    (∀ j, (M j).card = l j) ∧ ∀ i : Fin β.r, (Finset.univ.filter fun j => i ∈ M j).card = sz β i)
def IwahoriLevelIffUnramifiedSupport : Prop := ∀ (k : Fld) [NumberField k] (v : Pl k) (n : ℕ) (ρ : Rp (GLv (Fin n) v)), 0 < n → ρ.Good →
  Generic ρ (ψv v) → (Fixes ρ (Iw v n) ↔ ∀ a ∈ supp (cl (x := ptV k v) ρ), ∃ z, a = ch (nu _ z))
def MaassRamanujanSelberg : Prop := ∀ (π : Cusp MaassForm.RatAsTotallyRealField.K (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ), π.Unitary → RankinSelbergTheory.MaassInf π e u₁ u₂ →
  (u₁ + u₂).re = 0 → |(u₁ - u₂).re| < 1 → ((u₁ - u₂).re = 0 ∨ (u₁ - u₂).im = 0) →
  (u₁ - u₂).re = 0 ∧ ∀ v α, HeckeM (π.loc v) α → ∀ i, ‖α i‖ = 1
def Head : Prop := (MaassForm.Selberg ∧ MaassForm.Ramanujan) ∧ MaassForm.SelbergMod ∧ MaassForm.RamanujanMod
def E8 : Prop := MaassRamanujanSelberg → Head
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
def Base (k : Fld) [NumberField k] [IsCMField k] : Prop := IsUnramifiedCMField k ∧ ∃ E₀, ImaginaryQuadratic E₀ ∧ E₀ ≤ k ∧
  (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) ∧ ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ∈ E₀ ∧ δ ^ 2 = -(d : Qb)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m r : ℕ}
def ParCl (w : Pl k) (ρ : Rp (GLv (Fin n) w)) (ρ' : Rp (GLv (Fin m) w)) (σ : Rp (GLv (Fin r) w)) : Prop :=
  Fixes ρ (Iw w n) ∧ Fixes ρ' (Iw w m) ∧ Fixes σ (Iw w r) ∧ ∀ β β', Antitone (sz β) → Antitone (sz β') →
    Fixes ρ (Par w β) → Fixes ρ' (Par w β') → ∃ β'', Hook β'' (∑ i ∈ Finset.range n, sz β i * sz β' i) ∧ Fixes σ (Par w β'')
def IsCuspidalWeakBaseChange (h : k ≤ k') (π : CF k) (π' : Cusp k' (Fin π.rk)) : Prop := π'.Unitary ∧ WBC h {π} {cf π' π.2}
def IsWeakTensorParahoricOutside (S : Finset (Pl k)) (τ τ' σ : CF k) : Prop := σ.f.Unitary ∧ IsWeakTensorProduct₂ {τ} {τ'} {σ} ∧
  (∀ v ∉ S, SphI {τ, τ'} v → (σ.f.loc v).Sph) ∧
  ∃ (k' : Fld) (_ : NumberField k') (h : k ≤ k') (τ₁ τ₁' σ₁ : _), Tower (ovr {v | ¬ SphI {τ, τ'} v}) k k' ∧
    IsCuspidalWeakBaseChange h τ τ₁ ∧ IsCuspidalWeakBaseChange h τ' τ₁' ∧ IsCuspidalWeakBaseChange h σ σ₁ ∧
    ∀ w, und h w ∉ S → ParCl w (τ₁.loc w) (τ₁'.loc w) (σ₁.loc w)
end
def TT : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n n' : ℕ) (bad : Finset (Pl k)), Base k → 1 ≤ n → n < n' →
  (2 * n + 1).Prime → (2 * n' + 1).Prime → ∃ (T : Types k (2 * n + 1)) (T' : Types k (2 * n' + 1)), T.S1 = T'.S1 ∧
  Disjoint T.S bad ∧ ∀ K : ℕ, ∃ l l' : ArithProgressionWeights k, (∀ φ, l.c φ = 0 ∧ l'.c φ = 0 ∧ K ≤ l.st φ ∧ (2 * n + 1) * l.st φ ≤ l'.st φ) ∧
  ∀ τ τ', Tw T l τ → Tw T' l' τ' → HilbertNinetyTowerProperty T.S {cf τ (Nat.succ_pos _), cf τ' (Nat.succ_pos _)} →
    ∃ σ : CF k, IsWeakTensorParahoricOutside T.S (cf τ (Nat.succ_pos _)) (cf τ' (Nat.succ_pos _)) σ
def DefiniteUnitaryGlobalisation : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (v : Pl k)
  (a : Cl (ptV k v)), IsUnramifiedCMField k → 1 ≤ n → (2 * n + 1).Prime → (∀ φ, 1 ≤ l.st φ) → Split v → v ∉ T.S → Cu a → dm a ≤ 2 * n + 1 →
  ∃ τ, Tw T l τ ∧ (∀ w, Split w ∨ (τ.loc w).Sph) ∧ ∃ z R, supp (localComponentClass τ v) = tw (nu _ z) a ::ₘ R ∧ PS R
end AutomorphicTensorProduct
end
end
