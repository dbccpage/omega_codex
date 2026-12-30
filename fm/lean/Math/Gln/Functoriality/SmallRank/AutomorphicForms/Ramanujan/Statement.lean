import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.CommonSubquotient
import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.SegmentMultiplicativity
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanStrings
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.PoleCount
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.TemperedBound
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
section
variable {k : Fld} [NumberField k]
def Bd (X : Isob k) (v : AutomorphicTensorProduct.Pl k) (δ : ℝ) : Prop := ∀ α ∈ satI X v, ‖α‖ ≤ SymplecticTransfer.qv v ^ δ
def ExponentBoundAE (X : Isob k) (δ : ℝ) : Prop := ∀ᶠ v in cofinite, Bd X v δ
def SphericalAtConjugatePair (c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop := SphI X v ∧ SphI X (c v)
def HasTensorProductsForInvolution (c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k) : Prop := Function.Involutive c ∧
  ∀ X Z : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, AutomorphicTensorProduct.IsSatakeTensor (fun v => SphI (X + Z) (c v)) X Z B
def lg (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : Multiset ℝ := (satI X v).map fun α => Real.logb (SymplecticTransfer.qv v) ‖α‖
def th (ρ : CF k) : CF k := cf ((uu ρ).twAbs (-yy ρ : ℝ)) ρ.2
def exF (v : AutomorphicTensorProduct.Pl k) (ρ : CF k) : Multiset ℝ := (SymmetricPowerDeduction.Loc.sup (ρ.f.par (ptV k v))).map (·.2)
def exI (φ : k →+* ℂ) (ρ : CF k) : Multiset ℝ := (ρ.f.inf φ).map (·.re)
def Cong (d : ℝ) (M : Multiset ℝ) : Prop := ∀ a ∈ M, ∀ b ∈ M, ∃ m : ℤ, a - b = m * d
structure Inv (ex : CF k → Multiset ℝ) : Prop where
  ne : ∀ ρ, ex ρ ≠ 0
  sh : ∀ ρ, ex ρ = (ex (U ρ)).map (· + yy ρ)
  ten : ∀ (π ρ : CF k) B, π.f.Unitary → ρ.f.Unitary → IsWeakTensorProduct₂ {π} {ρ} B → ∀ σ ∈ B, ∀ e ∈ ex σ,
    ∃ a ∈ ex π, ∃ b ∈ ex ρ, ∃ m : ℤ, e = a + b + m
end
def AllK (P : ∀ (k : Fld) [NumberField k], Prop) : Prop := ∀ (k : Fld) [NumberField k], P k
def ExtremalShiftBound : Prop := AllK fun k _ => ∀ (X Z B : Isob k) (δ : ℝ), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → 0 ≤ δ →
  ∀ ρ ∈ B, (∀ ρ' ∈ B, yy ρ ≤ yy ρ') → ExponentBoundAE X δ ∨ ExponentBoundAE Z δ ∨ ExponentBoundAE {U ρ} δ → -yy ρ ≤ δ
def Sym : Prop := AllK fun k _ => (∀ ρ : CF k, U (th ρ) = U ρ ∧ yy (th ρ) = -yy ρ) ∧
  ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → B.map th = B
def Sh : Prop := AllK fun k _ => ∀ (X Z B : Isob k) (δ : ℝ), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → 0 ≤ δ →
  ExponentBoundAE X δ → ∀ ρ ∈ B, |yy ρ| ≤ δ
def ExE : Prop := AllK fun k _ => ∀ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c → ∀ X : Isob k, AutomorphicTensorProduct.Unit X → ∀ v v', SphericalAtConjugatePair c X v → SphericalAtConjugatePair c X v' → lg X v = lg X v'
def ExponentBelowHalfExists : Prop := AllK fun k _ => ∀ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c → ∀ X : Isob k, AutomorphicTensorProduct.Unit X → X ≠ 0 →
  ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 / 2 ∧ ∀ v, SphericalAtConjugatePair c X v → CMBaseChange.Top X v δ
def Pow : Prop := AllK fun k _ => ∀ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c → ∀ (𝒞 : CF k → Prop) (η : ℝ) (π : CF k), 0 ≤ η → (∀ ρ, 𝒞 ρ → ρ.f.Unitary) → 𝒞 π →
  (∀ ρ B, 𝒞 ρ → IsWeakTensorProduct₂ {π} {ρ} B → ∀ σ ∈ B, 𝒞 (U σ) ∧ |yy σ| ≤ η) → ∀ v, SphericalAtConjugatePair c {π} v → Bd {π} v η
def Cls : Prop := AllK fun k _ => ∀ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c → ∀ ex : CF k → Multiset ℝ, Inv ex → ∀ π : CF k, π.f.Unitary →
  (Cong 1 (ex π) → CMBaseChange.IsTemperedAlmostEverywhere₃ {π}) ∧ (Cong (1 / 2) (ex π) → ExponentBoundAE {π} (1 / 4))
def FiniteExponentInvariance : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ v : AutomorphicTensorProduct.Pl k, Inv (exF v)
def InfiniteExponentInvariance : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (φ : k →+* ℂ), Inv (exI φ)
def TGx : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∃ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c ∧ (IsTotallyReal k → c = id)
def BoundTowardsRamanujanAE : Prop := AllK fun k _ => ∀ c : AutomorphicTensorProduct.Pl k → AutomorphicTensorProduct.Pl k, HasTensorProductsForInvolution c → ∀ π : CF k, π.f.Unitary → 2 ≤ π.rk →
  ExponentBoundAE {π} (1 / 2 - 1 / (2 * (π.rk / 2 : ℕ)))
def T4S : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : UC k, CMBaseChange.IsTemperedAlmostEverywhere₃ {ofUnitaryCusp π} → TotallyRealAndCMFunctoriality.Tempered π
def BdDn : Prop := AllK fun F _ => IsTotallyRealOrCM₂ F → ∀ (π : CF F) (δ : ℝ), π.f.Unitary →
  (∀ (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (A' : Isob Q.k), WBC Q.le {π} A' → IsExactAtSplitPlaces Q.le {π} A' → AutomorphicTensorProduct.Unit A' → rank A' = π.rk → ∀ σ ∈ A', ExponentBoundAE {σ} δ) →
  ExponentBoundAE {π} δ
def TemperedOfCongruentAtInfinity : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : UC k, (∃ φ, Cong 1 (exI φ (ofUnitaryCusp π))) → TotallyRealAndCMFunctoriality.Tempered π
def TemperedOfCongruentAtFinitePlace : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : UC k, (∃ v, Cong 1 (exF v (ofUnitaryCusp π))) → TotallyRealAndCMFunctoriality.Tempered π
def HalfCongruentBoundAE : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : CF k, π.f.Unitary →
  (∃ v, Cong (1 / 2) (exF v π)) ∨ (∃ φ, Cong (1 / 2) (exI φ π)) → ExponentBoundAE {π} (1 / 4)
def Upg : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ (π : CF k) (δ : ℝ), π.f.Unitary → ExponentBoundAE {π} δ → ∀ v, SphI {π} v → Bd {π} v δ
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.ExponentSymmetry
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
variable {k : Fld} [NumberField k]
theorem u1 {x : CF k} (h : x.f.Unitary) : AutomorphicTensorProduct.Unit ({x} : Isob k) := fun π e => by
  rw [Multiset.mem_singleton.1 e]
  exact h
theorem congruence_closed_under_weakTensor (E : ∀ ρ : CF k, U (th ρ) = U ρ ∧ yy (th ρ) = -yy ρ)
    (T : ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → B.map th = B) {ex : CF k → Multiset ℝ} (iv : Inv ex)
    (d : ℝ) (N : ℤ) (hN : (1 : ℝ) = N * d) (π ρ : CF k) (uπ : π.f.Unitary) (uρ : ρ.f.Unitary) (cπ : Cong d (ex π))
    (cρ : Cong d (ex ρ)) (B : Isob k) (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (m : σ ∈ B) :
    Cong d (ex (U σ)) ∧ ∃ M : ℤ, 2 * yy σ = M * d := by
  obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero (iv.ne π)
  obtain ⟨b₀, hb₀⟩ := Multiset.exists_mem_of_ne_zero (iv.ne ρ)
  have key : ∀ σ' ∈ B, ∀ e ∈ ex σ', ∃ M : ℤ, e - (a₀ + b₀) = M * d := by
    intro σ' m' e he
    obtain ⟨a, ha, b, hb, j, rfl⟩ := iv.ten π ρ B uπ uρ W σ' m' e he
    obtain ⟨p, hp⟩ := cπ a ha a₀ ha₀
    obtain ⟨q, hq⟩ := cρ b hb b₀ hb₀
    refine ⟨p + q + j * N, ?_⟩
    push_cast
    linear_combination hp + hq + j * hN
  have mt : th σ ∈ B := by
    rw [← T {π} {ρ} B (u1 uπ) (u1 uρ) W]
    exact Multiset.mem_map_of_mem _ m
  have s1 := iv.sh σ
  have s2 := iv.sh (th σ)
  rw [(E σ).1, (E σ).2] at s2
  constructor
  · intro a ha b hb
    obtain ⟨p, hp⟩ := key σ m (a + yy σ) (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) ha)
    obtain ⟨q, hq⟩ := key σ m (b + yy σ) (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) hb)
    exact ⟨p - q, by push_cast; linear_combination hp - hq⟩
  · obtain ⟨e, he⟩ := Multiset.exists_mem_of_ne_zero (iv.ne (U σ))
    obtain ⟨p, hp⟩ := key σ m (e + yy σ) (by rw [s1]; exact Multiset.mem_map_of_mem (· + yy σ) he)
    obtain ⟨q, hq⟩ := key (th σ) mt (e + -yy σ) (by rw [s2]; exact Multiset.mem_map_of_mem (· + -yy σ) he)
    exact ⟨p - q, by push_cast; linear_combination hp - hq⟩
theorem y0 {y δ : ℝ} (hd : δ < 1 / 2) (hy : |y| ≤ δ) {M : ℤ} (e : 2 * y = M * 1) : |y| ≤ 0 := by
  obtain ⟨a, b⟩ := abs_le.1 hy
  have h1 : (M : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < M := by linarith
  have h3 : M < 1 := by exact_mod_cast h1
  have h4 : -1 < M := by exact_mod_cast h2
  have h5 : M = 0 := by omega
  subst h5
  have : y = 0 := by simpa using e
  simp [this]
theorem y14 {y δ : ℝ} (hd : δ < 1 / 2) (hy : |y| ≤ δ) {M : ℤ} (e : 2 * y = M * (1 / 2)) : |y| ≤ 1 / 4 := by
  obtain ⟨a, b⟩ := abs_le.1 hy
  have h1 : (M : ℝ) < 2 := by linarith
  have h2 : (-2 : ℝ) < M := by linarith
  have h3 : M < 2 := by exact_mod_cast h1
  have h4 : -2 < M := by exact_mod_cast h2
  have h5 : M ≤ 1 := by omega
  have h6 : -1 ≤ M := by omega
  have h7 : (M : ℝ) ≤ 1 := by exact_mod_cast h5
  have h8 : (-1 : ℝ) ≤ M := by exact_mod_cast h6
  rw [abs_le]
  constructor <;> linarith
theorem cls (I : AutomorphicTensorProduct.In) (hs : Sym) (h : Sh) (d : ExponentBelowHalfExists) (p : Pow) : Cls := by
  intro k _ c tg ex iv π uπ
  obtain ⟨E, T⟩ := hs k
  have inj := tg.1.injective
  have gc : ∀ᶠ v in cofinite, SphericalAtConjugatePair c {π} v := (sph_ev I {π}).and (inj.tendsto_cofinite.eventually (sph_ev I {π}))
  obtain ⟨δ, d0, d1, top⟩ := d k c tg {π} (u1 uπ) (by simp)
  have bd : ExponentBoundAE {π} δ := gc.mono fun v g => (top v g).1
  have step : ∀ (D η : ℝ) (N : ℤ), (1 : ℝ) = N * D → 0 ≤ η → (∀ y : ℝ, |y| ≤ δ → ∀ M : ℤ, 2 * y = M * D → |y| ≤ η) →
      Cong D (ex π) → ∀ v, SphericalAtConjugatePair c {π} v → Bd {π} v η := by
    intro D η N hN e0 hy cπ
    refine p k c tg (fun ρ => ρ.f.Unitary ∧ Cong D (ex ρ)) η π e0 (fun ρ h => h.1) ⟨uπ, cπ⟩ ?_
    intro ρ B cρ W σ m
    obtain ⟨c1, M, hM⟩ := congruence_closed_under_weakTensor E T iv D N hN π ρ uπ cρ.1 cπ cρ.2 B W σ m
    exact ⟨⟨unitaryNormalisation_unitary σ, c1⟩, hy _ (h k {π} {ρ} B δ (u1 uπ) (u1 cρ.1) W d0 bd σ m) M hM⟩
  refine ⟨fun c1 => ?_, fun c2 => ?_⟩
  · have b := step 1 0 1 (by norm_num) le_rfl (fun y a M e => y0 d1 a e) c1
    filter_upwards [gc] with v g
    refine ⟨g.1, fun α m => ?_⟩
    have b1 := b v g
    have sI : satI {π} v = sat (π.f.loc v) := by simp [satI]
    rw [sI] at m
    have hv : (π.f.loc v).Sph := g.1 π (Multiset.mem_singleton_self _)
    have le1 : ∀ β ∈ sat (π.f.loc v), ‖β‖ ≤ 1 := fun β hβ => by
      have := b1 β (by rw [sI]; exact hβ)
      simpa using this
    have mi : α⁻¹ ∈ (sat (π.f.loc v)).map (starRingEnd ℂ) := by
      rw [BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ v hv]
      exact Multiset.mem_map_of_mem (·⁻¹) m
    obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 mi
    have n1 : ‖α‖⁻¹ ≤ 1 := by
      rw [← norm_inv, ← e, RCLike.norm_conj]
      exact le1 β hβ
    have ne : α ≠ 0 := BaseChangeAndInduction.UnitarityOfLifts.sat_ne I.glob I.exp π.f π.2 uπ v hv α m
    exact le_antisymm (le1 α m) ((inv_le_one₀ (norm_pos_iff.2 ne)).1 n1)
  · have b := step (1 / 2) (1 / 4) 2 (by norm_num) (by norm_num) (fun y a M e => y14 d1 a e) c2
    exact gc.mono b
end CyclicBaseChange.ExponentSymmetry
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.ExponentSymmetry
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq satake_eq_map_unitaryNormalisation)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
variable {k : Fld} [NumberField k]
theorem q0 (v : AutomorphicTensorProduct.Pl k) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by
  have := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
theorem x_zero (I : In) {n : ℕ} (u : Cusp k (Fin n)) (hn : 0 < n) (hu : u.Unitary) (x : ℝ)
    (hx : (u.twAbs x).Unitary) : x = 0 := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, hv⟩ := (BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (cf u hn)).exists
  have hv' : (u.loc v).Sph := hv
  obtain ⟨s', e⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs I.glob I.exp u hn hu v hv' x
  have h1 := BaseChangeAndInduction.UnitarityOfLifts.norm_prod_sat I.glob I.exp u hn hu v hv'
  have h2 := BaseChangeAndInduction.UnitarityOfLifts.norm_prod_sat I.glob I.exp _ hn hx v s'
  have hc := BaseChangeAndInduction.UnitarityOfLifts.card_sat I.glob u hn v hv'
  have hq := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  rw [e, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, norm_mul, h1, one_mul,
    norm_pow, hc, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h2
  have h3 : ‖(SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ))‖ = (SymplecticTransfer.qv v : ℝ) ^ (-x) := by
    have : (SymplecticTransfer.qv v : ℂ) = ((SymplecticTransfer.qv v : ℝ) : ℂ) := by simp
    rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp
  rw [h3] at h2
  have h4 : (SymplecticTransfer.qv v : ℝ) ^ (-x) = (SymplecticTransfer.qv v : ℝ) ^ (0 : ℝ) := by rw [h2, Real.rpow_zero]
  have h5 := (Real.rpow_right_inj (by linarith) (by linarith)).1 h4
  linarith
theorem th_u (I : In) (ρ : CF k) : U (th ρ) = U ρ ∧ yy (th ρ) = -yy ρ := by
  have e : (uu (th ρ) : Cusp k (Fin ρ.rk)) = (uu ρ).twAbs ((-yy ρ + xu (th ρ) : ℝ) : ℂ) := by
    show ((uu ρ).twAbs ((-yy ρ : ℝ) : ℂ)).twAbs ((xu (th ρ) : ℝ) : ℂ) = _
    rw [ArthurClozelStrongLifting.tw_tw]; push_cast; rfl
  have uT : (uu (th ρ) : Cusp k (Fin ρ.rk)).Unitary := unitaryNormalisation_unitary (th ρ)
  rw [e] at uT
  have x0 := x_zero I (uu ρ) ρ.2 (unitaryNormalisation_unitary ρ) _ uT
  rw [x0, Complex.ofReal_zero, ArthurClozelStrongLifting.tw_zero] at e
  refine ⟨?_, ?_⟩
  · show cf (uu (th ρ) : Cusp k (Fin ρ.rk)) ρ.2 = cf (uu ρ) ρ.2
    rw [e]
    rfl
  · show -xu (th ρ) = -yy ρ
    linarith
theorem tens_map (f : ℂ → ℂ) (hf : ∀ a b, f (a * b) = f a * f b) (s t : Multiset ℂ) :
    (tens s t).map f = tens (s.map f) (t.map f) := by
  simp only [tens, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp, hf]
theorem satake_map_conj_eq_map_inv₂ (I : In) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) :
    (satI A v).map (starRingEnd ℂ) = (satI A v).map (·⁻¹) := by
  simp only [satI, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 (uA π m) v (s π m)
theorem sat_th (I : In) (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) (hs : ((uu ρ).loc v).Sph) :
    sat ((th ρ).f.loc v) = (sat (ρ.f.loc v)).map fun a => ((starRingEnd ℂ) a)⁻¹ := by
  have hc := BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp (uu ρ) ρ.2 (unitaryNormalisation_unitary ρ) v hs
  have e1 : sat ((th ρ).f.loc v) = _ := (BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs I.glob I.exp (uu ρ) ρ.2 (unitaryNormalisation_unitary ρ) v hs ((-yy ρ : ℝ) : ℂ)).2
  rw [e1, (satake_eq_map_unitaryNormalisation I.glob I.exp ρ v hs).2, Multiset.map_map]
  have e2 : ∀ a, ((starRingEnd ℂ) (a * (SymplecticTransfer.qv v : ℂ) ^ (-(yy ρ : ℂ))))⁻¹ = ((starRingEnd ℂ) a)⁻¹ * (SymplecticTransfer.qv v : ℂ) ^ (-((-yy ρ : ℝ) : ℂ)) := fun a => by
    rw [map_mul, BaseChangeAndInduction.UnitarityOfLifts.conj_q, mul_inv, Complex.cpow_neg, inv_inv, Complex.ofReal_neg, neg_neg]
  simp only [Function.comp, e2]
  have := congrArg (Multiset.map fun b => b⁻¹ * (SymplecticTransfer.qv v : ℂ) ^ (-((-yy ρ : ℝ) : ℂ))) hc
  simp only [Multiset.map_map, Function.comp, inv_inv] at this
  exact this.symm
theorem sym_B (I : In) (X Z B : Isob k) (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (W : IsWeakTensorProduct₂ X Z B) : B.map th = B := by
  have gU : ∀ᶠ w in cofinite, ∀ π ∈ B, ((uu π).loc w).Sph := by
    have := (Filter.eventually_all_finset B.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k _ _ ?_
  filter_upwards [W, gU, AutomorphicTensorProduct.sph_ev I X, AutomorphicTensorProduct.sph_ev I Z] with v w g sX sZ
  have c : (satI B v).map (starRingEnd ℂ) = (satI B v).map (·⁻¹) := by
    rw [w, tens_map _ (map_mul _), tens_map _ mul_inv, satake_map_conj_eq_map_inv₂ I uX sX, satake_map_conj_eq_map_inv₂ I uZ sZ]
  have e : satI (B.map th) v = (satI B v).map fun a => ((starRingEnd ℂ) a)⁻¹ := by
    simp only [satI, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun ρ m => sat_th I ρ v (g ρ m)
  have := congrArg (Multiset.map (·⁻¹)) c
  simp only [Multiset.map_map, Function.comp, inv_inv, Multiset.map_id'] at this
  rw [e, this]
theorem sym (I : AutomorphicTensorProduct.In) : Sym := fun _ _ => ⟨th_u I, sym_B I⟩
theorem sh (h0 : ExtremalShiftBound) (hs : Sym) : Sh := by
  intro k _ X Z B δ uX uZ W d0 bd ρ m
  obtain ⟨ρ₀, m₀, hmin⟩ := Finset.exists_min_image B.toFinset yy ⟨ρ, Multiset.mem_toFinset.2 m⟩
  have hmin' : ∀ ρ' ∈ B, yy ρ₀ ≤ yy ρ' := fun ρ' h => hmin ρ' (Multiset.mem_toFinset.2 h)
  have a := h0 k X Z B δ uX uZ W d0 ρ₀ (Multiset.mem_toFinset.1 m₀) hmin' (.inl bd)
  obtain ⟨e, t⟩ := hs k
  have mt : th ρ ∈ B := by
    rw [← t X Z B uX uZ W]
    exact Multiset.mem_map_of_mem _ m
  have b := hmin' _ mt
  rw [(e ρ).2] at b
  have c := hmin' _ m
  rw [abs_le]
  constructor <;> linarith
end CyclicBaseChange.ExponentSymmetry
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct IsQuotientOfProduct₂)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open CMBaseChange (isobaricSegments cgM sg)
def hg {x : Pt} (θ : ℝ) (M : Multiset (Cl x × ℕ)) : ℝ := (M.map fun p => (dm p.1 * (p.2 + 1) : ℝ) * max (nx p.1 - θ) 0).sum
def CentresDominated {x : Pt} (N M : Multiset (Cl x × ℕ)) : Prop := ∀ θ, hg θ N ≤ hg θ M
def LocDom : Prop := ∀ (x : Pt) (l : List (Cl x × ℕ)) (L : List (Cl x)) (Ms : Cl x → Multiset (Cl x × ℕ)) (J : Cl x),
  (∀ p ∈ l, Cu p.1) → l.Pairwise (fun p q => nx q.1 ≤ nx p.1) → (∀ a ∈ L, IsUnlinkedSegmentProduct a (Ms a)) → IsQuotientOfProduct₂ J (l.map AutomorphicTensorProduct.qs) → ClassSubquotientOfProduct J L →
  CentresDominated (l : Multiset _) ((L : Multiset _).bind Ms)
def ConvD : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (m n : ℕ) (T : Types k (2 * m + 1)) (b x₀ : ℝ),
  IsUnramifiedCMField k → 1 ≤ n → n ≤ m → (2 * m + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ f, κ0 ≤ l.st f) → ∀ φ : CD T.S n, φ.Bd b →
  IsNiceConverseDatum T l φ x₀ → ∃ A : Isob k, rank A = n ∧ φ.Concl A ∧ ∀ v ∉ T.S, CentresDominated ((φ.D v).bind sg) (isobaricSegments A v)
def TensorProductWithDominance : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : Types k (2 * n + 1)), IsUnramifiedCMField k →
  (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ (X Z : Isob k) A, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → X ≠ 0 → Z ≠ 0 →
  rank X * rank Z ≤ n → (∀ v ∉ T.S, PS (isobaricSupport X v)) → CMBaseChange.IsTypeTensorFamily T l Z A → ArchimedeanGammaIndependent T l X Z A →
  ∃ B, CMBaseChange.IsClebschGordanTensor T.S X Z B ∧ ∀ v ∉ T.S, CentresDominated (cgM (isobaricSegments X v) (isobaricSegments Z v)) (isobaricSegments B v)
def IsSplitPrincipalSeriesAt {k : Fld} [NumberField k] [IsCMField k] (X : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop :=
  (∀ u, Split u ∨ SphI X u) ∧ PS (isobaricSupport X v) ∧ PS (isobaricSupport X (cv v))
def NonunitaryTensorAtSplitPrincipalSeries : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π₁ π₂ : CF k) (B : Isob k) (v : AutomorphicTensorProduct.Pl k), π₁.f.Unitary → π₂.f.Unitary →
  IsWeakTensorProduct₂ {π₁} {π₂} B → IsSplitPrincipalSeriesAt {π₁, π₂} v → CentresDominated (cgM (isobaricSegments {π₁} v) (isobaricSegments {π₂} v)) (isobaricSegments B v)
def exC {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (ρ : CF k) : Multiset ℝ := (ρ.f.par (ptV k v)).map (·.2)
def ExponentDictionary : Prop := AllK fun k _ => ∀ (ρ : CF k) (v : AutomorphicTensorProduct.Pl k), ρ.f.Unitary →
  (∀ e, e ∈ exF v ρ ↔ ∃ c ∈ supp (localComponentClass ρ.f v), nx c = e) ∧ (∀ e, e ∈ exC v ρ ↔ ∃ p ∈ isobaricSegments {ρ} v, nx p.1 = e) ∧
  ((ρ.f.loc v).Sph → ∀ e, -e ∈ exC v ρ ↔ e ∈ lg {ρ} v)
def UpX : Prop := TotallyRealFunctoriality.ForallTotallyRealOrCMPairs fun F K _ _ h => ∀ (π : CF F) (A' : Isob K) (w : AutomorphicTensorProduct.Pl K), π.f.Unitary → AutomorphicTensorProduct.Unit A' → WBC h {π} A' →
  (∀ σ ∈ A', ∀ e ∈ exF w σ, e ∈ exF (und h w) π) ∧ ∀ e ∈ exC (und h w) π, ∃ σ ∈ A', e ∈ exC w σ
def PrincipalSeriesReduction : Prop := AllK fun F _ => IsTotallyRealOrCM₂ F → ∀ (π : CF F) (v : AutomorphicTensorProduct.Pl F), π.f.Unitary →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (h : F ≤ K) (A' : Isob K) (w : AutomorphicTensorProduct.Pl K), Base K ∧ AutomorphicTensorProduct.Unit A' ∧ A' ≠ 0 ∧
    WBC h {π} A' ∧ und h w = v ∧ IsSplitPrincipalSeriesAt A' w
def HasQuarterExponents {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) (ρ : CF k) : Prop := ∀ e ∈ exF v ρ, ∃ m : ℤ, e = 1 / 4 + m / 2
def NoTypeOneFinitePlace : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (ρ : CF k) (v : AutomorphicTensorProduct.Pl k), ρ.f.Unitary → IsSplitPrincipalSeriesAt {ρ} v → ¬ HasQuarterExponents v ρ
def NoQuarterExponents : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ (ρ : CF k) (v : AutomorphicTensorProduct.Pl k), ρ.f.Unitary → ¬ HasQuarterExponents v ρ
def TemperedOfTemperedAtFinitePlace : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ π : UC k, (∃ v, SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) → TotallyRealAndCMFunctoriality.Tempered π
def SplitPlaceExponentBound₂ : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π : CF k) (v : AutomorphicTensorProduct.Pl k) (δ : ℝ), π.f.Unitary → IsSplitPrincipalSeriesAt {π} v → 0 ≤ δ → ExponentBoundAE {π} δ →
  ∀ p ∈ isobaricSegments {π} v, nx p.1 ≤ δ
def FinitePlaceExponentLeOfAE : Prop := AllK fun k _ => IsTotallyRealOrCM₂ k → ∀ (π : CF k) (v : AutomorphicTensorProduct.Pl k) (δ : ℝ), π.f.Unitary → ExponentBoundAE {π} δ → ∀ e ∈ exC v π, e ≤ δ
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace LocalDominance
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound Xp)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat dm_class_eq_card exists_dat)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf)
open WeilDeligneTheory (Pt)
variable {x : Pt} {n : ℕ}

theorem induced_exponent_of_subquotient {β : SymplecticTransfer.Blocks n} {σ : ∀ i, Rp (GLv (β.B i) x.v)} {ρ : Rp (GLv (Fin n) x.v)} {μ : Fin n → ℤ} {z : ℂ}
    (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ) (h : HasInvariantEigenfunctional ρ.π (unipotentRadicalGL μ _) (LocalHarmonicAnalysis.Jac.tG x.v μ) z) : Xp (AutomorphicRepresentationsGL.parabolicProduct β σ).π μ z := by
  obtain ⟨A, a, hA, T, t1, t2⟩ := s
  obtain ⟨l, l0, h1, h2⟩ := h
  have q : HasInvariantEigenfunctional hA.rep (unipotentRadicalGL μ (AdelicSymplecticBasics.Fv _ x.v)) (LocalHarmonicAnalysis.Jac.tG x.v μ) z := by
    refine ⟨l ∘ₗ T ∘ₗ A.subtype, fun e => l0 (LinearMap.ext fun y => ?_), fun u hu y => ?_, fun y => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := t1.ge (Submodule.mem_top (x := y))
      exact LinearMap.congr_fun e ⟨f, hf⟩
    · have := t2 u y.1 y.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, this, h1 u hu]
    · have := t2 (LocalHarmonicAnalysis.Jac.tG x.v μ) y.1 y.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, IsRightInvariantSpace.rep_val, this, h2]
  have sm : Smooth hA.rep := LocalHarmonicAnalysis.Jac.rep_smooth _ fun _ h => (AutomorphicRepresentationsGL.Lc.mem_I.1 (a h)).1
  have e : LocalHarmonicAnalysis.Jac.tG x.v μ = tμ n x.v μ := (LocalHarmonicAnalysis.SquareIntegrableExponents.gl_t μ).symm.trans (LocalHarmonicAnalysis.MirabolicRankinSelberg.glDatum_torus_eq₂ μ)
  rw [e] at q
  exact LocalHarmonicAnalysis.SquareIntegrableExponents.Ex.inj ((LocalHarmonicAnalysis.Jac.glD x.v _).exh trivial) sm AutomorphicRepresentationsGL.Red.smooth_induced_rep (T := Submodule.inclusion a) (fun g y _ => rfl)
    (Submodule.inclusion_injective a) q.ex

theorem up {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (d : ∀ i, (π i).Good)
    (q : Quo (ParabolicInducedSpace β π 0) ρ) {e : Fin β.r → ℝ} (he : ∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (π i) (Fintype.card (β.B i) * e i)) {c : ℕ}
    {P : Fin β.r → Prop} (hi : ∀ a : Fin n, P (β.blk a) ↔ a.val < c) (hm : ∀ i j, P i → ¬ P j → i < j) :
    IsRealExponent ρ (-om n c) (-∑ a, (om n c a : ℝ) * e (β.blk a)) := by
  choose π' g' h' using fun i => AutomorphicRepresentationsGL.Red.exists_dual (d i)
  obtain ⟨ρ', a, b, E⟩ := AutomorphicRepresentationsGL.ZelevinskyClassification.quo_dual d g' h' g q
  have he' : ∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (π' i) (Fintype.card (β.B i) * (-e i)) := fun i => by
    rw [mul_neg]; exact LocalHarmonicAnalysis.GeometricLemma.CE_iff_CE_definitions_agree.2 ((LocalHarmonicAnalysis.GeometricLemma.CE_iff_CE_definitions_agree.1 (he i)).dual (g' i) (h' i))
  obtain ⟨Q, q0, hq⟩ := (AutomorphicRepresentationsGL.Lc.emb_fr a).1 E
  have rf : ∀ a b, om n c a < om n c b → AutomorphicRepresentationsGL.Red.mu β a < AutomorphicRepresentationsGL.Red.mu β b := fun a b l => by
    have h1 := hi a; have h2 := hi b
    simp only [om] at l; split_ifs at l with k1 k2 <;> try omega
    have := hm _ _ (h2.2 ‹_›) (fun k => k1 (h1.1 k))
    simp only [AutomorphicRepresentationsGL.Red.mu]; have : (β.blk b).val < (β.blk a).val := this; omega
  have hx : ∀ a b, β.blk a = β.blk b → om n c a = om n c b := fun a b e => by simp only [om, ← hi, e]
  obtain ⟨z, zq, zn⟩ := LocalHarmonicAnalysis.SquareIntegrableExponents.exists_QE_norm_eq_of_radGL_le (κ := om n c) (x := om n c) q0 hq he' hx
    (fun u hu => mem_unipotentRadicalGL.2 fun a b e => mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun k => (rf _ _ k).not_ge e))
  refine ⟨z, LocalHarmonicAnalysis.DescendingProductExponents.qDual x n ρ' ρ _ z a g (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.dual_symm b) zq, ?_⟩
  rw [zn, LocalHarmonicAnalysis.WhittakerTypeLFactors.S_neg, LocalHarmonicAnalysis.SquareIntegrableExponents.modulusExponent_eq_of_refines rf (fun _ _ => id)]
  congr 1
  simp only [mul_neg, Finset.sum_neg_distrib]; ring
theorem lo {γ : Blocks n} {σ : ∀ i, Rp (GLv (γ.B i) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (g : ∀ i, (σ i).Good)
    (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace γ σ 0) ρ) {t : Fin γ.r → ℝ} (T : ∀ i, SatisfiesTemperedBound (σ i) (t i)) {c : ℕ} (hc : c ≤ n) {y : ℝ}
    (h : IsRealExponent ρ (-om n c) y) (θ : ℝ) : -y - c * θ ≤ ∑ i, (Fintype.card (γ.B i) : ℝ) * max (t i - θ) 0 := by
  obtain ⟨z, q, nz⟩ := h
  obtain ⟨s', w, p, e⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exponent_of_induced g (induced_exponent_of_subquotient s q)
  have hy : y = ∑ i, w i := by
    have := (Real.rpow_right_inj (residueCard_pos₃ x.v) (one_lt_residueCard₇ x.v).ne').1 (nz.symm.trans e)
    linarith
  let m : Fin γ.r → ℤ := fun i => ∑ a : γ.B i, om n c (s' a.1)
  have o0 : ∀ a, 0 ≤ om n c a ∧ om n c a ≤ 1 := fun a => by simp only [om]; split_ifs <;> simp
  have m0 : ∀ i, 0 ≤ m i := fun i => Finset.sum_nonneg fun a _ => (o0 _).1
  have m1 : ∀ i, m i ≤ Fintype.card (γ.B i) := fun i => by
    have : m i ≤ ∑ a : γ.B i, (1 : ℤ) := Finset.sum_le_sum fun a _ => (o0 _).2
    simpa using this
  have ms : ∑ i, (m i : ℝ) = c := by
    have h1 := LocalHarmonicAnalysis.SquareIntegrableExponents.sum_blk (β := γ) (x := fun a => om n c (s' a)) (fun _ => (1 : ℝ))
    have h2 := (LocalHarmonicAnalysis.WhittakerTypeLFactors.fundamentalCoweight_form_and_sum (n := n) hc).2
    rw [← Equiv.sum_comp s'] at h2
    have h3 := congrArg (Int.cast (R := ℝ)) h2
    push_cast at h3 h1
    simp only [mul_one] at h1
    simpa [m, h3] using h1
  have b : ∀ i, -w i - m i * θ ≤ (Fintype.card (γ.B i) : ℝ) * max (t i - θ) 0 := fun i => by
    have k := T i _ _ (p i)
    have e2 : (∑ a : γ.B i, (-om n c) (s' a.1)) = - m i := by simp [m]
    rw [e2] at k; push_cast at k
    calc -w i - m i * θ ≤ (m i : ℝ) * (t i - θ) := by nlinarith
      _ ≤ m i * max (t i - θ) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (Int.cast_nonneg (m0 i))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast m1 i) (le_max_right _ _)
  calc -y - c * θ = ∑ i, (-w i - m i * θ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ms, hy]
    _ ≤ _ := Finset.sum_le_sum fun i _ => b i
theorem dm_qs_eq_mul {p : Cl x × ℕ} (h : Cu p.1) : dm (AutomorphicTensorProduct.qs p) = dm p.1 * (p.2 + 1) := by
  have := (LocalHarmonicAnalysis.LinkedSegments.ex_supp (AutomorphicTensorProduct.dm_qs_pos h)).2
  rw [AutomorphicTensorProduct.supp_qs_eq_str h, AutomorphicTensorProduct.str, Multiset.map_map] at this
  rw [this]
  simp [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _), mul_comm]
  ring

def hl (θ : ℝ) (l : List (Cl x × ℕ)) : ℝ := (l.map fun p => (dm p.1 * (p.2 + 1) : ℝ) * max (nx p.1 - θ) 0).sum
theorem hg_eq (θ : ℝ) (l : List (Cl x × ℕ)) : hg θ (l : Multiset (Cl x × ℕ)) = hl θ l := by
  simp only [hg, hl, Multiset.map_coe, Multiset.sum_coe]
theorem core {l l' : List (Cl x × ℕ)} {J : Cl x} (c : ∀ p ∈ l, Cu p.1) (c' : ∀ p ∈ l', Cu p.1)
    (so : l.Pairwise fun p q => nx q.1 ≤ nx p.1) (hq : IsQuotientOfProduct₂ J (l.map AutomorphicTensorProduct.qs)) (hs : ClassSubquotientOfProduct J (l'.map AutomorphicTensorProduct.qs)) (θ : ℝ) :
    hl θ l ≤ hl θ l' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, q⟩ := hq
  have dims : ((l'.map AutomorphicTensorProduct.qs).map dm).sum = n := by rw [← hs.dim.1, dm_class_eq_card g]; simp
  obtain ⟨γ, σ, d'⟩ := exists_dat hs.dim.2 dims
  have s := hs.any g d'
  obtain ⟨a, rfl, ha⟩ := LocalHarmonicAnalysis.LinkedSegments.Dat.fn d
  obtain ⟨b, rfl, hb⟩ := LocalHarmonicAnalysis.LinkedSegments.Dat.fn d'
  have ca : ∀ i, Cu (a i).1 := fun i => c _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  have cb : ∀ i, Cu (b i).1 := fun i => c' _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  have he : ∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (π i) (Fintype.card (β.B i) * nx (a i).1) := fun i => by
    have := AutomorphicRepresentationsGL.Lc.ne_B β i
    rw [← AutomorphicTensorProduct.nx_qs_eq_nx_fst (ca i), ← ha]; exact LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl (d.1 i)
  have T : ∀ j, SatisfiesTemperedBound (σ j) (nx (b j).1) := fun j => by
    have h := AutomorphicTensorProduct.SG_qs_of_cu (cb j)
    rw [← hb] at h
    exact h.tc.2.1
  have so' : ∀ i j : Fin β.r, i < j → nx (a j).1 ≤ nx (a i).1 := fun i j l => List.pairwise_ofFn.1 so l
  have hm : ∀ i j, θ < nx (a i).1 → ¬ θ < nx (a j).1 → i < j := fun i j h k => by
    by_contra l
    rcases (not_lt.1 l).eq_or_lt with rfl | l
    · exact k h
    · exact k (h.trans_le (so' _ _ l))
  obtain ⟨c0, le, hi⟩ : ∃ c0 ≤ n, ∀ u : Fin n, θ < nx (a (β.blk u)).1 ↔ u.val < c0 :=
    ⟨_, by simpa using Finset.card_le_univ (α := Fin n) _, fun u => (Fin.lt_card_filter_univ_iff_apply_of_imp
      (fun u => θ < nx (a (β.blk u)).1) fun u w l m => by
        rcases (β.mono l).eq_or_lt with e | e
        · rwa [e]
        · exact m.trans_le (so' _ _ e)).symm⟩
  have Y := lo d'.1 s T le (up g d.1 q he (P := fun i => θ < nx (a i).1) hi hm) θ
  have wa : ∀ i, (Fintype.card (β.B i) : ℝ) = dm (a i).1 * ((a i).2 + 1) := fun i => by
    have := dm_class_eq_card (d.1 i)
    rw [ha, dm_qs_eq_mul (ca i)] at this
    rw [← this]; push_cast; rfl
  have wb : ∀ i, (Fintype.card (γ.B i) : ℝ) = dm (b i).1 * ((b i).2 + 1) := fun i => by
    have := dm_class_eq_card (d'.1 i)
    rw [hb, dm_qs_eq_mul (cb i)] at this
    rw [← this]; push_cast; rfl
  have L : hl θ (List.ofFn a) = ∑ u, (om n c0 u : ℝ) * nx (a (β.blk u)).1 - c0 * θ := by
    have h1 := LocalHarmonicAnalysis.SquareIntegrableExponents.sum_blk (β := β) (x := 1) (fun i => max (nx (a i).1 - θ) 0)
    have h2 := (LocalHarmonicAnalysis.WhittakerTypeLFactors.fundamentalCoweight_form_and_sum (n := n) le).2
    have h3 : ((∑ u, om n c0 u : ℤ) : ℝ) = c0 := by rw [h2]; simp
    push_cast at h3
    rw [← h3, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [hl, List.map_ofFn, List.sum_ofFn, Function.comp]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Int.cast_natCast, Int.cast_one, one_mul] at h1
    rw [Finset.sum_congr rfl fun i _ => by rw [← wa i]]
    refine h1.trans (Finset.sum_congr rfl fun u _ => ?_)
    have := hi u
    simp only [om]; split_ifs with k
    · simp [max_eq_left (sub_pos.2 (this.2 k)).le]
    · simp [max_eq_right (sub_nonpos.2 (not_lt.1 fun h => k (this.1 h)))]
  have R : hl θ (List.ofFn b) = ∑ i, (Fintype.card (γ.B i) : ℝ) * max (nx (b i).1 - θ) 0 := by
    simp only [hl, List.map_ofFn, List.sum_ofFn, Function.comp]
    exact Finset.sum_congr rfl fun i _ => by rw [wb i]
  rw [L, R]
  simpa using Y
end LocalDominance
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open LocalHarmonicAnalysis.LinkedSegments (Cl Cu ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx)
theorem locDom : LocDom := fun x l L Ms J c so hM hq hs θ => by
  let f : Cl x → List (Cl x × ℕ) := fun a => (Ms a).toList
  have F : List.Forall₂ ClassEmbedsInProduct L (L.map fun a => (f a).map AutomorphicTensorProduct.qs) := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a h =>
    (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := (Ms a).toList) (by rw [Multiset.coe_toList]; exact hM a h)).1)
  have e : (L.map fun a => (f a).map AutomorphicTensorProduct.qs).flatten = (L.flatMap f).map AutomorphicTensorProduct.qs := by
    simp only [List.flatMap_def, List.map_flatten, List.map_map]; rfl
  have S := hs.stage F
  rw [e] at S
  have m : ((L.flatMap f : List _) : Multiset (Cl x × ℕ)) = (L : Multiset (Cl x)).bind Ms := by
    clear e F S hs hM
    induction L with
    | nil => simp
    | cons a L ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, ← Multiset.cons_coe, Multiset.cons_bind]; simp [f]
  have c' : ∀ p ∈ L.flatMap f, Cu p.1 := fun p hp => by
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    exact (hM a ha).cu p (by simpa [f] using hp)
  rw [← m, LocalDominance.hg_eq, LocalDominance.hg_eq]
  exact LocalDominance.core c c' so hq S θ
end CyclicBaseChange
end
end
section
open NumberField Filter Matrix
noncomputable section
namespace CyclicBaseChange.ConverseTheoremDominance
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.ClassTwistDual (Sg Q)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct)
open BaseChangeAndInduction.Cv (cv2 cen wm exists_whittaker_functional_map_ne_zero wm_comm_right_translate mem_tw Pkg)
variable {x : Pt} {ψ : AddChar x.K Circle}

theorem exists_common_quotient_subquotient {n : ℕ} {β β' : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)}
    {L L' : List (Cl x)} (d : Dat β π L) (d' : Dat β' π' L')
    (S : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π i).Y) →ₗ[ℂ] (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π' i).Y))
    (hS : ∀ f ∈ ParabolicInducedSpace β π 0, S f ∈ ParabolicInducedSpace β' π' 0) (he : ∀ g, ∀ f ∈ ParabolicInducedSpace β π 0, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f))
    (h0 : ∃ f ∈ ParabolicInducedSpace β π 0, S f ≠ 0) : ∃ J, IsQuotientOfProduct₂ J L ∧ ClassSubquotientOfProduct J L' := by
  have hP := AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0
  let A : Submodule ℂ (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (π' i).Y) := (ParabolicInducedSpace β π 0).map S
  have hA : SymplecticTransfer.IsRightInvariantSpace A := by
    rintro h _ ⟨f, hf, rfl⟩
    exact ⟨SymplecticTransfer.rt h f, hP h f hf, he h f hf⟩
  let S0 : ParabolicInducedSpace β π 0 →ₗ[ℂ] A := LinearMap.codRestrict A (S ∘ₗ (ParabolicInducedSpace β π 0).subtype) fun f => ⟨f.1, f.2, rfl⟩
  have surj : Function.Surjective S0 := by
    rintro ⟨_, f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  have inv : LocalHarmonicAnalysis.Jac.Inv hP.rep (LinearMap.ker S0) := by
    rintro g f hf
    refine LinearMap.mem_ker.2 (Subtype.ext ?_)
    have e : S f.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hf)
    exact (he g f.1 f.2).trans (by rw [e]; exact funext fun _ => rfl)
  have ne : LinearMap.ker S0 ≠ ⊤ := by
    obtain ⟨f, hf, h⟩ := h0
    intro e
    have m : (⟨f, hf⟩ : ParabolicInducedSpace β π 0) ∈ LinearMap.ker S0 := e ▸ Submodule.mem_top
    exact h (congrArg Subtype.val (LinearMap.mem_ker.1 m))
  obtain ⟨ρ, gρ, T, t1, t2, t3⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_quo d.1 inv ne
  obtain ⟨R, hR⟩ := S0.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 surj)
  let T0 : A →ₗ[ℂ] ρ.Y := T ∘ₗ R
  have key : ∀ f, T0 (S0 f) = T f := fun f => by
    have m : R (S0 f) - f ∈ LinearMap.ker S0 := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact LinearMap.congr_fun hR (S0 f)
    have := t3 _ m
    rw [map_sub, sub_eq_zero] at this
    exact this
  have q : Quo A ρ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.quo_of hA (T := T0) (fun g y _ => by
      obtain ⟨f, rfl⟩ := surj y
      have e : hA.rep g (S0 f) = S0 (hP.rep g f) := Subtype.ext (he g f.1 f.2).symm
      rw [e, key, key]; exact t1 g f trivial) (by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f, -, rfl⟩ := t2.ge (Submodule.mem_top (x := y))
    exact ⟨S0 f, trivial, key f⟩)
  refine ⟨cl ρ, ⟨n, ρ, β, π, gρ, rfl, d, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.quo_of hP t1 t2⟩, n, ρ, β', π', gρ, rfl, d', A, ?_, hA, q⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hS f hf

theorem exists_quotient_subquotient_of_nonzero_map {n : ℕ} (f : SymplecticTransfer.Fam n x.v) (z : Fin f.β.r → ℂ) {L : List (Cl x)}
    (dat : Dat f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) L)
    {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ} {L' : List (Cl x)}
    (d' : Dat β' (fun i => (π' i).tw (zz i)) L') {T} (hT : SymplecticTransfer.NzMap (f.FamilyWhittakerModel ψ z) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) :
    ∃ J, IsQuotientOfProduct₂ J L ∧ ClassSubquotientOfProduct J L' := by
  obtain ⟨Λ, hΛ, ξ0, hξ0, ne⟩ := exists_whittaker_functional_map_ne_zero f z hT
  have mem : ∀ ξ ∈ ParabolicInducedSpace f.β (fun i => (AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)) 0, wm Λ ξ ∈ f.FamilyWhittakerModel ψ z := fun ξ hξ =>
    Submodule.subset_span ⟨Λ, hΛ, ξ, by rw [AutomorphicComparison.pi_eq, ← AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq]; exact hξ, rfl⟩
  let S : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((AutomorphicComparison.squareIntegrableRep (f.δ i)).tw (z i)).Y) →ₗ[ℂ]
      (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => ((π' i).tw (zz i)).Y) :=
    { toFun := fun ξ => T (wm Λ ξ)
      map_add' := fun a b => (congrArg T ((wm Λ).map_add a b)).trans (T.map_add _ _)
      map_smul' := fun c a => (congrArg T ((wm Λ).map_smul c a)).trans (T.map_smul _ _) }
  refine exists_common_quotient_subquotient dat d' S (fun ξ hξ => ?_) (fun g ξ hξ => ?_) ⟨ξ0, ?_, ne⟩
  · exact mem_tw.2 (hT.1 _ (mem ξ hξ))
  · exact (congrArg T (wm_comm_right_translate Λ g ξ)).trans (hT.2.1 g _ (mem ξ hξ))
  · rw [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq, ← AutomorphicComparison.pi_eq]; exact hξ0

def un (c : Sg x) : Cl x × ℕ := (LocalHarmonicAnalysis.ClassTwistDual.twistClass c.1 (-(c.2 / 2 : ℝ)), c.2)

theorem un_cv2_eq_self (p : Cl x × ℕ) : un (cv2 p) = p := by
  obtain ⟨c, k⟩ := p
  simp [un, cv2, LocalHarmonicAnalysis.ClassTwistDual.twistClass_twistClass, LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero]

theorem pkg_dom (h : LocDom) (G : GoodPsi x ψ) {D : Multiset (Cl x)} {n : ℕ} (p : Pkg ψ D n)
    {β' : SymplecticTransfer.Blocks n} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {zz : Fin β'.r → ℂ} {a : Fin β'.r → Cl x}
    (gd : ∀ i, ((π' i).tw (zz i)).Good) (e : ∀ i, cl ((π' i).tw (zz i)) = a i) (gn : ∀ i, 0 < dm (a i) ∧ IsGenericClass ψ (a i)) {T}
    (hT : SymplecticTransfer.NzMap (p.f.FamilyWhittakerModel ψ fun i => ((cen (p.c i) : ℝ) : ℂ)) (SetLike.coe (ParabolicInducedSpace β' π' zz)) T) :
    CentresDominated (D.bind CMBaseChange.sg) ((List.ofFn a : Multiset (Cl x)).bind CMBaseChange.sg) := by
  have H := LocalHarmonicAnalysis.ClassTwistDual.hy G
  have hm : ∀ c ∈ List.ofFn p.c, ∃ q, c = cv2 q ∧ LocalHarmonicAnalysis.LinkedSegments.Cu q.1 := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨b, hb, q, hq, e⟩ := p.mem i
    exact ⟨q, e, (p.isUnlinkedSegmentProduct₂ b hb).cu q hq⟩
  have d' : Dat β' (fun i => (π' i).tw (zz i)) (List.ofFn a) := ⟨gd, congrArg _ (funext e)⟩
  obtain ⟨J, hq, hs⟩ := exists_quotient_subquotient_of_nonzero_map p.f _ p.dat d' hT
  have e1 : ((List.ofFn p.c).map un).map qs = (List.ofFn p.c).map (Q ψ) := by
    rw [List.map_map]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨q, rfl, cu⟩ := hm c hc
    simp only [Function.comp_apply, un_cv2_eq_self, BaseChangeAndInduction.Cv.segmentClass_convert H cu]
  have hn : ∀ c ∈ List.ofFn p.c, LocalHarmonicAnalysis.GeometricLemma.nx (un c).1 = cen c := fun c hc => by
    obtain ⟨q, rfl, cu⟩ := hm c hc
    rw [un_cv2_eq_self, BaseChangeAndInduction.Cv.centre_convert cu, BaseChangeAndInduction.Cv.exponent_eq_normalizedExponent cu.pos]
  have r := h x ((List.ofFn p.c).map un) (List.ofFn a) CMBaseChange.sg J (fun q hq => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
      obtain ⟨q, rfl, cu⟩ := hm c hc
      rwa [un_cv2_eq_self]) (List.pairwise_map.2 (p.sorted.imp_of_mem fun {b c} hb hc l => by rwa [hn b hb, hn c hc]))
    (fun b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
      exact CMBaseChange.isUnlinkedSegmentProduct_sg_of_GP G (gn i).1 (gn i).2) (e1 ▸ hq) hs
  have e2 : (((List.ofFn p.c).map un : List _) : Multiset (Cl x × ℕ)) = D.bind CMBaseChange.sg := by
    rw [← Multiset.map_coe, p.hc, Multiset.map_map]
    have : (un ∘ cv2 : Cl x × ℕ → Cl x × ℕ) = id := funext un_cv2_eq_self
    rw [this, Multiset.map_id]
    exact Multiset.bind_congr fun b hb => (CMBaseChange.sg_eq_of_isUnlinkedSegmentProduct (p.isUnlinkedSegmentProduct₂ b hb)).symm
  rwa [e2] at r
end CyclicBaseChange.ConverseTheoremDominance
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace ExponentsOverExtension
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx unramifiedTwistClass)
open TotallyRealFunctoriality (mem_sup len_eq)
open CMBaseChange (isobaricSegments sg)
section
variable {x : Pt}
theorem ex_par {a : Cl x} {M : Multiset (Cl x × ℕ)} (hM : IsUnlinkedSegmentProduct a M) {r : ℕ} {b : Fin r → IrrF x × ℝ} {c : Fin r → Cl x}
    (eM : M = Finset.univ.val.map (fun i => (c i, (b i).1.2))) (hX : ∀ i, Ex (c i) (b i).2) (e : ℝ) :
    e ∈ (SymmetricPowerDeduction.Loc.sup (∑ i, ({b i} : WeilDeligneTheory.Par x))).map (·.2) ↔ ∃ d ∈ supp a, nx d = e := by
  have cu : ∀ i, Cu (c i) := fun i => hM.cu (c i, (b i).1.2) (eM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have tw_ex : ∀ i (s : ℝ), nx (unramifiedTwistClass (c i) s) = (b i).2 + s := fun i s => by
    have E : Ex (unramifiedTwistClass (c i) s) ((b i).2 + s) := by rw [← tw_re]; exact ex_tw_nu (cu i).pos (hX i) s
    exact E.nx (LocalHarmonicAnalysis.LinkedSegments.Cu.pos (LocalHarmonicAnalysis.ClassTwistDual.Cu.tw _ (cu i)))
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨a', m, j, hj, rfl⟩ := mem_sup (l := locOf x).1 hp
    obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m
    have hj' : j ≤ (b i).1.2 := Nat.lt_succ_iff.1 hj
    refine ⟨unramifiedTwistClass (c i) ((((b i).1.2 - j : ℕ) : ℝ) - ((b i).1.2 : ℝ) / 2), ?_, ?_⟩
    · rw [hM.supp, eM]
      exact Multiset.mem_bind.2 ⟨(c i, (b i).1.2), Multiset.mem_map_of_mem _ (Finset.mem_univ_val i),
        mem_str.2 ⟨_, Nat.sub_le _ _, rfl⟩⟩
    · rw [tw_ex, Nat.cast_sub hj']
      simp only [len_eq]
      ring
  · rintro ⟨d, hd, rfl⟩
    rw [hM.supp, eM] at hd
    obtain ⟨p, hp, hd⟩ := Multiset.mem_bind.1 hd
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨j, hj, rfl⟩ := mem_str.1 hd
    refine Multiset.mem_map.2 ⟨_, mem_sup (l := locOf x).2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, (b i).1.2 - j, by
      show _ < (b i).1.2 + 1
      omega, rfl⟩, ?_⟩
    rw [tw_ex]
    simp only [len_eq]
    rw [Nat.cast_sub hj]
    ring
theorem ex_cen {r : ℕ} {b : Fin r → IrrF x × ℝ} (e : ℝ) (h0 : ∀ i, (b i).1.2 = 0) :
    e ∈ (SymmetricPowerDeduction.Loc.sup (∑ i, ({b i} : WeilDeligneTheory.Par x))).map (·.2) ↔ e ∈ (∑ i, ({b i} : WeilDeligneTheory.Par x)).map (·.2) := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨a', m, j, hj, rfl⟩ := mem_sup (l := locOf x).1 hp
    obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 m
    have j0 : j = 0 := by
      have : j < (b i).1.2 + 1 := hj
      have := h0 i
      omega
    refine Multiset.mem_map.2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, ?_⟩
    simp [len_eq, h0 i, j0]
  · intro h
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hp
    refine Multiset.mem_map.2 ⟨_, mem_sup (l := locOf x).2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, 0, Nat.succ_pos _, rfl⟩, ?_⟩
    simp [len_eq, h0 i]
theorem nx_ch_nu_eq_re (z : ℂ) : nx (ch (nu x z)) = z.re := (TensorLocalData.re_eq_of_hasCentralExponent_character (hasCentralExponent_of_cuspidal (cuspidal_charClass (nu_cont z)))).symm
end
theorem logb_cpow {q : ℝ} (h : 1 < q) (z : ℂ) : Real.logb q ‖(q : ℂ) ^ (-z)‖ = -z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re, Real.logb_rpow (by linarith) h.ne']
end ExponentsOverExtension
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction ExponentsOverExtension
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open CMBaseChange (isobaricSegments sg)
theorem ExponentsOverExtension.exponentDictionary_of_inputs (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ExponentDictionary := fun k _ ρ v u => by
  have hG := I.glob
  have sg' := CMBaseChange.isUnlinkedSegmentProduct_sg_clv I ρ v
  obtain ⟨r, b, c, e, eM, hX⟩ := TotallyRealFunctoriality.exists_segments_reciprocity_eq_sum S sg' (ρ.f.loc v) rfl
  have hpar : ρ.f.par (ptV k v) = ∑ i, ({b i} : WeilDeligneTheory.Par (ptV k v)) := e
  have inM : ∀ i, (c i, (b i).1.2) ∈ sg (localComponentClass ρ.f v) := fun i => eM ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  have hseg : isobaricSegments {ρ} v = sg (localComponentClass ρ.f v) := by simp [isobaricSegments, isobaricLocalClasses]
  have c2 : ∀ e, e ∈ exC v ρ ↔ ∃ p ∈ isobaricSegments {ρ} v, nx p.1 = e := fun t => by
    rw [hseg, exC, hpar]
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
      obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hp
      exact ⟨_, inM i, (hX i).nx (sg'.cu _ (inM i)).pos⟩
    · rintro ⟨p, hp, rfl⟩
      rw [eM] at hp
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
      exact Multiset.mem_map.2 ⟨b i, AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩, ((hX i).nx (sg'.cu _ (inM i)).pos).symm⟩
  have c1 : ∀ e, e ∈ exF v ρ ↔ ∃ c ∈ supp (localComponentClass ρ.f v), nx c = e := fun t => by
    rw [exF, hpar]
    exact ex_par sg' eM hX t
  refine ⟨c1, c2, fun sph t => ?_⟩
  have un := ((LocalCoefficients.Det.parOps S _ (ptV k v) ρ.f).2.2.2.2.2.1).1 sph
  have k0 : ∀ i, (b i).1.2 = 0 := fun i => (un (b i) (hpar ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := hG k _ ρ.f v ρ.2
  obtain ⟨-, Z, hZ, hp⟩ := hs sph
  have st : satI {ρ} v = sat (ρ.f.loc v) := by simp [satI]
  have q1 : 1 < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have e1 : -t ∈ exC v ρ ↔ -t ∈ exF v ρ := by
    rw [exC, exF, hpar]
    exact (ex_cen _ k0).symm
  rw [e1, c1, hp, lg, st, hZ]
  constructor
  · rintro ⟨d, hd, h⟩
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hd
    rw [nx_ch_nu_eq_re] at h
    refine Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ hz, ?_⟩
    rw [logb_cpow q1, h, neg_neg]
  · intro h
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 h
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hα
    exact ⟨_, Multiset.mem_map_of_mem _ hz, by rw [nx_ch_nu_eq_re, logb_cpow q1, neg_neg]⟩
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.GeometricLemma
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open WeilDeligneTheory (Pt)
open AutomorphicRepresentationsGL (reidx IsBlockPermutation IsDual reindexToFin SC IsSeg InD IsSegmentQuotientFamily rhoB IrrFn UnlinkedSegmentsIrreducible QuasiSquareIntegrableIffSegment IsStandardOrder)
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp key
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.LinkedSegments
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
set_option maxHeartbeats 1000000 in
theorem JacquetEigenvalues.mul_sum_le_jacquetExponent_of_embedding {x : Pt} {n : ℕ} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {ρ : Rp (GLv (Fin n) x.v)} {e : Fin β.r → ℝ}
    (gi : ∀ i, (π i).Good) (g : ρ.Good) (tm : ∀ i, SatisfiesTemperedBound (π i) (e i)) (E : Emb (ParabolicInducedSpace β π 0) ρ) {μ : Fin n → ℤ} {y lo : ℝ}
    (μ0 : ∀ a, 0 ≤ μ a) (hl : ∀ i, lo ≤ e i) (h : IsRealExponent ρ μ y) : lo * (∑ a, μ a : ℤ) ≤ y := by
  have : SecondCountableTopology (GLv (Fin n) x.v) := (Jac.glD x.v (Fin n)).sc
  obtain ⟨z, q, k⟩ := h
  obtain ⟨T, t2, t1⟩ := SquareIntegrableExponents.emb_X E
  obtain ⟨s, -, H⟩ := SquareIntegrableExponents.geoEx (lv β) (Jac.smooth_nS (smooth_ten gi)) (κ := μ) (x := μ) (z := z) (fun a b _ => id)
    (SquareIntegrableExponents.gl_t (v := x.v) μ ▸ q.ex.inj ((Jac.glD x.v _).exh trivial) g.1 (Jac.smooth_leviInducedRepresentation _) t1 t2)
  refine le_trans ?_ (hit gi tm H k)
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hl _) (by exact_mod_cast μ0 a)
theorem JacquetEigenvalues.mul_sum_le_of_XE_of_segments {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (n0 : 0 < n) (g : ρ.Good) {M} (h : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (cl ρ) M) {lo : ℝ}
    (hM : ∀ p ∈ M, lo ≤ nx p.1) {μ : Fin n → ℤ} {y : ℝ} (μ0 : ∀ a, 0 ≤ μ a) (H : IsRealExponent ρ μ y) : lo * (∑ a, μ a : ℤ) ≤ y := by
  obtain ⟨m, ρ', β, π, Δ, g', e, s, -, ⟨T, hT⟩, rfl⟩ := h
  obtain rfl : m = n := by simpa [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g, LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g'] using congrArg LocalHarmonicAnalysis.LinkedSegments.dm e
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  obtain ⟨f, k⟩ := cl_eq.1 e.symm
  obtain ⟨z, q, kk⟩ := H
  have H' : IsRealExponent ρ' (μ ∘ f) y := ⟨z, (q.rx f).iso (sy k), by rwa [SquareIntegrableExponents.S_perm]⟩
  have sg : ∀ i, IsSegmentClassOf (cl (π i)) (cl (Δ i).σ) (Δ i).k := fun i => ⟨_, _, _, _, s i, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (gi i), rfl⟩
  have E : Emb (ParabolicInducedSpace β π 0) ρ' := (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨T.symm.toLinearMap, fun g y _ => T.injective (by
    have := hT g (T.symm y)
    rw [T.apply_symm_apply] at this
    exact (T.apply_symm_apply _).trans this.symm), T.symm.injective⟩
  have := JacquetEigenvalues.mul_sum_le_jacquetExponent_of_embedding gi g' (fun i => (sg i).tc.2.1) E (fun a => μ0 _)
    (fun i => hM (cl (Δ i).σ, (Δ i).k) (Multiset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)) H'
  rwa [show ∑ a, μ (f a) = ∑ a, μ a from Equiv.sum_comp f μ] at this
end LocalHarmonicAnalysis.GeometricLemma
open scoped Classical
namespace CyclicBaseChange.JacquetEigenvalues
open RamanujanSelberg
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents
open RamanujanSelberg.TemperedCasselmanBound₂ (mu jacquetModuleKernel_eq_coinvariantKernel s_mu pow_fix blockScalarDiagonal_uniformizerRatio_mem_integralGL blockScalarDiagonal_pow_eq_mul)
variable {K : Type} [Field K] [NumberField K] {n i N : ℕ} {v : Pl K} {ρ : Rp (GLv (Fin n) v)}
def JacquetExponentBound₂ {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} (ρ : Rp (GLv (Fin n) v)) (t : ℝ) : Prop :=
  ∀ i, 0 < i → i < n → ∀ ϖ, Unif v ϖ → ∀ (y : ρ.Y) (c : ℂ),
    y ∉ JacquetModuleKernel ρ i → ρ.π (blockScalarDiagonal i ϖ) y - c • y ∈ JacquetModuleKernel ρ i → ‖c‖ * √(q v) ^ (i * (n - i)) ≤ q v ^ ((i : ℝ) * t)
theorem sum_mu (hi : i ≤ n) : ∑ a, mu n i N a = N * i := by
  have e : ∀ a : Fin n, mu n i N a = N * (if a.val < i then 1 else 0) := fun a => by simp [mu]
  simp only [e, ← Finset.mul_sum, Finset.sum_boole]
  rw [Fin.card_filter_val_lt, min_eq_right hi]
theorem mu_nn (a : Fin n) : 0 ≤ mu n i N a := by
  unfold mu; split_ifs <;> simp
theorem jacquetExponentBound_of_forall_le (g : ρ.Good) (t : ℝ) (h : ∀ μ x, (∀ a, 0 ≤ μ a) → LocalHarmonicAnalysis.WhittakerTypeLFactors.IsRealExponent ρ μ x → -t * (∑ a, μ a : ℤ) ≤ x) : JacquetExponentBound₂ ρ t :=
    fun i i0 hi ϖ hϖ y c hy he => by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  rcases eq_or_ne c 0 with rfl | c0
  · simp only [norm_zero, zero_mul]
    exact (Real.rpow_pos_of_pos q0 _).le
  obtain ⟨N, N0, hN⟩ := pow_fix g.1 (blockScalarDiagonal_uniformizerRatio_mem_integralGL (i := i) hϖ) y
  rw [jacquetModuleKernel_eq_coinvariantKernel N0] at hy he
  set μ := mu n i N
  set W := cv ρ.π (SymplecticTransfer.unipotentRadicalGL μ (Fv K v))
  have st : ∀ ν, ∀ w ∈ W, ρ.π (tG v ν) w ∈ W := fun ν w => action_mem_coinvariantsKer_of_conj fun a => par_norm (tG_mem_levGL (ν := μ)).1
  have st' : ∀ w ∈ W, ρ.π (blockScalarDiagonal i ϖ) w ∈ W := fun w => action_mem_coinvariantsKer_of_conj fun a => par_norm (show _ ∈ weightLeviGL v μ from
    mem_weightLeviGL.2 fun a b e => diagonal_apply_ne _ (fun e' => e (by rw [e']))).1
  have p : ∀ m : ℕ, ρ.π (blockScalarDiagonal i ϖ ^ m) y - c ^ m • y ∈ W := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (st' _ ih) (W.smul_mem (c ^ m) he) using 1
      rw [pow_succ', map_mul]; simp [smul_sub, smul_smul, pow_succ]
  have p1 := p N
  rw [TemperedCasselmanBound₂.blockScalarDiagonal_pow_eq_mul, map_mul, Module.End.mul_apply, hN] at p1
  have ex : Ex ρ.π (SymplecticTransfer.unipotentRadicalGL μ _) (tG v μ) (c ^ N) := fun r hr => by
    have := aeval_eig (A := ρ.π (tG v μ)) (T := W.mkQ) (z := c ^ N) (C := W.comap (ρ.π (tG v μ) - c ^ N • 1))
      (fun w hw => by simpa using st μ _ hw) (fun w hw => (Submodule.Quotient.eq W).2 (show ρ.π (tG v μ) w - c ^ N • w ∈ W by simpa using hw)) r y (by simpa using p1)
    rw [show W.mkQ _ = 0 from (Submodule.Quotient.mk_eq_zero _).2 (hr y)] at this
    exact (smul_eq_zero.1 this.symm).resolve_right fun e => hy ((Submodule.Quotient.mk_eq_zero _).1 e)
  have et : (glD v (Fin n)).t μ = tG v μ := (glD v _).φ_t trivial
  have qe : HasInvariantEigenfunctional ρ.π (SymplecticTransfer.unipotentRadicalGL μ _) (tG v μ) (c ^ N) := et ▸ Ex.qe (glD v (Fin n)) g.1 g.2 (μ := μ) (x := μ) trivial trivial
    (fun a b e => e.2) (et ▸ ex)
  have e1 := Real.rpow_logb q0 q1.ne' (norm_pos_iff.2 (pow_ne_zero N c0))
  have := h μ (-Real.logb (SymplecticTransfer.qv v) ‖c ^ N‖ - S μ μ / 2) mu_nn ⟨_, qe, by rw [← e1]; congr 1; rw [e1]; ring⟩
  rw [s_mu hi.le, sum_mu hi.le] at this
  refine (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_pos_of_pos q0 _).le N0.ne').1 ?_
  rw [mul_pow, ← norm_pow, ← e1, show q v = SymplecticTransfer.qv v from rfl, Real.sqrt_eq_rpow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul q0.le,
    ← Real.rpow_add q0, ← Real.rpow_natCast (SymplecticTransfer.qv v ^ _) N, ← Real.rpow_mul q0.le]
  refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
  generalize i * (n - i) = j at *
  push_cast at *
  nlinarith
end CyclicBaseChange.JacquetEigenvalues
end
end
