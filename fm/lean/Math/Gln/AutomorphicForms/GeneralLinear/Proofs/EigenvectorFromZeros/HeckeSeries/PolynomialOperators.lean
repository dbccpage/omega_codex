import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.RightTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

section abs
variable {Γ H : Type} [Monoid Γ] [Monoid H] {ι : H →* Γ} {K : Submodule ℂ (Γ → ℂ)}
  {e : ℕ → (Γ → ℂ) → Γ → ℂ} {m : ℕ} {ν : ℕ → MonoidAlgebra ℂ H}

theorem hp_mem (o : Ops ι K e m ν) (j : ℕ) {F : Γ → ℂ} (hF : F ∈ K) : hp e m j F ∈ K := by
  obtain ⟨b, hb, hb'⟩ := hpL o j
  rw [hb' F hF]; exact hb.1 F hF

theorem swap (o : Ops ι K e m ν) (P : MvPolynomial (Fin m) ℂ) {Φ₀ : Γ → ℂ} (h0 : Φ₀ ∈ K) (α : ℂ) (Y : Set Γ)
    (hY : ∀ g ∈ Y, ∀ x, g * ι x ∈ Y) (hfin : ∀ g ∈ Y, ∃ J : ℕ, ∀ j ≥ J, hp e m j Φ₀ g = 0)
    (hA : (fun g => ∑' j : ℕ, α ^ j * hp e m j Φ₀ g) ∈ K) (g : Γ) (hg : g ∈ Y) :
    ∑' j : ℕ, α ^ j * hp e m j (pe (fun i : Fin m => e (i.val + 1)) P Φ₀) g =
      pe (fun i : Fin m => e (i.val + 1)) P (fun g => ∑' j : ℕ, α ^ j * hp e m j Φ₀ g) g := by
  obtain ⟨a, ha, ha'⟩ := peL o P
  have key : ∀ j, hp e m j (T ι a Φ₀) = T ι a (hp e m j Φ₀) := fun j => by
    obtain ⟨b, hb, hb'⟩ := hpL o j
    rw [hb' _ (ha.1 Φ₀ h0), hb' Φ₀ h0]
    exact (ha.2 b hb Φ₀ h0).symm
  rw [ha' _ hA, ha' Φ₀ h0, T_apply, Finsupp.sum]
  have hs : ∀ x ∈ a.coeff.support, Summable fun j : ℕ => a.coeff x * (α ^ j * hp e m j Φ₀ (g * ι x)) := fun x _ => by
    obtain ⟨J, hJ⟩ := hfin _ (hY g hg x)
    refine summable_of_ne_finset_zero (s := Finset.range J) fun j hj => ?_
    rw [hJ j (by simpa using hj), mul_zero, mul_zero]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun j => ?_
  rw [key, T_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring
end abs

theorem up_last {R : Type} [CommRing R] {m : ℕ} (x : GL (Fin m) R) (b : Fin (m + 1)) (hb : b.val < m) :
    (up m.le_succ x).val (Fin.last m) b = 0 := by
  show (1 + inc R (m + 1) m * (x.val - 1) * (inc R (m + 1) m)ᵀ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) b = 0
  have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.last m) b = 0 :=
    Matrix.one_apply_ne fun e => by rw [← e] at hb; simp at hb
  have h2 : ∀ c, (inc R (m + 1) m * (x.val - 1) : Matrix (Fin (m + 1)) (Fin m) R) (Fin.last m) c = 0 := fun c => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ¬ m = a.val := fun e => absurd a.isLt (by omega)
    simp [inc, this]
  rw [Matrix.add_apply, h1, zero_add, Matrix.mul_apply]
  exact Finset.sum_eq_zero fun c _ => by rw [h2, zero_mul]

theorem centreMirabolic_mul_blockEmbed₂ {R : Type} [CommRing R] {m : ℕ} {A : GL (Fin (m + 1)) R} (hA : HasLastRowZeroOffDiagonal A) (x : GL (Fin m) R) :
    HasLastRowZeroOffDiagonal (A * up m.le_succ x) := by
  intro b hb
  show (A.val * (up m.le_succ x).val) (Fin.last m) b = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c.val < m
  · rw [hA c hc, zero_mul]
  · have : c = Fin.last m := Fin.ext (by have := c.isLt; simp; omega)
    rw [this, up_last x b hb, mul_zero]

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem locallyCentreMirabolic_mul_local_blockEmbed (c : St_cmp) {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) (v : Pl k)
    (x : GL (Fin m) (v.adicCompletion k)) : g * uh (finitePlaceEmbedding v x) ∈ CentreMirabolicLocus S := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul, archComponent_adelicBlockEmbed, ((c k m).jF v x).1, map_one, mul_one]; exact hg.1
  · rw [map_mul, localComponent_adelicBlockEmbed₂]
    exact centreMirabolic_mul_blockEmbed₂ (hg.2 u hu) _

def CompactFixedSubmodule (v : Pl k) : Submodule ℂ (G k (m + 1) → ℂ) where
  carrier := {F | IsSmallerCompactInvariant v F}
  add_mem' := fun {a b} ha hb κ hκ g => by
    show a _ + b _ = a _ + b _
    rw [ha κ hκ, hb κ hκ]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun r a ha κ hκ g => by
    show r • a _ = r • a _
    rw [ha κ hκ]

theorem ops (hE : HeckeSumsFiniteRepresentatives) (hc : SubgroupHeckeOperatorsCommute) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hU : Unif v ϖ) :
    ∃ ν, Ops ((uh : G k m →* G k (m + 1)).comp (finitePlaceEmbedding v)) (CompactFixedSubmodule v) (ep v ϖ) m ν := by
  choose s s' hs using fun (i : ℕ) (hi : i ≤ m) => hE k m v ϖ i hU hi
  let ν : ℕ → MonoidAlgebra ℂ (GL (Fin m) (v.adicCompletion k)) := fun i =>
    if h : i ≤ m then ∑ x ∈ s i h, MonoidAlgebra.single x ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ else 0
  have h1 : ∀ i ≤ m, ∀ F ∈ CompactFixedSubmodule (m := m) v, ep v ϖ i F = T ((uh : G k m →* G k (m + 1)).comp (finitePlaceEmbedding v)) (ν i) F := by
    intro i hi F hF
    funext g
    simp only [ν, dif_pos hi]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply, ep, (((hs i hi).2.2 F hF).2.2 g).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [T_single]; rfl
  have h2 : ∀ i ≤ m, ∀ F ∈ CompactFixedSubmodule (m := m) v, ep v ϖ i F ∈ CompactFixedSubmodule (m := m) v := fun i hi F hF => ((hs i hi).2.2 F hF).1
  refine ⟨ν, h1, fun i hi F hF => h1 i hi F hF ▸ h2 i hi F hF, fun i hi j hj F hF => ?_⟩
  rw [← h1 j hj F hF, ← h1 i hi F hF, ← h1 i hi _ (h2 j hj F hF), ← h1 j hj _ (h2 i hi F hF)]
  exact hc k m v ϖ i j F hU hi hj hF

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → St_hpR → St_Acv → SubgroupHeckeOperatorsCommute → St_Apo := by
  intro kit hE _ hA hc k _ _ _ _ m X c P Φ₀ hW g hg
  obtain ⟨ν, o⟩ := ops (m := m) hE hc X.v X.ϖ hW.bas.unif
  have h0 : Φ₀ ∈ CompactFixedSubmodule (m := m) X.v := hW.bas.kH
  have := swap o P h0 X.α (CentreMirabolicLocus X.S) (fun g hg x => locallyCentreMirabolic_mul_local_blockEmbed kit.cmp hg X.v x) (fun g hg => ?_) (fun κ hκ g => ?_) g hg
  · unfold Dat.A
    rw [hW.eq]
    exact this
  · obtain ⟨J, hJ⟩ := hA k m (X.wi Φ₀) hW.bas hW.van g hg (lnd (1 : G k m))
    refine ⟨J, fun j hj => ?_⟩
    have := hJ j hj 1 0 le_rfl
    rwa [col_zero, one_mul, map_one, one_mul] at this
  · exact tsum_congr fun j => by rw [hp_mem o j h0 κ hκ g]

end GeneralLinearForms.Proofs₂.HeckeSeriesPolynomialOperators
