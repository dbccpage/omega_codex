import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.FiniteSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

theorem uni_col (hm : St_mat) {R : Type} [CommRing R] (l : ℕ) (x : Fin l → R) : Uni (col l x : GL (Fin n) R) :=
  ((hm R n).col l x x).1.1

theorem column_mul_mem_centreMirabolicSet (hm : St_mat) {S : Finset (Pl k)} (p : ℕ) (x : Fin p → Ad k) (g : G k (m + 1)) (hg : g ∈ CentreMirabolicLocus S) : col p x * g ∈ CentreMirabolicLocus S := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul]
    have : glInfiniteComponent (col p x : G k (m + 1)) = col p (pinf ∘ x) := ((hm (Ad k) (m + 1)).map _ pinf).1 p x
    rw [this]; exact centreMirabolic_unipotent_mul (uni_col hm _ _) hg.1
  · rw [map_mul]
    have : gv u (col p x : G k (m + 1)) = col p (pv u ∘ x) := ((hm (Ad k) (m + 1)).map _ (pv u)).1 p x
    rw [this]; exact centreMirabolic_unipotent_mul (uni_col hm _ _) (hg.2 u hu)

theorem mul_localEmbed_mem_centreMirabolicSet (hc : St_cmp) {S : Finset (Pl k)} {v : Pl k} {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S)
    {x : GL (Fin (m + 1)) (v.adicCompletion k)} (hx : HasLastRowZeroOffDiagonal x) : g * finitePlaceEmbedding v x ∈ CentreMirabolicLocus S := by
  refine ⟨?_, fun u hu => ?_⟩
  · rw [map_mul, ((hc k (m + 1)).jF v x).1, mul_one]; exact hg.1
  · rw [map_mul]
    by_cases hw : u = v
    · subst hw; rw [((hc k (m + 1)).jF u x).2.1]; exact centreMirabolic_mul_mem (hg.2 u hu) hx
    · rw [((hc k (m + 1)).jF v x).2.2 u hw, mul_one]; exact hg.2 u hu

theorem adelicBlockEmbed_localEmbed (hc : St_cmp) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) :
    uh (finitePlaceEmbedding v x : G k m) = finitePlaceEmbedding v (up m.le_succ x) := by
  refine (hc k (m + 1)).ext _ _ ?_ fun w => ?_
  · rw [archComponent_adelicBlockEmbed, ((hc k m).jF v x).1, ((hc k (m + 1)).jF v _).1, map_one]
  · rw [localComponent_adelicBlockEmbed₂]
    by_cases hw : w = v
    · subst hw; rw [((hc k m).jF w x).2.1, ((hc k (m + 1)).jF w _).2.1]
    · rw [((hc k m).jF v x).2.2 w hw, ((hc k (m + 1)).jF v _).2.2 w hw, map_one]

theorem act_single {H : Type} [Group H] (y : H) (w : ℂ) (φ : H → ℂ) (g : H) : act (Finsupp.single y w) φ g = w * φ (g * y) := by
  unfold act; rw [Finsupp.sum_single_index (by rw [zero_mul])]

theorem co_cen [AdeleTopologyProperties k] (hm : St_mat) (h1 : St_co1) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {S : Finset (Pl k)} (c : k) (p : ℕ) {F : G k (m + 1) → ℂ} (hF : Continuous F)
    (t : G k (m + 1)) (w : ℂ) (h : ∀ g ∈ CentreMirabolicLocus S, F (g * t) = w * F g) : ∀ g ∈ CentreMirabolicLocus S, co c p F (g * t) = w * co c p F g := by
  intro g hg
  rw [← (h1 k (m + 1) c).rt p F t g]
  have e : co c p (fun x => F (x * t)) g = co c p (act (Finsupp.single 1 w) F) g := by
    refine fourierCoeffChain_congr c (CentreMirabolicLocus S) (fun p x g hg => column_mul_mem_centreMirabolicSet hm p x g hg) _ _ (fun g hg => ?_) _ g hg
    rw [act_single, mul_one, h g hg]
  rw [e, hL k (m + 1) c p _ F hF, act_single, mul_one]

theorem red [IsTotallyReal k] [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (hw : LocalIwasawaMirabolicDecomposition) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {S : Finset (Pl k)} {v : Pl k} {ϖ} {c : k}
    {F : G k (m + 1) → ℂ} (hϖ : Unif v ϖ) (hv : v ∈ S) (hF : Continuous F) (hI : IsInvariantRationalUnipotentFromRow (m + 1) F)
    (hK : ∀ κ ∈ KO v m, ∀ g, F (g * finitePlaceEmbedding v (up m.le_succ κ)) = F g)
    (descentField1 : ∀ z : (v.adicCompletion k)ˣ, ∃ w : ℂ, ∀ g ∈ CentreMirabolicLocus S, F (g * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z)) = w * F g)
    (h0 : ∀ y ∈ CentreMirabolicLocus S, gv v y = 1 → ∀ l, co c 0 F (y * pw v ϖ l) = 0) : ∀ g ∈ CentreMirabolicLocus S, co c 0 F g = 0 := by
  intro g hg
  obtain ⟨y, hy, hy1, z, b, n, κ, l, hn, hκ, rfl⟩ := hw k m S v ϖ hϖ hv g hg
  obtain ⟨w, hw'⟩ := descentField1 z
  have hm := K.mat
  have e1 : y * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z * col m b * up m.le_succ (n * dg (fun i => ϖ ^ l i) * κ)) =
      (finitePlaceEmbedding v (col m b * up m.le_succ n) * (y * pw v ϖ l)) * finitePlaceEmbedding v (up m.le_succ κ) * finitePlaceEmbedding v (blockScalarDiagonal (m + 1) z) := by
    rw [← mul_assoc (finitePlaceEmbedding v _), ← comm1 K.cmp hy1, pw, adelicBlockEmbed_localEmbed K.cmp, mul_assoc (blockScalarDiagonal _ _), scalarMatrix_commute_left]
    simp only [map_mul, mul_assoc]
  have hU : Uni (col m b * up m.le_succ n : GL (Fin (m + 1)) (v.adicCompletion k)) := by
    have z0 := fun g => ((hm (v.adicCompletion k) (m + 1)).z0 g).2.1
    rw [z0]
    exact ((hm _ _).zs 0).2.1 _ _ ((z0 _).1 (uni_col hm _ _)) (((hm _ (m + 1)).up m m.le_succ n).2.2.1 0 ((((hm _ m).z0 n).2.1).1 hn))
  have hmem : (finitePlaceEmbedding v (col m b * up m.le_succ n) * (y * pw v ϖ l)) * finitePlaceEmbedding v (up m.le_succ κ) ∈ CentreMirabolicLocus S := by
    rw [← mul_assoc (finitePlaceEmbedding v _), ← comm1 K.cmp hy1, pw, adelicBlockEmbed_localEmbed K.cmp]
    exact mul_localEmbed_mem_centreMirabolicSet K.cmp (mul_localEmbed_mem_centreMirabolicSet K.cmp (mul_localEmbed_mem_centreMirabolicSet K.cmp hy (centreMirabolic_of_unipotent hU)) (centreMirabolic_blockEmbed_succ hm _)) (centreMirabolic_blockEmbed_succ hm _)
  rw [e1, co_cen hm K.co1 hL c 0 hF _ w hw' _ hmem, ← (K.co1 k (m + 1) c).rt 0 F]
  have e2 : (fun x => F (x * finitePlaceEmbedding v (up m.le_succ κ))) = F := funext fun x => hK κ hκ x
  rw [e2, (hC k (m + 1) c F (m + 1) hF hI 0 (Nat.zero_le _)).2.2.1 _ _
    ((((hm (Ad k) (m + 1)).z0 _).2.2.1).1 (uni_jFin K.bas K.cmp v hU)), h0 y hy hy1 l, mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂
