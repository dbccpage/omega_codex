import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.WhittakerAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.OperatorLinearity

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (chi localChar_eq_one_of_integer exists_localChar_div_uniformizer_ne_one loc superdiagSum_finEmbed T)
open GeneralLinearForms.Proofs₂.WhittakerTwoPlaces (pz)

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

def IsLeftWhittakerTypeAway (S : Finset (Pl k)) (A : G k (m + 1) → ℂ) : Prop := ∀ Y g, Uni Y → glInfiniteComponent Y = 1 → (∀ w ∈ S, gv w Y = 1) →
  A (Y * g) = psi (algebraMap k _ (1 : k) * sup 0 Y) * A g

theorem apply_unipotent_mul_eq_char_mul (kit : AdelicBasicFacts) {S : Finset (Pl k)} (hv : v ∉ S) {y : G k (m + 1)} (hy : gv v y = 1) (A : G k (m + 1) → ℂ) (le : IsLeftWhittakerTypeAway S A)
    (n g : GL (Fin m) (v.adicCompletion k)) (hn : Uni n) :
    A (y * uh (finitePlaceEmbedding v (n * g))) = chi v (kit.bas k) kit.psi 1 (sup 0 n) * A (y * uh (finitePlaceEmbedding v g)) := by
  show _ = psi (algebraMap k (Ad k) 1 * ev v (sup 0 n)) * _
  have zs : IsUnipotentTrivialColumns₂ 1 (uh (finitePlaceEmbedding v n) : G k (m + 1)) := ((kit.mat (Ad k) (m + 1)).up m m.le_succ _).2.2.1 1
    (((kit.mat (Ad k) m).z0 _).2.2.1.1 (uni_jFin (kit.bas k) (kit.cmp k m) v n hn))
  rw [map_mul, map_mul, ← mul_assoc, commute_adelicBlockEmbed_localEmbed kit.cmp (S := {v}) (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hy)
    (Finset.mem_singleton_self v) n, mul_assoc, le _ _ zs.1 (by rw [archComponent_adelicBlockEmbed, ((kit.cmp k m).jF v n).1, map_one])
      (fun w hw => by rw [localComponent_adelicBlockEmbed₂, ((kit.cmp k m).jF v n).2.2 w (fun e => hv (e ▸ hw)), map_one]),
    ((kit.mat (Ad k) (m + 1)).up m m.le_succ _).2.2.2.1 0, superdiagSum_finEmbed v (kit.bas k)]

theorem hecke_eq_esymmShift (kit : AdelicBasicFacts) (hepR : HeckeSumsFiniteRepresentatives) {S : Finset (Pl k)} (hv : v ∉ S) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (hUn : IsUnramifiedCharacterOff (1 : k) S)
    (A : G k (m + 1) → ℂ) (le : IsLeftWhittakerTypeAway S A) (kA : IsSmallerCompactInvariant v A) :
    (∀ y, gv v y = 1 → ∀ l, ¬ Antitone l → A (y * pw v ϖ l) = 0) ∧ ∀ i ≤ m, IsLeftWhittakerTypeAway S (ep v ϖ i A) ∧ ∀ y, gv v y = 1 →
      (fun l => ep v ϖ i A (y * pw v ϖ l) * pz v l) = ElementaryShiftOnSequences i fun l => A (y * pw v ϖ l) * pz v l := by
  have B := kit.bas k
  obtain ⟨D, hD⟩ := kit.dif k
  have hc := hUn.2 D hD v (by simpa using hv)
  have hq := (kit.q1 k).1 v
  have x1 := localChar_eq_one_of_integer B kit.psi hD hc
  have x2 := exists_localChar_div_uniformizer_ne_one B kit.psi hq hD hc hϖ
  have hK : ∀ (y : G k (m + 1)) (A : G k (m + 1) → ℂ), IsSmallerCompactInvariant v A → ∀ x ∈ KO v m, ∀ g, A (y * uh (finitePlaceEmbedding v (g * x))) = A (y * uh (finitePlaceEmbedding v g)) :=
    fun y A hA x hx g => by rw [map_mul, map_mul, ← mul_assoc, hA x hx]
  have z : ∀ A : G k (m + 1) → ℂ, IsLeftWhittakerTypeAway S A → IsSmallerCompactInvariant v A → ∀ y, gv v y = 1 →
      ∀ l : Fin m → ℤ, ¬ Antitone l → A (y * pw v ϖ l) = 0 := fun A hA kA y hy l hl =>
    zero_part (chi v B kit.psi 1) (fun x => A (y * uh (finitePlaceEmbedding v x))) hϖ x2 (apply_unipotent_mul_eq_char_mul kit hv hy A hA) (hK y A kA) l hl
  refine ⟨z A le kA, fun i hi => ?_⟩
  obtain ⟨s, s', -, -, hs⟩ := hepR k m v ϖ i hϖ hi
  have epS : ∀ g, ep v ϖ i A g = ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * ∑ x ∈ s, A (g * uh (finitePlaceEmbedding v x)) := fun g => by
    rw [ep, ((hs A kA).2.2 g).1]
  have LE' : IsLeftWhittakerTypeAway S (ep v ϖ i A) := fun Y g h1 h2 h3 => by
    rw [epS, epS, Finset.sum_congr rfl fun x _ => by rw [mul_assoc, le Y _ h1 h2 h3], ← Finset.mul_sum]; ring
  refine ⟨LE', fun y hy => funext fun l => ?_⟩
  by_cases hl : Antitone l
  · show ep v ϖ i A (y * pw v ϖ l) * pz v l = _
    rw [ElementaryShiftOnSequences, if_pos hl, ep, hecke]
    have := loc (chi v B kit.psi 1) (fun x => A (y * uh (finitePlaceEmbedding v x))) (by linarith) kit.cos hϖ x1
      (apply_unipotent_mul_eq_char_mul kit hv hy _ le) (hK y _ kA) i hi l hl
    refine Eq.trans ?_ this
    congr 2
    refine finsum_mem_congr rfl fun h _ => ?_
    show A (y * uh (finitePlaceEmbedding v (T ϖ l)) * uh (1 * finitePlaceEmbedding v h.out)) = A (y * uh (finitePlaceEmbedding v (T ϖ l * h.out)))
    rw [one_mul, map_mul, map_mul, mul_assoc]
  · show ep v ϖ i A (y * pw v ϖ l) * pz v l = _
    rw [z _ LE' (hs _ kA).1 y hy l hl, zero_mul, ElementaryShiftOnSequences, if_neg hl]

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
