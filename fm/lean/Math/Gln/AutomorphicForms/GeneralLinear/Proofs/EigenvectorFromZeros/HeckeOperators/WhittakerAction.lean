import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeOperators.LocalAdditiveCharacter

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeWhittakerAction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerBasePoint

variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}

theorem whittaker_local_unipotent_equivariant (kit : AdelicBasicFacts) (c : k) {y : G k (m + 1)} (hy : gv v y = 1) (A : G k (m + 1) → ℂ)
    (LE : ∀ Y g, IsUnipotentTrivialColumns₂ 1 Y → A (Y * g) = psi (algebraMap k _ c * sup 0 Y) * A g) (n g : GL (Fin m) (v.adicCompletion k)) (hn : Uni n) :
    A (y * uh (finitePlaceEmbedding v (n * g))) = chi v (kit.bas k) kit.psi c (sup 0 n) * A (y * uh (finitePlaceEmbedding v g)) := by
  show _ = psi (algebraMap k (Ad k) c * ev v (sup 0 n)) * _
  have zs : IsUnipotentTrivialColumns₂ 1 (uh (finitePlaceEmbedding v n) : G k (m + 1)) := ((kit.mat (Ad k) (m + 1)).up m m.le_succ _).2.2.1 1
    (((kit.mat (Ad k) m).z0 _).2.2.1.1 (uni_jFin (kit.bas k) (kit.cmp k m) v n hn))
  rw [map_mul, map_mul, ← mul_assoc, commute_adelicBlockEmbed_localEmbed kit.cmp (S := {v}) (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hy)
    (Finset.mem_singleton_self v) n, mul_assoc, LE _ _ zs, ((kit.mat (Ad k) (m + 1)).up m m.le_succ _).2.2.2.1 0, superdiagSum_finEmbed v (kit.bas k)]

theorem act_sum {H ι : Type} [Group H] (s : Finset ι) (f : ι → H) (a : ℂ) (A : H → ℂ) (g : H) :
    act (∑ x ∈ s, Finsupp.single (f x) a) A g = a * ∑ x ∈ s, A (g * f x) := by
  unfold act
  rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (by simp)

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → HeckeSumsFiniteRepresentatives → RecurrencesAndSeparation.CoefficientTranslationLinearity → HeckeSumOnWhittakerFunction := by
  intro kit hcoC hepR hcoL k _ _ _ _ m v ϖ c F y hϖ hUn cF iF kF hy
  have B := kit.bas k
  obtain ⟨D, hD⟩ := kit.dif k
  have hc := hUn.2 D hD v (by simp)
  have hq := (kit.q1 k).1 v
  have x1 := localChar_eq_one_of_integer B kit.psi hD hc
  have x2 := exists_localChar_div_uniformizer_ne_one B kit.psi hq hD hc hϖ
  have LE : ∀ Y g, IsUnipotentTrivialColumns₂ 1 Y → co c 0 F (Y * g) = psi (algebraMap k _ c * sup 0 Y) * co c 0 F g :=
    (hcoC k (m + 1) c F (m + 1) cF iF 0 (Nat.zero_le _)).2.2.1
  have kW : IsSmallerCompactInvariant v (co c 0 F) := fun κ hκ g => by
    rw [← (kit.co1 k (m + 1) c).rt 0 F _ g]
    congr 1
    funext x
    exact kF κ hκ x
  have hK : ∀ A : G k (m + 1) → ℂ, IsSmallerCompactInvariant v A → ∀ x ∈ KO v m, ∀ g, A (y * uh (finitePlaceEmbedding v (g * x))) = A (y * uh (finitePlaceEmbedding v g)) :=
    fun A hA x hx g => by rw [map_mul, map_mul, ← mul_assoc, hA x hx]
  have z : ∀ A : G k (m + 1) → ℂ, (∀ Y g, IsUnipotentTrivialColumns₂ 1 Y → A (Y * g) = psi (algebraMap k _ c * sup 0 Y) * A g) → IsSmallerCompactInvariant v A →
      ∀ l : Fin m → ℤ, ¬ Antitone l → A (y * pw v ϖ l) = 0 := fun A hA kA l hl =>
    zero_part (chi v B kit.psi c) (fun x => A (y * uh (finitePlaceEmbedding v x))) hϖ x2 (whittaker_local_unipotent_equivariant kit c hy A hA) (hK A kA) l hl
  refine ⟨fun l hl => by rw [EigenvectorFromZeros.sq, z _ LE kW l hl, zero_mul], fun i hi => ?_⟩
  obtain ⟨s, s', -, -, hs⟩ := hepR k m v ϖ i hϖ hi
  have epS : ∀ A : G k (m + 1) → ℂ, IsSmallerCompactInvariant v A → ∀ g, ep v ϖ i A g =
      ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹ * ∑ x ∈ s, A (g * uh (finitePlaceEmbedding v x)) := fun A hA g => by
    rw [ep, ((hs A hA).2.2 g).1]
  have cE : co c 0 (ep v ϖ i F) = ep v ϖ i (co c 0 F) := by
    have e1 : ∀ A : G k (m + 1) → ℂ, IsSmallerCompactInvariant v A → ep v ϖ i A =
        act (∑ x ∈ s, Finsupp.single (uh (finitePlaceEmbedding v x)) ((√(q v) ^ (i + i * (m - i)) : ℝ) : ℂ)⁻¹) A := fun A hA => by
      funext g; rw [epS A hA, act_sum]
    rw [e1 F kF, hcoL k (m + 1) c 0 _ F cF, ← e1 _ kW]
  have LE' : ∀ Y g, IsUnipotentTrivialColumns₂ 1 Y → ep v ϖ i (co c 0 F) (Y * g) = psi (algebraMap k _ c * sup 0 Y) * ep v ϖ i (co c 0 F) g :=
    fun Y g hY => by
      rw [epS _ kW, epS _ kW, Finset.sum_congr rfl fun x _ => by rw [mul_assoc, LE Y _ hY], ← Finset.mul_sum]; ring
  funext l
  by_cases hl : Antitone l
  · rw [EigenvectorFromZeros.sq, cE, ElementaryShiftOnSequences, if_pos hl, ep, hecke]
    have := loc (chi v B kit.psi c) (fun x => co c 0 F (y * uh (finitePlaceEmbedding v x))) (by linarith) kit.cos hϖ x1
      (whittaker_local_unipotent_equivariant kit c hy _ LE) (hK _ kW) i hi l hl
    refine Eq.trans ?_ this
    congr 2
    refine finsum_mem_congr rfl fun h _ => ?_
    show co c 0 F (y * uh (finitePlaceEmbedding v (T ϖ l)) * uh (1 * finitePlaceEmbedding v h.out)) = co c 0 F (y * uh (finitePlaceEmbedding v (T ϖ l * h.out)))
    rw [one_mul, map_mul, map_mul, mul_assoc]
  · rw [EigenvectorFromZeros.sq, cE, z _ LE' (hs _ kW).1 l hl, zero_mul, ElementaryShiftOnSequences, if_neg hl]

end GeneralLinearForms.Proofs₂.HeckeWhittakerAction
