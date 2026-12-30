import Gln.ArtinConjecture.AllFields.PatchedComplexes.SuccessiveStalks.MeasurePair
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool} (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) {l : Fin (n + 1)} {ν : Iwasawa a.R S.LevelClassGroup}
include H

theorem subsequentRankMeasure_of_update (lt : j < l) {b} (h : a.IsNextZetaMeasure (Function.update e (j + 1) b) l ν) : a.IsNextZetaMeasure e l ν := SuccessiveStalks.subsequentRankMeasure_of_update_of_lt a H lt h

theorem isPair_sup_int_of_isLater (lt : j < l) (h : a.IsNextZetaMeasure e l ν) {A : Type} [CommRing A] [IsCNL A] [PerfectField (ResidueField A)] {y : Pt O (S.Tor (l + 1)) A} {ι}
    (o : IsOverStalk (head S (l + 2) _) (σ.δ.map a.f) y ι) (su : Function.Surjective ((residue a.R).comp ι)) (le : a.T e (l + 1) ≤ (maximalIdeal A).map ι) :
    Common.IsPair ((S.GlobalCharacterIdeal O l.succ).map (σ.δ.map a.f) ⊔ (tors O _).map (σ.δ.map a.f) ⊔ (maximalIdeal A).map ι) (S.int ν 1) (S.int ν F.dε) := by
  have k := SuccessiveStalks.low_fib a o.stalk₀.etale o.loc (by rw [o.comm, ← Pt.pull_pull, Sh.head_trunc])
  exact SuccessiveStalks.pair_mono (SuccessiveStalks.isPair_fib_of_isLater a lt h (le.trans k)) (sup_le (sup_le (SuccessiveStalks.map_IU_le_fib a (by simpa using lt.le)) (SuccessiveStalks.tors_fib a)) k)

theorem first_moments {μ : Iwasawa σ.B S.LevelClassGroup} {u : (Iwasawa σ.B S.LevelClassGroup)ˣ}
    (h : μ - u * specialPointMeasure σ ∈ (Th.sheet (σ.δ.pull (head S (j + 1) _)) ⊔ (tors O _).map σ.δ).map (algebraMap σ.B _) ⊔ tors σ.B S.LevelClassGroup) :
    ∃ x y : σ.Λˣ, σ.π (S.int μ 1) = x * σ.eis.L ∧ σ.eis.L ∣ σ.π (S.int μ F.dε) - y * σ.eis.L' ∧
      ∀ b : S.U₀, σ.π (S.der μ (S.kummerClass b)) - x * σ.eis.dL b ∈ Ideal.span {(p : σ.Λ), σ.eis.L} := SuccessiveStalks.first_moments h

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
