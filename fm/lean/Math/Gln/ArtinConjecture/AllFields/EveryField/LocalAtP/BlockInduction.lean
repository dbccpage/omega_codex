import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealSecant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.Induction
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
  [Algebra O C] {N : Num O C}
  {V : ℕ → Ideal (𝔹 O D)} {χ : DetChar O D} {m k : ℕ}

theorem genericLocalIdeal_isPrime : (genericParallelLegIdeal O D).IsPrime := LocalBlocks₂.gen_spec.1
theorem comap_genericLocalIdeal : (genericParallelLegIdeal O D).comap (blockAlgHom O D) = genericBlockIdeal O D := by rw [← LocalBlocks₂.gen_spec.2, LocalBlocks₂.bL]; rfl
theorem uniserial_genericBlockIdeal : Uniserial (genericBlockIdeal O D) := LocalBlocks₂.uniserial

variable (h : IsCond V χ)
include h

theorem IsCond.arc_one : HasArc V 1 := fun k l m => by
  rw [Nat.lt_one_iff.1 l, pow_zero] at m
  exact LocalBlocks₂.genB_prime.one_notMem (sat_le LocalBlocks₂.genB_prime (sup_le (h.one.le.trans LocalBlocks₂.ordinaryBlockIdeal_le_genericBlockIdeal) (le_sup_right.trans LocalBlocks₂.triangular_sup_parallel_le_genericBlockIdeal)) le_rfl m)

variable (bd : ∀ a : O, ‖algebraMap O C a‖ ≤ 1)
include bd

theorem IsCond.arc_succ (pos : 0 < k) (a : HasArc V k)
    (H : ∀ g ∉ genericBlockIdeal O D, ∃ (N : Num O C) (z : 𝔹 O D →ₐ[O] N.Λ), genericBlockIdeal O D ≤ RingHom.ker z ∧ z g ≠ 0 ∧ HasLocalConditionAtP ((uB O D).map (N.Λ.val.comp z)) ∧
      ∀ (R : ArtinLocalAlgebra C) (y y₀ : Tay N.E (𝔹 O D) R) (u), IsArc (k + 1) y → IsArc (k + 1) y₀ → y₀.pt = z → V (k + 1) ≤ y.ker → parallelBlockIdeal O D ≤ y₀.ker →
        y.f (uB O D).w = y₀.f (uB O D).w → (∀ r, y.f (uB O D).w ^ k ∣ y.f r - y₀.f r) → ((uB O D).map y.f).c u = ((uB O D).map y₀.f).c u →
        ∀ π : LocalGroupEmbedding u, π.Periods C ((uB O D).map y₀.f)) : HasArc V (k + 1) := by
  intro j lt m
  obtain ⟨g, hg, m⟩ := (mem_sat LocalBlocks₂.genB_prime).1 (Ideal.pow_mem_of_pow_mem _ m (Nat.le_of_lt_succ lt))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
  obtain ⟨u, hu, s⟩ := LocalBlocks₂.steps_par h.toIsLocal a
  obtain ⟨u', hu', s'⟩ := LocalBlocks₂.steps h.toIsLocal (k + 1)
  obtain ⟨N, z, ge, ne, v, H⟩ := H _ (LocalBlocks₂.genB_prime.mul_notMem hg (LocalBlocks₂.genB_prime.mul_notMem hu hu'))
  simp only [map_mul, mul_ne_zero_iff] at ne
  exact LocalBlocks₂.par_next h pos.ne' (s N.E z (LocalBlocks₂.num_local z) ge ne.2.1) (s' N.E z (LocalBlocks₂.num_local z) ge ne.2.2) (fun (R : ArtinLocalAlgebra C) u P => ∀ π : LocalGroupEmbedding u, π.Periods C P)
    (fun t δ c π => by have := t π; simp only [LocalGroupEmbedding.Periods, LocalGroupEmbedding.δ, LocalGroupEmbedding.U, δ, c] at this ⊢; exact this) (fun t e => LocalBlocks₂.periods_base e t)
    (LocalBlocks₂.uniq bd χ ge v fun u => ⟨Classical.ofNonempty, fun _ _ t => t _⟩) H (Ideal.subset_span ⟨g, ne.1, m⟩)

theorem IsCond.contains (a : HasArc V m) : ∃ g ∉ genericBlockIdeal O D, ∀ (N : Num O C) (z : 𝔹 O D →ₐ[O] N.Λ), genericBlockIdeal O D ≤ RingHom.ker z → z g ≠ 0 →
    HasLocalConditionAtP ((uB O D).map (N.Λ.val.comp z)) →
    (∀ (R : ArtinLocalAlgebra C) (y : Tay N.E (𝔹 O D) R) (u) (π : LocalGroupEmbedding u), y.pt = z → V m ⊔ parallelBlockIdeal O D ≤ y.ker → π.Periods C ((uB O D).map y.f)) →
    Contains V χ m z := by
  obtain _ | m := m
  · exact ⟨1, LocalBlocks₂.genB_prime.one_notMem, fun _ _ _ _ _ _ _ _ _ _ e => absurd e (by simp)⟩
  obtain ⟨g, hg, s⟩ := LocalBlocks₂.steps_par h.toIsLocal a
  refine ⟨g, hg, fun N z ge ne v H R x pt le nil per => ?_⟩
  choose! π per using per
  obtain ⟨le, d⟩ := sup_le_iff.1 le
  obtain ⟨M, y, r, mem⟩ := LocalBlocks₂.exists_rel h (s N.E z (LocalBlocks₂.num_local z) ge ne) (fun (R : ArtinLocalAlgebra C) u P => (π u).Periods C P) (LocalBlocks₂.uniq bd χ ge v fun u => ⟨π u, fun _ _ t => t⟩)
    (fun _ t f δ _ one e => LocalBlocks₂.periods_map (Lo.up_base _) t f δ one e) (fun R y u => H R y u _) R x pt le d nil fun u => per _ (Lo.up_base _)
  let _ := N.E.algO R
  exact ⟨y, r.pt.trans pt, mem, r.w, r.δ, r.all ((LocalBlocks₂.parallelBlockIdeal_le_ker_iff x.f).1 (le_sup_right.trans le))⟩

end ArtinAllFields.EF.LocalAtP
