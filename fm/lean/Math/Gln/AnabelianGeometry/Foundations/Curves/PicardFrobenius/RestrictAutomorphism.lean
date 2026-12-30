import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem exists_restrict_automorphism {l f : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
    [Algebra K L] [Algebra F L] (hX : IsConstantFieldExtension₄ l κ F K L) (s : ConstantPreservingAut₃ K L) (hFo : IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s) :
    ∃ s0 : ConstantPreservingAut₃ κ F, (∀ z, s.σ (algebraMap F L z) = algebraMap F L (s0.σ z)) ∧ IsFrobeniusWithFiniteOrbits (F := F) (l ^ (2 * f)) s0 := by
  obtain ⟨hl, -, hac, -, -, -, -, -, hcomp⟩ := hX
  set j := algebraMap F L with hjdef
  have hj : Function.Injective j := j.injective
  choose g hg using fun z => (hFo.2 z).1
  have hadd : ∀ z w, g (z + w) = g z + g w := fun z w => hj (by rw [← hg]; simp only [map_add]; rw [hg, hg])
  have hmul : ∀ z w, g (z * w) = g z * g w := fun z w => hj (by rw [← hg]; simp only [map_mul]; rw [hg, hg])
  have hone : g 1 = 1 := hj (by rw [← hg]; simp)
  have hzero : g 0 = 0 := hj (by rw [← hg]; simp)
  let gh : F →+* F := { toFun := g, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := hadd }
  have hit : ∀ N z, (s.σ ^ N) (j z) = j (g^[N] z) := by
    intro N
    induction N with
    | zero => intro z; rfl
    | succ N ih =>
      intro z
      rw [pow_succ']
      show s.σ ((s.σ ^ N) (j z)) = _
      rw [ih, hg, Function.iterate_succ_apply']
  have hper : ∀ z, ∃ N > 0, g^[N] z = z := by
    intro z
    obtain ⟨N, hN, h⟩ := (hFo.2 z).2
    exact ⟨N, hN, hj (by rw [← hit, h])⟩
  have hinj : Function.Injective g := fun z w h => hj (s.σ.injective (by rw [hg, hg, h]))
  have hsurj : Function.Surjective g := by
    intro z
    obtain ⟨N, hN, h⟩ := hper z
    refine ⟨g^[N - 1] z, ?_⟩
    rw [← Function.iterate_succ_apply' g, Nat.succ_eq_add_one, Nat.sub_add_cancel hN, h]
  let σ0 : F ≃+* F := RingEquiv.ofBijective gh ⟨hinj, hsurj⟩
  have hσ0 : ∀ z, σ0 z = g z := fun z => rfl
  have hq : 0 < l ^ (2 * f) := pow_pos hl.pos _
  have hk : ∀ c : κ, g (algebraMap κ F c) = algebraMap κ F (c ^ l ^ (2 * f)) := by
    intro c
    apply hj
    rw [← hg, hcomp, hFo.1, hcomp]
    simp only [map_pow]
  have keep : KeepsK (K := κ) σ0 := fun c => ⟨c ^ l ^ (2 * f), by rw [hσ0, hk]⟩
  have keep_symm : KeepsK (K := κ) σ0.symm := by
    intro c
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hq
    refine ⟨c', ?_⟩
    rw [RingEquiv.symm_apply_eq, hσ0, hk, hc']
  refine ⟨⟨σ0, keep, keep_symm⟩, fun z => (hg z).trans rfl, fun c => hk c, fun z => ?_⟩
  refine ⟨⟨g z, rfl⟩, ?_⟩
  obtain ⟨N, hN, h⟩ := hper z
  refine ⟨N, hN, ?_⟩
  have : ∀ M w, (σ0 ^ M) w = g^[M] w := by
    intro M
    induction M with
    | zero => intro w; rfl
    | succ M ih =>
      intro w
      rw [pow_succ']
      show σ0 ((σ0 ^ M) w) = _
      rw [ih, Function.iterate_succ_apply']
      rfl
  exact (this N z).trans h

end PadicSections.G.LocalCurveModels
