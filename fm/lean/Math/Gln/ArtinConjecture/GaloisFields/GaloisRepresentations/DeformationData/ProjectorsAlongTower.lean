import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.Restriction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.EvenDegree
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Monotone
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.EvenDegree (gmem mem_gal_sup_iff_and mem_gal_of_le_of_mem_gal fd_of_le)

theorem le_of_gal {F E : Fld} (h : Gal F ≤ Gal E) : E ≤ F := fun x hx => by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  exact fun g hg => gmem.1 (h hg) x hx

theorem fix_adjoin {g : AbsGaloisRat} {S : Set Qb} (h : ∀ a ∈ S, g a = a) : ∀ x ∈ IntermediateField.adjoin ℚ S, g x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a => exact g.commutes a
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | inv a _ ha => rw [map_inv₀, ha]
  | mul a b _ _ ha hb => rw [map_mul, ha, hb]

theorem ok_of_le₂ {δ s : Qb} {F F' : Fld} (h : Ok δ s F') (hle : F ≤ F') : Ok δ s F := by
  obtain ⟨hfd, htr⟩ := h.tr
  have := fd_of_le hle
  letI : Algebra F F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower ℚ F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F F' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  exact ⟨⟨inferInstance, NumberField.IsTotallyReal.of_algebra F F'⟩, h.im, h.re, fun hs => h.out (hle hs)⟩

theorem new_mono {p : ℕ} {T T' : Finset ℕ} {Fs Fs' : Fld} {l : ℕ} (hle : Fs ≤ Fs')
    (h : New p T T' Fs' l) : New p T T' Fs l :=
  ⟨h.1, h.2.1, h.2.2.1, fun P hP hl g hg σ x hx => h.2.2.2 P hP hl g hg σ x (sup_le_sup_right hle _ hx)⟩

theorem step_mono {p : ℕ} {T T' : Finset ℕ} {Fs Fs' F F' : Fld} (hle : Fs ≤ Fs')
    (h : Step p T T' Fs' F F') : Step p T T' Fs F F' := by
  obtain ⟨h1, h2, l, hl, h3⟩ := h
  exact ⟨h1, h2, l, new_mono hle hl, h3⟩

theorem tower_fd {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ} {t : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) (hF : FiniteDimensional ℚ F0) :
    FiniteDimensional ℚ (t m) ∧ F0 ≤ t m :=
  ⟨((ArtinGaloisProofs.EvenDegree.tower_props h hF) m le_rfl).2, ((ArtinGaloisProofs.EvenDegree.tower_props h hF) m le_rfl).1⟩

theorem tower_concat {p : ℕ} {T T' : Finset ℕ} {Fs F0 : Fld} {m m' : ℕ} {t t' : ℕ → Fld}
    (h : Tower p T T' Fs F0 m t) (h' : Tower p T T' (Fs ⊔ t m) (t m) m' t') :
    ∃ u : ℕ → Fld, Tower p T T' Fs F0 (m + m') u ∧ u (m + m') = t' m' := by
  refine ⟨fun i => if i ≤ m then t i else t' (i - m), ⟨by simpa using h.1, fun i hi => ?_⟩, ?_⟩
  · dsimp only
    by_cases h1 : i + 1 ≤ m
    · rw [if_pos (by omega : i ≤ m), if_pos h1]
      exact h.2 i (by omega)
    · rw [if_neg h1]
      have key := h'.2 (i - m) (by omega)
      have e : i + 1 - m = i - m + 1 := by omega
      rw [e]
      by_cases h2 : i ≤ m
      · obtain rfl : i = m := by omega
        rw [if_pos le_rfl]
        simp only [Nat.sub_self] at key ⊢
        rw [h'.1] at key
        exact step_mono (sup_le (le_sup_left.trans le_sup_left) le_sup_right) key
      · rw [if_neg h2]
        exact step_mono (sup_le (le_sup_left.trans le_sup_left) le_sup_right) key
  · dsimp only
    rcases Nat.eq_zero_or_pos m' with rfl | hm
    · simp [h'.1]
    · rw [if_neg (by omega)]; simp

section span
variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ s : Qb}

theorem spans_tower (hPF : ProjFacts) (h7 : 7 ≤ p) (hc : IsCompleteNoetherianLocal₅ p A) {T T' : Finset ℕ} {Fs F0 : Fld} {m : ℕ}
    {t : ℕ → Fld} (ht : Tower p T T' Fs F0 m t) (hF : FiniteDimensional ℚ F0) (hok : Ok δ s (t m))
    {r : AutomorphyLiftingStatement.Rep p A} (hl : ArtinGalois.Lift.IsLift δ s F0 r) :
    InvolutionProjectors (Gal (kF δ (t m))) r = InvolutionProjectors (Gal (kF δ F0)) r := by
  have hmono : ∀ i, i ≤ m → t i ≤ t m := by
    suffices ∀ d i, i + d = m → t i ≤ t m from fun i hi => this (m - i) i (by omega)
    intro d
    induction d with
    | zero => intro i hi; exact le_of_eq (by rw [show i = m by omega])
    | succ d ih => intro i hi; exact (ht.2 i (by omega)).1.1.trans (ih (i + 1) (by omega))
  have hall : ∀ i, i ≤ m → InvolutionProjectors (Gal (kF δ (t i))) r = InvolutionProjectors (Gal (kF δ F0)) r := by
    intro i
    induction i with
    | zero => intro _; rw [ht.1]
    | succ i ih =>
      intro hi
      have hstep := (ht.2 i (by omega)).1
      have hoki := ok_of_le₂ hok (hmono i (by omega))
      have hgal : CharactersWithLocalConditions.GalOver (t i) (t (i + 1)) := by
        refine ⟨hstep.1, fun g hg h hh => gmem.2 fun x hx => ?_⟩
        have hy : g⁻¹ x ∈ t (i + 1) := hstep.2.2.2.2.2.1 _ (inv_mem hg) x hx
        show g (h (g⁻¹ x)) = x
        rw [gmem.1 hh _ hy]
        exact g.apply_symm_apply x
      rw [← ih (by omega)]
      exact (hPF p δ s (t i) A r h7 hoki hc
        (ArtinGaloisProofs.LiftingTowerInduction.lift_res hl ((ArtinGaloisProofs.EvenDegree.tower_props ht hF) i (by omega)).1)).2.2
        (t (i + 1)) (t (i + 1)) hstep.1 le_rfl hgal (ok_of_le₂ hok (hmono (i + 1) hi))
  exact hall m le_rfl

end span

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4}
  {d6 : I6 d5} {d7 : I7 d6}

theorem sq_mem (a : ℚ) : ArtinGalois.Data.sq a ∈ sqrtF a := IntermediateField.mem_adjoin_simple_self ℚ _

theorem omega_one_iff (g : AbsGaloisRat) : d2.ω g = 1 ↔ g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := by
  unfold I2.ω ArtinGalois.Data.quad
  split_ifs with h <;> simp [h]

theorem finiteDimensional_Mt₃ (d6 : I6 d5) : FiniteDimensional ℚ d6.Mt := by
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.fd_M d6
  have hle : d6.Mt ≤ d6.M ⊔ d2.k' := le_of_gal fun g hg => by
    obtain ⟨h1, h2⟩ := mem_gal_sup_iff_and.1 hg
    obtain ⟨a, b⟩ := (d6.hM g).1 h1
    exact (d6.hMt g).2 ⟨a, b, (omega_one_iff g).2 (gmem.1 h2 _ ((le_sup_right : _ ≤ d2.k') (sq_mem _)))⟩
  exact fd_of_le hle

theorem sqrt_mem_Mt (d6 : I6 d5) : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt :=
  (le_of_gal (F := d6.Mt) (E := sqrtF (d2.l1 : ℚ)) fun g hg => by
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have h1 := (omega_one_iff g).1 ((d6.hMt g).1 hg).2.2
    exact fix_adjoin (by rintro a rfl; exact h1) x hx) (sq_mem _)

end data

end ArtinGaloisProofs.B3setup
