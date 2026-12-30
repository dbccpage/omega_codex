import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.Basic
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientMap
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesSplitting.Main
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Linearity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.NormalFormUniqueness
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.CompatibleSystemsLimit
noncomputable section
open Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section C1lB
variable {r : ℕ} {O S S2 K K2 : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing S2]
  [NormedCommRing K] [NormedCommRing K2] {D : PolarGapData r O}

theorem continuous_of_norm_map_le (T : S →+* S2) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) : Continuous T :=
  AddMonoidHomClass.continuous_of_bound T 1 (fun x => by simpa using hT x)

theorem map_ringInverse_natCast {l : ℕ} (Ψ : K →+* K2) (h : IsUnit (l : K)) :
    Ψ (Ring.inverse (l : K)) = Ring.inverse (l : K2) := by
  have h1 : (l : K) * Ring.inverse (l : K) = 1 := Ring.mul_inverse_cancel _ h
  have h2 : (l : K2) * Ψ (Ring.inverse (l : K)) = 1 := by
    rw [← map_natCast Ψ l, ← map_mul, h1, map_one]
  have hu : IsUnit (l : K2) := ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
  calc Ψ (Ring.inverse (l : K)) = Ring.inverse (l : K2) * ((l : K2) * Ψ (Ring.inverse (l : K))) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (l : K2) := by rw [h2, mul_one]

theorem map_lo_of_norm_le {l : ℕ} (C : Ce K) (C2 : Ce K2) (hq : C.IsScaledPrimeInvertible l) (hq2 : C2.IsScaledPrimeInvertible l) (Ψ : K →+* K2)
    (hΨ : ∀ x, ‖Ψ x‖ ≤ ‖x‖) {u : K} (hu : U1 u) : Ψ (lo l u) = lo l (Ψ u) := by
  have hN3 := padicLogarithm_of_oneUnitNormalForm oneUnitNormalForm_holds
  have hu2 : U1 (Ψ u) := by
    show ‖Ψ u - 1‖ < 1
    rw [← map_one Ψ, ← map_sub]; exact (hΨ _).trans_lt hu
  have t1 := ((hN3 l K C hq).1 u hu).1
  have t2 := ((hN3 l K2 C2 hq2).1 (Ψ u) hu2).1
  have hcont : Continuous Ψ := continuous_of_norm_map_le Ψ hΨ
  have t3 := (hcont.tendsto _).comp t1
  obtain ⟨i, -, -, hi⟩ := hq.2.1
  have hU : IsUnit (l : K) := ⟨⟨_, _, hi, by rw [mul_comm]; exact hi⟩, rfl⟩
  refine tendsto_nhds_unique ?_ t2
  refine t3.congr fun n => ?_
  simp only [Function.comp, map_mul, map_pow, map_sub, map_one, map_ringInverse_natCast Ψ hU]


theorem contracting_ringHom_acts_on_cover {l : ℕ} [Fact l.Prime] (C : PolarGapLaurentChart D S K) (C2 : PolarGapLaurentChart D S2 K2) (T : S →+* S2) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hι : ∀ c, T (C.ι c) = C2.ι c) (hl : ‖(l : K)‖ < 1) (hl2 : ‖(l : K2)‖ < 1) :
    ∃ (Ψ : K →+* K2) (τ : C.toCe.Z l →+ C2.toCe.Z l), C.Up C2.toLr T Ψ ∧ (∀ x, ‖Ψ x‖ ≤ ‖x‖) ∧
      (∀ ρ, 0 ≤ ρ → ρ < 1 → C.LiftsCoefficientMap C2 T ρ τ) ∧
      (C.toCe.IsScaledPrimeInvertible l → C2.toCe.IsScaledPrimeInvertible l → ∀ (L : C.toCe.Q → K) (L2 : C2.toCe.Q → K2), C.toCe.Lo l L → C2.toCe.Lo l L2 →
        ∀ y, Ψ (L (C.toCe.at y 0)) = L2 (C2.toCe.at (τ y) 0)) := by
  have := C2.ul.1
  set Ψ := PadicSections.G.LtL_L1_D.LaurentCoeffMapHom C.toLr C2.toLr T hT with hΨdef
  have hup : C.Up C2.toLr T Ψ := PadicSections.G.LtL_L1_D.up_laurentCoeffMapHom C.toLr C2.toLr T hT
  have hup' : ∀ x j i, C2.co (Ψ x) j i = T (C.co x j i) := hup
  have hΨn : ∀ x, ‖Ψ x‖ ≤ ‖x‖ := fun x =>
    boundedLaurent_norm_le_of_coeff C2.toLr (norm_nonneg x) fun j i => by rw [hup']; exact (hT _).trans (boundedLaurent_norm_coeff_le _ _ _ _)
  have hU1 : ∀ u, U1 u → U1 (Ψ u) := fun u hu => by
    show ‖Ψ u - 1‖ < 1
    rw [← map_one Ψ, ← map_sub]; exact (hΨn _).trans_lt hu
  have hcT := continuous_of_norm_map_le T hT
  have hMo : C.toCe.IsContractingMorphism C2.toCe Ψ := by
    intro x
    refine ⟨hΨn x, fun hx => ?_, fun hx => ?_⟩
    · have h := ((C.ft x).1).1 hx
      refine ((C2.ft (Ψ x)).1).2 fun j n => ?_
      have h2 := (h j n).map T hcT
      convert h2 using 1
      · funext p; simp [Function.comp, po, hup', hι]
      · rw [hup', map_sub, hup']; split_ifs <;> simp
    · have h := ((C.ft x).2.1).1 hx
      refine ((C2.ft (Ψ x)).2.1).2 ?_
      funext p
      have hp := congrFun h p
      simp only [po, Pi.zero_apply] at hp ⊢
      rw [hup', hp, map_zero]
  obtain ⟨-, h4⟩ := compatibleSeqPadicLinearity_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds l K C.toCe hl
  obtain ⟨ψQ, hψ1, hψ2⟩ := (h4 K2 C2.toCe hl2).1 Ψ hMo
  let ψG : C.toCe.G 1 →+ C2.toCe.G 1 :=
    { toFun := fun g => ⟨ψQ g.1, hψ2 1 g.1 g.2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro a b; apply Subtype.ext; simp }
  let τ : C.toCe.Z l →+ C2.toCe.Z l :=
    { toFun := fun x => ⟨fun n => ψG (x.1 n), by
        rw [mem_compatibleSystems_iff₂]; intro n; rw [← map_nsmul, (mem_compatibleSystems_iff₂ l _ _).1 x.2 n]⟩
      map_zero' := by apply Subtype.ext; funext n; apply Subtype.ext; simp [ψG]
      map_add' := by intro a b; apply Subtype.ext; funext n; apply Subtype.ext; simp [ψG] }
  have hat : ∀ x n, C2.toCe.at (τ x) n = ψQ (C.toCe.at x n) := fun _ _ => rfl
  refine ⟨Ψ, τ, hup, hΨn, ?_, ?_⟩
  · intro ρ hρ0 hρ1 x n u u2 hu hx hcl
    rw [hat, hx, hψ1 u (isUnit_of_oneUnit C.toCe hu)]
    have hnear : ‖u2 - Ψ u‖ ≤ ρ := boundedLaurent_norm_le_of_coeff C2.toLr hρ0 fun j i => by
      rw [map_sub, Pi.sub_apply, Pi.sub_apply, hup']; exact hcl j i
    obtain ⟨-, hm⟩ := oneUnit_and_class_sub_mem_of_near oneUnitNormalForm_holds C2.toCe (hU1 u hu) hρ1 hnear
    rw [← neg_sub]; exact neg_mem hm
  · intro hq hq2 L L2 hL hL2 y
    have hy : C.toCe.at y 0 ∈ C.toCe.G 1 := (y.1 0).2
    obtain ⟨z, -, hz1, -, hg⟩ := (mem_filtration_iff_normalForm C.toCe 1 zero_le_one _).1 hy
    have hu := oneUnit_one_add C.toCe hz1
    rw [hat, hg, hψ1 _ (isUnit_of_oneUnit C.toCe hu), hL _ hu, hL2 _ (hU1 _ hu), ← map_lo_of_norm_le C.toCe C2.toCe hq hq2 Ψ hΨn hu]
    have hmul : ∀ c s, T.toAddMonoidHom (C.ι c * s) = C2.ι c * T.toAddMonoidHom s := by
      intro c s; simp [map_mul, hι]
    exact ((L3_of L1_holds) r O S K D C).2.2.2 S2 K2 C2 T.toAddMonoidHom Ψ hcT hmul hup _ |>.2

end C1lB
end PadicSections.G.LocalCurveModels
