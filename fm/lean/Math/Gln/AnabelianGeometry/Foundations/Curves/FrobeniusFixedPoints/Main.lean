import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPoints.ImageOfSubgroup
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPoints.IndexPrimeToL
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPoints.PointCountGrowth
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPoints.FixedSubgroups
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.FiniteOrbit
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.Part04
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ActionOnDiscPoints
import Gln.AnabelianGeometry.Foundations.Curves.PatchedCorrespondence.PointDifferences

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.ArtinSchreierPicard

theorem Z1_of (hW1 : PadicSections.G.HR.WeilSchmidtFrobenius) : PadicSections.G.LocalCurveModels.Z1 := by
  intro l f κ F _ _ _ s φ hXt hf hFo hφ
  obtain ⟨hl, hch, hac, hFb, -, hF, -, -, -⟩ := hXt
  have : Fact l.Prime := ⟨hl⟩
  have := hch
  have := hac
  obtain ⟨⟨gen, hgen⟩, -⟩ := PadicSections.V.CBaseT_base κ F hF
  have hfb' : ∀ x : κ, ∃ n : ℕ, 1 ≤ n ∧ x ^ (l ^ n) = x := fun x => exists_pow_prime_pow_eq_self_of_isIntegral l x (hFb x)
  have horb' : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := fun x => by
    obtain ⟨-, N, hN, hNx⟩ := hFo.2 x
    exact finite_orbit_of_ringEquiv_pow_fixes s.σ x N hN (by simpa using hNx)
  obtain ⟨P, hmon, -, hRH, hcnt, -⟩ := hW1 l hl κ F hfb' hF gen hgen f hf s hFo.1 horb'
  have hq : 2 ≤ l ^ f := le_trans hl.two_le (Nat.le_self_pow (by omega) _)
  set rts := (P.map (Int.castRingHom ℂ)).roots with hrts
  let Fx : ℕ → Set (HPlace κ F) := fun j => {V | (HPlace.push s)^[j] V = V}
  let c : ℕ → ℕ := fun j => (Fx j).ncard
  have hc : ∀ j, 1 ≤ j → (c j : ℂ) = ((l ^ f : ℕ) : ℂ) ^ j + 1 - (rts.map (· ^ j)).sum :=
    fun j hj => (hcnt j hj).2.1
  have norms_le_uniformBound := pointCount_eventually_gt (l ^ f) hq rts hRH c hc
  obtain ⟨m, hm1, hm⟩ := norms_le_uniformBound 0
  obtain ⟨Q, hQ⟩ : (Fx m).Nonempty := Set.nonempty_of_ncard_ne_zero (hm m le_rfl).ne'
  obtain ⟨L, hL0, hL⟩ := exists_not_dvd_prod_geom_sum_roots l hl P hmon
  let σ : Pic κ F →+ Pic κ F := Pic.push s
  let S : AddSubgroup (Pic κ F) := ((QuotientAddGroup.mk' (Prin κ F)).comp (DegreeZeroDivisors κ F).subtype).range
  let A : ℕ → AddSubgroup (Pic κ F) := fun j => IterateFixedSubgroup S σ j
  have hAset : ∀ j, (A j : Set (Pic κ F)) = {x | x ∈ PadicSections.G.HR.pic0Set κ F ∧ (⇑(Pic.push s))^[j] x = x} :=
    fun j => rfl
  have hAfin : ∀ j, 1 ≤ j → (A j : Set (Pic κ F)).Finite := fun j hj => by
    rw [hAset]; exact (hcnt j hj).2.2.1
  have hAcard : ∀ j, 1 ≤ j → (Nat.card (A j) : ℂ) = (rts.map (fun α => 1 - α ^ j)).prod := fun j hj => by
    have e : Nat.card (A j) = (A j : Set (Pic κ F)).ncard := Nat.card_coe_set_eq _
    rw [e, hAset]
    exact (hcnt j hj).2.2.2
  have hJ1 : ∀ t, 1 ≤ m * (1 + L * t) := fun t => Nat.one_le_iff_ne_zero.2 (by positivity)
  have hB : ∀ t, ∀ x ∈ A (m * (1 + L * t)), x ∈ P0 κ F → φ x ∈ (A m ⊓ P0 κ F).map φ := by
    intro t
    obtain ⟨R, hRc, hRx⟩ := exists_index_smul_mem (A m) (A (m * (1 + L * t))) (iterateFixedSubgroup_le_mul S σ m _)
    have hRC : (R : ℂ) = (rts.map (fun α => ∑ i ∈ Finset.range (1 + L * t), (α ^ m) ^ i)).prod := by
      have h1 := hAcard _ (hJ1 t)
      have h2 := hAcard m hm1
      rw [← hRc] at h1
      push_cast at h1
      have e : (rts.map (fun α => 1 - α ^ (m * (1 + L * t)))).prod =
          (rts.map (fun α => 1 - α ^ m)).prod *
            (rts.map (fun α => ∑ i ∈ Finset.range (1 + L * t), (α ^ m) ^ i)).prod := by
        rw [← Multiset.prod_map_mul]
        congr 1
        apply Multiset.map_congr rfl
        intro α _
        rw [mul_neg_geom_sum, pow_mul]
      rw [e, ← h2] at h1
      have hne : (Nat.card (A m) : ℂ) ≠ 0 := by
        have : Finite (A m) := (hAfin m hm1).to_subtype
        have : 0 < Nat.card (A m) := Nat.card_pos
        exact_mod_cast this.ne'
      exact mul_left_cancel₀ hne h1
    exact map_mem_map_inf_of_not_dvd l hl (P0 κ F) φ (fun x hx N hN hNx => (hφ x hx).2.2 N hN hNx) (A m) _
      (hAfin _ (hJ1 t)) R (hL m t R hRC) hRx
  have hpush : ∀ j (Q1 Q2 : HPlace κ F), (⇑(Pic.push s))^[j] (df Q1 Q2) =
      df ((HPlace.push s)^[j] Q1) ((HPlace.push s)^[j] Q2) := by
    intro j
    induction j with
    | zero => intro _ _; rfl
    | succ j ih =>
      intro Q1 Q2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        pic_push_df]
  have hQJ : ∀ t, (HPlace.push s)^[m * (1 + L * t)] Q = Q := fun t =>
    (show Function.IsPeriodicPt (HPlace.push s) m Q from hQ).mul_const _
  have hdf : ∀ t (Q' : HPlace κ F), (HPlace.push s)^[m * (1 + L * t)] Q' = Q' →
      φ (df Q' Q) ∈ ((A m ⊓ P0 κ F).map φ : Set (Pic κ F)) := by
    intro t Q' hQ'
    refine hB t _ ⟨⟨⟨_, single_sub_single_mem_Div0 hF Q' Q⟩, rfl⟩, ?_⟩ (AddSubgroup.subset_closure ⟨Q', Q, rfl⟩)
    rw [hpush, hQ', hQJ t]
  let X : Set (HPlace κ F) := {Q' | ∃ t, (HPlace.push s)^[m * (1 + L * t)] Q' = Q'}
  have hXinf : X.Infinite := by
    intro hXf
    obtain ⟨j0, -, hj0⟩ := norms_le_uniformBound X.ncard
    have hJ : j0 ≤ m * (1 + L * j0) := by
      have h1 : j0 ≤ 1 + L * j0 := by nlinarith
      exact le_trans h1 (Nat.le_mul_of_pos_left _ hm1)
    have h1 := hj0 _ hJ
    have h2 : c (m * (1 + L * j0)) ≤ X.ncard := Set.ncard_le_ncard (fun V hV => ⟨j0, hV⟩) hXf
    omega
  let Bs : Set (Pic κ F) := ((A m ⊓ P0 κ F).map φ : Set (Pic κ F))
  have hBfin : Bs.Finite := by
    have h1 : ((A m ⊓ P0 κ F : AddSubgroup (Pic κ F)) : Set (Pic κ F)).Finite :=
      (hAfin m hm1).subset (fun x hx => hx.1)
    have h2 := h1.image φ
    refine h2.subset ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hx
    exact ⟨y, hy, rfl⟩
  let ψ : X → Bs := fun Q' => ⟨φ (df Q'.1 Q), hdf Q'.2.choose Q'.1 Q'.2.choose_spec⟩
  have : Infinite X := hXinf.to_subtype
  have : Finite Bs := hBfin.to_subtype
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber ψ
  obtain ⟨⟨Q0, hQ0⟩⟩ := (inferInstance : Nonempty (ψ ⁻¹' {b}))
  refine ⟨Q0.1, ?_⟩
  have exists_place_above₆ : (Subtype.val '' (ψ ⁻¹' {b}) : Set (HPlace κ F)).Infinite :=
    (Set.infinite_coe_iff.1 hb).image Subtype.val_injective.injOn
  apply exists_place_above₆.mono
  rintro _ ⟨Q', hQ', rfl⟩
  have e1 : φ (df Q'.1 Q) = b.1 := congrArg Subtype.val hQ'
  have e0 : φ (df Q0.1 Q) = b.1 := congrArg Subtype.val hQ0
  show φ (df Q'.1 Q0.1) = 0
  rw [placeDifference_eq_sub_placeDifference Q'.1 Q0.1 Q, map_sub, e1, e0, sub_self]

end PadicSections.G.LocalCurveModels
