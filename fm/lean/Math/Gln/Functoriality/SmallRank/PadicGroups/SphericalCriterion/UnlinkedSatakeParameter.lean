import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
open LocalHarmonicAnalysis.LinkedSegments LocalHarmonicAnalysis.GeometricLemma WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace UnitaryBaseChange.SphericalGeneralLinearTransfer
theorem str_pt {x : Pt} (p : Cl x × ℕ) (h : p.2 = 0) : AutomorphicTensorProduct.str p = {p.1} := by
  obtain ⟨c, k⟩ := p
  simp only at h; subst h
  simp [AutomorphicTensorProduct.str, AutomorphicTensorProduct.tw_nu_zero]
theorem str_two {x : Pt} (z : ℂ) : AutomorphicTensorProduct.str (ch (nu x (z - 1 / 2)), 1) = {ch (nu x (z - 1)), ch (nu x z)} := by
  rw [AutomorphicTensorProduct.str, Finset.range_val]
  simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero, twist_charClass, ← nu_add]
  rw [Multiset.insert_eq_cons, Multiset.cons_swap]
  congr 3 <;> push_cast <;> ring_nf
theorem qv1 {x : Pt} : (SymplecticTransfer.qv x.v : ℂ) ≠ 1 := by
  have := SymplecticTransfer.one_lt_residueCard₇ x.v
  exact fun e => by norm_cast at e; linarith
theorem cq0 {x : Pt} (z : ℂ) : (SymplecticTransfer.qv x.v : ℂ) ^ (-z) ≠ 0 := by
  simp [SymplecticTransfer.residueCard_ne_zero₄]
theorem unl : GenericUnramifiedUnlinked := by
  intro E _ w N ρ α n0 g ⟨ψ, hc, h1, hg⟩ ⟨sph, z, hsub, hα⟩
  let x : Pt := ptV E w
  obtain ⟨M, hM, h0⟩ := AutomorphicTensorProduct.spherical_segments_are_points (x := x) (ψ := ψ) ⟨hc, h1⟩ n0 g hg sph
  have hs := BaseChangeAndInduction.CuspFormLocalComponents₂.supp_borel (x := x) g hsub
  have hsp : supp (cl ρ) = M.map Prod.fst := by
    rw [hM.supp, ← Multiset.bind_singleton]
    exact Multiset.bind_congr fun p hp => str_pt p (h0 p hp)
  have mem : ∀ i, ∃ p ∈ M, p.1 = ch (nu x (z i)) := fun i => by
    have : ch (nu x (z i)) ∈ supp (cl ρ) := by
      rw [hs]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    rw [hsp] at this
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 this
    exact ⟨p, hp, e⟩
  intro i j e
  rw [hα, hα] at e
  have ne : ch (nu x (z i)) ≠ ch (nu x (z j)) := fun h => by
    have := BaseChangeAndInduction.CuspFormLocalComponents₂.qPow_eq_of_charClass_eq h
    change (SymplecticTransfer.qv w : ℂ) ^ (-z i) = (SymplecticTransfer.qv w : ℂ) ^ (-z j) at this
    rw [this] at e
    exact qv1 (x := x) (mul_right_cancel₀ (cq0 (x := x) (z j)) (by rw [one_mul]; exact e.symm))
  have e' : nu x (z i) = nu x (z j - 1) := BaseChangeAndInduction.SupportCharacterSeparation.nu_eq (by
    show (SymplecticTransfer.qv w : ℂ) ^ (-z i) = (SymplecticTransfer.qv w : ℂ) ^ (-(z j - 1))
    rw [e, neg_sub, sub_eq_add_neg, Complex.cpow_add _ _ (by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ w), Complex.cpow_one])
  obtain ⟨p, hp, hp1⟩ := mem i
  obtain ⟨p', hp', hp'1⟩ := mem j
  refine hM.unl p hp p' hp' ⟨fun h => ?_, fun h => ?_, ⟨(ch (nu x (z j - 1 / 2)), 1), cuspidal_charClass (nu_cont (z j - 1 / 2)), fun c => ?_⟩⟩
  · rw [str_pt p (h0 p hp), str_pt p' (h0 p' hp')] at h
    exact ne (by simpa [hp1, hp'1] using h (Multiset.mem_singleton_self _))
  · rw [str_pt p (h0 p hp), str_pt p' (h0 p' hp')] at h
    have := Multiset.mem_singleton.1 (h (Multiset.mem_singleton_self _))
    exact ne (by rw [← hp1, ← hp'1, this])
  · rw [str_two, str_pt p (h0 p hp), str_pt p' (h0 p' hp'), hp1, hp'1, ← e']
    simp
end UnitaryBaseChange.SphericalGeneralLinearTransfer
