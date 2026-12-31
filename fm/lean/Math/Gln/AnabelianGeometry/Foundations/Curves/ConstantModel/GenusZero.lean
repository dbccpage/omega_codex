import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.SubfieldFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.RationalPoles
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

noncomputable section

open Classical

namespace PadicSections.G.GenusZeroRationality

open PadicSections.G.ThetaVarieties

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_add (D E : B.HDiv K F) : B.HDiv.deg (D + E) = B.HDiv.deg D + B.HDiv.deg E := by
  unfold B.HDiv.deg
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

theorem deg_nonneg (E : B.HDiv K F) (h0 : ∀ V, 0 ≤ E V) : 0 ≤ B.HDiv.deg E := by
  unfold B.HDiv.deg
  exact Finsupp.sum_nonneg fun V _ => mul_nonneg (h0 V) (Nat.cast_nonneg _)

theorem deg_mono (D E : B.HDiv K F) (h : ∀ V, E V ≤ D V) : B.HDiv.deg E ≤ B.HDiv.deg D := by
  have e : D = E + (D - E) := by abel
  rw [e, deg_add]
  have := deg_nonneg (D - E) (fun V => by simp [h V])
  linarith

theorem deg_eq_sum (E : B.HDiv K F) (hd : ∀ V : B.HPlace K F, V.deg = 1) :
    B.HDiv.deg E = ∑ V ∈ E.support, E V := by
  unfold B.HDiv.deg Finsupp.sum
  simp [hd]

theorem single_of_deg_one (E : B.HDiv K F) (h0 : ∀ V, 0 ≤ E V) (hd : ∀ V : B.HPlace K F, V.deg = 1)
    (hE : B.HDiv.deg E = 1) : ∃ V, E = Finsupp.single V 1 := by
  rw [deg_eq_sum E hd] at hE
  have hne : E.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hE
    exact zero_ne_one hE
  have hge : ∀ V ∈ E.support, 1 ≤ E V := by
    intro V hV
    have := Finsupp.mem_support_iff.1 hV
    have := h0 V
    omega
  have hcard : (E.support.card : ℤ) ≤ 1 := by
    rw [← hE]
    have := Finset.card_nsmul_le_sum E.support (fun V => E V) 1 hge
    simpa using this
  have hc1 : E.support.card = 1 := by
    have := hne.card_pos
    omega
  obtain ⟨V, hV⟩ := Finset.card_eq_one.1 hc1
  refine ⟨V, ?_⟩
  have hEV : E V = 1 := by
    rw [hV, Finset.sum_singleton] at hE
    exact hE
  rw [← hEV]
  exact Finsupp.support_eq_singleton.1 hV |>.2 ▸ rfl

theorem pole_apply (D : B.HDiv K F) (V : B.HPlace K F) : PadicSections.O.DivisorPolePart₂ D V = max (-D V) 0 := by
  unfold PadicSections.O.DivisorPolePart₂
  rw [Finsupp.mapRange_apply]

theorem exists_transcendental_generator_of_genus_zero [IsAlgClosed K] (hF : B.IsFunField K F) (hg : B.IsGenus K F 0) :
    ∃ x : F, Transcendental K x ∧ IntermediateField.adjoin K ({x} : Set F) = ⊤ := by
  obtain ⟨-, hunif, -, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base K F hF
  have : Nonempty (B.HPlace K F) := Infinite.nonempty _
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (B.HPlace K F))
  set D : B.HDiv K F := Finsupp.single v₀ 1 with hD
  have hDdeg : B.HDiv.deg D = 1 := by
    rw [PadicSections.G.SingleDegreeAssembly.deg_single, hdeg1 v₀]
    simp
  obtain ⟨hfd, hℓ⟩ := hg.1 D
  rw [hDdeg] at hℓ
  have hx : ∃ x ∈ B.LSp D, x ∉ Set.range (algebraMap K F) := by
    by_contra h
    push_neg at h
    have hle : B.LSp D ≤ Submodule.span K {(1 : F)} := by
      intro x hx
      obtain ⟨c, rfl⟩ := h x hx
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h1 := Submodule.finrank_mono hle
    have h2 := finrank_span_le_card (R := K) ({(1 : F)} : Set F)
    simp at h2
    omega
  obtain ⟨x, hxD, hxr⟩ := hx
  have htr : Transcendental K x := fun halg => hxr (hF.2.2 x halg)
  obtain ⟨⟨Dx, hDx⟩, hP⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds K F hF x htr
  obtain ⟨hfin, hrk⟩ := hP Dx hDx
  have hIn := PadicSections.G.PoleAtRationalPoint.inRiemannRochSpace_of_mem D hxD
  have hple : ∀ V, PadicSections.O.DivisorPolePart₂ Dx V ≤ D V := by
    intro V
    rw [pole_apply]
    have hDV : 0 ≤ D V := by
      rw [hD, Finsupp.single_apply]
      split_ifs <;> omega
    refine max_le ?_ hDV
    obtain ⟨t, ht⟩ := hunif V
    have h1 := hIn V t ht
    rw [hDx V t ht] at h1
    have ht0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
    have := (zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 h1
    omega
  have hp0 : ∀ V, 0 ≤ PadicSections.O.DivisorPolePart₂ Dx V := fun V => by rw [pole_apply]; exact le_max_right _ _
  have hdle := deg_mono D _ hple
  rw [hDdeg, ← hrk] at hdle
  have hpos : 0 < Module.finrank (IntermediateField.adjoin K ({x} : Set F)) F := Module.finrank_pos
  refine ⟨x, htr, IntermediateField.finrank_eq_one_iff_eq_top.1 ?_⟩
  omega

end PadicSections.G.GenusZeroRationality
