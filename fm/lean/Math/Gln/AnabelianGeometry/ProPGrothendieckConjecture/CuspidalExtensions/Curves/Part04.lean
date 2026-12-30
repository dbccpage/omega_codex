import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.GenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)

theorem curves_GZ_of_KI_KJ_NC : KernelActsThroughProPGroup → FunctionFieldExtensionLemma1 → PlaceValuationRingLemma → CurveKernelActsTrivially := by
  intro ki kj nc p _ g n B F E _ _ _ _ _ _ _ _ _ χ M C i P E' _ _ _ _ _ _ A hn hχ ⟨γ, hγ⟩ ⟨d1, d2, d3, S, b, ε, π, d4, d5, d6, d7⟩ x hx
  replace d7 : ∀ δ, i (geometricGaloisInclusion₃ C δ) = M.j (π δ) := d7
  obtain ⟨⟨Z, z1, z2, z3, z4⟩, k2⟩ := ki p g n B F E C.G P E' χ M i A hn hχ d1
  have s1 : ∀ V O δ, V ∉ S → Ine V O δ → geometricGaloisInclusion₃ C δ ∈ Z := fun V O δ hV hI => by
    have h1 : π δ = 1 := (d5.2.2 δ).2 fun N _ _ _ h => h V O δ hV hI
    obtain ⟨n1, n2⟩ := nc p C V O hI.1
    obtain ⟨m, δ', hm, h⟩ := n1 γ
    change _ ∈ (Z : Set C.G)
    rw [z1]
    refine k2 _ (γ ^ m * geometricGaloisInclusion₃ C δ') (by rw [d7, h1, map_one]) (fun o => hγ ?_) fun U a u1 u2 u3 => ?_
    · rw [map_mul, map_mul, d7, Mx_proj_comp_j, mul_one, map_pow, map_pow, map_pow] at o
      exact o.of_pow hm.ne'
    · rw [d3]
      exact n2 _ δ U a h hI u1 u2 u3
  have s2 : ∀ δ, π δ = 1 → geometricGaloisInclusion₃ C δ ∈ Z := fun δ hδ => by
    by_contra hz
    obtain ⟨W, hW⟩ := exists_openNormalSubgroup_coset_subset_nhds ((z1 ▸ z3 : IsClosed (Z : Set C.G)).isOpen_compl.mem_nhds hz)
    let V := W.toSubgroup ⊔ Z
    have Vo : IsOpen (V : Set C.G) := Subgroup.isOpen_mono le_sup_left W.isOpen
    obtain ⟨a, ha⟩ := z4 V Vo le_sup_right
    let N := V.comap (geometricGaloisInclusion₃ C)
    have No : IsOpen (N : Set C.H) := Vo.preimage (continuous_puncturedCurve_res C)
    have : Finite (C.H ⧸ N) := N.quotient_finite_of_isOpen No
    have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have Nn : (N.map π).Normal := Subgroup.Normal.map inferInstance π d5.2.1
    have : (N.map π).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (N.index_map_dvd d5.2.1)⟩
    obtain ⟨e, he⟩ := M.S.pro ⟨N.map π, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((N.isClosed_of_isOpen No).isCompact.image d5.1).isClosed⟩
    have pg : IsPGroup p (C.H ⧸ N) := QuotientGroup.mk'_surjective N |>.forall.2 fun h => by
      obtain ⟨y, hy, e1⟩ := (N.map π).pow_index_mem (π h)
      rw [show (N.map π).index = p ^ e from he] at e1
      have k1 : geometricGaloisInclusion₃ C (y⁻¹ * h ^ p ^ e) ∈ i.ker := by rw [MonoidHom.mem_ker, d7, map_mul, map_inv, e1, map_pow, inv_mul_cancel, map_one]
      have k3 := (V.subgroupOf i.ker).pow_index_mem ⟨_, k1⟩
      rw [show (V.subgroupOf i.ker).index = p ^ a from ha] at k3
      have k4 : (y⁻¹ * h ^ p ^ e) ^ p ^ a ∈ N := by rw [Subgroup.mem_comap, map_pow]; exact k3
      have k5 : QuotientGroup.mk' N y = 1 := (QuotientGroup.eq_one_iff _).2 hy
      refine ⟨e + a, ?_⟩
      have k6 : QuotientGroup.mk' N _ = 1 := (QuotientGroup.eq_one_iff _).2 k4
      rwa [map_pow, map_mul, map_inv, k5, inv_one, one_mul, map_pow, ← pow_mul, ← pow_add] at k6
    have hV : geometricGaloisInclusion₃ C δ ∈ V := (d5.2.2 δ).1 hδ N inferInstance No (IsPGroup.iff_card.1 pg)
      fun V' O δ' h1 h2 => (le_sup_right : Z ≤ V) (s1 V' O δ' h1 h2)
    obtain ⟨w, hw, z, hz', e1⟩ := Subgroup.mem_sup_of_normal_left.1 hV
    refine hW z ?_ hz'
    rw [← e1, map_mul, show QuotientGroup.mk' W.toSubgroup w = 1 from (QuotientGroup.eq_one_iff _).2 hw, one_mul]
  refine kj p g n B F E χ M C.G P E' i A x hn hx (d5.2.1.forall.2 fun δ => ⟨geometricGaloisInclusion₃ C δ, d7 δ, ?_⟩)
  obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion x
  rw [← z1, ← hc, ← map_inv, ← map_mul]
  refine s2 _ (M.inj ?_)
  rw [← d7, map_mul, hc]
  simp [hx]
theorem functionFieldExtensionLemma3_of_curveKernelActsTrivially : FunctionFieldExtensionLemma → CurveKernelActsTrivially → FunctionFieldExtensionLemma2 → FunctionFieldExtensionLemma3 := by
  intro gd gz dt p _ g n B F E _ _ _ _ _ _ _ _ _ χ M J hn hχ ⟨x, hx, ho⟩ ⟨C, i, h1, h2⟩
  obtain ⟨P, E', _, _, _, _, _, _, A, hA⟩ := gd p g n B F E χ M C i hn h1
  obtain ⟨e, rfl⟩ := M.surj x
  obtain ⟨γ, rfl⟩ : e ∈ i.range := by rw [h2]; exact hx
  obtain ⟨E'', _, _, _, A', h⟩ := dt p g n B F E χ M C.G P E' i A _ hn h1.1 h2 (gz p g n B F E χ M C i P E' A hn hχ ⟨γ, ho⟩ h1) hA
  exact ⟨P, E'', _, _, ‹_›, _, _, ‹_›, A', h⟩
end ProPGrothendieck.CuspidalExtension
