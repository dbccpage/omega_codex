import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentStatements
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.SegmentLFactors
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
open LocalHarmonicAnalysis.LinkedSegments (cl pts)
open Matrix (GeneralLinearGroup)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TameTaylorWilesSystems.PrincipalSeriesSupport
variable {x : Pt} {n m k : ℕ}

theorem segment_twist_of_continuous {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.IsSeg σ k Δ) {χ : x.Kˣ →* ℂˣ}
    (c : Continuous χ) : AutomorphicRepresentationsGL.IsSeg (AutomorphicRepresentationsGL.twC σ (χ.comp GeneralLinearGroup.det)) k (AutomorphicRepresentationsGL.twC Δ (χ.comp GeneralLinearGroup.det)) := by
  obtain ⟨s, b, β, π, r, f, q⟩ := h
  choose f hf using f
  obtain rfl := funext hf
  exact ⟨AutomorphicRepresentationsGL.ZelevinskyClassification.supercuspidal_charTwist s c, AutomorphicRepresentationsGL.ZelevinskyClassification.good_charTwist b c, β, _, r, fun i => ⟨f i, rfl⟩,
    AutomorphicRepresentationsGL.ZelevinskyClassification.quotient_induced_charTwist c (fun i => AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_charTwist_iso ..)) q⟩

theorem segTw : SegTw := fun x n m k σ Δ η h c _ ⟨y, y0, hy⟩ => by
  have f : AutomorphicRepresentationsGL.Fixes (AutomorphicRepresentationsGL.twC Δ ((η⁻¹ : BaseChangeAndInduction.Chr x).comp GeneralLinearGroup.det)) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun _ : Fin n => (0 : ℤ)) :=
    ⟨y, y0, fun g hg => by
      show (((η⁻¹ : BaseChangeAndInduction.Chr x) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • Δ.π g y = y
      rw [hy g (AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL hg), smul_smul, ← Units.val_mul]
      simp⟩
  have inj := AutomorphicTensorProduct.ParahoricSubgroups.injective_of_segment_fixes_parahoric n (segment_twist_of_continuous h c.inv) f
  have d : n = m * (k + 1) := (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual h).1
  have m0 : 0 < m := h.1.1
  by_contra hk
  have n2 : 2 ≤ n := by rw [d]; nlinarith [Nat.pos_of_ne_zero hk]
  have := @inj ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
  simp at this

theorem supp_prod {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} {ρ : Rp (GLv (Fin n) x.v)}
    (q : AutomorphicRepresentationsGL.IsSegmentQuotientFamily β π Δ) (i : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β π) ρ) (g : ρ.Good) :
    LocalHarmonicAnalysis.LinkedSegments.supp (cl ρ) = ∑ a, (pts (Δ a) : Multiset (LocalHarmonicAnalysis.LinkedSegments.Cl x)) := by
  obtain ⟨e, he⟩ := i
  have s : LocalHarmonicAnalysis.LinkedSegments.IsQuotientOfProduct₂ (cl ρ) (List.ofFn fun a => cl (π a)) :=
    ⟨_, ρ, β, π, g, rfl, ⟨fun a => AutomorphicRepresentationsGL.Lt.good_fin (q a).2.1, rfl⟩,
      AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) e.toLinearMap e.surjective fun g y => he g y⟩
  rw [s.sq.supp, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun a _ => ?_
  show LocalHarmonicAnalysis.LinkedSegments.supp (cl (π a)) = _
  rw [← LocalHarmonicAnalysis.LinkedSegments.seg_supp (q a), AutomorphicRepresentationsGL.reindexToFin, LocalHarmonicAnalysis.ClassTwistDual.cl_rx']

theorem pt0 {Δ : AutomorphicRepresentationsGL.Sg x.v} (h : Δ.k = 0) {c} (hc : c ∈ pts Δ) : c = cl Δ.σ := by
  obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hc
  have l0 : (l : ℕ) = 0 := by have := l.2; omega
  rw [l0, h, ← BaseChangeAndInduction.tw_nu]
  simp [AutomorphicTensorProduct.tw_nu_zero]

theorem supp : Supp := fun x n β π Δ ρ ξ q u i g c h => by
  have S := supp_prod q i g
  have mem : ∀ t, (∃ a, t ∈ pts (Δ a)) ↔ ∃ j, t = BaseChangeAndInduction.ch (ξ j) := fun t => by
    have : t ∈ LocalHarmonicAnalysis.LinkedSegments.supp (cl ρ) ↔ ∃ a, t ∈ pts (Δ a) := by
      rw [S, Multiset.mem_sum]; simp
    rw [← this, h]; simp [eq_comm]
  refine ⟨fun a => ?_, fun k a b e => ?_⟩
  · obtain ⟨j, hj⟩ := (mem _).1 ⟨a, List.mem_ofFn.2 ⟨0, rfl⟩⟩
    refine ⟨BaseChangeAndInduction.nu x ((Δ a).k / 2) * ξ j, ((BaseChangeAndInduction.nu_cont _).mul (c j)).congr fun _ => rfl, ?_⟩
    have z0 : (((Δ a).k : ℂ) / 2 + ((((0 : Fin ((Δ a).k + 1)) : ℕ) : ℂ) - ((Δ a).k : ℂ) / 2)) = 0 := by simp
    rw [← BaseChangeAndInduction.twist_charClass, ← hj, ← BaseChangeAndInduction.tw_nu, AutomorphicTensorProduct.tw_nu_nu, z0, AutomorphicTensorProduct.tw_nu_zero]
  · obtain ⟨a', ha⟩ := (mem _).2 ⟨a, rfl⟩
    obtain ⟨b', hb⟩ := (mem _).2 ⟨b, rfl⟩
    have ea := pt0 (k a') ha
    have eb := pt0 (k b') hb
    refine u b' a' (LocalHarmonicAnalysis.LinkedSegments.linked_of (m := 1) le_rfl (by simp [k]) (by simp [k]) ?_)
    simp only [k, Nat.cast_zero, zero_div, LocalHarmonicAnalysis.ClassTwistDual.twistClass_zero]
    have z0 : ((((-((1 : ℕ) : ℝ)) : ℝ) : ℂ) + 1) = 0 := by simp
    rw [← ea, ← eb, e, mul_comm (ξ b), ← BaseChangeAndInduction.twist_charClass, show ∀ a s, LocalHarmonicAnalysis.ClassTwistDual.twistClass a s = LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass a s from fun _ _ => rfl, ← AutomorphicTensorProduct.tw_re, AutomorphicTensorProduct.tw_nu_nu, z0, AutomorphicTensorProduct.tw_nu_zero]
end TameTaylorWilesSystems.PrincipalSeriesSupport
end
end
section
open scoped Matrix Classical NumberField
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Pt)
open TameTaylorWilesSystems.PrincipalSeriesSupport (chI)
open TameTaylorWilesSystems.ParahoricMackey (HasIsotypicVector)

namespace TameTaylorWilesSystems.SegmentTwistSupport
variable {x : Pt}

theorem isotypic_congr_character {H : Type} [Group H] {ρ : Rp H} {J : Subgroup H} {Ψ Ψ' : H → ℂ} (h : HasIsotypicVector ρ J Ψ)
    (e : ∀ g ∈ J, Ψ g = Ψ' g) : HasIsotypicVector ρ J Ψ' :=
  let ⟨y, y0, hy⟩ := h
  ⟨y, y0, fun k hk => by rw [hy k hk, e k hk]⟩

theorem isotypic_of_subgroup_eq {H : Type} [Group H] {ρ : Rp H} {J J' : Subgroup H} {Ψ : H → ℂ} (h : HasIsotypicVector ρ J Ψ) (e : J = J') :
    HasIsotypicVector ρ J' Ψ := e ▸ h

theorem tame_one : IsTameChar x.v (fun _ : x.K => (1 : ℂ)) := ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩
end TameTaylorWilesSystems.SegmentTwistSupport

namespace TameTaylorWilesSystems.T
open SegmentTwistSupport ParahoricBlockCharacter in
theorem psi : T.Psi := by
  intro x a ρ ψ b hb χ ξ G g w _ hT hdist hIso hξc hsupp
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · intro i; exact i.elim0
  set χ' : ℕ → x.K → ℂ := fun j => if h : j < a then χ ⟨j, h⟩ else fun _ => 1 with hχ'
  have hT' : ∀ j, IsTameChar x.v (χ' j) := fun j => by
    by_cases h : j < a
    · simp only [hχ', dif_pos h]; exact hT _
    · simp only [hχ', dif_neg h]; exact tame_one
  have hχb : ∀ i, χ' (b i) = χ ⟨b i, hb i⟩ := fun i => by simp only [hχ', dif_pos (hb i)]
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hIso
  have hFx : HasIsotypicVector ρ (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun i => -(b i : ℤ)) (chI b χ') := by
    refine ⟨y, y0, fun u hu => ?_⟩
    rw [← par_eq] at hu
    have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hy u) hu
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    rw [this, blockCharacter_eq_levelCharacter b hb χ (fun j => (hT j).1)]
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.zelevinsky_classification.2.2.2 x a ρ ψ ha g G w
  obtain ⟨s, hs⟩ := ParahoricMackey.mackey_isotypic_levi (z := 0) (ParahoricMackey.isotypic_of_iso (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i) hFx)
  obtain ⟨hσ, hfin⟩ := PrincipalSeriesSupport.supp x a β π Δ ρ ξ q u i g hξc hsupp
  refine hfin fun k => ?_
  have F1 : HasIsotypicVector (π k) (AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v fun a : β.B k => -(b (s a.1) : ℤ)) (chI (fun a : β.B k => b (s a.1)) χ') :=
    isotypic_congr_character (hs k) fun h _ => PrincipalSeriesSupport.permLevi x a β s k h b χ' fun j => (hT' j).1
  set e : Fin (Fintype.card (β.B k)) ≃ β.B k := (Fintype.equivFin (β.B k)).symm
  have F2 := isotypic_congr_character (fx_reindex e F1) fun h _ => levelCharacter_reindex e _ χ' h
  obtain ⟨η, hηc, hη⟩ := hσ k
  have L := PrincipalSeriesSupport.segLev x _ _ _ _ _ η _ χ' (q k) hηc hη hT' F2
  have hlev : ∀ t t', b (s (e t).1) = b (s (e t').1) := fun t t' => by
    by_contra hne
    obtain ⟨z, hz, hne'⟩ := hdist _ _ hne
    have z0 : z ≠ 0 := fun h => by rw [h, map_zero] at hz; exact zero_ne_one hz
    have h1 := L t (Units.mk0 z z0) hz
    have h2 := L t' (Units.mk0 z z0) hz
    simp only [Units.val_mk0, hχb] at h1 h2
    exact hne' (h1.symm.trans h2)
  have hne : Nonempty (Fin (Fintype.card (β.B k))) := by
    obtain ⟨a0, ha0⟩ := β.surj k
    exact ⟨e.symm ⟨a0, ha0⟩⟩
  set t0 := hne.some
  have hconst : ((fun a : β.B k => b (s a.1)) ∘ e) = fun _ => b (s (e t0).1) := funext fun t => hlev t t0
  rw [hconst] at F2
  have hJ : AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ x.v ((fun a : β.B k => -((b (s a.1) : ℕ) : ℤ)) ∘ e) = SymplecticTransfer.IntegralGLSubgroup x.v _ := by
    rw [show ((fun a : β.B k => -((b (s a.1) : ℕ) : ℤ)) ∘ e) = fun _ => -((b (s (e t0).1) : ℕ) : ℤ) from
      funext fun t => by simp only [Function.comp_apply, hlev t t0]]
    exact PJ_const_eq_integralGL _
  have F3 : HasIsotypicVector (AutomorphicRepresentationsGL.reindexToFin (π k)) (SymplecticTransfer.IntegralGLSubgroup x.v _) (fun h => (η (Matrix.GeneralLinearGroup.det h) : ℂ)) := by
    refine isotypic_congr_character (isotypic_of_subgroup_eq F2 hJ) fun h hh => ?_
    rw [levelCharacter_const _ χ' (hT' _).1]
    have hn := SymplecticTransfer.norm_det_integralGLSubgroup hh
    have hv : Valued.v ((Matrix.GeneralLinearGroup.det h : x.Kˣ) : x.K) = 1 := by
      rw [Matrix.GeneralLinearGroup.val_det_apply]
      exact le_antisymm ((nle _).1 hn.le) (not_lt.1 fun h' => by rw [← nlt] at h'; linarith)
    have := L t0 (Matrix.GeneralLinearGroup.det h) hv
    rw [Matrix.GeneralLinearGroup.val_det_apply] at this
    exact this.symm
  exact PrincipalSeriesSupport.segTw x _ _ _ _ _ η (q k) hηc hη F3
end TameTaylorWilesSystems.T
end
