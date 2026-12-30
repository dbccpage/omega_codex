import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.PadicHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.CharacterLift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.SurfaceSystemTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.IndependentCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.ProfiniteGroups

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

def co_toHom {G : Type} [Group G] (l : G → ZMod p) (hl : ∀ y z, l (y * z) = l y + l z) :
    G →* Multiplicative (ZMod p) where
  toFun y := Multiplicative.ofAdd (l y)
  map_one' := by
    have := hl 1 1
    rw [mul_one] at this
    have h0 : l 1 = 0 := by linear_combination -this
    simp [h0]
  map_mul' y z := by simp only [hl, ofAdd_add]

theorem subgroupFamily_ker_normal {n : ℕ} {N : Subgroup F → Subgroup F} (hH : co_H p n N) (χ : F →* Multiplicative (ZMod p))
    (hW : IsOpen (χ.ker : Set F)) : (N χ.ker).Normal :=
  ⟨fun y hy t => (hH.1 _ hW).2.2.1 t (fun z => co_conj_ker p χ t z) y hy⟩

theorem co_top_open : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ

theorem co_case1 (hTI : AuxiliaryStatement₂ p) (hNrm : Nrm_Cut p) (hp2 : p ≠ 2) {n : ℕ} {N : Subgroup F → Subgroup F}
    (hH : co_H p n N) (hn : 1 ≤ n) (hP : ProP p F) (χ : F →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ)
    {y0 : F} (hy0N : y0 ∈ N ⊤) (hy0 : χ y0 ≠ 1) {x : F} (hx : χ x ≠ 1)
    (hcase : ∀ y, χ y ≠ 1 → y ^ p ∉ N χ.ker) : False := by
  classical
  obtain ⟨hI, hWo⟩ := co_idx_ker p χ hχ hy0
  have hidx : (χ.ker).index = p := by rw [AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.index_eq_mul_of_idxP p ⊤ _ hI, Subgroup.index_top, mul_one]
  obtain ⟨hNcl, hNW, -, hSW⟩ := hH.1 _ hWo
  haveI : (N χ.ker).Normal := subgroupFamily_ker_normal p hH χ hWo
  haveI : IsClosed ((N χ.ker : Subgroup F) : Set F) := hNcl
  haveI : TotallyDisconnectedSpace (F ⧸ N χ.ker) := AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup.totallyDisconnected_quotient_of_isClosed (N χ.ker) hNcl
  have hS1 : IsProPSurfaceQuotient p ⊤ (N ⊤) (1 + n) := by
    have := (hH.1 ⊤ co_top_open).2.2.2; rwa [Subgroup.index_top, one_mul] at this
  have hp2le : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ 1 + (χ.ker).index * n := by rw [hidx]; nlinarith
  let χb := QuotientGroup.lift (N χ.ker) χ hNW
  have hχb : IsLocallyConstant χb := co_lift_lc (N χ.ker) χ hχ hNW
  have hxU : χb (x : F ⧸ N χ.ker) ≠ 1 := hx
  obtain ⟨hIU, -⟩ := co_idx_ker p χb hχb hxU
  let ψ : χ.ker →* χb.ker := ((QuotientGroup.mk' (N χ.ker)).comp (χ.ker).subtype).codRestrict χb.ker
    (fun w => w.2)
  have hψ : Quo χ.ker (N χ.ker) ψ := by
    refine ⟨(QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _, ?_, ?_⟩
    · intro u
      obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (u : F ⧸ N χ.ker)
      have hfW : f ∈ χ.ker := by
        have := u.2
        rw [← hf] at this
        exact this
      exact ⟨⟨f, hfW⟩, Subtype.ext hf⟩
    · intro w
      rw [Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff _
  have hSW2 := hSW
  obtain ⟨Γ, _, _, _, _, _, _, π, a, b, hQ, hSr⟩ := hSW
  obtain ⟨a', b', hSU⟩ := co_surf_tr p hWo hQ hSr hψ h2
  have hpow : ∀ y : F ⧸ N χ.ker, y ∉ χb.ker → y ^ p ≠ 1 := by
    intro y hy hyp
    induction y using QuotientGroup.induction_on with
    | H y =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hyp
      exact hcase y hy hyp
  have hTL := hTI hp2 (F ⧸ N χ.ker) χb.ker _ a' b' (x : F ⧸ N χ.ker) (co_quot_prop p hP _) hIU hSU hxU hpow
  obtain ⟨c, f, hc, hcf⟩ := co_three p hS1 (by omega)
  have hcadd : ∀ i y z, c i (y * z) = c i y + c i z := fun i y z => (hc i).1.2 y trivial z trivial
  have hNT : N χ.ker ≤ N ⊤ := (hH.2 _ ⊤ hWo co_top_open le_top).1
  have hker : ∀ i, N χ.ker ≤ (co_toHom p (c i) (hcadd i)).ker := fun i y hy => by
    show Multiplicative.ofAdd (c i y) = 1
    rw [(hc i).2 y (hNT hy)]; rfl
  have hClc : ∀ i, IsLocallyConstant (co_toHom p (c i) (hcadd i)) := fun i =>
    ((hc i).1.1.comp_continuous (continuous_id.subtype_mk (fun _ => trivial))).comp Multiplicative.ofAdd
  let cb : Fin 3 → F ⧸ N χ.ker → ZMod p := fun i q =>
    Multiplicative.toAdd (QuotientGroup.lift (N χ.ker) (co_toHom p (c i) (hcadd i)) (hker i) q)
  have hcb : ∀ i, IsLocallyConstantCharacter₂ p χb.ker (cb i) ∧ ∀ y ∈ χb.ker, cb i ((x : F ⧸ N χ.ker) * y * (x : F ⧸ N χ.ker)⁻¹) = cb i y := by
    intro i
    refine ⟨⟨((co_lift_lc _ _ (hClc i) (hker i)).comp_continuous continuous_subtype_val).comp _,
      fun y _ z _ => by simp only [cb, map_mul]; rfl⟩, fun y _ => ?_⟩
    simp only [cb, map_mul, map_inv]
    rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨cc, μ, hcc, hμ, hsum⟩ := hTL cb hcb
  have hμ1 : μ 1 = 0 := by
    have := hμ.2 1 (χb.ker).one_mem 1 (χb.ker).one_mem
    rw [mul_one] at this; linear_combination -this
  let μ' : F → ZMod p := fun y => μ (y : F ⧸ N χ.ker)
  have hμ' : IsLocallyConstantCharacter₂ p χ.ker μ' := by
    refine ⟨hμ.1.comp_continuous hψ.1, fun y hy z hz => ?_⟩
    show μ ((y * z : F) : F ⧸ N χ.ker) = _
    rw [QuotientGroup.mk_mul]
    exact hμ.2 _ (ψ ⟨y, hy⟩).2 _ (ψ ⟨z, hz⟩).2
  obtain ⟨M, hM, hMe⟩ := co_lift p hWo hSW2 h2 μ' hμ'
    (fun y _ hy => by
      show μ (y : F ⧸ N χ.ker) = 0
      rw [(QuotientGroup.eq_one_iff y).2 hy, hμ1])
  have hNV : ¬ N ⊤ ≤ χ.ker := fun h => hy0 (h hy0N)
  have hm : 1 ≤ (⊤ : Subgroup F).index * n := by rw [Subgroup.index_top, one_mul]; exact hn
  obtain ⟨hnorm, -⟩ := co_nrm p hNrm hp2 hH hP co_top_open hWo hI hm hNV trivial hx
  have hvan : ∀ y ∈ χ.ker, ∑ i, cc i * c i y = 0 := by
    intro y hy
    have h0 := (co_dvd_iff p _).1 (hnorm M hM y hy)
    rw [map_sum] at h0
    have e := hsum (y : F ⧸ N χ.ker) (ψ ⟨y, hy⟩).2
    have e1 : ∀ i, cb i (y : F ⧸ N χ.ker) = c i y := fun i => rfl
    simp only [e1] at e
    rw [e, ← h0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMe _ ((co_conj_ker p χ _ _).2 hy)]
    show _ = μ ((x ^ j * y * (x ^ j)⁻¹ : F) : F ⧸ N χ.ker)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow]
  have hL : ∀ y z, (∑ i, cc i * c i (y * z)) = (∑ i, cc i * c i y) + ∑ i, cc i * c i z := by
    intro y z
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hcadd, mul_add]
  have hall := co_van p χ (fun y => ∑ i, cc i * c i y) hL (fun y hy => hvan y hy) hy0
    (by simp [(hc _).2 y0 hy0N])
  apply hcc
  funext j
  have := hall (f j)
  simp only [hcf] at this
  simpa using this

end

end
end AbsoluteGrothendieck.UniformWeights.Core
