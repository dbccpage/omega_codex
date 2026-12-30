import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Assembly
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Field
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Units
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.Main
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
variable (H : Imports F Th n) {σ : Spot Th S j} {fam : σ.Family b} {e : σ.Seed} {𝔶 : Ideal σ.Λ}
include H

theorem ConormalRestriction.ratio_law (site : σ.eis.Site 𝔶 e.ψ) {a₀ γ} (ratio : e.IsRatio a₀ γ) :
    σ.eis.IsLaw 𝔶 e.ψ (e.ρ ∘ γ) ∧ ∀ x, e.φ (σ.u j.succ a₀) * x ∈ σ.subsequentParameterIdeal.map e.φ → x ∈ σ.subsequentParameterIdeal.map e.φ := by
  obtain ⟨r, ⟨ι⟩⟩ := Finite.exists_equiv_fin (Set.Ioi j)
  choose a ha using fun i => ContinuationLifting.exists_isT σ (ne_of_gt (ι.symm i).2)
  obtain ⟨G, -, hρ, ht, -, -, rfl, -, hw, -⟩ := e.exists_germ H.one (H.moves.good e) site ratio.isUnit ratio.lead ι.symm a ha
  have := isSheet_noetherian H.one σ.large e.sheet
  have ne := Box.frame_notMem G.frame (V := .range fun i : Fin r => i.succ.succ) (i := Fin.succ 0) fun ⟨i, h⟩ => i.succ_ne_zero (Fin.succ_inj.1 h)
  rw [← Set.range_comp] at ne
  rw [← hρ, ← ht, ← hw]
  exact ⟨G.isLaw, fun x h => ((Box.frame_prime_comp G.frame fun i : Fin r => i.succ.succ).mem_or_mem h).resolve_left ne⟩

theorem ConormalRestriction.triple_law (site : σ.eis.Site 𝔶 e.ψ) {γ} (t : fam.IsTriple e.ψ γ) : σ.eis.IsLaw 𝔶 e.ψ γ := by
  obtain ⟨c, hc⟩ := t.mod_p (e.good H.one)
  obtain ⟨a, ha⟩ := TrivialisationTwist.exists_dL_notMem_of_eis_good (e.good H.one)
  rw [show (p : e.D) = σ.eis.p by rw [σ.p_eq]] at hc
  refine ⟨⟨fun a a' => ?_, a, fun k => site.prime.not_unit (isUnit_of_dvd_unit ((dvd_sub_right k).1 (hc a)) (c.isUnit.mul (not_not.1 ha)))⟩,
    fun k a' 𝔤 _ g a ha => ?_⟩
  · convert ((hc a).mul_right (e.ψ (σ.eis.dL a'))).sub ((hc a').mul_right (e.ψ (σ.eis.dL a))) using 1; ring
  · obtain ⟨s, hs, r, h⟩ := t.sec g ha a'
    exact ⟨s, hs, r, by simp [h]⟩

theorem Spot.Family.ContinuationStepSetting.isoAt {y : Point σ.Λ} {le : F' ≤ F} (s : fam.ContinuationStepSetting ψ e y le) : fam.IsoAt e y.ker := fun a₀ γ γ' ratio t => by
  have site := e.site H.one (.inl s.nodal) s.above
  obtain ⟨law, reg⟩ := ConormalRestriction.ratio_law H site ratio
  obtain ⟨V⟩ := nonempty_stepUnits s.step s.inert
  have h₁ : j.1 + 1 ≤ n + 2 := by omega
  have h₂ : j.1 + 2 ≤ n + 2 := by omega
  obtain ⟨top⟩ := ConormalRestriction.nonempty_top H (ConormalRestriction.restr s.step (Sh.near_low σ.eis_le σ.sp1).seed
    (fun i k h => by rw [Sh.ratios_head _ h₁]; exact (σ.sp1.link (i.castLE h₁) (k.castLE h₁) h (Fin.ne_of_val_ne k.2.ne)).zeta_mem)
    fun i k l => s.links _ ⟨l, _, _, .inl (Sh.ratios_head _ h₁ i k)⟩) fam V
  have hp := (TrivialisationTwist.J_le.1 site.le).1
  rw [σ.p_eq] at hp
  let _ := top.ring
  refine Eis.iso_of_close site law (ConormalRestriction.triple_law H site t) V.norm (fun 𝔤 l g => top.res.free V s.inert (top.res.versalAt hp s.versal) g l) ?_
  rw [σ.p_eq]
  exact top.close H s.above s.nodal s.sing s.order s.versal (ConormalRestriction.restr s.step (Sh.near_head e.sheet.on.near h₂).seed
      (fun i k h => by rw [Sh.ratios_head _ h₂]; exact e.chain _ _ h) fun i k l => s.links _ ⟨l, _, _, .inr (Sh.ratios_head _ h₂ i k)⟩) ratio reg t

variable (fam e) in
theorem Spot.Family.iso {y : Point σ.Λ} (le : e.𝔢 ≤ y.ker)
    (free : σ.NoDeep y.ker) (corank : fam.corank y ≤ 2) (nodal : σ.eis.Nodal y.ker) {a₀ γ γ'} (ratio : e.IsRatio a₀ γ)
    (triple : fam.IsTriple e.ψ γ') : σ.eis.Iso y.ker e.ψ (e.ρ ∘ γ) γ' := by
  have site := e.site H.one (.inl nodal) le
  have := Eis.iso_of_node site nodal (ConormalRestriction.ratio_law H site ratio).1 (ConormalRestriction.triple_law H site triple) 0 1
  rw [pow_zero, mul_one, pow_one] at this
  refine this fun 𝔫 l node => ?_
  have := node.1.1
  obtain ⟨z, _, rfl⟩ : ∃ z : Point σ.Λ, IsAlgClosed z.k ∧ z.ker = 𝔫 :=
    ⟨⟨(algebraMap _ (AlgebraicClosure (Point.ofPrime 𝔫).k)).comp (Point.ofPrime 𝔫).f⟩, AlgebraicClosure.isAlgClosed _,
      (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans (Point.ker_ofPrime 𝔫)⟩
  have hJ : σ.eis.J ≤ z.ker := le_sup_left.trans node.1.2
  refine (fam.isNode e H (fun x hx => not_not.1 fun k => site.not_dvd l hJ k (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 hx))
    (fun v d i lt k => free v d i lt (k.trans (Ideal.comap_mono l))) ((fam.corank_mono (fam.J_le.1 hJ).1 l).trans corank) (nodal.mono l hJ) node).isoAt H
    (fun fam e 𝔤 g le _ _ _ ratio t => ?_) (fun _ _ _ _ _ _ s => s.isoAt H) _ _ _ ratio triple
  have site := e.site H.one (.inr g) le
  exact g.iso site (ConormalRestriction.ratio_law H site ratio).1 (ConormalRestriction.triple_law H site t)

end ArtinAllFields.EisensteinContinuation₃
