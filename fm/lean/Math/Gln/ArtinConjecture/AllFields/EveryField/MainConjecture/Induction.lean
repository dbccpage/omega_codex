import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Disc
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Induction.Shrinking
noncomputable section 
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n e : ℕ} {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {P : Rep p n R}
  {𝔞 : Ideal R} {Q S X : K.Lev} {keep : 𝔾 p} {A N N' : Set (Place p)}

theorem IsTuple.eventually_virt_mem_induced (h : IsTuple Q P) (op : maximalIdeal R ^ e ≤ 𝔞) (ne : 𝔞 ≠ ⊤) (thin : Thin P 𝔞 K) (hS : ∀ w ∈ S, w.IsFixed)
    {U : OpenSubgroup S.LevelClassGroup} (hU : IsKer X.set Q.set U) :
    ∀ᶠ i in atTop, virtualCharacter U ∈ induced K X.set fun F _ => Reached P 𝔞 F ∧ Cyclic P 𝔞 i F := by
  obtain ⟨G, _, _, r, pg, lc, di⟩ := InducedClasses.exists_image h op
  obtain ⟨i₀, h₀⟩ := pg.exists_card_eq
  obtain ⟨k, hk⟩ := (IsFiniteZpModule.isPGroup (p := p) U).exists_card_eq
  have c := (zmodCyclicMulEquiv hU.cyclic).symm
  rw [hk] at c
  filter_upwards [eventually_ge_atTop i₀] with i hi
  let ξ (g) := (c (QuotientGroup.mk (S.toCl g))).toAdd
  rw [show virtualCharacter U = -fun g => if ξ g = 0 then 0 else (p : ℤ) ^ k by
    ext g; by_cases m : S.toCl g ∈ U <;> simp [virtualCharacter, ξ, m, Subgroup.index, hk]]
  refine neg_mem (InducedClasses.indicator_pow_mem_induced h.field hS (N := Q.set) (ξ := ξ) (fun F l sp T β b unr => ?_) (S.mem_homs_iff.2 ⟨c.toMonoidHom.comp (QuotientGroup.mk' _), fun _ => rfl⟩)
    (c.surjective.comp (QuotientGroup.mk_surjective.comp (toCl_surjective _ _))) (by simpa [ξ] using hU.tame.triv) (by simpa [ξ] using hU.tame.unr))
  have hX := X.isLevel.2
  obtain ⟨t, thin⟩ := h.split thin l fun w hw => sp w (hX hw)
  refine b.solvable_of_purges hX (t.purges_clean (keep := 1) op thin ⟨_, E.v_mem, one_mem _⟩ ((di 1).1 r.map_one)) unr fun F₁ l₁ ⟨A, c⟩ => ?_
  have le := l₁.le.trans l.le
  refine (b.res l₁).shrink hX c (h₀ ▸ pow_dvd_pow p hi) (r := r.comp (Fld.res le).toMonoidHom) (lc.comp_continuous (Fld.res le).continuous)
    (fun _ => di _) (fun F₂ l₂ c => ?_) .univ fun _ _ => trivial
  replace b := (b.res l₁).res l₂
  exact b.solvable_of_purges hX (InducedClasses.purges_keep ((h.clean (l₂.le.trans le) c.1).purges_reached op ne c.1 1 b.fix) c.2) (fun w hw _ => InducedClasses.homs_unr b.mem hw)
    fun _ l h => (b.res l).done h

end ArtinAllFields.EF.MC
