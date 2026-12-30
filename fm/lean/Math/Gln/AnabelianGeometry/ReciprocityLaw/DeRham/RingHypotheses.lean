import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingDual
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Corollary
open AbelianMotives.ClassicalResults₂

variable {p : ℕ} [Fact p.Prime] {P : DeRhamRing p}

theorem val_dual {L : Type} [Field L] [NumberField L] {n : ℕ} (t : AbelianCuspForms.Rep L p n)
    (σ : GaloisGroup L) : (MainClauses.ArithmeticGeometry.dual t.toMonoidHom σ).val = dual t σ := by
  rw [dual, map_inv]
  rfl

variable (hP : ∀ (L : Type) [Field L] (n : ℕ) (r : GaloisGroup L →* GL (Fin n) (PadicAlgCl p)),
  IsDeRhamEverywhere P (fun σ => (r σ).val) ↔ FontaineMazurTheory.IsDeRham r)
include hP

theorem isDeRham_iff {L : Type} [Field L] [NumberField L] {n : ℕ} (t : AbelianCuspForms.Rep L p n) :
    FontaineMazurTheory.IsDeRham (MainClauses.ArithmeticGeometry.dual t.toMonoidHom) ↔ IsDeRhamEverywhere P (dual t) := by
  rw [← hP, funext (val_dual t)]

variable (every : WeightOneSystems.EveryPlace) (k : CharactersWithLocalConditions.Fld) [NumberField k]
include every

theorem fontaineMazurOver (h : WeightOneSystems.FontaineMazurWeightsZeroOne k) : FontaineMazurOver P k := by
  intro n t irr ram dR wt
  obtain ⟨c⟩ := (every k).1.closure
  have hr := val_dual t
  have hw (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (m) := (Dual.hasWeights_iff hr c e
    (e.comp c.symm.toRingEquiv.toRingHom) (fun y => congrArg e (c.symm_apply_apply y).symm) m).1
  rcases h p c n (MainClauses.ArithmeticGeometry.dual t.toMonoidHom)
    ⟨Dual.continuous hr, Dual.ramified hr ram, (isDeRham_iff hP t).2 dR⟩ (Dual.irreducible hr irr)
    (fun e m hm => wt _ m (hw e m hm)) with h | h | ⟨A, d, t', ht', h⟩
  · obtain ⟨U, hU, h⟩ := Dual.exists_subgroup hr 0 ((h.image Units.val).subset (by
      rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ, rfl⟩, by simp only [pow_zero, one_smul]⟩))
    exact .inl ⟨U, hU, 0, zero_le_one, h⟩
  · obtain ⟨U, hU, h⟩ := Dual.exists_subgroup hr 1 (by simpa only [pow_one] using h)
    exact .inl ⟨U, hU, 1, le_rfl, h⟩
  · exact .inr (Dual.isAbelianRep hr ht' fun σ => by rw [h]; exact val_dual t' σ)

theorem constituentsAreDeRhamOver : ConstituentsAreDeRhamOver P k := by
  intro n d t A ht
  obtain ⟨ex, all, -⟩ := every k
  obtain ⟨c⟩ := ex.closure
  obtain ⟨ι⟩ := ex.complex p
  obtain ⟨A', hA'⟩ := Dual.exists_pair A ι.symm (fun B φ => AbelianCuspForms.Constituent B φ d t) ht
  obtain ⟨π, hπ, -⟩ := (ex.form A').2.2
  obtain ⟨-, dR, wt⟩ := (all A' π hπ).2 p (ι.symm.toRingHom.comp A'.E.subtype) c n d t hA'
  have hc : (MainClauses.ArithmeticGeometry.AbelianModularity.cohomology c t.toMonoidHom).comp c.autCongr.symm.toMonoidHom =
      MainClauses.ArithmeticGeometry.dual t.toMonoidHom :=
    MonoidHom.ext fun σ => congrArg (MainClauses.ArithmeticGeometry.dual t.toMonoidHom) (c.autCongr.apply_symm_apply σ)
  refine ⟨(isDeRham_iff hP t).1 (hc ▸ dR c), fun e => ?_⟩
  let e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl p := e.comp c.toRingEquiv.toRingHom
  have h := (wt ι.symm (fun _ => rfl) (ι.toRingHom.comp (e'.comp (algebraMap k CharactersWithLocalConditions.Qb))) e'
    (fun x => (ι.symm_apply_apply (e' x)).symm) _).2 rfl
  exact ⟨_, (Dual.hasWeights_iff (val_dual t) c e' e (fun _ => rfl) _).1 h, fun a ha =>
    (Multiset.mem_add.1 ha).imp Multiset.eq_of_mem_replicate Multiset.eq_of_mem_replicate⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Corollary
