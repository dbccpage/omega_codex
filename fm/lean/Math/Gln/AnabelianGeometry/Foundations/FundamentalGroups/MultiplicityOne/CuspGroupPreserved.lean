import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Sections.ConjugateStabilisers

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace CuspClassPreservation
open B FrattiniFrame MultiplicityOne₂ TowerPeriodicPlaces FrobeniusPowerConjugation

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem map_conj {F F' : Type} [Group F] [Group F'] (b : F ≃* F') (f : F) (K : Subgroup F) :
    (MulAut.conj f • K).map b.toMonoidHom = MulAut.conj (b f) • K.map b.toMonoidHom := by
  ext y
  rw [Subgroup.mem_map_equiv, mem_conj, mem_conj, Subgroup.mem_map_equiv]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]

theorem cuspKeep (hb : twBase k L A l) {Q : ℕ} (hQ : 0 < Q) {ph : twT k L A l S ≃+* twT k L A l S}
    (hph : twFrob Q ph) {y : HPlace k L} (hy : CurveTraceFormula.phFix ph y) (W : towerPlace k L A l S)
    (hW : CurveTraceFormula.lies W y) {E G : Type} [Group E] [Group G] (π : E →* G) (Z : Subgroup π.ker)
    (al : towerGaloisGroup₂ k L A l S ≃* π.ker) (f0 : π.ker)
    (hZ : (twStab W).map al.toMonoidHom = MulAut.conj f0 • Z) (e : E)
    (hc : ∀ σ σ', twIsConj ph σ σ' → ((al σ' : π.ker) : E) = e * (al σ : E) * e⁻¹) :
    ∃ f : π.ker, ∀ x, x ∈ Z ↔ f⁻¹ * MulAut.conjNormal e x * f ∈ Z := by
  classical
  obtain ⟨α, -, -, hs⟩ := twistedFrobeniusConjBicontinuous_holds k L A l S Q ph hph
  have hne : W.1.comap ph.symm.toRingHom ≠ ⊤ := by
    intro h; apply W.2.1; rw [eq_top_iff]; intro a _
    have : ph a ∈ W.1.comap ph.symm.toRingHom := by rw [h]; trivial
    rw [ValuationSubring.mem_comap] at this; simpa using this
  have hcst : ∀ c : k, algebraMap L _ (algebraMap k L c) ∈ W.1.comap ph.symm.toRingHom := by
    intro c
    have := hb.1
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    rw [ValuationSubring.mem_comap]
    have : ph (algebraMap L _ (algebraMap k L c')) = algebraMap L _ (algebraMap k L c) := by
      rw [hph.2.2.2.1, ← map_pow, ← map_pow, hc']
    show ph.symm _ ∈ W.1
    rw [← this, RingEquiv.symm_apply_apply]; exact W.2.2 c'
  let W' : towerPlace k L A l S := ⟨W.1.comap ph.symm.toRingHom, hne, hcst⟩
  have hW' : ∀ z, z ∈ W'.1 ↔ ph.symm z ∈ W.1 := fun z => ValuationSubring.mem_comap
  have hlies : W.1.comap (algebraMap L _) = W'.1.comap (algebraMap L _) := by
    ext a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hW']
    obtain ⟨b, hb'⟩ := hph.2.2.1 a
    rw [hb']
    have h1 : algebraMap L (twT k L A l S) a ∈ W.1 ↔ a ∈ y.1 := by
      rw [← hW, ValuationSubring.mem_comap]
    have h2 : algebraMap L (twT k L A l S) b ∈ W.1 ↔ b ∈ y.1 := by
      rw [← hW, ValuationSubring.mem_comap]
    rw [h1, h2]
    have : ph (algebraMap L _ b) = algebraMap L _ a := by rw [← hb', RingEquiv.apply_symm_apply]
    exact (hy b a this).symm
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hb W W' hlies
  have hstab' : twStab W' = MulAut.conj g • twStab W := ConjugateStabilizersMarking.stab_conj W W' g hg
  have hmem : ∀ (V : towerPlace k L A l S) σ, σ ∈ twStab V ↔ ∀ a, σ a ∈ V.1 ↔ a ∈ V.1 :=
    fun V σ => Iff.rfl
  have h1 : ∀ σ, σ ∈ twStab W ↔ α σ ∈ twStab W' := by
    intro σ
    have hsa : ∀ a, (α σ) a = ph (σ (ph.symm a)) := hs σ
    rw [hmem, hmem]
    constructor
    · intro h a; rw [hW', hsa, RingEquiv.symm_apply_apply, hW']; exact h (ph.symm a)
    · intro h a
      have := h (ph a)
      rwa [hW', hsa, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, hW',
        RingEquiv.symm_apply_apply] at this
  have key : ∀ σ, σ ∈ twStab W ↔ g⁻¹ * α σ * g ∈ twStab W := by
    intro σ; rw [h1, hstab', mem_conj]
  have hce : ∀ σ, al (α σ) = MulAut.conjNormal e (al σ) := fun σ =>
    Subtype.ext (by rw [hc σ (α σ) (hs σ), MulAut.conjNormal_apply])
  have hmZ : ∀ z, z ∈ (twStab W).map al.toMonoidHom ↔ f0⁻¹ * z * f0 ∈ Z := fun z => by
    rw [hZ, mem_conj]
  have e2 : ∀ τ, τ ∈ twStab W ↔ f0⁻¹ * al τ * f0 ∈ Z := fun τ => by
    rw [← hmZ, Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  refine ⟨(MulAut.conjNormal e f0)⁻¹ * al g * f0, fun x => ?_⟩
  have e1 : x ∈ Z ↔ f0 * x * f0⁻¹ ∈ (twStab W).map al.toMonoidHom := by
    rw [hmZ, show f0⁻¹ * (f0 * x * f0⁻¹) * f0 = x by group]
  rw [e1, Subgroup.mem_map_equiv, key, e2, map_mul, map_mul, map_inv, hce,
    MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv]
  rw [show f0⁻¹ * ((al g)⁻¹ * (MulAut.conjNormal e f0 * MulAut.conjNormal e x *
      (MulAut.conjNormal e f0)⁻¹) * al g) * f0 =
      ((MulAut.conjNormal e f0)⁻¹ * al g * f0)⁻¹ * MulAut.conjNormal e x *
      ((MulAut.conjNormal e f0)⁻¹ * al g * f0) by group]

end CuspClassPreservation
end G
end PadicSections
