import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CompactSupportSections
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.HigmanCriterion
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Bounded
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFields.Cx.Bd Topology

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R F : Type} [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup F] [Module R F]

theorem grpFree_of (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (lS : IsLev p S) (fin : B.V.Finite) {Z : Set (Pl K)}
    (hZ : Z ⊆ wild p K) {𝒮 : Submodule R (GA K n → F)}
    (hcpt : ∀ f ∈ 𝒮, ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ b ∈ fineSub X 𝔫 S fin, a * b ∈ C)
    (hcut : ∀ D : Set (GA K n), IsClopen D → Sat (fineSub X 𝔫 S fin) D → ∀ f ∈ 𝒮, D.indicator f ∈ 𝒮) : GrpFree p Z 𝒮 := by
  classical
  intro Δ hfin hpg hinj ρ hρ
  have : Fintype Δ := Fintype.ofFinite Δ
  have hρ' (x : Δ) (f : 𝒮) (b : GA K n) : (ρ x f).1 b = f.1 ((x : GA K n)⁻¹ * b) := by
    simpa using hρ x f ((x : GA K n)⁻¹ * b)
  have fr : ∀ g ∈ Δ, ∀ a : GA K n, a⁻¹ * g * a ∈ (fineSub X 𝔫 S fin).topologicalClosure → g = 1 := fun g hg a h => by
    obtain ⟨k, hk⟩ := hpg ⟨g, hg⟩
    have hk' : g ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    exact hinj g hg (part_eq_one_of_closure X 𝔫 fin (fun v hv => ⟨lS.wild (hZ hv), hZ hv⟩) hk' h)
  have sat {D : Set (GA K n)} (h : Sat (fineSub X 𝔫 S fin).topologicalClosure D) : Sat (fineSub X 𝔫 S fin) D :=
    fun a b hb => h a b (Subgroup.le_topologicalClosure _ hb)
  let cutHom (D : Set (GA K n)) (cD : IsClopen D) (sD : Sat (fineSub X 𝔫 S fin).topologicalClosure D) :
      𝒮 →+ 𝒮 :=
    { toFun := fun f => ⟨D.indicator f.1, hcut D cD (sat sD) f.1 f.2⟩
      map_zero' := Subtype.ext (funext fun a => by simp)
      map_add' := fun f g => Subtype.ext (funext fun a => by simp [Set.indicator_apply]; split_ifs <;> simp) }
  have cutHom_apply (D cD sD f a) : (cutHom D cD sD f).1 a = D.indicator f.1 a := rfl
  apply vanishes_of_local ρ
  intro s
  choose C hC hCf using fun f : 𝒮 => hcpt f.1 f.2
  have hC' : IsCompact (⋃ f ∈ s, C f) := s.isCompact_biUnion fun f _ => hC f
  choose U cU sU aU dU using fun a => exists_sep (B := (fineSub X 𝔫 S fin).topologicalClosure) (Δ := Δ) BorelIwasawa.tower
    (Subgroup.isClosed_topologicalClosure _) fr a
  obtain ⟨t, ht⟩ := hC'.elim_finite_subcover (fun c : ↥(⋃ f ∈ s, C f) => U c) (fun c => (cU c).isOpen)
    fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, aU c⟩
  let V : Fin t.card → Set (GA K n) := fun k => U (t.equivFin.symm k)
  obtain ⟨D, O, cD, sD, cO, sO, VO, iO, hDO⟩ := exists_fund V (fun k => cU _) (fun k => sU _) (fun k => dU _)
  have UO (i) (hi : i ∈ t) : U i ⊆ O := by
    have := VO (t.equivFin ⟨i, hi⟩)
    simpa [V] using this
  refine ⟨cutHom O cO sO, cutHom D cD sD, fun g f => ?_, fun f => ?_, fun f _ => ?_⟩
  · apply Subtype.ext; funext b
    rw [hρ' g (cutHom O cO sO f), cutHom_apply O cO sO, cutHom_apply O cO sO]
    simp only [Set.indicator_apply, iO _ (inv_mem g.2) b, hρ']
  · apply Subtype.ext; funext a
    rw [Submodule.coe_sum, Finset.sum_apply, cutHom_apply O cO sO]
    have term (g : Δ) : (ρ g⁻¹ (cutHom D cD sD (ρ g f))).1 a = if (g : GA K n) * a ∈ D then f.1 a else 0 := by
      rw [hρ', cutHom_apply D cD sD, Set.indicator_apply]
      simp only [Subgroup.coe_inv, inv_inv]
      split_ifs
      · rw [hρ', inv_mul_cancel_left]
      · rfl
    simp only [term]
    by_cases ha : a ∈ O
    · obtain ⟨g₀, hg₀, hD, un⟩ := (hDO a).1 ha
      rw [Finset.sum_eq_single ⟨g₀, hg₀⟩ (fun g _ ne => if_neg fun m => ne (Subtype.ext (un g g.2 m))) (by simp),
        if_pos hD, Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha]
      exact Finset.sum_eq_zero fun g _ => if_neg ((hDO a).2 ha g g.2)
  · apply Subtype.ext; funext a
    rw [cutHom_apply O cO sO, Set.indicator_apply_eq_self]
    intro ha
    by_contra hf
    obtain ⟨b, hb, hab⟩ := hCf f a hf
    obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_iUnion₂.2 ⟨f, ‹f ∈ s›, hab⟩))
    exact ha ((sO a b (Subgroup.le_topologicalClosure _ hb)).1 (UO i hi hm))

theorem grpFree (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) {S : Set (Pl K)} (lS : IsLev p S) {Z : Set (Pl K)}
    (hZ : Z ⊆ wild p K) (w : GA K n → Rˣ) : GrpFree p Z (coef S (cong p K n) (piZero X 𝔫 S R F w)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have fin : B.V.Finite := (finite_wild p K).subset 𝔫.wild
  exact grpFree_of X 𝔫 lS fin hZ (fun f hf => cpt X 𝔫 fin hf) fun D cD sD f hf => cut X 𝔫 fin cD sD hf

end ArtinAllFieldsProofs.FineGroupModule
