import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Gluing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R
open Bundle

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {M : Type} [AddCommGroup M]

namespace Setting.Layer

instance finiteIndex_sub_r3 (L : D.Layer) : L.sub.FiniteIndex :=
  @Subgroup.finiteIndex_of_finite_quotient _ _ _ (inferInstanceAs (Finite L.Gal))

variable (L : D.Layer) (Q : Finset D.Probe)

def coordOf : L.Places Q ⊕ L.Places Q → (D.Probe ⊕ D.Probe) × D.GK :=
  Sum.elim (fun a => (.inl a.1.1, L.lift a.2)) fun a => (.inr a.1.1, L.lift a.2)

def toFin (v : D.Probe ⊕ D.Probe → D.GK → M) (k : L.Places Q ⊕ L.Places Q) : M :=
  v (L.coordOf Q k).1 (L.coordOf Q k).2

def ofFin (v : L.Places Q ⊕ L.Places Q → M) : D.Probe ⊕ D.Probe → D.GK → M :=
  Sum.elim (fun q g => if h : q ∈ Q then v (.inl (⟨q, h⟩, L.toGal g)) else 0)
    fun q g => if h : q ∈ Q then v (.inr (⟨q, h⟩, L.toGal g)) else 0

variable {L Q} {v : D.Probe ⊕ D.Probe → D.GK → M}

@[simp] theorem toFin_inl (a) : L.toFin Q v (.inl a) = v (.inl a.1.1) (L.lift a.2) := rfl
@[simp] theorem toFin_inr (a) : L.toFin Q v (.inr a) = v (.inr a.1.1) (L.lift a.2) := rfl

theorem isFn_ofFin (v : L.Places Q ⊕ L.Places Q → M) : IsFn L.sub (Q.disjSum Q) (L.ofFin Q v) := by
  constructor
  · rintro (q | q) h g <;> exact dif_neg (by simpa using h)
  · rintro (q | q) g n hn <;> simp [ofFin, (L.toGal_eq_one).2 hn]

@[simp] theorem toFin_ofFin (v : L.Places Q ⊕ L.Places Q → M) : L.toFin Q (L.ofFin Q v) = v := by
  ext (a | a) <;> simp [ofFin]

theorem _root_.ArtinSoluble.R.Bundle.IsFn.congr_gal {I : Type} {A : Finset I} {v : I → D.GK → M} (h : IsFn L.sub A v)
    (i) {g g'} (e : L.toGal g = L.toGal g') : v i g = v i g' := by
  rw [← h.out, ← h.out i g']; exact congrArg (fun x : D.GK ⧸ L.sub => v i x.out) e

theorem ofFin_toFin (h : IsFn L.sub (Q.disjSum Q) v) : L.ofFin Q (L.toFin Q v) = v := by
  funext i g
  by_cases hi : i ∈ Q.disjSum Q
  · rcases i with q | q <;> exact (dif_pos (by simpa using hi)).trans (h.congr_gal _ (L.toGal_lift _))
  · rw [h.supp i hi, (isFn_ofFin _).supp i hi]

theorem eq_zero_of_toFin (h : IsFn L.sub (Q.disjSum Q) v) (e : L.toFin Q v = 0) : v = 0 := by
  rw [← ofFin_toFin h, e]; exact ofFin_toFin .zero

end Setting.Layer

open Setting Layer

structure SafeModules (D : Setting p) (O₀ : Type) [CommRing O₀] where
  mod : (L : D.Layer) → (Q : Finset D.Probe) → Submodule O₀ (L.Places Q ⊕ L.Places Q → O₀)
  stable : ∀ {L : D.Layer} {Q}, L.Safe → L.Splits Q → ∀ g : L.Gal, ∀ v ∈ mod L Q,
    v ∘ Sum.map (fun a => (a.1, g * a.2)) (fun a => (a.1, g * a.2)) ∈ mod L Q
  pull : ∀ {L B : D.Layer} {Q} (h : L ≤ B), L.Safe → L.Splits Q → ∀ v ∈ mod B Q,
    v ∘ Sum.map (fun a => (a.1, res h a.2)) (fun a => (a.1, res h a.2)) ∈ mod L Q

namespace SafeModules

variable {O₀ : Type} [CommRing O₀] (S : SafeModules D O₀) {L B : D.Layer} {Q : Finset D.Probe}

def family : Bundle.Family O₀ D.Probe (Layer.sub (D := D)) where
  mod L Q :=
    { carrier := {v | IsFn L.sub (Q.disjSum Q) v ∧ L.toFin Q v ∈ S.mod L Q ∧ (¬ (L.Safe ∧ L.Splits Q) → v = 0)}
      zero_mem' := ⟨.zero, (S.mod L Q).zero_mem, fun _ => rfl⟩
      add_mem' := fun a b => ⟨a.1.add b.1, (S.mod L Q).add_mem a.2.1 b.2.1, fun h => by simp [a.2.2 h, b.2.2 h]⟩
      smul_mem' := fun r _ a => ⟨a.1.smul r, (S.mod L Q).smul_mem r a.2.1, fun h => by simp [a.2.2 h]⟩ }
  isFn _ h := h.1
  act_mem {L Q} g v hv := by
    by_cases h : L.Safe ∧ L.Splits Q
    · refine ⟨hv.1.act g, ?_, fun x => (x h).elim⟩
      convert S.stable h.1 h.2 (L.toGal g⁻¹) _ hv.2.1
      ext (a | a) <;> exact hv.1.congr_gal _ (by simp [coordOf])
    · obtain rfl := hv.2.2 h
      exact hv

theorem mem_family (h : L.Safe) (hQ : L.Splits Q) {v} :
    v ∈ S.family.mod L Q ↔ IsFn L.sub (Q.disjSum Q) v ∧ L.toFin Q v ∈ S.mod L Q :=
  ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, fun n => (n ⟨h, hQ⟩).elim⟩⟩

theorem family_eq_bot (h : ¬ (L.Safe ∧ L.Splits Q)) : S.family.mod L Q = ⊥ :=
  eq_bot_iff.2 fun _ x => x.2.2 h

theorem family_mono (hle : L ≤ B) (h : L.Safe) (hQ : L.Splits Q) : S.family.mod B Q ≤ S.family.mod L Q := by
  refine fun v hv => (S.mem_family h hQ).2 ⟨hv.1.mono (fun _ x => hle x) le_rfl, ?_⟩
  convert S.pull hle h hQ _ hv.2.1
  ext (a | a) <;> exact hv.1.congr_gal _ ((congrArg (res hle) (L.toGal_lift a.2)).trans (B.toGal_lift _).symm)

theorem push_ofFin_mem {O : Type} [CommRing O] (f : O →+* O₀) (h : L.Safe) (hQ : L.Splits Q) {v}
    (hv : f ∘ v ∈ S.mod L Q) : push f (L.ofFin Q v) ∈ S.family.mod L Q :=
  (S.mem_family h hQ).2 ⟨(isFn_ofFin v).push f.map_zero, by
    change f ∘ L.toFin Q (L.ofFin Q v) ∈ _
    rwa [toFin_ofFin]⟩

end SafeModules

end ArtinSoluble.R
