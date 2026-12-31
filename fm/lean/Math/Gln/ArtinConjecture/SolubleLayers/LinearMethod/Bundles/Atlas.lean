import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.LiftableForms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Atlas
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function R.Setting R.Bundle R.Setting.Layer

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {O O₀ : Type} [CommRing O] [CommRing O₀] {L B : D.Layer} {Q Q' : Finset D.Probe}

structure HasChart {κ : Type} (f : O →+* O₀) (W : Submodule O₀ (κ → O₀)) (Z : κ → Prop) : Prop where
  inj : ∀ v ∈ W, (∀ k, Z k → v k = 0) → v = 0
  surj : ∀ x : κ → O, ∃ v, f ∘ v ∈ W ∧ ∀ k, Z k → v k = x k

def lattice {κ : Type} (f : O →+* O₀) (W : Submodule O₀ (κ → O₀)) : Submodule O (κ → O) :=
  W.comap (⟨⟨(f ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ : (κ → O) →ₛₗ[f] κ → O₀)

theorem mem_lattice {κ : Type} {f : O →+* O₀} {W} {v : κ → O} : v ∈ lattice f W ↔ f ∘ v ∈ W := .rfl

theorem HasChart.lattice {κ K : Type} [CommRing K] {f : O →+* O₀} {g : O₀ →+* K} (hg : Injective g) {W} {Z : κ → Prop}
    (h : HasChart (g.comp f) W Z) : HasChart f (lattice g W) Z :=
  ⟨fun v hv z => funext fun k => (map_eq_zero_iff g hg).1 (congrFun (h.inj (g ∘ v) hv fun k x => by simp [z k x]) k), h.surj⟩

def amb (Z : B.Places Q ⊕ B.Places Q → Prop) : D.Probe ⊕ D.Probe → D.GK → Prop :=
  Sum.elim (fun q g => ∀ h : q ∈ Q, Z (.inl (⟨q, h⟩, B.toGal g))) fun q g => ∃ h : q ∈ Q, Z (.inr (⟨q, h⟩, B.toGal g))

variable (L Q) in
def fin (Z : D.Probe ⊕ D.Probe → D.GK → Prop) (k : L.Places Q ⊕ L.Places Q) : Prop := Z (L.coordOf Q k).1 (L.coordOf Q k).2

theorem shape_sub_amb (Z : B.Places Q ⊕ B.Places Q → Prop) : Shape B.sub Q (amb Z) where
  inv i g b hb := by
    have : B.toGal b = 1 := (QuotientGroup.eq_one_iff b).2 hb
    cases i <;> simp only [amb, Sum.elim_inl, Sum.elim_inr, map_mul, this, one_mul, imp_self]
  inl _ n _ h := (n h).elim
  inr _ n _ h := n h.1

theorem toGal_lift_of_le (le : L ≤ B) (g) : B.toGal (L.lift g) = res le g := by
  conv_rhs => rw [← toGal_lift L g]
  rfl

theorem fin_amb_iff (le : L ≤ B) (s : Q ⊆ Q') (Z : B.Places Q ⊕ B.Places Q → Prop) (k) :
    fin L Q' (amb Z) k ↔ (∃ k₀, Z (two (under le) k₀) ∧ two (placesInclusion s) k₀ = k) ∨ ∃ z : L.Places Q', z.1.1 ∉ Q ∧ .inl z = k := by
  rcases k with ⟨⟨q, h⟩, g⟩ | ⟨⟨q, h⟩, g⟩ <;> by_cases m : q ∈ Q <;> simp [fin, amb, coordOf, toGal_lift_of_le le, m]

theorem chartAt_of (S : R.SafeModules D O₀) {f : O →+* O₀} {Z : B.Places Q ⊕ B.Places Q → Prop} (le : L ≤ B) (s : Q ⊆ Q') (hL : L.Safe)
    (k : L.Splits Q') (ch : HasChart f (S.mod L Q') (fin L Q' (amb Z)))
    (drop : ∀ v ∈ S.mod L Q', (∀ z : L.Places Q', z.1.1 ∉ Q → v (.inl z) = 0) → v ∘ two (placesInclusion s) ∈ S.mod L Q) :
    S.family.ChartAt f L Q Q' (amb Z) := by
  have surj (v : D.Probe ⊕ D.Probe → D.GK → O) (hv : IsFn L.sub (Q'.disjSum Q') v) :
      ∃ w, R.Bundle.push f w ∈ S.family.mod L Q' ∧ ∀ i g, amb Z i g → w i g = v i g := by
    obtain ⟨x, m, e⟩ := ch.surj (L.toFin Q' v)
    refine ⟨_, S.push_ofFin_mem f hL k m, fun i g z => ?_⟩
    conv_rhs => rw [← ofFin_toFin hv]
    rcases i with q | q <;> refine dite_congr rfl (fun hq => e _ ?_) fun _ => rfl <;> simpa [fin, amb, coordOf, toGal_lift_of_le le] using z
  refine ⟨fun w hw z => eq_zero_of_toFin hw.1 (ch.inj _ hw.2.1 fun _ => z _ _), surj, fun v hv => ?_⟩
  obtain ⟨w, m, e⟩ := surj v (hv.mono le_rfl (Finset.disjSum_mono s s))
  refine ⟨w, m, (S.mem_family hL (R.Layers.splits_of_le k le_rfl s)).2 ⟨m.1.cut, ?_⟩, e⟩
  convert drop _ m.2.1 fun z n => (congrArg f ((e _ _ ((shape_sub_amb Z).inl _ n _)).trans (hv.supp _ (by simpa) _))).trans f.map_zero using 1
  ext (z | z) <;> exact cut_of_mem (by simp [coordOf]) _

end ArtinSoluble.L.LagrangianBundles
