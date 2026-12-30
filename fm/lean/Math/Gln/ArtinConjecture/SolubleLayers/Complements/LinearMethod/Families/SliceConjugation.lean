import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Slice
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Tr
open Main.LayerFamilies

theorem isLim_conj {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W L S C} {π π' : ℕ → Z.Form} (h : IsLim B W L π S C)
    (c : ∀ᶠ m in NatHyperfilter, (π m).IsConj 1 (π' m) ∧ ∀ v e, ToralAt (π m) v e → ToralAt (π' m) v e) : IsLim B W L π' S C := by
  have e : ∀ᶠ m in NatHyperfilter, (π' m).G = (π m).G ∧ (π' m).N = (π m).N ∧ (π' m).wt = (π m).wt ∧ (π' m).Unr = (π m).Unr ∧ (π' m).H B.ι = (π m).H B.ι := by
    filter_upwards [c, h.basic] with m ⟨c, _⟩ b
    obtain ⟨w, n, l⟩ := Fam.Partner.locWell.2.2.2 _ _ 1 (Aut.tc b.le_E) c
    simp only [one_smul, mul_one] at w l
    exact ⟨Subgroup.ext (by simpa only [one_mul, inv_one, mul_one] using c.field), n, funext w, funext fun v => propext (l v).2.2.2,
      funext fun v => congrArg (Polynomial.map B.ι) (l v).1⟩
  exact {
    field s := (h.field s).trans (Filter.eventually_congr (e.mono fun _ e => by simp only [e]))
    basic := h.basic.mp (e.mono fun _ ⟨g, n, w, _⟩ b => ⟨g ▸ b.le_E, g ▸ b.le_E₀, n ▸ b.rank, w ▸ b.wt⟩)
    level := h.level
    unr v n := (h.unr v n).congr (e.mono fun _ e => by simp only [e])
    rat v n := (h.rat v n).congr (e.mono fun _ e => by simp only [e])
    toral := h.toral.imp fun _ t => t.mp (c.mono fun _ c t v => c.2 v _ (t v))
    proP := h.proP.imp fun _ t => t.congr (e.mono fun _ e => by simp only [IsCC, e]) }

theorem Moved.rel {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W L} {U U' Λ : Type} [CommRing U] [CommRing U'] [CommRing Λ] [IsLocalRing U]
    [IsLocalRing Λ] {Y : Z.Family B.toZ L U} {X} {e : U ≃+* U'} (h : Moved Y X e) (l : HasLims B W Y) {F : Forms B W L Λ} (j : U →+* Λ) [IsLocalHom j]
    {s} (es : j.comp e.symm.toRingHom = s) (lv : F.S₀ = X.S₀) (k : ∀ x ∈ F.pts, x.comp s ∈ X.pts ∧
      ∀ᶠ m in NatHyperfilter, (F.π x m).IsConj 1 (X.π (x.comp s) m) ∧ ∀ v e, ToralAt (F.π x m) v e → ToralAt (X.π (x.comp s) m) v e) :
    F.Rel l.forms j fun _ π => π.IsConj 1 := F.dense.mono fun x m => by
  have k := k x m
  rw [← es, ← RingHom.comp_assoc, ← h.pts, ← h.π] at k
  obtain ⟨y, rfl, l⟩ := F.lim x m
  rw [lv, ← h.level] at l
  exact ⟨⟨k.1, ⟨y.C, y.f.comp j⟩, rfl, isLim_conj l k.2⟩, k.2.mono fun _ => And.left⟩ |> And.intro m

end ArtinSoluble.L.Fam.Tr

namespace ArtinSoluble.L.Model
end ArtinSoluble.L.Model
