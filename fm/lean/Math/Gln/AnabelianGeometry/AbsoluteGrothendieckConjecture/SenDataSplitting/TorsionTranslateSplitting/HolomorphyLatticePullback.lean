import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZero.Statements

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0

noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC]

theorem cg_hol_comp {h h' : ℕ} {β : (Fin h' → ℤ_[p]) → CC} (κ : (Fin h → ℤ_[p]) → (Fin h' → ℤ_[p]))
    (κ' : (Fin h' → ℤ_[p]) → (Fin h → ℤ_[p])) (hκ : ∀ b, κ (κ' b) = b) {f : PowerSeries CC}
    (hf : Hol β f) : Hol (fun a => β (κ a)) f := by
  classical
  intro r hr
  obtain ⟨T, g, hf1, hf2⟩ := hf r hr
  have hinj : Set.InjOn κ' (T : Set (Fin h' → ℤ_[p])) := fun b _ b' _ hbb' => by
    rw [← hκ b, ← hκ b', hbb']
  refine ⟨T.image κ', fun a => g (κ a), ?_, ?_⟩
  · rw [Finset.sum_image hinj, hf1]
    exact Finset.sum_congr rfl fun b _ => by simp only [hκ b]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    show Conv r (g (κ (κ' b)))
    rw [hκ b]
    exact hf2 b hb

theorem cg_split_comp {h h' R : ℕ} {β : (Fin h' → ℤ_[p]) → CC} (κ : (Fin h → ℤ_[p]) → (Fin h' → ℤ_[p]))
    (κ' : (Fin h' → ℤ_[p]) → (Fin h → ℤ_[p])) (hκ : ∀ b, κ (κ' b) = b)
    {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC}
    (hs : Split p β T x w) : Split p (fun a => β (κ a)) T x w := by
  obtain ⟨hT, ⟨C0, hC0, hTC⟩, hE, A1, A2, hA, h1, h2⟩ := hs
  refine ⟨fun i j => cg_hol_comp κ κ' hκ (hT i j), ⟨C0, fun i j => cg_hol_comp κ κ' hκ (hC0 i j), hTC⟩,
    fun i => ⟨fun k => cg_hol_comp κ κ' hκ ((hE i).1 k), (hE i).2⟩, A1, A2,
    fun i j => ⟨cg_hol_comp κ κ' hκ (hA i j).1, cg_hol_comp κ κ' hκ (hA i j).2⟩, h1, h2⟩

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
