import Gln.GaussianModel.Arakelov.Digits.ChartIndependence

noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety
open GaussianVarieties.Jets (Idx)
variable {k σ : Type} {d : ℕ} [CommRing k] {X : Variety k}

section
variable [Subsingleton X.A] {x : X.System σ} {T : Set X.G} {c r : ℕ} {f : Arrow X}

theorem Matrices.trivial {V W : ℕ+ → Type} {g} {f : ∀ n, Matrix (V n) (W n) X.A} : Matrices X (↑) g f :=
  Subsingleton.elim 0 f ▸ ⟨.zero, fun _ _ _ => zero_mem _⟩

theorem Arrow.Fits.trivial (a : f.a ∈ T) (b : f.b ∈ T) (h : ∃ C, ∀ n : ℕ+, Fintype.card (f.V n) + Fintype.card (f.W n) ≤ C * n ^ r) : f.Fits x T c r :=
  ⟨a, b, ⟨.trivial, fun _ => ⟨0, .trivial, fun _ => Subsingleton.elim ..⟩⟩, h⟩

theorem IsCount.trivial {l ν} (h : IsCount x T c l ν) (k : f.Fits x T c r) : ν r f = 0 := by
  classical
  exact add_eq_right.1 (h.exact k (.trivial k.2 k.2 (have ⟨C, l⟩ := k.4; ⟨2 * C, fun n => by have := l n; dsimp only; linarith [Nat.zero_le (Fintype.card (f.V n))]⟩))
    ⟨.trivial, .trivial, fun _ => Subsingleton.elim .., fun _ => ⟨0, 0, .trivial, .trivial, fun _ => Subsingleton.elim ..⟩⟩)
end

variable [Standard X] [Base X d] [Fintype σ] (x : X.System σ) (F : Frame X d)

include d in
theorem positive_or_empty {g} (h : X.Polarises g) : (∀ a, 0 < Standard.degree g a) ∨ Subsingleton X.A := by
  obtain empty | ⟨⟨z⟩⟩ := isEmpty_or_nonempty X.Point
  · exact .inr (subsingleton_of_zero_eq_one (Atlas.eq_zero (h := g) ⟨Fin 0, (·.elim0), empty.elim⟩ X.one_mem (·.elim0)).symm)
  obtain ⟨n, f, m, out⟩ := (h.ample z (Standard.degree.symm (-1))).exists
  exact .inl fun a => pos_of_mul_pos_right (a := (n : ℤ)) (by simpa using! Standard.nonneg m (fun e => out (e ▸ zero_mem _)) a) (by simp)

theorem exists_kernel (h : X.Polarises x.deg) :
    ∃ K : Kernel x, Fixes x F K.coef K.legs K.arrow ∧ Fixes x F K.coef K.legs fun b => (K.arrow b).pull (flip X X) := by
  let := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  obtain pos | _ := positive_or_empty h
  · exact Setup.kernel ⟨x, pos, fun j => Ideal.le_radical (Setup.mem_irr (x.mem j) pos), (nonempty_etale pos).some, F⟩
  have this a b c : Fixes x F (ι := Empty) a b c := fun g => .of_forall fun m =>
    ⟨{g + m • x.deg}, 0, (·.elim), fun _ _ h => (h.trivial (.trivial (by simp) (by simp) ⟨2, by simp⟩)).symm⟩
  exact ⟨⟨.of Empty, 0, 0, (·.elim), 0, (·.elim)⟩, this _ _ _, this _ _ _⟩

theorem exists_jets (h : X.Polarises x.deg) : ∃ D, ∀ (g b g' b' : X.G) (t₀ : ℕ), ∀ᶠ m : ℕ in atTop,
    ∃ (T : Finset X.G) (c e : ℕ) (W : ℕ → ℕ+ → Idx) (f : ∀ t (n : ℕ+), Matrix (F.V ((n : ℕ) • (g + m • x.deg + t • g'))) (W t n) X.A),
      letI J (t : ℕ) : Arrow X := ⟨b + t • b', b + t • b' + e • x.deg, f t⟩
      (∀ t ∈ Icc 1 t₀, IsTaylor x F c t _ (e • x.deg) (f t) ∧ (J t).Fits x T c d) ∧ ∀ l ν, IsCount x T c l ν → ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
        d.factorial * p.eval 0 = ν 0 (.line (g + m • x.deg + b)) ∧ ∀ t ∈ Icc 1 t₀, ν d (J t) = t ^ d * p.eval ↑t := by
  let := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  obtain pos | _ := positive_or_empty h
  · exact Setup.jets ⟨x, pos, fun j => Ideal.le_radical (Setup.mem_irr (x.mem j) pos), (nonempty_etale pos).some, F⟩
  refine ⟨0, fun g b g' b' N => .of_forall fun m => ?_⟩
  obtain ⟨T, mem, all⟩ := ((eventually_finset_mem_atTop (g + m • x.deg + b)).and ((Icc 1 N).eventually_all.2 fun t _ => eventually_finset_mem_atTop (b + t • b'))).exists
  have fits (t z) : Arrow.Fits ⟨b + t • b', b + t • b' + 0 • x.deg, fun n : ℕ+ => (0 : Matrix (F.V ((n : ℕ) • (g + m • x.deg + t • g'))) Empty X.A)⟩ x T 0 d :=
    have ⟨C, le⟩ := F.card_le (ShortDeg.smul (u := PNat.val) .refl (g + m • x.deg + t • g'))
    .trivial (all t z) (by simpa using all t z) ⟨C * 2 ^ d, fun n => (le n).trans (by rw [mul_assoc, ← mul_pow]; gcongr; linarith [n.pos])⟩
  exact ⟨T, 0, 0, fun _ _ => .of Empty, fun _ _ => 0, fun t z => ⟨⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, .trivial,
    fun _ _ => sum_mem fun _ _ => Ideal.mul_mem_left _ _ ((Subsingleton.elim ⊤ (Ideal.comap (X.snd X).ring _)).le trivial)⟩⟩, fits t z⟩,
    fun _ _ h => ⟨0, by simp, by rw [h.trivial (.trivial mem mem ⟨2, by simp⟩)]; simp, fun t z => (h.trivial (fits t z)).trans (by simp)⟩⟩

end Arakelov.Digit
