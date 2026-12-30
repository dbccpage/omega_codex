import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ResidueRepresentation

noncomputable section

namespace PadicSections
namespace G

section
variable {k A T M : Type} [Field k] [Field A] [Field T] [Field M] [Algebra k A]
  {α : A →+* M} {io : T →+* M} {κ : k →+* T} {V : ValuationSubring T}

theorem isTensorResidueRep_closure (hκV : ∀ c, κ c ∈ V)
    (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - κ c) < 1) {x : M}
    (hx : x ∈ Subring.closure (Set.range α ∪ io '' (V : Set T))) :
    ∃ a, IsTensorResidueRep α io κ V x a := by
  induction hx using Subring.closure_induction with
  | mem x h =>
    rcases h with ⟨a, rfl⟩ | ⟨v, hv, rfl⟩
    · exact ⟨a, isTensorResidueRep_a a⟩
    · obtain ⟨c, hc⟩ := hres v hv
      exact ⟨_, isTensorResidueRep_io_of_valuation_lt_one hv hc⟩
  | zero => exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      by simp, by simp⟩
  | one => exact ⟨1, by simpa using isTensorResidueRep_a (α := α) (io := io) (κ := κ) (V := V) 1⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨a', ha'⟩ := h2; exact ⟨_, isTensorResidueRep_add ha ha'⟩
  | neg _ _ h => obtain ⟨a, ha⟩ := h; exact ⟨_, isTensorResidueRep_neg ha⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1; obtain ⟨a', ha'⟩ := h2; exact ⟨_, isTensorResidueRep_mul hκV ha ha'⟩

variable (hκ : ∀ c, α (algebraMap k A c) = io (κ c)) (hκV : ∀ c, κ c ∈ V)
  (hD : ∀ (m : ℕ) (e : Fin m → A), LinearIndependent k e → ∀ z : Fin m → T,
    ∑ j, α (e j) * io (z j) = 0 → ∀ j, z j = 0)
include hκ hκV hD

theorem isTensorResidueRep_zero {a : A} (h : IsTensorResidueRep α io κ V 0 a) : a = 0 := by
  obtain ⟨n, b, y, c, hy, hc, h0, rfl⟩ := h
  obtain ⟨m, e, c', he, hb⟩ := exists_linearIndependent_expansion (k := k) b
  rw [sum_mul_eq_sum_of_expansion α io κ hκ b y e c' hb] at h0
  have hz := hD m e he _ h0.symm
  have hd : ∀ j, ∑ i, c i * c' i j = 0 := fun j => by
    by_contra hne
    have hlt : V.valuation (∑ i, κ (c' i j) * y i - κ (∑ i, c i * c' i j)) < 1 := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rw [map_mul, show κ (c' i j) * y i - κ (c i) * κ (c' i j) = κ (c' i j) * (y i - κ (c i)) by
        ring, Valuation.map_mul]
      calc V.valuation (κ (c' i j)) * V.valuation (y i - κ (c i))
          ≤ 1 * V.valuation (y i - κ (c i)) := by
            gcongr; exact (V.valuation_le_one_iff _).2 (hκV _)
        _ < 1 := by rw [one_mul]; exact hc i
    rw [hz j, zero_sub, Valuation.map_neg] at hlt
    have h1 : V.valuation (κ (∑ i, c i * c' i j)) = 1 := by
      apply le_antisymm ((V.valuation_le_one_iff _).2 (hκV _))
      have h2 := (V.valuation_le_one_iff _).2 (hκV (∑ i, c i * c' i j)⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      have hne' : V.valuation (κ (∑ i, c i * c' i j)) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 ((map_ne_zero κ).2 hne)
      exact (inv_le_one₀ (zero_lt_iff.2 hne')).1 h2
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  calc ∑ i, c i • b i = ∑ j, (∑ i, c i * c' i j) • e j := by
        simp only [hb, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
    _ = 0 := by simp [hd]

theorem isTensorResidueRep_uniq {x : M} {a a' : A} (h : IsTensorResidueRep α io κ V x a)
    (h' : IsTensorResidueRep α io κ V x a') : a = a' := by
  have := isTensorResidueRep_add h (isTensorResidueRep_neg h')
  rw [add_neg_cancel] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact isTensorResidueRep_zero hκ hκV hD this)

theorem exists_valuationSubring_const_mem_comap_eq (hres : ∀ v ∈ V, ∃ c : k, V.valuation (v - κ c) < 1) :
    ∃ B : ValuationSubring M, (∀ a, α a ∈ B) ∧ B.comap io = V := by
  let R1 : Subring M := Subring.closure (Set.range α ∪ io '' (V : Set T))
  let I : Ideal R1 :=
    { carrier := {r | IsTensorResidueRep α io κ V (r : M) 0}
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        by simp, by simp⟩
      add_mem' := fun {r s} hr hs => by
        have := isTensorResidueRep_add hr hs
        rw [add_zero] at this
        exact this
      smul_mem' := fun c {r} hr => by
        obtain ⟨a, ha⟩ := isTensorResidueRep_closure hκV hres c.2
        have := isTensorResidueRep_mul hκV ha hr
        rw [mul_zero] at this
        exact this }
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : R1) ∈ I := h ▸ Submodule.mem_top
    have h1' : IsTensorResidueRep α io κ V (1 : M) 0 := h1
    have h2 : IsTensorResidueRep α io κ V (1 : M) 1 := by
      simpa using isTensorResidueRep_a (α := α) (io := io) (κ := κ) (V := V) 1
    exact zero_ne_one (isTensorResidueRep_uniq hκ hκV hD h1' h2)
  obtain ⟨B, hR1B, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hVB : ∀ v ∈ V, io v ∈ B := fun v hv => hR1B (Subring.subset_closure (Or.inr ⟨v, hv, rfl⟩))
  have hmV : ∀ v ∈ V, V.valuation v < 1 → B.valuation (io v) < 1 := fun v hv hlt => by
    have hmem : io v ∈ R1 := Subring.subset_closure (Or.inr ⟨v, hv, rfl⟩)
    have hrep : IsTensorResidueRep α io κ V (io v) 0 := by
      have := isTensorResidueRep_io_of_valuation_lt_one (α := α) (io := io) (κ := κ) hv (c := (0 : k)) (by rw [map_zero, sub_zero]; exact hlt)
      rw [map_zero] at this
      exact this
    exact (B.mem_nonunits_iff).1 (hIB ⟨⟨_, hmem⟩, hrep, rfl⟩)
  refine ⟨B, fun a => hR1B (Subring.subset_closure (Or.inl ⟨a, rfl⟩)), ?_⟩
  ext z
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hz => ?_, fun hz => hVB z hz⟩
  by_contra hzV
  have hz0 : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hinv : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hlt : V.valuation z⁻¹ < 1 := by
    rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or, inv_inv]
    exact Or.inr hzV
  have h1 := hmV _ hinv hlt
  have h2 := (B.valuation_le_one_iff _).2 hz
  have : B.valuation (io z⁻¹ * io z) < 1 := by
    rw [Valuation.map_mul]
    calc B.valuation (io z⁻¹) * B.valuation (io z) ≤ B.valuation (io z⁻¹) * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact h1
  rw [← map_mul, inv_mul_cancel₀ hz0, map_one, map_one] at this
  exact lt_irrefl _ this
end

end G
end PadicSections
