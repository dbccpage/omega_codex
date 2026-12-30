import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.ChartsAlongIsomorphism
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GaussianFoundations.Motives (GalQ)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem Res.motives {ι : ℚ_[ℓ] →+* ℂ} {H H' : Subgroup GalQ} {f : GalQ → ℂ} (c : IsChar H f) (le : H' ≤ H) (o : IsOpen (H' : Set GalQ)) :
    (∀ u ∈ pieces H' (unit H' * f), IsMotive ι H' u) ↔ ∀ u ∈ pieces H f, IsMotive ι H u := by
  have := Res.finiteIndex o
  simp only [c.pieces_restrict le, Multiset.mem_bind]
  refine ⟨fun h u m => ?_, fun h w ⟨u, m, n⟩ => (h u m).of_restrict le o n⟩
  have i := isIrr_of_mem m
  obtain ⟨w, n⟩ := (i.isChar.restrict le).exists_mem fun z => by
    rw [Pi.mul_apply, unit_of_mem (one_mem _), one_mul] at z
    simpa [dim, z] using i.dim_pos
  exact (h w ⟨u, m, n⟩).of_induce le (((isIrr_of_mem n).mem_induce i le).2 n)

theorem s_restricts (B : ∀ (F : Type) [Field F] [NumberField F], Base F ℓ) : Restricts K ℓ := by
  intro E _ _ _ ψ n r s h
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv ℓ
  obtain ⟨C, D, le, key⟩ := Res.pair ψ
  simp only [key] at h
  have o := Res.isOpen D
  rw [((B E).dict D j).ari, ((B K).dict C j).ari, ((B E).chart D j).unr, ((B K).chart C j).unr]
  refine and_congr (eventually_congr ((inertia_le_of_isOpen o).mono fun p i => forall_congr' fun pr => ⟨fun u σ m => ?_, fun u τ m => ?_⟩))
    (exists_congr fun m => ?_)
  · obtain ⟨τ, e⟩ := D.g.surjective ⟨_, i pr (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m))⟩
    exact (h σ τ (congrArg Subtype.val e).symm).symm.trans (u τ (by rw [e]; exact m))
  · obtain ⟨σ, e⟩ := Res.exists_eq le τ
    exact (h σ τ e).trans (u σ (e ▸ m))
  · have c : IsChar C.H (⇑(cycloPow (emb j) m) * C.ch j r) := (isChar_char _).twist _
    rw [Res.chart_character_eq_unit_mul le j h, mul_left_comm, Chart.Good, Chart.Good, Res.motives c le o]
    exact and_congr_left fun _ => iff_of_true (c.restrict le) c

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
