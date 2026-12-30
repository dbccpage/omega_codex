import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealSecant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.Main
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem Mostly.exists (hC : Bounded O C) {Φ : (PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C) → Prop} (h : Mostly Φ) : ∃ v₀ ∈ Gen O D C, Φ v₀ := by
  obtain ⟨g, o, h⟩ := h
  obtain ⟨z, m, ne⟩ := Pn.exists_gen hC (Set.countable_range g) (Set.forall_mem_range.2 o)
  exact ⟨z, m, h z m fun i => ne _ ⟨i, rfl⟩⟩

theorem mostly_fibre (B : Bases O A) : ∀ᶠ S in far A, ∀ X : Set (PlainUniversalRingEmpty O D (2 * D.b)), X.Countable → Mostly fun v₀ : _ →ₐ[O] C =>
    ∀ 𝔓 ∈ B.fibre S (RingHom.ker v₀), B.P 0 _ 0 S ≤ 𝔓 ∧ ∀ a ∈ X, a ∈ 𝔓 → a ∈ B.P 0 _ 0 S := by
  filter_upwards [Lo.eventually_far_un (B.isBase 0 (2 * D.b))] with S U X c
  obtain ⟨g, o, h⟩ := Pn.general U c
  refine ⟨g, o, fun v₀ m ne 𝔓 f => ?_⟩
  rw [(Pn.fib_spec U (RingHom.ker_isPrime v₀) m.1.2.1 (by rw [RingHom.mem_ker, map_natCast]; exact NeZero.ne _)).2.2.2.2 𝔓 f]
  exact h _ m.1.2.1 ne

theorem exists_model (hC : Bounded O C) (B : Bases O A) : ∀ᶠ S in far A, ∀ X : Set _, X.Countable → Mostly fun v₀ : _ →ₐ[O] C =>
    ∃ z, General (B.P 0 (2 * D.b) 0 S) X z ∧ z.comp (blockP O D _ 0) = v₀.comp (blockAlgHom O D) ∧ v₀ (blockAlgHom O D (uB O D).w) = 0 ∧ Nonempty (Model S z) := by
  filter_upwards [Lo.eventually_far_un (B.isBase 0 (2 * D.b))] with S U X c
  have := MC.ThinLocus.isCompleteNoetherianLocal_padicInt (p := p)
  replace c := c.union (Set.countable_range (uP O D Empty _).t)
  obtain ⟨g, o, h⟩ := Pn.general U c
  refine ⟨g, o, fun v₀ m ne => ?_⟩
  obtain ⟨⟨fin, l, -⟩, alg⟩ := m
  obtain ⟨le, out⟩ := h _ l ne
  obtain ⟨z, fz, lz, oz, rfl, az⟩ := Pn.exists_above hC U fin l alg c
  have all := (Pn.locus U).min.1.2.trans (le.trans lz)
  obtain ⟨E, _, a, sm, pl, e, sq⟩ := Pn.exists_finiteDimensional_field_of_definition hC (Pn.cuts_plainSolutionIdeal _ O S) (Pn.cuts_plainSolutionIdeal _ ℤ_[p] S) (le_sup_left.trans all) az fun j => .inl (.loc (.t j))
  choose s sq using sq
  refine ⟨z, ⟨fz, le.trans lz, fun x m e => out x (.inl m) (oz x (.inl m) e)⟩, Pn.block_comps l all, Pn.w_eq l,
    ⟨E, .of a, pl, fun i => by rw [Pl.co_of]; exact sm i, ?_, s, sq, fun j z => ?_⟩⟩
  · exact (by simp only [uP, Pl.map_of, e] : (uP O D Empty _).map z = (Pl.of a).map (Pn.emb C E))
  · exact ((Pn.locus U).t_mem j).1 (out _ (.inr ⟨j, rfl⟩) (oz _ (.inr ⟨j, rfl⟩) ((e (.inl (.loc (.t j)))).trans (by rw [← sq, z]; simp))))

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
