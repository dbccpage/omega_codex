import Gln.GaussianModel.Corollaries.RepresentationTheorems

namespace ModelCorollaries.Statement

open GaussianFoundations Filter LanglandsGroupTheory

variable {E : Type} [Field E] [NumberField E]

theorem isArtin_one (v : Ideles.Place E) : IsArtin v (1 : Gal(E/E)) := ⟨v.asIdeal, v.isPrime, ⟨rfl⟩, fun x => by
  let _ := Ideal.Quotient.field v.asIdeal
  have := Fintype.ofFinite (_ ⧸ v.asIdeal)
  rw [one_smul, ← Ideal.Quotient.eq, map_pow, show v.asIdeal.absNorm = Fintype.card (_ ⧸ v.asIdeal) from Nat.card_eq_fintype_card (α := _ ⧸ v.asIdeal),
    FiniteField.pow_card]⟩

theorem consequences_of_ramanujan_forward_converse_equations (ramanujan : ∀ n, RamanujanBound.Statement.Ramanujan n) (forward : Forward E) (converse : Converse E) (equations : Equations E) : Claims E := by
  obtain ⟨L, _, _, ⟨Θ⟩, h⟩ := LanglandsGroupTheory.exists_equipped
  obtain ⟨Z, K, a⟩ := CountablyMany.exists_absolute Θ
  obtain ⟨Λ⟩ := forward.nonempty h a
  refine ⟨fun π normal => ?_, fun k N π r => ?_, fun k N π r S c le satake => ?_, fun L _ _ Θ Z K h a => ⟨forward.nonempty h a, fun Λ =>
    ⟨bijection_of_converse Λ forward h a converse, lemma42 Λ, fun k π M _ _ _ _ => ⟨exists_parameter π M Λ forward h a, fun φ p =>
      ⟨p.theorem51 forward h a converse, p.theorem52 h ramanujan equations, p.theorem53 forward h a⟩⟩⟩⟩⟩
  · obtain ⟨ρ, c, i⟩ := forward.exists_rep Λ h a π
    exact ⟨_, c.isSatoTate ((lemma42 Λ π ρ c i).1 normal)⟩
  all_goals obtain ⟨φ, p⟩ := exists_parameter π E Λ forward h a
  · obtain ⟨l, t⟩ := (p.theorem51 forward h a converse N (r.comp (.fst ..))).1
    exact ⟨l, t.rank, t.params.mono fun v e c satake => e (c, 1) ⟨satake, isArtin_one v⟩⟩
  · exact (p.theorem52 h ramanujan equations N (r.comp (.fst ..)) S (fun v => (c v, 1)) le fun v out => ⟨satake v out, isArtin_one v⟩).1.imp fun _ => And.left

end ModelCorollaries.Statement
