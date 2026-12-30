import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.AttachedForm

open NumberField Filter RamanujanSelberg
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.Link
variable {K : Type} [Field K] [NumberField K]

theorem tatePoles (P : St_pole K) (Z : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Zeros K ℓ) (H : ∀ (ℓ : ℕ) [Fact ℓ.Prime], SemisimpleCohomologyRepsExist K ℓ) : TatePoles K := by
  intro d c S s α a i l
  have key (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) (b : ℕ → ℕ) (V : ∀ i, LAdicRep K ℓ (b i)) (h : IsCohomology j d S V) :
      ∃ n, HasPole (degreeSys α i) n ∧ tateRank (V i) (-i) ≤ n ∧ (Semisimple (V i) ∨ Odd (-(i : ℤ)) → n = tateRank (V i) (-i)) :=
    (Z ℓ j _ _ ((H ℓ d c S s).2 j b V h i l).1).2 _ _ (((H ℓ d c S s).2 j b V h i l).2 α a j).1
  obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv 2
  obtain ⟨b, V, -, h⟩ := (H 2 d c S s).1
  obtain ⟨n, p, -, e⟩ := key 2 j b V (h j)
  refine ⟨n, p, fun o => ?_, fun ℓ _ j b V h => ?_⟩
  · have o : Odd (-(i : ℤ)) := by simpa using o
    rw [e (.inr o), tateRank, ite_eq_right (Int.not_even_iff_odd.2 o)]
  · obtain ⟨n', p', x, y⟩ := key ℓ j b V h
    obtain rfl := P.uniq _ _ _ p p'
    exact ⟨x, fun s => y (.inl s)⟩

theorem fromGeometry {ℓ : ℕ} [Fact ℓ.Prime] (B : Base K ℓ) (Cl : ClosedUnder K ℓ) (H : SemisimpleCohomologyRepsExist K ℓ) (V : VarietiesAreParameters) (n : ℕ) (r : LAdicRep K ℓ n) :
    FromGeometry r → Arithmetic r ∧ ∃ w, ∀ j, ∃ a, PureOf j r w a := by
  rintro ⟨d, c, S, j, b, X, i, m, t, s, h, l, tw, sq⟩
  obtain ⟨ar, p⟩ := (H d c S s).2 j b X h i l
  obtain ⟨_, _, _, _, -, V⟩ := V
  obtain ⟨α, a⟩ := (V K d c S s).1
  obtain ⟨C⟩ := Chart.nonempty K
  obtain ⟨t', tw', ar'⟩ := Cl.twist _ m _ ar
  obtain rfl : t = t' := ((B.chart C j).twist _ m _ _ tw).1.trans ((B.chart C j).twist _ m _ _ tw').1.symm
  obtain ⟨x, y⟩ := Cl.subquotient _ _ r t ar' sq
  exact ⟨x, _, fun j => y j _ _ (((B.chart C j).twist _ m _ _ tw).2.2 _ _ (p α a j).1)⟩

theorem formSide_of (t : AdelicTransferComparison.Transfers) (P : ∀ (K : Type) [Field K] [NumberField K], St_pole K) (G : GaloisSide) : FormSide := by
  intro K _ _
  have F {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) := s_form t (P K) (fun ℓ _ => ((G K).2 ℓ).2.2.2.1) j
  refine ⟨fun d c S s α a i l => ?_, fun ℓ _ j d r => ⟨F j d r, fun g => ?_⟩⟩
  · obtain ⟨j⟩ := SteinbergRankThree.Full.nonempty_ringEquiv 2
    obtain ⟨⟨b, V, -, h⟩, H⟩ := ((G K).2 2).2.2.2.2.1 d c S s
    obtain ⟨ar, p⟩ := H j b V (h j) i l
    exact F j _ _ _ _ ar (p α a j).1
  · obtain ⟨ar, w, p⟩ := ((G K).2 ℓ).2.2.2.2.2 d r g
    obtain ⟨a, p⟩ := p j
    exact ⟨w, a, p, F j _ _ _ _ ar p⟩

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
