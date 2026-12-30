import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.RamifiedScalars
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA
open ArtinSoluble.L.Op (Witt)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
variable {p : ℕ} [Fact p.Prime] (W : Type) [CommRing W] [IsCNL W] [Algebra (Witt p) W] [Ints p W] [Fits p W] {I : Type} [Finite I] (K : I → PField p) [∀ v, FiniteDimensional ℚ_[p] (K v)]

theorem exists_ext : ∃ (A : RankOneMainConjecture.Ext p W) (j : ∀ v, CompletedUnramifiedIntegers p (K v) →+* A.O), ∀ v w, Ints.e (j v w) = w.1 := by
  have lift {R O : Type} [CommRing R] [CommRing O] [IsCNL O] [Ints p O] (f : R →+* ℂ_[p]) (h : ∀ a, f a ∈ (Ints.e (p := p) (O := O)).range) : ∃ j : R →+* O, ∀ a, Ints.e (j a) = f a := by
    choose j e using h
    refine ⟨⟨⟨⟨j, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, e⟩ <;> apply Ints.inj (p := p) <;> simp only [e, map_one, map_mul, map_zero, map_add]
  choose ϖ n le H using fun v => C.Crit.exists_basis (K v)
  obtain ⟨z, hz⟩ := lift (O := W) ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap ℤ_[p] _)) fun a => ⟨_, Fits.e_witt ⟨_, Z.algebraMap_mem_wittSubring a⟩⟩
  obtain ⟨O, _, _, _, _, i, _, he, m⟩ := Ints.exists_larger (O := W) (Set.finite_range fun v => algebraMap _ ℂ_[p] (ϖ v)) <| Set.forall_mem_range.2 fun v => by
    obtain ⟨P, m, e⟩ := Scalars.isIntegral (le v)
    exact ⟨P.map z, m.map z, by rw [Polynomial.eval₂_map, show (Ints.e (p := p)).comp z = _ from RingHom.ext hz, ← Polynomial.hom_eval₂, e, map_zero]⟩
  have fit (w : Witt p) : Ints.e (i (algebraMap _ W w)) = w.1 := (Ints.e_map he _).trans (Fits.e_witt w)
  choose j hj using fun v => lift (O := O) (CompletedUnramifiedIntegers p (K v)).subtype fun a => (H v a).elim fun c e =>
    Set.mem_of_eq_of_mem e (Subring.sum_mem _ fun k _ => Subring.mul_mem _ ⟨_, fit (c k)⟩ (Subring.pow_mem _ (m _ ⟨v, rfl⟩) _))
  let _ := (i.comp z).toAlgebra
  let _ := (i.comp (algebraMap (Witt p) W)).toAlgebra
  have : Fits p O := ⟨fit⟩
  exact ⟨{ O, i, loc := ‹_›, e_i := Ints.e_map he }, j, hj⟩

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneXiValues
