import Gln.ArtinConjecture.AllFields.RigidSpaces.RieszProjector.Idempotent
namespace ArtinAllFields.OperatorCalculus.Mod
open CategoryTheory IsLocalRing

variable {R : Type} [CommRing R] {J : Ideal R} {Z Z' : Cx R} {z w : Z ⟶ Z} {z' : Z' ⟶ Z'}

theorem exists_inv (m : Model J z) : ∃ u, Htpy (u ≫ z) (m.π ≫ m.ι) ∧ Htpy (z ≫ u) (m.π ≫ m.ι) := by
  obtain ⟨v, a, b⟩ := equiv_iff.1 m.inv
  obtain ⟨v, rfl⟩ := (ho R).map_surjective v
  have c := m.comm
  have l := congrArg (ho R).map m.ι_π
  refine ⟨m.π ≫ v ≫ m.ι, ?_⟩
  simp only [htpy_iff, Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id] at a b c l ⊢
  exact ⟨by simpa [c, reassoc_of% l] using (ho R).map m.π ≫= (b =≫ (ho R).map m.ι),
    by simpa [← reassoc_of% c, reassoc_of% l] using (ho R).map m.π ≫= (a =≫ (ho R).map m.ι)⟩

theorem natural_of {C : Type*} [Category C] [Preadditive C] (F : Cx R ⥤ C) [F.Additive]
    (hF : ∀ {Y : Cx R} {f g : Y ⟶ Y}, Htpy f g → F.map f = F.map g)
    (fix : ∀ (a : Z ⟶ Z) (b : Z' ⟶ Z'), Nil (Ideal.Quotient.mk J) (End.of a) ∨ Nil (Ideal.Quotient.mk J) (End.of b) →
      ∀ g, g = F.map a ≫ g ≫ F.map b → g = 0)
    (m : Model J z) (m' : Model J z') (f : F.obj Z ⟶ F.obj Z') (h : F.map z ≫ f = f ≫ F.map z') :
    F.map (m.π ≫ m.ι) ≫ f = f ≫ F.map (m'.π ≫ m'.ι) := by
  obtain ⟨u, hu, -⟩ := exists_inv m
  obtain ⟨v, -, hv⟩ := exists_inv m'
  have a := fix u _ (.inr m'.nil)
  have b := fix _ v (.inl m.nil)
  have k {Z : Cx R} {z : Z ⟶ Z} (m : Model J z) : F.map ((m.π ≫ m.ι) ≫ m.π ≫ m.ι) = F.map (m.π ≫ m.ι) ∧
      F.map (z ≫ m.π ≫ m.ι) = F.map ((m.π ≫ m.ι) ≫ z) := ⟨congr(F.map (m.π ≫ $m.ι_π ≫ m.ι)), hF m.comm⟩
  obtain ⟨i, c⟩ := k m
  obtain ⟨i', c'⟩ := k m'
  replace hu := hF hu
  replace hv := hF hv
  generalize m.π ≫ m.ι = e, m'.π ≫ m'.ι = e' at *
  simp only [Functor.map_comp, Functor.map_sub] at a b i c i' c' hu hv
  refine (sub_eq_zero.1 (a (_ - F.map e ≫ f ≫ F.map e') ?_)).trans (sub_eq_zero.1 (b (_ - _) ?_)).symm
  · simp [← c', ← reassoc_of% c', ← reassoc_of% c, ← h, ← reassoc_of% h, reassoc_of% hu, reassoc_of% i, i']
  · simp [reassoc_of% c', reassoc_of% c, reassoc_of% h, hv, reassoc_of% i, i']

theorem fib_proj [IsLocalRing R] (m : Model J z) (m' : Model J w) (hJ : J ≠ ⊤) (h : Null (residue R) (z - w)) (i : ℤ) :
    (fib R i).map (m.π ≫ m.ι) = (fib R i).map (m'.π ≫ m'.ι) := by
  have nil {a : Z ⟶ Z} (h : Nil (Ideal.Quotient.mk J) (End.of a)) : ∃ n : ℕ, End.of ((fib R i).map a) ^ n = 0 := (h i).imp fun n h =>
    (map_pow ((fib R i).mapEnd Z) (End.of a) n).symm.trans (fib_null (h.of_ker
      (fun r e => (residue_eq_zero_iff r).2 (le_maximalIdeal hJ (Ideal.Quotient.eq_zero_iff_mem.1 e)))
      fun r u => u.map (Ideal.Quotient.factor (le_maximalIdeal hJ))))
  have := natural_of (fib R i) (fun h => fib_eq (h.null _)) (fun a b h g e => by
    rcases h with h | h <;> obtain ⟨n, h⟩ := nil h <;> rw [fix_pow e n, h]
    · exact Limits.zero_comp
    · exact (_ ≫= Limits.comp_zero (f := g)).trans Limits.comp_zero) m m' (𝟙 _) (by rw [Category.comp_id, Category.id_comp, fib_eq h])
  rwa [Category.comp_id, Category.id_comp] at this

end ArtinAllFields.OperatorCalculus.Mod
