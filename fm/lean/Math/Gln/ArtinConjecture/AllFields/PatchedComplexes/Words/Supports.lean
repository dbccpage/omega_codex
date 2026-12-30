import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMaps
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.CyclicPatchedModules.PolarWords
open CategoryTheory ArtinSoluble

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {I J K : S.Fam N}
def cnt (s : Finset (Fin N)) (k : ℕ) : ℕ := (s.filter (·.1 < k)).card

theorem cnt_inj {s t : Finset (Fin N)} (h : ∀ k, cnt s k = cnt t k) : s = t := by
  have (s : Finset (Fin N)) (i : Fin N) : cnt s (i + 1) = cnt s i + if i ∈ s then 1 else 0 := by
    rw [cnt, cnt, Finset.card_filter, Finset.card_filter, ← Finset.sum_ite_eq s i fun _ => 1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by grind
  ext i
  have a := this s i
  rw [h, h, this] at a
  clear this h; grind

theorem below_cnt (h : S.Below I J) (v k) : (v.1.place ∉ E.P → cnt (J v) k ≤ cnt (I v) k) ∧ (v.1.place ∈ E.P → cnt (I v) k ≤ cnt (J v) k) := by
  have c := (h v).1
  by_cases l : k < N
  · refine ⟨fun m => ?_, fun m => ?_⟩
    · rcases k with _ | k
      · simp [cnt]
      simpa only [cnt, Fin.le_def, Nat.lt_succ_iff] using ((h v).2 ⟨k, by omega⟩).1 m
    · have e (s : Finset (Fin N)) : cnt s k + (s.filter (⟨k, l⟩ ≤ ·)).card = s.card := by
        simpa only [cnt, Fin.le_def, not_lt] using s.card_filter_add_card_filter_not (·.1 < k)
      have := ((h v).2 ⟨k, l⟩).2 m; have := e (I v); have := e (J v); omega
  · have e (s : Finset (Fin N)) : cnt s k = s.card := congrArg _ (Finset.filter_true_of_mem fun _ _ => by omega)
    simp [e, c]

theorem below_trans (a : S.Below I J) (b : S.Below J K) : S.Below I K := fun v =>
  ⟨(a v).1.trans (b v).1, fun i => ⟨fun m => (((b v).2 i).1 m).trans (((a v).2 i).1 m), fun m => (((b v).2 i).2 m).trans (((a v).2 i).2 m)⟩⟩

theorem squeeze {s t : Finset (Fin N)} (a : S.Below (fun _ => s) J) (b : S.Below J fun _ => t) (v) : J v = s := cnt_inj fun k => by
  have ex (w) (m : w ∈ pPlaces p) : ∃ v : S.primes, (v.1.place ∈ E.P ↔ w ∈ E.P) :=
    ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset m)⟩, by rw [← F.mover_smul]; exact (E.isPrimeSet_P F.le).stable.smul_mem_iff (F.mover_mem w)⟩
  obtain ⟨w, hw⟩ := E.P_nonempty
  obtain ⟨w', hw'⟩ := E.nonempty_Pbar
  obtain ⟨u, hu⟩ := ex w (E.P_subset hw)
  obtain ⟨u', hu'⟩ := ex w' hw'.1
  have e := ((below_cnt a u k).2 (hu.2 hw)).trans ((below_cnt b u k).2 (hu.2 hw))
  have e' := ((below_cnt b u' k).1 (hu'.not.2 hw'.2)).trans ((below_cnt a u' k).1 (hu'.not.2 hw'.2))
  by_cases m : v.1.place ∈ E.P
  · exact (((below_cnt b v k).2 m).trans e').antisymm ((below_cnt a v k).2 m)
  · exact ((below_cnt a v k).1 m).antisymm (e.trans ((below_cnt b v k).1 m))
end

variable {A ι : Type} [CommRing A] {K X Y Z : Cx A} {c : A} {x : ι → (X ⟶ X)} {y : ι → (Y ⟶ Y)} {z : ι → (Z ⟶ Z)}

theorem htpy_iff {f g : X ⟶ Y} : OperatorCalculus.Htpy f g ↔ (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

def Off (c : A) (x : ι → (X ⟶ X)) (y : ι → (Y ⟶ Y)) : Prop := ∃ (k : ℕ) (f : X ⟶ Y) (g : Y ⟶ X),
  OperatorCalculus.Htpy (f ≫ g) (c ^ k • 𝟙 _) ∧ OperatorCalculus.Htpy (g ≫ f) (c ^ k • 𝟙 _) ∧ ∀ a, OperatorCalculus.Htpy (x a ≫ f) (f ≫ y a) ∧ OperatorCalculus.Htpy (y a ≫ g) (g ≫ x a)

theorem Off.both : Off c x y → Off c x z → Off c y z := by
  simp only [Off, htpy_iff, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id]
  rintro ⟨k, f, g, a, b, e⟩ ⟨k', f', g', a', b', e'⟩
  refine ⟨k + k', g ≫ f', g' ≫ f, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simp [reassoc_of% a', b, smul_smul, pow_add, mul_comm]
  · simp [reassoc_of% a, b', smul_smul, pow_add]
  · simp [reassoc_of% (e i).2, (e' i).1]
  · simp [reassoc_of% (e' i).2, (e i).1]

theorem exists_inv {f : K ⟶ X} {g : X ⟶ Y} (sp : IsSplit f g) (H : Homotopy (c • 𝟙 K) 0) : ∃ s : Y ⟶ X, s ≫ g = c • 𝟙 _ ∧ OperatorCalculus.Htpy (g ≫ s) (c • 𝟙 _) := by
  choose r s a b e using sp.2
  have ex : (ShortComplex.mk f g sp.1).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ShortComplex.Splitting.shortExact ⟨r i, s i, a i, b i, e i⟩
  have : Epi g := ex.epi_g
  let h (i j) := r i ≫ H.hom i j ≫ f.f j
  have e1 : Homotopy.nullHomotopicMap H.hom = c • 𝟙 K := HomologicalComplex.hom_ext _ _ fun i => ((H.comm i).trans (add_zero _)).symm
  obtain ⟨t, ht⟩ : ∃ t : Y ⟶ X, g ≫ t = c • 𝟙 X - Homotopy.nullHomotopicMap h := ex.exact.desc' _ (by
    rw [Preadditive.comp_sub, Homotopy.comp_nullHomotopicMap]
    simp only [h, reassoc_of% a]
    rw [← Homotopy.nullHomotopicMap_comp, e1]; simp)
  refine ⟨t, ?_, htpy_iff.2 ?_⟩
  · have z (j) : f.f j ≫ g.f j = 0 := congrArg (·.f j) sp.1
    rw [← cancel_epi g, reassoc_of% ht, Preadditive.sub_comp, Homotopy.nullHomotopicMap_comp]
    ext i : 1
    simp [h, z, Homotopy.nullHomotopicMap, dNext, prevD]
  · rw [ht, Functor.map_sub, htpy_iff.1 ⟨Homotopy.nullHomotopy h fun i j l => by simp [h, H.zero i j l]⟩, Functor.map_zero, sub_zero]

theorem off_of_split {f : K ⟶ X} {g : X ⟶ Y} (sp : IsSplit f g) (e : ∀ a, x a ≫ g = g ≫ y a) {k : ℕ} (H : Homotopy (c ^ k • 𝟙 K) 0) : Off c x y := by
  obtain ⟨s, a, b⟩ := exists_inv sp H
  rw [htpy_iff, Functor.map_comp] at b
  refine ⟨k + k, g, c ^ k • s, htpy_iff.2 ?_, ⟨.ofEq ?_⟩, fun i => ⟨⟨.ofEq (e i)⟩, htpy_iff.2 ?_⟩⟩
  · simp [b, pow_add, smul_smul]
  · simp [a, pow_add, smul_smul]
  · rw [show y i ≫ (c ^ k • s) = s ≫ x i ≫ g ≫ s by simp [reassoc_of% e i, reassoc_of% a]]
    simp [b]

end ArtinAllFields.CyclicPatchedModules.PolarWords
