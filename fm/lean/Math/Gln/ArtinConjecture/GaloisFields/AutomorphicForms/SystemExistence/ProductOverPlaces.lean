import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_above {v : (places k).V} {w : RamanujanSelberg.Pl k} : w ∈ ArtinGalois.AutomorphicHeckeAnalysis.Sx.above v ↔ w = v.1 ∨ w = conjOf v.1 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sx.above
  rw [Finset.mem_insert, Finset.mem_singleton]

theorem above_unique {v v' : (places k).V} {w : RamanujanSelberg.Pl k} (h1 : w ∈ above v) (h2 : w ∈ above v') : v = v' := by
  have c1 : Chosen v.1 := v.2
  have c2 : Chosen v'.1 := v'.2
  rw [mem_above] at h1 h2
  apply Subtype.ext
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact h1.symm.trans h2
  · have : Chosen (conjOf v'.1) := h2 ▸ h1 ▸ c1
    rw [← ArtinGaloisProofs.g1true.conjOf_of_chosen c2 this, ← h2, h1]
  · have : Chosen (conjOf v.1) := h1 ▸ h2 ▸ c2
    rw [← ArtinGaloisProofs.g1true.conjOf_of_chosen c1 this, ← h1, h2]
  · have := congrArg conjOf (h1.symm.trans h2)
    rwa [ArtinGaloisProofs.g1true.conjOf_conjOf, ArtinGaloisProofs.g1true.conjOf_conjOf] at this

theorem exists_above (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w ∈ above v := by
  rcases ArtinGaloisProofs.g1true.chosen_or w with h | h
  · exact ⟨⟨w, h⟩, mem_above.mpr (Or.inl rfl)⟩
  · exact ⟨⟨conjOf w, h⟩, mem_above.mpr (Or.inr (ArtinGaloisProofs.g1true.conjOf_conjOf w).symm)⟩

theorem S_split {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS)
    (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (v : (places k).V) (hv : v ∈ (W0 T Tw n gc).S) :
    (places k).split v := by
  have hv' : v ∈ PlacesOfRealSubfield Tw := hv
  have hv'' : v.1 ∈ Tw.S := (Finset.mem_subtype (p := Chosen)).mp hv'
  have hsp : IsSplitPlace k v.1 := by
    rcases Finset.mem_union.mp hv'' with h | h
    · exact (Tw.splitD _ h).1
    · exact (Tw.splitF _ h).1
  show conjOf v.1 ≠ v.1
  rw [ArtinGaloisProofs.g1true.conjOf_eq]
  exact hsp _ (ArtinGaloisProofs.g1true.isConjugatePlace_cv _)

omit [IsCMField k] in
def InfOne {N : ℕ} (t : RamanujanSelberg.G k N) : Prop := ∀ a b, (t.val a b).1 = if a = b then 1 else 0

omit [IsCMField k] in
theorem infOne_mul {N : ℕ} {s t : RamanujanSelberg.G k N} (hs : InfOne s) (ht : InfOne t) : InfOne (s * t) := by
  intro a b
  rw [Units.val_mul, Matrix.mul_apply]
  have : (∑ c, s.val a c * t.val c b).1 = ∑ c, (s.val a c).1 * (t.val c b).1 := by
    have := map_sum (RingHom.fst (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k))
      (fun c => s.val a c * t.val c b) Finset.univ
    exact this
  rw [this]
  calc ∑ c, (s.val a c).1 * (t.val c b).1
      = ∑ c, ((if a = c then 1 else 0) * (if c = b then 1 else 0) : InfiniteAdeleRing k) :=
        Finset.sum_congr rfl (fun c _ => by rw [hs a c, ht c b])
    _ = if a = b then 1 else 0 := by simp [ite_mul]

omit [IsCMField k] in
theorem infOne_one {N : ℕ} : InfOne (1 : RamanujanSelberg.G k N) := by
  intro a b
  simp [Matrix.one_apply]
  split_ifs <;> rfl

omit [IsCMField k] in
theorem infOne_prod {N : ℕ} (l : List (RamanujanSelberg.G k N)) (h : ∀ x ∈ l, InfOne x) : InfOne l.prod := by
  induction l with
  | nil => exact infOne_one
  | cons x l ih =>
    rw [List.prod_cons]
    exact infOne_mul (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem prod_single {M : Type} [Monoid M] {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → M) (i : ι)
    (hf : ∀ j ∈ l, j ≠ i → f j = 1) : (l.map f).prod = if i ∈ l then f i else 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 (fun j hj hji => hf j (List.mem_cons_of_mem _ hj) hji)
    rw [List.map_cons, List.prod_cons, ih']
    by_cases hx : x = i
    · subst hx
      simp [hl.1]
    · rw [hf x (List.mem_cons_self ..) hx, one_mul]
      simp [Ne.symm hx]

end ArtinGaloisProofs.TestSystemExistence
