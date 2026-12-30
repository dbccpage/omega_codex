import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdeal

namespace ArtinSoluble.RelFitting

variable {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] {ι κ G : Type} [Fintype ι] [DecidableEq ι]
  {E : Type} [AddCommGroup E] [Module A E]

def minorIdeal (L : Set (ι → A)) : Ideal A :=
  Ideal.span {a | ∃ M : Matrix ι ι A, (∀ i, M i ∈ L) ∧ M.det = a}

def Solves (L : Set (ι → A)) (x : ι → E) : Prop := ∀ r ∈ L, ∑ j, r j • x j = 0

abbrev Pres (L : Set (ι → A)) : Type := (ι → A) ⧸ Submodule.span A L

def gen (L : Set (ι → A)) (i : ι) : Pres L := (Submodule.span A L).mkQ (Pi.single i 1)

theorem sum_smul_gen (L : Set (ι → A)) (r : ι → A) : ∑ j, r j • gen L j = (Submodule.span A L).mkQ r := by
  simp only [gen, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [Pi.single_apply]

theorem solves_gen (L : Set (ι → A)) : Solves L (gen L) := fun r hr => by
  rw [sum_smul_gen]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hr)

theorem span_gen (L : Set (ι → A)) : Submodule.span A (Set.range (gen L)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ x
  exact (Submodule.mem_span_range_iff_exists_fun A).2 ⟨r, sum_smul_gen L r⟩

theorem minorIdeal_le_fitt {L : Set (ι → A)} {x : ι → E} (h : Solves L x)
    (hx : Submodule.span A (Set.range x) = ⊤) : minorIdeal L ≤ fitt A E :=
  Ideal.span_le.2 fun _ ⟨M, hM, e⟩ => e ▸ det_mem_fitt hx M fun i => h _ (hM i)

theorem fitt_quot (L : Set (ι → A)) : fitt A (Pres L) = minorIdeal L := by
  refine le_antisymm ?_ (minorIdeal_le_fitt (solves_gen L) (span_gen L))
  rw [fitt_le_iff_of_surjective (Submodule.mkQ_surjective _)]
  exact fun M hM => Fitting.det_mem_of_span (I := minorIdeal L) (L := L) (fun N hN => Ideal.subset_span ⟨N, hN, rfl⟩) M
    fun i => (Submodule.Quotient.mk_eq_zero _).1 (hM i)

theorem map_minorIdeal (ψ : A →+* A') (L : Set (ι → A)) :
    (minorIdeal L).map ψ = minorIdeal ((ψ ∘ ·) '' L) := by
  rw [minorIdeal, Ideal.map_span, minorIdeal]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨M, hM, rfl⟩, rfl⟩
    exact ⟨ψ.mapMatrix M, fun i => ⟨M i, hM i, rfl⟩, (ψ.map_det M).symm⟩
  · rintro ⟨M, hM, rfl⟩
    choose N hN e using hM
    refine ⟨_, ⟨Matrix.of N, hN, rfl⟩, ?_⟩
    rw [ψ.map_det]
    congr 1
    exact funext e

def twistRels (φ : R →+* A) (d : Matrix κ ι R) (f : G → Matrix ι ι R) (η : G → A) : Set (ι → A) :=
  Set.range (fun k j => φ (d k j)) ∪
    Set.range (fun (gi : G × ι) j => η gi.1 * φ (f gi.1 gi.2 j) - if gi.2 = j then 1 else 0)

theorem solves_twistRels (φ : R →+* A) (d : Matrix κ ι R) (f : G → Matrix ι ι R) (η : G → A) (x : ι → E) :
    Solves (twistRels φ d f η) x ↔
      (∀ k, ∑ j, φ (d k j) • x j = 0) ∧ ∀ g i, η g • ∑ j, φ (f g i j) • x j = x i := by
  simp only [Solves, twistRels, Set.mem_union, or_imp, forall_and, Set.forall_mem_range, Prod.forall]
  simp [sub_smul, mul_smul, Finset.smul_sum, sub_eq_zero]

theorem map_minorIdeal_twistRels (ψ : A →+* A') (φ : R →+* A) (d : Matrix κ ι R) (f : G → Matrix ι ι R)
    (η : G → A) :
    (minorIdeal (twistRels φ d f η)).map ψ = minorIdeal (twistRels (ψ.comp φ) d f fun g => ψ (η g)) := by
  rw [map_minorIdeal, twistRels, Set.image_union, ← Set.range_comp, ← Set.range_comp, twistRels]
  congr 3
  ext gi j
  simp

end ArtinSoluble.RelFitting
