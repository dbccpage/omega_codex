import Gln.ArtinConjecture.AllFields.PatchedComplexes.SmoothCrossing.LowerTori
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.LocalCoordinates
namespace ArtinAllFields.CyclicPatchedModules.SmoothCrossing
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n m : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}
  {v : S.primes} {i : Fin (n + 2)} {ρ : σ.B →+* σ.B} {e : ℕ → Bool}

theorem not_sq {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {x : R} (h : IsRegularLocalRing (R ⧸ I))
    (k : IsRegularLocalRing (R ⧸ I ⊔ Ideal.span {x})) (n : x ∉ I) : x ∉ I ⊔ maximalIdeal R ^ 2 := fun m => by
  have := IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {x})).symm
  obtain ⟨_ | l, y, ind, e⟩ := RegularLocalRings.exists_indep ((Ideal.span {x}).map (Ideal.Quotient.mk I)) <;> rw [Ideal.map_span, Set.image_singleton] at e
  · exact n (by simpa [Ideal.Quotient.eq_zero_iff_mem] using e)
  rw [sup_comm, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    ← Ideal.span_singleton_le_iff_mem, e] at m
  simpa using ind.2 (Pi.single 0 1) (by simpa [Pi.single_apply] using m (Ideal.subset_span ⟨0, rfl⟩)) 0

theorem regular_up {B Λ R : Type} [CommRing B] [CommRing Λ] [CommRing R] [IsNoetherianRing Λ] [IsNoetherianRing R] [IsLocalRing R] [FFinite p Λ] [FFinite p R]
    {π : B →+* Λ} (su : Function.Surjective π) {f : B →+* R} (et : PEtale p f) (hp : (p : R) ∈ maximalIdeal R) {𝔤 : Ideal Λ} [pr : 𝔤.IsPrime]
    (cen : (maximalIdeal R).comap f = 𝔤.comap π) {I : Ideal Λ} (le : I ≤ 𝔤) (reg : IsRegularLocalRing (_ ⧸ I.map (algebraMap Λ (Localization.AtPrime 𝔤)))) :
    IsRegularLocalRing (R ⧸ (I.comap π).map f) ∧ ∀ x, f x ∈ (I.comap π).map f → algebraMap Λ _ (π x) ∈ I.map (algebraMap Λ (Localization.AtPrime 𝔤)) := by
  have := Common.isLocalRing_quot (X := (I.comap π).map f) (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.map_le_iff_le_comap.2 (cen ▸ Ideal.comap_mono le)))
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := (I.comap π).map f))
  obtain ⟨χ, eχ, hχ⟩ : ∃ χ : Λ ⧸ I →+* R ⧸ (I.comap π).map f, PEtale p χ ∧ ∀ x, χ (Ideal.Quotient.mk I (π x)) = Ideal.Quotient.mk _ (f x) :=
    let e := RingEquiv.ofBijective (Ideal.quotientMap I π le_rfl) ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective su⟩
    ⟨_, (et.quotient (I.comap π)).comp (.of_bijective (f := e.symm.toRingHom) e.symm.bijective),
      fun x => congrArg (Ideal.quotientMap _ f Ideal.le_comap_map) (e.symm_apply_apply (Ideal.Quotient.mk _ x))⟩
  have un : ∀ x, IsUnit (χ (Ideal.Quotient.mk I x)) ↔ x ∉ 𝔤 := su.forall.2 fun x => by
    rw [hχ, isUnit_map_iff, ← Ideal.mem_comap, ← cen, Ideal.mem_comap, notMem_maximalIdeal]
  obtain ⟨k, hk⟩ : ∃ k : Localization.AtPrime 𝔤 →+* _, ∀ x, k (algebraMap Λ _ x) = χ (Ideal.Quotient.mk I x) :=
    ⟨_, IsLocalization.lift_eq (M := 𝔤.primeCompl) (g := χ.comp (Ideal.Quotient.mk I)) fun s => (un _).2 s.2⟩
  obtain ⟨g, hg⟩ : ∃ g : _ ⧸ I.map (algebraMap Λ (Localization.AtPrime 𝔤)) →+* _, ∀ x, g (Ideal.Quotient.mk _ x) = k x :=
    ⟨Ideal.Quotient.lift _ k ((Ideal.map_le_iff_le_comap (K := RingHom.ker k)).2 fun x h => by simp [hk, Ideal.Quotient.eq_zero_iff_mem.2 h]), fun _ => rfl⟩
  have loc : IsLocalHom g := ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => .map _ (by
    obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔤.primeCompl x
    rw [hg, IsLocalization.mk'_eq_mul_mk'_one, map_mul, hk] at u
    exact (IsLocalization.AtPrime.isUnit_mk'_iff _ 𝔤 _ _).2 ((un _).1 (isUnit_of_mul_isUnit_left u)))⟩
  have eg : PEtale p g := .of_comp (by convert eχ; exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x => (hg _).trans (hk x)))
    ((PEtale.of_formallyEtale (p := p) (A := Λ) (B := Localization.AtPrime 𝔤)).quotient I)
  have pm := map_nonunit (Ideal.Quotient.mk ((I.comap π).map f)) _ hp
  rw [map_natCast] at pm
  have inj {A D : Type} [CommRing A] [CommRing D] [IsLocalRing A] [IsLocalRing D] {g : A →+* D} (l : IsLocalHom g) (fl : g.Flat) : Function.Injective g := by
    let := g.toAlgebra
    have : IsLocalHom (algebraMap A D) := l
    have : Module.Flat A D := fl
    have : Module.FaithfullyFlat A D := .of_flat_of_isLocalHom
    exact FaithfulSMul.algebraMap_injective A D
  refine ⟨(eg.regular_iff pm).2 reg, fun x h => Ideal.Quotient.eq_zero_iff_mem.1 (inj loc (eg.flat (maximalIdeal_le_jacobson _ pm)) ?_)⟩
  rwa [hg, hk, hχ, map_zero, Ideal.Quotient.eq_zero_iff_mem]

variable (a : At Pa σ 𝔤 c) {ι : Type} [Fintype ι] {τ : ι → σ.Λ}

noncomputable def up (I : Ideal σ.Λ) : Ideal a.R := (I.comap σ.π).map a.f

theorem mem_up {I : Ideal σ.Λ} {x} (h : σ.π x ∈ I) : a.f x ∈ up a I := Ideal.mem_map_of_mem _ h

theorem up_mono {I J : Ideal σ.Λ} (h : I ≤ J) : up a I ≤ up a J := Ideal.map_mono (Ideal.comap_mono h)

theorem up_insert (s : Set σ.Λ) (x) : up a (.span (insert (σ.π x) s)) = up a (.span s) ⊔ Ideal.span {a.f x} := by
  have := Ideal.comap_map_of_surjective σ.π σ.onto ((Ideal.span s).comap σ.π ⊔ Ideal.span {x})
  rw [Ideal.map_sup, Ideal.map_comap_of_surjective _ σ.onto, Ideal.map_span, Set.image_singleton, sup_right_comm, 
    sup_of_le_left (Ideal.comap_mono (f := σ.π) (bot_le (a := Ideal.span s)))] at this
  rw [up, Ideal.span_insert, sup_comm, this, Ideal.map_sup, Ideal.map_span, Set.image_singleton, up]

theorem coord_up (h : CoordAt 𝔤 τ) (s : Set ι) : IsRegularLocalRing (a.R ⧸ up a (.span (τ '' s))) ∧
    ∀ x, a.f x ∈ up a (.span (τ '' s)) → MemAt 𝔤 (.span (τ '' s)) (σ.π x) := by
  classical
  have := h.1
  have := FFinite.of_completeNoetherianLocal p a.R
  have := FFinite.of_completeNoetherianLocal p σ.B
  have : FFinite p σ.Λ := .of_surjective σ.π σ.onto
  refine (regular_up σ.onto a.stalk.etale (PComplete.mem_maximalIdeal p _) a.centre ((Ideal.span_mono (Set.image_subset_range τ s)).trans (ConeAux.coordAt_le h)) ?_).imp_right
    fun h x k => (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔤.primeCompl _ _ _).1 (h x k)
  rw [Ideal.map_span, Set.image_image, Set.image_eq_range]
  exact ConeAux.coord_regular (h.2.comp (Subtype.val_injective (p := (· ∈ s))))

theorem coord_not (h : CoordAt 𝔤 τ) (s : Set ι) (i : ι) (hi : i ∉ s) {x} (e : τ i = σ.π x) : a.f x ∉ up a (.span (τ '' s)) ⊔ maximalIdeal a.R ^ 2 := by
  classical
  refine not_sq (coord_up a h s).1 (by rw [← up_insert, ← e, ← Set.image_insert_eq]; exact (coord_up a h _).1) fun k => ?_
  obtain ⟨u, hu, k⟩ := (coord_up a h s).2 x k
  obtain ⟨l, l1, l2⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 k
  obtain ⟨_, _, -, ind⟩ := h
  refine hu ((IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔤) 𝔤 _).1 ?_)
  have := ind (fun k => algebraMap _ _ ((if k = i then u else 0) - l k)) (by
    simp only [← map_mul, ← map_sum]
    rw [show ∑ k, ((if k = i then u else 0) - l k) * τ k = 0 by simp [sub_mul, e, ← l2, Finsupp.linearCombination_apply, Finsupp.sum_fintype], map_zero]
    exact zero_mem _) i
  rwa [if_pos rfl, (Finsupp.mem_supported' _ _).1 l1 i hi, sub_zero] at this

end ArtinAllFields.CyclicPatchedModules.SmoothCrossing
