import Gln.ArtinConjecture.SolubleLayers.Main.Layers.AbsoluteGaloisGroup
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem isLayer_iff {k : DworkFamily.St.Fld} [NumberField k] (e : F ≃+* k) : IsLayer F ↔ Layer k := by
  constructor
  · intro h
    have g := LayerGaloisTheory.grp h ((algebraMap k CharactersWithLocalConditions.Qb).comp e.toRingHom)
    rw [LayerGaloisTheory.im_eq e] at g
    obtain ⟨F₀, N, nf, -, r⟩ := g.exists_field
    exact ⟨F₀, N, nf, r⟩
  · rintro ⟨F₀, N, nf, tr, le, s, g⟩
    obtain ⟨nf', a, b, c, t, g, -, s⟩ := LayerGaloisTheory.exists_alg e le s g
    exact ⟨F₀, N, _, nf, _, nf', a, b, c, .of_algebraMap_eq' t, tr, g, s⟩

variable (K) in
theorem IsLayer.mid {N : Type} [Field N] [NumberField N] [Algebra K N] [Algebra F N] [IsScalarTower F K N] [IsGalois F N] (h : IsLayer F)
    (s : Group.IsSolvable Gal(N/F)) : IsLayer K := by
  obtain ⟨j, -⟩ := LayerGaloisTheory.exists_ext N (algebraMap ℚ CharactersWithLocalConditions.Qb)
  obtain ⟨m, hm⟩ := (LayerGaloisTheory.dict F j).2.1 s
  obtain ⟨F₀, M, nf, -, r⟩ := ((LayerGaloisTheory.grp h _).step (by rw [IsScalarTower.algebraMap_eq F K N, ← RingHom.comp_assoc]; exact LayerGaloisTheory.im_le _ _)
    (hm.trans (LayerGaloisTheory.gal_anti (LayerGaloisTheory.im_le j (algebraMap K N))))).exists_field
  exact (isLayer_iff (LayerGaloisTheory.toIm (j.comp (algebraMap K N)))).2 ⟨F₀, M, nf, r⟩

theorem LayerGaloisTheory.up {k l : DworkFamily.St.Fld} [NumberField k] [NumberField l] {n} (h : Layer k) (le : k ≤ l) (s : SolubleTowers.InductionAlongTowers.dS (CharactersWithLocalConditions.Gal k) n ≤ CharactersWithLocalConditions.Gal l) : Layer l := by
  obtain ⟨F₀, N, nf, tr, l₀, ⟨a, _, _, b⟩, g⟩ := h
  obtain ⟨m, hm⟩ := SolubleTowers.InductionAlongTowers.exists_dS_le_of_isSolvable_quotient _ _ b
  obtain ⟨F₀, M, nf, -, r⟩ := (LayerGaloisTheory.Grp.step ⟨F₀, nf, tr, l₀, _, m, hm, LayerGaloisTheory.gal_anti a, fun x hx => Subgroup.map_le_iff_le_comap.2 (g.2 x hx)⟩ le s).exists_field
  exact ⟨F₀, M, nf, r⟩

theorem LayerGaloisTheory.cyc {k l : DworkFamily.St.Fld} [NumberField k] [NumberField l] {d s σ η} (h : Layer k) (C : AutomorphicRepresentationsGL.CycExt k l d s σ η) : Layer l := by
  obtain ⟨ξ, e, -⟩ := C.hom
  refine LayerGaloisTheory.up (n := 1) h C.le ?_
  rw [SolubleTowers.InductionAlongTowers.dS_eq_map_derivedSeries, Subgroup.map_le_iff_le_comap]
  exact fun g hg => (e g).1 (Abelianization.commutator_subset_ker ξ hg)

variable (F K) in
theorem IsLayer.of_galois [IsTotallyReal F] [IsGalois F K] : IsLayer K :=
  ⟨F, K, _, ‹_›, _, ‹_›, ‹_›, Algebra.id K, ‹_›, inferInstance, ‹_›, ‹_›, inferInstance⟩

variable (K) in
theorem IsLayer.step [IsGalois F K] (h : IsLayer F) (s : Group.IsSolvable Gal(K/F)) : IsLayer K := h.mid K s

theorem IsLayer.exists_complex (h : IsLayer F) :
    ∃ (F₀ N : Type) (_ : Field F₀) (_ : NumberField F₀) (_ : Field N) (_ : NumberField N) (_ : Algebra F N) (_ : Algebra F₀ N),
      IsTotallyReal F₀ ∧ IsTotallyComplex N ∧ IsGalois F₀ N ∧ IsGalois F N ∧ Group.IsSolvable Gal(N/F) := by
  obtain ⟨j, -⟩ := LayerGaloisTheory.exists_ext F (algebraMap ℚ CharactersWithLocalConditions.Qb)
  obtain ⟨F₀, N, nf, tc, tr, le, s, g⟩ := (LayerGaloisTheory.grp h j).exists_field
  obtain ⟨nf', _, b, c, -, r⟩ := LayerGaloisTheory.exists_alg (LayerGaloisTheory.toIm j) le s g
  exact ⟨F₀, N, _, nf, _, nf', b, c, tr, tc, r⟩

end ArtinSoluble.Main.Wide
