import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.LevelOneAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverRationals
import Gln.GaussianModel.Foundations.Ideles.Main

open Filter Topology Function NumberField IsDedekindDomain
open GaussianFoundations.Ideles (Class Place primeClass pnorm)
open SteinbergRankThree (classNorm primeUnder)
open GaussianFoundations LanglandsGroupTheory
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)
open scoped Classical

noncomputable section
open Subgroup (normalizer)
open GaussianFoundations.Motives (GalQ Qbar)
namespace GeneralLinearForms.Unique.FeedP

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {V : Subgroup G}
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_nrm (g : G) : g ∈ normalizer (V : Set G) ↔ Normalises g V := forall_congr' fun _ => Iff.comm
def cj (g : normalizer (V : Set G)) : V →ₜ* V where
  toMonoidHom := .mk' (fun v => ⟨g.1⁻¹ * v * g, (MovesP.mem ((mem_nrm _).1 g.2) _).2 v.2⟩) fun _ _ => Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
theorem normalizerConj_val (g : normalizer (V : Set G)) (v : V) : (cj g v).1 = g.1⁻¹ * v * g := rfl

variable (V) (E : Type) [Field E] [NumberField E]
def CharactersAreHeckeCharacters : Prop := ∃ (d : normalizer (V : Set G) →* Gal(E/ℚ)) (art : HCh E ≃* (V →ₜ* Circle)), Surjective d ∧ ∀ g, (d g = 1 ↔ g.1 ∈ V) ∧
  (∀ χ, art (mv (d g) χ) = (art χ).comp (cj g)) ∧
  ∀ χ, (∀ v x : V, x.1 = (g * v) ^ orderOf (d g) → art χ x = 1) → ∀ᶠ w in cofinite, back (d g) w = w → χ (primeClass w) = 1
end

theorem count {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] (k : IntermediateField F K) [FiniteDimensional F k] :
    k.fixingSubgroup.relIndex (normalizer (k.fixingSubgroup : Set Gal(K/F))) = Nat.card Gal(k/F) := by
  have m (σ : normalizer (k.fixingSubgroup : Set Gal(K/F))) (x : k) : σ.1 x ∈ k := by
    refine (InfiniteGalois.fixedField_fixingSubgroup k).le ((IntermediateField.mem_fixedField_iff _ _).2 fun τ t => ?_)
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((MovesP.mem ((mem_nrm _).1 σ.2) _).2 t) x x.2
    simpa using congrArg σ.1 this
  have (σ : normalizer (k.fixingSubgroup : Set Gal(K/F))) : ∃ r : Gal(k/F), ∀ x, (r x : K) = σ.1 x :=
    let f : k →ₐ[F] k := (σ.1.toAlgHom.comp k.val).codRestrict k.toSubalgebra (m σ)
    ⟨.ofBijective f f.bijective, fun _ => rfl⟩
  choose r hr using this
  let R : _ →* Gal(k/F) := .mk' r fun σ τ => AlgEquiv.ext fun x => Subtype.ext (by simp [hr])
  have s : Surjective R := fun δ => by
    have e (x : k) : δ.liftNormal K x = δ x := δ.liftNormal_commutes K x
    refine ⟨⟨δ.liftNormal K, fun τ => ?_⟩, AlgEquiv.ext fun x => Subtype.ext ((hr _ x).trans (e x))⟩
    simp only [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨fun h x a => ?_, fun h x a => ?_⟩
    · obtain ⟨y, b⟩ := δ.surjective ⟨x, a⟩
      obtain rfl : δ.liftNormal K y = x := (e y).trans (congrArg Subtype.val b)
      simp [h y y.2]
    · have := h _ (δ ⟨x, a⟩).2
      rw [← e] at this
      simpa using this
  have : k.fixingSubgroup.subgroupOf _ = R.ker := Subgroup.ext fun σ => by
    rw [Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h => AlgEquiv.ext fun x => Subtype.ext ((hr σ x).trans (h x x.2)), fun h x a => (hr σ ⟨x, a⟩).symm.trans (by rw [show r σ = 1 from h]; rfl)⟩
  rw [Subgroup.relIndex, this, Subgroup.index_ker, MonoidHom.range_eq_top.2 s, Subgroup.card_top]

variable {E : Type} [Field E] [NumberField E]

theorem mv_prime (δ : Gal(E/ℚ)) (χ : HCh E) : ∀ᶠ w in cofinite, mv δ χ (primeClass w) = χ (primeClass (back δ w)) := by
  obtain ⟨N, n, h⟩ := Ideles.Facts.exists_U_le_ker χ
  filter_upwards [SteinbergRankThree.eventually_classNorm_primeClass δ.toRingEquiv.toRingHom n] with w k
  obtain ⟨u, a, b⟩ := k 1 (by rw [pow_one]; exact (MovesP.pnorm_back δ w).symm)
  show χ (classNorm δ.toRingEquiv.toRingHom (primeClass w)) = _
  rw [b, pow_one, map_mul, h u a, mul_one]; rfl

theorem dict (h68 : HeckeCharacterArtinEquiv) (h69 : St_moves) (M : Model) (Λ : Labels M.N E) (c : ModelCorollaries.Statement.Claims E)
    (i : Λ.group.relIndex (normalizer (Λ.group : Set M.Z)) = Nat.card Gal(E/ℚ)) : CharactersAreHeckeCharacters Λ.group E := by
  obtain ⟨art, a⟩ := h68 M E Λ c
  obtain ⟨d, s, h⟩ := h69 M E Λ _ mem_nrm i
  refine ⟨d, art, s, fun g => ⟨(h g).1, fun χ => (a _ _).2 ?_, fun χ k => ?_⟩⟩
  · filter_upwards [(h g).2, mv_prime (d g) χ, (MovesP.tendsto_back (d g)).eventually ((a χ _).1 rfl)] with w p q r u f
    rw [q]; exact r _ ((p u f).1 _ rfl)
  · filter_upwards [(h g).2, (a χ _).1 rfl, Λ.eventually_exists] with w p r ⟨u, f⟩ e
    rw [← r u f]
    have : Subgroup.closure (Set.range fun v : Λ.group => (g.1 * v) ^ orderOf (d g)) ≤ (componentMapKernel (art χ)).map Λ.group.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨v, rfl⟩
      let v' : normalizer (Λ.group : Set M.Z) := ⟨v, Subgroup.le_normalizer v.2⟩
      have : ((g * v') ^ orderOf (d g)).1 ∈ Λ.group := (h _).1.1 (by rw [map_pow, map_mul, (h v').1.2 v.2, mul_one, pow_orderOf_eq_one])
      exact ⟨⟨_, this⟩, k v _ rfl, rfl⟩
    obtain ⟨x, m, e⟩ := this ((p u f).2 e)
    exact Subtype.ext e ▸ m

theorem complex {x : E} (h : x ^ 2 = -1) : IsTotallyComplex E := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
  have := congrArg (InfinitePlace.embedding_of_isReal r) h
  rw [map_pow, map_neg, map_one] at this
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal r x)]⟩

theorem stage (h68 : HeckeCharacterArtinEquiv) (h69 : St_moves) (c : ∀ (E : Type) [Field E] [NumberField E], ModelCorollaries.Statement.Claims E) (M : Model) :
    ∃ I : Subgroup M.Z, IsOpen (I : Set M.Z) ∧ ∀ H : Subgroup M.Z, IsOpen (H : Set M.Z) → ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      CharactersAreHeckeCharacters H E ∧ (H.Normal → IsGalois ℚ E) ∧ (H ≤ I → IsTotallyComplex E) := by
  obtain ⟨L, _, _, _, S, q, -, named⟩ := FiniteCoverTheory.Join.exists_stage M.equipped M.absolute
  have := S.ground.large
  let M' : Model := ⟨L, S.Θ, M.Z, S.E.toCover, q, S.absolute⟩
  let γ : M.Z →ₜ* GalQ := S.T.galois
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
  refine ⟨pre γ (MulAction.stabilizer _ i), (stabilizer_isOpen_of_isIntegral i).preimage γ.continuous, fun H o => ?_⟩
  have o' : IsOpen (H.map γ.toMonoidHom : Set GalQ) := γ.1.isOpenMap_of_sigmaCompact S.T.surjective γ.continuous _ o
  let k := IntermediateField.fixedField (H.map γ.toMonoidHom)
  have e : k.fixingSubgroup = H.map γ.toMonoidHom := InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ o'⟩
  have fd : FiniteDimensional ℚ k := (InfiniteGalois.isOpen_iff_finite k).1 (by rw [e]; exact o')
  have : NumberField k := {}
  obtain ⟨Λ, n⟩ := named k k (.refl _)
  have e' : H = pre γ k.fixingSubgroup := by
    rw [e]; exact (Subgroup.comap_map_eq_self fun z m => FiniteCoverTheory.FiniteCovers.out S ⟨H, o⟩ z m).symm
  have eq : Λ.group = H := by rw [e']; exact Subgroup.ext n.mem_iff
  refine ⟨k, _, this, (congrArg (CharactersAreHeckeCharacters · k) eq).mp (dict h68 h69 M' Λ (c k) ?_), fun N => (InfiniteGalois.normal_iff_isGalois k).1 (e ▸ N.map _ S.T.surjective),
    fun l => complex (x := ⟨i, (IntermediateField.mem_fixedField_iff _ _).2 ?_⟩) (Subtype.ext hi)⟩
  · show Λ.group.relIndex (normalizer (Λ.group : Set M.Z)) = _
    refine Eq.trans ?_ (count k)
    rw [eq]
    generalize k.fixingSubgroup = F at e'
    rw [e', ← Subgroup.comap_normalizer_eq_of_surjective F S.T.surjective, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective S.T.surjective]
  · rintro _ ⟨z, m, rfl⟩; exact l m

end GeneralLinearForms.Unique.FeedP
