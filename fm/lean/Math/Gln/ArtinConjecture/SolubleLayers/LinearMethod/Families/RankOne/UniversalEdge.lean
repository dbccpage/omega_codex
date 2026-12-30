import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.HalvesCoefficientChange
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter Topology IsLocalRing Iwasawa HalfMap
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {g : 𝔾 p} {A R G G' : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]
  [CommRing R] [CA.IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']

theorem HalfMap.exists_univ {F : PField p} [FiniteDimensional ℚ_[p] F] (hp : p ≠ 2) (mu : ∃ ζ : F, IsPrimitiveRoot ζ p) {E₀ : Edge p G}
    {π₀ : F.fixingSubgroup →ₜ* G} (h : Blk.IsLocal E₀ (onUnits π₀)) :
    ∃ (𝒢 : Type) (_ : CommGroup 𝒢) (_ : TopologicalSpace 𝒢) (_ : IsFiniteZpModule p 𝒢) (E : Edge p 𝒢) (gal : F.fixingSubgroup →ₜ* 𝒢),
      Function.Surjective gal ∧ Blk.IsLocal E (onUnits gal) ∧ ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E' : Edge p G) π,
        Blk.IsLocal E' (onUnits π) → ∃ φ, E.IsHom E' φ ∧ φ.comp gal = π := by
  obtain ⟨𝒢, _, _, _, ⟨A : Rec.Ab F 𝒢⟩⟩ := Rec.exists_ab (K := F) hp mu
  obtain ⟨φ₀, rfl⟩ := A.gal_univ G π₀
  have := Vec.CoefficientExtension₂.zpFinite p F
  have ⟨e, k⟩ := h
  refine ⟨𝒢, _, _, ‹_›, .of (E₀.ℓ.comp φ₀) ((onUnits A.gal).toMonoidHom.comp (Vec.CoefficientExtension₂.U F).subtype).range
    (.subgroup _ (isCompact_range (X := Vec.CoefficientExtension₂.U F) ((onUnits A.gal).continuous.comp continuous_subtype_val)).isClosed) ⟨_, ⟨⟨Blk.StrictBoundaryNorm.gen F, Blk.StrictBoundaryNorm.gen_lt⟩, rfl⟩, h.gen_ne⟩,
    A.gal, A.gal_surj, ⟨e, fun u m => ⟨⟨⟨u, m⟩, rfl⟩, (k u m).2⟩⟩, fun G _ _ _ E' π l => ?_⟩
  obtain ⟨φ, rfl⟩ := A.gal_univ G π
  refine ⟨φ, ⟨?_, ?_⟩, rfl⟩ <;> rintro _ ⟨u, rfl⟩
  · exact l.mem u.2
  · rw [← toAdd_eq_zero, ← toAdd_eq_zero]
    exact norm_eq_zero.symm.trans (((l.norm_ℓ u.2).trans (h.norm_ℓ u.2).symm).congr_left.trans norm_eq_zero)

variable {Fr : Blk.Frame (B.fld K g)} {D : Blk.Bd Fr} {E : Edge p G} {E' : Edge p G'} {φ : G →ₜ* G'} {j : Blk.Unr p →+* A}

theorem HalfMap.exists_push {π} (H : Halves D E π j) (h : E.IsHom E' φ) (f : A →+* R) [IsLocalHom f] {π'} (eq : φ.comp π = π') :
    ∃ H' : Halves D E' π' (f.comp j), ∀ σ, H'.c σ = (H.c σ).mapRange (Edge.map h f) (map_zero _) := by
  classical
  subst eq
  have : CA.IsCNL (Iwasawa A G) := {}
  have : CA.IsCNL (Iwasawa R G') := {}
  obtain ⟨k, _, hk⟩ : ∃ k : Iwasawa A G →+* Iwasawa R G', IsLocalHom k ∧ ∀ a, k a = push R φ (mapCoeff G f a) :=
    ⟨(push R φ).toRingHom.comp (mapCoeff G f), ⟨fun a u => .of_map (mapCoeff G f) _ (.of_map (push R φ) _ u)⟩, fun _ => rfl⟩
  have un : (locUniv A π).map k = locUniv R (φ.comp π) := MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [locUniv, hk]
  obtain ⟨d, loc, e, he⟩ := H.det
  have c : IsCont (Iwasawa A G) fun g => (univChar A G g).1 := isCont_char_iff.2 fun n => by
    obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p A) n
    rw [Iwasawa.maximalIdeal_eq]; exact mem_of_superset U.mem_nhds_one hU
  refine ⟨⟨H.n, fun l g => k (H.z l g), fun σ l => Edge.map h f (H.m σ l),
    fun σ => (H.c σ).mapRange (Edge.map h f) (map_zero _), fun l => un ▸ map_mem_cocycleFam_map (H.memCocycleFam l) _,
    fun σ l => Edge.isOver_map _ _ (H.over_m σ l), fun σ g => ?_, fun σ g m => ?_, fun σ τ => ?_,
    ⟨k ∘ d, un ▸ locDet_map (fun _ _ => (c.comp π.continuous).congr fun g => by simp [locUniv]) loc _,
      Units.map k.toMonoidHom e, fun g => ?_⟩, fun F _ _ _ _ ι pt hj => ?_⟩, fun _ => rfl⟩
  · rw [Finsupp.mapRange_apply]; exact Edge.isOver_map _ _ (H.over_c σ g)
  · exact H.comm σ g (Finsupp.support_mapRange m)
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, hk] using congrArg (Edge.map h f) (H.dual σ τ)
  · refine Eq.trans ?_ ((congrArg (Edge.map h f) (he g)).trans (by simp [hk]))
    rw [Gal.map_app]; exact congrArg₂ _ (funext fun _ => by simp [hk]) (funext fun a => by cases a <;> simp)
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) F
  filter_upwards [(h.tendsto F).eventually (H.val F _ (pt.comp f) hj),
    eventually_all.2 fun σ => eventually_all.2 fun l => E.val_map (C := F) pt h f (H.over_m σ l)] with χ a b δ e
  simpa only [b, hk, pt.ev_push (p := p), ev_mapCoeff (p := p)] using a δ e

variable (B K g) in
theorem HalfMap.exists_equiv : ∃ e : (B.fld K g).fixingSubgroup ≃ₜ* ↥((B.place g).D ⊓ K.toSubgroup), ∀ s, (e s).1 = B.dec g s := by
  let f := ((B.dec g).toMonoidHom.comp (B.fld K g).fixingSubgroup.subtype).codRestrict ((B.place g).D ⊓ K.toSubgroup) fun s => ⟨B.mem_D.2 ⟨s, rfl⟩, (B.loc K g s).2⟩
  let e := MulEquiv.ofBijective f ⟨fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)),
    fun x => (B.mem_D.1 x.2.1).elim fun s e => ⟨⟨s, (B.fixingSubgroup_fld K g).ge (show B.dec g s ∈ K.toSubgroup from e ▸ x.2.2)⟩, Subtype.ext e⟩⟩
  have : CompactSpace (B.fld K g).fixingSubgroup := isCompact_iff_compactSpace.1 (B.fld K g).fixingSubgroup_isClosed.isCompact
  have c : Continuous e.toEquiv := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

variable {κ : Type} [CommRing κ] {π : (B.fld K g).fixingSubgroup →ₜ* G} (H : Halves D E π j) (f : E.𝔸 A →+* κ) (ρ : MatRep K.toSubgroup Unit κ)

theorem HalfMap.evalChainOnCocycle_eq {X R : Type} [CommRing R] {U : Subgroup (𝔾 p)} {d : X → 𝔾 p} (e : X → U) (he : ∀ s, (e s).1 = d s) (f : R →+* κ) (c : X →₀ R) (h) :
    Gal.evalChainOnCocycle ((c.mapDomain d).mapRange f f.map_zero) h = c.sum fun s a => f a * h (e s) () := by
  rw [← Finsupp.mapDomain_mapRange _ _ _ _ f.map_add, Gal.evalChainOnCocycle, Gal.val, Finsupp.linearCombination_mapDomain]
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, ← he, Lines.inK]

theorem HalfMap.isCycle (σ) : Gal.IsCycle ρ (B.place g).D (((H.c σ).mapDomain fun s => B.dec g s.1).mapRange f f.map_zero) := by
  classical
  refine ⟨fun x m => ?_, (evalChainOnCocycle_eq (B.loc K g) (fun _ => rfl) ..).trans (Finset.sum_eq_zero fun s m => mul_eq_zero_of_right _ ?_)⟩
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_mapRange m))
    exact ⟨B.mem_D.2 ⟨s, rfl⟩, (B.loc K g s).2⟩
  · have : (ρ (B.loc K g s)).det = 1 :=
      congrArg Units.val (Abelianization.commutator_subset_ker ((Matrix.detMonoidHom.comp ρ).comp (B.loc K g).toMonoidHom).toHomUnits (H.comm σ s m))
    simpa [cobd, Matrix.mulVec, sub_eq_zero] using this

theorem HalfMap.exists_dual [Algebra (Iwasawa A G) κ] (hf : ∀ a : Iwasawa A G, f (algebraMap _ _ a) = algebraMap _ _ a)
    (hρ : ∀ s, ρ (B.loc K g s) () () = algebraMap _ _ (Iwasawa.of A (π s))) (τ) : ∃ h ∈ ρ.localOneCocycles (Iwasawa A G) (B.place g),
      ∀ σ, Gal.evalChainOnCocycle (((H.c σ).mapDomain fun s => B.dec g s.1).mapRange f f.map_zero) h = open Classical in if σ = τ then 1 else 0 := by
  obtain ⟨e, he⟩ := exists_equiv B K g
  refine ⟨∑ l, f (H.m τ l) • fun x (_ : Unit) => algebraMap _ κ (H.z l (e.symm x)), sum_mem fun l _ => Submodule.smul_mem _ _
    ⟨fun x y => funext fun i => ?_, ((H.memCocycleFam l).cont.map ((Algebra.linearMap _ κ).compLeft Unit)).comp e.symm.continuous, nofun⟩, fun σ => ?_⟩
  · obtain ⟨s, rfl⟩ := EquivLike.surjective e x
    have : ρ.loc (B.place g) (e s) () () = _ := (congrArg (ρ · () ()) (Subtype.ext (he s))).trans (hρ s)
    change _ = _ + ∑ i : Unit, ρ.loc (B.place g) (e s) () () * _
    rw [this]
    simpa [Matrix.mulVec, locUniv] using congrArg (algebraMap _ κ) (congrFun ((H.memCocycleFam l).mul s (e.symm y)) i)
  · rw [evalChainOnCocycle_eq e he, ← f.map_one, ← f.map_zero, ← apply_ite, ← H.dual]
    simp only [Gal.val_eq, Finsupp.sum, Finset.sum_apply, Finset.mul_sum, map_sum]
    rw [Finset.sum_comm]
    simp [hf, mul_left_comm]

end ArtinSoluble.L.CharacterCase
