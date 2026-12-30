import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.HalvesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.DeterminantMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
namespace ArtinSoluble.L.CharacterCase.HalfMap
open C Filter Topology IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {g : 𝔾 p} {A R G : Type} [CommRing A] [CA.IsCNL A] [PComplete p A]
  [CommRing R] [CA.IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem locDet_map {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep (B.fld K g).fixingSubgroup Unit A} (c : ρ.Cont A) {d : (Option ι → _) → A}
    (h : Gal.IsLocDet A ρ d) (j : A →+* R) [l : IsLocalHom j] : Gal.IsLocDet R (ρ.map j) (j ∘ d) := by
  obtain ⟨e⟩ : Nonempty ((B.fld K g).fixingSubgroup ≃ₜ* ↥((B.place g).D ⊓ K.toSubgroup)) := by
    let f := ((B.dec g).toMonoidHom.comp (B.fld K g).fixingSubgroup.subtype).codRestrict ((B.place g).D ⊓ K.toSubgroup) fun s => ⟨B.mem_D.2 ⟨s, rfl⟩, (B.loc K g s).2⟩
    let e := MulEquiv.ofBijective f ⟨fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)),
      fun x => (B.mem_D.1 x.2.1).elim fun s e => ⟨⟨s, (B.fixingSubgroup_fld K g).ge (show B.dec g s ∈ K.toSubgroup from e ▸ x.2.2)⟩, Subtype.ext e⟩⟩
    have : CompactSpace (B.fld K g).fixingSubgroup := isCompact_iff_compactSpace.1 (B.fld K g).fixingSubgroup_isClosed.isCompact
    have c : Continuous e.toEquiv := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _
    exact ⟨e, c, c.continuous_symm_of_equiv_compact_to_t2⟩
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap A R) := l
  obtain ⟨n, _, _, D, u, Q, k⟩ := h.base_local R
  refine ⟨n, _, _, D, u, fun M _ m m' t => ?_, k⟩
  obtain rfl : m = m' := Module.ext' _ _ fun r x => by simpa only [smul_eq_mul, mul_one, m.one_smul] using t.1 r 1 x
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  convert Q M using 1
  exact Set.ext fun h => ⟨fun a => ⟨a.mul, ((DetMap.isCont_of (A := A) (h := h ∘ e.symm) (MonoidHom.comp (ρ.map j) e.symm.toMonoidHom)
    (fun x y => ((c x y).map (Algebra.linearMap A R)).comp e.symm.continuous) ⟨fun x y => (congrArg h (map_mul e.symm x y)).trans (a.mul _ _),
      a.cont.comp e.symm.continuous, nofun⟩).comp e.continuous).congr fun g => congrArg h (e.symm_apply_apply g), nofun⟩,
    fun a => ⟨a.mul, a.cont.extend (IsCont.jacobson_le _), nofun⟩⟩

theorem map_mem_cocycleFam_map {H : Type} [Group H] [TopologicalSpace H] {ρ : MatRep H Unit A} {z : H → A} (h : (fun g _ => z g) ∈ ρ.cocycleFam A ∅ A)
    (j : A →+* R) [l : IsLocalHom j] : (fun g _ => j (z g)) ∈ (ρ.map j).cocycleFam R ∅ R := by
  refine ⟨fun x y => funext fun i => by simpa [Matrix.mulVec] using congrArg j (congrFun (h.mul x y) i), ?_, nofun⟩
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap A R) := l
  exact (h.cont.map ((Algebra.linearMap A R).compLeft Unit)).extend (IsCont.jacobson_le _)

theorem exists_spec {Fr : Blk.Frame (B.fld K g)} {D : Blk.Bd Fr} {E : Edge p G} {π} {j : Blk.Unr p →+* A} (H : Halves D E π j) (f : A →+* R)
    [IsLocalHom f] : ∃ H' : Halves D E π (f.comp j), ∀ σ, H'.c σ = (H.c σ).mapRange (E.spec f) (map_zero _) := by
  classical
  have : CA.IsCNL (Iwasawa A G) := {}
  have : CA.IsCNL (Iwasawa R G) := {}
  have un : (locUniv A π).map (mapCoeff G f) = locUniv R π := MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [locUniv]
  have X := (E.extends_spec f).eq
  obtain ⟨d, loc, e, he⟩ := H.det
  have c : IsCont (Iwasawa A G) fun g => (univChar A G g).1 := isCont_char_iff.2 fun n => by
    obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p A) n
    rw [Iwasawa.maximalIdeal_eq]; exact mem_of_superset U.mem_nhds_one hU
  refine ⟨⟨H.n, fun l g => mapCoeff G f (H.z l g), fun σ l => E.spec f (H.m σ l),
    fun σ => (H.c σ).mapRange (E.spec f) (map_zero _), fun l => un ▸ map_mem_cocycleFam_map (H.memCocycleFam l) _,
    fun σ l => Edge.isOver_map _ _ (H.over_m σ l), fun σ g => ?_, fun σ g m => ?_, fun σ τ => ?_,
    ⟨mapCoeff G f ∘ d, un ▸ locDet_map (fun _ _ => (c.comp π.continuous).congr fun g => by simp [locUniv]) loc _,
      Units.map (mapCoeff G f).toMonoidHom e, fun g => ?_⟩, fun F _ _ _ _ ι pt hj => ?_⟩, fun _ => rfl⟩
  · rw [Finsupp.mapRange_apply]; exact Edge.isOver_map _ _ (H.over_c σ g)
  · exact H.comm σ g (Finsupp.support_mapRange m)
  · simpa [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum] using congrArg (E.spec f) (H.dual σ τ)
  · refine Eq.trans ?_ ((congrArg (E.spec f) (he g)).trans (by simp))
    rw [Gal.map_app]; exact congrArg₂ _ (funext fun _ => (X _).symm) (funext fun a => by cases a <;> simp)
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) F
  filter_upwards [H.val F _ (pt.comp f) hj, eventually_all.2 fun σ => eventually_all.2 fun l => E.val_spec (C := F) pt f (H.over_m σ l)] with χ a b
  simpa only [b, ev_mapCoeff (p := p)] using a

theorem isGal_map {S : Set (Place p)} (hS : IsLevel K.toSubgroup S) {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ} (un : Z.UnrOut S ω) {s : K.toSubgroup →* ℤˣ}
    (e : ∀ g, (ω g : ℤ_[p]) = (s g : ℤ)) {ι : Type} [Fintype ι] [DecidableEq ι] {w} {Δ : (ι → 𝔾 p) → Iwasawa A (Cl K.toSubgroup S)}
    (h : Gal.IsGal (Iwasawa A (Cl K.toSubgroup S)) (.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * universalChar A K.toSubgroup S)) S (S \ pPlaces p) w Δ)
    (f : A →+* R) [IsLocalHom f] : Gal.IsGal (Iwasawa R (Cl K.toSubgroup S))
      (.ofChar ((Units.map (Int.castRingHom _).toMonoidHom).comp s * universalChar R K.toSubgroup S)) S (S \ pPlaces p) w (mapCoeff _ f ∘ Δ) := by
  have := System.zpFinite hS
  have : CA.IsCNL (Iwasawa A (Cl K.toSubgroup S)) := {}
  have : CA.IsCNL (Iwasawa R (Cl K.toSubgroup S)) := {}
  have i : Function.Injective fun u : ℤˣ => ((u : ℤ) : ℤ_[p]) := Int.cast_injective.comp Units.val_injective
  have lc : IsLocallyConstant s := (IsLocallyConstant.iff_continuous _).2 ((continuous_of_discreteTopology.isClosedEmbedding i).continuous_iff.2
    ((Units.continuous_val.comp ω.continuous).congr e))
  have r := (isRep_universalChar A hS).twist (χ := (Units.map (Int.castRingHom (Iwasawa A (Cl K.toSubgroup S))).toMonoidHom).comp s)
    (.of_isLocallyConstant (lc.comp fun u => ((u : ℤ) : Iwasawa A (Cl K.toSubgroup S))))
    fun g ⟨w, hw, hg⟩ => by simp [show s g = 1 from i (by simp [← e, un w hw g hg])]
  convert h.map (A' := Iwasawa R (Cl K.toSubgroup S)) hS.1 (fun g m w h => ⟨hS.1.1 g m w h.1, by simpa [pPlaces] using h.2⟩)
    (by convert r using 1; exact MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp)
    (mapCoeff _ f) (mapCoeff _ f) fun _ => rfl using 1
  exact MonoidHom.ext fun _ => Matrix.ext fun _ _ => by simp [universalChar]

theorem app_spec {ι H : Type} [Fintype ι] [DecidableEq ι] (E : Edge p G) (f : A →+* R) [IsLocalHom f] (Δ : (ι → H) → Iwasawa A G) {J : ι → Type}
    (e : ∀ i, J i → H) (c : ∀ i, J i →₀ E.𝔸 A) :
    Gal.app (algebraMap _ _ ∘ mapCoeff G f ∘ Δ) (fun i => ((c i).mapRange (E.spec f) (map_zero _)).mapDomain (e i)) =
      E.spec f (Gal.app (algebraMap _ _ ∘ Δ) fun i => (c i).mapDomain (e i)) := by
  simp only [Gal.map_app, Function.comp_def, (E.extends_spec f).eq, Finsupp.mapDomain_mapRange _ _ _ _ (E.spec f).map_add]

end ArtinSoluble.L.CharacterCase.HalfMap
