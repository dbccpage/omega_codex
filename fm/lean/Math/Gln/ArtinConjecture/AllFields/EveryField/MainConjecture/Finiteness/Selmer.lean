import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.MemberSystems
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa Filter
variable {p : ℕ} [Fact p.Prime] {R A C G H ι : Type} [CommRing R] [IsCNL R] [CommRing A] [CommRing C] [CommGroup G] [TopologicalSpace G]

theorem exists_glue {O : ι → Type} [Finite ι] [∀ a, CommRing (O a)] [∀ a, IsCNL (O a)] (m : ∀ a, R →+* O a) [∀ a, IsLocalHom (m a)]
    (inj : ∀ r, (∀ a, m a r = 0) → r = 0) (top : ∀ e : ℕ, ∃ l : ℕ, ∀ r, (∀ a, m a r ∈ maximalIdeal _ ^ l) → r ∈ maximalIdeal R ^ e)
    (Θ : ∀ a, 𝔸 (O a) G) (h : ∀ U g k, ∃ r, ∀ a, m a r = co (Θ a) U g k) : ∃ θ, ∀ a, measureRingMap (m a) θ = Θ a := by
  classical
  have inj' {x y : 𝕆 R} (e : ∀ a, 𝕆.map (m a) x = 𝕆.map (m a) y) : x = y := 𝕆.ext fun k => sub_eq_zero.1 (inj _ fun a => by
    rw [map_sub, ← 𝕆.coeff_map, ← 𝕆.coeff_map, e, sub_self])
  have k (U) : ∀ g, ∃ x, ∀ a, 𝕆.map (m a) x = (proj U (Θ a)).coeff g := QuotientGroup.mk_surjective.forall.2 fun g => by
    choose r hr using h U g
    obtain ⟨x, e⟩ := (𝕆.exists_iff (c := r)).2 fun e => (top e).elim fun l h =>
      (eventually_all.2 fun a => 𝕆.exists_iff.1 ⟨_, fun k => (hr k a).symm⟩ l).mono fun k => h _
    exact ⟨x, fun a => 𝕆.ext fun k => by rw [𝕆.coeff_map, e, hr, co]⟩
  choose x hx using k
  have k (U) : ∃ y, ∀ a, MonoidAlgebra.mapRingHom _ (𝕆.map (m a)) y = proj U (Θ a) :=
    ⟨.ofCoeff (.ofSupportFinite (x U) ((Set.finite_iUnion fun a => (proj U (Θ a)).coeff.support.finite_toSet).subset fun g ne => by
      simpa [hx] using mt inj' ne)), fun a => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => by simp [Finsupp.ofSupportFinite_coe, hx])⟩
  choose y hy using k
  have tr (U V) (l : U ≤ V) : transition _ l (y U) = y V := MonoidAlgebra.coeff_injective <| Finsupp.ext fun g => inj' fun a => by
    have : MonoidAlgebra.mapRingHom _ (𝕆.map (m a)) (transition _ l (y U)) = MonoidAlgebra.mapRingHom _ (𝕆.map (m a)) (y V) := by
      rw [hy, ← transition_proj l, ← hy]
      exact RingHom.congr_fun (MonoidAlgebra.mapRingHom_comp_mapDomainRingHom _ _) _
    simpa using congrArg (·.coeff g) this
  obtain ⟨θ, e⟩ : ∃ θ, ∀ U, proj U θ = y U := ⟨⟨y, tr⟩, fun _ => rfl⟩
  exact ⟨θ, fun a => ext_coeff fun U g => by rw [measureRingMap, coeff_proj_mapCoeff, e, ← hy]; simp⟩

variable [PComplete p R] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

section
variable {χ : G →* Rˣ} (one : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R)
include one

theorem small_tw [IsCNL A] [PComplete p A] [Algebra R A] (l : ∀ a ∈ maximalIdeal R, algebraMap R A a ∈ maximalIdeal A) :
    Pt.Small p ((Units.map (algebraMap R (Iwasawa A G)).toMonoidHom).comp χ * univChar A G) :=
  ⟨maximalIdeal _, inferInstance, fun h => PComplete.mem_maximalIdeal p A (by simpa using h.map (aug A G)), fun g h =>
    l _ (one g) (by simpa [IsScalarTower.algebraMap_apply R A (Iwasawa A G)] using h.map (aug A G))⟩

theorem small_tw' : Pt.Small p ((Units.map (algebraMap R (𝔸 R G)).toMonoidHom).comp χ * univChar _ G : G →* _) :=
  small_tw one fun _ h => 𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ h)

theorem tw_inc {u} (h : IsUnit u) : ∃ v, IsUnit v ∧ tw χ (inc R G u) = inc R G v := by
  have : IsCNL (PowerSeries R) := {}
  have s : Pt.Small p ((Units.map (algebraMap R (𝕀 R G)).toMonoidHom).comp χ * univChar _ G : G →* _) :=
    small_tw one fun a m h => m (by simpa using h.map PowerSeries.constantCoeff)
  refine ⟨_, h.map (Pt.ofChr (algebraMap _ (𝕀 R G)) ((Units.map (algebraMap R (𝕀 R G)).toMonoidHom).comp χ * univChar _ G)), ?_⟩
  rw [tw, inc, Pt.ofChr_mapCoeff, ← RingHom.comp_apply]
  refine RingHom.congr_fun (Pt.ofChr_eq _ (small_tw' one) (by simp) fun g => ?_).symm u
  rw [RingHom.comp_apply, Pt.ofChr_of _ s]
  simp [IsScalarTower.algebraMap_apply R (PowerSeries R) (𝕀 R G), IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R G)]

theorem tw_push (φ : H →ₜ* G) (b) : tw χ (push _ φ b) = push _ φ (tw (χ.comp φ.toMonoidHom) b) := by
  refine RingHom.congr_fun (g := (push (𝕆 R) φ).toRingHom.comp (tw _)) ((Pt.ofChr_pull (φ := φ) (ι := algebraMap (𝕆 R) (𝔸 R G)) (small_tw' one)).trans
    (Pt.ofChr_eq _ (by exact (small_tw' one).comp φ) (by simp [tw]) fun g => ?_).symm) b
  rw [RingHom.comp_apply, tw, Pt.ofChr_of _ (small_tw' (χ := χ.comp _) fun _ => one _)]
  simp [IsScalarTower.algebraMap_apply R (𝕆 R) (𝔸 R _)]
end

variable {E : ImagQuad p} {F : Fld E} {B : L.Base p} [B.Over F.G] {t : Bool} {j : L.Blk.Unr p →+* R} [Fintype ι] [DecidableEq ι] {X : F.Lev} {x : MatRep F.G ι R}

structure Diag (x : MatRep F.G ι R) (χ : ι → F.G →* Rˣ) : Prop where
  has : ∀ i, (Gal.wildLev F).Has (χ i)
  const : ∀ i, IsLocallyConstant (χ i)
  unr : ∀ i, ∀ g ∈ inertiaOff F.G (pPlaces p), χ i g = 1
  one : ∀ i g, (χ i g).1 - 1 ∈ maximalIdeal R
  triv : ∀ w ∈ pPlaces p, ∀ g : F.G, ↑g ∈ w.D → x g = 1 ∧ ∀ i, χ i g = 1
  roots : ∀ g, (x g).charpoly = ∏ i, (.X - .C (χ i g).1)

theorem wild_le (S : F.Lev) : Gal.wildLev F ≤ S := fun _ h => S.isLevel.pPlaces_subset h

theorem small_char (ne : (tames X).Nonempty) (y : MatRep F.G Unit R) (c : IsLocallyConstant (y · () ())) (unr : ∀ g ∈ inertiaOff F.G (pPlaces p), y g () () = 1)
    (one : ∀ g, y g () () - 1 ∈ maximalIdeal R) : Small X y :=
  ⟨⟨PComplete.mem_maximalIdeal p R, fun _ _ => isCont_self_iff.2 fun _ g => (c.eventually_eq g).mono fun _ e => by rw [sub_eq_zero.2 e]; exact zero_mem _,
    fun g ⟨w, a, b⟩ => Matrix.ext fun _ _ => unr g ⟨w, fun h => a (wild_le X h), b⟩⟩, fun g _ _ => one g, ne⟩

theorem Diag.isSelmer {χ} (d : Diag x χ) (hx : Small X x) {θ} (h : IsSelmer B t j X X (1 : MatRep F.G Unit R) θ) {κ} (hκ : IsUnit κ) :
    IsSelmer B t j X X x fun S => glob (Gal.wildLev F) S κ * ∏ i, tw (S.desc (χ i)) (θ S) := by
  obtain ⟨b, ub, h⟩ := h
  obtain ⟨c, uc, k⟩ := Xi_prod B t j hx le_rfl χ (fun i => by
    have e (g) : MatRep.ofChar (χ i) g () () = χ i g := by simp [MatRep.ofChar]
    refine small_char hx.tame _ ?_ ?_ ?_ <;> simp only [e, Units.val_eq_one]
    exacts [(d.const i).comp Units.val, d.unr i, d.one i]) d.triv d.roots
  have desc (S : F.Lev) (i g) : S.desc (χ i) (S.toCl g) = χ i g := S.desc_toCl ((d.has i).mono (wild_le S)) g
  refine ⟨_, ((hκ.map (push _ ((Gal.wildLev F).mapH X le_rfl))).mul (IsUnit.prod_univ_iff.2 fun i => ub.map (tw ((X.desc (χ i)).comp X.art.toMonoidHom)))).mul uc, fun S m => ?_⟩
  obtain ⟨u, uu, h⟩ := h S m
  obtain ⟨v, uv, k⟩ := k S m.le
  have one (i) : ∀ g, (S.desc (χ i) g).1 - 1 ∈ maximalIdeal R := by
    refine (show Function.Surjective S.toCl from Quot.mk_surjective).forall.2 fun g => ?_
    rw [desc]; exact d.one i g
  choose w uw ew using fun i => tw_inc (one i) uu
  have eb (i) : tw (S.desc (χ i)) (glob X S b) = glob X S (tw ((X.desc (χ i)).comp X.art.toMonoidHom) b) :=
    (tw_push (one i) _ b).trans (congrArg (fun χ => glob X S (tw χ b)) (X.hom_ext fun w hw a ha => by
      change S.desc _ (S.art (X.mapH S le_rfl _)) = X.desc _ (X.art _)
      rw [X.levelNormHom_loc S le_rfl hw ha.2, S.artin_loc (m.le hw) ⟨a, ha.2⟩ ha.1, X.artin_loc hw ⟨a, ha.2⟩ ha.1, desc, desc]))
  have eκ : glob X S (push _ ((Gal.wildLev F).mapH X le_rfl) κ) = glob _ S κ :=
    (push_push ..).trans (congrArg (push _ · κ) (ContinuousMonoidHom.ext fun a => congrArg S.art (by
      apply Fld.Lev.levelNormHom_levelNormHom; exact fun _ h => wild_le X h.1)))
  refine ⟨_, (IsUnit.prod_univ_iff.2 uw).mul uv, ?_⟩
  simp only [h, map_mul, map_prod, Finset.prod_mul_distrib, k, ew, eb, eκ]; ring

end ArtinAllFields.EF.MC.TupleFiniteness
