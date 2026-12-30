import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
noncomputable section
namespace ArtinSoluble.L.Lead
open Iwasawa Function
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T U : Lev K} {Z Z' : Set (Place p)}

instance (S : Lev K) : IsFiniteZpModule p (Cl K.toSubgroup S.S) := System.zpFinite S.level

theorem lev_ext (h : S.S = T.S) : S = T := by cases S; cases T; congr

abbrev add (S : Lev K) (h : IsPrimeSet K.toSubgroup Z) : Lev K := ⟨S.S ∪ Z, S.level.union h⟩

theorem ps (T S : Lev K) : IsPrimeSet K.toSubgroup (T.S \ S.S) := T.level.toIsPrimeSet.diff S.level.stable

variable (K) in
structure Groups where
  G : Lev K → Type
  [grp : ∀ S, CommGroup (G S)]
  [top : ∀ S, TopologicalSpace (G S)]
  [fin : ∀ S, IsFiniteZpModule p (G S)]
  π : ∀ S : Lev K, Cl K.toSubgroup S.S →ₜ* G S
  surj : ∀ S, Surjective (π S)
  low : ∀ {S T : Lev K}, S.S ⊆ T.S → G T →ₜ* G S
  low_π : ∀ {S T : Lev K} (h : S.S ⊆ T.S) g, low h (π T g) = π S (Cl.map le_rfl h g)
  lift : ∀ (S : Lev K) (H : Type) [CommGroup H] [TopologicalSpace H] [T1Space H], ((∀ S, IsMulTorsionFree (G S)) → IsMulTorsionFree H) →
    ∀ f : Cl K.toSubgroup S.S →ₜ* H, ∃ F : G S →ₜ* H, ∀ g, F (π S g) = f g

attribute [instance] Groups.grp Groups.top Groups.fin

variable (K) in
def full : Groups K where
  G S := Cl K.toSubgroup S.S
  π _ := .id _
  surj _ := surjective_id
  low h := Cl.map le_rfl h
  low_π _ _ := rfl
  lift _ _ _ _ _ _ f := ⟨f, fun _ => rfl⟩

variable (K) in
def tori : Groups K where
  G S := Torus K.toSubgroup S.S
  π _ := Torus.ofCl _ _
  surj _ := QuotientGroup.mk_surjective
  low h := Torus.map (Cl.map le_rfl h)
  low_π _ _ := rfl
  lift _ _ _ _ _ h f := have := h fun _ => inferInstance; ⟨Torus.lift f, fun _ => rfl⟩

section Edge
variable {G G' G'' A A' R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
  [CommGroup G''] [TopologicalSpace G''] [IsFiniteZpModule p G''] {E : Edge p G} {E' : Edge p G'} {E'' : Edge p G''}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [CommRing R]

theorem isHom_of (B : Base p) {L : LimitField p} (le : L ≤ K) {π : L.toSubgroup →ₜ* G} {π' : K.toSubgroup →ₜ* G'} [B.HasEll π] [B.HasEll π']
    (f : G →ₜ* G') (h : ∀ w ∈ pPlaces p, ∀ g : L.toSubgroup, g.1 ∈ w.I → f (π g) = π' ⟨g, le g.2⟩) : (B.edge π).IsHom (B.edge π') f := by
  have : unitsIn π (pPlaces p) ≤ (unitsIn π' (pPlaces p)).comap f.toMonoidHom ⊓
      ((B.ellOn π').comp f).toMonoidHom.eqLocus (B.ellOn π).toMonoidHom := iSup₂_le fun w hw => by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨⟨g, le g.2⟩, hg, (h w hw g hg).symm⟩), ?_⟩
    change B.ellOn π' (f (π g)) = B.ellOn π (π g)
    rw [h w hw g hg, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply]
  exact ⟨fun _ d => (this d).1, fun _ d => Eq.congr_left (this d).2⟩

theorem map_map {φ ψ χ} (h : E.IsHom E' φ) (h' : E'.IsHom E'' ψ) (k : E.IsHom E'' χ) (e : ∀ g, ψ (φ g) = χ g) (r) :
    Edge.map h' (.id A) (Edge.map h (.id A) r) = Edge.map k (.id A) r := by
  obtain rfl : ψ.comp φ = χ := DFunLike.ext _ _ e
  exact Edge.map_map _ h h' _ k r

theorem map_self {φ} (h : E.IsHom E φ) (e : ∀ g, φ g = g) (r) : Edge.map h (.id A) r = r := by
  obtain rfl : φ = .id _ := DFunLike.ext _ _ e
  exact E.spec_id r

theorem map_aeval {φ} (h : E.IsHom E' φ) (g : G) (P : Polynomial A) :
    Edge.map h (.id A) (algebraMap (Iwasawa A G) _ (P.aeval (of A g))) = algebraMap (Iwasawa A G') _ (P.aeval (of A (φ g))) := by
  rw [Edge.map_algebraMap, mapCoeff_id, ← Polynomial.aeval_algHom_apply, push_of]

theorem dvd_sub_map {ε} (h : E.IsHom E ε) (e : ∀ g, ε (ε g) = ε g) {τ : G}
    (k : ∀ g, ε g = 1 → g ∈ (Subgroup.closure {τ}).topologicalClosure) (r : E.𝔸 A) :
    algebraMap (Iwasawa A G) _ (of A τ) - 1 ∣ r - Edge.map h (.id A) r := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  set J : Ideal (E.𝔸 A) := .span {algebraMap (Iwasawa A G) _ (of A τ) - 1}
  have : IsHausdorff ((E.𝕀 A).map (algebraMap _ (_ ⧸ J))) (_ ⧸ J) :=
    IsHausdorff.map_algebraMap_iff.2 (.of_le_jacobson _ _ (IsAdicComplete.le_jacobson_bot _))
  refine RingHom.congr_fun (Bdry.hom_ext ((E.𝕀 A).map (algebraMap _ (_ ⧸ J))) (F := Ideal.Quotient.mk J) (F' := (Ideal.Quotient.mk J).comp (Edge.map h (.id A)))
    (fun _ m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m)) fun a => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)) r
  have m : a - push A ε a ∈ RingHom.ker (push A ε) := by
    rw [RingHom.mem_ker, map_sub, push_push, show ε.comp ε = ε from DFunLike.ext _ _ e, sub_self]
  rw [ker_push] at m
  have := (augIdeal_topologicalClosure (A := A) {τ}).le (Ideal.span_mono (Set.image_mono k) m)
  rw [augIdeal, Set.image_singleton, Ideal.mem_span_singleton] at this
  simpa using map_dvd (algebraMap _ (E.𝔸 A)) this

open MvPowerSeries in
theorem exists_deformation {σ σ' : Type} [Finite σ] {g : σ → G} (hg : IsFreeFamily p g) (x : E.𝔸 A →+* R) (b : σ → MvPowerSeries σ' R)
    (hb : ∀ i, constantCoeff (b i) = 0) : ∃ F : E.𝔸 A →+* MvPowerSeries σ' R, (∀ r, constantCoeff (F r) = x r) ∧
      (∀ a, F (algebraMap A _ a) = .C (x (algebraMap A _ a))) ∧ ∀ i, F (E.univ A (g i)) = .C (x (E.univ A (g i))) * (1 + b i) := by
  obtain ⟨f, f1, f2, f3⟩ := Expansion.exists_deformation hg (algebraMap (Iwasawa A G) (E.𝔸 A)) X constantCoeff_X
  obtain ⟨F, hF⟩ := Bdry.exists_lift (I := E.I A) (T := E.T A) ((E.𝕀 A).comap (constantCoeff (σ := σ))) f
    (Ideal.map_le_iff_le_comap.2 fun a m => by simp only [Ideal.mem_comap, f1]; exact Ideal.mem_map_of_mem _ m)
    (by rw [isUnit_iff_constantCoeff, f1]; exact Bdry.isUnit_T _ _)
  have c : ∀ r, r = constantCoeff (F r) := RingHom.congr_fun (Bdry.hom_ext (E.𝕀 A) (F := .id _) (F' := constantCoeff.comp F)
    (fun _ m => Ideal.mem_map_of_mem _ m) fun a => by simp [hF, f1])
  obtain ⟨s, s1, s2, s3⟩ := Expansion.exists_subst b hb
  exact ⟨s.comp ((MvPowerSeries.map x).comp F), fun r => by simp [s1, ← c],
    fun a => by rw [IsScalarTower.algebraMap_apply A (Iwasawa A G)]; simp only [RingHom.comp_apply, hF, f2, map_C, s2],
    fun i => by simp [hF, f3, s2, s3]⟩
end Edge

variable (K) in
abbrev zero {A : Type} [CommRing A] (H : Place p → Polynomial A) : System K.toSubgroup A := ⟨0, H⟩

namespace Groups
variable (𝒢 : Groups K) (B : Base p) [B.Over K.toSubgroup] (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]

def pr (S : Lev K) : K.toSubgroup →ₜ* 𝒢.G S := (𝒢.π S).comp (toCl _ _)
abbrev cls (S : Lev K) (g : 𝔾 p) : 𝒢.G S := 𝒢.π S (cl K S.S g)
theorem projection_eq_class (g : K.toSubgroup) : 𝒢.pr S g = 𝒢.cls S g := congrArg (𝒢.π S) (cl_coe g).symm
theorem pr_surjective₂ (S : Lev K) : Surjective (𝒢.pr S) := (𝒢.surj S).comp (toCl_surjective _ _)
@[simp] theorem low_cls (h : S.S ⊆ T.S) (g) : 𝒢.low h (𝒢.cls T g) = 𝒢.cls S g := by rw [low_π, System.map_cl]
@[simp] theorem lowering_projection (h : S.S ⊆ T.S) (g) : 𝒢.low h (𝒢.pr T g) = 𝒢.pr S g := by simp only [projection_eq_class, low_cls]

instance : B.HasEll (𝒢.pr S) :=
  let ⟨F, hF⟩ := @lift _ _ 𝒢 S (Multiplicative ℚ_[p]) _ _ (inferInstanceAs (T1Space ℚ_[p])) (fun _ => inferInstance) (B.ellOn (toCl K.toSubgroup S.S))
  B.hasEll_mk F fun x => (hF _).trans (Base.HasEll.ellOn_apply x)

abbrev edge (S : Lev K) := B.edge (𝒢.pr S)
abbrev 𝔸 (S : Lev K) : Type := (𝒢.edge B S).𝔸 A
def ι (S : Lev K) : Iwasawa A (Cl K.toSubgroup S.S) →ₐ[A] 𝒢.𝔸 B A S := (IsScalarTower.toAlgHom A _ _).comp (push A (𝒢.π S))
def u (S : Lev K) (g : 𝔾 p) : 𝒢.𝔸 B A S := algebraMap (Iwasawa A (𝒢.G S)) _ (of A (𝒢.cls S g))

theorem isHom (h : S.S ⊆ T.S) : (𝒢.edge B T).IsHom (𝒢.edge B S) (𝒢.low h) := isHom_of B le_rfl _ fun _ _ g _ => 𝒢.lowering_projection h g
def lower (h : S.S ⊆ T.S) : 𝒢.𝔸 B A T →+* 𝒢.𝔸 B A S := Edge.map (𝒢.isHom B h) (.id A)

variable {A} (H : Place p → Polynomial A)
def eul (S : Lev K) (Z : Set (Place p)) : 𝒢.𝔸 B A S := 𝒢.ι B A S ((zero K H).eul S.S Z)

variable {𝒢 B H}
theorem ι_apply (a) : 𝒢.ι B A S a = algebraMap _ _ (push A (𝒢.π S) a) := rfl
theorem ι_of (g) : 𝒢.ι B A S (of A (cl K S.S g)) = 𝒢.u B A S g := by rw [ι_apply, push_of, u]
theorem ι_euler (w φ) : 𝒢.ι B A S ((zero K H).euler S.S w φ) = (H w).aeval (𝒢.u B A S φ) := by
  rw [System.euler, ← Polynomial.aeval_algHom_apply, ι_of]
theorem lower_ι (h : S.S ⊆ T.S) (a) : 𝒢.lower B A h (𝒢.ι B A T a) = 𝒢.ι B A S (System.lower K A h a) := by
  rw [ι_apply, ι_apply, lower, Edge.map_algebraMap, mapCoeff_id, push_push, push_push,
    show (𝒢.low h).comp (𝒢.π T) = (𝒢.π S).comp (Cl.map le_rfl h) from DFunLike.ext _ _ (𝒢.low_π h)]
@[simp] theorem lower_u (h : S.S ⊆ T.S) (g) : 𝒢.lower B A h (𝒢.u B A T g) = 𝒢.u B A S g := by
  rw [← ι_of, lower_ι, System.lower_of, ι_of]
@[simp] theorem lower_algebraMap (h : S.S ⊆ T.S) (a : A) : 𝒢.lower B A h (algebraMap _ _ a) = algebraMap _ _ a := by
  simpa only [AlgHom.commutes] using lower_ι (𝒢 := 𝒢) (B := B) (A := A) h (algebraMap _ _ a)
theorem lower_aeval (h : S.S ⊆ T.S) (g) (P : Polynomial A) : 𝒢.lower B A h (P.aeval (𝒢.u B A T g)) = P.aeval (𝒢.u B A S g) := by
  rw [← lower_u h]; exact (Polynomial.aeval_algHom_apply (AlgHom.mk (𝒢.lower B A h) (lower_algebraMap h)) _ _).symm
theorem lower_eul (h : S.S ⊆ T.S) (k : IsPrimeSet K.toSubgroup Z) : 𝒢.lower B A h (𝒢.eul B H T Z) = 𝒢.eul B H S Z := by
  rw [eul, lower_ι, System.lower_eul _ h k, eul]
@[simp] theorem lower_lower (h : S.S ⊆ T.S) (k : T.S ⊆ U.S) (r) : 𝒢.lower B A h (𝒢.lower B A k r) = 𝒢.lower B A (h.trans k) r :=
  map_map _ _ _ ((𝒢.pr_surjective₂ U).forall.2 fun _ => by simp only [lowering_projection]) r
@[simp] theorem lower_self (h : S.S ⊆ S.S) (r) : 𝒢.lower B A h r = r := map_self _ ((𝒢.pr_surjective₂ S).forall.2 (𝒢.lowering_projection h)) r
@[simp] theorem eul_empty : 𝒢.eul B H S ∅ = 1 := by simp [eul]
theorem eul_union (h : IsPrimeSet K.toSubgroup Z) (h' : IsPrimeSet K.toSubgroup Z') (d : Disjoint Z Z') :
    𝒢.eul B H S (Z ∪ Z') = 𝒢.eul B H S Z * 𝒢.eul B H S Z' := by simp only [eul, System.eul_union _ h h' d, map_mul]
theorem eul_tower {V : Lev K} (h : T.S ⊆ U.S) (k : U.S ⊆ V.S) :
    𝒢.eul B H S (V.S \ T.S) = 𝒢.eul B H S (V.S \ U.S) * 𝒢.eul B H S (U.S \ T.S) := by
  simp only [eul, System.eul_tower _ T.level U.level V.level h k, map_mul]
theorem u_tau {q : Marked p} (h : q.IsDeep K) (k : q.w ∉ S.S) : 𝒢.u B A S q.τ = 1 := by simp [← ι_of, System.cl_tau h k]

end Groups
end ArtinSoluble.L.Lead
