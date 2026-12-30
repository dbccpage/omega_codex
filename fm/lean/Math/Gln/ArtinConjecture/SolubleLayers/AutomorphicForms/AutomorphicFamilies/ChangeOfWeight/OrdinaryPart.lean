import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.LevelLoweringReduction
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.QuotientCoefficients
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.CommutingProducts
noncomputable section
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam CategoryTheory ArtinGaloisProofs.OperatorSupportExpansion ArtinGaloisProofs.LevelMatchingDescent
variable {R ι : Type} [CommRing R]

abbrev fold {C : Type*} [Category C] {X : C} (ψ : ι → (X ⟶ X)) (l : List ι) : X ⟶ X := l.foldr (ψ · ≫ ·) (𝟙 X)
theorem fold_append {C : Type*} [Category C] {X : C} (ψ : ι → (X ⟶ X)) (l k) : fold ψ (l ++ k) = fold ψ l ≫ fold ψ k := by
  induction l with
  | nil => exact (Category.id_comp _).symm
  | cons a l ih => exact (congrArg (ψ a ≫ ·) ih).trans (Category.assoc ..).symm

theorem exists_back {G : Type} [Group G] {X Y : Rep.{0} R G} (a : X ⟶ Y) {u : X ⟶ X} {v : Y ⟶ Y} (c : u ≫ a = a ≫ v) (ker : ∀ x, a.hom x = 0 → u.hom x = 0)
    (im : ∀ y, ∃ x, a.hom x = v.hom y) :
    ∃ b, a ≫ b = u ≫ u ∧ b ≫ a = v ≫ v ∧ ∀ s t, s ≫ a = a ≫ t → s ≫ u = u ≫ s → t ≫ v = v ≫ t → t ≫ b = b ≫ s := by
  choose f hf using im
  have key {x y} (e : a.hom x = v.hom y) : u.hom (f y) = u.hom x := sub_eq_zero.1 (by rw [← map_sub]; exact ker _ (by rw [map_sub, hf, e, sub_self]))
  have ap {A B C E : Rep.{0} R G} {p : A ⟶ B} {q : B ⟶ E} {r : A ⟶ C} {s} (e : p ≫ q = r ≫ s) (x) : q.hom (p.hom x) = s.hom (r.hom x) := congrArg (·.hom x) e
  refine ⟨Rep.ofHom ⟨⟨⟨fun y => u.hom (f y), fun x y => (key (by simp [hf])).trans (map_add u.hom (f x) (f y))⟩,
    fun r y => (key (by simp [hf])).trans (map_smul u.hom r (f y))⟩, fun g => LinearMap.ext fun y =>
    (key (y := Y.ρ g y) (by rw [Rep.hom_comm_apply, Rep.hom_comm_apply, hf])).trans (Rep.hom_comm_apply u g (f y))⟩, ?_, ?_, fun s t e p q => ?_⟩ <;> ext x
  exacts [key (ap c x), (ap c _).trans (congrArg v.hom (hf x)), (key (y := t.hom x) (by rw [ap e, hf, ap q])).trans (ap p (f x))]

variable {B : Base} {D : Datum B} {cc : ℕ} {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (D) in
abbrev PP := {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}
abbrev zs (z : ι → Module.End R M) (l : List ι) : Module.End R M := l.foldr (fun w Z => Z * z w) 1

structure Sys (π : ∀ w : PP D, w.1.adicCompletion D.K) (ρ : Representation R (LevelSubgroup D 0 cc) M) (z : PP D → Module.End R M)
    (T : PlaceOutsideLevel D 0 → Fin D.N → (FuR D _ ρ ⟶ FuR D _ ρ)) (U : PP D → (FuR D _ ρ ⟶ FuR D _ ρ)) : Prop where
  top : ∀ w i, ArtinGalois.Fam.IsTop D _ ρ w.1 (i.1 + 1) (T w i)
  uw : ∀ w, IsUpOperator D _ ρ w.1 (π w) (z w) (U w)
  zu : ∀ w u, atW D w.1 u.1 = 1 → Commute (z w) (ρ u)
  zz : ∀ v w, Commute (z v) (z w)

variable {π : ∀ w : PP D, w.1.adicCompletion D.K} {ρ : Representation R (LevelSubgroup D 0 cc) M} {z : PP D → Module.End R M}
  {T : PlaceOutsideLevel D 0 → Fin D.N → (FuR D _ ρ ⟶ FuR D _ ρ)} {U : PP D → (FuR D _ ρ ⟶ FuR D _ ρ)}

theorem exists_t (w : RamanujanSelberg.Pl D.K) (i : ℕ) : ∃ π, IsUnif π ∧ ∃ t, IsLocAt D w (.diagonal fun j => if j.1 < i then π else 1) t :=
  (w.valuedAdicCompletion_surjective D.K _).imp fun _ u => ⟨u, _, isLocAt_diagonal_loc _ _ fun j => by split_ifs; exacts [ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (D := D) u, one_ne_zero]⟩
theorem Sys.exists_z (h : Sys π ρ z T U) (w : PP D) : ∃ t, IsLocAt D w.1 (.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w.1 (π w))) t :=
  ⟨_, isLocAt_diagonal_loc _ _ (ArtinGaloisProofs.LevelInclusion.zd_ne' (h.uw w).1)⟩

variable (pos : 1 ≤ cc)
include pos

theorem expand {w t} (s : IsSupportedOnPlaces (· = w) t) : ∃ (S : Finset (FiniteAdelicGL₁₁ D)) (u : FiniteAdelicGL₁₁ D → LevelSubgroup D 0 cc), (∀ x ∈ S, IsSupportedOnPlaces (· = w) x ∧ IsSupportedOnPlaces (· = w) (u x).1) ∧
    ∀ {M : Type} [AddCommGroup M] [Module R M] {ρ : Representation R (LevelSubgroup D 0 cc) M} {A ψ}, IsDoubleCosetOperatorOnReps D _ ρ t A ψ →
      ∀ f g, (ψ.hom f).1 g = ∑ x ∈ S, ρ (u x) (A (f.1 (g * x))) := by
  obtain ⟨S, r, m, k⟩ := loc_reps (n := 0) pos _ s
  choose! u e using fun x hx => exists_eq (a' := (⟨_, m x hx⟩ : LevelSubgroup D 0 cc))
  exact ⟨S, u, fun x m => ⟨k x m, e x m ▸ isSupportedOnPlaces_mul (k x m) (isSupportedOnPlaces_inv s)⟩, fun h f g => (h S r m f g).trans (Finset.sum_congr rfl fun x hx => by
    rw [dif_pos (m x hx), e x hx]; rfl)⟩

variable (h : Sys π ρ z T U)
include h

theorem Sys.comm (w) : (∀ v, U v ≫ U w = U w ≫ U v) ∧ ∀ v i, T v i ≫ U w = U w ≫ T v i := by
  have key {v t A ψ} (ne : v ≠ w.1) (s : IsSupportedOnPlaces (· = v) t) (d : IsDoubleCosetOperatorOnReps D _ ρ t A ψ) (zu : ∀ u : LevelSubgroup D 0 cc, atW D v u = 1 → Commute A (ρ u))
      (zz : Commute A (z w)) : ψ ≫ U w = U w ≫ ψ := by
    obtain ⟨t', l⟩ := h.exists_z w
    obtain ⟨S, u, a, e⟩ := expand (R := R) pos s
    obtain ⟨S', u', a', e'⟩ := expand (R := R) pos l.2
    have dj : Disj (· = v) (· = w.1) := fun _ a b => ne (a.symm.trans b)
    exact comm_of _ _ S S' (fun x => ρ (u x) * A) (fun x => ρ (u' x) * z w) (e d) (e' ((h.uw w).2 _ l)) fun x m y n => ⟨mul_comm_of_isSupportedOnPlaces_disjoint dj (a x m).1 (a' y n).1,
      ((Commute.map (x := u x) (y := u' y) (Subtype.ext (mul_comm_of_isSupportedOnPlaces_disjoint dj (a x m).2 (a' y n).2)) ρ).mul_right (h.zu w _ ((a x m).2 _ ne.symm)).symm).mul_left
        ((zu _ ((a' y n).2 _ ne)).mul_right zz)⟩
  refine ⟨fun v => ?_, fun v i => ?_⟩
  · obtain ⟨t, l⟩ := h.exists_z v
    obtain rfl | ne := eq_or_ne v w
    exacts [rfl, key (Subtype.coe_ne_coe.2 ne) l.2 ((h.uw v).2 t l) (h.zu v) (h.zz v w)]
  obtain ⟨p, u, t, l⟩ := exists_t v.1 (i.1 + 1)
  exact key (v := v.1) (fun e => ArtinGaloisProofs.LevelInclusion.notP_of_G v.2 (e ▸ w.2)) l.2 (h.top v i p u t l) (fun _ _ => .one_left _) (.one_left _)

theorem Sys.fold_mem {K : Submodule R M} (st : ∀ u, ∀ x ∈ K, ρ u x ∈ K) {l} (nd : l.Nodup) (f : Fu D _ ρ) (m : ∀ g, zs z l (f.1 g) ∈ K) (g) :
    ((fold U l).hom f).1 g ∈ K := by
  induction nd generalizing f with
  | nil => exact m g
  | @cons w l ne _ ih =>
    refine ih ((U w).hom f) fun g => ?_
    obtain ⟨t, lc⟩ := h.exists_z w
    obtain ⟨S, u, a, e⟩ := expand (R := R) pos lc.2
    rw [e ((h.uw w).2 t lc), map_sum]
    refine K.sum_mem fun x hx => ?_
    have : Commute (zs z l) (ρ (u x)) := List.foldrRecOn (motive := (Commute · (ρ (u x)))) l _ (.one_left _) fun _ c v m =>
      c.mul_left (h.zu v _ ((a x hx).2 _ (Subtype.coe_ne_coe.2 (ne v m).symm)))
    rw [← Module.End.mul_apply, this]; exact st _ _ (m _)

end ArtinSoluble.X.ChangeOfWeight₂
