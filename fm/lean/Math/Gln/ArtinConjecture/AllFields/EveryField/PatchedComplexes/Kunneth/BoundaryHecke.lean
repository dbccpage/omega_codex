import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Twist
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open _root_.ArtinAllFields.Cx Ch ExactFreeChains
variable {p N n n' : ℕ} [Fact p.Prime]
section
variable {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K} {S : Set (Pl K)}

namespace PatchedKunneth.Bd
theorem lin_eq (T : Oper N R X S) (π : Submodule R (GA K N → W)) {A} (h : X.IsSupp S A) : T.lin π A = T.ch ⟨W, π, A, h⟩ := by
  let C : X.Coef N R S := ⟨W, π, A, h⟩
  have e : T.on π A = T.1 C := dif_pos h
  obtain ⟨a, b⟩ := Classical.epsilon_spec (p := fun F : Module.End R (sy C).Ch => IsHom 0 F ∧ T.on π A = IsDifferentialGraded.toHom _ _ F) ⟨_, T.isHom_zero_operator_ch C, e.trans (T.toHom_chainMap C).symm⟩
  refine val_ext (dg C) fun i x => .trans ?_ (T.chainMap_val C i x).symm
  rw [← e, b]
  exact (IsDifferentialGraded.val_toHom _ _ a x).symm

theorem isMap_in (π : Submodule R (GA K (n + n') → W)) (E) : (Face.ends X S π E).IsMap (Face.high X S π E) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m.1, fun _ _ _ _ z => by rwa [List.map_id]⟩

theorem cancel {π : Submodule R (GA K (n + n') → W)} {E} {F G : Module.End R (Face.ends X S π E).Ch}
    (h : (Face.ends X S π E).map (Face.high X S π E) id id ∘ₗ F = (Face.ends X S π E).map (Face.high X S π E) id id ∘ₗ G) : F = G :=
  (LinearMap.cancel_left (X.exact_rel (Face.allow_mono (Set.empty_subset E))).2.2.1).1 h
end PatchedKunneth.Bd

open PatchedKunneth.Bd in
theorem Oper.hasBd_hecke {v} (hv : v ∉ S) (k : ℕ) (b 𝒵₁ 𝒵₂) :
    (Oper.hecke X S v k : Oper (n + n') R X S).HasBd b 𝒵₁ 𝒵₂ (k + 1) (Oper.hecke X S v) fun a => Oper.hecke X S v (k - a) := by
  rintro A W W₁ W₂ _ _ _ _ _ _ _ _ φ π σ μ π₀ π₁ π₂ _ st pr rfl t - - e i F hF
  have su (E) : X.IsSupp S (X.allow S (Face.types n n' E)) := X.isSupp_allow st.lev
  have eq {N} {W : Type} [AddCommGroup W] [Module A W] (π : Submodule A (GA K N → W)) {𝒜} (h : X.IsSupp S 𝒜) (k) :
      ((Oper.hecke X S v k : Oper N R X S).push φ S).lin π 𝒜 = Cx.hecke v k _ := by
    rw [push_hecke φ le_rfl st.lev st.lev v hv, lin_eq _ _ h, ch_hecke_eq_hecke_sy st.lev hv]
  rw [eq π (su _)] at hF
  obtain rfl : F = Cx.hecke v k _ := cancel <| hF.trans <| Sys.hom_ext fun s ne f m => by
    have a := isMap_in (X := X) (S := S) π {b}
    have r := HeckeOperators.isMap_rel (π := π) X st.lev hv (su ∅) (su {b}) k
    simp only [LinearMap.comp_apply, Cx.hecke, i]
    rw [a.map_of m, r.map_of m, a.map_of (r.sub s ne f m), (X.isMap_hecke st.lev hv (su _) k).map_of (a.sub s ne f m)]; rfl
  simp only [eq π₀ (isSupp_of X (.inl rfl)), eq π₂ (isSupp_of X (.inl rfl))]
  erw [st.faceMap_hecke pr t (Set.mem_singleton b) hv k]
  exact .refl _
end

variable {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {R : ℕ → Type} [∀ j, CommRing (R j)]

theorem PatchedKunneth.Bd.isBd_hecke {v : F.Prime} (hv : v ∉ S.primes) (k : ℕ) (b 𝒵₁ 𝒵₂) :
    (⟨fun _ => k + 1, D.hecke n S R v, fun a => D.hecke n' S R v (k - a)⟩ : D.OperatorTensorSum n n' S R).IsBd b 𝒵₁ 𝒵₂ (D.hecke _ S R v k) :=
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, D.pl v i.2 ∈ D.lev S i.2 ↔ v ∈ S.primes := Filter.Eventually.of_forall (f := (ArtinSoluble.NatHyperfilter : Filter ℕ)) fun _ => D.mem_lev S v
  this.mono fun _ h => Oper.hasBd_hecke (mt h.1 hv) _ _ _ _

end ArtinAllFields.EF.Sh
