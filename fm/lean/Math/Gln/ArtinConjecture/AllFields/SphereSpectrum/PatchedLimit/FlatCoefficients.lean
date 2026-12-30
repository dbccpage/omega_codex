import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FiniteToriDefs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.AdicCompletion
import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.SmoothFunctions
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.SmoothFunctions
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
variable {p j : ℕ} [Fact p.Prime] {W A Γ : Type} [CommRing W] [CommRing A] [CommGroup Γ]

theorem flat_group {f : W →+* A} (h : f.Flat) : (MonoidAlgebra.mapRingHom Γ f).Flat := by
  let _ := f.toAlgebra
  let _ := MonoidAlgebra.algebraMonoidAlgebra (R := W) (S := A) (M := Γ)
  have := MonoidAlgebra.isScalarTower_monoidAlgebra (R := W) (S := W) (T := A) (M := Γ)
  exact RingHom.Flat.isStableUnderBaseChange W A (MonoidAlgebra W Γ) (MonoidAlgebra A Γ) h

variable [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [PComplete p W]

theorem flat_mapCoeff [IsLocalRing W] [IsNoetherianRing W] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] {f : W →+* A} [IsLocalHom f]
    (hp : (p : W) ∈ maximalIdeal W) (h : f.Flat) : (mapCoeff Γ f).Flat := by
  have m {B : Type} [CommRing B] [IsLocalRing B] [PComplete p B] (x : Iwasawa B Γ) : x ∈ maximalIdeal _ ↔ aug B Γ x ∈ maximalIdeal B := (Iwasawa.isUnit_iff x).not
  refine AdicCompletionLimits.flat_of_colon _ fun J J' a y hJ hy => AdicCompletionLimits.mem_of_forall (show (maximalIdeal _).map (mapCoeff Γ f) ≤ _ from ?_) fun k => ?_
  · exact Ideal.map_le_iff_le_comap.2 fun x h => maximalIdeal_le_jacobson _ ((m _).2 (by rw [aug_mapCoeff]; exact map_nonunit f _ ((m x).1 h)))
  obtain ⟨n, hn⟩ := AdicCompletionLimits.artin_rees (maximalIdeal _) hJ k
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup Γ, RingHom.ker (proj (A := W) U) ≤ maximalIdeal _ ^ (n + k + 1) := by
    refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow Γ (n + k)⟩, (ker_proj _).trans_le (Ideal.span_le.2 ?_)⟩
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    simpa [SModEq.sub_mem] using SModEq.pow_pow_add_one ((m (p : Iwasawa W Γ)).2 (by rwa [map_natCast])) (SModEq.sub_mem.2 ((m (of W g - 1)).2 (by simp))) (n + k)
  let _ := (MonoidAlgebra.mapRingHom (Γ ⧸ U.1) f).toAlgebra
  have : Module.Flat (MonoidAlgebra W (Γ ⧸ U.1)) (MonoidAlgebra A (Γ ⧸ U.1)) := flat_group h
  have sq (K : Ideal (Iwasawa W Γ)) : (K.map (proj U)).map (algebraMap _ (MonoidAlgebra A (Γ ⧸ U.1))) = (K.map (mapCoeff Γ f)).map (proj U) :=
    (K.map_map (proj U).toRingHom _).trans (K.map_map (mapCoeff Γ f) (proj U).toRingHom).symm
  have key := FlatColon.mem (I := J.map (proj U)) (J := (J' ⊔ maximalIdeal _ ^ k).map (proj U)) (a := proj U a) (y := proj U y)
    ((proj_surjective U).forall.2 fun x hx => Ideal.mem_map_of_mem _ (hn x (by
      rw [← map_mul, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (proj_surjective U)] at hx
      exact sup_le_sup_left (hU.trans (Ideal.pow_le_pow_right (by omega))) J hx)))
    (by rw [sq]; exact Ideal.mem_map_of_mem (proj U) hy)
  have e : RingHom.ker (proj (A := A) U) = (RingHom.ker (proj (A := W) U)).map (mapCoeff Γ f) := by
    rw [ker_proj, ker_proj]; simp [augIdeal, Ideal.map_span, Set.image_image]
  rwa [sq, ← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (proj_surjective U), e, ← Ideal.map_sup,
    sup_eq_left.2 (le_sup_of_le_right (hU.trans (Ideal.pow_le_pow_right (by omega)))), Ideal.map_sup, Ideal.map_pow] at key

include p in
theorem iwasawa_induction (U : OpenSubgroup Γ) {P : Iwasawa W Γ → Prop} (h0 : ∀ a ∈ augIdeal W (U : Set Γ), P a) (h1 : ∀ w g, P (algebraMap W _ w * of W g))
    (add : ∀ a b, P a → P b → P (a + b)) (a) : P a := by
  obtain ⟨b, h, e⟩ : ∃ b, P b ∧ proj U b = proj U a := by
    induction proj U a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, h0 _ (zero_mem _), map_zero _⟩
    | add _ _ a b => obtain ⟨a, ha, rfl⟩ := a; obtain ⟨b, hb, rfl⟩ := b; exact ⟨a + b, add _ _ ha hb, map_add ..⟩
    | single g w =>
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      exact ⟨_, h1 w g, by simp⟩
  exact sub_add_cancel a b ▸ add _ _ (h0 _ (by rw [← ker_proj, RingHom.mem_ker, map_sub, e, sub_self])) h

variable {φ : W →+* A} {L L' : Set Γ} {M M' : ModuleCat.{0} (Iwasawa W Γ)} {e : M →+ (Γ → A)} {e' : M' →+ (Γ → A)} (m : Tr.IwasawaLayers.Model φ L e)
include p m

theorem kills {s : Set Γ} {v : M} (h : ∀ g ∈ s, ∀ x, e v (g * x) = e v x) {a} (ha : a ∈ augIdeal W s) : a • v = 0 :=
  (GammaSpaceModel.Lim.aug_kills v).2 (fun g hg => by rw [sub_smul, one_smul, sub_eq_zero]; exact m.inj (funext fun x => (m.of ..).trans (h g hg x))) ha

theorem exists_incl (m' : Tr.IwasawaLayers.Model φ L' e') (le : L' ⊆ L) : ∃ u : M ⟶ M', ∀ v, e' (u v) = e v := by
  choose U hL hU using fun v => (m.range _).1 ⟨v, rfl⟩
  choose u hu using fun v => (m'.range (e v)).2 ⟨U v, le.trans (hL v), hU v⟩
  refine ⟨ModuleCat.ofHom ⟨⟨u, fun a b => m'.inj (by simp only [hu, map_add])⟩, fun a v => m'.inj ((hu _).trans ?_)⟩, hu⟩
  refine iwasawa_induction (U v) (P := fun a => e (a • v) = e' (a • u v)) (fun a h => ?_) (fun w g => funext fun x => ?_) (fun a b h k => by simp only [add_smul, map_add, h, k]) a
  · rw [kills m (hU v) h, kills m' (hu v ▸ hU v) h, map_zero, map_zero]
  · rw [mul_smul, mul_smul, m.alg, m'.alg, m.of, m'.of, hu]

theorem exists_infl {J : Type} [SmallCategory J] (G : Grid Γ J) (c) (k : ∀ t ∈ L, G.q c t = 1) :
    ∃ r : (G.Q c → A) →+ M, (∀ v x, e (r v) x = v (G.q c x)) ∧ ∀ a v, r (G.act A c (mapCoeff Γ φ a) v) = a • r v := by
  let U : OpenSubgroup Γ := ⟨(G.q c).ker, G.isOpen c⟩
  have inv (v : G.Q c → A) (g) (h : g ∈ U) (x) : v (G.q c (g * x)) = v (G.q c x) := by rw [map_mul, show G.q c g = 1 from h, one_mul]
  choose r hr using fun v : G.Q c → A => (m.range fun x => v (G.q c x)).2 ⟨U, k, inv v⟩
  refine ⟨.mk' r fun a b => m.inj (by simp only [hr, map_add]; rfl), fun v => congrFun (hr v), fun a v => m.inj ((hr _).trans (funext fun x => ?_))⟩
  refine iwasawa_induction U (P := fun a => G.act A c (mapCoeff Γ φ a) v (G.q c x) = e (a • r v) x) (fun a h => ?_) (fun w g => ?_)
    (fun a b h k => by simp only [add_smul, map_add, LinearMap.add_apply, Pi.add_apply, h, k]) a
  · have : proj U (mapCoeff Γ φ a) = 0 := by rw [proj_mapCoeff, RingHom.mem_ker.1 ((ker_proj U).ge h), map_zero]
    rw [kills m (by rw [hr]; exact inv v) h, map_zero, show G.act A c (mapCoeff Γ φ a) = 0 from
      (congrArg (MonoidAlgebra.lift A _ _ ((shift A).comp (QuotientGroup.kerLift (G.q c)))) this).trans (map_zero _)]
    rfl
  · rw [mul_smul, m.alg, m.of, hr]; simp

end ArtinAllFields.SphereSpectrum.Lim.ComplexColimit
