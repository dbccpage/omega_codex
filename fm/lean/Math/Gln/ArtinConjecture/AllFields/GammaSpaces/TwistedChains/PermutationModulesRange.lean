import Gln.ArtinConjecture.AllFields.GammaSpaces.TwistedChains.StableChains
import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
open CategoryTheory Limits HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Twist

variable {R R' A : Type} [CommRing R] [CommRing R'] [CommGroup A] {r : R →+* R'} {𝒞 : Type*} [Category* 𝒞] {c : ℕ}

section
variable {C D : ModuleChainComplex R} (f : C ⟶ D)

def coneDifferential₂ (j n k : ℕ) : C.X n × D.X j →ₗ[R] C.X k × D.X n :=
  (-(C.d n k).hom ∘ₗ .fst _ _ _).prod ((f.f n).hom.coprod (D.d j n).hom)

theorem coneDifferential_apply₂ (j n k x y) : coneDifferential₂ f j n k (x, y) = (-C.d n k x, f.f n x + D.d j n y) := rfl

theorem epi_homologyMap_iff (n k : ℕ) (hk : n - 1 = k) :
    Epi (homologyMap f n) ↔ ∀ y, D.d n k y = 0 → ∃ x z, C.d n k x = 0 ∧ f.f n x + D.d (n + 1) n z = y := by
  subst hk
  refine (ModuleCat.epi_iff_surjective _).trans ⟨fun H y hy => ?_, fun H k => ?_⟩
  · obtain ⟨k, b⟩ := Cls.of_cycle hy
    obtain ⟨h, rfl⟩ := H k
    obtain ⟨x, a⟩ := Cls.of_class h
    exact ⟨x, ((b.eq_iff (a.map f)).1 rfl).imp fun z e => ⟨a.cycle _, add_eq_of_eq_sub' e⟩⟩
  · obtain ⟨y, b⟩ := Cls.of_class k
    obtain ⟨x, z, hx, e⟩ := H y (b.cycle _)
    obtain ⟨h, a⟩ := Cls.of_cycle hx
    exact ⟨h, ((b.eq_iff (a.map f)).2 ⟨z, eq_sub_of_add_eq' e⟩).symm⟩

theorem epi_zero_iff : Epi (homologyMap f 0) ↔ Function.Surjective ((f.f 0).hom.coprod (D.d 1 0).hom) :=
  (epi_homologyMap_iff f 0 _ rfl).trans <| forall_congr' fun y =>
    ⟨fun h => have ⟨x, z, _, e⟩ := h (d_zero y); ⟨(x, z), e⟩, fun ⟨x, e⟩ _ => ⟨x.1, x.2, d_zero _, e⟩⟩

theorem cone_exact_iff (n : ℕ) : Mono (homologyMap f n) ∧ Epi (homologyMap f (n + 1)) ↔
    ∀ z, coneDifferential₂ f (n + 1) n (n - 1) z = 0 → ∃ w, coneDifferential₂ f (n + 1 + 1) (n + 1) n w = z := by
  rw [epi_homologyMap_iff f (n + 1) n rfl, ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
  simp only [Prod.forall, Prod.exists, coneDifferential_apply₂, Prod.mk_eq_zero, Prod.mk.injEq, neg_eq_zero]
  refine ⟨fun H x y ⟨hx, e⟩ => ?_, fun H => ⟨fun h e => ?_, fun y hy => by simpa using H 0 y (by simpa using hy)⟩⟩
  · obtain ⟨h, a⟩ := Cls.of_cycle hx
    obtain ⟨z, rfl⟩ := a.eq_zero_iff.1 (H.1 h ((a.map f).eq_zero_iff.2 ⟨-y, by rw [map_neg, neg_eq_of_add_eq_zero_left e]⟩))
    obtain ⟨v, w, h₁, h₂⟩ := H.2 (f.f _ z + y) (by rw [map_add, d_f, e])
    exact ⟨v - z, w, by simp [h₁], by rw [map_sub, sub_add_eq_add_sub, h₂, add_sub_cancel_left]⟩
  · obtain ⟨x, a⟩ := Cls.of_class h
    obtain ⟨y, e⟩ := (a.map f).eq_zero_iff.1 e
    obtain ⟨z, -, e, -⟩ := H x (-y) ⟨a.cycle _, by simp [e]⟩
    exact a.eq_zero_iff.2 ⟨-z, by rwa [map_neg]⟩

theorem exists_contraction [∀ n, Module.Free R (C.X n)] [∀ n, Module.Free R (D.X n)] (h : ConnMap c f) (n : ℕ) (hn : n + 1 < c) :
    ∃ (s : _ →ₗ[R] _) (t : _ →ₗ[R] _), ∀ z, coneDifferential₂ f (n + 1 + 1) (n + 1) n (t z) + s (coneDifferential₂ f (n + 1) n (n - 1) z) = z := by
  have step {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [Module R L] [Module R M] [Module R N] [Module.Free R M]
      {a : L →ₗ[R] M} {b : M →ₗ[R] N} (ex : ∀ z, b z = 0 → ∃ w, a w = z) (s : N →ₗ[R] M) (hs : ∀ z, b (s (b z)) = b z) :
      ∃ (s : N →ₗ[R] M) (t : M →ₗ[R] L), ∀ z, a (t z) + s (b z) = z := by
    choose w hw using fun z => ex (z - s (b z)) (by rw [map_sub, hs, sub_self])
    let e := Module.Free.chooseBasis R M
    exact ⟨s, e.constr R (w ∘ e), LinearMap.congr_fun (f := a ∘ₗ e.constr R (w ∘ e) + s ∘ₗ b) (g := .id) (e.ext (by simp [hw]))⟩
  have ex (n) (hn : n + 1 < c) := (cone_exact_iff f n).1 ⟨h.mono n hn, h.epi _ hn⟩
  induction n with
  | zero =>
    obtain ⟨s, hs⟩ := Module.projective_lifting_property _ .id ((epi_zero_iff f).1 (h.epi 0 (by omega)))
    exact step (ex 0 hn) (s ∘ₗ .snd _ _ _) fun z => Prod.ext (congrArg Neg.neg ((d_zero _).trans (d_zero z.1).symm)) (LinearMap.congr_fun hs _)
  | succ n ih =>
    obtain ⟨s, t, e⟩ := ih (by omega)
    refine step (ex _ hn) t fun ⟨x, y⟩ => ?_
    have := e (coneDifferential₂ f _ _ n (x, y))
    rw [show coneDifferential₂ f (n + 1) n (n - 1) (coneDifferential₂ f _ _ n (x, y)) = 0 by simp [coneDifferential_apply₂, d_d, d_f], map_zero, add_zero] at this
    exact this
end

variable {F : 𝒞 ⥤ ModuleChainComplex R} {G : 𝒞 ⥤ ModuleChainComplex R'} {X Y : 𝒞}

theorem ComplexFunctorBaseChange.connMap (π : ComplexFunctorBaseChange r F G) (f : X ⟶ Y) (hX : ∀ n, Module.Free R ((F.obj X).X n)) (hY : ∀ n, Module.Free R ((F.obj Y).X n))
    (h : ConnMap c (F.map f)) : ConnMap c (G.map f) := by
  obtain ⟨P, hP⟩ : ∃ P : ∀ i j, (F.obj X).X i × (F.obj Y).X j →ₛₗ[r] (G.obj X).X i × (G.obj Y).X j,
      ∀ i j x y, P i j (x, y) = ((π.app X).f i x, (π.app Y).f j y) :=
    ⟨fun i j => ⟨⟨fun z => ((π.app X).f i z.1, (π.app Y).f j z.2), by simp⟩, by simp⟩, fun _ _ _ _ => rfl⟩
  have comm (j n k z) : coneDifferential₂ (G.map f) j n k (P _ _ z) = P _ _ (coneDifferential₂ (F.map f) j n k z) := by
    cases z; simp only [hP, coneDifferential_apply₂, SMap.comm, π.nat, map_neg, map_add]
  have lift {i j k l} (s : (F.obj X).X i × (F.obj Y).X j →ₗ[R] (F.obj X).X k × (F.obj Y).X l) :
      ∃ s' : (G.obj X).X i × (G.obj Y).X j →ₗ[R'] (G.obj X).X k × (G.obj Y).X l, ∀ z, s' (P i j z) = P k l (s z) := by
    obtain ⟨a, ha⟩ := (π.isBC X i).lift _ ((P k l).comp (s ∘ₗ .inl _ _ _)) fun a => a.elim
    obtain ⟨b, hb⟩ := (π.isBC Y j).lift _ ((P k l).comp (s ∘ₗ .inr _ _ _)) fun a => a.elim
    refine ⟨a.coprod b, fun ⟨x, y⟩ => ?_⟩
    rw [hP i j x y]
    simp only [LinearMap.coprod_apply, ha, hb, LinearMap.comp_apply, ← map_add, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  have key (n) (hn : n + 1 < c) := (cone_exact_iff (G.map f) n).2 <| by
    obtain ⟨s, t, e⟩ := exists_contraction _ h n hn
    obtain ⟨⟨s', hs⟩, t', ht⟩ := And.intro (lift s) (lift t)
    have k (z) : coneDifferential₂ (G.map f) _ _ _ (t' (P _ _ z)) + s' (coneDifferential₂ (G.map f) _ _ _ (P _ _ z)) = P n (n + 1) z := by rw [ht, comm, comm, hs, ← map_add, e]
    have : coneDifferential₂ (G.map f) _ _ _ ∘ₗ t' + s' ∘ₗ coneDifferential₂ (G.map f) (n + 1) n (n - 1) = .id :=
      LinearMap.prod_ext (LinearMap.ext ((π.isBC X _).ext _ _ fun x => by simpa [hP] using k (x, 0)))
        (LinearMap.ext ((π.isBC Y _).ext _ _ fun y => by simpa [hP] using k (0, y)))
    exact fun z hz => ⟨t' z, by simpa [hz] using LinearMap.congr_fun this z⟩
  refine ⟨fun n hn => ?_, fun n hn => (key n hn).1⟩
  rcases n with _ | n
  · rw [epi_zero_iff, ← LinearMap.range_eq_top]
    refine eq_top_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun y => ?_)) (π.isBC Y 0).span
    obtain ⟨z, rfl⟩ := (epi_zero_iff _).1 (h.epi 0 hn) y
    exact ⟨P _ _ z, congrArg Prod.snd ((comm 1 0 0 z).trans (hP _ _ _ _))⟩
  · exact (key n hn).2

theorem Uni.connMap_of_isLoc {ι : Type} {T : ι → ∀ X, F.obj X ⟶ F.obj X} {χ : ι → R'} (π : Uni r F G T χ) {S : Submonoid R}
    (u : ∀ s ∈ S, IsUnit (r s)) (h : ∀ X n, IsLoc S ((π.app X).hmg n)) (f : X ⟶ Y) (hf : ConnMap c (F.map f)) : ConnMap c (G.map f) := by
  refine ⟨fun n hn => (ModuleCat.epi_iff_surjective _).2 fun y => ?_,
    fun n hn => (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)⟩
  · obtain ⟨s, hs, x, e⟩ := (h Y n).surj y
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 (hf.epi n hn) x
    obtain ⟨v, hv⟩ := (u s hs).exists_left_inv
    exact ⟨v • (π.app X).hmg n x, by rw [map_smul, π.semilinear_homology_naturality, e, smul_smul, hv, one_smul]⟩
  · obtain ⟨s, hs, x, e⟩ := (h X n).surj y
    obtain ⟨t, ht, e'⟩ := (h Y n).inj (homologyMap (F.map f) n x) (by rw [← π.semilinear_homology_naturality, e, map_smul, hy, smul_zero])
    have : t • x = 0 := (ModuleCat.mono_iff_injective _).1 (hf.mono n hn) (by rwa [map_smul, map_zero])
    rw [← (u s hs).smul_eq_zero, ← e, ← (u t ht).smul_eq_zero, ← map_smulₛₗ, this, map_zero]

theorem Coinv.connMap {T : A →* End F} {χ : A →* R'} (π : Coinv r F G T χ) (hχ : Tr.Faithful χ) (hX : PermAt T X) (hY : PermAt T Y) (f : X ⟶ Y)
    (h : ConnMap c (F.map f)) : ConnMap c (G.map f) := by
  obtain ⟨L, ι, hι⟩ := exists_groupRing F T
  obtain ⟨φ, h₁, h₂⟩ := exists_ringHom r χ
  obtain ⟨L', l, ψ, ρ, -, hl, fr, -⟩ := π.exists_loc ι hχ φ h₁ h₂
  refine ρ.connMap f (fr X hX) (fr Y hY) (l.uni.connMap_of_isLoc (fun s hs => IsLocalization.map_units _ ⟨s, hs⟩) hl f ?_)
  refine ι.connMap_of_isLoc (S := ⊥) (fun s hs => by rw [Submonoid.mem_bot.1 hs, map_one]; exact isUnit_one) (fun X n => ?_) f h
  have b := (ι.app X).semilinear_quasiIso_of_bijective (hι X) n
  exact ⟨fun y => ⟨1, rfl, b.2 _⟩, fun x e => ⟨1, rfl, b.1 (by rw [one_smul, e, map_zero])⟩⟩

theorem connected_map_twisted_coinvariants {χ : A →* R} (hχ : Tr.Faithful χ) {C D : SingleObj A ⥤ ModuleChainComplex R} (hC : IsPerm C) (hD : IsPerm D) (f : C ⟶ D)
    (h : ConnMap c (f.app (.star A))) : ConnMap c ((cv χ).map f) :=
  (coinvariantsMk₂ χ (𝟭 _)).connMap hχ (X := C) (Y := D) (hC.permAt (𝟭 _)) (hD.permAt (𝟭 _)) f h

end ArtinAllFields.GammaSpaceModel.Twist
