import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.FlatRank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Finiteness
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
open Ch Function TensorProduct _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K O L : Type} [Field K] [NumberField K] [CommRing O] [Field L] [Algebra O L] (X : Side p K) {A : Set (Pos K)}

theorem mem_alive_of_empty_or_univ (hA : A = ∅ ∨ A = .univ) {s} {a : GA K N} (m : a ∈ X.alive A s) (b) : b ∈ X.alive A s := by
  have e (I I') : I ∈ A → I' ∈ A := by obtain rfl | rfl := hA <;> exact id
  exact fun F h => (m F h).imp_right (.imp_right (e _ _))

variable [IsDomain O] [IsDiscreteValuationRing O] [FaithfulSMul O L] {𝒮 : Submodule O (GA K N → O)} {𝒯 : Submodule L (GA K N → L)}

theorem exists_equiv (hA : A = ∅ ∨ A = .univ) (v : (X.sys 𝒮 A).Valid) (w : (X.sys 𝒯 A).Valid) (sp : 𝒯 = .span L ((algebraMap O L ∘ ·) '' 𝒮)) :
    ∃ J : L ⊗[O] (X.sys 𝒮 A).Ch ≃ₗ[L] (X.sys 𝒯 A).Ch, (IsHom 0 fun x => J (1 ⊗ₜ x)) ∧ ∀ u i, (X.sys 𝒮 A).IsMap (X.sys 𝒮 A) id id (heckeP u i) →
      (X.sys 𝒯 A).IsMap (X.sys 𝒯 A) id id (heckeP u i) → ∀ x, J ((hecke u i _).baseChange L x) = hecke u i _ (J x) := by
  have mem (f) (m : f ∈ 𝒮) : algebraMap O L ∘ f ∈ 𝒯 := sp.ge (Submodule.subset_span ⟨f, m, rfl⟩)
  have ch : IsChange (algebraMap O L).toSemilinearMap (X.sys 𝒮 A) (X.sys 𝒯 A) :=
    ⟨rfl, fun _ _ => rfl, fun _ => mem, fun _ f z a m => (congrArg (algebraMap O L) (z a m)).trans (map_zero _)⟩
  obtain ⟨J, hJ⟩ : ∃ J : L ⊗[O] (X.sys 𝒮 A).Ch →ₗ[L] (X.sys 𝒯 A).Ch, ∀ x, J (1 ⊗ₜ x) = change (algebraMap O L).toSemilinearMap _ _ x := by
    generalize change (algebraMap O L).toSemilinearMap (X.sys 𝒮 A) (X.sys 𝒯 A) = r
    let _ := Module.compHom (X.sys 𝒯 A).Ch (algebraMap O L)
    have : IsScalarTower O L (X.sys 𝒯 A).Ch := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨LinearMap.liftBaseChange L ⟨r.toAddHom, r.map_smulₛₗ⟩, fun _ => one_smul L _⟩
  have of (s f) (m : f ∈ 𝒮) : J (1 ⊗ₜ Sys.of _ s f) = Sys.of _ s (algebraMap O L ∘ f) := (hJ _).trans (ch.of m)
  have ext {M : Type} [AddCommGroup M] [Module L M] (F G : L ⊗[O] (X.sys 𝒮 A).Ch →ₗ[L] M) (h : ∀ s, ∀ f ∈ 𝒮, F (1 ⊗ₜ Sys.of _ s f) = G (1 ⊗ₜ Sys.of _ s f)) (x) : F x = G x :=
    LinearMap.congr_fun ((isBaseChange O _ L).algHom_ext F G fun x => Sys.Ch.ind h (fun _ _ a b => by simp only [map_add, a, b]) x) x
  obtain ⟨η, hη⟩ : ∃ η : List (SubspaceFlagVertex K N) → (GA K N → L) →ₗ[L] L ⊗[O] (X.sys 𝒮 A).Ch, ∀ s, ∀ f ∈ 𝒮, η s (algebraMap O L ∘ f) = 1 ⊗ₜ Sys.of _ s f := by
    obtain ⟨G, e⟩ := (toFn _ O L ∘ₗ 𝒮.subtype.baseChange L).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot_of_injective (toFn_inj.comp (Module.Flat.lTensor_preserves_injective_linearMap _ 𝒮.injective_subtype)))
    refine ⟨fun s => ((X.sys 𝒮 A).isCo_of.lin s).lm.baseChange L ∘ₗ G, fun s f m => ?_⟩
    exact congrArg (LinearMap.baseChange L _) (show G (algebraMap O L ∘ f) = 1 ⊗ₜ ⟨f, m⟩ by simpa using LinearMap.congr_fun e (1 ⊗ₜ ⟨f, m⟩))
  have onS (F G : (GA K N → L) →ₗ[L] L ⊗[O] (X.sys 𝒮 A).Ch) {g} (m : g ∈ 𝒯) (h : ∀ f ∈ 𝒮, F (algebraMap O L ∘ f) = G (algebraMap O L ∘ f)) : F g = G g :=
    LinearMap.eqOn_span (Set.forall_mem_image.2 h) (sp.le m)
  have co : (X.sys 𝒯 A).IsCo fun s g => if g ∈ 𝒯 then η s g else 0 := by
    refine ⟨fun g => ite_eq_right_iff.2 fun m => onS _ 0 m fun f m => by simp [hη _ f m], fun s =>
      ⟨fun a (x : a ∈ 𝒯) b (y : b ∈ 𝒯) => by simp only [x, y, add_mem x y, if_true, map_add], fun r a (x : a ∈ 𝒯) => by simp only [x, 𝒯.smul_mem r x, if_true, map_smul]⟩,
      fun s g m z => (if_pos m).trans ?_, fun γ s g m n => (if_pos n).trans (.trans ?_ (if_pos m).symm)⟩
    · by_cases! al : ∃ a, a ∈ X.alive A s
      · rw [show g = 0 from funext fun b => z b (mem_alive_of_empty_or_univ X hA al.choose_spec b), map_zero]
      · exact onS _ 0 m fun f m => by rw [hη _ f m, Sys.of_null (Φ := X.sys 𝒮 A) fun a m => (al a m).elim, tmul_zero]; rfl
    · exact onS (η _ ∘ₗ (w.lin γ).mk') _ m fun f m => (hη _ _ (v.sub_act γ s f m)).trans (by rw [hη s f m, ← v.of_act (s := s) γ m]; rfl)
  refine ⟨.ofBijective J ⟨LeftInverse.injective (g := (X.sys 𝒯 A).desc fun s g => if g ∈ 𝒯 then η s g else 0) (ext (_ ∘ₗ J) .id fun s f m => ?_), fun y => ?_⟩,
    show IsHom 0 fun x => J (1 ⊗ₜ x) by simpa only [hJ] using ch.isHom v w, fun u i a b => ext (J ∘ₗ _) (_ ∘ₗ J) fun s f m => ?_⟩
  · rw [LinearMap.comp_apply, of s f m, co.desc_of (mem f m), if_pos (mem f m), hη s f m]; rfl
  · change y ∈ J.range
    refine Sys.Ch.ind (fun s g m => ?_) (fun _ _ => add_mem) y
    have lin := (X.sys 𝒯 A).isCo_of.lin s
    exact Submodule.span_induction (p := fun g _ => Sys.of _ s g ∈ J.range) (Set.forall_mem_image.2 fun f m => ⟨_, of s f m⟩) (by rw [Sys.of_zero]; exact zero_mem _)
      (fun a b x y p q => lin.add a (sp.ge x) b (sp.ge y) ▸ add_mem p q) (fun r a x p => lin.smul r a (sp.ge x) ▸ J.range.smul_mem r p) (sp.le m)
  · simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, hecke]
    rw [a.map_of m, of _ _ (a.sub [default] (by simp) f m), of s f m, b.map_of (mem f m)]
    refine congrArg _ (funext fun x => ?_)
    simp only [comp_apply, heckeP, Pi.smul_apply, map_zsmul, heckeT, apply_ite (algebraMap O L), map_zero]
    congr 2
    have inj := FaithfulSMul.algebraMap_injective O L
    exact ((algebraMap O L).toAddMonoidHom.map_finsum_of_injective inj _).trans (finsum_congr fun _ => (algebraMap O L).toAddMonoidHom.map_finsum_of_injective inj _)

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
