import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.PermutationResolutions.Defs

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.FiniteResolutionDimensionShift

open CategoryTheory Limits

variable {Γ : Type} [Group Γ]

noncomputable def homOf {A B : Type} [AddCommGroup A] [AddCommGroup B] {ρ : Representation ℤ Γ A}
    {σ : Representation ℤ Γ B} (f : A →ₗ[ℤ] B) (h : ∀ g, f.comp (ρ g) = (σ g).comp f) :
    Rep.of ρ ⟶ Rep.of σ :=
  Rep.ofHom ⟨f, h⟩

noncomputable def kerRep {A B : Type} [AddCommGroup A] [AddCommGroup B] (ρ : Representation ℤ Γ A)
    (σ : Representation ℤ Γ B) (f : A →ₗ[ℤ] B) (h : ∀ g, f.comp (ρ g) = (σ g).comp f) :
    Representation ℤ Γ f.toAddMonoidHom.ker where
  toFun g := (((ρ g).toAddMonoidHom.comp f.toAddMonoidHom.ker.subtype).codRestrict _ (fun x => by
    have hx : f (x : A) = 0 := x.2
    change f (ρ g x) = 0
    rw [← LinearMap.comp_apply, h g, LinearMap.comp_apply, hx, map_zero])).toIntLinearMap
  map_one' := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ρ 1 (x : A) = (x : A)
    simp
  map_mul' a b := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change ρ (a * b) (x : A) = ρ a (ρ b (x : A))
    simp [map_mul]

theorem exact_of_range {k : Type} [CommRing k] (T : ShortComplex (Rep.{0} k Γ))
    (h : LinearMap.range T.f.hom.toLinearMap = LinearMap.ker T.g.hom.toLinearMap) : T.Exact :=
  (ShortComplex.exact_map_iff_of_faithful T (forget₂ (Rep.{0} k Γ) (ModuleCat.{0} k))).1
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h)

theorem step {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {ρ₁ : Representation ℤ Γ A} {ρ₂ : Representation ℤ Γ B} {ρ₃ : Representation ℤ Γ C}
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (hf : ∀ x, f.comp (ρ₁ x) = (ρ₂ x).comp f)
    (hg : ∀ x, g.comp (ρ₂ x) = (ρ₃ x).comp g) (hinj : Function.Injective f)
    (hsurj : Function.Surjective g) (hex : LinearMap.range f = LinearMap.ker g)
    {b : ℕ} (h₁ : ArtinAllFieldsProofs.Dim.Vanishes ρ₁ b) (h₂ : ArtinAllFieldsProofs.Dim.Vanishes ρ₂ b) :
    ArtinAllFieldsProofs.Dim.Vanishes ρ₃ (b + 1) := by
  have hz : g.comp f = 0 := LinearMap.ext fun x => by
    have : f x ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f x
    simpa using this
  let T : ShortComplex (Rep.{0} ℤ Γ) :=
    ShortComplex.mk (homOf f hf) (homOf g hg) (Rep.hom_ext (by ext x; exact LinearMap.congr_fun hz x))
  have hT : T.ShortExact :=
    { exact := exact_of_range T hex
      mono_f := (Rep.mono_iff_injective _).2 hinj
      epi_g := (Rep.epi_iff_surjective _).2 hsurj }
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact (groupHomology.mapShortComplex₃_exact hT (i := j + 1) (j := j) rfl).isZero_X₂
    ((h₂ (j + 1) (by omega)).eq_of_src _ _) ((h₁ j (by omega)).eq_of_tgt _ _)

theorem transfer {A B : Type} [AddCommGroup A] [AddCommGroup B] {ρ : Representation ℤ Γ A}
    {σ : Representation ℤ Γ B} (f : A →ₗ[ℤ] B) (hf : ∀ x, f.comp (ρ x) = (σ x).comp f)
    (hb : Function.Bijective f) {b : ℕ} (h : ArtinAllFieldsProofs.Dim.Vanishes ρ b) : ArtinAllFieldsProofs.Dim.Vanishes σ b :=
  fun i hi => (h i hi).of_iso
    (groupHomology.mapIso (A := Rep.of ρ) (B := Rep.of σ) (MulEquiv.refl Γ)
      (LinearEquiv.ofBijective f hb) (fun g => hf g) i).symm

theorem shift (b : ℕ) : ∀ (D : ℕ) (P : ℕ → Type) [∀ i, AddCommGroup (P i)]
    (ρP : ∀ i : ℕ, Representation ℤ Γ (P i)) (f : ∀ i : ℕ, P (i + 1) →ₗ[ℤ] P i)
    (A : Type) [AddCommGroup A] (ρ : Representation ℤ Γ A) (e : P 0 →ₗ[ℤ] A),
    (∀ (i : ℕ) (g : Γ), (f i).comp (ρP (i + 1) g) = (ρP i g).comp (f i)) →
    (∀ g : Γ, e.comp (ρP 0 g) = (ρ g).comp e) →
    Function.Surjective e → LinearMap.range (f 0) = LinearMap.ker e →
    (∀ i : ℕ, LinearMap.range (f (i + 1)) = LinearMap.ker (f i)) →
    (∀ i : ℕ, D < i → Subsingleton (P i)) →
    (∀ i : ℕ, ArtinAllFieldsProofs.Dim.Vanishes (ρP i) b) →
    ArtinAllFieldsProofs.Dim.Vanishes ρ (b + D) := by
  intro D
  induction D with
  | zero =>
    intro P _ ρP f A _ ρ e _ he hs h0 _ hsub hv
    refine transfer e he ⟨LinearMap.ker_eq_bot.1 ?_, hs⟩ (hv 0)
    rw [← h0]
    have : Subsingleton (P (0 + 1)) := hsub _ (by omega)
    exact LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by simp [Subsingleton.elim x 0])
  | succ D ih =>
    intro P _ ρP f A _ ρ e hf he hs h0 hn hsub hv
    let K := e.toAddMonoidHom.ker
    let e' : P (0 + 1) →ₗ[ℤ] K := ((f 0).toAddMonoidHom.codRestrict K (fun x =>
      h0.le (LinearMap.mem_range_self (f 0) x))).toIntLinearMap
    let inc : K →ₗ[ℤ] P 0 := K.subtype.toIntLinearMap
    have hK : ArtinAllFieldsProofs.Dim.Vanishes (kerRep (ρP 0) ρ e he) (b + D) := by
      refine ih (fun i => P (i + 1)) (fun i => ρP (i + 1)) (fun i => f (i + 1)) K _ e'
        (fun i g => hf (i + 1) g)
        (fun g => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (hf 0 g) x))
        ?_ ?_ (fun i => hn (i + 1)) (fun i hi => hsub (i + 1) (by omega)) (fun i => hv (i + 1))
      · intro y
        obtain ⟨x, hx⟩ := h0.ge y.2
        exact ⟨x, Subtype.ext hx⟩
      · refine (hn 0).trans (Submodule.ext fun x => ?_)
        exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
    refine step inc e (fun g => rfl) he Subtype.coe_injective hs ?_ hK
      (fun i hi => hv 0 i ((Nat.le_add_right b D).trans_lt hi))
    refine Submodule.ext fun x => ?_
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end ArtinAllFieldsLemmas.FiniteResolutionDimensionShift

theorem ArtinAllFieldsProofs.Dim.actShift_holds : ArtinAllFieldsProofs.Dim.ActShift := by
  unfold ArtinAllFieldsProofs.Dim.ActShift
  intro Γ _ D b
  exact ArtinAllFieldsLemmas.FiniteResolutionDimensionShift.shift b D
