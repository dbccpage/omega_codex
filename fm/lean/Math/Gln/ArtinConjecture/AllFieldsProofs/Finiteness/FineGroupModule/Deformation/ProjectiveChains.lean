import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ChangeOfRings
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BaseChange
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Closure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Ch ArtinAllFields.Zeta

section
variable {G R W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R] [AddCommGroup W] [Module R W] {Hs : Subgroup G}

variable (W) in
def indMod (χ : Hs →* Rˣ) : Submodule R (G → W) where
  carrier := {f | IsInd χ f}
  zero_mem' := ⟨fun _ _ => by simp, IsLocallyConstant.const 0, ∅, isCompact_empty, fun _ n => (n rfl).elim⟩
  add_mem' := fun {f g} a b => ⟨fun x h => by simp [a.eqv, b.eqv, smul_add], a.lc.add b.lc, by
    obtain ⟨C, c, s⟩ := a.cpt
    obtain ⟨D, d, t⟩ := b.cpt
    refine ⟨C ∪ D, c.union d, fun x n => ?_⟩
    by_cases z : f x = 0
    · obtain ⟨h, m⟩ := t x fun e => n (by simp [z, e])
      exact ⟨h, .inr m⟩
    · obtain ⟨h, m⟩ := s x z
      exact ⟨h, .inl m⟩⟩
  smul_mem' := fun r f a => ⟨fun x h => by simp only [Pi.smul_apply, a.eqv, smul_comm r], (a.lc.comp (r • ·)), by
    obtain ⟨C, c, s⟩ := a.cpt
    exact ⟨C, c, fun x n => s x fun e => n (by simp [e])⟩⟩

theorem mem_indMod {χ : Hs →* Rˣ} {f : G → W} : f ∈ indMod W χ ↔ IsInd χ f := .rfl

theorem ind_left {χ : Hs →* Rˣ} {f : G → W} (h : IsInd χ f) (g : G) : IsInd χ fun a => f (g * a) := by
  obtain ⟨C, c, s⟩ := h.cpt
  exact ⟨fun a k => by simpa only [mul_assoc] using h.eqv (g * a) k, h.lc.comp_continuous (continuous_const_mul g),
    _, c.image (continuous_const_mul g⁻¹), fun a n => (s _ n).imp fun k m => ⟨_, m, by simp [mul_assoc]⟩⟩

end

section
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)
  {A A₀ : Set (Pos K)} {𝒮 : Submodule R (GA K N → W)}

theorem valid_sys' (h : ∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) : (X.sys 𝒮 A).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp
  ρ_mul _ _ _ := by ext; simp [mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h a m := h a fun F sh => m F fun v k => sh v (le k)
  sub_act _ _ f hf := h f hf _
  null_act _ _ _ h _ m := h _ (BorelIwasawa.inv_mul_mem_support_of_smul X m)

theorem valid_rel' (h : ∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮) : (X.rel 𝒮 A₀ A).Valid :=
  have v (A) : (X.sys 𝒮 A).Valid := valid_sys' X h
  { v A with
    sub_anti := fun _ _ n le _ h => ⟨h.1, (v A₀).null_anti n le h.2⟩
    sub_act := fun γ s f h => ⟨(v A).sub_act γ s f h.1, (v A₀).null_act γ s f h.2⟩ }

end

section
variable {G R R' W W' : Type} [Group G] [TopologicalSpace G] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R' W'] {Hs : Subgroup G} {χ : Hs →* Rˣ}

theorem ind_smul_const {f : G → R} (h : IsInd χ f) (x : W) : IsInd χ fun a => f a • x := by
  obtain ⟨C, c, s⟩ := h.cpt
  refine ⟨fun a k => ?_, h.lc.comp (· • x), C, c, fun a n => s a fun e => n (by simp [e])⟩
  simp only [h.eqv a k, Units.smul_def, smul_eq_mul, mul_smul]

theorem ind_map {φ : R →+* R'} {χ' : Hs →* R'ˣ} (e : ∀ h, (χ' h : R') = φ (χ h)) (w : W →ₛₗ[φ] W') {f : G → W} (h : IsInd χ f) :
    IsInd χ' (w ∘ f) := by
  obtain ⟨C, c, s⟩ := h.cpt
  refine ⟨fun a k => ?_, h.lc.comp w, C, c, fun a n => s a fun z => n (by simp [z])⟩
  simp only [Function.comp_apply, h.eqv a k, Units.smul_def, map_smulₛₗ, e]

end

section
variable {p N : ℕ} [Fact p.Prime] {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R' W'] {φ : R →+* R'}

theorem good_gen [Module.Projective R W] {w : W →ₛₗ[φ] W'} (quo : FrameConstruction.IsQuo (RingHom.ker φ) w)
    {Hs : Subgroup (GA K N)} (cl : IsClosed (Hs : Set (GA K N))) {χ : Hs →* Rˣ} (lc : IsLocallyConstant χ)
    {χ' : Hs →* R'ˣ} (e : ∀ h, (χ' h : R') = φ (χ h))
    {Φ : OrdinaryCoefficientSystem N K R R} {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R' W'} (vΦ : Φ.Valid) (vΨ : Ψ.Valid) (vΨ' : Ψ'.Valid)
    (act : Φ.act = Ψ.act) (act' : Φ.act = Ψ'.act)
    (eqv : ∀ (x : W) γ (f : GA K N → R), (fun a => Φ.ρ γ f a • x) = Ψ.ρ γ fun a => f a • x)
    (eqv' : ∀ (x : W') γ (f : GA K N → R), (fun a => φ (Φ.ρ γ f a) • x) = Ψ'.ρ γ fun a => φ (f a) • x)
    (ceqv : ∀ γ f, w ∘ Ψ.ρ γ f = Ψ'.ρ γ (w ∘ f))
    (Z₀ Z : List (SubspaceFlagVertex K N) → Set (GA K N))
    (sΦ : ∀ s f, f ∈ Φ.sub s ↔ IsInd χ f ∧ ∀ a ∈ Z₀ s, f a = 0)
    (sΨ : ∀ s f, f ∈ Ψ.sub s ↔ IsInd χ f ∧ ∀ a ∈ Z₀ s, f a = 0)
    (sΨ' : ∀ s f, f ∈ Ψ'.sub s ↔ IsInd χ' f ∧ ∀ a ∈ Z₀ s, f a = 0)
    (nΦ : ∀ s f, f ∈ Φ.null s ↔ ∀ a ∈ Z s, f a = 0) (nΨ : ∀ s f, f ∈ Ψ.null s ↔ ∀ a ∈ Z s, f a = 0)
    (nΨ' : ∀ s f, f ∈ Ψ'.null s ↔ ∀ a ∈ Z s, f a = 0) :
    Module.Projective R Ψ.Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ) (change w Ψ Ψ') := by
  let := φ.toAlgebra
  let := Module.compHom W' φ
  have : IsScalarTower R R' W' := .of_algebraMap_smul fun _ _ => rfl
  have ind' (f : GA K N → W') : IsInd χ f ↔ IsInd χ' f := by
    constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨fun x h => ?_, b, c⟩ <;> rw [a x h]
    · show φ (χ h : R) • f x = (χ' h : R') • f x
      rw [e]
    · show (χ' h : R') • f x = φ (χ h : R) • f x
      rw [e]
  choose ι b i z k using fun s => BorelIwasawa.tower.exists_basis (R := R) cl lc (Z₀ s) (Z s)
  have isb {V : Type} [AddCommGroup V] [Module R V] {R₁ : Type} [CommRing R₁] [Module R₁ V] (S M : Submodule R₁ (GA K N → V)) (s)
      (hS : ∀ f, f ∈ S → IsInd χ f ∧ ∀ a ∈ Z₀ s, f a = 0) (hM : ∀ f, f ∈ M ↔ ∀ a ∈ Z s, f a = 0) : BorelIwasawa.IsBas (b s) S M :=
    ⟨fun w m => (k s V).1 w ((hM _).1 m), fun f m => by
      obtain ⟨w, h⟩ := (k s V).2 f (hS f m).1 (hS f m).2
      exact ⟨w, (hM _).2 fun a m => by simp [h a m]⟩⟩
  have mem (s j) : b s j ∈ Φ.sub s := (sΦ s _).2 ⟨i s j, z s j⟩
  have pr : Module.Projective R Φ.Ch := vΦ.projective fun s _ =>
    have := (isb (Φ.sub s) (Φ.null s) s (fun f m => (sΦ s f).1 m) (nΦ s)).free (mem s); .of_free
  have sub (s) (f) (m : f ∈ Φ.sub s) (x : W) : (fun a => f a • x) ∈ Ψ.sub s :=
    (sΨ s _).2 ⟨ind_smul_const ((sΦ s f).1 m).1 x, fun a h => by simp [((sΦ s f).1 m).2 a h]⟩
  have sub' (s) (f) (m : f ∈ Φ.sub s) (x : W') : (fun a => f a • x) ∈ Ψ'.sub s :=
    (sΨ' s _).2 ⟨(ind' _).1 (ind_smul_const ((sΦ s f).1 m).1 x), fun a h => by simp [((sΦ s f).1 m).2 a h]⟩
  obtain ⟨E, hE⟩ := BorelIwasawa.exists_tensor (R' := R) (W := W) vΦ vΨ act eqv (fun x s f m => sub s f m x)
    (fun x s f m => (nΨ s _).2 fun a h => by simp [(nΦ s f).1 m a h]) fun s =>
      ⟨ι s, b s, mem s, isb _ _ s (fun f m => (sΦ s f).1 m) (nΦ s), isb _ _ s (fun f m => (sΨ s f).1 m) (nΨ s)⟩
  obtain ⟨E', hE'⟩ := BorelIwasawa.exists_tensor (R' := R') (W := W') vΦ vΨ' act' eqv' (fun x s f m => sub' s f m x)
    (fun x s f m => (nΨ' s _).2 fun a h => by simp [(nΦ s f).1 m a h]) fun s =>
      ⟨ι s, b s, mem s, isb _ _ s (fun f m => (sΦ s f).1 m) (nΦ s),
        isb _ _ s (fun f m => ⟨(ind' f).2 ((sΨ' s f).1 m).1, ((sΨ' s f).1 m).2⟩) (nΨ' s)⟩
  have c : IsChange w Ψ Ψ' := ⟨act.symm.trans act', ceqv,
    fun s f m => (sΨ' s _).2 ⟨ind_map e w ((sΨ s f).1 m).1, fun a h => by simp [((sΨ s f).1 m).2 a h]⟩,
    fun s f m => (nΨ' s _).2 fun a h => by simp [(nΨ s f).1 m a h]⟩
  exact FrameConstruction.good_of_tensor (fun _ _ => rfl) quo c pr (fun s f m x => sub s f m x) ⟨E, hE⟩ E'.toAddEquiv hE'

theorem left_of {V R₁ : Type} [CommRing R₁] [AddCommGroup V] [Module R₁ V] {Hs : Subgroup (GA K N)} {ψ : Hs →* R₁ˣ} {𝒯 : Submodule R₁ (GA K N → V)}
    (h : ∀ f, f ∈ 𝒯 ↔ IsInd ψ f) : ∀ f ∈ 𝒯, ∀ g, (fun a => f (g * a)) ∈ 𝒯 := fun f m g => (h _).2 (ind_left ((h f).1 m) g)

theorem left_of' {V R₁ : Type} [CommRing R₁] [AddCommGroup V] [Module R₁ V] {Hs : Subgroup (GA K N)} {ψ : Hs →* R₁ˣ} :
    ∀ f ∈ indMod V ψ, ∀ g, (fun a => f (g * a)) ∈ indMod V ψ := left_of (ψ := ψ) fun _ => .rfl

variable (X : Side p K) [Module.Projective R W] {w : W →ₛₗ[φ] W'} (quo : FrameConstruction.IsQuo (RingHom.ker φ) w)
    {Hs : Subgroup (GA K N)} (cl : IsClosed (Hs : Set (GA K N))) {χ : Hs →* Rˣ} (lc : IsLocallyConstant χ)
    {χ' : Hs →* R'ˣ} (e : ∀ h, (χ' h : R') = φ (χ h)) {𝒮 : Submodule R (GA K N → W)} {𝒮' : Submodule R' (GA K N → W')}
    (h𝒮 : ∀ f, f ∈ 𝒮 ↔ IsInd χ f) (h𝒮' : ∀ f, f ∈ 𝒮' ↔ IsInd χ' f)
include quo cl lc e h𝒮 h𝒮'

theorem good_sys (A : Set (Pos K)) :
    Module.Projective R (X.sys 𝒮 A).Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.sys 𝒮 A) (X.sys 𝒮' A)) :=
  good_gen quo cl lc e (Φ := X.sys (indMod R χ) A) (valid_sys' X left_of') (valid_sys' X (left_of h𝒮)) (valid_sys' X (left_of h𝒮'))
    rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => ∅) (X.alive A)
    (fun _ _ => by simp [mem_indMod]) (fun _ f => by simp [h𝒮]) (fun _ f => by simp [h𝒮']) (fun _ _ => .rfl) (fun _ _ => .rfl) (fun _ _ => .rfl)

theorem good_rel (A₀ A : Set (Pos K)) :
    Module.Projective R (X.rel 𝒮 A₀ A).Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.rel 𝒮 A₀ A) (X.rel 𝒮' A₀ A)) :=
  good_gen quo cl lc e (Φ := X.rel (indMod R χ) A₀ A) (valid_rel' X left_of') (valid_rel' X (left_of h𝒮)) (valid_rel' X (left_of h𝒮'))
    rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (X.alive A₀) (X.alive A)
    (fun _ _ => .rfl) (fun _ f => and_congr (h𝒮 f) .rfl) (fun _ f => and_congr (h𝒮' f) .rfl) (fun _ _ => .rfl) (fun _ _ => .rfl) (fun _ _ => .rfl)

end

section
variable {p N : ℕ} [Fact p.Prime] {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R' W'] {φ : R →+* R'}
variable (X : Side p K) [Module.Projective R W] {w : W →ₛₗ[φ] W'} (quo : FrameConstruction.IsQuo (RingHom.ker φ) w)
    {Hs V : Subgroup (GA K N)} (hV : IsOpen (V : Set (GA K N))) (cV : IsCompact (V : Set (GA K N))) {χ : Hs →* Rˣ}
    (triv : ∀ h : Hs, (h : GA K N) ∈ V → χ h = 1)
    {χ' : Hs →* R'ˣ} (e : ∀ h, (χ' h : R') = φ (χ h)) {𝒮 : Submodule R (GA K N → W)} {𝒮' : Submodule R' (GA K N → W')}
    (h𝒮 : ∀ f, f ∈ 𝒮 ↔ IsInd χ f) (h𝒮' : ∀ f, f ∈ 𝒮' ↔ IsInd χ' f)
include quo hV cV triv e h𝒮 h𝒮'

theorem triv_map : ∀ h : Hs, (h : GA K N) ∈ V → χ' h = 1 := fun h m => Units.ext (by rw [e, triv h m]; simp)

theorem good_sys_of (A : Set (Pos K)) :
    Module.Projective R (X.sys 𝒮 A).Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.sys 𝒮 A) (X.sys 𝒮' A)) :=
  good_sys X quo Hs.isClosed_topologicalClosure (closureCharacter_lc hV triv) (χ' := closureCharacter χ' hV (triv_map quo hV cV triv e h𝒮 h𝒮'))
    (fun _ => e _) (fun f => (h𝒮 f).trans (isInd_iff_isInd_closure hV triv cV f))
    (fun f => (h𝒮' f).trans (isInd_iff_isInd_closure hV (triv_map quo hV cV triv e h𝒮 h𝒮') cV f)) A

theorem good_rel_of (A₀ A : Set (Pos K)) :
    Module.Projective R (X.rel 𝒮 A₀ A).Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.rel 𝒮 A₀ A) (X.rel 𝒮' A₀ A)) :=
  good_rel X quo Hs.isClosed_topologicalClosure (closureCharacter_lc hV triv) (χ' := closureCharacter χ' hV (triv_map quo hV cV triv e h𝒮 h𝒮'))
    (fun _ => e _) (fun f => (h𝒮 f).trans (isInd_iff_isInd_closure hV triv cV f))
    (fun f => (h𝒮' f).trans (isInd_iff_isInd_closure hV (triv_map quo hV cV triv e h𝒮 h𝒮') cV f)) A₀ A

end

end ArtinAllFieldsProofs.FineGroupModule
