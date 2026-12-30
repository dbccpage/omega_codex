import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
section LA
variable {T T' : Type} [CommRing T] [CommRing T'] {V V' : Type} [AddCommGroup V] [Module T V]
  [AddCommGroup V'] [Module T' V'] {N : ℕ}
def Fr (f : Fin N → V) (A : Module.End T V) (c : T) : Prop :=
  LinearIndependent T f ∧ Submodule.span T (Set.range f) = LinearMap.ker (A - c • (1 : Module.End T V))
variable [Algebra T T'] (e : T' ⊗[T] V ≃ₗ[T'] V')
open Obj in
theorem ker_base_change (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0) :
    ∃ F : T' ⊗[T] LinearMap.ker (A - algebraMap T (Module.End T V) c) ≃ₗ[T']
      LinearMap.ker (Φ e A - algebraMap T' (Module.End T' V') (algebraMap T T' c)),
      ∀ m, (F (1 ⊗ₜ m) : V') = e (1 ⊗ₜ (m : V)) := by
  set K := LinearMap.ker (A - algebraMap T (Module.End T V) c) with hK
  obtain ⟨w, hw⟩ := hu
  set ui : T := ↑w⁻¹
  have hc : ui * (c - c') = 1 := by rw [← hw]; exact Units.inv_mul w
  set P : Module.End T V := ui • (A - algebraMap T _ c') with hP
  have hPK : ∀ v, P v ∈ K := fun v => by
    rw [hK, LinearMap.mem_ker, hP, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, h, LinearMap.zero_apply,
      smul_zero]
  have hfix : ∀ x ∈ K, P x = x := fun x hx => by
    have hx' : A x = c • x := by
      have := LinearMap.mem_ker.1 hx
      rwa [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
    rw [hP, LinearMap.smul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply, hx', ← sub_smul, smul_smul, hc,
      one_smul]
  let r : V →ₗ[T] K := LinearMap.codRestrict K P hPK
  have hrs : r ∘ₗ K.subtype = LinearMap.id := by
    ext ⟨x, hx⟩
    exact hfix x hx
  have hsr : K.subtype ∘ₗ r = P := by ext v; rfl
  let F : T' ⊗[T] K →ₗ[T'] V' := e.toLinearMap ∘ₗ K.subtype.baseChange T'
  have hinj : Function.Injective F := by
    refine Function.LeftInverse.injective (g := r.baseChange T' ∘ₗ e.symm.toLinearMap) fun z => ?_
    simp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply (r.baseChange T'), ← LinearMap.baseChange_comp, hrs, LinearMap.baseChange_id,
      LinearMap.id_apply]
  have hrange : LinearMap.range F = LinearMap.ker (Φ e A - algebraMap T' (Module.End T' V') (algebraMap T T' c)) := by
    have hPalg : Φ e P = algebraMap T' _ (algebraMap T T' ui) * (Φ e A - algebraMap T' _ (algebraMap T T' c')) := by
      rw [hP, Algebra.smul_def, map_mul, map_sub, Φ_alg, Φ_alg]
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, ← Φ_alg e, ← map_sub]
      show Φ e _ (e _) = 0
      rw [Φ_apply, ← LinearMap.comp_apply ((A - algebraMap T _ c).baseChange T'), ← LinearMap.baseChange_comp]
      have : (A - algebraMap T _ c) ∘ₗ K.subtype = 0 := by ext ⟨x, hx⟩; exact LinearMap.mem_ker.1 hx
      rw [this, LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]
    · intro y hy
      have hy' : Φ e A y = algebraMap T T' c • y := by
        have := LinearMap.mem_ker.1 hy
        rwa [LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at this
      have h1 : Φ e P y = y := by
        rw [hPalg, Module.End.mul_apply, Module.algebraMap_end_apply, LinearMap.sub_apply, hy',
          Module.algebraMap_end_apply, ← sub_smul, ← map_sub, smul_smul, ← map_mul, hc, map_one, one_smul]
      obtain ⟨z, rfl⟩ := e.surjective y
      refine ⟨r.baseChange T' z, ?_⟩
      rw [← h1, Φ_apply, ← hsr, LinearMap.baseChange_comp]; rfl
  refine ⟨(LinearEquiv.ofInjective F hinj).trans (LinearEquiv.ofEq _ _ hrange), fun m => ?_⟩
  rfl
theorem fr_of_basis {K : Submodule T' V'} (b : Module.Basis (Fin N) T' K) {A : Module.End T' V'} {c : T'}
    (hK : K = LinearMap.ker (A - algebraMap T' (Module.End T' V') c)) : Fr (fun j => (b j : V')) A c := by
  refine ⟨b.linearIndependent.map' K.subtype (Submodule.ker_subtype _), ?_⟩
  rw [← Algebra.algebraMap_eq_smul_one, ← hK]
  have h2 := congrArg (Submodule.map K.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
  exact h2
theorem basis_of_fr {f : Fin N → V} {A : Module.End T V} {c : T} (hf : Fr f A c) :
    ∃ b : Module.Basis (Fin N) T (LinearMap.ker (A - algebraMap T (Module.End T V) c)), ∀ j, (b j : V) = f j := by
  have e : Submodule.span T (Set.range f) = LinearMap.ker (A - algebraMap T (Module.End T V) c) := by
    rw [Algebra.algebraMap_eq_smul_one]; exact hf.2
  refine ⟨(Module.Basis.span hf.1).map (LinearEquiv.ofEq _ _ e), fun j => ?_⟩
  simp [Module.Basis.span_apply]
open Obj in
theorem Fr.of_basis (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0)
    (b : Module.Basis (Fin N) T' (T' ⊗[T] LinearMap.ker (A - algebraMap T (Module.End T V) c))) :
    ∃ f : Fin N → V', Fr f (Φ e A) (algebraMap T T' c) := by
  obtain ⟨F, -⟩ := ker_base_change e A c c' hu h
  exact ⟨_, fr_of_basis (b.map F) rfl⟩
open Obj in
theorem Fr.bc (A : Module.End T V) (c c' : T) (hu : IsUnit (c - c'))
    (h : (A - algebraMap T _ c) * (A - algebraMap T _ c') = 0) {f : Fin N → V} (hf : Fr f A c) :
    Fr (fun j => e (1 ⊗ₜ f j)) (Φ e A) (algebraMap T T' c) := by
  obtain ⟨F, hF⟩ := ker_base_change e A c c' hu h
  obtain ⟨b, hb⟩ := basis_of_fr hf
  have := fr_of_basis ((Algebra.TensorProduct.basis T' b).map F) (K := _) (A := Φ e A) (c := algebraMap T T' c) rfl
  convert this using 2 with j
  rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hF, hb]
end LA
section Tan
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {g g' : ℕ}
  {X : AbS T g} {X₁ : AbS T' g} {X₂ : AbS T'' g} {Y : AbS T g'} {Y₁ : AbS T' g'}
def IsTangentVectorBaseChange (ψ : T →+* T') (d : X.Lie) (d₁ : X₁.Lie) (gA : X₁.A ⟶ X.A) (v : d.V) (v₁ : d₁.V) : Prop :=
  IsTangentBaseChange ψ d d₁ gA (fun _ : Unit => v) (fun _ => v₁)
theorem tangentBaseChange_iff_forall {ψ : T →+* T'} {d : X.Lie} {d₁ : X₁.Lie} {gA : X₁.A ⟶ X.A} {I : Type} {f : I → d.V}
    {f₁ : I → d₁.V} : IsTangentBaseChange ψ d d₁ gA f f₁ ↔ ∀ j, IsTangentVectorBaseChange ψ d d₁ gA (f j) (f₁ j) :=
  ⟨fun h j A _ _ J hJ a _ => h A J hJ a j, fun h A _ _ J hJ a j => h j A J hJ a ()⟩
theorem tan_uniq {ψ : T →+* T'} {gA : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ gA) {d : X.Lie} {d₁ : X₁.Lie} {v : d.V}
    {w w' : d₁.V} (h : IsTangentVectorBaseChange ψ d d₁ gA v w) (h' : IsTangentVectorBaseChange ψ d d₁ gA v w') : w = w' := by
  have e1 := h (Lie.Ex T' T') (Lie.Ex.J T' T') Lie.Ex.J_sq (Lie.Ex.jE T' T' 1) ()
  have e2 := h' (Lie.Ex T' T') (Lie.Ex.J T' T') Lie.Ex.J_sq (Lie.Ex.jE T' T' 1) ()
  have e3 : d₁.τ (Lie.Ex T' T') (Lie.Ex.J T' T') Lie.Ex.J_sq (Lie.Ex.jE T' T' 1 ⊗ₜ w) =
      d₁.τ (Lie.Ex T' T') (Lie.Ex.J T' T') Lie.Ex.J_sq (Lie.Ex.jE T' T' 1 ⊗ₜ w') :=
    Subtype.ext (hb.pb.hom_ext (e1.trans e2.symm) (by
      rw [(d₁.τ _ _ _ _).2, (d₁.τ _ _ _ _).2]))
  have e4 : Lie.tS d₁ T' (1 ⊗ₜ w) = Lie.tS d₁ T' (1 ⊗ₜ w') := by rw [Lie.tS_tmul_eq_tau_tmul, Lie.tS_tmul_eq_tau_tmul]; exact e3
  exact (TensorProduct.lid T' _).symm.injective (by simpa using Lie.tangentPoint_injective d₁ T' e4)
theorem tan_e [Algebra T T'] {gA : X₁.A ⟶ X.A} (hb : IsBC (algebraMap T T') X X₁ gA) (d : X.Lie) (d₁ : X₁.Lie) :
    ∃ e : T' ⊗[T] d.V ≃ₗ[T'] d₁.V, (∀ v, IsTangentVectorBaseChange (algebraMap T T') d d₁ gA v (e (1 ⊗ₜ v))) ∧
    ∀ (T'' : Type) [CommRing T''] [Algebra T T''] [Algebra T' T''] [IsScalarTower T T' T'']
      (I : Ideal T'') (h : I * I = ⊥) (a : I) (v : d.V),
      (d₁.τ T'' I h (a ⊗ₜ e (1 ⊗ₜ v))).1 ≫ gA = (d.τ T'' I h (a ⊗ₜ v)).1 := by
  obtain ⟨e, he⟩ := lieBC_holds T T' g X X₁ gA hb d d₁
  refine ⟨e, fun v A _ _ J h a _ => ?_, he⟩
  letI : Algebra T A := ((algebraMap T' A).comp (algebraMap T T')).toAlgebra
  haveI : IsScalarTower T T' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact he A J h a v
theorem tan_comp {ψ : T →+* T'} {χ : T' →+* T''} {d : X.Lie} {d₁ : X₁.Lie} {d₂ : X₂.Lie} {a : X₁.A ⟶ X.A}
    {b : X₂.A ⟶ X₁.A} {I : Type} {f : I → d.V} {f₁ : I → d₁.V} {f₂ : I → d₂.V} (h : IsTangentBaseChange ψ d d₁ a f f₁)
    (h' : IsTangentBaseChange χ d₁ d₂ b f₁ f₂) : IsTangentBaseChange (χ.comp ψ) d d₂ (b ≫ a) f f₂ := by
  intro A _ _ J hJ c j
  letI i1 : Algebra T' A := ((algebraMap T'' A).comp χ).toAlgebra
  have e2 := h' A J hJ c j
  have e1 := h A J hJ c j
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a) e2).trans e1)
theorem tan_D {ψ : T →+* T'} {a : X₁.A ⟶ X.A} {b : Y₁.A ⟶ Y.A} {dX : X.Lie} {dX₁ : X₁.Lie} {dY : Y.Lie}
    {dY₁ : Y₁.Lie} {Φ : Hom X Y} {Φ₁ : Hom X₁ Y₁} (h : Hom.m Φ₁ ≫ b = a ≫ Hom.m Φ) {D : dX.V →ₗ[T] dY.V}
    {D₁ : dX₁.V →ₗ[T'] dY₁.V} (hD : Lie.IsDifferentialOf dX dY Φ D) (hD₁ : Lie.IsDifferentialOf dX₁ dY₁ Φ₁ D₁) {v : dX.V} {v₁ : dX₁.V}
    (hv : IsTangentVectorBaseChange ψ dX dX₁ a v v₁) : IsTangentVectorBaseChange ψ dY dY₁ b (D v) (D₁ v₁) := by
  intro A _ _ J hJ c _
  letI : Algebra T A := ((algebraMap T' A).comp ψ).toAlgebra
  have e1 := hv A J hJ c ()
  have e2 := congrArg Subtype.val (hD₁ A J hJ c v₁)
  have e3 := congrArg Subtype.val (hD A J hJ c v)
  rw [Hom.app_val] at e2 e3
  show (dY₁.τ A J hJ (c ⊗ₜ D₁ v₁)).1 ≫ b = (dY.τ A J hJ (c ⊗ₜ D v)).1
  rw [← e2, ← e3, Category.assoc, h, ← Category.assoc]
  exact congrArg (· ≫ Hom.m Φ) e1
end Tan
end Om
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Om
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
  {B B' T T' T'' : Type} [CommRing B] [CommRing B'] [CommRing T] [CommRing T'] [CommRing T'']
theorem moduli_localBaseChange_of_baseChange {φ : T →+* T'} {u : NaiveModuliObject₂ i T} {u' : NaiveModuliObject₂ i T'} {g : u'.X.A ⟶ u.X.A} (h : u.IsNaiveObjectBaseChange₂ φ u' g) :
    Md.NaiveObjectLocalBaseChange φ u u' g :=
  ⟨⟨h.1, Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso h.2.2.1, h.2.2.2.1⟩, h.2.1, h.2.2.2.2⟩
theorem moduli_localBaseChange_cancel {φ : T →+* T'} {ψ : T' →+* T''} {χ : T →+* T''} {u : NaiveModuliObject₂ i T} {u' : NaiveModuliObject₂ i T'} {u'' : NaiveModuliObject₂ i T''}
    {a : u'.X.A ⟶ u.X.A} {c : u''.X.A ⟶ u.X.A} (h : Md.NaiveObjectLocalBaseChange φ u u' a) (h' : Md.NaiveObjectLocalBaseChange χ u u'' c) (e : ψ.comp φ = χ) :
    ∃ b, b ≫ a = c ∧ Md.NaiveObjectLocalBaseChange ψ u' u'' b := by
  subst e
  obtain ⟨b, hb, hB⟩ := h.b.cancel h'.b rfl
  refine ⟨b, hb, hB, fun r => ?_, fun j => ?_⟩
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.ι, Category.assoc, h.ι, ← Category.assoc, hb]
    · have w := hB.bc.pb.w
      have o1 : Md.em (u'.ι r) ≫ u'.X.f = u'.X.f := Hom.over _
      have o2 : Md.em (u''.ι r) ≫ u''.X.f = u''.X.f := Hom.over _
      rw [Category.assoc, w, ← Category.assoc, o2, Category.assoc, o1, w]
  · apply h.b.bc.pb.hom_ext
    · rw [Category.assoc, hb, h'.Q, Category.assoc, h.Q, Cl.specMap_comp_eq₁₃, Category.assoc]
    · have w := hB.bc.pb.w
      rw [Category.assoc, w, ← Category.assoc, (u''.Q j).2, Category.assoc, (u'.Q j).2]; simp
section
variable {g : ℕ} {X : AbS T g} {X₁ : AbS T' g} {X₂ : AbS T'' g}
theorem tan_cancel {φ : T →+* T'} {ψ : T' →+* T''} {a : X₁.A ⟶ X.A} {G : X₂.A ⟶ X₁.A} (hb : IsBC φ X X₁ a)
    (hG : IsBC ψ X₁ X₂ G) {d : X.Lie} {d₁ : X₁.Lie} {d₂ : X₂.Lie} {I : Type} {f : I → d.V} {f₁ : I → d₁.V}
    {f₂ : I → d₂.V} (h : IsTangentBaseChange φ d d₁ a f f₁) (h' : IsTangentBaseChange (ψ.comp φ) d d₂ (G ≫ a) f f₂) :
    IsTangentBaseChange ψ d₁ d₂ G f₁ f₂ := by
  intro A _ _ J hJ c j
  letI i1 : Algebra T' A := ((algebraMap T'' A).comp ψ).toAlgebra
  apply hb.pb.hom_ext
  · have e1 := h A J hJ c j
    have e2 := h' A J hJ c j
    exact (Category.assoc _ _ _).trans (e2.trans e1.symm)
  · rw [Category.assoc, hG.pb.w, ← Category.assoc, (d₂.τ _ _ _ _).2, (d₁.τ _ _ _ _).2]
    exact (Cl.specMap_comp_eq₁₃ _ _).symm
theorem tan_lin {ψ : T →+* T'} {a : X₁.A ⟶ X.A} (hb : IsBC ψ X X₁ a) {d : X.Lie} {d₁ : X₁.Lie} {n : ℕ}
    {I : Type} {f : I → d.V} {f₁ : I → d₁.V} {f' : Fin n → d.V} {f₁' : Fin n → d₁.V}
    (h : IsTangentBaseChange ψ d d₁ a f f₁) (h' : IsTangentBaseChange ψ d d₁ a f' f₁') (m : I → Fin n → T)
    (hm : ∀ j, f j = ∑ l, m j l • f' l) : ∀ j, f₁ j = ∑ l, ψ (m j l) • f₁' l := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, -⟩ := tan_e hb d d₁
  have u1 : ∀ j, f₁ j = e (1 ⊗ₜ f j) := fun j => tan_uniq hb (tangentBaseChange_iff_forall.1 h j) (h1 _)
  have u2 : ∀ j, f₁' j = e (1 ⊗ₜ f' j) := fun j => tan_uniq hb (tangentBaseChange_iff_forall.1 h' j) (h1 _)
  intro j
  rw [u1, hm, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [u2, TensorProduct.tmul_smul, ← algebraMap_smul T' (m j l), map_smul]; rfl
end
theorem isEigenspaceFrame_baseChange {ψ : T →+* T'} {X : AbS T D.g} {X₁ : AbS T' D.g} {gA : X₁.A ⟶ X.A} {ι : D.O →+* End X}
    {ι₁ : D.O →+* End X₁} (hb : IsBC ψ X X₁ gA)
    (hι : ∀ b, Hom.m (End.h (ι₁ b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) {d : X.Lie} {d₁ : X₁.Lie}
    {Da : Module.End T d.V} {Da₁ : Module.End T' d₁.V} (hD : Lie.IsDifferentialOf d d (End.h (ι D.a)) Da)
    (hD₁ : Lie.IsDifferentialOf d₁ d₁ (End.h (ι₁ D.a)) Da₁) (s : NumberField.RingOfIntegers k →+* T) (hs : IsUnit (s D.dis))
    {N : ℕ} {f : Fin N → d.V} {f₁ : Fin N → d₁.V} (hf : Fr f Da (s (D.τ D.a))) (ht : IsTangentBaseChange ψ d d₁ gA f f₁) :
    Fr f₁ Da₁ (ψ (s (D.τ D.a))) := by
  let _ := ψ.toAlgebra
  obtain ⟨e, h1, he⟩ := tan_e hb d d₁
  obtain ⟨Dv, hDv⟩ := Obj.diffHom lieD_holds d ι
  have e0 : Dv D.a = Da := (lieD_holds T D.g D.g X X d d _).unique (hDv _) hD
  have e1 : Obj.Φ e Da = Da₁ := (lieD_holds T' D.g D.g X₁ X₁ d₁ d₁ _).unique
    (Obj.isDifferential_baseChange hb d d₁ e he (hι _) _ hD) hD₁
  have hu : IsUnit (s (D.τ D.a) - s (D.τ D.a')) := by rw [← map_sub]; exact hs
  have hq := Obj.quad D Dv s
  rw [e0] at hq
  have h3 := Fr.bc e Da _ _ hu hq hf
  have hf₁ : f₁ = fun j => e (1 ⊗ₜ f j) := funext fun j => tan_uniq hb (tangentBaseChange_iff_forall.1 ht j) (h1 _)
  rw [hf₁, ← e1]; exact h3
theorem fr_mat {V : Type} [AddCommGroup V] [Module T V] {n : ℕ} {A : Module.End T V} {c : T} {b b' : Fin n → V}
    (h : Fr b A c) (h' : Fr b' A c) : ∃ m m' : Matrix (Fin n) (Fin n) T, (∀ j, b j = ∑ l, m j l • b' l) ∧
      (∀ j, b' j = ∑ l, m' j l • b l) ∧ m * m' = 1 := by
  have e1 : ∀ j, ∃ r : Fin n → T, ∑ l, r l • b' l = b j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun T).1 (by rw [h'.2, ← h.2]; exact Submodule.subset_span ⟨j, rfl⟩)
  have e2 : ∀ j, ∃ r : Fin n → T, ∑ l, r l • b l = b' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun T).1 (by rw [h.2, ← h'.2]; exact Submodule.subset_span ⟨j, rfl⟩)
  choose m hm using e1
  choose m' hm' using e2
  refine ⟨Matrix.of m, Matrix.of m', fun j => (hm j).symm, fun j => (hm' j).symm, ?_⟩
  ext j r
  have key : ∑ q, ((Matrix.of m * Matrix.of m') j q - (1 : Matrix (Fin n) (Fin n) T) j q) • b q = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_comm, sub_eq_zero, ← hm j]
    simp only [mul_smul, ← Finset.smul_sum, hm']
  have := Fintype.linearIndependent_iff.1 h.1 _ key r
  exact sub_eq_zero.1 this
structure LieVectorFamily₂ (i : Lev D) (B : Type) [CommRing B] : Type 1 where
  u : NaiveModuliObject₂ i B
  d : u.X.Lie
  f : Fin D.N → d.V
def IsFr (C : LieVectorFamily₂ i B) (φ : B →+* T) (v : NaiveModuliObject₂ i T) (e : v.X.Lie) (g : v.X.A ⟶ C.u.X.A) (b : Fin D.N → e.V) : Prop :=
  Md.NaiveObjectLocalBaseChange φ C.u v g ∧ IsTangentBaseChange φ C.d e g C.f b
theorem pair {C : LieVectorFamily₂ i B} {C' : LieVectorFamily₂ i B'} {φ : B →+* T} {φ' : B' →+* T} {v : NaiveModuliObject₂ i T} {e : v.X.Lie}
    {g : v.X.A ⟶ C.u.X.A} {g' : v.X.A ⟶ C'.u.X.A} {b b' : Fin D.N → e.V} (h : IsFr C φ v e g b)
    (h' : IsFr C' φ' v e g' b') (m : Fin D.N → Fin D.N → T) (hm : ∀ j, b j = ∑ l, m j l • b' l) {ψ : T →+* T'}
    {v₂ : NaiveModuliObject₂ i T'} {e₂ : v₂.X.Lie} {g₂ : v₂.X.A ⟶ C.u.X.A} {g₂' : v₂.X.A ⟶ C'.u.X.A} {b₂ b₂' : Fin D.N → e₂.V}
    (h₂ : IsFr C (ψ.comp φ) v₂ e₂ g₂ b₂) (h₂' : IsFr C' (ψ.comp φ') v₂ e₂ g₂' b₂') (hn : IsUnit (i.n : T')) :
    ∀ j, b₂ j = ∑ l, ψ (m j l) • b₂' l := by
  obtain ⟨G, hG, nG⟩ := moduli_localBaseChange_cancel h.1 h₂.1 rfl
  obtain ⟨G', hG', nG'⟩ := moduli_localBaseChange_cancel h'.1 h₂'.1 rfl
  obtain rfl : G = G' := nG.b.uniq i.hn hn nG'.b
  have t1 : IsTangentBaseChange ψ e e₂ G b b₂ := tan_cancel h.1.b.bc nG.b.bc h.2 (by rw [hG]; exact h₂.2)
  have t2 : IsTangentBaseChange ψ e e₂ G b' b₂' := tan_cancel h'.1.b.bc nG.b.bc h'.2 (by rw [hG']; exact h₂'.2)
  exact tan_lin nG.b.bc t1 t2 m hm
end Om
end UnitaryShimuraModels
end
end
