import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Basic
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.DualLattice

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Matrix Module

variable {p n : ℕ} [Fact p.Prime] {P E : Type} [Group P] [Group E] [TopologicalSpace E] {L : Subgroup E}
  (π : P →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

structure UniversalCocycle (D : Type) [AddCommGroup D] [Module ℤ_[p] D] extends
    DualLattice π (cocycleSpace σ) D where
  cocycle : L → D
  toHom_cocycle : ∀ x z, toHom (cocycle x) z = z.1 x
  mem_span : ∀ d, d ∈ Submodule.span ℤ_[p] (Set.range fun x : P × L => act x.1 (cocycle x.2))
  continuous : ∀ ℓ : D →+ ZMod p, Continuous fun x => ℓ (cocycle x)
  exists_eq : ∀ x, ∃ a, π a = σ x

variable {π σ}

theorem exists_universalCocycle [Finite P] [IsTopologicallyFG L] (h : ∀ x, ∃ a, π a = σ x) :
    ∃ (D : Type) (_ : AddCommGroup D) (_ : Module ℤ_[p] D), Module.Finite ℤ_[p] D ∧
      Nonempty (UniversalCocycle π σ D) := by
  obtain ⟨S, hS, hgen⟩ := IsTopologicallyFG.exists_finite (H := L)
  have := hS.to_subtype
  let r : Representation ℤ_[p] P (cocycleSpace σ →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p) :=
    { toFun a := LinearMap.compRight ℤ_[p] (π a).mulVecLin
      map_one' := LinearMap.ext fun f => LinearMap.ext fun z => show π 1 *ᵥ f z = f z by simp
      map_mul' a b := LinearMap.ext fun f => LinearMap.ext fun z =>
        show π (a * b) *ᵥ f z = π a *ᵥ π b *ᵥ f z by simp }
  let D := Submodule.span ℤ_[p] (Set.range fun x : P × S => r x.1 (evaluation _ x.2.1))
  have hD : D.FG := Submodule.fg_span (Set.finite_range _)
  have stable (a) : D ≤ D.comap (r a) := Submodule.span_le.2 <| Set.range_subset_iff.2 fun x =>
    Submodule.subset_span ⟨(a * x.1, x.2), LinearMap.congr_fun (r.map_mul a x.1) _⟩
  have shift (x y : L) (hy : evaluation _ y ∈ D) : evaluation _ (x * y) ∈ D ↔ evaluation _ x ∈ D := by
    obtain ⟨a, ha⟩ := h x
    rw [show evaluation _ (x * y) = evaluation _ x + r a (evaluation _ y) from
      LinearMap.ext fun z => (z.2.2 x y).trans (by rw [← ha]; rfl)]
    exact D.add_mem_iff_left (stable a hy)
  have one : evaluation _ 1 ∈ D := by
    rw [show evaluation (cocycleSpace σ) 1 = 0 from LinearMap.ext fun z => by simpa using z.2.2 1 1]
    exact D.zero_mem
  have mem (x) : evaluation _ x ∈ D := hgen.mem
    (U := { carrier := {x | evaluation _ x ∈ D}
            one_mem' := one
            mul_mem' := fun hx hy => (shift _ _ hy).2 hx
            inv_mem' := fun {x} hx => (shift x⁻¹ x hx).1 (by rwa [inv_mul_cancel]) })
    (isClosed_setOf_mem hD fun z => z.2.1)
    (fun x hx => Submodule.subset_span ⟨(1, ⟨x, hx⟩), LinearMap.congr_fun r.map_one _⟩) x
  refine ⟨D, inferInstance, inferInstance, Module.Finite.iff_fg.2 hD, ⟨{
    act := r.subrepresentation D stable
    toHom := D.subtype
    injective := Subtype.val_injective
    toHom_act := fun _ _ _ => rfl
    separates := fun z hz => Subtype.ext (funext fun x => hz ⟨_, mem x⟩)
    cocycle := fun x => ⟨_, mem x⟩
    toHom_cocycle := fun _ _ => rfl
    mem_span := fun d => ?_
    continuous := continuous_functional hD fun z => z.2.1
    exists_eq := h }⟩⟩
  refine Submodule.span_mono ?_ (Submodule.eq_top_iff'.1 Submodule.span_span_coe_preimage d)
  exact fun _ ⟨x, hx⟩ => ⟨(x.1, x.2), Subtype.ext hx⟩

theorem exists_end_cocycleSpace {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)} (f : L →ₜ* L)
    (hf : ∀ x, σ (f x) = σ x) (hZ : ∀ z ∈ Z, z ∘ f ∈ Z) (k : PadicAlgCl p) :
    ∃ F : End (PadicAlgCl p) (cocycleSpace σ), (∀ z, z.1 ∈ Z → (F z).1 ∈ Z) ∧
      ∀ z x, (F z).1 x = k • z.1 (f x * x⁻¹) := by
  have comp (z) (hz : IsCocycle σ z) : z ∘ f ∈ cocycleSpace σ :=
    ⟨hz.1.comp f.continuous, fun x y => by simp only [Function.comp, map_mul f, hz.2, hf]⟩
  have key (z) (hz : IsCocycle σ z) (x : L) : z (f x) - z x = z (f x * x⁻¹) := by
    have := hz.2 (f x * x⁻¹) x
    rw [inv_mul_cancel_right, σ.map_mul, hf, ← σ.map_mul, mul_inv_cancel, σ.map_one, one_mulVec] at this
    exact sub_eq_of_eq_add this
  obtain ⟨F, hF⟩ : ∃ F : End (PadicAlgCl p) (L → Fin n → PadicAlgCl p), ∀ z, F z = k • (z ∘ f - z) :=
    ⟨k • (LinearMap.funLeft _ _ f - 1), fun _ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, End.one_apply]; rfl⟩
  have keeps (Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)) (h : ∀ z ∈ Z, z ∘ f ∈ Z) :
      ∀ z ∈ Z, F z ∈ Z := fun z hz => hF z ▸ Z.smul_mem k (Z.sub_mem (h z hz) hz)
  refine ⟨F.restrict (keeps (cocycleSpace σ) comp), fun z => keeps Z hZ z, fun z x => ?_⟩
  change F z x = _
  rw [hF, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, key z z.2]

namespace DualLattice

variable {X D : Type} [AddCommGroup X] [Module (PadicAlgCl p) X] [AddCommGroup D] [Module ℤ_[p] D]
  (M : DualLattice π X D) (Z : Submodule (PadicAlgCl p) X)

def residualOperators : Subalgebra (ZMod p) (End (ZMod p) M.functionals) where
  carrier := {r | ∃ T ∈ M.operators Z, ∀ (ℓ : M.functionals) d, ℓ.1 (T d) = (r ℓ).1 d}
  mul_mem' := fun ⟨S, hS, eS⟩ ⟨T, hT, eT⟩ => ⟨T * S, mul_mem hT hS, fun _ _ => (eT _ _).trans (eS _ _)⟩
  add_mem' := fun ⟨S, hS, eS⟩ ⟨T, hT, eT⟩ => ⟨S + T, add_mem hS hT, fun _ _ => by simp [eS, eT]⟩
  algebraMap_mem' c := ⟨(c.val : ℕ), natCast_mem _ _, fun ℓ d =>
    (map_nsmul ℓ.1 c.val d).trans (by rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; rfl)⟩

variable {Z} in
def residual {T : End ℤ_[p] D} (hT : T ∈ M.operators Z) : End (ZMod p) M.functionals where
  toFun ℓ := ⟨ℓ.1.comp T.toAddMonoidHom, fun a d => (congrArg ℓ.1 (M.apply_act hT a d)).trans (ℓ.2 _ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_transpose (F : End (PadicAlgCl p) X) (hZ : ∀ z ∈ Z, F z ∈ Z) {ι : Type} (c e : ι → D)
    (hc : ∀ d, d ∈ Submodule.span ℤ_[p] (Set.range fun x : P × ι => M.act x.1 (c x.2)))
    (h : ∀ i z, M.toHom (e i) z = M.toHom (c i) (F z)) : ∃ T ∈ M.operators Z, ∀ i, T (c i) = e i := by
  have (d : D) : d ∈ (LinearMap.range M.toHom).comap (M.toHom.compl₂ F) := by
    refine Submodule.span_le.2 ?_ (hc d)
    rintro _ ⟨x, rfl⟩
    exact ⟨M.act x.1 (e x.2), LinearMap.ext fun z => by simp only [LinearMap.compl₂_apply, M.toHom_act, h]⟩
  obtain ⟨T, hT⟩ : ∃ T : End ℤ_[p] D, ∀ d z, M.toHom (T d) z = M.toHom d (F z) :=
    ⟨(M.toHom.compl₂ F).codRestrictOfInjective M.toHom M.injective this,
      fun d z => by rw [LinearMap.codRestrictOfInjective_comp_apply]; rfl⟩
  exact ⟨T, ⟨F, hZ, hT⟩, fun i => M.ext_apply fun z => by rw [hT, h]⟩

theorem exists_toHom_eq_smul {a : P} {ξ k : PadicAlgCl p} (ha : π a = ξ • 1)
    (hk : k ∈ Algebra.adjoin ℤ {ξ}) : ∃ f : D → D, ∀ d z, M.toHom (f d) z = k • M.toHom d z := by
  induction hk using Algebra.adjoin_induction with
  | mem k hk => exact ⟨M.act a, fun d z => by rw [M.toHom_act, ha, hk, smul_mulVec, one_mulVec]⟩
  | algebraMap m => exact ⟨(m • ·), fun d z => by rw [map_zsmul, algebraMap_smul]; rfl⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf⟩, f', hf'⟩ := And.intro h h'
    exact ⟨f + f', by simp [hf, hf', add_smul]⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨⟨f, hf⟩, f', hf'⟩ := And.intro h h'
    exact ⟨f ∘ f', by simp [hf, hf', mul_smul]⟩

end DualLattice

namespace UniversalCocycle

variable {D : Type} [AddCommGroup D] [Module ℤ_[p] D] (M : UniversalCocycle π σ D)

theorem cocycle_mul {a : P} {x : L} (ha : π a = σ x) (y : L) :
    M.cocycle (x * y) = M.cocycle x + M.act a (M.cocycle y) :=
  M.ext_apply fun z => by simp only [map_add, LinearMap.add_apply, M.toHom_act, M.toHom_cocycle, ha, z.2.2]

def character : M.functionals →ₗ[ZMod p] Characters p L where
  toFun ℓ := .mk (fun x => ℓ.1 (M.cocycle x)) (M.continuous _) fun x y => by
    obtain ⟨a, ha⟩ := M.exists_eq x
    rw [M.cocycle_mul ha, map_add, ℓ.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem character_apply (ℓ : M.functionals) (x : L) : M.character ℓ x = ℓ.1 (M.cocycle x) := rfl

theorem character_injective : Function.Injective M.character := by
  intro ℓ ℓ' h
  ext d
  refine sub_eq_zero.1 (functional_eq_zero (ℓ.1 - ℓ'.1) ?_ (M.mem_span d))
  rintro _ ⟨x, rfl⟩
  rw [AddMonoidHom.sub_apply, ℓ.2, ℓ'.2, ← character_apply, h, character_apply, sub_self]

theorem exists_operator {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)} (f : L →ₜ* L)
    (hf : ∀ x, σ (f x) = σ x) (hZ : ∀ z ∈ Z, z ∘ f ∈ Z) (k : PadicAlgCl p) (e : L → D)
    (he : ∀ x z, M.toHom (e x) z = k • z.1 (f x * x⁻¹)) :
    ∃ T ∈ M.operators (Z.comap (cocycleSpace σ).subtype), ∀ x, T (M.cocycle x) = e x := by
  obtain ⟨F, hFZ, hF⟩ := exists_end_cocycleSpace f hf hZ k
  refine M.exists_transpose (Z.comap (cocycleSpace σ).subtype) F hFZ M.cocycle e M.mem_span fun x z => ?_
  exact (he x z).trans ((M.toHom_cocycle x _).trans (hF z x)).symm

theorem isThin {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)} (hZ : Z ≤ cocycleSpace σ)
    {F : Finset D} {b : ℕ} (hb : F.card ≤ b) (h : ∀ d, ∃ d' ∈ Submodule.span ℤ_[p] (F : Set D),
      ∀ z ∈ Z.comap (cocycleSpace σ).subtype, M.toHom d z = M.toHom d' z) : IsThin Z b := by
  classical
  let f : D →ₗ[ℤ_[p]] Z →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p := M.toHom.compl₂ (Submodule.inclusion hZ)
  refine ⟨F.image f, Finset.card_image_le.trans hb, fun x => ?_⟩
  obtain ⟨d, hd, e⟩ := h (M.cocycle x)
  rw [Finset.coe_image, Submodule.span_image]
  exact ⟨d, hd, LinearMap.ext fun z => (e ⟨z, hZ z.2⟩ z.2).symm.trans (M.toHom_cocycle _ _)⟩

end UniversalCocycle

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
