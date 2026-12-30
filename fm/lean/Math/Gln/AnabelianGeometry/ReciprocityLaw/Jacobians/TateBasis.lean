import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj Matrix AbelianCuspForms ProPGrothendieck.FW

variable {K k F F' : Type} [Field K] [Field k] [Field F] [Field F'] [Algebra K k] [Algebra k F]
  [Algebra K F] [Algebra k F'] [Algebra K F'] {ℓ : ℕ} [Fact ℓ.Prime] {J J' : AbelianVariety K}

namespace TateBasis

theorem mapPoint_mapPoint {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra K R]
    [Algebra K S] [Algebra K T] (f : R →ₐ[K] S) (g : S →ₐ[K] T) (x : Point J R) :
    mapPoint J g (mapPoint J f x) = mapPoint J (g.comp f) x := by
  ext1
  exact (Spec.map_comp_assoc (CommRingCat.ofHom (f : R →+* S)) (CommRingCat.ofHom (g : S →+* T))
    x.left).symm

theorem mapPoint_symm {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R ≃ₐ[K] S) (x : Point J R) :
    mapPoint J f.symm.toAlgHom (mapPoint J f.toAlgHom x) = x := by
  rw [mapPoint_mapPoint, show f.symm.toAlgHom.comp f.toAlgHom = AlgHom.id K R by ext; simp]
  ext1
  exact (congrArg (· ≫ x.left) (Spec.map_id (.of R))).trans (Category.id_comp _)

theorem mapPoint_eq_self {F₀ : Type} [Field F₀] [Algebra K F₀] (e : F₀ →ₐ[K] F) (s : F ≃ₐ[K] F)
    (hs : ∀ z, s (e z) = e z) (α : Point J F₀) :
    mapPoint J s.toAlgHom (mapPoint J e α) = mapPoint J e α := by
  rw [mapPoint_mapPoint, show s.toAlgHom.comp e = e from AlgHom.ext hs]

end TateBasis

structure IsTateBasis (α : Point J F) (a : Pl k F → Point J k) (T : Tate ℓ J)
    (θ : AlgebraicClosure K ≃ₐ[K] k) (b : (Fin T.N → ℚ_[ℓ]) →+ To k F) : Prop where
  ker : ∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1
  range : ∀ x (n : ℕ), ℓ ^ n • x = 0 → x ∈ b.range
  sumsTo : ∀ v x, SumsTo J a x (mapPoint J θ.toAlgHom (T.p (.ofAdd v))) ↔ x = b v
  gal : ∀ (σ : GaloisGroup K) (s : F ≃ₐ[K] F),
    (∀ c, s (algebraMap k F c) = algebraMap k F (θ.autCongr σ c)) → mapPoint J s.toAlgHom α = α →
    ∀ v x, Ph s.toRingEquiv.symm.toRingHom (b v) x ↔ x = b ((T.ρ σ).val *ᵥ v)

theorem exists_isTateBasis (h : TorsionOfJacobian) [IsAlgClosed k] [IsScalarTower K k F]
    {α : Point J F} {a : Pl k F → Point J k} (hF : Fn k F) (hJ : IsJacobian J α a) (T : Tate ℓ J)
    (θ : AlgebraicClosure K ≃ₐ[K] k) : ∃ b, IsTateBasis α a T θ b := by
  obtain ⟨e, hinj, hsum, hrange, hgal⟩ := h K k F J α a hF hJ
  have he {x y : To k F} : (e x).toMul = (e y).toMul ↔ x = y :=
    (Additive.toMul.injective.comp hinj).eq_iff
  have hθ : Function.Injective (mapPoint J θ.toAlgHom) :=
    Function.LeftInverse.injective (TateBasis.mapPoint_symm θ)
  have hex (v) : ∃ x, (e x).toMul = mapPoint J θ.toAlgHom (T.p (.ofAdd v)) := by
    obtain ⟨m, hm⟩ := (T.range (T.p (.ofAdd v))).1 ⟨_, rfl⟩
    exact hrange (.ofMul _) (isOfFinAddOrder_ofMul_iff.2 ((mapPoint J θ.toAlgHom).isOfFinOrder
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : ℓ.Prime).pos m, hm⟩)))
  choose b hb using hex
  have hadd (v v') : b (v + v') = b v + b v' := by
    rw [← he, map_add, toMul_add, hb, hb, hb, ofAdd_add, map_mul, map_mul]
  refine ⟨.mk' b hadd, fun v => ?_, fun x n hx => ?_, fun v x => ?_, fun σ s hs hα v x => ?_⟩
  · rw [AddMonoidHom.mk'_apply, ← he, hb, map_zero, toMul_zero, map_eq_one_iff _ hθ, T.ker]
  · obtain ⟨v, hv⟩ := (T.range (mapPoint J θ.symm.toAlgHom (e x).toMul)).2
      ⟨n, by rw [← map_pow, ← toMul_nsmul, ← map_nsmul, hx, map_zero, toMul_zero, map_one]⟩
    refine ⟨v.toAdd, ?_⟩
    rw [AddMonoidHom.mk'_apply, ← he, hb, ofAdd_toAdd, hv]
    exact TateBasis.mapPoint_symm θ.symm _
  · rw [hsum, ← hb, he, AddMonoidHom.mk'_apply]
  · have hσ : T.p (.ofAdd ((T.ρ σ).val *ᵥ v)) = mapPoint J σ.toAlgHom (T.p (.ofAdd v)) :=
      Over.OverMorphism.ext (T.gal σ v)
    rw [hgal _ s hs hα, AddMonoidHom.mk'_apply, ← he, hb, hb, hσ, TateBasis.mapPoint_mapPoint,
      TateBasis.mapPoint_mapPoint,
      show (θ.autCongr σ).toAlgHom.comp θ.toAlgHom = θ.toAlgHom.comp σ.toAlgHom by ext; simp]

theorem IsTateBasis.hom {α : Point J F} {α' : Point J' F'} {a : Pl k F → Point J k}
    {a' : Pl k F' → Point J' k} {T : Tate ℓ J} {U : Tate ℓ J'} {θ : AlgebraicClosure K ≃ₐ[K] k}
    {b : (Fin T.N → ℚ_[ℓ]) →+ To k F} {b' : (Fin U.N → ℚ_[ℓ]) →+ To k F'}
    (hb : IsTateBasis α a T θ b) (hb' : IsTateBasis α' a' U θ b') {f : J.X ⟶ J'.X}
    {φ : To k F →+ To k F'} (hφ : ∀ x y, SumsTo J a x y → SumsTo J' a' (φ x) (y ≫ f))
    {M : Matrix (Fin U.N) (Fin T.N) ℚ_[ℓ]} (hM : ∀ v, U.p (.ofAdd (M *ᵥ v)) = T.p (.ofAdd v) ≫ f)
    (v : Fin T.N → ℚ_[ℓ]) : φ (b v) = b' (M *ᵥ v) := by
  rw [← hb'.sumsTo, hM]
  exact hφ _ _ ((hb.sumsTo v _).2 rfl)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
