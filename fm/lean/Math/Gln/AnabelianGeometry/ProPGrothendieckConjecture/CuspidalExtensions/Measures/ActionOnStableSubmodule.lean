import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem isPGroup_semidirectProduct {p : ℕ} {N G : Type} [Group N] [Group G] (φ : G →* MulAut N) (hN : IsPGroup p N) (hG : IsPGroup p G) : IsPGroup p (N ⋊[φ] G) := by
  intro x
  obtain ⟨e, he⟩ := hG (SemidirectProduct.rightHom x)
  have : x ^ p ^ e ∈ (SemidirectProduct.inl : N →* N ⋊[φ] G).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, he]
  obtain ⟨y, hy⟩ := this
  obtain ⟨f, hf⟩ := hN y
  exact ⟨e + f, by rw [pow_add, pow_mul, ← hy, ← map_pow, hf, map_one]⟩

def stableSubmoduleAction {R F V : Type} [CommRing R] [Group F] [AddCommGroup V] [Module R V] (ρ : F →* Module.End R V) (W : Submodule R V)
    (h : ∀ x, ∀ z ∈ W, ρ x z ∈ W) : F →* MulAut (Multiplicative W) where
  toFun x :=
    { toFun := fun z => ofAdd ⟨ρ x (toAdd z).1, h _ _ (toAdd z).2⟩
      invFun := fun z => ofAdd ⟨ρ x⁻¹ (toAdd z).1, h _ _ (toAdd z).2⟩
      left_inv := fun z => Subtype.ext (by
        change (ρ x⁻¹ * ρ x) (toAdd z).1 = (toAdd z).1
        rw [← map_mul, inv_mul_cancel, map_one]; rfl)
      right_inv := fun z => Subtype.ext (by
        change (ρ x * ρ x⁻¹) (toAdd z).1 = (toAdd z).1
        rw [← map_mul, mul_inv_cancel, map_one]; rfl)
      map_mul' := fun z z' => Subtype.ext (map_add (ρ x) (toAdd z).1 (toAdd z').1) }
  map_one' := MulEquiv.ext fun z => Subtype.ext (by
    change ρ 1 (toAdd z).1 = (toAdd z).1
    rw [map_one]; rfl)
  map_mul' x y := MulEquiv.ext fun z => Subtype.ext (by
    change ρ (x * y) (toAdd z).1 = (ρ x * ρ y) (toAdd z).1
    rw [map_mul])

theorem zx_holds₂ : SurfaceGroupCoefficientLemma := by
  intro p _ g n F _ _ _ S k V _ _ ρ u v w hρ H
  let Z : Set V := Set.range u ∪ Set.range v ∪ Set.range w
  have hZ : Z.Finite := ((Set.finite_range u).union (Set.finite_range v)).union (Set.finite_range w)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hZ.isOpen_biInter fun z _ => hρ z)
    (Set.mem_iInter₂.2 fun z _ => by simp)
  have hU' : ∀ x ∈ U.toSubgroup, ∀ z ∈ Z, ρ x z = z := fun x hx z hz => Set.mem_iInter₂.1 (hU hx) z hz
  have hfin : Finite (F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (F ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have mm : ∀ x y z, ρ (x * y) z = ρ x (ρ y z) := fun x y z => by rw [map_mul]; rfl
  let Y : Set V := {y | ∃ x, ∃ z ∈ Z, y = ρ x z}
  have hY : Y.Finite := by
    refine (Set.Finite.image2 (fun (c : F ⧸ U.toSubgroup) z => ρ c.out z) Set.finite_univ hZ).subset ?_
    rintro _ ⟨x, z, hz, rfl⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
    exact ⟨(x : F ⧸ U.toSubgroup), trivial, z, hz, by simp only [hh, mm, hU' _ h.2 z hz]⟩
  let W := Submodule.span (ZMod (p ^ k)) Y
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Module.Finite (ZMod (p ^ k)) W := Module.Finite.span_of_finite _ hY
  have : Finite W := Module.finite_of_finite (ZMod (p ^ k))
  have hW : ∀ x, ∀ z ∈ W, ρ x z ∈ W := fun x z hz => by
    have : W ≤ W.comap (ρ x) := Submodule.span_le.2 (by
      rintro _ ⟨y, z, hz, rfl⟩
      exact Submodule.subset_span ⟨x * y, z, hz, (mm _ _ _).symm⟩)
    exact this hz
  have hWU : ∀ x ∈ U.toSubgroup, ∀ z ∈ W, ρ x z = z := fun x hx z hz => by
    have : W ≤ LinearMap.eqLocus (ρ x) LinearMap.id := Submodule.span_le.2 (by
      rintro _ ⟨y, z, hz, rfl⟩
      change ρ x (ρ y z) = ρ y z
      have := hU' _ (U.isNormal'.conj_mem _ hx y⁻¹) z hz
      rw [← mm]; nth_rw 2 [← this]; rw [← mm]; congr 2; group)
    exact this hz
  have hZW : ∀ z ∈ Z, z ∈ W := fun z hz => Submodule.subset_span ⟨1, z, hz, by simp⟩
  let α := stableSubmoduleAction ρ W hW
  let β : F ⧸ U.toSubgroup →* MulAut (Multiplicative W) := QuotientGroup.lift U.toSubgroup α fun x hx =>
    MulEquiv.ext fun z => Subtype.ext (hWU x hx _ (toAdd z).2)
  let m : Multiplicative W ⋊[α] F →* Multiplicative W ⋊[β] (F ⧸ U.toSubgroup) := SemidirectProduct.map (MonoidHom.id _) q fun _ => rfl
  let a : Fin g → Multiplicative W ⋊[α] F := fun i => ⟨ofAdd ⟨u i, hZW _ (Or.inl (Or.inl ⟨i, rfl⟩))⟩, S.a i⟩
  let b : Fin g → Multiplicative W ⋊[α] F := fun i => ⟨ofAdd ⟨v i, hZW _ (Or.inl (Or.inr ⟨i, rfl⟩))⟩, S.b i⟩
  let c : Fin n → Multiplicative W ⋊[α] F := fun i => ⟨ofAdd ⟨w i, hZW _ (Or.inr ⟨i, rfl⟩)⟩, S.c i (ofAdd 1)⟩
  have h1 : rel a b c = 1 := by
    refine SemidirectProduct.ext (Subtype.ext ?_) ?_
    · exact H _ SemidirectProduct.rightHom (fun x => (toAdd x.left).1) a b c (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    · change SemidirectProduct.rightHom (rel a b c) = 1
      rw [map_rel]; exact S.one
  have pQ : IsPGroup p (F ⧸ U.toSubgroup) := by
    obtain ⟨e, he⟩ := S.pro U.toOpenSubgroup
    exact IsPGroup.of_card he
  have pW : IsPGroup p (Multiplicative W) := fun z => ⟨k, by
    change (p ^ k) • toAdd z = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ k)), ZMod.natCast_self, zero_smul]⟩
  have : Finite (Multiplicative W ⋊[β] (F ⧸ U.toSubgroup)) := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨t, t1, t2, t3, t4⟩ := (S.univ _ (isPGroup_semidirectProduct β pW pQ) (fun i => m (a i)) (fun i => m (b i)) (fun i => m (c i)) (by rw [← map_rel, h1, map_one])).exists
  have e : SemidirectProduct.rightHom.comp t = q :=
    (S.univ _ pQ (fun i => q (S.a i)) (fun i => q (S.b i)) (fun i => q (S.c i (ofAdd 1))) (by rw [← map_rel, S.one, map_one])).unique
      ⟨t1.comp SemidirectProduct.rightHom, fun i => congrArg SemidirectProduct.rightHom (t2 i), fun i => congrArg SemidirectProduct.rightHom (t3 i),
        fun i => congrArg SemidirectProduct.rightHom (t4 i)⟩ ⟨hq, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨fun x => (toAdd (t x).left).1, t1.comp fun y => (toAdd y.left).1, fun x y => ?_, fun i => by simp only [t2]; rfl,
    fun i => by simp only [t3]; rfl, fun i => by simp only [t4]; rfl⟩
  have : (t x).right = q x := DFunLike.congr_fun e x
  simp only [map_mul, SemidirectProduct.mul_left, this]
  rfl
end ProPGrothendieck.CuspidalExtension
