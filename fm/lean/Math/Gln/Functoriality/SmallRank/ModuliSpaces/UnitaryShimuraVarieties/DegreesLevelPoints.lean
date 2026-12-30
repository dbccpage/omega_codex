import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.AttachedIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.FiniteAlgebras
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
open scoped TensorProduct
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS

section dg
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type}
  [Fintype W] {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {g : ℕ}

theorem localDegree_zero_of_left_inverse (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) (w : W) {A B : AbelianSchemeWithAction₂ O R g} {f : Hom A.X B.X}
    {f' : Hom B.X A.X} (hl : IsOrderLinearHom A.i B.i f) (h1 : Hom.comp f' f = Hom.id _) : L.HasDegreeAtPlace w f 0 := by
  unfold DegreeAtPlaceCalculus at hD; unfold DivisibilityAtPlaceCalculus at hV
  have hq : IsLinearWithQuasiInverse f := ⟨hl, f', 1, one_pos, by rw [h1, one_smul]⟩
  refine ((hD O W L g R w A B B f hq).2.2.2.2.1).2 ⟨1, f', ((hV O W L g R).1 w).1, ?_⟩
  rw [map_one]; show Hom.comp (Hom.id A.X) (Hom.id A.X) = _; rw [Hom.comp_id, h1]

namespace IsoSq
variable {X₀ Y₀ X Y : AbelianSchemeWithAction₂ O R g} {θ : Hom X₀.X X.X} {θi : Hom X.X X₀.X} {θ' : Hom Y₀.X Y.X}
  {θi' : Hom Y.X Y₀.X} {φ₀ : Hom X₀.X Y₀.X} {φ : Hom X.X Y.X}

theorem dg (S : IsoSq θ θi θ' θi' φ₀ φ) (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) {w : W} {d : ℕ}
    (hq : IsLinearWithQuasiInverse φ₀) (h : L.HasDegreeAtPlace w φ₀ d) : L.HasDegreeAtPlace w φ d := by
  have hD' := hD; have hV' := hV; unfold DegreeAtPlaceCalculus at hD'; unfold DivisibilityAtPlaceCalculus at hV'
  have qi : IsLinearWithQuasiInverse θi := ⟨S.symm.lin, θ, 1, one_pos, by rw [S.i2, one_smul]⟩
  have q' : IsLinearWithQuasiInverse θ' := ⟨S.lin', θi', 1, one_pos, by rw [S.j1, one_smul]⟩
  have d1 := (hD' O W L g R w X X₀ Y₀ θi qi).2.2.1 φ₀ 0 d hq (localDegree_zero_of_left_inverse hD hV L w S.symm.lin S.i2) h
  have q2 : IsLinearWithQuasiInverse (Hom.comp φ₀ θi) := (hV' O W L g R).2.2.1 X X₀ Y₀ θi φ₀ qi hq
  have d2 := (hD' O W L g R w X Y₀ Y _ q2).2.2.1 θ' (0 + d) 0 q' d1 (localDegree_zero_of_left_inverse hD hV L w S.lin' S.j1)
  rw [S.eq]; simpa using d2

theorem typ (S : IsoSq θ θi θ' θi' φ₀ φ) (hD : DegreeAtPlaceCalculus) (hV : DivisibilityAtPlaceCalculus) (L : SplitPlaceIdempotents₂ O W) {w : W} {j : ℕ}
    {c₀ : _root_.UnitaryShimuraModels.Cl.Pic X₀.X.A} {c₀' : _root_.UnitaryShimuraModels.Cl.Pic Y₀.X.A} {c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A}
    {c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A} (h : L.IsHeckeTypeIsogeny w j c₀ c₀' φ₀) (hM : Mult c c' φ (L.l ^ (2 * 1))) :
    L.IsHeckeTypeIsogeny w j c c' φ :=
  { toAtW := S.atPlace₃ L h.toAtW hM
    dv := S.dv1 L h.dv
    dg := S.dg hD hV L (isQ_of_atPlace L h.toAtW) h.dg
    dgc := S.dg hD hV L (isQ_of_atPlace L h.toAtW) h.dgc }
end IsoSq
end dg

section grp
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {κ : Type} [Field κ] {g : ℕ}

theorem primaryPart_sub (X : AbelianSchemeWithAction₂ O κ g) (w : W) {T : Type} [CommRing T] [Algebra κ T] {x y : X.X.P T}
    (hx : L.IsPrimaryPoint₂ X w x) (hy : L.IsPrimaryPoint₂ X w y) : L.IsPrimaryPoint₂ X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨n', h1', h2'⟩ := hy
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : _root_.UnitaryShimuraModels.orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) x = 0 := by
      rw [add_comm, pow_add, MiddleDegreeVanishing.OrderActionQuasiInverse.pt_mul, h2]; simp [_root_.UnitaryShimuraModels.orderActionOnPoints]
    have ey : _root_.UnitaryShimuraModels.orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y = 0 := by
      rw [pow_add, MiddleDegreeVanishing.OrderActionQuasiInverse.pt_mul, h2']; simp [_root_.UnitaryShimuraModels.orderActionOnPoints]
    simp only [_root_.UnitaryShimuraModels.orderActionOnPoints] at ex ey ⊢
    rw [map_sub, ex, ey, sub_self]

theorem localKernel_isGrp (X : AbelianSchemeWithAction₂ O κ g) (w : W) {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace₂ w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, 0, by simp, by simp [_root_.UnitaryShimuraModels.orderActionOnPoints]⟩, fun x y hx hy =>
    ⟨by rw [map_sub, hx.1, hy.1, sub_self], primaryPart_sub L X w hx.2 hy.2⟩⟩
end grp

theorem card_localKernel_points_eq_order (K : LocalIsogenyCalculus₂) {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W) {κ : Type}
    [Field κ] [IsAlgClosed κ] [CharZero κ] {g : ℕ} (w : W) {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} (d : X.X.Lie)
    (f : Hom X.X Y) {n : ℕ} (h : _root_.UnitaryShimuraModels.Ord X.X (L.KernelAtPlace₂ w f) n) : Nat.card {x : X.X.P κ // L.KernelAtPlace₂ w f κ x} = n := by
  have hF := K.fs; unfold FinSub at hF
  refine ((hF κ g X.X d _ n h).2.2.2.1 (localKernel_isGrp L X w f)).2 fun v hv => ?_
  have hI : Ideal.span {(DualNumber.eps : DualNumber κ)} * Ideal.span {DualNumber.eps} = ⊥ := by
    rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  obtain ⟨m, hm, -⟩ := (hv hI).2
  let F : DualNumber κ →+ κ := (TrivSqZeroExt.sndHom κ κ).toAddMonoidHom
  have hinj := _root_.UnitaryShimuraModels.FiniteAlgebraDimension.tangentPointHom_injective d _ hI ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ F
    (fun c t => by simp [F, Algebra.algebraMap_eq_smul_one]) (by simp [F])
  have h2 : (L.l ^ m) • v = 0 := hinj (by rw [map_nsmul, map_zero]; exact hm)
  rw [← Nat.cast_smul_eq_nsmul κ] at h2
  exact (smul_eq_zero.1 h2).resolve_left (by exact_mod_cast pow_ne_zero m L.prime.ne_zero)
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem lvl_inv (hL : HeckeTypeLattices) (lw : LocalDataAtPlace₂ D L w v) {j : ℕ} (hj : j ≤ 4) {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j)
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) : L.l • ((lw.inc δ)⁻¹ • y0) - L.l • y0 ∈ D.Λ := by
  unfold HeckeTypeLattices at hL
  have hL' := (hL E v L.l lw.deg).2.1 j hj δ hδ
  rw [← map_inv]
  refine lvl_gen lw (lw.inc δ⁻¹) _ _ L.l N (lw.inc₁ δ⁻¹) (lw.inc₂ δ⁻¹) (lw.inc₀ δ⁻¹) ?_ ?_ hN hy
  · intro a b; have := hL'.1.2 a b; rwa [pow_one] at this
  · intro a b; rw [inv_inv, transpose_apply, map_mul]
    exact mul_le_one' (v_nat L.l) (hL'.2.1 b a)

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem lvl_pt (hL : HeckeTypeLattices) (lw : LocalDataAtPlace₂ D L w v) {i : Lev D} {j : ℕ} (hj : j ≤ 4) {p p' : InfiniteLevelPoint₃ D s}
    {u u' : NaiveModuliObject₃ i Ω} {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) {θ : Hom p.X u.X} {θ' : Hom p'.X u'.X}
    {φ : Hom u.X u'.X}
    (hφ : ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η (lw.inc δ • y))) = Hom.app θ' _ (p'.μ.η (L.l • y)))
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) (P : u.X.Pt (𝟙 _)) (P' : u'.X.Pt (𝟙 _))
    (hP : (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1)
    (hP' : (p'.μ.η y0).1 ≫ Hom.m θ' = spm (algebraMap Ω Ω) ≫ P'.1) :
    Hom.app φ _ P = L.l • P' := by
  have hsp : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := Spec.map_id _
  have e1 : Hom.app φ _ (Hom.app θ _ (p.μ.η y0)) = L.l • Hom.app θ' _ (p'.μ.η y0) := by
    have := hφ ((lw.inc δ)⁻¹ • y0)
    rw [smul_inv_smul, eta_eq p'.μ (lvl_inv hL lw hj hδ hN hy), map_nsmul, map_nsmul] at this
    exact this
  apply Subtype.ext
  have a1 : P.1 = (Hom.app θ _ (p.μ.η y0)).1 := by rw [Hom.app_val, hP, hsp, Category.id_comp]
  rw [Hom.app_val, a1, ← Hom.app_val, e1]
  exact nsmul_val_congr hsp (by rw [Hom.app_val, hP', hsp, Category.id_comp]) _

theorem typ_of_marking_eq (hL : HeckeTypeLattices) (hO : IsogenyOfLocalElementCharZero) (lw : LocalDataAtPlace₂ D L w v) {j : ℕ} (hj : j ≤ 4) {p p' : InfiniteLevelPoint₃ D s} {δ : LocalGL4 v}
    (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hr : Rel (lw.inc δ) p p') (φ₀ : Hom p.X p'.X)
    (e0 : ∀ y, Hom.app φ₀ _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ 1 • y)) :
    L.IsHeckeTypeIsogeny w j (X := p.toPObj.ob) (Y := p'.toPObj.ob) p.toPObj.cl p'.toPObj.cl φ₀ := by
  unfold HeckeTypeLattices at hL; unfold IsogenyOfLocalElementCharZero at hO
  have hL' := (hL E v L.l lw.deg).2.1 j hj δ hδ
  have hR := (hO k D L w E v lw Ω s p p' δ 1 hr hL'.1).2 φ₀ e0
  have hdg := hR.dg (4 - j) hL'.2.2
  refine ⟨hR.atPlace₃, hR.dv hL'.2.1, hdg.1, ?_⟩
  have := hdg.2
  rwa [show 8 * 1 - (4 - j) = 4 + j by omega] at this

theorem tyL_of_attached (K : LocalIsogenyCalculus₂) (hL : HeckeTypeLattices) (hO : IsogenyOfLocalElementCharZero) (lw : LocalDataAtPlace₂ D L w v) (i : Lev D) {j : ℕ}
    (hj : j ≤ 4) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (p p' : InfiniteLevelPoint₃ D s) (u u' : NaiveModuliObject₃ i Ω) (φ : Hom u.X u'.X)
    (δ : LocalGL4 v) (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) (hr : Rel (lw.inc δ) p p') (hA : IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ) :
    TyL L w j u u' φ := by
  obtain ⟨θ, θ', hθ, hθ', hφ⟩ := hA
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨θi', j1, j2⟩ := inv_ex θ' hθ'.1
  have e0 : ∀ y, Hom.app (Hom.comp θi' (Hom.comp φ θ)) _ (p.μ.η (lw.inc δ • y)) = p'.μ.η (L.l ^ 1 • y) :=
    fun y => by rw [Hom.comp_app, Hom.comp_app, hφ, ← Hom.comp_app θi' θ', j1, app_id, pow_one]
  have hT := typ_of_marking_eq hL hO lw hj hδ hr _ e0
  have S : IsoSq (X₀ := p.toPObj.ob) (Y₀ := p'.toPObj.ob) (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') θ θi θ' θi'
      (Hom.comp θi' (Hom.comp φ θ)) φ :=
    ⟨i1, i2, j1, j2, hθ.2.1, hθ'.2.1, by rw [← Hom.comp_assoc, j2, Hom.id_comp]⟩
  have m1 : Mult p.toPObj.cl (pcl u) θ i.t := multiplier_of_lineBundle_iso p.inv u.u.pol_isInvertible θ i.t hθ.2.2.1
  have m2 : Mult p'.toPObj.cl (pcl u') θ' i.t := multiplier_of_lineBundle_iso p'.inv u'.u.pol_isInvertible θ' i.t hθ'.2.2.1
  have hTy : L.IsHeckeTypeIsogeny w j (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') (pcl u) (pcl u') φ :=
    S.typ K.dg K.dv L hT (S.mult hT.mult m1 m2)
  refine ⟨hTy, fun j' => ?_, fun r => ?_⟩
  · exact lvl_pt hL lw hj hδ hφ hn (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j') _ _
      (hθ.2.2.2.1 j') (hθ'.2.2.2.1 j')
  · exact lvl_pt hL lw hj hδ hφ hm (i.hx r) _ _ (hθ.2.2.2.2 r) (hθ'.2.2.2.2 r)
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

theorem cop_mem {N : ℕ} (hN : ¬ L.l ∣ N) {d : D.V} (h1 : L.l • d ∈ D.Λ) (h2 : N • d ∈ D.Λ) : d ∈ D.Λ := by
  obtain ⟨α, β, h⟩ : IsCoprime (L.l : ℤ) (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
    rw [Int.gcd_natCast_natCast]; exact (Nat.Prime.coprime_iff_not_dvd L.prime).2 hN)
  have e : d = α • (L.l • d) + β • (N • d) := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, h, one_smul]
  rw [e]; exact D.Λ.add_mem (D.Λ.toAddSubgroup.zsmul_mem h1 α) (D.Λ.toAddSubgroup.zsmul_mem h2 β)

theorem sc' (b : D.G) (m : ℕ) (z : D.V) : b • m • z = m • b • z :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V b) m z

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem smul_sub_mem_lattice_of_level_compatible (hL : HeckeTypeLattices) (lw : LocalDataAtPlace₂ D L w v) {i : Lev D} {j : ℕ} (hj : j ≤ 4) {p p'' : InfiniteLevelPoint₃ D s}
    {u u' : NaiveModuliObject₃ i Ω} {δ : LocalGL4 v} (hδ : δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j) {a : D.G} (ha : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    {θ : Hom p.X u.X} {θ'' : Hom p''.X u'.X} (hθ'' : IsIso (Hom.m θ'')) {φ : Hom u.X u'.X}
    {φ₀ : Hom p.X p''.X} (hsq : Hom.comp φ θ = Hom.comp θ'' φ₀)
    (hφa : ∀ y, Hom.app φ₀ _ (p.μ.η ((lw.inc δ * a) • y)) = p''.μ.η (L.l • y))
    {N : ℕ} (hN : ¬ L.l ∣ N) {y0 : D.V} (hy : N • y0 ∈ D.Λ) (P : u.X.Pt (𝟙 _)) (P' : u'.X.Pt (𝟙 _))
    (hP : (p.μ.η y0).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ P.1)
    (hP' : (p''.μ.η y0).1 ≫ Hom.m θ'' = spm (algebraMap Ω Ω) ≫ P'.1) (hlv : Hom.app φ _ P = L.l • P') :
    a⁻¹ • y0 - y0 ∈ D.Λ := by
  have hsp : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := Spec.map_id _
  have A : (Hom.app θ _ (p.μ.η y0)).1 = P.1 := by rw [Hom.app_val, hP, hsp, Category.id_comp]
  have B : (Hom.app θ'' _ (p''.μ.η y0)).1 = P'.1 := by rw [Hom.app_val, hP', hsp, Category.id_comp]
  have e1 : Hom.app θ'' _ (Hom.app φ₀ _ (p.μ.η y0)) = Hom.app θ'' _ (p''.μ.η (L.l • y0)) := by
    apply Subtype.ext
    rw [← Hom.comp_app, ← hsq, Hom.comp_app, Hom.app_val, A, ← Hom.app_val, hlv, map_nsmul, map_nsmul]
    exact nsmul_val_congr hsp.symm B.symm _
  have := hθ''
  have e2 := _root_.UnitaryShimuraModels.Lvc.app_inj θ'' _ e1
  have e3 := hφa ((lw.inc δ * a)⁻¹ • y0)
  rw [smul_inv_smul, e2] at e3
  have hX : L.l • ((lw.inc δ * a)⁻¹ • y0) - L.l • y0 ∈ D.Λ :=
    (p''.μ.ker _).1 (by rw [map_sub, ← e3, sub_self])
  have hY : a⁻¹ • (L.l • ((lw.inc δ)⁻¹ • y0) - L.l • y0) ∈ D.Λ :=
    (ha _).1 (by rw [smul_inv_smul]; exact lvl_inv hL lw hj hδ hN hy)
  have h1 : L.l • (a⁻¹ • y0 - y0) ∈ D.Λ := by
    have := D.Λ.sub_mem hX hY
    rwa [_root_.mul_inv_rev, mul_smul, smul_sub a⁻¹, sc', sc', sub_sub_sub_cancel_left, ← smul_sub] at this
  have h2 : N • (a⁻¹ • y0 - y0) ∈ D.Λ := by
    rw [smul_sub, ← sc']; exact D.Λ.sub_mem ((ha _).1 (by rw [smul_inv_smul]; exact hy)) hy
  exact cop_mem hN h1 h2
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Matrix
noncomputable section
namespace ModularityOverCMFields
namespace LevelSubgroupIntegrality
open MiddleDegreeVanishing MiddleDegreeVanishing.SG MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom Inv tp)
open _root_.UnitaryShimuraModels.AbS
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {L : SplitPlaceIdempotents₂ D.O D.I} {w : D.I}
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}

omit [IsAlgClosed Ω] [CharZero Ω] in
theorem multiplier_conj_comp (K : LocalIsogenyCalculus₂) {i : Lev D} {p p'' : InfiniteLevelPoint₃ D s} {u u' : NaiveModuliObject₃ i Ω} {θ : Hom p.X u.X} {θi : Hom u.X p.X}
    {θ'' : Hom p''.X u'.X} {θi'' : Hom u'.X p''.X} {φ : Hom u.X u'.X} {m : ℕ}
    (i1 : Hom.comp θi θ = Hom.id _) (i2 : Hom.comp θ θi = Hom.id _) (j2 : Hom.comp θ'' θi'' = Hom.id _)
    (m1 : Mult p.toPObj.cl (pcl u) θ i.t) (m2 : Mult p''.toPObj.cl (pcl u') θ'' i.t)
    (hM : Mult (pcl u) (pcl u') φ m) :
    Mult p.toPObj.cl p''.toPObj.cl (Hom.comp θi'' (Hom.comp φ θ)) m := by
  have hA := K.adj
  unfold AdjCalc at hA
  have ht : 0 < i.t := by have := i.ht; omega
  have c1 := ((hA Ω D.g p.X u.X p.toPObj.cl (pcl u)).1 θ (i.t • θi) i.t ht m1 (by rw [Hom.nsmul_comp, i1])).2
  have sq : Hom.comp (Hom.comp θi'' (Hom.comp φ θ)) θi = Hom.comp θi'' φ := by
    rw [Hom.comp_assoc, Hom.comp_assoc, i2, Hom.comp_id]
  refine (hA Ω D.g u.X p.X (pcl u) p.toPObj.cl).2.2.1 p''.X _ (i.t • θi) θ _ i.t m i.t ht ht
    (by rw [Hom.comp_nsmul, i2]) c1 ?_
  intro T t' x y
  have ex : ∀ z : u'.X.Pt t', Hom.app θ'' t' (Hom.app θi'' t' z) = z := fun z => by
    rw [← Hom.comp_app, j2, app_id]
  have key := m2 T t' (Hom.app θi'' t' (Hom.app φ t' x)) (Hom.app θi'' t' (Hom.app φ t' y))
  rw [ex, ex, hM] at key
  rw [Hom.comp_nsmul, sq, Hom.app_nsmul, Hom.app_nsmul, Hom.comp_app, Hom.comp_app,
    _root_.UnitaryShimuraModels.Cl.bil_nsmul_left, _root_.UnitaryShimuraModels.Cl.bil_nsmul_right, ← key, mul_smul]

theorem exists_attached_of_tyL (K : LocalIsogenyCalculus₂) (hL : HeckeTypeLattices) (hT : TypeIsogenyFromLattice) (hLC : LevelStructureCalculus) (lw : LocalDataAtPlace₂ D L w v) (i : Lev D) {j : ℕ}
    (hj : j ≤ 4) (hn : ¬ L.l ∣ i.n) (hm : ¬ L.l ∣ i.m) (hdis : IsUnit (s D.dis)) (p : InfiniteLevelPoint₃ D s)
    (u u' : NaiveModuliObject₃ i Ω) (φ : Hom u.X u'.X) (hu : IsImageAtLevel₃ i p u) (hadm : u'.Adm s) (hty : TyL L w j u u' φ) :
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ p', Rel (lw.inc δ) p p' ∧ IsAttachedIsogeny₂ L.l (lw.inc δ) p p' u u' φ := by
  have hLC' := hLC; have hT' := hT
  unfold LevelStructureCalculus at hLC'; unfold TypeIsogenyFromLattice at hT'
  obtain ⟨p'', hu''⟩ := ((hLC' k D Ω s i hdis).1 u').1 hadm
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨θ'', hθ''⟩ := hu''
  obtain ⟨θi, i1, i2⟩ := inv_ex θ hθ.1
  obtain ⟨θi'', j1, j2⟩ := inv_ex θ'' hθ''.1
  have S : IsoSq (X₀ := p.toPObj.ob) (Y₀ := p''.toPObj.ob) (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') θ θi θ'' θi''
      (Hom.comp θi'' (Hom.comp φ θ)) φ :=
    ⟨i1, i2, j1, j2, hθ.2.1, hθ''.2.1, by rw [← Hom.comp_assoc, j2, Hom.id_comp]⟩
  have m1 : Mult p.toPObj.cl (pcl u) θ i.t := multiplier_of_lineBundle_iso p.inv u.u.pol_isInvertible θ i.t hθ.2.2.1
  have m2 : Mult p''.toPObj.cl (pcl u') θ'' i.t := multiplier_of_lineBundle_iso p''.inv u'.u.pol_isInvertible θ'' i.t hθ''.2.2.1
  have hAt := S.symm.atPlace₃ L hty.1.toAtW (multiplier_conj_comp K i1 i2 j2 m1 m2 hty.1.toAtW.mult)
  have hDv := S.symm.dv1 L hty.1.dv
  have hDg := S.symm.dg K.dg K.dv L (IsoSq.isQ_of_atPlace L hty.1.toAtW) hty.1.dg
  obtain ⟨d, -⟩ := p.kott
  have hcard := card_localKernel_points_eq_order K L w d _ hDg
  obtain ⟨δ, hδ, a, ha, hra, hφa, -, -⟩ := hT' k D L w E v lw Ω s p p'' _ j hdis hj hAt hDv hcard
  have hinv : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← ha, smul_inv_smul]
  obtain ⟨μ, hμ⟩ := MiddleDegreeVanishing.SG.Lvc.exists_twist p'' hinv
  let p' : InfiniteLevelPoint₃ D s := { p'' with μ := μ }
  refine ⟨δ, hδ, p', ?_, θ, θ'', hθ, ⟨hθ''.1, hθ''.2.1, hθ''.2.2.1, fun j' => ?_, fun r => ?_⟩, fun y => ?_⟩
  · obtain ⟨m', c, c', ψ, h1, h2, h3, h4, h5, h6⟩ := hra
    refine ⟨m', c, c', ψ, h1, h2, h3, h4, h5, fun y => ?_⟩
    have := h6 (a⁻¹ • y)
    rw [mul_smul, smul_inv_smul] at this
    show _ = μ.η _
    rw [this, hμ, sc']
  · show (μ.η _).1 ≫ _ = _
    rw [hμ, eta_eq p''.μ (smul_sub_mem_lattice_of_level_compatible hL lw hj hδ ha hθ''.1 S.sq hφa hn
      (by rw [nsmul_inv' _ (by have := i.hn; omega)]; exact D.e_mem j') _ _
      (hθ.2.2.2.1 j') (hθ''.2.2.2.1 j') (hty.2.1 j'))]
    exact hθ''.2.2.2.1 j'
  · show (μ.η _).1 ≫ _ = _
    rw [hμ, eta_eq p''.μ (smul_sub_mem_lattice_of_level_compatible hL lw hj hδ ha hθ''.1 S.sq hφa hm (i.hx r) _ _
      (hθ.2.2.2.2 r) (hθ''.2.2.2.2 r) (hty.2.2 r))]
    exact hθ''.2.2.2.2 r
  · show _ = Hom.app θ'' _ (μ.η _)
    rw [hμ, ← Hom.comp_app, S.sq, Hom.comp_app]
    have := hφa (a⁻¹ • y)
    rw [mul_smul, smul_inv_smul] at this
    rw [this, sc']
end LevelSubgroupIntegrality
end ModularityOverCMFields
end
end
