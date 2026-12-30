import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.ZerosWithEqualClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem relIndex_automorphismPairs_ne_zero_of_le {n : ℕ} (G : GaussField₂ p n) {S : Subgroup (RingAut G.CC × padicInertiaSubgroup p)} {U U' : Subgroup (padicInertiaSubgroup p)}
    (hS : S.relIndex (automorphismPairs G U) ≠ 0) (hle : U' ≤ U) : S.relIndex (automorphismPairs G U') ≠ 0 :=
  relIndex_ne_zero_of_pigeonhole _ _ _ fun γ hγ => exists_ne_inv_mul_mem_of_relIndex S (automorphismPairs G U) hS γ fun i => ⟨hle (hγ i).1, (hγ i).2⟩

theorem grp_on {M : Mod X} {z : Pt M} {zn : ℕ → Pt M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : Scl z zn e) (N : ℕ)
    {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) : (on z (zn N)).Grp U := by
  refine ⟨hU.1, hU.2.1, hU.2.2.1, fun u hu v hv j => ?_⟩
  change form ((zn N).c j) _ = _ * _ • form ((zn N).c j) _
  have h1 : ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ((p : ℂ_[p]) ^ e N j) = (p : ℂ_[p]) ^ e N j :=
    (smul_pow' _ _ _).trans (congrArg (· ^ e N j)
      (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) p))
  rw [hs N j, form_smul_left₄, form_smul_left₄, hU.2.2.2 u hu v hv j, AbsoluteGrothendieck.CrossedProductTowers.E3.galois_smul_mul_padicComplex, h1]
  ring

theorem eq_conj_inl_of_zeros_differ_by_action (T : Pre A) {T1 T2 : Pre A} {f1 f2 : X.F} {φ1 : T.KK ≃+* T1.KK} {φ2 : T.KK ≃+* T2.KK}
    (hc1 : IsConjugateTower₂ T T1 f1 φ1) (hc2 : IsConjugateTower₂ T T2 f2 φ2) {CC : Type} [Field CC] (io1 : T1.KK →+* CC) (io2 : T2.KK →+* CC)
    {d : X.F} (hd : d ∈ T.D) (hio : ∀ a, io2 (φ2 a) = io1 (φ1 (T.a d a))) (σ : RingAut CC) (e1 : T1.E) (e2 : T2.E)
    (h1 : ∀ a, σ (io1 a) = io1 (T1.act e1 a)) (h2 : ∀ a, σ (io2 a) = io2 (T2.act e2 a)) :
    (e2 : ArithSemidirectProduct₂ A) = (SemidirectProduct.inl (f2 * d⁻¹ * f1⁻¹) : ArithSemidirectProduct₂ A) * (e1 : ArithSemidirectProduct₂ A) *
      (SemidirectProduct.inl (f2 * d⁻¹ * f1⁻¹) : ArithSemidirectProduct₂ A)⁻¹ := by
  have kk : ∀ (f : X.F) (x : ArithSemidirectProduct₂ A), (SemidirectProduct.inl f : ArithSemidirectProduct₂ A) * ((SemidirectProduct.inl f : ArithSemidirectProduct₂ A)⁻¹ * x *
      SemidirectProduct.inl f) * (SemidirectProduct.inl f : ArithSemidirectProduct₂ A)⁻¹ = x := fun f x => by group
  have k1 := kk f1 e1
  have k2 := kk f2 e2
  let ε1 : T.E := ⟨_, (hc1.2.2.1 _).mp (k1 ▸ e1.2)⟩
  let ε2 : T.E := ⟨_, (hc2.2.2.1 _).mp (k2 ▸ e2.2)⟩
  have a1 : ∀ z, T1.act e1 (φ1 z) = φ1 (T.act ε1 z) := hc1.2.2.2.1 ε1 e1 k1.symm
  have a2 : ∀ z, T2.act e2 (φ2 z) = φ2 (T.act ε2 z) := hc2.2.2.2.1 ε2 e2 k2.symm
  let δ : T.E := ⟨SemidirectProduct.inl d, hd⟩
  have hδ : ∀ z, T.a d z = T.act δ z := geometricAction_eq_act_inl T.toPre0 hd
  have b1 : ∀ z, T.act ε1 (T.act δ z) = T.act δ (T.act ε2 z) := fun z => φ1.injective (io1.injective (by
    calc io1 (φ1 (T.act ε1 (T.act δ z))) = σ (io1 (φ1 (T.a d z))) := by rw [hδ, ← a1, h1]
    _ = σ (io2 (φ2 z)) := by rw [hio]
    _ = io1 (φ1 (T.a d (T.act ε2 z))) := by rw [h2, a2, hio]
    _ = io1 (φ1 (T.act δ (T.act ε2 z))) := by rw [hδ]))
  have b2 : ε1 * δ = δ * ε2 := T.faith (RingEquiv.ext fun z => by
    rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]; exact b1 z)
  have b3 := congrArg Subtype.val b2
  simp only [Subgroup.coe_mul] at b3
  have b4 : (↑ε2 : ArithSemidirectProduct₂ A) = (↑δ : ArithSemidirectProduct₂ A)⁻¹ * ↑ε1 * ↑δ := by
    calc (↑ε2 : ArithSemidirectProduct₂ A) = (↑δ : ArithSemidirectProduct₂ A)⁻¹ * ((↑δ : ArithSemidirectProduct₂ A) * ↑ε2) := by group
    _ = _ := by rw [← b3]; group
  have b5 : (e2 : ArithSemidirectProduct₂ A) = (SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A) * ↑ε2 * (SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A)⁻¹ := by
    change _ = (SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A) * ((SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A)⁻¹ * (e2 : ArithSemidirectProduct₂ A) *
      SemidirectProduct.inl f2) * (SemidirectProduct.inl f2 : ArithSemidirectProduct₂ A)⁻¹
    group
  have b6 : (↑ε1 : ArithSemidirectProduct₂ A) = (SemidirectProduct.inl f1 : ArithSemidirectProduct₂ A)⁻¹ * (e1 : ArithSemidirectProduct₂ A) * SemidirectProduct.inl f1 := rfl
  have b7 : (↑δ : ArithSemidirectProduct₂ A) = SemidirectProduct.inl d := rfl
  rw [b5, b4, b6, b7]
  simp only [map_mul, map_inv]
  group

theorem left_conj_inl (m : X.F) (e1 : ArithSemidirectProduct₂ A) (u : X.H0) (hu : ((e1.right : A.G1) : padicAbsGaloisGroup p) = ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) :
    (SemidirectProduct.inl m * e1 * (SemidirectProduct.inl m)⁻¹ : ArithSemidirectProduct₂ A).left = m * e1.left * (X.ρ u m)⁻¹ := by
  rw [← A.res u e1.right hu]
  simp [map_inv]

end
end AbsoluteGrothendieck.W82.Ls
