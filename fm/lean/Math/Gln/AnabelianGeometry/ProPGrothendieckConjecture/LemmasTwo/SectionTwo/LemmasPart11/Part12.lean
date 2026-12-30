import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_continuous_hom_ext {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {s t : Multiplicative ℤ_[p] →* G} (a : Continuous s) (b : Continuous t) (e : s (ofAdd 1) = t (ofAdd 1)) : s = t := by
  have h : ∀ n : ℤ, s (ofAdd (n : ℤ_[p])) = t (ofAdd (n : ℤ_[p])) := fun n => by
    rw [show ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n from by rw [← ofAdd_zsmul, zsmul_one], map_zpow, map_zpow, e]
  exact MonoidHom.ext fun x => congrFun (DenseRange.equalizer PadicInt.denseRange_intCast (a.comp continuous_ofAdd) (b.comp continuous_ofAdd) (funext h)) x.toAdd
def padicIntMulHom (c : ℤ_[p]) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)
theorem continuous_padicIntMulHom (c : ℤ_[p]) : Continuous (padicIntMulHom c) := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)
theorem padicIntMulHom_ofAdd (c t : ℤ_[p]) : padicIntMulHom c (ofAdd t) = ofAdd (c * t) := rfl
theorem exists_eq_padic_power_of_commute {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p g n P) (hn : 2 < 2 * g + n) (z : Multiplicative ℤ_[p] →ₜ* P) (hb : ∀ q : P, z (ofAdd 1) ≠ q ^ p)
    (x : ℤ_[p]ˣ) {w : P} (c : Commute w (z (ofAdd (x : ℤ_[p])))) : ∃ s, w = z s := by
  have d1 : z (ofAdd (x : ℤ_[p])) ≠ 1 := fun o => hb 1 (by
    have := padicInt_continuous_hom_ext (s := z.toMonoidHom.comp (padicIntMulHom (x : ℤ_[p]))) (t := 1) (z.continuous.comp (continuous_padicIntMulHom _)) continuous_const (by simpa [padicIntMulHom_ofAdd] using o)
    have := DFunLike.congr_fun this (ofAdd ((x⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
    simpa [padicIntMulHom_ofAdd] using this)
  obtain ⟨X0, -, hX, -⟩ := finiteOrderExponent_CZ_holds p g n P S _ hn d1
  obtain ⟨t0, h0⟩ := (hX (z (ofAdd 1))).1 ((Commute.all (ofAdd (1 : ℤ_[p])) (ofAdd (x : ℤ_[p]))).map z)
  obtain ⟨t1, rfl⟩ := (hX w).1 c
  have u0 : IsUnit t0.toAdd := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun o => ?_)
    obtain ⟨s, hs⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 o
    refine hb (X0 (ofAdd s)) ?_
    rw [h0, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, ← hs, ofAdd_toAdd]
  obtain ⟨v, hv⟩ := u0
  have e := padicInt_continuous_hom_ext (s := X0.toMonoidHom.comp (padicIntMulHom (v : ℤ_[p]))) (t := z.toMonoidHom) (X0.continuous.comp (continuous_padicIntMulHom _)) z.continuous (by
    simp only [MonoidHom.comp_apply, padicIntMulHom_ofAdd, mul_one, hv, ofAdd_toAdd]; exact h0.symm)
  refine ⟨ofAdd (((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t1.toAdd), ?_⟩
  have := DFunLike.congr_fun e (ofAdd (((v⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * t1.toAdd))
  simp only [MonoidHom.comp_apply, padicIntMulHom_ofAdd, Units.mul_inv_cancel_left, ofAdd_toAdd] at this
  exact this
theorem local_action_shape_holds : LocalActionShape := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hy ι Y a ⟨fe, h0, _⟩
  obtain ⟨F, _, _, _, u, r, fd⟩ := k0_of p g n K Ω P E X p2 hy ι Y
  obtain ⟨⟨C₀, mc⟩, -, ⟨k, f, fk, fc, hf⟩, xd⟩ := id fd
  obtain ⟨π, hπ⟩ := AbsoluteGenusZero.N.v0_pi (k := k) (u := u)
  have ai := (algebraMap (Qb p) F).injective
  have l : k1L r f π := ⟨fk, fc, fun γ => ⟨fun y => (hf γ).1.elim fun t a => (a.2 y).trans (ai ((a.1 _).symm.trans (hπ γ _))), hπ γ, (hf γ).2⟩⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := ι.charZero
  have hb : ∀ q : P, Y.i (Y.T.c 1 (ofAdd 1)) ≠ q ^ p := fun q o => by
    obtain ⟨t, ⟨-, ht⟩, -⟩ := fe.2 (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) ![1, ofAdd 1]
    have h1 := ht 1 ⟨q ^ p, trivial⟩ o.symm
    rw [show (⟨q ^ p, trivial⟩ : (⊤ : Subgroup P)) = ⟨q, trivial⟩ ^ p from rfl, map_pow] at h1
    have h2 : (t ⟨q, trivial⟩) ^ p = 1 := by rw [← ofAdd_toAdd (t ⟨q, trivial⟩), ← ofAdd_nsmul]; simp
    rw [h2] at h1
    have : (1 : ZMod p) = 0 := congrArg toAdd h1.symm
    exact one_ne_zero this
  have hz : ∀ t, Y.i (Y.T.c 0 t) = a * (Y.i (Y.T.c 1 t))⁻¹ * a⁻¹ := fun t =>
    DFunLike.congr_fun (padicInt_continuous_hom_ext (s := Y.i.toMonoidHom.comp (Y.T.c 0).toMonoidHom) (t := (MulAut.conj a).toMonoidHom.comp ((Y.i.toMonoidHom.comp (Y.T.c 1).toMonoidHom).comp invMonoidHom))
      (Y.i.continuous.comp (Y.T.c 0).continuous) (show Continuous fun t : Multiplicative ℤ_[p] => a * Y.i (Y.T.c 1 t⁻¹) * a⁻¹ by fun_prop) (by simpa [LocalTripod.c] using h0)) t |>.trans (by simp)
  filter_upwards [k.fixingSubgroup_isOpen.mem_nhds (one_mem _)] with σ hσ
  obtain ⟨γ, rfl⟩ := exists_lift_of_fixes_base_field fd l (σ := σ) fun c hc => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ c hc
  obtain ⟨κ, xr, kp, ex⟩ := xd γ.toRingEquiv (π γ).toRingEquiv (k1_u γ) (l.2.2 γ).2.1
  have pi := (l.2.2 γ).1
  have cx : (κ.1.2.1 : ℤ_[p]ˣ) = cy p K Ω (X.π (f γ)) := by
    let _ : Algebra Ω (Qb p) := ι.toAlgebra
    exact ex.trans (cyclotomicCharacter_eq_cy_of_restrict (π γ).toRingEquiv (X.π (f γ)) fun c => (pi c).symm)
  have hα : ∀ d, KernelConj X (f γ) (Y.i d) = Y.i (κ.1.1 d) := fun d => by
    obtain ⟨s, rfl⟩ := mc.2.2.1 d
    obtain ⟨v, hv, c⟩ := (l.2.2 γ).2.2 s
    rw [xr.2 s v hv] at c
    exact (conj_relation_iff_eq_action_apply.1 c).symm
  have mk : ∀ j, ∃ y, κ.1.1 (Y.c j) = y * Y.T.c j (ofAdd (κ.1.2.1 : ℤ_[p])) * y⁻¹ := fun j => by
    obtain ⟨y, -, hy⟩ := kp.2 ⟨fun t => Y.T.c j (ofAdd t), j, 1, fun t => by simp⟩
    have := κ.2.2.2 ⟨fun t => Y.T.c j (ofAdd t), j, 1, fun t => by simp⟩ 1
    rw [hy, mul_one] at this
    exact ⟨y, this⟩
  choose y hy using mk
  have E0 : KernelConj X (f γ) a * (Y.i (y 1) * Y.i (Y.T.c 1 (ofAdd (κ.1.2.1 : ℤ_[p]))) * (Y.i (y 1))⁻¹)⁻¹ * (KernelConj X (f γ) a)⁻¹
      = Y.i (y 0) * (a * (Y.i (Y.T.c 1 (ofAdd (κ.1.2.1 : ℤ_[p]))))⁻¹ * a⁻¹) * (Y.i (y 0))⁻¹ := by
    have := hα (Y.c 0)
    rw [h0, hy 0, map_mul, map_mul, map_inv, map_inv, hα, hy 1] at this
    simpa [hz] using this
  obtain ⟨s, hs⟩ := exists_eq_padic_power_of_commute X.S (by omega) (Y.i.comp (Y.T.c 1)) hb κ.1.2.1 (w := (Y.i (y 0) * a)⁻¹ * KernelConj X (f γ) a * Y.i (y 1)) (by
    show Commute _ (Y.i (Y.T.c 1 _))
    generalize Y.i (Y.T.c 1 (ofAdd (κ.1.2.1 : ℤ_[p]))) = B at E0 ⊢
    generalize KernelConj X (f γ) a = A at E0 ⊢
    refine Commute.inv_right_iff.1 (mul_inv_eq_iff_eq_mul.1 ?_)
    calc (Y.i (y 0) * a)⁻¹ * A * Y.i (y 1) * B⁻¹ * ((Y.i (y 0) * a)⁻¹ * A * Y.i (y 1))⁻¹
        = (Y.i (y 0) * a)⁻¹ * (A * (Y.i (y 1) * B * (Y.i (y 1))⁻¹)⁻¹ * A⁻¹) * (Y.i (y 0) * a) := by group
      _ = (Y.i (y 0) * a)⁻¹ * (Y.i (y 0) * (a * B⁻¹ * a⁻¹) * (Y.i (y 0))⁻¹) * (Y.i (y 0) * a) := by rw [E0]
      _ = B⁻¹ := by group)
  have ha : KernelConj X (f γ) a = Y.i (y 0) * a * Y.i (Y.T.c 1 s) * (Y.i (y 1))⁻¹ := by
    have : (Y.i (y 0) * a)⁻¹ * KernelConj X (f γ) a * Y.i (y 1) = Y.i (Y.T.c 1 s) := hs
    rw [← this]; group
  have πj : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  have πe : X.π (X.j (Y.i (y 0))⁻¹ * f γ) = X.π (f γ) := by rw [map_mul, πj, one_mul]
  have ue : ∀ x, KernelConj X (X.j (Y.i (y 0))⁻¹ * f γ) x = (Y.i (y 0))⁻¹ * KernelConj X (f γ) x * Y.i (y 0) := fun x => by
    rw [map_mul, kernelConj_j_eq_conj]; simp
  refine ⟨X.j (Y.i (y 0))⁻¹ * f γ, Y.T.c 1 s * (y 1)⁻¹ * y 0, fun c => ?_, nm_iff_forall_mem_iff.2 fun x => ?_, conj_relation_iff_eq_action_apply.2 ?_, fun j => ⟨(y 0)⁻¹ * κ.1.1 (Y.c j) * y 0, conj_relation_iff_eq_action_apply.2 ?_, ?_⟩⟩
  · show ι (X.π _ c) = _
    rw [πe]; exact pi c
  · rw [ue, nm_iff_forall_mem_iff.1 (normalizes_range_leaf_inclusion fd l γ) x]
    exact ⟨fun ⟨d, e⟩ => ⟨(y 0)⁻¹ * d * y 0, by simp [e]⟩, fun ⟨d, e⟩ => ⟨y 0 * d * (y 0)⁻¹, by simp [e, mul_assoc]⟩⟩
  · rw [ue, ha]; simp [mul_assoc]
  · rw [ue, hα]; simp
  · rw [πe, ← cx, hy j]
    exact isConj_iff.2 ⟨(y 0)⁻¹ * y j, by group⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
