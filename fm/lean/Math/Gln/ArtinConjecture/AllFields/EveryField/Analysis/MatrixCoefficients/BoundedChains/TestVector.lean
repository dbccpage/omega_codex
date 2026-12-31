import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.LaurentSeries
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.BoundaryTwist
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.TestVectorLimit
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CutTestVectorDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.VectorIntegral
noncomputable section
open scoped Polynomial Classical
namespace ArtinAllFields.EF.An.Core
open ArtinSoluble.L (HasQuad)
open Filter Topology Function _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Witt)
open ArtinSoluble.C.Rec (Pole)
open scoped MC ArtinSoluble.L.Vec.CoefficientExtension₂ Diag
open MC (LaurentRing₃)
variable {p N M h : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb}
  [NumberField K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι] {𝒦 : ι → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)}
  {𝔰 : EF.Op.Stage Q K F} {u : ι} [HasQuad (𝒦 u)] {A₀ B : Type} [CommRing A₀] [Algebra (Witt p) A₀] [Ring B] [Algebra (NormalClosureIntegers (𝒦 u))[X] B]
  {τ : 𝔰.Twist (PowerSeries (Witt p)) (LaurentRing₃ A₀)} {𝒯 : Torus (𝒦 u)} {P : Par N} {ρ H : GL (Fin N) (𝒦 u) → B}
  {R B' : Type} [CommRing R] [Ring B'] [Algebra R B'] {r : A₀ →+* R} {β : B →+* B'} {S : Set (Pl K)} {U : OpenSubgroup 𝒯.G} {ϖ : (Af K)ˣ → 𝒯.G} {n i : ℤ}
  {t : 𝒯.G → Pole p ((F u).Idx N) → B}

section
variable (N M h 𝔰 A₀ τ 𝒯 P r β S U ϖ n i t)

def tw : 𝒯.G →* PowerSeries (Witt p) := (Units.coeHom _).comp ((MC.onePow (Witt p)).comp 𝒯.d)

variable {𝒯}

structure Approx : Prop where
  cls : IsClassFn S ϖ
  cond : EF.Op.TestVectors₂.Cond N 𝔰 u M ϖ
  inc : ∀ x z, ϖ (x * 𝔰.X.inc u z) / (ϖ x * 𝒯.S.π z) ∈ U

def Fine : Prop := ∀ z ∈ U, (∀ a ∈ low p A₀ n, LaurentRing₃.coeff i (tw 𝒯 z • a) = LaurentRing₃.coeff i a) ∧ ∀ c α, (p : B) ^ h ∣ t (c * z) α - t c α

variable {N 𝔰 A₀}

def stageTestVector (x : (Af K)ˣ) (a : LaurentRing₃ A₀) (α : Pole p ((F u).Idx N)) : B' := r (LaurentRing₃.coeff i (tw 𝒯 (ϖ x)⁻¹ • a)) • β (t (ϖ x) α)

variable (p) in
def jr : Z2 p →+* R := r.comp ((algebraMap (Witt p) A₀).comp (algebraMap _ _))

variable (𝒯) in
structure IsInf : Prop where
  nil : (p : A₀) ^ h = 0
  ψ : ∀ z, (τ.ψ (𝔰.X.inc u z)).val = algebraMap _ _ (tw 𝒯 (𝒯.S.π z))
  s : P.s = τ.s
end

theorem exists_fine (nil : (p : A₀) ^ h = 0) (ht : IsTest (F u) P ρ 𝒯.S t) (n i) : ∃ U, Fine N h A₀ U n i t := by
  obtain ⟨e, z⟩ := exists_pow_smul_low_coeff_eq_zero (p := p) ⟨h, nil⟩ n i
  obtain ⟨U, c⟩ := ht.cts h
  have cd : Continuous fun g => (𝒯.d g).toAdd := continuous_induced_rng.2 ((continuous_toAdd.comp 𝒯.E.ℓ.continuous).congr fun g => (𝒯.d_eq g).symm)
  obtain ⟨O, le, o, m⟩ := eventually_nhds_iff.1 ((cd.tendsto 1).eventually (ArtinSoluble.isCont_self_iff.1 (MC.Annihilation.isCont_onePow (p := p) (R := Witt p)) e _))
  obtain ⟨V, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  refine ⟨V.1 ⊓ U, fun g m => ⟨fun a k => ?_, c g m.2⟩⟩
  have := z ((tw 𝒯 g - tw 𝒯 1) • a) (Submodule.smul_mem_smul (le g (l m.1)) k)
  rwa [map_one, sub_smul, one_smul, map_sub, sub_eq_zero] at this

theorem map_dvd (nil : (p : A₀) ^ h = 0) (r : A₀ →+* R) {b} (d : (p : B) ^ h ∣ b) : β b = 0 := by
  have : (p : B') ^ h = 0 := by simpa using congrArg ((algebraMap R B').comp r) nil
  obtain ⟨c, rfl⟩ := d
  simp [this]

theorem test_J : Kron.IsTest .univ (P.J (𝒦 u) : Set (GL (Fin N) (𝒦 u))) := by
  have c : Continuous (idOrInverseTranspose (N := N) (R := 𝒦 u) P.o) := by
    cases P.o
    exacts [Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩, continuous_id]
  have i : Involutive (idOrInverseTranspose (N := N) (R := 𝒦 u) P.o) := fun _ => by cases P.o <;> rfl
  exact ⟨(Homeomorph.mk i.toPerm c c).isCompact_preimage.2 isCompact_iwahori₅, isOpen_iwahori₇.preimage c, by simp⟩

theorem indicator_heckeFunction_one : Set.indicator (P.J (𝒦 u)) (fun x => β (P.hk ρ 1 x)) = fun x => β (P.hk ρ 1 x) := Set.indicator_eq_self.2 <| support_subset_iff'.2 fun x n => by
  rw [Par.hk, if_neg, map_zero]
  rintro ⟨a, ha, b, hb, e⟩
  exact n (show idOrInverseTranspose P.o x ∈ iwahoriSubgroup₈ _ N from e ▸ mul_mem (mul_mem ha (one_mem _)) hb)

theorem vint_meas_eq_sum_preimage {α} (dist : Kron.IsDist .univ ((τ.𝔟 u).φ ∘ EF.Op.meas (F u) τ.s (τ.𝔟 u).S (τ.𝔟 u).Λ₀ α)) {f : GL (Fin N) (𝒦 u) → B'} (sf : IsSch .univ f)
    (cp : ∀ {y}, f y ≠ 0 → y ∈ ArtinSoluble.L.Vec.cpt (𝒦 u) N) (φ : B' → LaurentRing₃ A₀ →+ B') (z : φ 0 = 0) :
    EF.Op.TestVectors₂.vectorValuedIntegral₂ (fun V => (τ.𝔟 u).mu (F u) τ.s (τ.ψ ∘ 𝔰.X.inc u) (V.indicator fun _ => (1 : LaurentRing₃ A₀)) α) (fun y => φ (f y)) =
      ∑ b ∈ sf.finite.toFinset, φ b (((τ.𝔟 u).φ ∘ EF.Op.meas (F u) τ.s (τ.𝔟 u).S (τ.𝔟 u).Λ₀ α) (f ⁻¹' {b})) := by
  refine .trans (finsum_congr fun w => ?_) (EF.Op.TestVectors₂.vint_comp_eq_sum_fiber dist sf φ z)
  obtain rfl | n := eq_or_ne w 0
  · rfl
  have le : (fun y => φ (f y)) ⁻¹' {w} ⊆ ArtinSoluble.L.Vec.cpt (𝒦 u) N := fun y (e : φ _ = w) => cp fun k => n (by rw [← e, k, z])
  generalize (fun y => φ (f y)) ⁻¹' {w} = V at le
  have ind {Y A : Type} [CommRing A] {μ : Set Y → A} (z : μ ∅ = 0) (V : Set Y) : integ μ (V.indicator fun _ => (1 : A)) = μ V := by
    obtain _ | _ := subsingleton_or_nontrivial A
    · exact Subsingleton.elim _ _
    rw [integ, finsum_eq_single _ 1 fun a n => ?_, smul_eq_mul, mul_one]
    · congr 1; ext y; by_cases m : y ∈ V <;> simp [m]
    obtain rfl | k := eq_or_ne a 0
    · simp
    · refine smul_eq_zero_of_left (.trans (congrArg μ ?_) z) _
      ext y; by_cases m : y ∈ V <;> simp [m, n.symm, k.symm]
  refine congrArg w (.trans (congrArg (integ _) (funext fun y => ?_)) (ind dist.empty V))
  by_cases m : y ∈ V
  · rw [comp_apply, τ.unit u _ (le m).2, div_self', Units.val_one, one_smul]
  · rw [Set.indicator_of_notMem m, smul_zero]

variable (sub : P.IsSub ρ) (inf : IsInf h τ 𝒯 P)
include sub inf

theorem isSch_univ_hk (r : A₀ →+* R) : IsSch .univ fun x => β (P.hk ρ 1 x) := by
  obtain ⟨c, e⟩ := Diag.pow_dvd_heckeFunction_mul_sub sub h
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, (sub.isHecke_heckeFunction₂ (one_mem _)).compact.comp_left β.map_zero, by simp⟩
  filter_upwards [((continuous_const_mul x⁻¹).tendsto' x 1 (by simp)).eventually_mem (basis_lev.mem c)] with y m
  simpa [sub_eq_zero] using map_dvd (β := β) inf.nil r (e x _ m)

theorem isType (r : A₀ →+* R) : EF.Op.TestVectors₂.IsType (P.J (𝒦 u)) fun x => β (P.hk ρ 1 x) := by
  have one : P.hk ρ 1 1 = 1 := by
    have : EF.Op.cyc (1 : 𝒦 u) = 1 := by simpa [EF.Op.cyc] using leftInverse_invFun (f := fun z : ℤ_[p] => (z : ℚ_[p])) Subtype.val_injective 1
    rw [Par.hk, if_pos ⟨1, one_mem _, 1, one_mem _, by simp⟩]; simp [sub.one, cycPow, this]
  refine ⟨test_J, by rw [one, map_one], fun g a k b => ?_, by rw [indicator_heckeFunction_one]; exact (isSch_univ_hk sub inf r).1⟩
  simpa [one] using congrArg β ((sub.isHecke_heckeFunction₂ (one_mem _)).act g a k b 1)

variable (hj : ∀ z, β (integersToAlgebraHom (𝒦 u) B z) = algebraMap R B' (jr p r z)) (ap : Approx N M 𝔰 S U ϖ)
include hj ap

theorem muTest_eq (g k x a α) : ∀ᶠ s in atTop,
    EF.Op.TestVectors₂.muTest τ (P.J (𝒦 u)) (fun x => β (P.hk ρ 1 x)) (fun y => if ϖ y / g ∈ U then 1 else 0) (r.toAddMonoidHom.comp (LaurentRing₃.coeff k)) x a α =
      ∑ i ∈ s, stageTestVector r β ϖ i (Diag.diagVec 𝒯 (F u) P ρ U g (k - i)) x a α := by
  let f (y : GL (Fin N) (𝒦 u)) := if ϖ x / 𝒯.S.π y.det / g ∈ U then β (P.hk ρ 1 y) else 0
  have s := isSch_univ_hk (β := β) sub inf r
  have cl : IsClopen {y : GL (Fin N) (𝒦 u) | ϖ x / 𝒯.S.π y.det / g ∈ U} :=
    U.isClopen.preimage ((continuous_const.div' (𝒯.S.π.continuous.comp Matrix.GeneralLinearGroup.continuous_det)).div' continuous_const)
  have sf : IsSch .univ f := ⟨(LocallyConstant.indicator ⟨_, s.1⟩ cl).2, s.2.mono fun y n => (ite_ne_right_iff.1 n).2, by simp⟩
  let μ := (τ.𝔟 u).φ ∘ EF.Op.meas (F u) τ.s (τ.𝔟 u).S (τ.𝔟 u).Λ₀ α
  have dist : Kron.IsDist .univ μ := ((EF.Op.isMeas (F u) τ.s N (τ.𝔟 u).S (τ.𝔟 u).Λ₀).dist α).map (τ.𝔟 u).φ.toAddMonoidHom
  have cp {y} (n : f y ≠ 0) : y ∈ ArtinSoluble.L.Vec.cpt (𝒦 u) N := by
    rw [← Circ.orient_orient₂ P.o y]
    exact Circ.ori_mem_cptG P.o (Circ.iw_le_cptG (Set.indicator_eq_self.1 (indicator_heckeFunction_one (P := P) (ρ := ρ) (β := β)) (ite_ne_right_iff.1 n).2))
  obtain ⟨ψ, ψ₁, ψ₂, ψ₃⟩ := Diag.coeff_bd (N := N) 𝒯 (F u) inf.nil (τ.𝔟 u) fun z e => τ.unit u z e ▸ inf.ψ z
  have dv (i) : β (Diag.diagVec 𝒯 (F u) P ρ U g i (ϖ x) α) = ∑ b ∈ sf.finite.toFinset, r (LaurentRing₃.coeff i (tw 𝒯 (ϖ x) • μ (f ⁻¹' {b}))) • b := by
    let := Module.compHom B' (jr p r)
    refine (Diag.map_diagVec (e := h) 𝒯 (F u) sub β.toAddMonoidHom (fun z b => (β.map_mul _ _).trans (hj z ▸ (Algebra.smul_def (jr p r z) _).symm))
      (fun b => (map_nsmul β _ b).symm.trans (map_dvd inf.nil r ⟨b, by simp⟩)) U g i _ α).trans
      (.trans (finsum_congr fun b => ?_) (sf.integ_eq (μ := fun V => r (LaurentRing₃.coeff i (tw 𝒯 (ϖ x) • μ V))) (by simp [dist.empty])))
    obtain rfl | n := eq_or_ne b 0
    · simp
    · refine congrArg (r · • b) ((ψ₁ i _).symm.trans (congrArg _ ?_))
      rw [map_mul, map_mul, ψ₂, inf.s]
      exact congrArg _ (ψ₃ _ α _ fun y (e : f y = b) => cp (e.trans_ne n)).symm
  filter_upwards [sf.finite.toFinset.eventually_all.2 fun b _ => coeff_mul (tw 𝒯 (ϖ x)⁻¹ • a) (tw 𝒯 (ϖ x) • μ (f ⁻¹' {b})) k] with s e
  simp only [stageTestVector, dv, Finset.smul_sum]
  rw [Finset.sum_comm, EF.Op.TestVectors₂.muTest, indicator_heckeFunction_one]
  refine .trans (congrArg _ (funext fun y => ?_)) ((vint_meas_eq_sum_preimage dist sf cp
    (fun b => ((smulAddHom R B').flip b).comp ((r.toAddMonoidHom.comp (LaurentRing₃.coeff k)).comp (.mulLeft a))) (by simp)).trans (Finset.sum_congr rfl fun b m => ?_))
  · have := ap.inc x y.det⁻¹
    rw [map_inv, map_inv, ← div_eq_mul_inv, ← div_eq_mul_inv] at this
    have : ϖ (x / 𝔰.X.inc u y.det) / g ∈ U ↔ ϖ x / 𝒯.S.π y.det / g ∈ U := by rw [← mul_mem_cancel_left this (y := _ / _ / g), div_mul_div_cancel]
    simp only [f, this]
    ext; split_ifs <;> simp
  · simp only [smul_smul (M := R), ← Finset.sum_smul, ← map_mul, ← map_sum, ← e b m, smul_mul_smul_comm, inv_mul_cancel, map_one, one_smul]; rfl

variable (ht : IsTest (F u) P ρ 𝒯.S t) (fine : Fine N h A₀ U n i t)
include ht fine

theorem shift_stg_eq_coeff_smul (g k x) {a} (m : a ∈ low p A₀ n) (α) : EF.Op.TestVectors₂.shift τ (jr p r) (stageTestVector r β ϖ i t) g k x a α =
    r (LaurentRing₃.coeff i (tw 𝒯 (ϖ x)⁻¹ • a)) • β (mv (F u) (integersToAlgebraHom (𝒦 u) B) 𝒯.S.π t g k (ϖ x) α) := by
  have ps {y : Pole p ((F u).Idx N) → B} (z : ∀ e : ℕ, ∀ᶠ α in cofinite, (p : B) ^ e ∣ y α) (c : R) : c • β (psum p y) = ∑ᶠ α, c • β (y α) := by
    obtain ⟨s, e, le⟩ := ((Diag.psum_spec (Diag.isPadicallyComplete_of_isAdicComplete sub.complete) z h).and (eventually_ge_atTop (eventually_cofinite.1 (z h)).toFinset)).exists
    have := map_dvd (β := β) inf.nil r e
    rw [map_sub, sub_eq_zero] at this
    rw [this, map_sum, Finset.smul_sum, EF.Op.TestVectors₂.finsum_eq_sum_of_eq_zero s fun α n => ?_]
    rw [map_dvd inf.nil r (by_contra fun k => n (le (by simpa using k))), smul_zero]
  rw [mv, ps fun e => (ht.null _ e).mono fun _ d => Diag.dvd_left d _]
  refine finsum_congr fun γ => ?_
  generalize (g * k).det⁻¹ = z
  obtain ⟨v, mv, e⟩ : ∃ v ∈ U, ϖ (x * 𝔰.X.inc u z) = ϖ x * 𝒯.S.π z * v := ⟨_, ap.inc x z, (mul_div_cancel _ _).symm⟩
  have := map_dvd (β := β) inf.nil r ((fine v mv).2 (ϖ x * 𝒯.S.π z) γ)
  rw [map_sub, sub_eq_zero] at this
  rw [map_mul β, hj, ← Algebra.smul_def, smul_comm, stageTestVector, e, this, inf.ψ, ← Algebra.smul_def, ← (fine _ (inv_mem mv)).1 (tw 𝒯 (ϖ x)⁻¹ • a) (Submodule.smul_mem _ _ m),
    smul_smul (tw 𝒯 _), smul_smul (tw 𝒯 _), ← map_mul, ← map_mul, mul_comm (ϖ x), mul_inv_rev, mul_inv_rev, mul_assoc, inv_mul_cancel_right]

theorem isVec_low_stg : EF.Op.TestVectors₂.IsVec τ S M (low p A₀ n) (jr p r) (P.J (𝒦 u)) (fun x => β (P.hk ρ 1 x)) (stageTestVector r β ϖ i t) :=
  let f c (a : low p A₀ n) α := r (LaurentRing₃.coeff i (tw 𝒯 c⁻¹ • a.1)) • β (t c α)
  { cls := ⟨ap.cls.1.comp f, fun x z => congrArg f (ap.cls.2 x z), fun x z m => congrArg f (ap.cls.3 x z m)⟩
    cond g m x := congrArg f (ap.cond g m x)
    add x a _ b _ := funext fun α => by simp only [stageTestVector, smul_add, map_add, add_smul, Pi.add_apply]
    smul x z a _ := funext fun α => by
      have : EF.Op.toW ((z : PadicAlgCl p) : ℂ_[p]) = algebraMap _ (Witt p) z := leftInverse_invFun Subtype.val_injective (algebraMap _ (Witt p) z)
      rw [stageTestVector, smul_comm, ← PowerSeries.C_eq_algebraMap, coeff_C, map_mul, mul_smul, this]; rfl
    cts x := (exists_pow_smul_low_coeff_eq_zero (p := p) ⟨h, inf.nil⟩ n i).imp fun e z a m => funext fun α => by rw [stageTestVector, z _ (Submodule.smul_mem _ _ m), map_zero, zero_smul]; rfl
    null x := (ht.null (ϖ x) h).mono fun α d a _ => by rw [stageTestVector, map_dvd inf.nil r d, smul_zero]
    act g a k b x c m α := by rw [shift_stg_eq_coeff_smul sub inf hj ap ht fine g k x m, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, ht.act g a k b, stageTestVector] }

theorem conv_stg_eq_stg_conv (cp : HasCompactSupport H) (x) {a} (m : a ∈ low p A₀ n) :
    EF.Op.TestVectors₂.conv τ (jr p r) (P.J (𝒦 u)) (fun x => β (H x)) (stageTestVector r β ϖ i t) x a = stageTestVector r β ϖ i (conv (F u) (integersToAlgebraHom (𝒦 u) B) 𝒯.S.π (P.J (𝒦 u)) H t) x a := by
  obtain ⟨s, e⟩ := EF.Op.TestVectors₂.exists_cosets (test_J (P := P) (𝒦 := 𝒦) (u := u)).2 (IsCompact.inv cp)
  have z (q) (n : q ∉ s) : H q.out⁻¹ = 0 := image_eq_zero_of_notMem_tsupport (e q n)
  ext α
  rw [EF.Op.TestVectors₂.conv, stageTestVector, conv, EF.Op.TestVectors₂.finsum_eq_sum_of_eq_zero s fun q n => by simp [z q n], EF.Op.TestVectors₂.finsum_eq_sum_of_eq_zero s fun q n => by simp [z q n]]
  simp only [shift_stg_eq_coeff_smul sub inf hj ap ht fine _ _ x m, map_sum, Finset.smul_sum, mul_smul_comm, map_mul]

end ArtinAllFields.EF.An.Core
