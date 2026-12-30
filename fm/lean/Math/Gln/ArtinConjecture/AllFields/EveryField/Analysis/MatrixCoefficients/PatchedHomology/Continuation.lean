import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Subquotient
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.Purity
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {A B C : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B]
  [CommRing A] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C] {F : Model 𝔈 K} {P : Par (n + 1)} {ρ : GL (Fin (n + 1)) K → B} {𝒯 : Torus K} {Θ : MC.𝔸 A 𝒯.G} {x : BanachAlgebraPoint p A C}
  {ω : Aˣ} {b : ℤ} {f : Chars 𝒯.G C → x.A}

theorem ext_of_smul {s} {φ : GL (Fin (n + 1)) K → A} {a : A} (reg : IsRegular a) (ε : 𝒯.Ext F s φ (a • Θ)) :
    ∃ ε' : 𝒯.Ext F s φ Θ, ε'.m.edge (a • ε'.θ) = ε.m.edge ε.θ := by
  obtain ⟨θ, e⟩ : algebraMap A _ a ∣ ε.θ := by
    have := Diag.mem_of_mc (J := .span {a}) (x := ε.θ) ε.m
    simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
    exact this (ε.unit.dvd_mul_left.1 ⟨Θ, by rw [← ε.eq, Algebra.smul_def]⟩)
  have : Module.Flat A (MC.𝔸 A 𝒯.G) := by first | infer_instance | exact .trans A (𝕆 A) _
  refine ⟨⟨ε.m, θ, ε.u, ε.unit, ε.supp, ε.vec, Module.Flat.isSMulRegular_of_isRegular reg (ε.eq.trans ?_)⟩, congrArg _ ((Algebra.smul_def ..).trans e.symm)⟩
  rw [e, map_mul, Diag.mc_const, mul_left_comm, ← Algebra.smul_def]

theorem mem_dom {s m} {χ : Chars 𝒯.G C} (h : 𝒯.S.Lifts χ (algHom m)) (big : ∀ σ ∈ cmType K s, b ≤ m σ) : χ ∈ 𝒯.dom C s b := by
  refine ⟨m, big, fun σ _ => ?_⟩
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) C := .of_algebraMap_eq' rfl
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  have := Vec.CoefficientExtension₂.ultra K
  refine (wt_eq_int_iff (δ := χ.comp 𝒯.S.π) m).2 ?_ σ
  filter_upwards [((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).preimage Units.continuous_val).mem_nhds (x := 1) (by simp)] with u hu
  refine (h u (mem_sphere_zero_iff_norm.1 hu)).trans ?_
  rw [IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C, algHom_apply]
  simp only [map_prod, map_zpow₀]; rfl

instance [IsAddTorsionFree A] : IsAddTorsionFree (𝕆 A) := ⟨fun k h => by
  simp only [← Nat.cast_smul_eq_nsmul A]
  exact Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.1 fun a b e => nsmul_right_injective h (by simpa using e))⟩

variable (F) in
theorem FormContinuation.exists_u (s) (φ₀ : GL (Fin (n + 1)) K → A) (m : Two.Maps 𝒯.E A 𝒯.d) : ∃ u, ∀ φ : GL (Fin (n + 1)) K → A, ContinuationRules.Cen F φ →
    (∀ z, φ₀ (Vec.cen _ F z) = φ (Vec.cen _ F z)) →
    ∀ α, 𝒯.atInf m (EF.Op.meas F s 𝒯.S A α) φ (·.det) = u * m.mc (m.here (EF.Op.mu F s 𝒯.S A (algebraMap A _ ∘ φ) α)) := by
  obtain ⟨Λ, _, _, _, j, _, η, ψ, h⟩ := ContinuationRules.exists_atInf m
  obtain ⟨_, hj⟩ : ∃ _ : Algebra (Z2 p) Λ, ∀ z : Z2 p, j (algebraMap _ A z) = algebraMap _ Λ z := ⟨(j.comp (algebraMap _ A)).toAlgebra, fun _ => rfl⟩
  obtain ⟨v, u, E⟩ := EF.Op.exists_twist F s (n + 1) 𝒯.S Λ η h.small
  refine ⟨Ring.inverse (ψ (EF.Op.adic (𝒯.E.𝕀 Λ) v fun z => algebraMap Λ _ (ContinuationRules.twistByDetCharacter 𝒯.S (j ∘ φ₀) η (Vec.cen _ F z)))), fun φ c eq α => ?_⟩
  have t := (c.map j).twisted 𝒯.S h.small
  let χ : (Z2 p)ˣ →* 𝒯.E.𝔸 Λ := ⟨⟨fun z => algebraMap Λ _ (ContinuationRules.twistByDetCharacter 𝒯.S (j ∘ φ) η (Vec.cen _ F z)), by simp [t.one]⟩, by simp [t.mul]⟩
  have k : EF.Op.IsCont (𝒯.E.𝕀 Λ) χ := ⟨.of_compactSpace _, fun e => ((MeasureScalarRules.cont_algebraMap (E := 𝒯.E) t.cont).2 e).comp_continuous ContinuationRules.cen_cont⟩
  replace E : 𝒯.E.twist η h.small (EF.Op.mu F s 𝒯.S Λ (algebraMap Λ _ ∘ j ∘ φ) α) =
      EF.Op.adic (𝒯.E.𝕀 Λ) v χ * EF.Op.mu F s 𝒯.S Λ (algebraMap Λ _ ∘ ContinuationRules.twistByDetCharacter 𝒯.S (j ∘ φ) η) α := by
    rw [E _ (MeasureScalarRules.cont_algebraMap (c.map j).cont), ← EF.Op.adic_mul_const u.dist k]
    refine congrArg _ (funext fun z => t.mu_eq s 𝒯.S _ (fun g => .trans ?_ (map_mul (algebraMap Λ (𝒯.E.𝔸 Λ)) _ _)) α)
    rw [← t.mul, Function.comp_apply, ContinuationRules.twist_const, Algebra.smul_def, ← map_mul, ContinuationRules.twistByDetCharacter, map_inv]
  have d := (EF.Op.isMeas F s _ 𝒯.S A).dist α
  have e U := EF.Op.meas_map F s 𝒯.S A 𝒯.S 𝒯.E.isHom_id j (fun _ _ => rfl) hj (U := U) (fun _ _ => rfl) α
  have : 𝒯.E.spec j (EF.Op.mu F s 𝒯.S A (algebraMap A _ ∘ φ) α) = EF.Op.mu F s 𝒯.S Λ (algebraMap Λ _ ∘ j ∘ φ) α := ContinuationRules.spec_adic d e c.cont fun _ => rfl
  simp only [ContinuationRules.twistByDetCharacter, Function.comp_apply, eq]
  rw [← h.twist, this, E, map_mul ψ]
  exact ((Ring.inverse_mul_cancel_left _ _ ((u.isUnit_adic k).map ψ)).trans (h.adic_eq d e c.cont Matrix.GeneralLinearGroup.continuous_det fun _ => rfl)).symm

variable [Algebra (NormalClosureIntegers K)[X] A] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] A]

theorem FormContinuation.map_hiIn {R : Type} [CommRing R] [PComplete p R] [Algebra (NormalClosureIntegers K)[X] R] (j : A →+* R) (e : ∀ Q : (NormalClosureIntegers K)[X], j (algebraMap _ A Q) = algebraMap _ R Q) :
    j ∘ P.hiIn (K := K) A = P.hiIn R := funext fun x => map_evalAtWeight (K := K) ⟨j, e⟩ (Overconvergence.near_hi (P := P) x)

variable (K) in
theorem FormContinuation.exists_alg {R : Type} [CommRing R] [Algebra (Z2 p) R] (j : A →+* R) (hj : ∀ z : Z2 p, j (algebraMap _ A z) = algebraMap _ R z) :
    ∃ _ : Algebra (NormalClosureIntegers K)[X] R, IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] R ∧ ∀ Q : (NormalClosureIntegers K)[X], j (algebraMap _ A Q) = algebraMap _ R Q :=
  let i := (j.comp (algebraMap (NormalClosureIntegers K)[X] A)).toAlgebra
  ⟨i, .of_algebraMap_eq fun z => (hj z).symm.trans (congrArg j (IsScalarTower.algebraMap_apply _ (NormalClosureIntegers K)[X] A z)), fun _ => rfl⟩

theorem isCont_hiIn : EF.Op.IsCont (maximalIdeal A) (P.hiIn (K := K) A) := by
  obtain ⟨c, h⟩ := Par.coef_smooth (K := K) (R := A) P
  refine .of_near (.intro' Vec.RationalInterpolation.isCompact_cpt Vec.RationalInterpolation.isClopen_cpt.1 <| Function.support_subset_iff'.1 fun x m =>
    Circ.orient_orient₂ P.o x ▸ Circ.ori_mem_cptG P.o (Circ.iw_le_cptG ((Par.isCoef_hi (P := P) (R := A)).support m))) fun e x => ?_
  rw [← map_mul_left_nhds_one x, eventually_map]
  filter_upwards [basis_lev.mem (e + c)] with u m
  exact Ideal.mem_of_dvd _ (h _ (Par.isCoef_hi (P := P) (R := A)) e x u m) (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p A) e)

theorem exists_ext_ref_edge_eq (h0 : algebraMap (NormalClosureIntegers K)[X] A .X = 0) (ε : 𝒯.Ext F P.s (P.hiIn A) Θ) : ∃ ε' : 𝒯.Ext F P.s (ref A P.twistedWeights) Θ, ε'.m.edge ε'.θ = ε.m.edge ε.θ := by
  have a := Diag.isCen_hi F A P
  have b := ContinuationRules.cen_ref_of_strictAnti A F P.strictAnti_wts
  have one := Par.hiIn_one (P := P) (K := K) (R := A)
  obtain ⟨u, h⟩ := FormContinuation.exists_u F P.s (ref A P.twistedWeights) ε.m
  obtain ⟨α, un⟩ := EF.Op.mu_unit F P.s 𝒯.S A a.cont a.supp (g := 1) (one ▸ isUnit_one)
  obtain rfl : ε.u = u := ((un.map ε.m.here).map ε.m.mc).mul_right_cancel <| (ε.vec α).symm.trans <| h _ ⟨a.cont, one, a.eq⟩
    (fun z => by simpa only [mul_one, b.one] using (Diag.isCen_ref_wts F P h0).eq z 1) α
  exact ⟨⟨ε.m, ε.θ, ε.u, ε.unit, ε.supp, h _ b fun _ => rfl, ε.eq⟩, rfl⟩

theorem continues [IsAddTorsionFree A] [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (NormalClosureIntegers K)[X] A (𝕆 A)] (sub : P.IsSub ρ) (nil : IsNilpotent (algebraMap (NormalClosureIntegers K)[X] A .X))
    (pt : IsPointWithWeightVariable K x.ι) (hb : P.big ≤ b) (ε : 𝒯.Ext F P.s (P.hiIn A) Θ) {Z} (bd : HasBdry F P ρ 𝒯.S Z (ε.m.edge ε.θ)) {z : Kˣ} (hz : z.val = p)
    (eig : Eig F P ρ 𝒯.S Z (P.ctr ρ z) 1 (algebraMap A _ ω)) : 𝒯.Continues F P.s b (P.hiIn A) ω Θ x (thetaU 𝒯.S x.ι P ρ Z) := by
  have : IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] (𝕆 A) := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K)[X] A (𝕆 A), ← IsScalarTower.algebraMap_apply (Z2 p) (NormalClosureIntegers K)[X] A, ContinuationRules.z2_𝕆]
  obtain ⟨l, c, sc⟩ := Par.exists_scal (P := P) (C := C) (F := F) (S := 𝒯.S) pt (by rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K)[X] A (𝕆 A)]; exact nil.map _)
  replace sc := sc.mono hb
  have k := bd.cont sub pt hz eig sc hb
  have a := Diag.isCen_hi F A P
  obtain ⟨α, un⟩ := EF.Op.mu_unit F P.s 𝒯.S A a.cont a.supp (g := 1) (by rw [Par.hiIn_one]; exact isUnit_one)
  rw [← FormContinuation.map_hiIn (algebraMap A (𝕆 A)) fun _ => (IsScalarTower.algebraMap_apply ..).symm] at sc
  rw [algebraMap_smul] at k
  exact ContinuationRules.continues_of a.cont ε hz un sc k

theorem continues_reference_of_continues_hiIn (h0 : algebraMap (NormalClosureIntegers K)[X] A .X = 0) (hb : P.big ≤ b) (h : 𝒯.Continues F P.s b (P.hiIn A) ω Θ x f) : 𝒯.Continues F P.s b (ref A P.twistedWeights) ω Θ x f := by
  obtain ⟨ε, α, z, hz, -, sc, k⟩ := h
  obtain ⟨ε', e⟩ := exists_ext_ref_edge_eq h0 ε
  have a := ContinuationRules.cen_ref_of_strictAnti A F P.strictAnti_wts
  obtain ⟨β, un⟩ := EF.Op.mu_unit F P.s 𝒯.S A a.cont ContinuationRules.support_reference_subset (g := 1) (a.one ▸ isUnit_one)
  rw [← e] at k
  refine ContinuationRules.continues_of a.cont ε' hz un ?_ k
  obtain ⟨_, _, eq⟩ := FormContinuation.exists_alg K (algebraMap A (𝕆 A)) ContinuationRules.z2_𝕆
  rwa [ContinuationRules.comp_reference ContinuationRules.z2_𝕆, ← P.isScal_iff (by rw [← eq, h0, map_zero]) x.pt hb, ← FormContinuation.map_hiIn _ eq]

theorem continues_map (hb : P.big ≤ b) (h : 𝒯.Continues F P.s b (P.hiIn A) ω Θ x f) {A' : Type} [CommRing A'] [IsCNL A'] [PComplete p A'] [Algebra (Z2 p) A']
    (j : A →+* A') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ A z) = algebraMap _ A' z) (h0 : j (algebraMap (NormalClosureIntegers K)[X] A .X) = 0) {x' : BanachAlgebraPoint p A' C} (r : x.A →A[C] x'.A)
    (e : ∀ a, r (x.ι a) = x'.ι (MC.𝕆.map j a))
    (ok : ∀ a : NormalClosureIntegers K, x.baseRingHom₂ (algebraMap _ A (Polynomial.C a)) = algebraMap ℂ_[p] x.A (a : PadicAlgCl p)) : 𝒯.Continues F P.s b (ref A' P.twistedWeights) (ω.map j) (MC.measureRingMap j Θ) x' (r ∘ f) := by
  obtain ⟨_, _, eq⟩ := FormContinuation.exists_alg K j hj
  have a := Diag.isCen_hi F A P
  obtain ⟨l, c, u⟩ := Par.coef_dom (K := K) (P := P) (m := fun _ : Emb p K => b) x.baseRingHom₂ (x.pt.point.bdd.imp fun _ h _ => h _) ok fun _ _ => hb
  have := ContinuationRules.continues_map h a.cont (.id _) (fun _ => rfl) (fun _ => rfl) j hj r e <| ContinuationRules.eventually_dilatedDistribution_comp (φ := x.ι ∘ algebraMap A _ ∘ P.hiIn A)
    ((Function.support_comp_subset (map_zero x.baseRingHom₂) _).trans a.supp) ⟨l, c, u _ (Par.isCoef_hi (P := P) (R := A))⟩ r
  rw [FormContinuation.map_hiIn j eq, show ContinuationRules.ch (.id _) (MC.𝕆.map j) Θ = MC.measureRingMap j Θ by simp [ContinuationRules.ch, MC.measureRingMap, push_id]] at this
  exact continues_reference_of_continues_hiIn ((eq _).symm.trans h0) hb this

end ArtinAllFields.EF.An.Find
