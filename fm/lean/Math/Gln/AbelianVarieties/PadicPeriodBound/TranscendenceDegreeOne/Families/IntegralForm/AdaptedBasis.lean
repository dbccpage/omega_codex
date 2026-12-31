import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.IntegralForm.IdempotentsOverSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.FrameAtMostPrimes

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Je
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LU
open MvPowerSeries (coeff constantCoeff)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime]
  {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} {r : s.JetGridPresentation W m m' h} {i : ℕ} {D₀ : NodeJetData Φ K s.z}
  (𝒥 : BranchDataOverField r i D₀) (j : ℕ) {v : Plc K} (L : Lcl v)
theorem isInvariantOnSheets_of_diagonal {z : Φ.T} {j} (u : IsUnit (c.SheetFrameMatrix z j)) {e : Matrix _ _ (PS n K)} {χ : c.Gx.ι j → Prop}
    (h : c.SheetFrameMatrix z j * e.map toC = diagonal (fun σ => if χ σ then 1 else 0) * c.SheetFrameMatrix z j) : IsInvariantOnSheets (c.X j) z fun σ => χ ((c.eG j).symm σ) := by
  rintro s ⟨τ, t⟩ σ
  have b : ∀ σ a, constantCoeff (c.SheetFrameMatrix z j ((c.eG j).symm σ) a) = (σ.1 ((c.fr j).b (c.eG j a))).1 z := fun σ a => by
    rw [SheetFrameMatrix, sr, Equiv.apply_symm_apply]; exact ser_const c.std.2.1 z _
  have q : ∀ σ a, ∑ x, (σ.1 ((c.fr j).b (c.eG j x))).1 z * algebraMap K ℂ (constantCoeff (e x a)) =
      (if χ ((c.eG j).symm σ) then 1 else 0) * (σ.1 ((c.fr j).b (c.eG j a))).1 z := fun σ a => by
    have := congrArg constantCoeff (congrFun₂ h ((c.eG j).symm σ) a)
    simpa only [diagonal_mul, mul_apply (M := c.SheetFrameMatrix z j), map_sum, map_mul, b, map_apply, MvPowerSeries.constantCoeff_map, apply_ite constantCoeff, map_one, map_zero] using this
  obtain ⟨a, ha⟩ : ∃ a, ((s * σ).1 ((c.fr j).b (c.eG j a))).1 z ≠ 0 := by
    by_contra! n
    obtain ⟨w, e⟩ := u.exists_right_inv
    have := congrArg constantCoeff (congrFun₂ e ((c.eG j).symm (s * σ)) ((c.eG j).symm (s * σ)))
    simp only [mul_apply, map_sum, map_mul, b, n, zero_mul, Finset.sum_const_zero, one_apply_eq, map_one] at this
    exact zero_ne_one this
  have := congrArg τ (q σ a)
  simp only [map_sum, map_mul, t, AlgEquiv.commutes, apply_ite τ, map_one, map_zero] at this
  have := mul_right_cancel₀ ha ((q (s * σ) a).symm.trans this)
  by_cases x : χ ((c.eG j).symm σ) <;> by_cases y : χ ((c.eG j).symm (s * σ)) <;> simp_all
theorem C_inj {R α β : Type} [CommRing R] {X Y : Matrix α β (PS n R)} (e : X.map (MvPolynomial.C (σ := Ax)) = Y.map MvPolynomial.C) : X = Y :=
  Matrix.map_injective (MvPolynomial.C_injective _ _) e
def Uu : (Matrix (c.β.ι j) (c.β.ι j) (PS n K))ˣ := (𝒥.is j).1.unit
theorem adaptedBasis_matrix_val_eq : (Uu 𝒥 j).1 = (𝒥.D j).U := rfl
def Ψ₀ (f : (c.X j).S) := (Uu 𝒥 j).1 * 𝒥.J.M j (c.em j f) * (Uu 𝒥 j)⁻¹.1
theorem Ψ_eq (t) (f : (c.X j).S) : 𝒥.Ψ j t (c.em j f) = (Ψ₀ 𝒥 j f).map MvPolynomial.C := by
  rw [Ψ₀, Matrix.map_mul, adaptedBasis_matrix_val_eq, ← (𝒥.is j).2.1 t f, ← adaptedBasis_matrix_val_eq, mul_assoc, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
theorem sub_eq {R α β : Type} [CommRing R] [Fintype β] [DecidableEq β] (ι : α → β) (X : Matrix β β R) :
    (1 : Matrix β β R).submatrix ι id * X * (1 : Matrix β β R).submatrix id ι = X.submatrix ι ι := by ext; simp [mul_apply, one_apply]
theorem appK (B : 𝒥.J.Brn) : ∃ N : ℕ, N ≠ 0 ∧ ∀ j, App (Ψ₀ 𝒥 j) N (pj br _) ∧ ∀ γ, App (Ψ₀ 𝒥 j) N (pj br _ * (𝒥.D j).e γ * pj br _) := by
  obtain ⟨N, N0, hN⟩ := B.idm
  refine ⟨N, N0, fun j => ?_⟩
  have un : IsUnit (N : K) := (Nat.cast_ne_zero.2 N0).isUnit
  obtain ⟨a, ha⟩ : ∃ a, a = (Uu 𝒥 j).1 * 𝒥.J.s' j := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 𝒥.J.s j * (Uu 𝒥 j)⁻¹.1 := ⟨_, rfl⟩
  have ba : b * a = 1 := by rw [ha, hb, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (𝒥.J.s' j), Units.inv_mul, Matrix.one_mul, (𝒥.J.ss j).1]
  have key : ∀ (e : Matrix _ _ (PS n K)) (χ : c.Gx.ι j → Prop), c.SheetFrameMatrix s.z j * e.map toC = diagonal (fun σ => if χ σ then 1 else 0) * c.SheetFrameMatrix s.z j →
      App (Ψ₀ 𝒥 j) N (a * e * b) ∧ pj br _ * (a * e * b) = a * e * b * pj br _ ∧ (a * e * b).submatrix (𝒥.ι j) (𝒥.ι j) = e := fun e χ q => by
    obtain ⟨e', q', ap⟩ := hN j _ (isInvariantOnSheets_of_diagonal (𝒥.J.unit j) q)
    obtain rfl : e' = e := Matrix.map_injective toC_inj ((𝒥.J.unit j).mul_left_cancel (q'.trans (by simpa only [Equiv.symm_apply_apply] using q.symm)))
    have ap : App (Ψ₀ 𝒥 j) N (a * e' * b) := by
      have := App.conj (φ := fun f : (c.X j).S => 𝒥.J.M j (c.em j f)) (fun M => let ⟨s, f, p⟩ := ap M; ⟨s, f, fun y x => van_iff.1 (p y x)⟩) (Uu 𝒥 j).1 (Uu 𝒥 j)⁻¹.1
      rw [show a * e' * b = (Uu 𝒥 j).1 * (𝒥.J.s' j * e' * 𝒥.J.s j) * (Uu 𝒥 j)⁻¹.1 by simp only [ha, hb, Matrix.mul_assoc]]; exact this
    refine ⟨ap, ?_, ?_⟩
    · simpa only [mul_one, one_mul] using ap.rel un (A := pj br _) (B := 1) (A' := 1) (B' := pj br _) fun f => by
        rw [mul_one, one_mul]
        exact blk_iff.1 fun x x' n => MvPolynomial.C_injective Ax _ ((congrFun₂ (Ψ_eq 𝒥 j 0 f) x x').symm.trans
          (((𝒥.is j).2.2.2.2.1.blk 0 ⟨_, trivial⟩ x x' n).trans (map_zero _).symm))
    · rw [← sub_eq, ap.rel un (A' := b) (B' := a) fun f => ?_]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ba, Matrix.mul_assoc, ba, Matrix.one_mul, Matrix.mul_one]
      · have := (𝒥.on j).2.1 0 f
        rw [Ψ_eq, submatrix_map] at this
        rw [sub_eq, C_inj this, ha, hb, Ψ₀]
        calc _ = 𝒥.J.s j * 𝒥.J.M j (c.em j f) * 𝒥.J.s' j := by rw [((𝒥.J.ss j).2 _).1, Matrix.mul_assoc, (𝒥.J.ss j).1, Matrix.mul_one]
          _ = 𝒥.J.s j * ((Uu 𝒥 j)⁻¹.1 * (Uu 𝒥 j).1) * 𝒥.J.M j (c.em j f) * ((Uu 𝒥 j)⁻¹.1 * (Uu 𝒥 j).1) * 𝒥.J.s' j := by simp only [Units.inv_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨p₁, p₂, p₃⟩ := key 1 (fun _ => True) (by simp)
  rw [Matrix.mul_one] at p₁ p₂ p₃
  have ab := proj_eq (𝒥.on j).1 p₂ p₃
  refine ⟨ab ▸ p₁, fun γ => ?_⟩
  obtain ⟨p₁, -, p₃⟩ := key _ (fun σ => PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j σ) = γ) (((𝒥.on j).2.2 γ).trans (congrArg (diagonal · * c.SheetFrameMatrix s.z j) (funext fun σ => by congr)))
  rw [← ext_blk (𝒥.on j).1 p₃, ← ab]
  refine (congrArg (App _ N) ?_).mpr p₁
  calc _ = a * (b * a) * ((𝒥.D j).e γ).submatrix (𝒥.ι j) (𝒥.ι j) * (b * a) * b := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [ba, Matrix.mul_one]
theorem e_eq (γ) : (𝒥.D j).e γ = pj br _ * (𝒥.D j).e γ * pj br _ + if γ = 1 then 1 - pj br _ else 0 := by
  ext1 x x'
  have := ((𝒥.is j).2.2.2.2.1.idm.2 γ).2.2 x x'
  simp only [pj, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.ite_apply, Matrix.sub_apply, one_apply, diagonal_apply, Matrix.zero_apply]
  by_cases a : br x <;> by_cases b : br x' <;> by_cases e : x = x' <;> simp_all

def κL : 𝓞 K →+* L.O := (algebraMap _ K).codRestrict _ fun x => (L.mem _).2 ⟨x, 1, (Ideal.ne_top_iff_one _).1 v.max.ne_top, by simp⟩
theorem κ_unit {x : 𝓞 K} (h : x ∉ v.I) : IsUnit (κL L x) :=
  have z : (x : K) ≠ 0 := fun e => h (by rw [RingOfIntegers.coe_eq_zero_iff.1 e]; exact zero_mem _)
  .of_mul_eq_one ⟨(x : K)⁻¹, (L.mem _).2 ⟨1, x, h, by simp [z]⟩⟩ (Subtype.ext (mul_inv_cancel₀ z))
theorem loc : IsLocalRing L.O := .of_isUnit_or_isUnit_one_sub_self fun x => by
  obtain ⟨a, b, n, e⟩ := (L.mem _).1 x.2
  have e : κL L b * x = κL L a := Subtype.ext e
  by_cases h : a ∈ v.I
  · exact .inr (isUnit_of_mul_isUnit_right (x := κL L b) (by rw [mul_sub, mul_one, e, ← map_sub]; exact κ_unit L fun m => n (by simpa using add_mem m h)))
  · exact .inl (isUnit_of_mul_isUnit_right (e ▸ κ_unit L h))
theorem natCast_notMem_prime_of_lt {N : ℕ} (N0 : N ≠ 0) (h : N < v.p.1) : (N : 𝓞 K) ∉ v.I := fun m => by
  obtain ⟨a, b, e⟩ := ((Nat.coprime_of_lt_prime N0 h v.p.2).isCoprime.map (Int.castRingHom (𝓞 K)))
  simp only [map_natCast] at e
  exact (Ideal.ne_top_iff_one _).1 v.max.ne_top (e ▸ add_mem (Ideal.mul_mem_left _ _ v.mem) (Ideal.mul_mem_left _ _ m))
theorem upI {α β : Type} {X Y : Matrix α β (PS n L.O)} (e : X.map L.up = Y.map L.up) : X = Y := Matrix.map_injective (up_inj Subtype.val_injective) e
theorem h_em : ∃ f : (c.X j).S, c.cov.h j = c.em j f ∧ ∃ s : ℕ, f.1 = bd Φ ^ s * (c.fr j).h.1 :=
  let ⟨s, _, h⟩ := c.h_eq j
  ⟨⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ s * (c.fr j).h, (h _ rfl).symm.trans (c.em_eq j _).symm, s, rfl⟩
theorem fr_em (x) : ∃ f : (c.X j).S, c.cov.fr j x = c.em j f :=
  ⟨⟨_, (c.X j).le (pol_le (bd_mem c.st))⟩ ^ _ * (c.fr j).b _ * ⟨_, (c.X j).le rawAuxFunction_mem_regular⟩ ^ _, (((c.iso_eq j).2 _).2.2 x rfl).symm.trans (c.em_eq j _).symm⟩
variable {𝒥 j L}
theorem adj (o : IntegralJetForm 𝒥.J j L) {N : ℕ} (un : IsUnit (N : L.O)) (a : App (Ψ₀ 𝒥 j) N (pj br _)) :
    ∃ o : IntegralJetForm 𝒥.J j L, pj br _ * (o.E.map L.up * (Uu 𝒥 j)⁻¹.1) = o.E.map L.up * (Uu 𝒥 j)⁻¹.1 * pj br _ := by
  obtain ⟨C, hC⟩ := o.eq.1.mul (Uu 𝒥 j)⁻¹.isUnit
  have e : ∀ f, C.1 * Ψ₀ 𝒥 j f * C⁻¹.1 = (o.Λ f).map L.up := fun f => by
    rw [Units.mul_inv_eq_iff_eq_mul, hC, Ψ₀, ← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, ← o.eq.2.2, mul_assoc]
  obtain ⟨π, hπ, -⟩ := App.int L.O un (by simpa only [e] using a.conj C.1 C⁻¹.1)
  have := loc L
  have : CharZero (PS n L.O) := charZero_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective
  obtain ⟨V, hV⟩ := adapt (E := br) (X := π) (upI L (by
    rw [Matrix.map_mul, hπ, mul_assoc, mul_assoc C.1 _ C⁻¹.1, Units.inv_mul_cancel_left, ← mul_assoc, mul_assoc C.1, projector_mul_self₂, mul_assoc])) (up_inj (f := L.O.subtype) Subtype.val_injective (by
    rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, hπ, projector_map₃, trace_units_conj]))
  refine ⟨⟨(cjH V).comp o.Λ, V.1 *ᵥ o.ω, V.1 * o.E, o.E' * V⁻¹.1, ⟨by rw [Matrix.map_mul]; exact (V.isUnit.map L.up.mapMatrix).mul o.eq.1, ?_,
    fun f => map_conj_mul_eq_mul L.up V (o.eq.2.2 f)⟩, by rw [mul_assoc, Units.inv_mul_cancel_left, o.inv], fun a F hF => ?_⟩, ?_⟩
  · rw [Matrix.map_mul, ← mulVec_mulVec, o.eq.2.1]; exact funext fun x => (L.up.map_mulVec _ _ x).symm
  · obtain ⟨u, iu, a, b⟩ := o.pow a F hF
    exact ⟨_, ((V.isUnit.map L.dn.mapMatrix).mul iu).mul (V⁻¹.isUnit.map (F.comp L.dn).mapMatrix), map_conj_mulVec (F.comp L.dn) L.dn V a, fun f => map_conj_mul_eq_pow_mul (F.comp L.dn) L.dn V (b f)⟩
  · show _ * ((V.1 * o.E).map _ * _) = (V.1 * o.E).map _ * _ * _
    have := congrArg (·.map L.up * C.1) hV
    simp only [Matrix.map_mul, projector_map₃, hπ, mul_assoc, Units.inv_mul, mul_one] at this
    rw [Matrix.map_mul, mul_assoc (V.1.map _), ← hC, mul_assoc, this]

end TranscendenceDegreeOne.E.Je
