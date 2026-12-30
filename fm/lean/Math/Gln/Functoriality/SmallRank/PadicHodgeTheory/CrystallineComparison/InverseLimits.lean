import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry
open scoped TensorProduct Matrix

namespace PerfectRingCohomology
variable {p : ℕ} [Fact p.Prime]
variable (p) in
noncomputable abbrev m1M : AmaxWithCoefficients p ℤ_[p] := algebraMap (AinfWithCoefficients p ℤ_[p]) (AmaxWithCoefficients p ℤ_[p]) (iR p ℤ_[p] (mu1 p))
def TwistedInvariantVectors {n : ℕ} (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (c : ℕ) : Set (Fin n → AmaxWithCoefficients p ℤ_[p]) :=
  {x | ∀ g ∈ H, m1M p ^ c • ((ρ g).val.map (zM p) *ᵥ fun l => (mσ ℤ_[p] g).M (x l)) =
    (mσ ℤ_[p] g).M (m1M p) ^ c • x}
section
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
def LL (i : ℕ) : Submodule ℤ_[p] (∀ n, ZModPowCohomology ι f i n) where
  carrier := {x | ∀ n m (h : m ≤ n), ZModPowCohomology.r ι f i h (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  add_mem' a b n m h := by simp [a n m h, b n m h]
  smul_mem' c _ a n m h := by simp [a n m h]
end
namespace T
variable (p)
def TwistedInvariantsSpanning : Prop := ∀ (n c : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) ℤ_[p]) (b : AmaxWithCoefficients p ℤ_[p]),
  IsOpen (H : Set (Γ p)) → BreuilKisin.Hom H ρ → b ≠ 0 →
  (∀ (j : Fin n) (k : ℕ), ∃ x ∈ Submodule.span (AmaxWithCoefficients p ℤ_[p]) (TwistedInvariantVectors H ρ c),
    ∀ l, (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ (Pi.single j b : Fin n → _) l - x l) → IsCrystallineWithWeights H (toQ ρ) (Set.Ici 0)
def CrystallineCohomologyLimit : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  (i : ℕ), Base ι → Prim ι f → Crs ι f →
  ∃ (r : ℕ) (κ : LL ι f i →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (ρ : Γ p → GL (Fin r) ℤ_[p]),
    Function.Surjective κ ∧ (∀ x, κ x = 0 → ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0) ∧ BreuilKisin.Hom (Fix ι) ρ ∧
    (∀ (g : Fix ι) (x : LL ι f i) (h : (fun n => ZModPowCohomology.act ι f g i n (x.1 n)) ∈ LL ι f i),
      κ ⟨_, h⟩ = (ρ g).val *ᵥ κ x) ∧ IsCrystallineWithWeights (Fix ι) (toQ ρ) (Set.Ici 0)
end T
end PerfectRingCohomology
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.Z PadicHodge.G BreuilKisin Ideal Matrix

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_twistedInvariant_matrix_det_ne_zero {c : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {b : AmaxWithCoefficients p ℤ_[p]} (hb : b ≠ 0)
    (hs : ∀ (j : Fin n) (k : ℕ), ∃ x ∈ Submodule.span (AmaxWithCoefficients p ℤ_[p]) (TwistedInvariantVectors H ρ c),
      ∀ l, (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ (Pi.single j b : Fin n → _) l - x l) :
    ∃ P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p]), det P ≠ 0 ∧ ∀ g ∈ H,
      m1M p ^ c • ((ρ g).val.map (zM p) * P.map (mσ _ g).M) = (mσ _ g).M (m1M p) ^ c • P := by
  have := PhiModuleAlgebra.M_dom (p := p)
  obtain ⟨v, hv, h0⟩ : ∃ v : Fin n → Fin n → AmaxWithCoefficients p ℤ_[p], (∀ j, v j ∈ TwistedInvariantVectors H ρ c) ∧ det (Matrix.of v) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine pow_ne_zero n hb (M_haus fun k => ?_)
    choose x h1 h2 using fun j => hs j k
    have e : (Matrix.of x).map (Ideal.Quotient.mk (Ideal.span {(p : AmaxWithCoefficients p ℤ_[p]) ^ k})) =
        (Matrix.diagonal fun _ => b).map (Ideal.Quotient.mk _) := by
      ext j l
      refine (Ideal.Quotient.eq.2 (mem_span_singleton.2 ?_)).symm
      have := h2 j l
      rwa [Pi.single_apply, if_congr eq_comm rfl rfl] at this
    have e2 := congrArg det e
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      PhiModuleAlgebra.det_span _ hc x h1, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at e2
    simpa using e2
  refine ⟨(Matrix.of v)ᵀ, by rwa [det_transpose], fun g hg => ?_⟩
  ext i j
  have := congrFun (hv j g hg) i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this

theorem m1_ne : m1M p ≠ 0 := fun h =>
  (PhiModuleAlgebra.mDom (p := p)).2.2.2.2.1 ((PhiModuleAlgebra.mDom (p := p)).2.2.2.1 (by rw [RingHom.comp_apply, map_zero]; exact h))

theorem amaxToPeriod_padicInt (z : ℤ_[p]) : mB p ℤ_[p] (zM p z) = zB p ℤ_[p] z := by
  have := GaloisInvariantsOfPeriods.aB_alg (A := ℤ_[p]) (p := p) z
  rw [Algebra.algebraMap_self, RingHom.id_apply] at this
  exact this

theorem t_σM (g : Γ p) : (mσ ℤ_[p] g).M (cM p ℤ_[p] (tC p)) = zM p (chi g) * cM p ℤ_[p] (tC p) :=
  amax_to_bmaxPlus_injective (by
    rw [map_mul, amaxToPeriod_padicInt, ← Mor.B_alg]
    exact W.σ_t g)

theorem w_ex : ∃ (w : AmaxWithCoefficients p ℤ_[p]) (a : ℕ), m1M p * w = (p : AmaxWithCoefficients p ℤ_[p]) ^ a * cM p ℤ_[p] (tC p) := by
  obtain ⟨u, hu⟩ := (PadicHodge.max ℤ_[p] coef_padicInt₂).t_mu
  obtain ⟨v, hv⟩ := (ai (p := p)).mu
  obtain ⟨⟨w, _, ⟨a, rfl⟩⟩, hw⟩ := IsLocalization.surj (Submonoid.powers (p : AmaxWithCoefficients p ℤ_[p]))
    (rB p ℤ_[p] (iR p ℤ_[p] (xi p)) * rB p ℤ_[p] (iR p ℤ_[p] ((v⁻¹ : (Ainf p)ˣ) : Ainf p)) * ((u⁻¹ : (BmaxPlusWithCoefficients p ℤ_[p])ˣ) : BmaxPlusWithCoefficients p ℤ_[p]))
  refine ⟨w, a, amax_to_bmaxPlus_injective ?_⟩
  have e : rB p ℤ_[p] (iR p ℤ_[p] (mu1 p)) * rB p ℤ_[p] (iR p ℤ_[p] (xi p)) *
      rB p ℤ_[p] (iR p ℤ_[p] ((v⁻¹ : (Ainf p)ˣ) : Ainf p)) = tB p ℤ_[p] * u := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← hv, mul_assoc, Units.mul_inv, mul_one, hu]
  simp only [map_mul, map_pow, map_natCast] at hw ⊢
  change rB p ℤ_[p] (iR p ℤ_[p] (mu1 p)) * _ = _ * tB p ℤ_[p]
  rw [← hw]
  have hu1 : ((u⁻¹ : (BmaxPlusWithCoefficients p ℤ_[p])ˣ) : BmaxPlusWithCoefficients p ℤ_[p]) * u = 1 := Units.inv_mul u
  linear_combination (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ a * ((u⁻¹ : (BmaxPlusWithCoefficients p ℤ_[p])ˣ) : BmaxPlusWithCoefficients p ℤ_[p]) * e +
    (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ a * tB p ℤ_[p] * hu1
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.Z PadicHodge.G BreuilKisin Ideal Matrix

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem cz_neg_mul_chi_pow (c : ℕ) (g : Γ p) : PointClosedness.cz (-(c : ℤ)) g * chi g ^ c = 1 := by
  have : chi g ^ c = PointClosedness.cz (c : ℤ) g := by rw [PointClosedness.cz, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rw [this, ← PointClosedness.cyclotomicZPow_add, neg_add_cancel, PointClosedness.cyclotomicZPow_zero]

theorem twist_inv {c : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])}
    (hP : ∀ g ∈ H, m1M p ^ c • ((ρ g).val.map (zM p) * P.map (mσ _ g).M) = (mσ _ g).M (m1M p) ^ c • P)
    {w : AmaxWithCoefficients p ℤ_[p]} {a : ℕ} (hw : m1M p * w = (p : AmaxWithCoefficients p ℤ_[p]) ^ a * cM p ℤ_[p] (tC p)) :
    ∀ g ∈ H, (tw (-(c : ℤ)) ρ g).val.map (zM p) * (w ^ c • P).map (mσ _ g).M = w ^ c • P := by
  intro g hg
  have := PhiModuleAlgebra.M_dom (p := p)
  set σ := (mσ ℤ_[p] g).M
  have e1 : σ (m1M p) * σ w = zM p (chi g) * (m1M p * w) := by
    rw [← map_mul, hw, map_mul, map_pow, map_natCast, t_σM]; ring
  have e2 : (w ^ c • P).map σ = σ w ^ c • P.map σ := by
    ext i j; simp [map_mul, map_pow]
  have key : m1M p ^ c • ((ρ g).val.map (zM p) * (w ^ c • P).map σ) =
      m1M p ^ c • ((zM p (chi g) ^ c * w ^ c) • P) := by
    rw [e2, Matrix.mul_smul, smul_comm, hP g hg, smul_smul, smul_smul, ← mul_pow, mul_comm (σ w), e1, mul_pow,
      mul_pow]
    congr 1; ring
  have key2 : (ρ g).val.map (zM p) * (w ^ c • P).map σ = (zM p (chi g) ^ c * w ^ c) • P := by
    ext i j
    have := congrFun (congrFun key i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero c m1_ne) this
  rw [PointClosedness.tw_val, Matrix.map_smul' _ _ _ (map_mul _), Matrix.smul_mul, key2, smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply, ← mul_assoc, ← map_pow, ← map_mul, cz_neg_mul_chi_pow, map_one, one_mul]

theorem inv_col {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])}
    (h : ∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P) (m : Fin n) : (fun l => P l m) ∈ InvM H ρ :=
  fun g hg => funext fun i => by
    have := congrFun (congrFun (h g hg) i) m
    simpa [Matrix.mul_apply, mulVec, dotProduct] using this

theorem span_of {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])}
    (h : ∀ g ∈ H, (ρ g).val.map (zM p) * P.map (mσ _ g).M = P) (j : Fin n) (k : ℕ) :
    ∃ x ∈ Submodule.span (AmaxWithCoefficients p ℤ_[p]) (InvM H ρ),
      ∀ l, (p : AmaxWithCoefficients p ℤ_[p]) ^ k ∣ (Pi.single j (det P) : Fin n → _) l - x l := by
  refine ⟨fun l => (P * adjugate P) l j, ?_, fun l => ?_⟩
  · have : (fun l => (P * adjugate P) l j) = ∑ m, adjugate P m j • fun l => P l m := by
      funext l; simp [Matrix.mul_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span (inv_col h m))
  · show _ ∣ _ - (P * adjugate P) l j
    rw [mul_adjugate, Matrix.smul_apply, Pi.single_apply, one_apply]
    by_cases e : l = j <;> simp [e]

theorem crys_of {c : ℕ} {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {ρ : Γ p → GL (Fin n) ℤ_[p]}
    (hom : BreuilKisin.Hom H ρ) {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])} (h0 : det P ≠ 0)
    (hP : ∀ g ∈ H, m1M p ^ c • ((ρ g).val.map (zM p) * P.map (mσ _ g).M) = (mσ _ g).M (m1M p) ^ c • P) :
    Crys H (toQ ρ) := by
  have := PhiModuleAlgebra.M_dom (p := p)
  obtain ⟨w, a, hw⟩ := w_ex (p := p)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [mul_zero, eq_comm] at hw
    exact (PhiModuleAlgebra.mDom (p := p)).2.1 ((mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ (PhiModuleAlgebra.mDom (p := p)).2.2.1))
  have h0' : det (w ^ c • P) ≠ 0 := by
    rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hw0)) h0
  have inv := twist_inv hP hw
  have cw := PhiModuleAlgebra.span n H (tw (-(c : ℤ)) ρ) _ ho (PointClosedness.hom_tw hom _) h0' (span_of inv)
  have c1 := PhiModuleAlgebra.dTw n H (toQ (tw (-(c : ℤ)) ρ)) (fun g => W.inverseTransposeGL (toQ (tw (-(c : ℤ)) ρ) g)) (Set.Ici 0) 0
    (fun g _ => by simp [W.inverseTransposeGL]) cw
  refine (PhiModuleAlgebra.dTw n H _ (toQ ρ) _ (c : ℤ) (fun g _ => ?_) c1).1
  change (ρ g).val.map (algebraMap ℤ_[p] (Qp p)) = _
  simp only [W.inverseTransposeGL]
  change _ = _ • ((tw (-(c : ℤ)) ρ g).val.map (algebraMap ℤ_[p] (Qp p)))ᵀᵀ
  rw [transpose_transpose, PointClosedness.tw_val, Matrix.map_smul' _ _ _ (map_mul _), smul_smul, Algebra.algebraMap_self,
    RingHom.id_apply]
  have : ((epsL g ^ (c : ℤ) : (Qp p)ˣ) : Qp p) = algebraMap ℤ_[p] (Qp p) (chi g ^ c) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, cyclotomicCharacter_val_eq_algebraMap, map_pow]
  rw [this, ← map_mul, mul_comm, cz_neg_mul_chi_pow, map_one, one_smul]
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin Ideal Matrix

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev fE : AmaxWithCoefficients p ℤ_[p] →+* BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) := (mx (PhiModuleAlgebra.x0 p)).B.comp (mB p ℤ_[p])

theorem fE_zM (a : ℤ_[p]) : fE (zM p a) = aB (OE (⊥ : PadicCoeffField p)) (PhiModuleAlgebra.x0 p a) := GaloisInvariantsOfPeriods.B_a (mx (PhiModuleAlgebra.x0 p)) a
theorem fE_galois_equivariant (g : Γ p) (z) : fE ((mσ ℤ_[p] g).M z) = gB (OE (⊥ : PadicCoeffField p)) g (fE z) := by
  simp only [fE, RingHom.comp_apply]; rw [← coeffMap_galois_comm, Mor.B_alg (mσ _ g)]
theorem fE_m1M : fE (m1M p) = rB p (OE (⊥ : PadicCoeffField p)) (iR p _ (mu1 p)) := by
  show (mx (PhiModuleAlgebra.x0 p)).B (rB p ℤ_[p] (iR p ℤ_[p] (mu1 p))) = _
  rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]; rfl
theorem fE_cM_tC : fE (cM p ℤ_[p] (tC p)) = tB p (OE (⊥ : PadicCoeffField p)) := coeffMap_period_t _

theorem map_rel' {O B D : Type} [CommRing O] [CommRing B] [CommRing D] (π : B →+* D) (a : O →+* B)
    (g : B →+* B) (g' : D →+* D) (r : O →+* D) (h1 : ∀ x, π (a x) = r x) (h2 : ∀ x, π (g x) = g' (π x))
    {ρ : Matrix (Fin n) (Fin n) O} {P : Matrix (Fin n) (Fin n) B} {y z : B}
    (h : y • (ρ.map a * P.map g) = z • P) : π y • (ρ.map r * (P.map π).map g') = π z • P.map π := by
  rw [show π z • P.map π = (z • P).map π from Matrix.ext fun _ _ => (map_mul π _ _).symm, ← h,
    Matrix.map_smul' _ _ _ (map_mul π), Matrix.map_mul]
  congr 2
  · exact Matrix.ext fun _ _ => (h1 _).symm
  · exact Matrix.ext fun _ _ => (h2 _).symm

set_option maxHeartbeats 800000 in
theorem wt_of {c : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) ℤ_[p]} (hρ : IsRepL H (toQ ρ))
    {P : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p ℤ_[p])}
    (hP : ∀ g ∈ H, m1M p ^ c • ((ρ g).val.map (zM p) * P.map (mσ _ g).M) = (mσ _ g).M (m1M p) ^ c • P)
    {w : AmaxWithCoefficients p ℤ_[p]} {a : ℕ} (hw : m1M p * w = (p : AmaxWithCoefficients p ℤ_[p]) ^ a * cM p ℤ_[p] (tC p)) {d : ℕ}
    {y : BmaxPlusWithCoefficients p ℤ_[p]} (hy : mB p ℤ_[p] (det (w ^ c • P)) * y = tB p ℤ_[p] ^ d) :
    ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H (toQ ρ) γ i) ≠ 0 → i ∈ Set.Ici 0 := by
  intro δ i hi
  obtain ⟨U, hU, hUf⟩ := open_fix (⊥ : PadicCoeffField p)
  have hcont : Continuous (MulAut.conj δ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  set πB : BmaxPlusWithCoefficients p ℤ_[p] →+* BdRPlus p := (GaloisInvariantsOfPeriods.pI (GaloisInvariantsOfPeriods.sgI (⊥ : PadicCoeffField p) δ)).comp (mx (PhiModuleAlgebra.x0 p)).B with hπB
  set π : AmaxWithCoefficients p ℤ_[p] →+* BdRPlus p := (GaloisInvariantsOfPeriods.pI (GaloisInvariantsOfPeriods.sgI (⊥ : PadicCoeffField p) δ)).comp fE with hπ
  obtain ⟨μ, hμe⟩ : IsUnit (π (m1M p)) := by
    rw [hπ, RingHom.comp_apply, fE_m1M, GaloisInvariantsOfPeriods.pI, RingHom.comp_apply, io_rB_eq_rD]
    exact (PadicHodge.drs _ (integers_isCoefficientRing ⊥)).mu1.map _
  have ht : π (cM p ℤ_[p] (tC p)) = tD p := by rw [hπ, RingHom.comp_apply, fE_cM_tC, GaloisInvariantsOfPeriods.pI_tB]
  have hvu : ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * μ = 1 := Units.inv_mul μ
  have hV : IsOpen ((H ⊓ U.comap (MulAut.conj δ).toMonoidHom : Subgroup (Γ p)) : Set (Γ p)) :=
    hρ.1.inter (hU.preimage hcont)
  have hinv : ∀ g ∈ H ⊓ U.comap (MulAut.conj δ).toMonoidHom, (toQ ρ g).val.map (GaloisInvariantsOfPeriods.rI δ) *
      (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c • P.map π).map (σDp g) =
      fD p (epsL g) ^ 0 • (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c • P.map π) := by
    intro g hg
    have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (GaloisInvariantsOfPeriods.sgI (⊥ : PadicCoeffField p) δ) = GaloisInvariantsOfPeriods.sgI ⊥ δ := AlgHom.ext fun a => by
      have := hUf _ (show δ * g * δ⁻¹ ∈ U from hg.2) a a.2
      exact δ.eq_symm_apply.2 this
    have h2 : ∀ z, π ((mσ ℤ_[p] g).M z) = σDp g (π z) := fun z => by
      rw [hπ, RingHom.comp_apply, fE_galois_equivariant, GaloisInvariantsOfPeriods.pI_gB_of_comp_eq e1]; rfl
    have h1 : ∀ x, π (zM p x) = ((GaloisInvariantsOfPeriods.rI δ).comp (algebraMap ℤ_[p] (Qp p))) x := fun x => by
      rw [hπ, RingHom.comp_apply, fE_zM, GaloisInvariantsOfPeriods.pI_sgI_aB, RingHom.comp_apply, RingHom.comp_apply]
      exact congrArg _ (((OE (⊥ : PadicCoeffField p)).val.comp (PhiModuleAlgebra.x0 p)).commutes x)
    have := map_rel' π (zM p) (mσ ℤ_[p] g).M (σDp g) _ h1 h2 (hP g hg.1)
    rw [map_pow, map_pow, h2, ← hμe] at this
    have e2 : (toQ ρ g).val.map (GaloisInvariantsOfPeriods.rI δ) = (ρ g).val.map ((GaloisInvariantsOfPeriods.rI δ).comp (algebraMap ℤ_[p] (Qp p))) := by
      rw [show (toQ ρ g).val = (ρ g).val.map (algebraMap ℤ_[p] (Qp p)) from rfl, Matrix.map_map]; rfl
    have hs : σDp g ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * σDp g μ = 1 := by rw [← map_mul, hvu, map_one]
    rw [pow_zero, one_smul, e2, Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul]
    ext i j
    have := congrFun (congrFun this i) j
    simp only [Matrix.smul_apply, smul_eq_mul, map_pow] at this ⊢
    have hv' : (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * μ) ^ c = 1 := by rw [hvu, one_pow]
    have hs' : (σDp g ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * σDp g μ) ^ c = 1 := by rw [hs, one_pow]
    linear_combination (σDp g ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c * ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c) * this -
      σDp g ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c * ((ρ g).val.map ((GaloisInvariantsOfPeriods.rI δ).comp (algebraMap ℤ_[p] (Qp p))) *
        (P.map π).map (σDp g)) i j * hv' + ((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c * P.map π i j * hs'
  have e3 : (w ^ c • P).map π = ((p : BdRPlus p) ^ a * tD p) ^ c • (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c • P.map π) := by
    have hE : π w * μ = (p : BdRPlus p) ^ a * tD p := by
      rw [hμe, ← map_mul, mul_comm, hw, map_mul, map_pow, map_natCast, ht]
    rw [← hE]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
    have hv' : (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) * μ) ^ c = 1 := by rw [hvu, one_pow]
    linear_combination (-(π w ^ c * π (P i j))) * hv'
  have hQ : (((μ⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ c • P.map π) *
      ((((p : BdRPlus p) ^ a * tD p) ^ c * πB y) • (adjugate (w ^ c • P)).map π) =
      (1 * tD p ^ d) • (1 : Matrix (Fin n) (Fin n) (BdRPlus p)) := by
    rw [Matrix.mul_smul, mul_comm, ← smul_smul, ← Matrix.smul_mul, ← e3, ← Matrix.map_mul, mul_adjugate,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), smul_smul, one_mul]
    congr 1
    rw [show π (det (w ^ c • P)) = πB (mB p ℤ_[p] (det (w ^ c • P))) from rfl, ← map_mul, mul_comm, hy,
      map_pow, hπB, RingHom.comp_apply, coeffMap_period_t, GaloisInvariantsOfPeriods.pI_tB]
  obtain ⟨lam, hb, -, -⟩ := GaloisInvariantsOfPeriods.shapeD hV (toQ ρ) δ isUnit_one hQ hinv
  obtain ⟨l, hl⟩ := (GaloisInvariantsOfPeriods.wt_ne (hb.has hρ) i).1 hi
  show 0 ≤ i
  omega
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin Ideal Matrix

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w_ne {w : AmaxWithCoefficients p ℤ_[p]} {a : ℕ} (hw : m1M p * w = (p : AmaxWithCoefficients p ℤ_[p]) ^ a * cM p ℤ_[p] (tC p)) : w ≠ 0 := by
  have := PhiModuleAlgebra.M_dom (p := p)
  rintro rfl
  rw [mul_zero, eq_comm] at hw
  exact (PhiModuleAlgebra.mDom (p := p)).2.1 ((mul_eq_zero.1 hw).resolve_left (pow_ne_zero _ (PhiModuleAlgebra.mDom (p := p)).2.2.1))

end
end PerfectRingCohomology.B

namespace PerfectRingCohomology
theorem twistedInvariantsSpanning_holds (p : ℕ) [Fact p.Prime] : T.TwistedInvariantsSpanning p := fun n c H ρ b ho hom hb hs => by
  have := PhiModuleAlgebra.M_dom (p := p)
  obtain ⟨P, h0, hP⟩ := B.exists_twistedInvariant_matrix_det_ne_zero hb hs
  have cr := B.crys_of ho hom h0 hP
  obtain ⟨w, a, hw⟩ := B.w_ex (p := p)
  have h0' : Matrix.det (w ^ c • P) ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (B.w_ne hw))) h0
  have inv := B.twist_inv hP hw
  have hom' := BreuilKisin.PointClosedness.hom_tw hom (-(c : ℤ))
  obtain ⟨d, y, hy⟩ := PhiModuleAlgebra.det_dvd hom' (PhiModuleAlgebra.rep_of ho hom' inv h0') inv h0'
  exact ⟨cr, B.wt_of cr.1 hP hw hy⟩
end PerfectRingCohomology
end
section

open scoped TensorProduct
open PadicHodge Ideal

namespace PerfectRingCohomology.B
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime]
variable {Lt : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (Lt i n)] [∀ i n, Module ℤ_[p] (Lt i n)] (T : Tow p Lt) (i : ℕ)
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R]

theorem existsUnique_tensor_lim_lift (htf : ∀ y : R, (p : ℤ_[p]) • y = 0 → y = 0) (hc : IsAdicComplete (span {(p : ℤ_[p])}) R) :
    (∀ n (x : R ⊗[ℤ_[p]] T.lim i), (T.pr i n).lTensor R x = 0 → ∃ y, x = (p : ℤ_[p]) ^ n • y) ∧
    ∀ z : ∀ n, R ⊗[ℤ_[p]] Lt i n, (∀ n m (h : m ≤ n), (T.r i h).lTensor R (z n) = z m) →
      ∃! x : R ⊗[ℤ_[p]] T.lim i, ∀ n, (T.pr i n).lTensor R x = z n := by
  obtain ⟨-, -, -, -, h⟩ := PhiModuleAlgebra.proL Lt T i
  obtain ⟨h1, h2⟩ := h R htf hc
  refine ⟨fun n x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := h1 n (TensorProduct.comm ℤ_[p] R (T.lim i) x) (by rw [LinearMap.rTensor_comm, hx, map_zero])
    refine ⟨TensorProduct.comm ℤ_[p] (T.lim i) R y, ?_⟩
    rw [← map_smul, ← hy]; simp
  · obtain ⟨x, hx, hu⟩ := h2 (fun n => TensorProduct.comm ℤ_[p] R (Lt i n) (z n)) fun n m h => by
      rw [LinearMap.rTensor_comm, hz]
    refine ⟨TensorProduct.comm ℤ_[p] (T.lim i) R x, fun n => ?_, fun x' hx' => ?_⟩
    · rw [LinearMap.lTensor_comm, hx]; simp
    · have : TensorProduct.comm ℤ_[p] R (T.lim i) x' = x := hu _ fun n => by
        rw [LinearMap.rTensor_comm, hx']
      rw [← this]; simp
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct
open PadicHodge Ideal

namespace PerfectRingCohomology.B
noncomputable section
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {Lt : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (Lt i n)] [∀ i n, Module ℤ_[p] (Lt i n)] (T : Tow p Lt) (i : ℕ)
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R]

theorem lTensor_map_smul_left {N N' : Type*} [AddCommGroup N] [Module ℤ_[p] N] [AddCommGroup N'] [Module ℤ_[p] N']
    (f : N →ₗ[ℤ_[p]] N') (r : R) (x : R ⊗[ℤ_[p]] N) : f.lTensor R (r • x) = r • f.lTensor R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

theorem map_smul' {N N' : Type*} [AddCommGroup N] [Module ℤ_[p] N] [AddCommGroup N'] [Module ℤ_[p] N']
    (σ : R →ₐ[ℤ_[p]] R) (f : N →ₗ[ℤ_[p]] N') (r : R) (x : R ⊗[ℤ_[p]] N) :
    TensorProduct.map σ.toLinearMap f (r • x) = σ r • TensorProduct.map σ.toLinearMap f x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp [smul_add, hx, hy]

variable {M : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

theorem lift (htf : ∀ y : R, (p : ℤ_[p]) • y = 0 → y = 0) (hc : IsAdicComplete (span {(p : ℤ_[p])}) R)
    (mr : ∀ n m, m ≤ n → M n →ₗ[R] M m) (a : ∀ n, R ⊗[ℤ_[p]] Lt i n →ₗ[R] M n)
    (ha : ∀ n m (h : m ≤ n) z, mr n m h (a n z) = a m ((T.r i h).lTensor R z))
    (μ : R) (k : ℕ) (hk : ∀ n z, a n z = 0 → μ ^ k • z = 0) (hs : ∀ n y, ∃ z, a n z = μ ^ k • y)
    (y : ∀ n, M n) (hy : ∀ n m (h : m ≤ n), mr n m h (y n) = y m) :
    ∃ W : R ⊗[ℤ_[p]] T.lim i, ∀ n, a n ((T.pr i n).lTensor R W) = μ ^ (2 * k) • y n := by
  choose z hz using fun n => hs n (y n)
  obtain ⟨W, hW, -⟩ := (existsUnique_tensor_lim_lift T i htf hc).2 (fun n => μ ^ k • z n) fun n m h => by
    rw [lTensor_map_smul_left]
    have e : a m ((T.r i h).lTensor R (z n) - z m) = 0 := by
      rw [map_sub, ← ha, hz, hz, map_smul, hy, sub_self]
    have := hk m _ e
    rwa [smul_sub, sub_eq_zero] at this
  refine ⟨W, fun n => ?_⟩
  rw [hW, map_smul, hz, smul_smul, ← pow_add, two_mul]

theorem lim_zero (htf : ∀ y : R, (p : ℤ_[p]) • y = 0 → y = 0) (hc : IsAdicComplete (span {(p : ℤ_[p])}) R)
    (X : R ⊗[ℤ_[p]] T.lim i) (h : ∀ n, (T.pr i n).lTensor R X = 0) : X = 0 :=
  ((existsUnique_tensor_lim_lift T i htf hc).2 (fun _ => 0) fun _ _ _ => map_zero _).unique h fun _ => map_zero _

theorem lift_inv (htf : ∀ y : R, (p : ℤ_[p]) • y = 0 → y = 0) (hc : IsAdicComplete (span {(p : ℤ_[p])}) R)
    (a : ∀ n, R ⊗[ℤ_[p]] Lt i n →ₗ[R] M n) (μ : R) (k : ℕ) (hk : ∀ n z, a n z = 0 → μ ^ k • z = 0)
    (σ : R →ₐ[ℤ_[p]] R) (act : ∀ n, Lt i n →ₗ[ℤ_[p]] Lt i n) (actM : ∀ n, M n →+ M n)
    (hact : ∀ n z, actM n (a n z) = a n (TensorProduct.map σ.toLinearMap (act n) z))
    (hmact : ∀ n (r : R) x, actM n (r • x) = σ r • actM n x)
    (actL : T.lim i →ₗ[ℤ_[p]] T.lim i) (hpr : ∀ n x, T.pr i n (actL x) = act n (T.pr i n x))
    (y : ∀ n, M n) (hy : ∀ n, actM n (y n) = y n) (W : R ⊗[ℤ_[p]] T.lim i)
    (hW : ∀ n, a n ((T.pr i n).lTensor R W) = μ ^ (2 * k) • y n) :
    μ ^ (3 * k) • TensorProduct.map σ.toLinearMap actL W = (μ ^ k * σ μ ^ (2 * k)) • W := by
  rw [← sub_eq_zero]
  refine lim_zero T i htf hc _ fun n => ?_
  have e1 : ∀ W' : R ⊗[ℤ_[p]] T.lim i, (T.pr i n).lTensor R (TensorProduct.map σ.toLinearMap actL W') =
      TensorProduct.map σ.toLinearMap (act n) ((T.pr i n).lTensor R W') := fun W' => by
    induction W' using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => simp [hpr]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : a n (μ ^ (2 * k) • TensorProduct.map σ.toLinearMap (act n) ((T.pr i n).lTensor R W) -
      σ μ ^ (2 * k) • (T.pr i n).lTensor R W) = 0 := by
    rw [map_sub, map_smul, map_smul, ← hact, hW, hmact, hy, map_pow, smul_smul, smul_smul, mul_comm, sub_self]
  have := hk n _ e2
  rw [map_sub, lTensor_map_smul_left, lTensor_map_smul_left, e1, show 3 * k = k + 2 * k by ring, pow_add, mul_smul, mul_smul]
  simpa [smul_sub] using this

theorem lift_span (a : ∀ n, R ⊗[ℤ_[p]] Lt i n →ₗ[R] M n) (μ : R) (k : ℕ) (hk : ∀ n z, a n z = 0 → μ ^ k • z = 0)
    {J : Type} (e : J → R) (y : J → ∀ n, M n) (W : J → R ⊗[ℤ_[p]] T.lim i)
    (hW : ∀ j n, a n ((T.pr i n).lTensor R (W j)) = μ ^ (2 * k) • y j n) (b : R) (x : T.lim i) (n : ℕ)
    (F : Finset J) (h : b • a n (1 ⊗ₜ T.pr i n x) = ∑ j ∈ F, e j • y j n) :
    (T.pr i n).lTensor R ((μ ^ (3 * k) * b) • (1 ⊗ₜ x) - ∑ j ∈ F, (μ ^ k * e j) • W j) = 0 := by
  have e2 : a n ((μ ^ (2 * k) * b) • (1 ⊗ₜ T.pr i n x) - ∑ j ∈ F, e j • (T.pr i n).lTensor R (W j)) = 0 := by
    rw [map_sub, map_smul, map_sum, mul_smul, h, Finset.smul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hW, smul_comm]
  have := hk n _ e2
  rw [map_sub, map_sum, lTensor_map_smul_left, LinearMap.lTensor_tmul]
  simp only [lTensor_map_smul_left]
  convert this using 1
  rw [smul_sub, Finset.smul_sum, smul_smul, show 3 * k = k + 2 * k by ring, pow_add, mul_assoc]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace PerfectRingCohomology.B
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev padicIntToAmax : ℤ_[p] →+* AmaxRing p := (algebraMap (Ainf p) (AmaxRing p)).comp (algebraMap ℤ_[p] (Ainf p))
variable (p) in
def eM : AmaxRing p ≃+* AmaxWithCoefficients p ℤ_[p] := (maxPeriodRingEquiv_holds p).choose
theorem eM_alg (a : Ainf p) : eM p (algebraMap (Ainf p) _ a) = algebraMap (AinfWithCoefficients p ℤ_[p]) _ (iR p ℤ_[p] a) :=
  (maxPeriodRingEquiv_holds p).choose_spec.1 a
theorem eM_σ (g : Γ p) (x : AmaxRing p) : eM p (σM g x) = (mσ ℤ_[p] g).M (eM p x) := (maxPeriodRingEquiv_holds p).choose_spec.2 g x
theorem eM_z (z : ℤ_[p]) : eM p (padicIntToAmax p z) = zM p z := by
  rw [RingHom.comp_apply, eM_alg, ← aR_alg, Algebra.algebraMap_self, RingHom.id_apply]; rfl
theorem eM_mu : eM p (algebraMap (Ainf p) _ (mu1 p)) = m1M p := eM_alg _
theorem σM_z (g : Γ p) (z : ℤ_[p]) : σM g (padicIntToAmax p z) = padicIntToAmax p z :=
  (eM p).injective (by rw [eM_σ, eM_z, zM, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff]; rfl)
theorem Mo_isDomain : IsDomain (AmaxRing p) := by
  have := PhiModuleAlgebra.M_dom (p := p)
  exact (eM p).toMulEquiv.isDomain
theorem mu_ne : algebraMap (Ainf p) (AmaxRing p) (mu1 p) ≠ 0 := fun h => m1_ne (p := p) (by rw [← eM_mu, h, map_zero])
section
theorem Mo_torsionFree : letI := (padicIntToAmax p).toAlgebra; ∀ y : AmaxRing p, (p : ℤ_[p]) • y = 0 → y = 0 := by
  letI := (padicIntToAmax p).toAlgebra
  intro y h
  refine (eM p).injective ?_
  rw [map_zero]
  refine PadicHodge.amax_eq_zero_of_p_mul_eq_zero₃ (A := ℤ_[p]) _ ?_
  rw [Algebra.smul_def] at h
  have := congrArg (eM p) h
  rwa [map_mul, map_zero, RingHom.algebraMap_toAlgebra, eM_z, map_natCast] at this
theorem Mo_adicComplete : letI := (padicIntToAmax p).toAlgebra; IsAdicComplete (span {(p : ℤ_[p])}) (AmaxRing p) := by
  letI := (padicIntToAmax p).toAlgebra
  rw [← IsAdicComplete.map_algebraMap_iff (S := AmaxRing p), Ideal.map_span, Set.image_singleton, map_natCast,
    ← IsAdicComplete.congr_ringEquiv _ (eM p), Ideal.map_span, Set.image_singleton, map_natCast]
  exact PadicHodge.isAdicComplete_MA_span_p
end
def σZ (g : Γ p) : letI := (padicIntToAmax p).toAlgebra; AmaxRing p →ₐ[ℤ_[p]] AmaxRing p :=
  letI := (padicIntToAmax p).toAlgebra; { σM g with commutes' := σM_z g }
theorem σZ_apply (g : Γ p) (x : AmaxRing p) : σZ g x = σM g x := rfl

variable {L : Type u} [AddCommGroup L] [Module ℤ_[p] L] {R : Type} [CommRing R] [Algebra ℤ_[p] R] {r : ℕ}
def TensorCoordinateMap (κ : L →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) : R ⊗[ℤ_[p]] L →ₗ[ℤ_[p]] (Fin r → R) :=
  TensorProduct.lift (LinearMap.mk₂ ℤ_[p] (fun (s : R) x => s • fun l => algebraMap ℤ_[p] R (κ x l))
    (fun a b x => add_smul _ _ _) (fun c s x => by rw [smul_assoc])
    (fun s x y => by rw [← smul_add]; congr 1; funext l; simp)
    (fun c s x => by
      rw [smul_comm]; congr 1; funext l; simp [Algebra.smul_def]))
theorem Pj_tmul_eq_smul (κ : L →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (s : R) (x : L) :
    TensorCoordinateMap κ (s ⊗ₜ x) = s • fun l => algebraMap ℤ_[p] R (κ x l) := rfl
theorem tensorCoordinates_smul (κ : L →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (s : R) (X : R ⊗[ℤ_[p]] L) : TensorCoordinateMap κ (s • X) = s • TensorCoordinateMap κ X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.smul_tmul', Pj_tmul_eq_smul, Pj_tmul_eq_smul, smul_smul, smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
theorem tensorCoordinates_map (κ : L →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (σ : R →ₐ[ℤ_[p]] R) (f : L →ₗ[ℤ_[p]] L)
    (ρ : Matrix (Fin r) (Fin r) ℤ_[p]) (hf : ∀ x, κ (f x) = ρ *ᵥ κ x) (X : R ⊗[ℤ_[p]] L) :
    TensorCoordinateMap κ (TensorProduct.map σ.toLinearMap f X) = ρ.map (algebraMap ℤ_[p] R) *ᵥ fun l => σ (TensorCoordinateMap κ X l) := by
  induction X using TensorProduct.induction_on with
  | zero => funext l; simp [Matrix.mulVec, dotProduct]
  | tmul a b =>
    rw [TensorProduct.map_tmul, Pj_tmul_eq_smul, Pj_tmul_eq_smul, hf]
    funext l
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← Matrix.mulVec_add]
    congr 1; funext l; simp
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace PerfectRingCohomology.B
noncomputable section
universe u
variable {p : ℕ} [Fact p.Prime]
variable {Lt : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (Lt i n)] [∀ i n, Module ℤ_[p] (Lt i n)] (T : Tow p Lt) (i : ℕ)

def actLim (act : ∀ n, Lt i n →ₗ[ℤ_[p]] Lt i n)
    (hr : ∀ n m (h : m ≤ n) x, T.r i h (act n x) = act m (T.r i h x)) : T.lim i →ₗ[ℤ_[p]] T.lim i where
  toFun x := ⟨fun n => act n (x.1 n), fun n m h => by rw [hr, x.2 n m h]⟩
  map_add' x y := Subtype.ext (funext fun n => map_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun n => map_smul _ _ _)
theorem proj_actLim (act : ∀ n, Lt i n →ₗ[ℤ_[p]] Lt i n) (hr) (n : ℕ) (x : T.lim i) :
    T.pr i n (actLim T i act hr x) = act n (T.pr i n x) := rfl

variable [Module.Finite ℤ_[p] (T.lim i)]
abbrev LimitModTorsion : Type u := T.lim i ⧸ Submodule.torsion ℤ_[p] (T.lim i)
abbrev rk : ℕ := Module.finrank ℤ_[p] (LimitModTorsion T i)
def bs : Module.Basis (Fin (rk T i)) ℤ_[p] (LimitModTorsion T i) := Module.finBasis ℤ_[p] (LimitModTorsion T i)
def κ : T.lim i →ₗ[ℤ_[p]] (Fin (rk T i) → ℤ_[p]) :=
  (bs T i).equivFun.toLinearMap ∘ₗ (Submodule.torsion ℤ_[p] (T.lim i)).mkQ
theorem κ_surj : Function.Surjective (κ T i) :=
  (bs T i).equivFun.surjective.comp (Submodule.mkQ_surjective _)
theorem κ_ker (x : T.lim i) (h : κ T i x = 0) : ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0 := by
  have h1 : (Submodule.torsion ℤ_[p] (T.lim i)).mkQ x = 0 :=
    (bs T i).equivFun.injective (by rw [map_zero]; exact h)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff] at h1
  obtain ⟨⟨a, ha⟩, hx⟩ := h1
  have a0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  refine ⟨a.valuation, ?_⟩
  have e := PadicInt.unitCoeff_spec a0
  have : (((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ) * a : ℤ_[p]) • x = 0 := by
    rw [mul_smul]; change a • x = 0 at hx; rw [hx, smul_zero]
  have e2 : (((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ) * a : ℤ_[p]) = (p : ℤ_[p]) ^ a.valuation :=
    (congrArg (fun z => (((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * z) e).trans
      (by rw [← mul_assoc, Units.inv_mul, one_mul])
  rwa [e2] at this
def limitModTorsionMap (f : T.lim i →ₗ[ℤ_[p]] T.lim i) : LimitModTorsion T i →ₗ[ℤ_[p]] LimitModTorsion T i :=
  (Submodule.torsion ℤ_[p] (T.lim i)).mapQ _ f fun x hx => by
    rw [Submodule.mem_comap, Submodule.mem_torsion_iff]
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
    exact ⟨a, by change a.1 • f x = 0; rw [← map_smul, show a.1 • x = 0 from ha, map_zero]⟩
def ρm (f : T.lim i →ₗ[ℤ_[p]] T.lim i) : Matrix (Fin (rk T i)) (Fin (rk T i)) ℤ_[p] :=
  LinearMap.toMatrix (bs T i) (bs T i) (limitModTorsionMap T i f)
theorem κ_act (f : T.lim i →ₗ[ℤ_[p]] T.lim i) (x : T.lim i) : κ T i (f x) = ρm T i f *ᵥ κ T i x := by
  simp only [κ, ρm, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply,
    LinearMap.toMatrix_mulVec_repr]
  rfl
theorem ρm_comp (f g : T.lim i →ₗ[ℤ_[p]] T.lim i) : ρm T i (f ∘ₗ g) = ρm T i f * ρm T i g := by
  rw [ρm, ρm, ρm, ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  rfl
theorem ρm_id : ρm T i LinearMap.id = 1 := by
  rw [ρm, ← LinearMap.toMatrix_id (bs T i)]
  congr 1
  ext x
  rfl
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal

namespace PerfectRingCohomology.B
noncomputable section
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {Lt : ℕ → ℕ → Type u} [∀ i n, AddCommGroup (Lt i n)] [∀ i n, Module ℤ_[p] (Lt i n)] (T : Tow p Lt) (i : ℕ)
variable [Module.Finite ℤ_[p] (T.lim i)]
variable {M : ℕ → Type v} [∀ n, AddCommGroup (M n)] [∀ n, Module (AmaxRing p) (M n)]

set_option maxHeartbeats 800000 in
theorem span_abs (mr : ∀ n m, m ≤ n → M n →ₗ[AmaxRing p] M m)
    (a : ∀ n, letI := (padicIntToAmax p).toAlgebra; AmaxRing p ⊗[ℤ_[p]] Lt i n →ₗ[AmaxRing p] M n)
    (ha : ∀ n m (h : m ≤ n) z, letI := (padicIntToAmax p).toAlgebra; mr n m h (a n z) = a m ((T.r i h).lTensor (AmaxRing p) z))
    (k : ℕ) (hk : ∀ n z, a n z = 0 → algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ k • z = 0)
    (hs : ∀ n y, ∃ z, a n z = algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ k • y)
    {G : Type} (ι' : G → Γ p) (act : G → ∀ n, Lt i n →ₗ[ℤ_[p]] Lt i n)
    (hr : ∀ g n m (h : m ≤ n) x, T.r i h (act g n x) = act g m (T.r i h x))
    (actM : G → ∀ n, M n →+ M n)
    (hact : ∀ g n z, letI := (padicIntToAmax p).toAlgebra;
      actM g n (a n z) = a n (TensorProduct.map (σZ (ι' g)).toLinearMap (act g n) z))
    (hmact : ∀ g n (r : AmaxRing p) x, actM g n (r • x) = σM (ι' g) r • actM g n x)
    (b : AmaxRing p) (hC : ∀ x : ∀ n, M n, (∀ n m (h : m ≤ n), mr n m h (x n) = x m) →
      ∃ (J : Type) (e : J → AmaxRing p) (y : J → ∀ n, M n),
        (∀ j n m (h : m ≤ n), mr n m h (y j n) = y j m) ∧ (∀ j n g, actM g n (y j n) = y j n) ∧
        ∀ n, ∃ F : Finset J, b • x n = ∑ j ∈ F, e j • y j n)
    (j : Fin (rk T i)) (k' : ℕ) :
    ∃ x ∈ Submodule.span (AmaxWithCoefficients p ℤ_[p]) {d : Fin (rk T i) → AmaxWithCoefficients p ℤ_[p] | ∀ g, m1M p ^ (2 * k) •
        ((ρm T i (actLim T i (act g) (hr g))).map (zM p) *ᵥ fun l => (mσ ℤ_[p] (ι' g)).M (d l)) =
        (mσ ℤ_[p] (ι' g)).M (m1M p) ^ (2 * k) • d},
      ∀ l, (p : AmaxWithCoefficients p ℤ_[p]) ^ k' ∣ (Pi.single j (eM p (algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ (3 * k) * b)) :
        Fin (rk T i) → _) l - x l := by
  letI := (padicIntToAmax p).toAlgebra
  have := PhiModuleAlgebra.M_dom (p := p)
  set μ := algebraMap (Ainf p) (AmaxRing p) (mu1 p) with hμ
  obtain ⟨x, hx⟩ := κ_surj T i (Pi.single j 1)
  obtain ⟨J, e, y, hyc, hyi, hF⟩ := hC (fun n => a n (1 ⊗ₜ T.pr i n x)) fun n m h => by
    rw [ha, LinearMap.lTensor_tmul]; congr 2; exact x.2 n m h
  choose W hW using fun jj => lift T i Mo_torsionFree Mo_adicComplete mr a ha μ k hk hs (y jj) (hyc jj)
  set d : J → Fin (rk T i) → AmaxWithCoefficients p ℤ_[p] := fun jj l => eM p (TensorCoordinateMap (κ T i) (W jj) l) with hd
  have hdm : ∀ jj, d jj ∈ {d : Fin (rk T i) → AmaxWithCoefficients p ℤ_[p] | ∀ g, m1M p ^ (2 * k) •
      ((ρm T i (actLim T i (act g) (hr g))).map (zM p) *ᵥ fun l => (mσ ℤ_[p] (ι' g)).M (d l)) =
      (mσ ℤ_[p] (ι' g)).M (m1M p) ^ (2 * k) • d} := fun jj g => by
    have h1 := lift_inv T i Mo_torsionFree Mo_adicComplete a μ k hk (σZ (ι' g)) (act g) (actM g) (hact g) (hmact g)
      (actLim T i (act g) (hr g)) (proj_actLim T i (act g) (hr g)) (y jj) (fun n => hyi jj n g) (W jj) (hW jj)
    have h2 := congrArg (TensorCoordinateMap (R := AmaxRing p) (κ T i)) h1
    rw [tensorCoordinates_smul, tensorCoordinates_smul, tensorCoordinates_map (κ T i) _ _ _ (κ_act T i _)] at h2
    funext l
    have h3 := congrArg (fun v => eM p (v l)) h2
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Matrix.mulVec, dotProduct, map_sum,
      Matrix.map_apply, σZ_apply, eM_σ, ← hμ, eM_mu] at h3
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, hd]
    refine mul_left_cancel₀ (pow_ne_zero k (m1_ne (p := p))) ?_
    have e5 : ∀ z, eM p (padicIntToAmax p z) = zM p z := eM_z
    have hm : eM p μ = m1M p := by rw [hμ]; exact eM_mu
    simp only [RingHom.algebraMap_toAlgebra, e5, hm] at h3
    rw [show 3 * k = k + 2 * k by ring, pow_add] at h3
    linear_combination h3
  obtain ⟨F, hFn⟩ := hF k'
  have h0 := lift_span T i a μ k hk e y W hW b x k' F hFn
  obtain ⟨Y, hY⟩ := (existsUnique_tensor_lim_lift T i Mo_torsionFree Mo_adicComplete).1 k' _ h0
  refine ⟨∑ jj ∈ F, eM p (μ ^ k * e jj) • d jj,
    Submodule.sum_mem _ fun jj _ => Submodule.smul_mem _ _ (Submodule.subset_span (hdm jj)), fun l => ?_⟩
  have h4 := congrArg (fun X => eM p (TensorCoordinateMap (R := AmaxRing p) (κ T i) X l)) hY
  simp only [map_sub, map_sum, tensorCoordinates_smul, Pj_tmul_eq_smul, hx, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, map_mul, map_pow] at h4
  refine ⟨eM p (TensorCoordinateMap (R := AmaxRing p) (κ T i) Y l), ?_⟩
  have e6 : eM p (TensorCoordinateMap (R := AmaxRing p) (κ T i) ((p : ℤ_[p]) ^ k' • Y) l) =
      (p : AmaxWithCoefficients p ℤ_[p]) ^ k' * eM p (TensorCoordinateMap (R := AmaxRing p) (κ T i) Y l) := by
    rw [map_smul, Pi.smul_apply, Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, eM_z, map_pow,
      map_natCast]
  rw [e6] at h4
  rw [← h4]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, hd, map_one, one_mul]
  by_cases hl : l = j
  · subst hl
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one, map_one, mul_one]
  · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, map_zero, map_zero, mul_zero]
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open CategoryTheory PadicHodge Ideal AlgebraicGeometry

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}} {f : X ⟶ UnitarySimilitudeShimura.Sp R₀}

def zmodCohomologyAction (P : T.Prim ι f) (i : ℕ) (g : Fix ι) (n : ℕ) : ZModPowCohomology ι f i n →ₗ[ℤ_[p]] ZModPowCohomology ι f i n where
  toFun := ZModPowCohomology.act ι f g i n
  map_add' := map_add _
  map_smul' := P.act_smul g i n
theorem zmodCohomologyAction_reduction (P : T.Prim ι f) (i : ℕ) (g : Fix ι) (n m : ℕ) (h : m ≤ n) (x : ZModPowCohomology ι f i n) :
    P.T.r i h (zmodCohomologyAction P i g n x) = zmodCohomologyAction P i g m (P.T.r i h x) := by
  rw [P.hr]; exact P.act_r g i h x
abbrev limitCohomologyAction (P : T.Prim ι f) (i : ℕ) (g : Fix ι) : P.T.lim i →ₗ[ℤ_[p]] P.T.lim i :=
  actLim P.T i (zmodCohomologyAction P i g) (zmodCohomologyAction_reduction P i g)
theorem limitCohomologyAction_mul (P : T.Prim ι f) (i : ℕ) (g h : Fix ι) : limitCohomologyAction P i (g * h) = limitCohomologyAction P i g ∘ₗ limitCohomologyAction P i h :=
  LinearMap.ext fun x => Subtype.ext (funext fun n => P.act_mul g h i n (x.1 n))
theorem limitCohomologyAction_one (P : T.Prim ι f) (i : ℕ) : limitCohomologyAction P i 1 = LinearMap.id :=
  LinearMap.ext fun x => Subtype.ext (funext fun n => P.act_one i n (x.1 n))
theorem lim_eq (P : T.Prim ι f) (i : ℕ) : P.T.lim i = LL ι f i := by
  ext x
  change (∀ n m (h : m ≤ n), P.T.r i h (x n) = x m) ↔ ∀ n m (h : m ≤ n), ZModPowCohomology.r ι f i h (x n) = x m
  simp only [P.hr]

section
variable (P : T.Prim ι f) (i : ℕ) [Module.Finite ℤ_[p] (P.T.lim i)]
open Classical in
def ρL (g : Γ p) : GL (Fin (rk P.T i)) ℤ_[p] :=
  if hg : g ∈ Fix ι then
    ⟨ρm P.T i (limitCohomologyAction P i ⟨g, hg⟩), ρm P.T i (limitCohomologyAction P i ⟨g, hg⟩⁻¹),
      by rw [← ρm_comp, ← limitCohomologyAction_mul, mul_inv_cancel, limitCohomologyAction_one, ρm_id],
      by rw [← ρm_comp, ← limitCohomologyAction_mul, inv_mul_cancel, limitCohomologyAction_one, ρm_id]⟩
  else 1
theorem ρL_val (g : Fix ι) : (ρL P i g.1).val = ρm P.T i (limitCohomologyAction P i g) := by
  classical
  rw [ρL, dif_pos g.2]
theorem ρL_hom : BreuilKisin.Hom (Fix ι) (ρL P i) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, ρL_val P i ⟨a * b, mul_mem ha hb⟩, ρL_val P i ⟨a, ha⟩, ρL_val P i ⟨b, hb⟩, ← ρm_comp,
    ← limitCohomologyAction_mul]
  rfl)
end
end
end PerfectRingCohomology.B
end
section

open scoped TensorProduct Matrix
open CategoryTheory PadicHodge Ideal AlgebraicGeometry

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tens_ext {R : Type} [CommRing R] [Algebra ℤ_[p] R] {L N : Type*} [AddCommGroup L] [Module ℤ_[p] L]
    [AddCommGroup N] [Module R N] (φ : R → R) (F G : R ⊗[ℤ_[p]] L →+ N)
    (hF : ∀ (m : R) x, F (m ⊗ₜ x) = φ m • F (1 ⊗ₜ x)) (hG : ∀ (m : R) x, G (m ⊗ₜ x) = φ m • G (1 ⊗ₜ x))
    (h : ∀ x, F (1 ⊗ₜ x) = G (1 ⊗ₜ x)) (z : R ⊗[ℤ_[p]] L) : F z = G z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m x => rw [hF, hG, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem tmul_eq {R : Type} [CommRing R] [Algebra ℤ_[p] R] (m : R) {L : Type*} [AddCommGroup L]
    [Module ℤ_[p] L] (x : L) : (m ⊗ₜ[ℤ_[p]] x : R ⊗[ℤ_[p]] L) = m • (1 ⊗ₜ x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
end
end PerfectRingCohomology.B

namespace PerfectRingCohomology
open B in
theorem crystallineCohomologyLimit_holds (p : ℕ) [Fact p.Prime] : T.CrystallineCohomologyLimit p := by
  intro R₀ _ ι X f i hB P hC
  letI := (padicIntToAmax p).toAlgebra
  haveI : Module.Finite ℤ_[p] (P.T.lim i) := (PhiModuleAlgebra.proL _ P.T i).1
  obtain ⟨k, hk⟩ := P.iso i
  choose a ha1 ha2 using hk
  obtain ⟨b, hb, hCb⟩ := hC i
  have ha : ∀ n m (h : m ≤ n) z, AmaxModPowCohomology.r ι f i h (a n z) = a m ((P.T.r i h).lTensor (AmaxRing p) z) := fun n m h z =>
    tens_ext id ((AmaxModPowCohomology.r ι f i h).toAddMonoidHom.comp (a n).toAddMonoidHom)
      ((a m).toAddMonoidHom.comp ((P.T.r i h).lTensor (AmaxRing p)).toAddMonoidHom)
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, id]
        rw [tmul_eq, map_smul, map_smul])
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, id]
        rw [tmul_eq, lTensor_map_smul_left, map_smul])
      (fun x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.lTensor_tmul]
        rw [ha1, ha1, P.u_r, P.hr]) z
  have hact : ∀ (g : Fix ι) n z, AmaxModPowCohomology.act ι f g i n (a n z) =
      a n (TensorProduct.map (σZ g.1).toLinearMap (zmodCohomologyAction P i g n) z) := fun g n z =>
    tens_ext (σM g.1) ((AmaxModPowCohomology.act ι f g i n).comp (a n).toAddMonoidHom)
      ((a n).toAddMonoidHom.comp (TensorProduct.map (σZ g.1).toLinearMap (zmodCohomologyAction P i g n)).toAddMonoidHom)
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
        rw [tmul_eq, map_smul, P.actSmulSemilinear])
      (fun m' x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, σZ_apply, map_one]
        rw [tmul_eq, map_smul])
      (fun x => by
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, map_one]
        rw [ha1, ha1, P.u_act]; rfl) z
  have hsp := fun j k' => span_abs P.T i (fun n m h => AmaxModPowCohomology.r ι f i h) a ha k (fun n => (ha2 n).1)
    (fun n => (ha2 n).2) Subtype.val (zmodCohomologyAction P i) (zmodCohomologyAction_reduction P i) (fun g n => AmaxModPowCohomology.act ι f g i n) hact
    (fun g n r x => P.actSmulSemilinear g i n r x) b hCb j k'
  have hb' : eM p (algebraMap (Ainf p) (AmaxRing p) (mu1 p) ^ (3 * k) * b) ≠ 0 := by
    have := Mo_isDomain (p := p)
    rw [Ne, map_eq_zero_iff _ (eM p).injective]
    exact mul_ne_zero (pow_ne_zero _ mu_ne) hb
  refine ⟨rk P.T i, κ P.T i ∘ₗ (LinearEquiv.ofEq _ _ (lim_eq P i)).symm.toLinearMap, ρL P i,
    (κ_surj P.T i).comp (LinearEquiv.ofEq _ _ (lim_eq P i)).symm.surjective, fun x hx => ?_, ρL_hom P i,
    fun g x h => ?_, PerfectRingCohomology.twistedInvariantsSpanning_holds p _ (2 * k) (Fix ι) (ρL P i) _ hB.op (ρL_hom P i) hb' fun j k' => ?_⟩
  · obtain ⟨m, hm⟩ := κ_ker P.T i _ hx
    refine ⟨m, ?_⟩
    have := congrArg (LinearEquiv.ofEq _ _ (lim_eq P i)) hm
    rw [map_smul, map_zero, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this
  · rw [ρL_val P i g, LinearMap.comp_apply, LinearMap.comp_apply, ← κ_act]
    rfl
  · obtain ⟨x, hx, hd⟩ := hsp j k'
    refine ⟨x, Submodule.span_mono (fun d hd' g hg => ?_) hx, hd⟩
    have := hd' ⟨g, hg⟩
    rwa [← ρL_val P i ⟨g, hg⟩] at this
end PerfectRingCohomology
end
section

open scoped Matrix
open PadicHodge

namespace PerfectRingCohomology.B
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem den (c : ℚ_[p]) : ∃ (a : ℕ) (c' : ℤ_[p]), (c' : ℚ_[p]) = (p : ℚ_[p]) ^ a * c := by
  obtain ⟨⟨n, d, hd⟩, e⟩ := IsLocalization.surj (nonZeroDivisors ℤ_[p]) c
  have d0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, d = u * (p : ℤ_[p]) ^ d.valuation := ⟨_, PadicInt.unitCoeff_spec d0⟩
  refine ⟨d.valuation, n * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
  change c * (d : ℚ_[p]) = (n : ℚ_[p]) at e
  have hu' : (d : ℚ_[p]) = (u : ℤ_[p]) * (p : ℚ_[p]) ^ d.valuation := by
    rw [← PadicInt.coe_natCast, ← PadicInt.coe_pow, ← PadicInt.coe_mul]; exact congrArg _ hu
  have hinv : ((u : ℤ_[p]) : ℚ_[p]) * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
    rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
  rw [PadicInt.coe_mul]
  linear_combination (-(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) * e + (c * (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) * hu' +
    (c * (p : ℚ_[p]) ^ d.valuation) * hinv

theorem ex_Phi {N : Type*} [AddCommGroup N] [Module ℤ_[p] N] {s r : ℕ} (K : N →ₗ[ℤ_[p]] (Fin s → ℤ_[p]))
    (Q : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (Fin r → ℚ_[p])) (h : ∀ x, K x = 0 → Q x = 0) :
    ∃ Φ : (Fin s → ℚ_[p]) →ₗ[ℚ_[p]] (Fin r → ℚ_[p]), ∀ x, Φ (fun l => (K x l : ℚ_[p])) = Q x := by
  set v : N → (Fin s → ℚ_[p]) × (Fin r → ℚ_[p]) := fun x => (fun l => (K x l : ℚ_[p]), Q x) with hv
  have v_add : ∀ x y, v (x + y) = v x + v y := fun x y => by
    simp only [hv, map_add, Prod.mk_add_mk]
    exact Prod.ext (funext fun l => by simp) rfl
  have v_smul : ∀ (c : ℤ_[p]) x, v (c • x) = (c : ℚ_[p]) • v x := fun c x => by
    simp only [hv, map_smul, map_smulₛₗ, Prod.smul_mk]
    exact Prod.ext (funext fun l => by simp) rfl
  set g := Submodule.span ℚ_[p] (Set.range v)
  have inv : ∀ w ∈ g, ∃ (N0 : ℕ) (y : N), (p : ℚ_[p]) ^ N0 • w = v y := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨y, rfl⟩ := hw; exact ⟨0, y, by rw [pow_zero, one_smul]⟩
    | zero => exact ⟨0, 0, by rw [smul_zero]; exact Prod.ext (funext fun l => by simp [hv]) (by simp [hv])⟩
    | add w1 w2 _ _ h1 h2 =>
      obtain ⟨N1, y1, e1⟩ := h1
      obtain ⟨N2, y2, e2⟩ := h2
      refine ⟨N1 + N2, (p : ℤ_[p]) ^ N2 • y1 + (p : ℤ_[p]) ^ N1 • y2, ?_⟩
      rw [v_add, v_smul, v_smul, ← e1, ← e2, smul_add, smul_smul, smul_smul, pow_add]
      simp only [PadicInt.coe_pow, PadicInt.coe_natCast]
      rw [mul_comm ((p : ℚ_[p]) ^ N1)]
    | smul c w _ hw =>
      obtain ⟨N0, y, e⟩ := hw
      obtain ⟨a, c', hc⟩ := den c
      refine ⟨N0 + a, c' • y, ?_⟩
      rw [v_smul, ← e, hc, smul_smul, smul_smul, pow_add]
      congr 1; ring
  have hg : ∀ (x : (Fin s → ℚ_[p]) × (Fin r → ℚ_[p])) (_ : x ∈ g) (_ : x.1 = 0), x.2 = 0 := fun w hw h0 => by
    obtain ⟨N0, y, e⟩ := inv w hw
    have h1 : K y = 0 := funext fun l => by
      have := congrFun (congrArg Prod.fst e) l
      rw [Prod.smul_fst, h0] at this
      simp only [smul_zero, Pi.zero_apply, hv] at this
      exact PadicInt.coe_eq_zero.1 this.symm
    have h2 := congrArg Prod.snd e
    rw [Prod.smul_snd] at h2
    rw [show (v y).2 = Q y from rfl, h (y) h1] at h2
    exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend g.toLinearPMap.toFun
  refine ⟨Φ, fun x => ?_⟩
  have hm : (fun l => (K x l : ℚ_[p])) ∈ g.map (LinearMap.fst ℚ_[p] _ _) :=
    ⟨v x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
  have e1 := congrArg (fun F => F ⟨_, hm⟩) hΦ
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e1
  rw [e1]
  have m1 := Submodule.mem_graph_toLinearPMap hg ⟨_, hm⟩
  have m2 : v x ∈ g := Submodule.subset_span ⟨x, rfl⟩
  have := hg _ (g.sub_mem m1 m2) (by simp [hv])
  rw [Prod.snd_sub, sub_eq_zero] at this
  exact this
end
end PerfectRingCohomology.B
end
section

open scoped Matrix
open CategoryTheory PadicHodge AlgebraicGeometry

namespace PerfectRingCohomology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem B.algebraMap_padicInt_eq_coe (z : ℤ_[p]) : algebraMap ℤ_[p] (Qp p) z = algebraMap ℚ_[p] (Qp p) (z : ℚ_[p]) :=
  IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) z

set_option maxHeartbeats 800000 in
theorem asm1 : T.CrystallineOfEmbeddingInEtaleCohomology.{u} p := by
  intro R₀ _ ι X f i hB hP hC V _ _ r b W τ N _ _ q ν α hτ hq hν hαr hαa hαt
  obtain ⟨P⟩ := hP
  obtain ⟨s, κ, ρ, -, hker, -, heqv, hcw⟩ := crystallineCohomologyLimit_holds p ι f i hB P hC
  let αL : N →ₗ[ℤ_[p]] LL ι f i :=
    { toFun := fun x => ⟨fun n => α n x, fun n m h => hαr n m h x⟩
      map_add' := fun x y => Subtype.ext (funext fun n => map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (funext fun n => map_smul _ _ _) }
  let K := κ ∘ₗ αL
  have hK0 : ∀ x, K x = 0 → q x = 0 := fun x hx => by
    obtain ⟨k, hk⟩ := hker _ hx
    exact hαt x k fun n => congrFun (congrArg Subtype.val hk) n
  let Q : N →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] (Fin r → ℚ_[p]) := b.equivFun.toLinearMap.comp q
  obtain ⟨Φ, hΦ⟩ := B.ex_Phi K Q fun x hx => by simp [Q, hK0 x hx]
  set M := LinearMap.toMatrix' Φ
  have hM : ∀ v, M *ᵥ v = Φ v := fun v => by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  set gen : N → Fin s → Qp p := fun x l => algebraMap ℤ_[p] (Qp p) (K x l) with hgen_def
  set A := Submodule.span (Qp p) (Set.range gen)
  set M' := M.map (algebraMap ℚ_[p] (Qp p))
  have mapv : ∀ {m k : ℕ} (L : Matrix (Fin m) (Fin k) ℚ_[p]) (v : Fin k → ℚ_[p]),
      L.map (algebraMap ℚ_[p] (Qp p)) *ᵥ (fun l => algebraMap ℚ_[p] (Qp p) (v l)) =
      fun l => algebraMap ℚ_[p] (Qp p) ((L *ᵥ v) l) := fun L v => funext fun l => (RingHom.map_mulVec _ L v l).symm
  have hπ : ∀ x, M' *ᵥ gen x = fun l => algebraMap ℚ_[p] (Qp p) (Q x l) := fun x => by
    have : gen x = fun l => algebraMap ℚ_[p] (Qp p) ((K x l : ℚ_[p])) := funext fun l => B.algebraMap_padicInt_eq_coe p _
    rw [this, mapv, hM, hΦ]
  let π : A →ₗ[Qp p] (Fin r → Qp p) := (Matrix.mulVecLin M').comp A.subtype
  have hspan : Submodule.span ℚ_[p] (Set.range Q) = ⊤ := by
    have := congrArg (Submodule.map b.equivFun.toLinearMap) hq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
  have hext : ∀ z ∈ Submodule.span ℚ_[p] (Set.range Q), (fun l => algebraMap ℚ_[p] (Qp p) (z l)) ∈
      Submodule.span (Qp p) (Set.range fun x => fun l => algebraMap ℚ_[p] (Qp p) (Q x l)) := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨x, rfl⟩ := hz; exact Submodule.subset_span ⟨x, rfl⟩
    | zero =>
      convert (Submodule.span (Qp p) (Set.range fun x => fun l => algebraMap ℚ_[p] (Qp p) (Q x l))).zero_mem
        using 1
      funext l; simp
    | add z1 z2 _ _ h1 h2 => convert Submodule.add_mem _ h1 h2 using 1; funext l; simp
    | smul c z _ h =>
      convert Submodule.smul_mem _ (algebraMap ℚ_[p] (Qp p) c) h using 1; funext l; simp [Algebra.smul_def]
  have hsurj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hle : Submodule.span (Qp p) (Set.range fun x => fun l => algebraMap ℚ_[p] (Qp p) (Q x l)) ≤
        LinearMap.range π := Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨gen x, Submodule.subset_span ⟨x, rfl⟩⟩, hπ x⟩)
    intro w _
    refine hle ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    have := hext (Pi.single l 1) (hspan ▸ Submodule.mem_top)
    convert this using 1
    funext j
    by_cases e : l = j <;> simp [Pi.single_apply, e, eq_comm]
  have hgen : ∀ (g : Fix ι) x, (toQ ρ g.1).val *ᵥ gen x = gen (ν g x) := fun g x => by
    have e1 : αL (ν g x) = ⟨fun n => ZModPowCohomology.act ι f g i n ((αL x).1 n), by
        rw [show (fun n => ZModPowCohomology.act ι f g i n ((αL x).1 n)) = (αL (ν g x)).1 from funext fun n => (hαa g n x).symm]
        exact (αL (ν g x)).2⟩ := Subtype.ext (funext fun n => hαa g n x)
    have e2 : K (ν g x) = (ρ g).val *ᵥ K x := by
      show κ (αL (ν g x)) = _
      rw [e1, heqv]
      rfl
    funext l
    simp only [hgen_def, e2]
    exact (RingHom.map_mulVec _ _ _ l).symm
  have hA : ∀ g ∈ Fix ι, ∀ y ∈ A, (toQ ρ g).val *ᵥ y ∈ A := fun g hg y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; rw [hgen ⟨g, hg⟩]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add y1 y2 _ _ h1 h2 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ h1 h2
    | smul c y _ h => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c h
  have hQ : ∀ (g : Fix ι) x, Q (ν g x) = LinearMap.toMatrix b b (W g) *ᵥ Q x := fun g x => by
    simp only [Q, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, hν,
      LinearMap.toMatrix_mulVec_repr]
  have hE : ∀ g ∈ Fix ι, ∀ y ∈ A, M' *ᵥ ((toQ ρ g).val *ᵥ y) = (τ g).val *ᵥ (M' *ᵥ y) := fun g hg y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [hgen ⟨g, hg⟩, hπ, hπ, hQ ⟨g, hg⟩, hτ g hg, mapv]
    | zero => simp
    | add y1 y2 _ _ h1 h2 => rw [Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, Matrix.mulVec_add, Matrix.mulVec_add]
    | smul c y _ h => rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h, Matrix.mulVec_smul, Matrix.mulVec_smul]
  exact PhiModuleAlgebra.crystalline_subquotient s r (Fix ι) (toQ ρ) τ (Set.Ici 0) A π hsurj (fun g hg y => ⟨hA g hg y y.2, hE g hg y y.2⟩) hcw
end
end PerfectRingCohomology
end
section

end
