import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.BaseWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.RescaledMark
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AutomorphismTransport
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.EmbeddingOpenMap

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (cy)
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
theorem xa_r : ∃ (N : Subgroup (Ω ≃ₐ[ℚ] Ω)) (_ : N.Normal) (r : N →* (Ω ≃ₐ[K] Ω)), IsOpen (N : Set (Ω ≃ₐ[ℚ] Ω)) ∧ Continuous r ∧ (∀ n y, r n y = n.1 y) ∧ ∀ᶠ σ in 𝓝 (1 : Ω ≃ₐ[K] Ω), ∃ n, r n = σ := by
  have := IsAlgClosure.isAlgebraic (R := ℚ) (K := Ω)
  have := IsAlgClosure.isAlgebraic (R := K) (K := Ω)
  let pb := Field.powerBasisOfFiniteOfSeparable ℚ K
  let H : Subgroup (Ω ≃ₐ[ℚ] Ω) := MulAction.stabilizer _ (algebraMap K Ω pb.gen)
  have oH : IsOpen (H : Set (Ω ≃ₐ[ℚ] Ω)) := stabilizer_isOpen_of_isIntegral _
  have fx : ∀ a ∈ H, ∀ k : K, a (algebraMap K Ω k) = algebraMap K Ω k := fun a h k =>
    DFunLike.congr_fun (pb.algHom_ext (f := (a : Ω →ₐ[ℚ] Ω).comp (IsScalarTower.toAlgHom ℚ K Ω)) (g := IsScalarTower.toAlgHom ℚ K Ω) h) k
  have := Subgroup.quotient_finite_of_isOpen H oH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have oN : IsOpen (H.normalCore : Set (Ω ≃ₐ[ℚ] Ω)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ oH))
  let r : H.normalCore →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun n => AlgEquiv.ofRingEquiv (f := n.1.toRingEquiv) (fx n.1 (Subgroup.normalCore_le H n.2))) fun _ _ => AlgEquiv.ext fun _ => rfl
  refine ⟨H.normalCore, inferInstance, r, oN, continuous_of_continuousAt_one r ?_, fun _ _ => rfl, ?_⟩
  · rw [ContinuousAt, map_one]
    intro V hV
    obtain ⟨S, fS, hS⟩ := Birational₂.mem_nhds_one_iff_exists_finite_fixing.1 hV
    have t : {a : Ω ≃ₐ[ℚ] Ω | ∀ x ∈ S, a x = x} ∈ 𝓝 1 := Birational₂.mem_nhds_one_iff_exists_finite_fixing.2 ⟨S, fS, fun _ h => h⟩
    exact mem_of_superset ((continuous_subtype_val (p := (· ∈ H.normalCore))).tendsto' 1 1 rfl t) fun n hn => hS _ hn
  · obtain ⟨S, fS, hS⟩ := Birational₂.mem_nhds_one_iff_exists_finite_fixing.1 (oN.mem_nhds (one_mem _))
    exact mem_of_superset (Birational₂.mem_nhds_one_iff_exists_finite_fixing.2 ⟨S, fS, fun _ h => h⟩ : {σ : Ω ≃ₐ[K] Ω | ∀ x ∈ S, σ x = x} ∈ 𝓝 1) fun σ h => ⟨⟨σ.restrictScalars ℚ, hS _ h⟩, AlgEquiv.ext fun _ => rfl⟩
theorem xa_main (ar : MeasureValuedCocycles.CyclotomicArithmeticCondition) {η : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (p2 : p ≠ 2) (cη : Continuous η) (hi : IsTrivialOrChiOnInertia η) (bg : DominatesAtConjugates η) : ∀ᶠ σ in 𝓝 1, η σ = cy p K Ω σ := by
  classical
  obtain ⟨N, _, r, oN, cr, hr, ev⟩ := xa_r (K := K) (Ω := Ω)
  have hc : ∀ n : N, cy p K Ω (r n) = cy p ℚ Ω n.1 := fun n => congrArg (cyclotomicCharacter Ω p) (RingEquiv.ext fun y => hr n y)
  obtain ⟨θ, hθ⟩ : ∃ θ : N →* ℤ_[p]ˣ, ∀ n, θ n = η (r n) := ⟨η.comp r, fun _ => rfl⟩
  have cθ : Continuous θ := (cη.comp cr).congr fun n => (hθ n).symm
  have hE : ∀ ι, ∃ m ≤ 1, isCyclotomicPowerOnInertia ι θ m := fun ι => by
    obtain ⟨m, m1, h⟩ := hi ι
    have t : Tendsto (fun z : N × padicAbsGaloisGroup p => (r z.1, z.2)) (𝓝 1) (𝓝 1) := ((cr.comp continuous_fst).prodMk continuous_snd).tendsto' 1 1 (by simp)
    exact ⟨m, m1, (t.eventually h).mono fun z hz k s => (hθ _).trans ((hz (fun y => (congrArg ι (hr z.1 y)).trans (k y)) s).trans (by rw [hc]))⟩
  have inv : ∀ (ι : Ω →+* PadicAlgCl p) (u : N) m, isCyclotomicPowerOnInertia (embeddingTwistedByAutomorphism ι u.1⁻¹) θ m → isCyclotomicPowerOnInertia ι θ m := fun ι u m h => by
    have q := isCyclotomicPowerOnInertia_comp_conjNormal u.1 h
    rwa [show θ.comp (MulAut.conjNormal u.1).toMonoidHom = θ from MonoidHom.ext fun n => by
      have e : MulAut.conjNormal u.1 n = u * n * u⁻¹ := Subtype.ext (by simp [MulAut.conjNormal_apply])
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, map_mul, map_inv, mul_inv_cancel_comm]] at q
  have cc : ∀ (ι : Ω →+* PadicAlgCl p) a b, embeddingTwistedByAutomorphism (embeddingTwistedByAutomorphism ι a) b = embeddingTwistedByAutomorphism ι (a * b) := fun _ _ _ => RingHom.ext fun _ => rfl
  have c1 : ∀ ι : Ω →+* PadicAlgCl p, embeddingTwistedByAutomorphism ι 1 = ι := fun _ => RingHom.ext fun _ => rfl
  have iff2 : ∀ (ι : Ω →+* PadicAlgCl p) (u : N), isCyclotomicPowerOnInertia (embeddingTwistedByAutomorphism ι u.1⁻¹) θ 1 ↔ isCyclotomicPowerOnInertia ι θ 1 := fun ι u => ⟨inv ι u 1, fun h => inv _ u⁻¹ 1 (by rwa [cc, Subgroup.coe_inv, inv_inv, inv_mul_cancel, c1])⟩
  obtain ⟨M, hM'⟩ : ∃ M : (Ω →+* PadicAlgCl p) → ℕ, ∀ ι, M ι = if isCyclotomicPowerOnInertia ι θ 1 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have hM : ∀ ι, isCyclotomicPowerOnInertia ι θ (M ι) := fun ι => by
    by_cases h : isCyclotomicPowerOnInertia ι θ 1
    · rwa [hM', if_pos h]
    · obtain ⟨m, m1, e⟩ := hE ι
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 m1 with rfl | rfl
      · rwa [hM', if_neg h]
      · exact absurd e h
  have M1 : ∀ ι, M ι ≤ 1 := fun ι => by rw [hM']; split_ifs <;> simp
  have same : ∀ (ι : Ω →+* PadicAlgCl p) (a a' : Ω ≃ₐ[ℚ] Ω), (a : (Ω ≃ₐ[ℚ] Ω) ⧸ N) = a' → M (embeddingTwistedByAutomorphism ι a⁻¹) = M (embeddingTwistedByAutomorphism ι a'⁻¹) := fun ι a a' h => by
    have e : embeddingTwistedByAutomorphism ι a'⁻¹ = embeddingTwistedByAutomorphism (embeddingTwistedByAutomorphism ι a⁻¹) (⟨a' * a⁻¹, Subgroup.Normal.mem_comm inferInstance (QuotientGroup.eq.1 h)⟩ : N).1⁻¹ := by rw [cc]; exact congrArg (embeddingTwistedByAutomorphism ι) (by group)
    rw [hM', hM', e]
    exact if_congr (iff2 _ _).symm rfl rfl
  have := Subgroup.quotient_finite_of_isOpen N oN
  have : Fintype ((Ω ≃ₐ[ℚ] Ω) ⧸ N) := Fintype.ofFinite _
  obtain ⟨J, hJ⟩ : ∃ J : (Ω →+* PadicAlgCl p) → ℕ, ∀ ι, J ι = ∑ q : (Ω ≃ₐ[ℚ] Ω) ⧸ N, M (embeddingTwistedByAutomorphism ι q.out⁻¹) := ⟨_, fun _ => rfl⟩
  have Jc : ∀ ι (ρ : Ω ≃ₐ[ℚ] Ω), J (embeddingTwistedByAutomorphism ι ρ) = J ι := fun ι ρ => by
    rw [hJ, hJ, ← Equiv.sum_comp (Equiv.mulRight ((ρ : (Ω ≃ₐ[ℚ] Ω) ⧸ N)⁻¹)) fun q : (Ω ≃ₐ[ℚ] Ω) ⧸ N => M (embeddingTwistedByAutomorphism ι q.out⁻¹)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cc, show ρ * q.out⁻¹ = (q.out * ρ⁻¹)⁻¹ by group]
    exact same ι _ _ (by rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.mk_inv, Equiv.coe_mulRight])
  obtain ⟨ν, hν⟩ : ∃ ν : N →* ℤ_[p]ˣ, ν = ∏ q : (Ω ≃ₐ[ℚ] Ω) ⧸ N, θ.comp (MulAut.conjNormal q.out).toMonoidHom := ⟨_, rfl⟩
  have hν' : ∀ n, ν n = ∏ q : (Ω ≃ₐ[ℚ] Ω) ⧸ N, θ (MulAut.conjNormal q.out n) := fun n => by rw [hν, MonoidHom.finsetProd_apply]; rfl
  have Eν : ∀ ι, isCyclotomicPowerOnInertia ι ν (J ι) := fun ι => by rw [hν, hJ]; exact isCyclotomicPowerOnInertia_prod fun q => isCyclotomicPowerOnInertia_comp_conjNormal q.out (hM _)
  have cν : Continuous ν := (continuous_finsetProd _ fun q _ => cθ.comp (continuous_induced_rng.2 (by simp only [Function.comp_def, MulAut.conjNormal_apply]; fun_prop))).congr fun n => (hν' n).symm
  have := IsAlgClosure.isAlgebraic (R := ℚ) (K := Ω)
  obtain ⟨ι₀⟩ : Nonempty (Ω →+* PadicAlgCl p) := ⟨(IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p).toRingHom⟩
  have J0 : ∀ ι, J ι = J ι₀ := fun ι => by
    obtain ⟨ρ, h⟩ := FourPuncturedLine.Z.nf_g ι₀ ι
    rw [← Jc ι₀ ρ]
    exact congrArg J (RingHom.ext fun z => (h z).symm)
  have fo := fun n => (IR.SingleIrreducibleLayer.torsion_padicUnits_isOfFinOrder_iff_pow_pred_eq_one p2 _).1 (isOfFinOrder_div_cyclotomic_pow ar oN cν (m := J ι₀) (fun ι => by rw [← J0 ι]; exact Eν ι) n)
  obtain ⟨ιC, g, g1, hT⟩ := bg (insert 1 (Finset.univ.image fun q : (Ω ≃ₐ[ℚ] Ω) ⧸ N => (q.out.toRingEquiv : RingAut Ω))) _ ev
  obtain ⟨_, ⟨n₀, rfl⟩, e₁, -⟩ := hT 1 (Finset.mem_insert_self _ _)
  rw [one_mul, inv_one, mul_one] at e₁
  have g0 : ∀ y, g y = n₀.1 y := fun y => (DFunLike.congr_fun e₁ y).symm.trans (hr n₀ y)
  have gc : cyclotomicCharacter Ω p g = cy p ℚ Ω n₀.1 := congrArg (cyclotomicCharacter Ω p) (RingEquiv.ext g0)
  obtain ⟨heckeCharCompNorm, hn⟩ : ∃ f : ℤ_[p]ˣ →* ℝ, ∀ u, f u = nm ιC u := ⟨⟨⟨nm ιC, by simp [nm]⟩, fun a b => by simp [nm]⟩, fun _ => rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = nm ιC (cyclotomicCharacter Ω p g) := ⟨_, rfl⟩
  rw [← hc'] at g1 hT
  have le : ∀ q : (Ω ≃ₐ[ℚ] Ω) ⧸ N, c ≤ heckeCharCompNorm (θ (MulAut.conjNormal q.out n₀)) := fun q => by
    obtain ⟨σ, -, e, l⟩ := hT _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    have w : r (MulAut.conjNormal q.out n₀) = σ := AlgEquiv.ext fun y => by
      rw [hr, MulAut.conjNormal_apply]
      refine Eq.trans ?_ (DFunLike.congr_fun e y).symm
      change q.out (n₀.1 (q.out⁻¹ y)) = q.out (g (q.out⁻¹ y))
      rw [g0]
    rwa [hn, hθ, w]
  have c0 : 0 ≤ c := zero_le_one.trans g1.le
  have h1 : c ^ Fintype.card ((Ω ≃ₐ[ℚ] Ω) ⧸ N) ≤ heckeCharCompNorm (ν n₀) := by
    rw [hν', map_prod, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => c0) fun q _ => le q
  have h2 : heckeCharCompNorm (ν n₀) ^ (p - 1) = c ^ (J ι₀ * (p - 1)) := by
    have t := fo n₀
    rw [div_pow, div_eq_one] at t
    rw [← map_pow, t, ← pow_mul, map_pow, hn, ← gc, ← hc']
  have h4 : Fintype.card ((Ω ≃ₐ[ℚ] Ω) ⧸ N) ≤ J ι₀ := Nat.le_of_mul_le_mul_right ((pow_le_pow_iff_right₀ g1).1 (by rw [pow_mul, ← h2]; exact pow_le_pow_left₀ (pow_nonneg c0 _) h1 _))
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have all : ∀ ι, isCyclotomicPowerOnInertia ι θ 1 := fun ι => by
    by_contra h
    have z : M (embeddingTwistedByAutomorphism ι ((1 : (Ω ≃ₐ[ℚ] Ω) ⧸ N).out)⁻¹) = 0 := (same ι (1 : (Ω ≃ₐ[ℚ] Ω) ⧸ N).out 1 (QuotientGroup.out_eq' _)).trans (by rw [inv_one, c1, hM', if_neg h])
    have t : J ι < ∑ _q : (Ω ≃ₐ[ℚ] Ω) ⧸ N, 1 := by rw [hJ]; exact Finset.sum_lt_sum (fun q _ => M1 _) ⟨1, Finset.mem_univ _, by rw [z]; exact one_pos⟩
    rw [J0, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at t
    exact absurd t (not_lt.2 h4)
  have a1 := (ar p K Ω).1
  have nb : ∀ᶠ σ in 𝓝 (1 : Ω ≃ₐ[K] Ω), ‖((η σ / cy p K Ω σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ < 1 :=
    ((((Units.continuous_val.comp (cη.div' a1)).sub continuous_const).norm).tendsto' 1 0 (by simp)).eventually (gt_mem_nhds one_pos)
  filter_upwards [ev, nb] with σ ⟨n, hσ⟩ b
  subst hσ
  have f := isOfFinOrder_div_cyclotomic_pow ar oN cθ all n
  rw [pow_one, ← hc, hθ] at f
  exact div_eq_one.1 (OrbifoldSurfaceGroup.padicUnit_eq_one_of_isOfFinOrder p2 _ f ((PadicInt.norm_lt_one_iff_dvd _).1 b))
theorem xa_of (ar : MeasureValuedCocycles.CyclotomicArithmeticCondition) : EtaNormClaim := by
  intro p _ K Ω _ _ _ _ _ η p2 cη hi bg
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have := IsAlgClosure.isAlgebraic (R := K) (K := Ω)
  have : IsAlgClosure ℚ Ω := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  exact xa_main ar p2 cη hi bg
end ProPGrothendieck.MotivicMarkedExtensions.X
