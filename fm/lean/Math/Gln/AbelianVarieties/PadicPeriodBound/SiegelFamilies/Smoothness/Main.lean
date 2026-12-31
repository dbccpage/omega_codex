import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.SmoothCharts

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
namespace E
variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)} {Z : Lin n g} {c : Fin g → ℕ}
  {n' : ℕ} {r : Fin n' → Fin n} {A : Subring (Tot Φ S → ℂ)} {X : Dat A n' g Φ.ι} [FiniteDimensional ℚ K]

theorem L_fin (hle : K₀ ≤ K) (m : Model Φ S (IntegersAwayFrom₂ K 1) r A X) : IsNoetherianRing X.L ∧ Countable X.L := by
  have e : X.L ≃+* P.LL Φ S (IntegersAwayFrom₂ K 1) := (X.L.equivMapOfInjective A.subtype A.subtype_injective).trans (RingEquiv.subringCongr m.L_eq)
  haveI := P.noeth_one (Φ := Φ) (S := S) hle
  refine ⟨isNoetherianRing_of_ringEquiv _ e.symm, ?_⟩
  haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  haveI : Countable (IntegersAwayFrom₂ K 1) := (Set.inclusion_injective (s := (IntegersAwayFrom₂ K 1 : Set ℂ)) (t := (K : Set ℂ)) fun _ => mem_field_of_mem_localizedIntegers₂).countable
  obtain ⟨f, ft, -⟩ := P.fin_type (Φ := Φ) (S := S) (O := IntegersAwayFrom₂ K 1) (IntegersAwayFrom₂ K 1).subtype Subtype.range_coe.symm fun x h k => mem_localizedIntegers_one_iff.2 ⟨hle h, k⟩
  letI := f.toAlgebra
  obtain ⟨k, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ft
  haveI := cnt_mv hp
  exact e.injective.countable

theorem base [Fact l.Prime] (hK : Stk) (hR : RelRow) (hS : Std Φ Z c) (h : Φ.Fam l) (hT : S ⊆ Φ.T) (hn : S.Nonempty) (hC : ParameterSetCondition g S) (hle : K₀ ≤ K)
    (hy : ∀ τ ∈ S, ∀ ν, Φ.y τ ν ∈ K ∨ ∃ μ, r μ = ν) (m : Model Φ S (IntegersAwayFrom₂ K 1) r A X) (R : X.Rules) (i) : ∃ k ≠ 0, SS m.gen.1 R i k := by
  obtain ⟨i1, i2⟩ := L_fin hle m
  letI := al m.gen.1 i
  haveI := cnt_mv (chartMap_surjective m.gen.1 i)
  obtain ⟨w, hw⟩ := gen_pt hK hS h hT hn hC m i
  let φ : X.B {i} →+* ℂ := (Pi.evalRingHom _ w).comp (A.subtype.comp (X.B {i}).subtype)
  have inj : Function.Injective φ := (injective_iff_map_eq_zero _).2 hw
  letI := φ.toAlgebra
  letI := (φ.comp (algebraMap X.L (X.B {i}))).toAlgebra
  have inj' : Function.Injective (algebraMap X.L ℂ) := inj.comp (Subring.inclusion_injective _)
  haveI : IsScalarTower X.L (X.B {i}) ℂ := .of_algebraMap_eq' rfl
  haveI : FaithfulSMul (X.B {i}) ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  haveI : FaithfulSMul X.L ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 inj'
  haveI := inj.isDomain
  haveI := inj'.isDomain
  haveI := (algebraMap X.L ℂ).charZero
  obtain ⟨⟨τ, x⟩, t, n0⟩ := w
  have tT : τ ∈ Φ.T := hT t
  have rg : ∀ f ∈ Φ.Reg, f τ ∈ (algebraMap X.L ℂ).range := fun f hf => by
    obtain ⟨y, hy, e⟩ := m.L_eq.ge (P.reg_mem hf)
    exact ⟨⟨y, hy⟩, congrFun e _⟩
  have rb : ∀ f : Φ.Reg, f.1 τ ∈ (algebraMap (X.B {i}) ℂ).range := fun f => by
    obtain ⟨y, e⟩ := rg f.1 f.2
    exact ⟨algebraMap _ _ y, e⟩
  have n1 : ∀ j, Φ.θ j τ (Φ.P τ *ᵥ x) ≠ 0 := fun j => by simpa only [add_zero] using right_ne_zero_of_mul (n0 j)
  have uv : ∀ j, φ (uB m.gen.1 i j) = Φ.θ j τ (Φ.P τ *ᵥ x) / Φ.θ i τ (Φ.P τ *ᵥ x) := fun j => ((m.val _).1 i j).trans (by
    rw [Raw.Ψ, Raw.Ψ, mul_div_mul_left _ _ (exp_ne_zero _), add_zero])
  have pv : ∀ j k, (X.ph j k).1 ⟨(τ, x), t, n0⟩ = pd k (Φ.θ j τ) (Φ.P τ *ᵥ x) / Φ.θ j τ (Φ.P τ *ᵥ x) - (Φ.η τ *ᵥ x) k := fun j k =>
    ((m.val _).2.1 j k).trans (by
      simp only [Q.psi_tr, Q.partialDeriv_translate (Q.function_is_analytic h tT _), Q.Tr]
      rw [mul_div_mul_left _ _ (exp_ne_zero _), add_zero, sub_div, mul_div_cancel_right₀ _ (n1 j)])
  generalize Φ.P τ *ᵥ x = v at n1 uv pv
  have av : ∀ j k, φ (dB m.gen.1 R i k (uB m.gen.1 i j)) = pd k (Φ.θ j τ) v / Φ.θ i τ v - Φ.θ j τ v / Φ.θ i τ v * (pd k (Φ.θ i τ) v / Φ.θ i τ v) :=
    fun j k => by
      change (X.d (zi k) (X.u i j)).1 _ = _
      rw [(R.du i j k).2.1]
      change φ (uB m.gen.1 i j) * ((X.ph j k).1 _ - (X.ph i k).1 _) = _
      rw [uv, pv, pv]
      have := n1 j
      have := n1 i
      field_simp
      ring
  obtain ⟨z, q, hz⟩ := h.zero
  obtain ⟨N, hN⟩ := h.null i
  choose ca hca using h.add
  obtain ⟨μ, hμ⟩ := add_id (Q.function_is_analytic h tT) (n1 i) (Submodule.span (X.B {i}) (Set.range fun j k => algebraMap _ ℂ (dB m.gen.1 R i k (uB m.gen.1 i j))))
    (fun j => ⟨_, uv j⟩) (fun j => Submodule.subset_span ⟨j, funext (av j)⟩) (fun b => rb (N b)) (hN τ tT v) (fun b a p => rb (ca b a p))
    fun b a y => hca b a τ tT y v
  have z1 : ∑ b, (q b).1 τ * Φ.θ b τ 0 = 1 := by simpa only [(hz τ tT).1] using (hz τ tT).2
  obtain ⟨s, s0, s1⟩ := s1_of (L := X.L) (fun k j => dB m.gen.1 R i k (uB m.gen.1 i j))
    (fun a k => ∑ b, (q b).1 τ * (pd k (Φ.θ a τ) 0 * Φ.θ b τ 0 - Φ.θ a τ 0 * pd k (Φ.θ b τ) 0)) (fun a k => sum_mem fun b _ => mul_mem (rg _ (q b).2) (by
      obtain ⟨e, he⟩ := h.wr k a b
      rw [he τ tT]
      simp only [(hz τ tT).1]
      exact sum_mem fun p _ => mul_mem (rg _ (e p).2) (mul_mem (rg _ (z _).2) (rg _ (z _).2)))) (fun a => by
      choose q' hq using fun b => rb (q b)
      choose z' hz' using fun b => rb (z b)
      convert sum_mem fun b (_ : b ∈ Finset.univ) => Submodule.smul_mem _ (q' b)
        (sub_mem (Submodule.smul_mem _ (z' b) (hμ a)) (Submodule.smul_mem _ (z' a) (hμ b))) using 1
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      simp only [Algebra.smul_def, hq, hz', (hz τ tT).1]
      exact Finset.sum_congr rfl fun b _ => by ring) fun y e => by
      obtain ⟨Θ, -, -, -, -, hθ⟩ := h.klein τ tT
      refine Θ.imm 0 y (∑ k, (∑ b, (q b).1 τ * pd k (Φ.θ b τ) 0) * y k) fun a => ?_
      have e1 := e a
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, mul_left_comm ((q _).1 τ), ← Finset.mul_sum, z1, mul_one, sub_mul, mul_assoc] at e1
      rw [hθ, mul_comm, ← sub_eq_zero.1 e1]
      conv_lhs => rw [pi_eq_sum_univ' y, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  refine dat_core m.gen.1 R i (fun y a => desc (L := X.L) (v := fun j => φ (uB m.gen.1 i j)) ((uv i).trans (div_self (n1 i))) y (fun t' => ?_)
    (a.map' (f := IsScalarTower.toAlgHom X.L (X.B {i}) ℂ) inj)) s0 s1 fun y => ?_
  · obtain ⟨F, e, f0, f1, f2⟩ := dep_th hK hS h tT t'
    refine ⟨F, e, 2 ^ e - e, f0, f1, Submodule.span_mono ?_ (hR K₀ n g Φ Z c l hS h τ tT e _ ?_ (funext fun y => ?_))⟩
    · rintro _ ⟨H, rfl, k1, k2⟩
      refine ⟨fun d => rg _ (k1 d), ?_⟩
      rw [show (fun j => φ (uB m.gen.1 i j)) = (Φ.θ i τ v)⁻¹ • fun j => Φ.θ j τ v from funext fun j => (uv j).trans (div_eq_inv_mul _ _),
        hom_smul (k2 τ tT).1]
      exact mul_eq_zero_of_right _ (congrFun (k2 τ tT).2 v)
    · have := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (2 ^ e - e)).mul f1
      rwa [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at this
    · exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (f2 y))
  · set D := Algebra.adjoin ℤ (Set.range fun ν => (⟨X.y ν, (R.base.2 ν).2.2.1⟩ : X.L))
    refine (isAlgebraic_algebraMap_iff inj').1 ?_
    have k1 : K ≤ acl D := fun u hu => by
      have : IsIntegral ℚ u := (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨u, hu⟩ : K)).map K.val
      exact mem_algebraicClosure_of_monic_root _ (acl D).algebraMap_mem (minpoly.monic this) (minpoly.aeval ℚ u)
    have k2 : ∀ ν, Φ.y τ ν ∈ acl D := fun ν => (hy τ t ν).elim (fun a => k1 a) (by
      rintro ⟨μ, rfl⟩
      rw [← (m.val ⟨(τ, x), t, n0⟩).2.2.1 μ]
      exact isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨μ, rfl⟩⟩ : D))
    have k3 : Φ.fld τ ≤ acl D := sup_le (hle.trans k1) (IntermediateField.adjoin_le_iff.2 (by
      rintro _ (rfl | ⟨ν, rfl⟩)
      · obtain ⟨B, -, -, b1, -, b2⟩ := h.etale
        exact mem_algebraicClosure_of_monic_root _ (LevelRing.Z.aeval_mem _ (fun a => k1 (hle (mem_field_of_mem_localizedIntegers₂ a.2))) k2) b1 (b2 τ tT)
      · exact k2 ν))
    refine (Subring.closure_le (t := (acl D).toSubring.comap (Pi.evalRingHom (fun _ : Tot Φ S => ℂ) ⟨(τ, x), t, n0⟩))).2 ?_ ((P.mem_L m).1 y.2)
    rintro _ (⟨u, hu, rfl⟩ | ⟨f, hf, rfl⟩)
    · exact k1 (mem_field_of_mem_localizedIntegers₂ hu)
    · exact k3 (LevelRing.Z.reg_fld Φ τ hf)

theorem both [Fact l.Prime] (hK : Stk) (hR : RelRow) (hS : Std Φ Z c) (h : Φ.Fam l) (hT : S ⊆ Φ.T) (hn : S.Nonempty) (hC : ParameterSetCondition g S) (hle : K₀ ≤ K)
    (hy : ∀ τ ∈ S, ∀ ν, Φ.y τ ν ∈ K ∨ ∃ μ, r μ = ν) (hD : ∀ O, (∃ A X, Model Φ S O r A X) ∧ ∀ A X, Model Φ S O r A X → X.Rules) :
    (∀ A X, Model Φ S K r A X → X.Smo) ∧ ∃ M ≠ 0, ∀ M' ≠ 0, M ∣ M' → ∀ A X, Model Φ S (IntegersAwayFrom₂ K M') r A X → X.Smo := by
  obtain ⟨⟨A₀, X₀, m₀⟩, R₀⟩ := hD (IntegersAwayFrom₂ K 1)
  choose k k0 hk using base hK hR hS h hT hn hC hle hy m₀ (R₀ _ _ m₀)
  haveI := (L_fin hle m₀).1
  have un : ∀ b : ℕ, b ≠ 0 → b ∈ P.invertibleNaturals (P.LL Φ S K) := fun b hb =>
    ⟨hb, _, P.cst_mem (K.inv_mem (natCast_mem K b)), funext fun _ => inv_mul_cancel₀ (Nat.cast_ne_zero.2 hb)⟩
  refine ⟨fun A X m => spread m₀ _ m ((hD _).2 _ _ m) (fun _ => mem_field_of_mem_localizedIntegers₂) (P.baseRing_le_subringLocalizationNat fun u hu => ?_)
    fun i => ⟨k i, un _ (Int.natAbs_ne_zero.2 (k0 i)), hk i⟩, ∏ i, (k i).natAbs, Finset.prod_ne_zero_iff.2 fun i _ => Int.natAbs_ne_zero.2 (k0 i),
    fun M hM hd A X m => spread m₀ _ m ((hD _).2 _ _ m) (P.integerRing_one_le M) (P.baseRing_le_subringLocalizationNat (P.integersAway_le_subringLocalizationNat hM (P.mem_natUnits_baseRing_of_dvd hM dvd_rfl)))
      fun i => ⟨k i, P.mem_natUnits_baseRing_of_dvd hM ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hd), hk i⟩⟩
  obtain ⟨b, h1, h2⟩ := LevelRing.Z.clear K u hu
  exact P.integersAway_le_subringLocalizationNat h1 (un b h1) (h2 b h1 dvd_rfl)

end E
open E

theorem sm_rows (hK : Stk) (hD : DerRow) (hR : RelRow) : SiegelFamiliesDef4 ∧ SiegelFamiliesDef5 := by
  constructor <;> intro K₀ n g Φ Z c l _ hS h K hle hf <;>
    have a := both (K := K) (r := id) hK hR hS h le_rfl h.dom.2.1.1 (base_condition_of_family h) hle (fun _ _ ν => .inr ⟨ν, rfl⟩)
      (fun O => ⟨(hD K₀ n g Φ Z c l hS h O).1, (hD K₀ n g Φ Z c l hS h O).2.1⟩) <;>
    have b := fun z (hz : z ∈ Φ.T) (k : Φ.fld z ≤ K) => both (K := K) (r := Fin.elim0) hK hR hS h (Set.singleton_subset_iff.2 hz)
      (Set.singleton_nonempty z) (single_point_lemma z) hle (by
        rintro _ rfl ν
        exact .inl (k (LevelRing.Z.reg_fld Φ _ (Algebra.subset_adjoin (.inr (.inr ⟨ν, rfl⟩)))))) fun O => (hD K₀ n g Φ Z c l hS h O).2.2 z hz
  · exact ⟨⟨1, one_ne_zero, fun _ _ _ => a.1⟩, fun z hz k => ⟨1, one_ne_zero, fun _ _ _ => (b z hz k).1⟩⟩
  · exact ⟨a.2, fun z hz k => (b z hz k).2⟩

theorem smQRow_of (hK : Stk) (hD : DerRow) (hR : RelRow) : SiegelFamiliesDef4 := (sm_rows hK hD hR).1
theorem smZRow_of (hK : Stk) (hD : DerRow) (hR : RelRow) : SiegelFamiliesDef5 := (sm_rows hK hD hR).2

end MumfordTateTateForms.LG.LevelRing
