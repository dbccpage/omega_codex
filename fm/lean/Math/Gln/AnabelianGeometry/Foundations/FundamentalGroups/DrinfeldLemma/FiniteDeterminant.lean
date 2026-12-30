import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.StableSubgroups
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.SimpleSubrepresentation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FactorPurity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
noncomputable section
open Classical Matrix Kronecker TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
namespace RigF
open SpecializationOpenStabilizer RigD RigE RigI FrobeniusDegreeDensity FrobeniusElementExistence₄ TraceDivisibilityCharacters.KOfC
theorem two {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Normal K L] (e e' : L →+* M) (h : e'.comp (algebraMap K L) = e.comp (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, ∀ x, e (σ x) = e' x := by
  let := e.toAlgebra
  let := (e.comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L M := .of_algebraMap_eq' rfl
  let f : L →ₐ[K] M := ⟨e', DFunLike.congr_fun h⟩
  exact ⟨f.restrictNormal' L, f.restrictNormal_commutes L⟩
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B D : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
  [CommRing D] [IsDomain D] [Algebra ka D] {fA : A →ₐ[ka] D} {fB : B →ₐ[ka] D} {eA : FractionFieldClosure A →+* FractionFieldClosure D} {eB : FractionFieldClosure B →+* FractionFieldClosure D}
omit [IsDomain A] [IsDomain B] [IsDomain D] in
theorem phi [Finite ka] (h : IsTensorProductOfAlgHoms fA fB) (b : ℕ) : ∃ φ : D →ₐ[ka] D, (∀ x, φ (fA x) = fA x ^ Nat.card ka ^ b) ∧ ∀ y, φ (fB y) = fB y := by
  have := Fintype.ofFinite ka
  let e := AlgEquiv.ofBijective _ h
  refine ⟨(Algebra.TensorProduct.productMap (fA.comp (FiniteField.frobeniusAlgHom ka A ^ b)) fB).comp e.symm.toAlgHom, fun x => ?_, fun y => ?_⟩
  · have : e.symm (fA x) = x ⊗ₜ 1 := e.symm_apply_eq.2 (by change _ = Algebra.TensorProduct.productMap fA fB (_ ⊗ₜ _); simp)
    simp [this, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  · have : e.symm (fB y) = 1 ⊗ₜ y := e.symm_apply_eq.2 (by change _ = Algebra.TensorProduct.productMap fA fB (_ ⊗ₜ _); simp)
    simp [this]
omit [Fact l.Prime] in
theorem up (hb : Base ka kb l) (h : IsTensorProductOfAlgHoms fA fB) (hB : ExtendsAlgHomToClosure fB eB) (on : ∀ σ : FractionFieldGaloisGroup B, ∃ g : FractionFieldGaloisGroup D, ∀ y, g (eB y) = eB (σ y)) (b : ℕ) :
    ∃ (φ : D →ₐ[ka] D) (e : RingAut (FractionFieldClosure D)) (r : FractionFieldGaloisGroup D →* FractionFieldGaloisGroup D), (∀ x, φ (fA x) = fA x ^ Nat.card ka ^ b) ∧ (∀ y, φ (fB y) = fB y) ∧ Function.Injective φ ∧
      (∀ x, e (algebraMap D _ x) = algebraMap D _ (φ x)) ∧ (∀ y, e (eB y) = eB y) ∧ Continuous r ∧ (∀ g x, g (e x) = e (r g x)) ∧ Function.Surjective r ∧
      ∀ g n (z : D →ₐ[ka] kb), Frb z n g → Frb (z.comp φ) n (r g) := by
  have := hb.1
  have : CompactSpace (FractionFieldGaloisGroup D) := absoluteGaloisCompact_holds _
  obtain ⟨p, _⟩ := CharP.exists ka
  have : Fact p.Prime := ⟨CharP.char_is_prime ka p⟩
  have : CharP (FractionFieldClosure D) p := charP_of_injective_algebraMap (algebraMap ka _).injective p
  have : CharP D p := charP_of_injective_algebraMap (algebraMap ka _).injective p
  have := Fintype.ofFinite ka
  obtain ⟨f, -, hf⟩ := FiniteField.card ka p
  have hq : Nat.card ka ^ b = p ^ (f * b) := by rw [Nat.card_eq_fintype_card, hf, ← pow_mul]
  obtain ⟨φ, φ1, φ2⟩ := phi h b
  obtain ⟨ψ, ψ1, ψ2⟩ := phi h.symm b
  have c1 : ∀ y, φ (ψ y) = y ^ p ^ (f * b) := h.ind ((φ.comp ψ).toRingHom.eqLocus (iterateFrobenius D p (f * b)))
    (fun x => by change φ (ψ _) = _ ^ _; rw [ψ2, φ1, hq]) fun x => by change φ (ψ _) = _ ^ _; rw [ψ1, map_pow, φ2, hq]
  have c2 : ∀ y, ψ (φ y) = y ^ p ^ (f * b) := h.ind ((ψ.comp φ).toRingHom.eqLocus (iterateFrobenius D p (f * b)))
    (fun x => by change ψ (φ _) = _ ^ _; rw [φ1, map_pow, ψ2, hq]) fun x => by change ψ (φ _) = _ ^ _; rw [φ2, ψ1, hq]
  have iφ : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun y e => eq_zero_of_pow_eq_zero (by rw [← c2, e, map_zero])
  have iψ : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun y e => eq_zero_of_pow_eq_zero (by rw [← c1, e, map_zero])
  obtain ⟨⟨e0, he0⟩, hr⟩ := localSystemRestriction_holds ka kb D D φ iφ
  obtain ⟨e', he'⟩ := (localSystemRestriction_holds ka kb D D ψ iψ).1
  have := RigA.nrm (K := FractionRing B) (Ω := FractionFieldClosure B)
  obtain ⟨σ, hσ⟩ := two (K := FractionRing B) eB (e0.comp eB) (IsFractionRing.ringHom_ext (A := B) fun y => by
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, hB y, he0, φ2])
  obtain ⟨g0, hg0⟩ := on σ
  let e : FractionFieldClosure D →+* FractionFieldClosure D := ((g0⁻¹ : FractionFieldGaloisGroup D) : FractionFieldClosure D →+* FractionFieldClosure D).comp e0
  have he : ∀ x, e (algebraMap D _ x) = algebraMap D _ (φ x) := fun x => (congrArg (g0⁻¹ : FractionFieldGaloisGroup D) (he0 x)).trans (galois_apply_algebraMap _ _)
  have heB : ∀ y, e (eB y) = eB y := fun y => g0.symm_apply_eq.2 ((hσ y).symm.trans (hg0 y).symm)
  clear_value e
  have := fr (A := D)
  have bij : Function.Bijective e := ⟨e.injective, by
    have := (bijective_of_fixes_integral_subring (algebraMap D (Ab D)) (fun a b e => inj (congrArg Subtype.val e)) Algebra.IsIntegral.isIntegral
      (e.comp (e'.comp (iterateFrobeniusEquiv (FractionFieldClosure D) p (f * b)).symm.toRingHom)) fun x => iterateFrobenius_inj _ p (f * b) (by
        simp only [iterateFrobenius_def, RingHom.comp_apply, ← map_pow e, ← map_pow e']
        refine Eq.trans (congrArg (fun t => e (e' t)) ((iterateFrobeniusEquiv (FractionFieldClosure D) p (f * b)).apply_symm_apply _)) ?_
        change e (e' (algebraMap D _ x)) = algebraMap D _ x ^ _
        rw [he', he, c1, map_pow])).2
    exact Function.Surjective.of_comp this⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := hr e he
  have r4 := (r4 fun y => ⟨f * b, ψ y, 1, one_ne_zero, by rw [ringExpChar.eq D p, c1]; simp⟩).2
  exact ⟨φ, RingEquiv.ofBijective e bij, r, φ1, φ2, iφ, he, heB, r1, r2, r4, fun g n => ((r3 g).2 n).2⟩
theorem triv (hp : Pts) (hc : Cheb) (hb : Base ka kb l) (h : IsTensorProductOfAlgHoms fA fB) (hA : ExtendsAlgHomToClosure fA eA) (hB : ExtendsAlgHomToClosure fB eB) [Algebra.FiniteType ka A] (h1 : Algebra.trdeg ka A = 1)
    {d : D} (hd : Nice ka D d) {F : FractionFieldGaloisGroup D} (hF : Deg ka F 1) (on : ∀ σ : FractionFieldGaloisGroup B, ∃ g : FractionFieldGaloisGroup D, ∀ y, g (eB y) = eB (σ y)) (R : LadicGaloisSystem l D) (hR : R.IsNormalizedPureSystem ka kb d) (b : ℕ) (b1 : 1 ≤ b)
    (H : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb d n, ∀ z' ∈ RationalPointsOfBasicOpen ka kb d n, (∀ x, z' (fA x) = z (fA x) ^ Nat.card ka ^ b) → (∀ y, z' (fB y) = z (fB y)) → R.tr n z' = R.tr n z)
    (m : FractionFieldGaloisGroup D) (mA : ∀ x, m (eA x) = eA x) (mB : ∀ x, m (eB x) = eB x) : R.ρ m = 1 := by
  have := hb.1
  have : CompactSpace (FractionFieldGaloisGroup D) := absoluteGaloisCompact_holds _
  obtain ⟨φ, e, r, φ1, φ2, iφ, he, heB, r1, r2, r4, r3⟩ := up hb h hB on b
  let t : FractionFieldGaloisGroup D → PadicAlgCl l := fun g => (R.ρ g).val.trace
  have tc : Continuous t := (continuous_matrix R.cont).matrix_trace
  have ht : ∀ g, t g = (R.ρ g).val.trace := fun _ => rfl
  clear_value t
  have t1 : ∀ g, t (r g) = t g := fun g => by
    have := Continuous.ext_on (dense_frobenius_elements hc hb (nice hd (dvd_mul_right d (φ d)) (mul_ne_zero hd.1 ((map_ne_zero_iff _ iφ).2 hd.1))) hF)
      (tc.comp r1.inv) (tc.comp continuous_inv) (by
        rintro g ⟨n, hn, z, ⟨z1, z2⟩, hg⟩
        rw [map_mul] at z1
        have hg' := r3 g n z hg
        simp only [Function.comp, ht]
        exact (tr_eq hp hb hd hR.2.2.1 (z := z.comp φ) (right_ne_zero_of_mul z1) hg').symm.trans ((H n hn z ⟨left_ne_zero_of_mul z1, z2⟩ _ ⟨right_ne_zero_of_mul z1, rat hg'⟩
          (fun x => by simp [φ1]) fun y => by simp [φ2]).trans (tr_eq hp hb hd hR.2.2.1 (left_ne_zero_of_mul z1) hg)))
    simpa using congrFun this g⁻¹
  have key : ∀ ε > 0, ∀ g, dist (t (m * g)) (t g) < ε := fun ε hε => by
    let U : Subgroup (FractionFieldGaloisGroup D) :=
      { carrier := {u | ∀ g, dist (t (u * g)) (t g) < ε}
        one_mem' := fun g => by simpa using hε
        mul_mem' := fun {a b} ha hb g => (IsUltrametricDist.dist_triangle_max _ (t (b * g)) _).trans_lt (max_lt (by rw [mul_assoc]; exact ha _) (hb g))
        inv_mem' := fun {a} ha g => by simpa [dist_comm] using ha (a⁻¹ * g) }
    refine drinfeld_mem_of_fixes_both_factors h hA hB h1 b b1 e (fun x => (he _).trans (by rw [φ1, map_pow])) heB U ?_ (fun g hg => ?_) m mA mB
    · exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun u g => dist (t (u * g)) (t g) < ε) fun g _ =>
        (isOpen_lt ((tc.comp continuous_mul).dist (tc.comp continuous_snd)) continuous_const).mem_nhds (by simpa using hε)).mono fun u hu g => hu g trivial
    · obtain ⟨g', rfl⟩ := r4 g
      exact ⟨g', fun x => by rw [← t1, ← t1 x, map_mul]; exact hg _, r2 g'⟩
  have h2 : traceLinearMap _ (PadicAlgCl l) _ ∘ₗ LinearMap.mulLeft _ (R.ρ m).val = traceLinearMap _ _ _ := LinearMap.ext_on_range hR.1.2 fun g => by
    simpa [ht] using eq_of_forall_dist_le fun ε hε => (key ε hε g).le
  ext i j
  simpa [trace_mul_single, one_apply, trace, single, diag, mul_apply, ite_and, eq_comm] using LinearMap.congr_fun h2 (single j i 1)
def HasEntriesInCoefficientAlgebra {G m n : Type} [Group G] [TopologicalSpace G] (X : G → Matrix m n (PadicAlgCl l)) : Prop := ∀ i j, (fun g => X g i j) ∈ ContinuousCoefficientAlgebra l ∅
theorem HasEntriesInCoefficientAlgebra.mul {G m n k : Type} [Group G] [TopologicalSpace G] [Fintype n] {X : G → Matrix m n (PadicAlgCl l)} {Y : G → Matrix n k (PadicAlgCl l)} (a : HasEntriesInCoefficientAlgebra X) (b : HasEntriesInCoefficientAlgebra Y) :
    HasEntriesInCoefficientAlgebra fun g => X g * Y g := fun i j => by
  have := (ContinuousCoefficientAlgebra l ∅).sum_mem (t := Finset.univ) fun c _ => (ContinuousCoefficientAlgebra l ∅).mul_mem (a i c) (b c j)
  convert this using 1; ext g; simp [mul_apply]
theorem HasEntriesInCoefficientAlgebra.const {G m n : Type} [Group G] [TopologicalSpace G] (X : Matrix m n (PadicAlgCl l)) : HasEntriesInCoefficientAlgebra fun _ : G => X := fun i j => (ContinuousCoefficientAlgebra l ∅).algebraMap_mem (X i j)
theorem HasEntriesInCoefficientAlgebra.sy {G : Type} [Group G] [TopologicalSpace G] (R : LadicGaloisSystem l A) (r : G → FractionFieldGaloisGroup A) (hr : Continuous r) : HasEntriesInCoefficientAlgebra fun g => (R.ρ (r g)).val := fun i j =>
  ⟨(R.cont i j).comp hr, R.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _ i j⟩, fun _ h => h.elim⟩
theorem nrm (hn : Nrm) (hb : Base ka kb l) {a : A} (h : Nice ka A a) (T : LadicGaloisSystem l A) (h1 : T.Unr kb ka a) (h2 : T.Simple) : ∃ ρ c f,
    (⟨T.d, ρ, c, f⟩ : LadicGaloisSystem l A).Simple ∧ (⟨T.d, ρ, c, f⟩ : LadicGaloisSystem l A).HasFiniteDeterminant ∧ (⟨T.d, ρ, c, f⟩ : LadicGaloisSystem l A).Unr kb ka a ∧ ∀ g, Geo g → (ρ g).val = (T.ρ g).val := by
  obtain ⟨ga, ⟨n, ρ, c, f⟩, e, -, s1, s2, s3, s4⟩ := hn ka kb l A a T hb h h1 h2
  change n = T.d at e
  subst e
  refine ⟨ρ, c, f, s1, s2, s3, fun g hg => ?_⟩
  have := s4 _ 0 (deg_zero.2 ((G0 A).inv_mem hg))
  rw [inv_inv, pow_zero, one_smul] at this
  exact this.symm
end RigF
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
