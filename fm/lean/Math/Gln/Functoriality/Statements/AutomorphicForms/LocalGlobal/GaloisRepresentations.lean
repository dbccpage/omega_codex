import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.IntegralModel
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc Topology
noncomputable section
namespace WeilDeligneDictionary.GaloisRepresentationFamily
open scoped Matrix.Norms.Operator in
theorem lev {k : Fld} {N : ℕ} (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (h : Continuous ρ) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ ∀ g : Gal k, (g : G) ∈ Gal E → ρ g = 1 := by
  have m : ρ ⁻¹' Metric.closedBall 1 (1 / 2) ∈ 𝓝 (1 : Gal k) := by
    apply h.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact Metric.closedBall_mem_nhds (1 : Matrix (Fin N) (Fin N) ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨u, hu, hs⟩ := (mem_nhds_subtype _ _ _).1 m
  obtain ⟨E, fd, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hu
  refine ⟨E, fd, fun g hg => ArtinSatoTate.Ok.nss fun n => ?_⟩
  have h1 : ((g ^ n : Gal k) : G) ∈ Gal E := by
    rw [Subgroup.coe_pow]; exact pow_mem hg n
  have h2 : g ^ n ∈ ρ ⁻¹' Metric.closedBall 1 (1 / 2) := hs (hE h1)
  rw [Set.mem_preimage, mem_closedBall_iff_norm, map_pow] at h2
  exact h2
theorem fld {k : Fld} [FiniteDimensional ℚ k] {N : ℕ} (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (h : Continuous ρ) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ g : Gal k, (g : G) ∈ Gal E ↔ ρ g = 1 := by
  obtain ⟨E, fd, hE⟩ := lev ρ h
  let H : Subgroup G := (MonoidHom.ker ρ).map (Gal k).subtype
  have hle : Gal (E ⊔ k) ≤ H := fun g hg =>
    ⟨⟨g, Gal_anti le_sup_right hg⟩, hE _ (Gal_anti le_sup_left hg), rfl⟩
  obtain ⟨E', fd', e⟩ := AutomorphyLiftingStatement.fld_of_sub H inferInstance hle
  refine ⟨E', fd', fun x hx => mem_of_fixed fun g hg => ?_, fun g => ?_⟩
  · rw [e] at hg
    obtain ⟨g0, -, rfl⟩ := hg
    exact mem_Gal.1 g0.2 x hx
  · rw [e]
    constructor
    · rintro ⟨g0, h0, e0⟩
      obtain rfl : g0 = g := Subtype.ext e0
      exact h0
    · exact fun h1 => ⟨g, h1, rfl⟩
theorem fin_ord {k : Fld} [FiniteDimensional ℚ k] {N : ℕ} (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (h : Continuous ρ)
    (g : Gal k) : ∃ m : ℕ, m ≠ 0 ∧ ρ g ^ m = 1 := by
  obtain ⟨E, fd, -, hE⟩ := fld ρ h
  have ho : IsOpen (MonoidHom.ker ρ : Set (Gal k)) := by
    have e : (MonoidHom.ker ρ : Set (Gal k)) = Subtype.val ⁻¹' (Gal E : Set G) := by
      ext g
      exact (hE g).symm
    rw [e]
    exact (isOpen_Gal E).preimage continuous_subtype_val
  have : Finite (Gal k ⧸ MonoidHom.ker ρ) := Subgroup.quotient_finite_of_isOpen _ ho
  have : (MonoidHom.ker ρ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(MonoidHom.ker ρ).index, Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  rw [← map_pow]
  exact Subgroup.pow_index_mem (MonoidHom.ker ρ) g
theorem sem {k : Fld} [FiniteDimensional ℚ k] {N : ℕ} (ρ : Gal k →* WeilDeligneTheory.Mat N ℂ) (h : Continuous ρ)
    (g : Gal k) : Module.End.IsSemisimple (ρ g).mulVecLin := by
  obtain ⟨m, hm, e⟩ := fin_ord ρ h g
  have e1 : (ρ g).mulVecLin ^ m = 1 := by
    rw [← WeilDeligneTheory.P.L_pow, e]; ext; simp
  refine WeilDeligneTheory.P.isSemisimple_of_isUnit_of_pow (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, e1⟩).isUnit hm ?_
  rw [e1]
  exact Module.End.isSemisimple_id
theorem WW_le_galoisGroup {k : Fld} {P : Ideal Zb} : WeilDeligneTheory.WW k P ≤ Gal k :=
  (Subgroup.closure_le _).2 fun _ h => h.1
theorem exists_algebraicClosure_equiv_extending₂ {k : Fld} {F : Type} [Field F] (σ : k ≃+* F) :
    ∃ j : AlgebraicClosure F ≃+* Qb, ∀ a : k, j (algebraMap F _ (σ a)) = a := by
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  have : IsAlgClosure k Qb := ⟨inferInstance, inferInstance⟩
  refine ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure F) Qb σ.symm, fun a => ?_⟩
  rw [IsAlgClosure.equivOfEquiv_algebraMap, σ.symm_apply_apply]
  rfl
theorem hh {k : Fld} {F : Type} [Field F] {σ : k ≃+* F} {j : AlgebraicClosure F ≃+* Qb}
    (hj : ∀ a : k, j (algebraMap F _ (σ a)) = a) (x : F) :
    ((σ.symm x : k) : Qb) = j (algebraMap F (RamanujanSelberg.AlgebraicClosureModel.A F) x) := by
  have := hj (σ.symm x)
  rw [σ.apply_symm_apply] at this
  exact this.symm
theorem alg {R : Type} [Monoid R] {x y a b c A : R} (h1 : y * x = 1) (h2 : x * y = 1) (h3 : b * a = 1)
    (h : x * A = a * c * b * x) : A * (y * a) = y * a * c := by
  calc A * (y * a) = (y * x) * A * (y * a) := by rw [h1, one_mul]
    _ = y * (x * A) * (y * a) := by simp only [mul_assoc]
    _ = y * (a * c * b * x) * (y * a) := by rw [h]
    _ = y * a * c * b * (x * y) * a := by simp only [mul_assoc]
    _ = y * a * c * (b * a) := by rw [h2]; simp only [mul_one, mul_assoc]
    _ = y * a * c := by rw [h3, mul_one]
theorem core (hF : Flat) {x : LF} (M : LocalFieldModel x) {n : ℕ} (V : WD x n) (p : WeilDeligneTheory.Pt) (h : M.pt = p)
    (V' : WeilDeligneTheory.WeilDeligneRep₂ p.k p.P ℂ n) (h0 : V'.N = 0) (hs : V'.IsFrobeniusSemisimple) (hp : (h ▸ M.par V : WeilDeligneTheory.Par p) = V'.par) :
    V.N = 0 ∧ ∃ X : GL (Fin n) ℂ, ∀ (w : x.W) (w' : p.W), (w' : G) = (M.θ w : G) →
      X.val * V.ρ w = V'.ρ w' * X.val := by
  subst h
  obtain ⟨X, a, b⟩ := (WeilDeligneTheory.P.parFacts.inj M.pt n (M.fl V) V').2 (((hF x M).2 n).1 V).1 hs hp
  refine ⟨?_, X, fun w w' e => ?_⟩
  · rw [h0, zero_mul] at a
    have a' : X.val * V.N = 0 := a
    have := congrArg (fun A => (X⁻¹).val * A) a'
    simpa [← mul_assoc] using this
  · obtain rfl : w' = M.θ w := Subtype.ext e
    have := b (M.θ w)
    simpa [LocalFieldModel.fl] using this
end WeilDeligneDictionary.GaloisRepresentationFamily
namespace WeilDeligneDictionary
open RamanujanSelberg.AlgebraicClosureModel in
theorem galEx : GalEx := by
  intro k _ F _ _ σ N r hc
  obtain ⟨j, hj⟩ := GaloisRepresentationFamily.exists_algebraicClosure_equiv_extending₂ σ
  have hh := GaloisRepresentationFamily.hh hj
  let ρ : Gal k →* WeilDeligneTheory.Mat N ℂ := (Units.coeHom _).comp (r.comp (Φ j σ.symm hh))
  have hρ : Continuous ρ := Units.continuous_val.comp (hc.comp (Φ_cont j σ.symm hh))
  obtain ⟨E, fd, hk, hE⟩ := GaloisRepresentationFamily.fld ρ hρ
  have : NumberField E := { to_finiteDimensional := fd }
  refine ⟨j, ρ, ⟨hj, fun g g' e => ?_⟩, hρ, ⟨E, inferInstance, hk, hE⟩, fun g => ⟨Φ j σ.symm hh g, Φ_app j σ.symm hh g⟩,
    fun g' => ?_, fun hN hirr => ⟨hN, fun W hW => hirr W fun s y hy => ?_⟩, fun hconj v c hv => ?_⟩
  · have : Φ j σ.symm hh g = g' := AlgEquiv.ext fun z => j.injective (by rw [Φ_app, e])
    change (r (Φ j σ.symm hh g)).val = _
    rw [this]
  · obtain ⟨g, rfl⟩ := Φ_surj j σ.symm hh g'
    exact ⟨g, Φ_app j σ.symm hh g⟩
  · obtain ⟨g, rfl⟩ := Φ_surj j σ.symm hh s
    exact hW g y hy
  · obtain ⟨φ, -, hφ⟩ := hv
    exact hconj (Φ j σ.symm hh c) (φ.comp j.toRingHom) fun z => by
      change φ (j _) = star (φ (j z))
      rw [Φ_app]; exact hφ _
theorem gGal : Flat → LocalCorrespondence.WeilDeligneParameterBijection → LocalModelExistence → Indep → GaloisRepLocalCompat := by
  intro hF _ hG hI k _ F _ _ σ N r j ρ v V V' hM hc hN hV hFP ι hι
  obtain ⟨hj, hr⟩ := hM
  obtain ⟨M, h, hE⟩ := hG k F σ v
  have hs : V'.IsFrobeniusSemisimple := fun w _ => by
    rw [hV w ⟨w, GaloisRepresentationFamily.WW_le_galoisGroup w.2⟩ rfl]
    exact GaloisRepresentationFamily.sem ρ hc _
  obtain ⟨h0, X0, hX0⟩ := GaloisRepresentationFamily.core hF M V _ h V' hN hs (hFP M h hE)
  refine ⟨h0, ?_⟩
  obtain ⟨t, ht⟩ := hI.1 (lf v).Kb (ι.comp (j.symm : Qb →+* AlgebraicClosure F)) M.ι
  have ht' : ∀ z, ι (j.symm z) = M.ι (t z) := ht
  have hk : M.pt.k = k := congrArg WeilDeligneTheory.Pt.k h
  have htk : t ∈ Gal k := mem_Gal.2 fun b hb => by
    let b' : k := ⟨b, hb⟩
    let a : M.pt.k := ⟨b, hk ▸ hb⟩
    have e1 : j.symm b = algebraMap F _ (σ b') := by
      rw [RingEquiv.symm_apply_eq, hj]
    have e2 : M.ι b = ι (j.symm b) := by
      have := M.alg a
      rw [hE a b' rfl] at this
      rw [e1, hι]
      exact this
    exact M.ι.injective ((ht' b).symm.trans e2.symm)
  let T : Gal k := ⟨t, htk⟩
  refine ⟨X0⁻¹ * ρ.toHomUnits T, fun w g hg => ?_⟩
  obtain ⟨H, hH⟩ : ∃ H : Gal k, ∀ z, j (g z) = H.1 (j z) := by
    obtain ⟨H, rfl⟩ := RamanujanSelberg.AlgebraicClosureModel.Φ_surj j σ.symm (GaloisRepresentationFamily.hh hj) g
    exact ⟨H, RamanujanSelberg.AlgebraicClosureModel.Φ_app j σ.symm (GaloisRepresentationFamily.hh hj) H⟩
  have hrg := hr H g hH
  have e3 : t * H.1 = (M.θ w : G) * t := AlgEquiv.ext fun z => M.ι.injective (by
    have e4 : j.symm (H.1 z) = g (j.symm z) := by
      rw [RingEquiv.symm_apply_eq, hH, RingEquiv.apply_symm_apply]
    change M.ι (t (H.1 z)) = M.ι ((M.θ w : G) (t z))
    rw [M.eq, ← ht', ← ht', e4, hg])
  have e5 : ((T * H * T⁻¹ : Gal k) : G) = (M.θ w : G) := by
    change t * H.1 * t⁻¹ = _
    rw [e3, mul_inv_cancel_right]
  let w' : (ptOf σ v).W := ⟨(M.θ w : G), h ▸ (M.θ w).2⟩
  have e7 : V'.ρ w' = ρ (T * H * T⁻¹) := hV w' _ e5
  have e6 : X0.val * V.ρ w = ρ (T * H * T⁻¹) * X0.val := (hX0 w w' rfl).trans (congrArg (· * X0.val) e7)
  rw [map_mul, map_mul, hrg] at e6
  have := GaloisRepresentationFamily.alg (x := X0.val) (y := (X0⁻¹).val) (a := ρ T) (b := ρ T⁻¹) (c := (r g).val) (A := V.ρ w)
    (by simp) (by simp) (by rw [← map_mul]; simp) e6
  simpa using this
end WeilDeligneDictionary
end
