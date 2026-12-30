import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.MetabelianGroupStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily DworkFamily.F DworkFamily.R

lemma gal_cyc_of {N : ℕ} {g : G} (h : ∀ z : Qb, z ^ N = 1 → g z = z) : g ∈ Gal (cyc N) := by
  have hle : cyc N ≤ IntermediateField.fixedField (Subgroup.zpowers g) :=
    IntermediateField.adjoin_le_iff.2 fun z hz => by
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨k, rfl⟩
      have hz' : z ^ N = 1 := hz
      have : ∀ m : ℕ, (g ^ m) z = z := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h z hz']
      have hi : g⁻¹ z = z := by
        show g.symm z = z
        rw [AlgEquiv.symm_apply_eq]
        exact (h z hz').symm
      have ih : ∀ m : ℕ, (g⁻¹ ^ m) z = z := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hi]
      cases k with
      | ofNat m => simpa using this m
      | negSucc m => simpa [zpow_negSucc, ← inv_pow] using ih (m + 1)
  refine mem_Gal.2 fun x hx => ?_
  have := (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) g (Subgroup.mem_zpowers g)
  exact this

lemma gal_cyc_root {N : ℕ} {g : G} (h : g ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) : g z = z :=
  mem_Gal.1 h z (IntermediateField.subset_adjoin _ _ hz)

lemma comm_cyc {N : ℕ} {a b : G} {x y : ZMod N} (ha : ActsOnRootsOfUnityByPow N a x) (hb : ActsOnRootsOfUnityByPow N b y) : ⁅a, b⁆ ∈ Gal (cyc N) := by
  refine gal_cyc_of fun z hz => ?_
  have hc : ∀ w : Qb, w ^ N = 1 → a (b w) = b (a w) := fun w hw => by
    rw [hb w hw, ha w hw, map_pow, map_pow, ha w hw, hb w hw, ← pow_mul, ← pow_mul, mul_comm]
  have hw : ((b * a)⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  have e : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by rw [commutatorElement_def]; group
  rw [e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc _ hw, ← AlgEquiv.mul_apply b a, ← AlgEquiv.mul_apply,
    mul_inv_cancel]
  rfl

lemma exists_place_representatives₂ (F : Fld) (T : Finset (Ideal Zb)) : ∃ Ss : Finset (Ideal Zb), Ss ⊆ T ∧
    (∀ P ∈ Ss, ∀ P' ∈ Ss, Same F P P' → P = P') ∧ ∀ P ∈ T, ∃ P' ∈ Ss, ∃ s ∈ Gal F, P = s • P' := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a T _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    by_cases c : ∃ P' ∈ Ss, ∃ s ∈ Gal F, a = s • P'
    · refine ⟨Ss, h1.trans (Finset.subset_insert _ _), h2, fun P hP => ?_⟩
      rcases Finset.mem_insert.1 hP with rfl | h
      · exact c
      · exact h3 P h
    · have sym : ∀ P ∈ Ss, ¬ Same F P a ∧ ¬ Same F a P := fun P hP => by
        refine ⟨fun ⟨g, hg, e⟩ => c ⟨P, hP, g, hg, e⟩, fun ⟨g, hg, e⟩ => c ⟨P, hP, g⁻¹, inv_mem hg, ?_⟩⟩
        rw [e, inv_smul_smul]
      refine ⟨insert a Ss, Finset.insert_subset_insert _ h1, ?_, fun P hP => ?_⟩
      · intro P hP P' hP' hs
        rcases Finset.mem_insert.1 hP with rfl | h <;> rcases Finset.mem_insert.1 hP' with rfl | h'
        · rfl
        · exact absurd hs (sym _ h').2
        · exact absurd hs (sym _ h).1
        · exact h2 P h P' h' hs
      · rcases Finset.mem_insert.1 hP with rfl | h
        · exact ⟨P, Finset.mem_insert_self _ _, 1, one_mem _, by simp⟩
        · obtain ⟨P', p1, s, hs, e⟩ := h3 P h
          exact ⟨P', Finset.mem_insert_of_mem p1, s, hs, e⟩

def productWithNormalSubgroup (A B : Subgroup G) (hB : ∀ g, ∀ h ∈ B, g * h * g⁻¹ ∈ B) : Subgroup G where
  carrier := {g | ∃ h ∈ A, h⁻¹ * g ∈ B}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨h, hh, e⟩ ⟨h', hh', e'⟩
    refine ⟨h * h', mul_mem hh hh', ?_⟩
    have : (h * h')⁻¹ * (a * b) = (h'⁻¹ * b) * (b⁻¹ * (h⁻¹ * a) * b⁻¹⁻¹) := by group
    rw [this]
    exact mul_mem e' (hB _ _ e)
  inv_mem' := by
    rintro a ⟨h, hh, e⟩
    refine ⟨h⁻¹, inv_mem hh, ?_⟩
    have : h⁻¹⁻¹ * a⁻¹ = a * (h⁻¹ * a)⁻¹ * a⁻¹ := by group
    rw [this]
    exact hB _ _ (inv_mem e)
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily DworkFamily.F DworkFamily.R

theorem exists_metabelian_cyclic_vector_rep {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (L : Fld)
    (c γ : Qb) (par : Par N n u) (hpN : ¬ p ∣ N) (fd : FiniteDimensional ℚ L) (hK0 : K0 N n u ≤ L) (hcL : c ∈ L)
    (hc0 : c ≠ 0) (hγ : γ ^ N = c) (hω : ∀ σ ∈ Gal L, ∃ j < n, ActsOnRootsOfUnityByPow N σ ((u : ZMod N) ^ j))
    (X0 : GL (Fin n) (kl p)) (τ : G → GL (Fin n) (kl p)) (hτ : ∀ σ, τ σ = X0 * red (Fp.R c 0) σ * X0⁻¹) :
    (∀ a ∈ Gal L, a ∈ Gal (cyc N) → ∀ b ∈ Gal L, b ∈ Gal (cyc N) → adg (τ a) * adg (τ b) = adg (τ b) * adg (τ a)) ∧
    (∀ g ∈ Gal L, g ∉ Gal (cyc N) → HasCyclicVectorScalarPower (τ g)⁻¹.val) := by
  have n0 := par.np.pos
  have N3 := par.three
  obtain ⟨X1, hX1⟩ := Fp.v0c L c γ fd hK0 hcL hγ hc0
  let W : GL (Fin n) (kl p) := X0 * rd X1
  let U : G → GL (Fin n) (kl p) := fun σ => rd (Fp.V0 σ (γ / σ γ))
  have hT : ∀ σ ∈ Gal L, τ σ = W * U σ * W⁻¹ := by
    intro σ hσ
    rw [hτ]
    show X0 * rd (Fp.R c 0 σ) * X0⁻¹ = _
    rw [hX1 σ hσ]
    simp only [W, U, map_mul, map_inv, mul_inv_rev, mul_assoc]
  have hz : ∀ σ ∈ Gal L, (γ / σ γ) ^ N = 1 := by
    intro σ hσ
    have h1 : σ c = c := mem_Gal.1 hσ c hcL
    have γ0 : γ ≠ 0 := fun h => hc0 (by rw [← hγ, h, zero_pow (by omega)])
    rw [div_pow, ← map_pow, hγ, h1, ← hγ]
    exact div_self (pow_ne_zero _ γ0)
  have hU : ∀ σ ∈ Gal L, ∀ j, ActsOnRootsOfUnityByPow N σ ((u : ZMod N) ^ j) → ∀ m k : Fin n, (U σ).val m k ≠ 0 → k.val = (m.val + j) % n :=
    fun σ hσ j hj m k h => v0_struct Fp par hpN σ (Gal_anti hK0 hσ) _ (hz σ hσ) j hj m k h
  have om1 : ∀ a ∈ Gal (cyc N), ActsOnRootsOfUnityByPow N a ((u : ZMod N) ^ 0) := by
    intro a ha z hz'
    rw [gal_cyc_root ha hz', pow_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
  refine ⟨fun a ha a' b hb b' => ?_, fun g hg hc => ?_⟩
  · rw [← map_mul, ← map_mul, hT a ha, hT b hb]
    congr 1
    have := diag_comm (U a) (U b) n0 (hU a ha 0 (om1 a a')) (hU b hb 0 (om1 b b'))
    calc W * U a * W⁻¹ * (W * U b * W⁻¹) = W * (U a * U b) * W⁻¹ := by group
      _ = W * (U b * U a) * W⁻¹ := by rw [this]
      _ = _ := by group
  · obtain ⟨j, jn, hj⟩ := hω g hg
    have j0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · refine absurd (gal_cyc_of fun z hz' => ?_) hc
        rw [hj z hz', pow_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega), pow_one]
      · exact h
    have h1 := hasCyclicVectorScalarPower_conj W (hasCyclicVectorScalarPower_inv_of_monomial par.np (U g) j j0 jn (hU g hg j hj))
    have e : (τ g)⁻¹ = W * (U g)⁻¹ * W⁻¹ := by rw [hT g hg]; group
    rw [e]
    simpa [Units.val_mul] using h1
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R

def ResidualMatchFqRationalPolarisation : Prop := ∀ (N n u p f l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
  (Jp : Jac p jp) (Jl : Jac l jl) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L : Fld) (c : Qb)
  (ρb : Rep n (kl p)) (Y : Fld), HasRationalPolarisation N n p L ρb →
  Par N n u → ¬ p ∣ N → l ≡ 1 [MOD N] → ¬ p ^ f ≡ 1 [MOD n] → p ≠ 2 →
  (∃ f', f' ∣ f ∧ 0 < f' ∧ BigMonodromyGoursatFq Fp Fl (p ^ f')) → Fd L → K0 N n u ≤ L →
  (∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a)) →
  c ∈ kp L → c ≠ 0 → ResidualRepHypotheses N n p L ρb → HasBigProjectiveRationalImage p L ρb →
  (∃ g ∈ Gal L, g ∉ Gal (cyc N)) → n < p →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c ∧ loc (kp L) P ≤ Gal L ∧ ∀ g ∈ Dec P ⊓ Gal L,
    (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (Fp.R c 0) g).val = a • 1) →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → L ≤ Y →
  ∃ (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ),
    ResOut N L ∅ p l c Fp.R Fl.R ρb Lp τ η η' ∧ LinearlyDisjointFromGalois L (Lp ⊔ L) Y

open DworkFamily.R.Z in
theorem residualMatchFqRationalPolarisation_of_chebotarev (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : ResidualMatchFqRationalPolarisation := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L c ρb Y hJ par hpN hl1 hpn hp2 ⟨f', fd', f0, auxiliary_condition⟩ fd hK0 hout hc hc0 rok big
    ⟨g₀, hg₀, hg₁⟩ hnp hL fY gY hLY
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have cm : CM (kp L) L := fd.1
  have hN : 0 < N := by have := par.three; omega
  have hn : 0 < n := par.np.pos
  have hq1 : ¬ p ^ f' ≡ 1 [MOD n] := fun h => hpn (by
    obtain ⟨k, rfl⟩ := fd'
    rw [pow_mul]
    simpa using h.pow k)
  have hp1 : ¬ p ≡ 1 [MOD n] := fun h => hq1 (by simpa using h.pow f')
  obtain ⟨S⟩ := sig (kp L)
  obtain ⟨Θ⟩ := gm img N n u L c S par hK0 hc hc0
  obtain ⟨op, hop⟩ := om p N
  obtain ⟨ol, hol⟩ := om l N
  obtain ⟨Yg, hY⟩ := goursat_transport_Fq Fp Fl L c S Θ par f0 hnp hq1 auxiliary_condition
  obtain ⟨Ap, tp, hAp⟩ := tf0 prx spc N n u p jp Jp Fp L c S Θ Yg op par cm hK0 hout hc hc0 hop
    (polarisation_matrix_of_rank_lt C.brauerNesbittIrreducibleCase_holds par Fp hnp auxiliary_condition.residual_irreducible_at_p) auxiliary_condition.irreducible_mod_p
  obtain ⟨Al, tl, hAl⟩ := tf0 prx spc N n u l jl Jl Fl L c S Θ 1 ol par cm hK0 hout hc hc0 hol
    (polarisation_matrix_form C.brauerNesbittIrreducibleCase_holds N n u l jl Jl Fl par hl1 auxiliary_condition.residual_irreducible_at_ell) auxiliary_condition.irreducible_mod_l
  have gr := hY Ap Al hAp hAl
  obtain ⟨p0⟩ := (MoretBaillyTheory.placeExtension_holds Qb).1 0
  obtain ⟨Bp, gp, rBp, jBp⟩ := targetRepModP_holds prx N n p L S ρb op cm hop rok hJ
  obtain ⟨Bl, X, gl, hX, hBl⟩ := targetRepModL_holds N n l L S c Fl.R ol Al p0 hN hc0 cm tl
  have rq : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f') (Bp.ρ h) := fun h hh => pFix_pow_of_pFix (rBp h hh)
  have jq : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f') (Bp.J h) := fun h hh => pFix_pow_of_pFix (jBp h hh)
  obtain ⟨k1, k2⟩ := exists_geometric_intertwiner_Fq Ap Bp Al Bl p0 gr rq jq hBl
  obtain ⟨K, Kn, Ko, Ki, Kp⟩ := kx N n p l L S c Fp.R Fl.R op ol Ap Bp Al Bl ρb _ p0 hN hc0 cm tp tl gp gl
  have hD0 : IsSplitPlaceSetAwayFromEll p L ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  obtain ⟨Ss0, s1, -, s3⟩ := exists_place_representatives_division p l L ∅ Fact.out cm.tr.1 hD0
  have h0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc0.symm
  obtain ⟨hhom, hsm, X0, hX0⟩ := tp.spc 0 p0 L h0 cm.fd le_rfl (zero_mem _)
  let τ : G → GL (Fin n) (kl p) := fun σ => X0 * red (Fp.R c 0) σ * X0⁻¹
  have hτ : IsHom (Gal L) τ := fun a ha b hb => by
    show X0 * red (Fp.R c 0) (a * b) * X0⁻¹ = X0 * red (Fp.R c 0) a * X0⁻¹ * (X0 * red (Fp.R c 0) b * X0⁻¹)
    rw [hhom a ha b hb]; group
  have lift : ∀ σ ∈ Gal L, ∃ h, MemPlaceDecompositionGroup p0 h ∧ S.σ h = σ := fun σ hσ =>
    S.lift 0 p0 σ (Gal_anti cm.le hσ) (map_zero _)
  have ratτ : ∀ g ∈ Gal L, IsProjRational (p ^ f') (τ g) := fun g hg => by
    obtain ⟨h, h1, h2⟩ := lift g hg
    have := gr.rat h (h2 ▸ hg)
    rwa [hX0 h h1 (h2 ▸ hg), h2] at this
  have ratρ : ∀ g ∈ Gal L, IsProjRational (p ^ f') (ρb g) := fun g hg => by
    obtain ⟨h, h1, h2⟩ := lift g hg
    have := rq h (h2 ▸ hg)
    rwa [gp.hρ h (h2 ▸ hg), h2] at this
  have hω : ∀ σ ∈ Gal L, ∃ j < n, ActsOnRootsOfUnityByPow N σ ((u : ZMod N) ^ j) := by
    intro σ hσ
    obtain ⟨h, -, hh⟩ := lift σ hσ
    obtain ⟨σ', a, z, ov, ⟨j, jn, rfl⟩, o, -⟩ := Θ.in0 h (hh ▸ hσ)
    have : σ' = σ := AlgEquiv.ext fun x => MoretBaillyTheory.SimpleRootsOfFibre.cH_injective _ _ (by
      have a1 := ov x
      have a2 := Θ.ovr h x
      rw [hh] at a2
      exact a1.symm.trans a2)
    exact ⟨j, jn, this ▸ o⟩
  obtain ⟨wc, wy⟩ := exists_metabelian_cyclic_vector_rep Fp L c Θ.γ par hpN cm.fd hK0 (cm.le hc) hc0 Θ.hγ hω X0 τ fun _ => rfl
  obtain ⟨N1, f1, e1⟩ := rok.sm
  obtain ⟨N2, f2, e2⟩ := hsm
  let E : Fld := Y ⊔ N1 ⊔ N2
  have fE : FiniteDimensional ℚ E := by
    have : FiniteDimensional ℚ N1 := f1
    have : FiniteDimensional ℚ N2 := f2
    have : FiniteDimensional ℚ Y := fY
    exact IntermediateField.finiteDimensional_sup _ _
  have hYE : Y ≤ E := le_sup_left.trans le_sup_left
  have hLE : L ≤ E := hLY.trans hYE
  have hE : ∀ g ∈ Gal E, adg (ρb g) = 1 ∧ adg (τ g) = 1 := fun g hg => by
    have hgL := Gal_anti hLE hg
    have a1 : ρb g = 1 := e1 g hgL (Gal_anti (le_sup_right.trans le_sup_left) hg)
    have a2 : red (Fp.R c 0) g = 1 := e2 g hgL (Gal_anti le_sup_right hg)
    refine ⟨by rw [a1, map_one], ?_⟩
    show adg (X0 * red (Fp.R c 0) g * X0⁻¹) = 1
    rw [a2, mul_one, mul_inv_cancel, map_one]
  obtain ⟨T, t1, t2⟩ := aux cheb (p ^ f') L E cm.fd fE hLE ρb τ rok.hom hτ hE
  obtain ⟨Ss, sub, s2, s4⟩ := exists_place_representatives₂ (kp L) (Ss0 ∪ T)
  have hmax : ∀ P ∈ Ss, P.IsMaximal := fun P hP => by
    rcases Finset.mem_union.1 (sub hP) with h | h
    · exact (s1 P h).1
    · exact (t1 P h).1
  have spl : ∀ P ∈ Ss, loc (kp L) P ≤ Gal L := fun P hP => by
    rcases Finset.mem_union.1 (sub hP) with h | h
    · exact (hL P (s1 P h).1 ((s1 P h).2.resolve_left (by simp))).2.1
    · exact fun g hg => (t1 P h).2.1 hg.1
  have ref : ∀ P : Ideal Zb, ∃ k, P ∈ Ss → S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ loc (kp L) P →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
    intro P
    by_cases hP : P ∈ Ss
    · have : HasReferencePointFq (p ^ f') Ap Bp p0 (loc (kp L) P) := by
        rcases Finset.mem_union.1 (sub hP) with h | h
        · have := hL P (s1 P h).1 ((s1 P h).2.resolve_left (by simp))
          obtain ⟨Z, hZ, e⟩ := DworkFamily.R.rfl N n p L S c Fp.R op Ap Bp ρb p0 P hN hc0 cm tp gp this.2.1 this.2.2
          exact ⟨Z, fix_pow' hZ, e⟩
        · obtain ⟨-, hD, Z, hZ, e⟩ := t1 P h
          refine ⟨Z, hZ, fun g hs hm => ?_⟩
          have hmL : S.σ g ∈ Gal L := hD hm.1
          rw [Ap.adi g hmL, Bp.adi g hmL, hX0 g hs hmL, gp.hρ g hmL]
          exact congrArg DFunLike.coe (e _ hm.1)
      obtain ⟨k, hk⟩ := k2 _ this
      exact ⟨k, fun _ => hk⟩
    · exact ⟨1, fun h => absurd h hP⟩
  choose k₀ hk₀ using ref
  have hodd : Odd n := par.np.odd_of_ne_two par.n2
  obtain ⟨M, a, pb, gal, tr, ha, hd, hfix, hS⟩ := moretBaillyAdjointAction_holds img fi (kp L) S _ (Ap.Ad.prod Al.Ad) (Bp.Ad.prod Bl.Ad) K p0 Ss
    (Polynomial.X ^ N - Polynomial.C ⟨c, hc⟩) k₀ cm.tr hmax s2
    (by
      rw [eval_sub, eval_pow, eval_X, eval_C, zero_pow hN.ne', zero_sub, neg_ne_zero]
      exact fun h => hc0 (congrArg Subtype.val h)) Kn Ko Ki
    (fun h hh => by
      obtain ⟨-, -, -, a1, a2, a3, a4⟩ := Kp h hh
      simp [Prod.ext_iff, a1, a2, a3, a4])
    (fun k hk => by simp [Prod.ext_iff, adjoint_eq_one_of_isTargetRep gp k hk, adjoint_eq_one_of_isTargetRep gl k hk])
    (fun h => by
      obtain ⟨k, e1, e2, e3⟩ := k1 h
      exact ⟨k, e1, Prod.ext e2 e3⟩)
    (fun P hP => ⟨(hk₀ P hP).1, fun g h1 h2 => Prod.ext ((hk₀ P hP).2.2 g h1 h2).1 ((hk₀ P hP).2.2 g h1 h2).2⟩)
    (fun s hs => by
      obtain ⟨k, e1, -, e3⟩ := k2 {s} (reference_point_complex_conj_Fq Ap Bp p0 s hN hc0 f0 hodd hp2 cm tp gp gr.projFixedOutsideTransported jq hs)
      exact ⟨k, e1, fun g h1 h2 => Prod.ext (e3 g h1 h2).1 (e3 g h1 h2).2⟩)
  have hac : a ^ N ≠ c := by
    intro h; apply hd
    rw [map_sub, map_pow, aeval_X, aeval_C, h]
    exact sub_self c
  obtain ⟨η, cdp, isop, hη⟩ := out N n p L M S c a Fp.R op Ap Bp ρb pb hn cm gal.1 tr ha hac tp gp
    (fun g h1 h2 => congrArg Prod.fst (hfix g h1 h2))
  obtain ⟨η', cdl, isol, hη'⟩ := out N n l L M S c a Fl.R ol Al Bl _ pb hn cm gal.1 tr ha hac tl gl
    (fun g h1 h2 => congrArg Prod.snd (hfix g h1 h2))
  have s5 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P := by
    intro P' hP' h
    obtain ⟨P₁, h1, s, hs, rfl⟩ := s3 P' hP' (Or.inr h)
    obtain ⟨P, h2, t, ht, rfl⟩ := s4 P₁ (Finset.mem_union_left _ h1)
    exact ⟨P, h2, s * t, mul_mem hs ht, by rw [mul_smul]⟩
  have splM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc (kp L) P ≤ Gal M := by
    intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact (hS P hP s hs).1
  have setup : ∀ P ∈ Ss, ∀ s ∈ Gal (kp L), ∀ τ ∈ Dec (s • P), τ ∈ Gal (M ⊔ L) → ∃ w g g₂, S.σ w = s ∧
      Al.Ad w = Bl.Ad w ∧ MemPlaceDecompositionGroup pb g ∧ S.σ g = τ ∧ MemPlaceDecompositionGroup p0 g₂ ∧ S.σ g₂ = s⁻¹ * τ * s ∧ S.σ g₂ ∈ loc L P ∧
      S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ ∧ g⁻¹ * (w * g₂ * w⁻¹) ∈ K := by
    intro P hP s hs τ h1 h2
    obtain ⟨-, -, w, w1, w2, w3⟩ := hS P hP s hs
    have hτ : τ ∈ Gal (kp L) := gal_le cm.le (gal_sup h2).2
    obtain ⟨g, g1, g2⟩ := S.lift a pb τ hτ ((gal_sup h2).1 ⟨a, ha⟩)
    have hm : s⁻¹ * τ * s ∈ loc (kp L) P := ⟨dec_conj h1, (Gal (kp L)).mul_mem ((Gal (kp L)).mul_mem (inv_mem hs) hτ) hs⟩
    obtain ⟨g₂, e1, e2⟩ := S.lift 0 p0 _ hm.2 (map_zero _)
    have e3 : S.σ g = s * S.σ g₂ * s⁻¹ := by rw [g2, e2]; group
    refine ⟨w, g, g₂, w1, ?_, g1, g2, e1, e2, ?_, by rw [w1, e3], w3 g g₂ g1 e1 (e2 ▸ hm) e3⟩
    · have := congrArg Prod.snd w2
      simpa [(hk₀ P hP).2.1] using this
    · rw [e2]; exact ⟨hm.1, spl P hP hm⟩
  refine ⟨M, a, η, η', ⟨tr, gal, ha, by simp, fun P h h' => splM P h h', ?_, iso_tw _ _ _ X _ isol, isop, cdl, cdp,
    ?_, by simp⟩, ?_⟩
  · intro P' hP' h
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h
    exact good N P s a c hN (hmax P hP) (hS P hP s⁻¹ (inv_mem hs)).2.1 (hL _ hP' h).1
  · intro P' hP' h τ hτ
    have h' := h.resolve_left (by simp)
    obtain ⟨P, hP, s, hs, rfl⟩ := s5 P' hP' h'
    obtain ⟨w, g, g₂, w1, w2, g1, g2, e1, -, e3, e4, e5⟩ := setup P hP s hs τ hτ.1 hτ.2
    obtain ⟨w0, v1, v2⟩ := S.lift 0 p0 s hs (map_zero _)
    have := hη' g g1 (g2 ▸ hτ.2)
    rw [← g2]
    exact trl_holds n l L S Al (fun τ => X * red (Fl.R c 0) τ * X⁻¹) p0 K w w0 g g₂ _ hn cm hX (fun h hh => ⟨(Kp h hh).1, (Kp h hh).2.2.1⟩) v1
      (v2.trans w1.symm) (w2.trans (hBl w w0 v1 (v2.trans w1.symm))) e1 e3.2 e4 e5 this
  ·
    have hYn : ∀ g, ∀ h ∈ Gal Y, g * h * g⁻¹ ∈ Gal Y := fun g h hh => gY.2 g (AutomorphicTensorProduct.mem_Gal_bot g) h hh
    obtain ⟨Yb, b1, b2⟩ := big
    have hle : Gal L ≤ productWithNormalSubgroup (Gal (M ⊔ L)) (Gal Y) hYn := by
      refine gen_all par.np par.n2 hnp f0 hq1 hp1 (Gal L) (Gal (cyc N)) ρb τ rok.hom hτ ratρ ratτ Yb ?_ ?_ ?_ wc g₀ hg₀ hg₁ wy _ ?_
      · intro g hg
        obtain ⟨μ, hμ⟩ := b1 g hg
        exact ⟨μ, hμ⟩
      · intro A hA hd
        obtain ⟨g, hg, μ, hμ⟩ := b2 A hA hd
        exact ⟨g, hg.1, μ, hμ⟩
      · intro x hx y hy
        obtain ⟨j1, -, ox⟩ := hω x hx
        obtain ⟨j2, -, oy⟩ := hω y hy
        exact comm_cyc ox oy
      · intro g hg
        obtain ⟨P, hP, φ, hF, hφ⟩ := t2 g hg
        obtain ⟨P', hP', s, hs, rfl⟩ := s4 P (Finset.mem_union_right _ hP)
        have : (s • P').IsMaximal := (t1 _ hP).1
        have : FiniteDimensional ℚ L := cm.fd
        have : NumberField L := ⟨⟩
        have hφM : φ ∈ Gal M := (hS P' hP' s hs).1 ⟨frob_Dec hF, Gal_anti cm.le hF.1⟩
        exact ⟨φ, mem_Gal_sup.2 ⟨hφM, hF.1⟩, Gal_anti hYE hφ⟩
    exact fun g hg => hle hg
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.F
open PolarisedDeformation DworkFamily DworkFamily.R Fr

theorem residualMatchFq_of_chebotarev (cheb : TotallyRealModularity.ChebotarevDegreeOne₂) : ResidualMatchFq := by
  intro N n u p f l _ _ jp jl Jp Jl Fp Fl L c ρb Y hPar hpl hpN hlN hp1 hl1 hpn hp2 hG hFd hK0 hA hcm hc0 hRho hBig hg
    hnp hPl fY gY hLY
  have hp1' : ¬ p ≡ 1 [MOD n] := fun h => hpn (by simpa using h.pow f)
  obtain ⟨Z, hOk, hJ⟩ := rat om N n p L ρb hPar.np hPar.n2 hp1' hFd.1 hRho
  have hBig' : HasBigProjectiveRationalImage p L (fun g => Z * ρb g * Z⁻¹) := by
    obtain ⟨Y', b1, b2⟩ := hBig
    refine ⟨Z * Y', fun g hg => ?_, fun A hA hd => ?_⟩
    · obtain ⟨μ, hμ⟩ := b1 g hg
      refine ⟨μ, ?_⟩
      have e : (Z * Y')⁻¹ * (Z * ρb g * Z⁻¹) * (Z * Y') = Y'⁻¹ * ρb g * Y' := by group
      rw [e]
      exact hμ
    · obtain ⟨g, hg, μ, hμ⟩ := b2 A hA hd
      refine ⟨g, hg, μ, ?_⟩
      have e : Z * Y' * A * (Z * Y')⁻¹ = Z * (Y' * A * Y'⁻¹) * Z⁻¹ := by group
      rw [e]
      simp only [Units.val_mul] at hμ ⊢
      rw [hμ]
      simp only [Units.smul_def, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨Lp, τ, η, η', O, hd⟩ := residualMatchFqRationalPolarisation_of_chebotarev cheb N n u p f l jp jl Jp Jl Fp Fl L c (fun g => Z * ρb g * Z⁻¹) Y hJ hPar hpN hl1
    hpn hp2 hG hFd hK0 hA hcm hc0 hOk hBig' hg hnp
    (fun Q hQ hl => by
      obtain ⟨h1, h2, h3⟩ := hPl Q hQ hl
      refine ⟨h1, h2, fun g hg => ?_⟩
      obtain ⟨⟨a, ha⟩, hb⟩ := h3 g hg
      exact ⟨⟨a, P.sc_conj Z _ a ha⟩, hb⟩) fY gY hLY
  refine ⟨Lp, τ, η, η', { O with isoP := ?_ }, hd⟩
  obtain ⟨X, hX⟩ := O.isoP
  refine ⟨X * Z, fun h hh => ?_⟩
  rw [hX h hh, P.tw_conj]
  group
end DworkFamily.F

end
end
