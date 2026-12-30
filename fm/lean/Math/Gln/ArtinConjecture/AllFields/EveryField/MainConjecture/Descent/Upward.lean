import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Defs
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.GeneralLinearEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent
open Topology Sh.PatchedCuspForms
namespace Up
open scoped Pointwise
open SymplecticTransfer (IntegralGLSubgroup PrincipalCongruenceSubgroupGL qv unif)
open SymplecticTransfer.LB (cv fx action_mem_coinvariantsKer_of_conj)
open TameTaylorWilesSystems.ParahoricBlocks (dgU UpperUnipotentGroup₃ ns)
open LocalHarmonicAnalysis.Jac (glD tG ej)

theorem doubleCoset_eq_orbit {G : Type} [Group G] (J : Subgroup G) (g : G) : UnitaryTraceComparison.dc J g = MulAction.orbit J (g : G ⧸ J) := by
  ext c; constructor
  · rintro ⟨u, m, rfl⟩; exact ⟨⟨u, m⟩, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, u.2, rfl⟩

theorem ncard_doubleCoset_eq_relIndex {G : Type} [Group G] (J : Subgroup G) (g : G) : (UnitaryTraceComparison.dc J g).ncard = (MulAut.conj g • J).relIndex J := by
  rw [doubleCoset_eq_orbit, ← MulAction.index_stabilizer]
  refine congrArg Subgroup.index (Subgroup.ext fun j => ?_)
  change ((j.1 * g : G) : G ⧸ J) = g ↔ _
  rw [eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [mul_assoc]

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {v : AdelicSymplecticBasics.Pl K} {N r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) (AdelicSymplecticBasics.Fv K v)) V} {d : Fin N → (AdelicSymplecticBasics.Fv K v)ˣ} {y : V}

theorem mono_iff {μ : Fin N → ℤ} (h : ∀ i, ‖(d i).1‖ = qv v ^ (-μ i)) : (Monotone fun i => ‖(d i).1‖) ↔ Antitone μ := by
  simp only [Monotone, Antitone, h, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v), neg_le_neg_iff]

variable (d) in
theorem exists_exponent : ∃ μ : Fin N → ℤ, (∀ i, ‖(d i).1‖ = qv v ^ (-μ i)) ∧ ∃ k ∈ IntegralGLSubgroup v (Fin N), dgU d = tG v μ * k :=
  let ⟨μ, a, b⟩ := LocalHarmonicAnalysis.Jac.diag_val (v := v) (g := dgU d) fun _ _ => Matrix.diagonal_apply_ne _
  ⟨μ, by simpa only [TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_val, Matrix.diagonal_apply_eq] using a, _, b, by simp⟩

theorem conj_level {k} (m : k ∈ IntegralGLSubgroup v (Fin N)) : MulAut.conj k • PrincipalCongruenceSubgroupGL v (Fin N) r = PrincipalCongruenceSubgroupGL v (Fin N) r := by
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  exact ⟨fun h => by simpa [mul_assoc] using SymplecticTransfer.principalCongruenceSubgroupGL_conj m h, fun h => by simpa using SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem m) h⟩

theorem degree (pos : 0 < r) (h : Monotone fun i => ‖(d i).1‖) :
    (∏ i, (‖(d i).1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1)) ^ 2 * (UnitaryTraceComparison.dc (PrincipalCongruenceSubgroupGL v (Fin N) r) (dgU d)).ncard = 1 := by
  obtain ⟨μ, a, k, m, e⟩ := exists_exponent d
  have : ∏ i, (‖(d i).1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1) = SymplecticTransfer.δnh v μ := by
    rw [SymplecticTransfer.δnh, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [a, AutomorphicRepresentationsGL.Lc.zpow_cpow (SymplecticTransfer.residueCard_pos₃ v), Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le]
    congr 1; push_cast; ring
  rw [this, ncard_doubleCoset_eq_relIndex, e, map_mul, mul_smul, conj_level m, ← ncard_doubleCoset_eq_relIndex, ← UnitaryBaseChange.JacquetHeckeEigenvector.cocharElement_eq_torusElement, mul_comm]
  exact_mod_cast UnitaryBaseChange.JacquetHeckeEigenvector.cnt_GL ((mono_iff a).1 h) pos

variable (N v) in
theorem exists_long : ∃ w ∈ IntegralGLSubgroup v (Fin N), ∀ d : Fin N → (AdelicSymplecticBasics.Fv K v)ˣ, dgU d * w = w * Loc.diag fun i => d i.rev := by
  let w : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv K v) := .of fun i j => if i.rev = j then 1 else 0
  have e : w * w = 1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev (fun b _ h => by simp [w, h.symm]) (by simp)]; simp [w, Matrix.one_apply]
  refine ⟨⟨w, w, e, e⟩, SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by by_cases h : i.rev = j <;> simp [w, h], ?_⟩, fun d => Units.ext (Matrix.ext fun i j => ?_)⟩
  · have : ‖w.det‖ * ‖w.det‖ = 1 := by rw [← norm_mul, ← Matrix.det_mul, e]; simp
    change ‖w.det‖ = 1
    nlinarith [norm_nonneg w.det]
  change (Matrix.diagonal (fun i => (d i).1) * w) i j = (w * Matrix.diagonal fun i : Fin N => (d i.rev).1) i j
  obtain rfl | h := eq_or_ne i.rev j <;> simp [*, w]

section
variable (sm : SymplecticTransfer.Smooth π) (pos : 0 < r) (fix : y ∈ fx π (PrincipalCongruenceSubgroupGL v (Fin N) r)) {χ : (Fin N → (AdelicSymplecticBasics.Fv K v)ˣ) →* ℂˣ}
  (h : ∀ d : Fin N → (AdelicSymplecticBasics.Fv K v)ˣ, (Monotone fun i => ‖(d i).1‖) → (χ d).1 • y - π (dgU d) y ∈ cv π (PrincipalCongruenceSubgroupGL v (Fin N) r))
include sm pos fix h

theorem eig_dom (m : Monotone fun i => ‖(d i).1‖) : (χ d).1 • y - π (dgU d) y ∈ cv π (UpperUnipotentGroup₃ v N) := by
  obtain ⟨μ, a, k, hk, e⟩ := exists_exponent d
  rw [← LocalHarmonicAnalysis.Jac.ej_eq_of_mem_fx_of_sub_mem_cv sm (SymplecticTransfer.principalCongruenceSubgroupGL_compact r) (Submodule.smul_mem _ _ fix) (h d m)]
  refine SymplecticTransfer.LB.cv_mono inf_le_right (LocalHarmonicAnalysis.Jac.ej_sub_mem_cv_of_orbit_subset sm _ inf_le_left _ fun j hj => ?_)
  obtain ⟨u, hu, c⟩ := UnitaryBaseChange.JacquetHeckeEigenvector.factorisation_principalCongruenceSubgroupGL pos μ j hj
  refine ⟨u, ⟨hu.1, SymplecticTransfer.mem_unipotentRadicalGL.2 fun i l le => SymplecticTransfer.mem_unipotentRadicalGL.1 hu.2 i l ((mono_iff a).1 m (not_lt.1 fun lt => ?_))⟩, ?_⟩
  · have := TameTaylorWilesSystems.ParahoricBlocks.ns_add_one_le_of_lt lt; omega
  conv_rhs => rw [← fix _ (SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem hk) c)]
  simp [e]

theorem eig_all (d) : (χ d).1 • y - π (dgU d) y ∈ cv π (UpperUnipotentGroup₃ v N) := by
  obtain ⟨μ, a, -⟩ := exists_exponent d
  obtain ⟨k, hk⟩ := Finite.exists_le fun x : Fin N × Fin N => (μ x.2 - μ x.1).toNat
  obtain ⟨e, b⟩ : ∃ e : Fin N → (AdelicSymplecticBasics.Fv K v)ˣ, ∀ i, ‖(e i).1‖ = qv v ^ (-(k • ns N) i) := ⟨fun i => unif v ^ (k • ns N) i, fun i => by rw [SymplecticTransfer.norm_unif_zpow]⟩
  have h₁ := TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_apply_mem_coinvariantKernel d (eig_dom sm pos fix h ((mono_iff b).2 (TameTaylorWilesSystems.ParahoricBlocks.nsmul_ns_antitone k)))
  have h₂ := eig_dom sm pos fix h (d := d * e) ((mono_iff (μ := fun i => μ i + (k • ns N) i) fun i => by
    rw [Pi.mul_apply, Units.val_mul, norm_mul, a, b, neg_add, zpow_add₀ (SymplecticTransfer.residueCard_pos₃ v).ne']).2 (antitone_iff_forall_lt.2 fun i j lt => by
      have : μ j - μ i ≤ k := Int.toNat_le.1 (hk (i, j))
      simp only [Pi.smul_apply, Int.nsmul_eq_mul]
      nlinarith [TameTaylorWilesSystems.ParahoricBlocks.ns_add_one_le_of_lt lt]))
  rw [← Submodule.smul_mem_iff _ (χ e).ne_zero]
  convert sub_mem h₂ h₁ using 1
  simp only [TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mul, map_mul, map_sub, map_smul, Module.End.mul_apply, Units.val_mul]
  module

theorem eq_zero (m : y ∈ cv π (UpperUnipotentGroup₃ v N)) : y = 0 := by
  obtain ⟨C, le, c, m⟩ := ((glD v (Fin N)).exh (AddSubgroup.mem_top (ns N))).cv m
  obtain ⟨k, hk⟩ := (glD v (Fin N)).shrink c le pos
  have z : π ((glD v (Fin N)).t (k • ns N)) y ∈ cv π (PrincipalCongruenceSubgroupGL v (Fin N) r) := action_mem_coinvariantsKer_of_conj (fun u hu => hk _ (AddSubgroup.mem_top _) ((glD v (Fin N)).gap_nsmul _ k) u hu) m
  rw [UnitaryBaseChange.JacquetHeckeEigenvector.t_D, show tG v (k • ns N) = dgU fun i => unif v ^ (k • ns N) i from Units.ext rfl] at z
  have := (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 ((Submodule.sub_mem_iff_left _ z).1
    (h _ ((mono_iff (μ := k • ns N) fun i => by rw [SymplecticTransfer.norm_unif_zpow]).2 (TameTaylorWilesSystems.ParahoricBlocks.nsmul_ns_antitone k))))
  exact (LocalHarmonicAnalysis.Jac.ej_eq_self_of_mem_fx sm (SymplecticTransfer.principalCongruenceSubgroupGL_compact r) fix).symm.trans (LocalHarmonicAnalysis.Jac.ej_eq_zero_of_mem_cv sm _ this)

theorem exists_functional (irr : SymplecticTransfer.Irred π) (ne : y ≠ 0) :
    ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u ∈ UpperUnipotentGroup₃ v N, ∀ z, l (π u z) = l z) ∧ ∀ d z, l (π (dgU d) z) = χ d * l z := by
  let D := glD v (Fin N)
  have m : ns N ∈ D.Λ := trivial
  choose t ht using fun l : D.L (ns N) => TameTaylorWilesSystems.ParahoricBlocks.exists_localDiagonal_of_mem_levi (v := v) (a := N) (g := l.1) l.2
  obtain ⟨f, f0, hf⟩ := TameTaylorWilesSystems.ParahoricBlocks.eig_fun (D.jac π (ns N)) (D.jac_adm (D.irr_adm sm irr) m)
    (fun a b => Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, ht a, ht b, ← TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mul, ← TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_mul, mul_comm]))
    ((D.levi _ m).J_open r) ((D.levi _ m).J_cpt r) (w := Submodule.Quotient.mk y) (fun e => ne (eq_zero sm pos fix h ((Submodule.Quotient.mk_eq_zero _).1 e)))
    (D.fixedVectors_map_le_jacquet m ⟨y, fix, rfl⟩) (fun l => χ (t l)) fun l => by
      rw [LocalHarmonicAnalysis.Jac.JD.jac_mk, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, ht l]
      exact eig_all sm pos fix h _
  refine ⟨f ∘ₗ (cv π (D.U (ns N))).mkQ, fun e => f0 (Submodule.linearMap_qext _ e), fun u hu z => congrArg f ((Submodule.Quotient.eq _).2 (SymplecticTransfer.LB.action_sub_mem_coinvariantsKer hu z)), fun d z => ?_⟩
  have hl : dgU d ∈ D.L (ns N) := LocalHarmonicAnalysis.Jac.mem_weightLeviGL.2 fun i k c => Matrix.diagonal_apply_ne _ (mt (congrArg _) c)
  have := hf ⟨_, hl⟩ (Submodule.Quotient.mk z)
  rwa [LocalHarmonicAnalysis.Jac.JD.jac_mk, ← TameTaylorWilesSystems.ParahoricBlocks.localDiagonal_inj (ht ⟨_, hl⟩)] at this
end

theorem functional_of_hasChr (sm : SymplecticTransfer.Smooth π) (irr : SymplecticTransfer.Irred π) {ξ} (h : HasChr π ξ) (χ : (Fin N → (AdelicSymplecticBasics.Fv K v)ˣ) →* ℂˣ)
    (hχ : ∀ d, (χ d).1 = (∏ i, (‖(d i).1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1)) ^ 2 * ∏ i : Fin N, ξ i.rev (d i)) :
    ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u ∈ UpperUnipotentGroup₃ v N, ∀ z, l (π u z) = l z) ∧ ∀ d z, l (π (dgU d) z) = χ d * l z := by
  obtain ⟨r, pos, y, ne, fix, h⟩ := h
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at fix h
  obtain ⟨w, m, hw⟩ := exists_long v N
  refine exists_functional (y := π w y) sm pos (fun j hj => ?_) (fun d mo => ?_) irr (mt LocalHarmonicAnalysis.Jac.pi_eq_zero.1 ne)
  · simpa using congrArg (π w) (fix _ (SymplecticTransfer.principalCongruenceSubgroupGL_conj (inv_mem m) hj))
  specialize h ⟨fun i => d i.rev, mo.comp_antitone Fin.rev_anti⟩
  specialize hw d
  dsimp only at h
  generalize Loc.diag (fun i : Fin N => d i.rev) = t at h hw
  have fin := UnitaryTraceComparison.Spec.doubleCoset_finite_of_isOpen_of_isCompact (SymplecticTransfer.principalCongruenceSubgroupGL_open r) (SymplecticTransfer.principalCongruenceSubgroupGL_compact r) t
  have e : UnitaryBaseChange.JacquetHeckeEigenvector.DoubleCosetOperator₆ π _ t fin y = (∏ i : Fin N, ξ i.rev (d i)) • y := by
    rw [ArithmeticGroupCohomology.dbl, ← doubleCoset_eq_orbit, finsum_mem_eq_finite_toFinset_sum _ fin, ← Equiv.prod_comp Fin.revPerm] at h
    simpa [UnitaryBaseChange.JacquetHeckeEigenvector.DoubleCosetOperator₆] using h
  have deg := degree pos mo
  rw [ncard_doubleCoset_eq_relIndex, eq_mul_inv_of_mul_eq hw, map_mul, mul_smul, conj_level (inv_mem m), map_mul, mul_smul] at deg
  nth_rw 2 [← conj_level m] at deg
  rw [Subgroup.relIndex_pointwise_smul, ← ncard_doubleCoset_eq_relIndex] at deg
  have := Submodule.smul_mem _ ((∏ i, (‖(d i).1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1)) ^ 2)
    (UnitaryBaseChange.JacquetHeckeEigenvector.HL_sub_ncard_smul_mem_cv (π := π) (U := PrincipalCongruenceSubgroupGL v (Fin N) r) (fun j hj => ⟨j, ⟨hj, hj⟩, by simp⟩) fin fix)
  rw [e, smul_sub, smul_smul, smul_smul, deg, one_smul, ← hχ] at this
  rw [← SymplecticTransfer.LB.pi_mul, hw, SymplecticTransfer.LB.pi_mul, ← map_smul, ← map_sub]
  exact action_mem_coinvariantsKer_of_conj (fun _ => SymplecticTransfer.principalCongruenceSubgroupGL_conj m) this

theorem supp_of_hasChr {x : WeilDeligneTheory.Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) x.v)} (g : ρ.Good) {ξ : Fin N → (AdelicSymplecticBasics.Fv x.k x.v)ˣ →* ℂ} (sm : ∀ i, ∀ᶠ u in 𝓝 1, ξ i u = 1) (h : HasChr ρ.π ξ) :
    ∃ χ : Fin N → BaseChangeAndInduction.Chr x, (∀ i, Continuous (χ i)) ∧ (∀ i u, (χ i u).1 = ξ i.rev u * (‖u.1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1)) ∧
      LocalHarmonicAnalysis.LinkedSegments.supp (LocalHarmonicAnalysis.LinkedSegments.cl ρ) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (χ i) := by
  obtain ⟨χ, e⟩ : ∃ χ : Fin N → BaseChangeAndInduction.Chr x, ∀ i u, (χ i u).1 = ξ i.rev u * (‖u.1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1) :=
    ⟨fun i => (ξ i.rev).toHomUnits * TameTaylorWilesSystems.ParahoricBlocks.nh x.v (((N : ℂ) - 1) / 2 - i.1), fun _ _ => rfl⟩
  have c (i) : Continuous (χ i) := by
    simp only [Units.isEmbedding_val₀.continuous_iff, Function.comp_def, e]
    exact (continuous_of_continuousAt_one (ξ i.rev) (Filter.EventuallyEq.continuousAt (sm _))).mul
      ((Complex.continuous_ofReal.comp Units.continuous_val.norm).cpow continuous_const fun u => Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 u.ne_zero))
  obtain ⟨l, l0, l1, l2⟩ := functional_of_hasChr g.1 g.2 h (.mk' (fun d => ∏ i, (χ i * TameTaylorWilesSystems.ParahoricBlocks.nh x.v (((N : ℂ) - 1) / 2 - i.1)) (d i)) fun a b => by
      simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]) fun d => by
    simp only [MonoidHom.mk'_apply, Units.coe_prod, MonoidHom.mul_apply, Units.val_mul, e, TameTaylorWilesSystems.ParahoricBlocks.normCharacter_val, Finset.prod_mul_distrib]
    ring
  refine ⟨χ, c, e, TameTaylorWilesSystems.ParahoricBlocks.supp_of_subquotient_principalSeries g χ c (TameTaylorWilesSystems.ParahoricBlocks.subquotient_principalSeries_of_eigenfunctional g χ l l0 l1 fun d z => (l2 d z).trans ?_)⟩
  rw [MonoidHom.mk'_apply]
  refine congrArg (fun u : ℂˣ => u.1 * l z) (Finset.prod_congr rfl fun i _ => ?_)
  exact congrArg (fun s => (χ i * TameTaylorWilesSystems.ParahoricBlocks.nh x.v s) (d i)) (AutomorphicRepresentationsGL.Lc.rho_borel i).symm

theorem paramCharacter_eq_sum_of_hasCharacter {x : WeilDeligneTheory.Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) x.v)} (g : ρ.Good) {ξ : Fin N → (AdelicSymplecticBasics.Fv x.k x.v)ˣ →* ℂ} (sm : ∀ i, ∀ᶠ u in 𝓝 1, ξ i u = 1) (h : HasChr ρ.π ξ) (w : x.W) :
    WeilDeligneTheory.chP x (AutomorphicRepresentationsGL.rec' x _ ρ) w = ∑ i : Fin N, ξ i.rev (WeilDeligneTheory.weilReciprocityMap x w) * (‖(WeilDeligneTheory.weilReciprocityMap x w).1‖ : ℂ) ^ (((N : ℂ) - 1) / 2 - i.1) := by
  obtain ⟨χ, c, e, s⟩ := supp_of_hasChr g sm h
  have S := LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal
  rw [LocalLanglandsCorrespondence.recs.paramChar_rec_eq_sum_support S g, s, Multiset.map_map, ← Finset.sum_eq_multiset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ S (S x).choose_spec (c i), WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_coe, e]

end Up
open ArtinSoluble (QPlace GQ)
open ArtinSoluble.Z.PadicHeckeCharacter (pt recip)
open ArtinSoluble.C.Zeta (pl)
variable {n : ℕ} {K : CharactersWithLocalConditions.Fld} [NumberField K] {π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1))} {P : QPlace} {ξ : Fin (n + 1) → (AdelicSymplecticBasics.Fv K (pl K P))ˣ →* ℂ}

theorem tr_of_hasChr (sm : ∀ i, ∀ᶠ u in 𝓝 1, ξ i u = 1) (h : HasChr (π.loc (pl K P)).π ξ) (w) : tr π P w = ∑ i, mu ξ i (recip K P w) := by
  have : WeilDeligneTheory.chP (pt K P) (AutomorphicRepresentationsGL.Cusp.par (pt K P) π) w = ∑ i : Fin (n + 1), ξ i.rev (recip K P w) * (‖(recip K P w).1‖ : ℂ) ^ ((((n + 1 : ℕ) : ℂ) - 1) / 2 - i.1) :=
    Up.paramCharacter_eq_sum_of_hasCharacter (x := pt K P) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π (pl K P)) sm h w
  rw [tr, this, Finset.sum_mul]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  rw [mul_assoc, ← Complex.cpow_add _ _ (by simp), show (((n + 1 : ℕ) : ℂ) - 1) / 2 - i.1 + -n / 2 = -i.1 by push_cast; ring, Complex.cpow_neg, Complex.cpow_natCast,
    mu, Fin.revPerm_apply, Fin.rev_rev, div_eq_mul_inv]

end ArtinAllFields.EF.MC.TupleDescent
