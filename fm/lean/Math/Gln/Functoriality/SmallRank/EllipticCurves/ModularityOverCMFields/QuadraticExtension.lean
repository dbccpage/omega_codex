import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open AutomorphicRepresentationsGL (incl CP RP)
open PolarisedDeformation (pt)
open GaloisComparison (qq)
open TotallyRealModularity (pl)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.UnramifiedQuadraticCMExtension
structure IsUnramifiedQuadraticExtension (K M : Fld) : Prop extends EllipticTateModule.IsQuadraticExtensionFld K M where
  unr : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal M
variable {K M : Fld} (cm : IsUnramifiedQuadraticExtension K M)
include cm
lemma mul_iff {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) : a * b ∈ Gal M ↔ (a ∈ Gal M ↔ b ∈ Gal M) := by
  by_cases h : a ∈ Gal M
  · simp [h, mul_mem_cancel_left h]
  · by_cases h' : b ∈ Gal M
    · simp [h, h', mul_mem_cancel_right h']
    · simp [h, h', cm.two a ha b hb h h']
lemma conj_mem_gal_iff₃ {s x : G} (hs : s ∈ Gal K) (hx : x ∈ Gal K) : s⁻¹ * x * s ∈ Gal M ↔ x ∈ Gal M := by
  rw [mul_iff cm (mul_mem (inv_mem hs) hx) hs, mul_iff cm (inv_mem hs) hx, inv_mem_iff]; tauto
variable [NumberField K] [NumberField M]
variable {P : Ideal Zb} {φ : G}
lemma frob_spl (hP : P.IsMaximal) (h : IsFrob K P φ) (m : φ ∈ Gal M) : qq M P = qq K P ^ 1 ∧ IsFrob M P φ := by
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w : φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨WeilDeligneTheory.mem_weilGroup_of_isFrob h, m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_frob h] at d
  obtain rfl : f = 1 := by exact_mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) d.symm
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by simpa using d.symm)⟩
lemma frob_in (hP : P.IsMaximal) (h : IsFrob K P φ) (m : φ ∉ Gal M) : qq M P = qq K P ^ 2 ∧ IsFrob M P (φ * φ) := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ cm.le P
  have w0 := WeilDeligneTheory.mem_weilGroup_of_isFrob h
  have w : φ * φ ∈ WeilDeligneTheory.WW M P := WeilDeligneTheory.weilGroup_eq_inf_gal (P := P) cm.le ▸ Subgroup.mem_inf.2 ⟨mul_mem w0 w0, cm.two _ h.1 _ h.1 m m⟩
  have d := WeilDeligneTheory.deg_sub cm.le hf w
  rw [WeilDeligneTheory.deg_mul w0 w0, WeilDeligneTheory.deg_frob h] at d
  have f1 : f ≠ 1 := by
    rintro rfl
    obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob M P
    have d' := WeilDeligneTheory.deg_sub cm.le hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)
    rw [WeilDeligneTheory.deg_frob hψ] at d'
    have := cm.unr P hP (WeilDeligneTheory.frob_dec h (WeilDeligneTheory.weilGroup_le_of_le cm.le (WeilDeligneTheory.mem_weilGroup_of_isFrob hψ)))
    rw [d', mul_mem_cancel_right hψ.1] at this
    exact m (by simpa using this)
  obtain rfl : f = 2 := ((Nat.dvd_prime Nat.prime_two).1 (Int.natCast_dvd_natCast.1 ⟨_, d⟩)).resolve_left f1
  exact ⟨hf, (WeilDeligneTheory.deg_eq_one w).1 (by push_cast at d; omega)⟩
section
variable [Algebra K M] (inc : RamanujanSelberg.Inc K M)
include inc
lemma place_under_eq (hP : P.IsMaximal) : (pl M P hP).under (𝓞 K) = (pl K P hP) := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 K) (B := 𝓞 M) P)
lemma ram_one (w : AutomorphicTensorProduct.Pl M) : w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have : IsScalarTower K M Qb := IsScalarTower.of_algebraMap_eq fun a => (inc a).symm
  have := (WeilDeligneTheory.ptV M w).max
  rw [← show (WeilDeligneTheory.ptV M w).P.under (𝓞 M) = w.asIdeal from (WeilDeligneTheory.ptV M w).ov, WeilDeligneTheory.ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]
  exact Subgroup.relIndex_eq_one.2 (cm.unr _ this)
lemma inertiaDeg_of_residueCard_eq_pow₂ (hP : P.IsMaximal) {f : ℕ} (hf : qq M P = qq K P ^ f) : (pl M P hP).asIdeal.inertiaDeg (𝓞 K) = f := by
  have : (pl M P hP).asIdeal.LiesOver (pl K P hP).asIdeal := ⟨by rw [← place_under_eq cm inc hP]; rfl⟩
  have := (pl M P hP).isPrime
  have e := Ideal.absNorm_pow_inertiaDeg (pl K P hP).asIdeal (pl M P hP).asIdeal
  exact Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ K P) (e.trans hf)
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma over_fin (hP : P.IsMaximal) : {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = (pl K P hP)} =
    {(pl M _ (LocalLiftingRing.smul_max (σ 0)⁻¹ hP)), (pl M _ (LocalLiftingRing.smul_max (σ 1)⁻¹ hP))} := by
  have a : ∀ j, (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)).under (𝓞 K) = (pl K P hP) := fun j =>
    (place_under_eq cm inc _).trans ((TotallyRealModularity.Se.place_eq_iff_same _ _).2 ⟨_, inv_mem (h1 j), rfl⟩).symm
  ext w
  refine ⟨fun hw => ?_, by rintro (rfl | rfl) <;> exact a _⟩
  have e : (pl M _ (WeilDeligneTheory.ptV M w).max) = w := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV M w).ov
  obtain ⟨g, hg, e'⟩ := (TotallyRealModularity.Se.place_eq_iff_same hP (WeilDeligneTheory.ptV M w).max).1 (by rw [← place_under_eq cm inc (WeilDeligneTheory.ptV M w).max, e]; exact hw.symm)
  obtain ⟨j, hj, -⟩ := h2 _ (inv_mem hg)
  have : w = (pl M _ (LocalLiftingRing.smul_max (σ j)⁻¹ hP)) := e.symm.trans ((TotallyRealModularity.Se.place_eq_iff_same _ _).2 ⟨_, hj, by rw [e', smul_smul]; simp⟩)
  fin_cases j
  · exact .inl this
  · exact .inr this
end
variable {σ : Fin 2 → G} (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
include h1 h2
lemma ent_iff {x : G} (hx : x ∈ Gal K) (i j) : (σ i)⁻¹ * x * σ j ∈ Gal M ↔ (x ∈ Gal M ↔ i = j) := by
  have c : (σ i)⁻¹ * σ j ∈ Gal M ↔ i = j := ⟨fun h => (h2 _ (h1 j)).unique h (by simp), by rintro rfl; simp⟩
  rw [← c, mul_iff cm (mul_mem (inv_mem (h1 i)) hx) (h1 j), mul_iff cm (inv_mem (h1 i)) hx,
    mul_iff cm (inv_mem (h1 i)) (h1 j)]
  tauto
lemma same_iff (hP : P.IsMaximal) (h : IsFrob K P φ) : Same M ((σ 0)⁻¹ • P) ((σ 1)⁻¹ • P) ↔ φ ∉ Gal M := by
  refine ⟨fun ⟨g, hg, e⟩ m => ?_, fun m => ⟨_, (ent_iff cm h1 h2 h.1 1 0).2 (by simp [m]), ?_⟩⟩
  · have k : σ 1 * g * (σ 0)⁻¹ ∈ Gal K := mul_mem (mul_mem (h1 1) (Gal_anti cm.le hg)) (inv_mem (h1 0))
    have := (ent_iff cm h1 h2 k 1 0).1 (by simpa [mul_assoc] using hg)
    refine absurd (this.1 (ClassFieldsTheory.R.loc_le_Gal cm.le h m (cm.unr P hP) ⟨?_, k⟩)) (by decide)
    show _ • P = P
    rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  · rw [smul_smul, mul_inv_cancel_right, mul_smul, show φ • P = P from (WeilDeligneTheory.frob_loc h).1]
end ModularityOverCMFields.UnramifiedQuadraticCMExtension
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl CP RP Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly c1)
open GaloisComparison (qq)
open TotallyRealModularity (pl hs hp2)
open TotallyRealModularity.Se (chi_val l_smul nthRoots_one_eq_singleton exists_nthRoots_two_eq_pair charpoly_two_eq_of_trace_det place_eq_iff_same)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.UnramifiedQuadraticCMExtension
variable {K M : Fld} [NumberField K] [NumberField M]
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {σ : Fin 2 → G} {T : Rep 2 (Ol l)} {P : Ideal Zb} {φ : G}
lemma cu (D : IsDihedralCMDatum K M θ σ T) : IsUnramifiedQuadraticExtension K M := { D.qd with unr := D.ur }
lemma ind_val (D : IsDihedralCMDatum K M θ σ T) {g : G} (hg : g ∈ Gal K) (i j) : (gen T g).val i j =
    if (g ∈ Gal M ↔ i = j) then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := by
  refine (congrArg Subtype.val (D.ind g hg i j)).trans ?_
  rw [ent_iff (cu D) D.cos.1 D.cos.2 hg]
  split_ifs <;> rfl
lemma unram (D : IsDihedralCMDatum K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) : Unram K P T := fun g hg => by
  have m := D.ur P hP hg
  refine Units.ext (Matrix.ext fun i j => (D.ind g hg.2 i j).trans ?_)
  rw [ent_iff (cu D) D.cos.1 D.cos.2 hg.2]
  by_cases e : i = j
  · subst e
    rw [D.unr _ (LocalLiftingRing.smul_max (σ i)⁻¹ hP) (l_smul hl _) _ ⟨fun a => ?_, (conj_mem_gal_iff₃ (cu D) (D.cos.1 i) hg.2).2 m⟩]
    · simp [m]
    · have := Ideal.smul_mem_pointwise_smul_iff (a := (σ i)⁻¹) |>.2 (hg.1 (σ i • a))
      simpa [mul_smul, smul_sub] using this
  · simp [m, e]
lemma ind_hom (D : IsDihedralCMDatum K M θ σ T) : IsHom (Gal K) T := fun a ha b hb => by
  have hθ := PolarisedDeformation.hf.c1_hom D.rep
  obtain ⟨h1, h2⟩ := D.cos
  refine Units.ext (Matrix.ext fun i j => ?_)
  have sa : (σ i)⁻¹ * a ∈ Gal K := mul_mem (inv_mem (h1 i)) ha
  obtain ⟨k, hk, un⟩ := h2 (a⁻¹ * σ i) (mul_mem (inv_mem ha) (h1 i))
  have hu : (σ i)⁻¹ * a * σ k ∈ Gal M := by
    have := inv_mem hk
    simpa [mul_assoc] using this
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [D.ind _ (mul_mem ha hb), D.ind _ ha, D.ind _ hb, if_pos hu]
    have e : (σ i)⁻¹ * (a * b) * σ j = ((σ i)⁻¹ * a * σ k) * ((σ k)⁻¹ * b * σ j) := by group
    by_cases y : (σ k)⁻¹ * b * σ j ∈ Gal M
    · rw [if_pos y, e, if_pos (mul_mem hu y), hθ _ hu _ y, Units.val_mul]
    · rw [if_neg y, e, if_neg (fun m => y ((mul_mem_cancel_left hu).1 m)), mul_zero]
  · intro k' _ n
    rw [D.ind _ ha, if_neg, zero_mul]
    intro m
    exact n (un k' (by simpa [mul_assoc] using inv_mem m))
  · simp
lemma ind_rep (D : IsDihedralCMDatum K M θ σ T) : IsRep (Gal K) T := by
  have := D.qd.fd
  have cθ := PolarisedDeformation.hf.c1_cont D.rep
  refine ⟨ind_hom D, continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_⟩
  have ig : ∀ g ∈ Gal K, (gen T g).val i j =
      if (σ i)⁻¹ * g * σ j ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := fun g hg =>
    (congrArg Subtype.val (D.ind g hg i j)).trans (by split_ifs <;> rfl)
  refine ContinuousOn.congr (fun g₀ _ => ContinuousAt.continuousWithinAt ?_) ig
  have cc : Continuous fun g : G => (σ i)⁻¹ * g * σ j := by fun_prop
  by_cases hm : (σ i)⁻¹ * g₀ * σ j ∈ Gal M
  · have n := (isOpen_Gal M).mem_nhds hm
    refine (ContinuousAt.comp (f := fun g : G => (σ i)⁻¹ * g * σ j) (cθ.continuousAt n)
      cc.continuousAt).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_pos hg).symm
  · have n := (isClosed_Gal M).isOpen_compl.mem_nhds hm
    refine (continuousAt_const (y := (0 : Ql l))).congr ?_
    filter_upwards [cc.continuousAt.preimage_mem_nhds n] with g hg
    exact (if_neg hg).symm
theorem frob (D : IsDihedralCMDatum K M θ σ T) [Algebra K M] (inc : RamanujanSelberg.Inc K M) {χ : Cusp M (Fin 1)}
    (hχ : ∀ P hP, Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP))) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (h : IsFrob K P φ) : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P)
      (∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = pl K P hP}, (RamanujanSelberg.satR χ w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))) := by
  have cm := cu D
  obtain ⟨h1, h2⟩ := D.cos
  have mx := fun j => LocalLiftingRing.smul_max (σ j)⁻¹ hP
  have fr := fun j => ClassFieldsTheory.A.frob_conj h (h1 j)
  have q : ∀ j, qq K ((σ j)⁻¹ • P) = qq K P := fun j => by
    rw [qq, qq, ← Same.under ⟨_, inv_mem (h1 j), rfl⟩]
  have cv := fun j {ψ} (hψ : IsFrob M ((σ j)⁻¹ • P) ψ) =>
    chi_val (mx j) (hχ _ (mx j)).1 ((hχ _ (mx j)).2 (l_smul hl _)) hψ
  have v := ind_val D (inv_mem h.1)
  rw [over_fin cm inc h1 h2 hP]
  by_cases m : φ ∈ Gal M
  · have s := fun j => frob_spl cm (mx j) (fr j) ((conj_mem_gal_iff₃ cm (h1 j) h.1).2 m)
    choose b e1 e2 using fun j => cv j (s j).2
    have e3 : ∀ j, ι ((gen T φ⁻¹).val j j) = (√(qq K P) : ℝ) * b j := fun j => by
      have := e2 j
      rw [(s j).1, q, pow_one] at this
      simpa [v, m, mul_assoc] using this
    rw [finsum_mem_pair fun e => (same_iff cm h1 h2 hP h).1 ((place_eq_iff_same _ _).1 e) m, inertiaDeg_of_residueCard_eq_pow₂ cm inc _ (s 0).1,
      inertiaDeg_of_residueCard_eq_pow₂ cm inc _ (s 1).1, e1, e1, Multiset.singleton_bind, Multiset.singleton_bind, nthRoots_one_eq_singleton, nthRoots_one_eq_singleton]
    exact charpoly_two_eq_of_trace_det ι _ (by rw [e3, e3]) (by rw [e3, e3, v 0 1]; simp [m])
  · have s := frob_in cm (mx 0) (fr 0) (mt (conj_mem_gal_iff₃ cm (h1 0) h.1).1 m)
    obtain ⟨b, e1, e2⟩ := cv 0 s.2
    obtain ⟨r, rfl, er⟩ := exists_nthRoots_two_eq_pair b
    rw [← (place_eq_iff_same (mx 0) (mx 1)).2 ((same_iff cm h1 h2 hP h).2 m), Set.pair_eq_singleton, finsum_mem_singleton,
      inertiaDeg_of_residueCard_eq_pow₂ cm inc _ s.1, e1, Multiset.singleton_bind, er]
    refine charpoly_two_eq_of_trace_det ι _ (by simp [v, m]) ?_
    have a := fun i j (n : i ≠ j) => (ent_iff cm h1 h2 (inv_mem h.1) i j).2 (by simp [m, n])
    rw [show ((σ 0)⁻¹ * φ * σ 0 * ((σ 0)⁻¹ * φ * σ 0))⁻¹ = ((σ 0)⁻¹ * φ⁻¹ * σ 1) * ((σ 1)⁻¹ * φ⁻¹ * σ 0) by group,
      PolarisedDeformation.hf.c1_hom D.rep _ (a 0 1 (by decide)) _ (a 1 0 (by decide)), s.1, q, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)] at e2
    have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp only [v, inv_mem_iff, m, false_iff, not_true, if_false, map_zero, zero_ne_one, one_ne_zero, if_true]
    simp only [Units.val_mul, MulMemClass.coe_mul, map_mul, Complex.ofReal_natCast] at e2
    linear_combination -e2 + r * r * sq
lemma prod_one (D : IsDihedralCMDatum K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : IsFrob K P φ) {s : Multiset ℂ}
    (c : s.card = 2) (e : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := D.det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen T φ⁻¹).val.det = qq K P := by linear_combination (qq K P : Ql l) * d + (gen T φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq
end ModularityOverCMFields.UnramifiedQuadraticCMExtension
end
end
section
open NumberField Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.UnramifiedQuadraticCMExtension
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open PolarisedDeformation (c1 UnramifiedWithFrobeniusCharpoly Sph pt)
open PolarisedDeformation.quotientKrullDim
open TotallyRealModularity (hp2)
open TotallyRealModularity.Ch (hf hf_apply_iE hf_norm hf_unr hf_unif weight_zero_or_one_and_add_conj_eq_one unr_off frob_eta)
variable {l : ℕ} [Fact l.Prime] {F M : Fld} [NumberField M]
theorem chr (ι : Ql l ≃+* ℂ) {θ σ} {T : Rep 2 (Ol l)} (D : IsDihedralCMDatum F M θ σ T) :
    ∃ χ : Cusp M (Fin 1), χ.Unitary ∧ (∀ w, χ.parC w = {(1, 0)} ∨ χ.parC w = {(-1, 0)}) ∧
      ∀ P hP, Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP)) := by
  obtain ⟨w, h1, h2, -, hd⟩ := D.ht
  obtain ⟨η, a, ν, hc, hwt, hν, he⟩ := setup ι θ D.rep fun P hP hl => ⟨_, (hd P hP hl).2⟩
  have al := LocalCoefficients.alg_of_wt hwt
  have W := weight_zero_or_one_and_add_conj_eq_one hν he h1 h2 fun P hP hl => (hd P hP hl).2
  have un : ∀ P (hP : P.IsMaximal), η.Unr (AutomorphicRepresentationsGL.ptk M P hP).v := fun P hP => by
    by_cases hl : (l : Zb) ∈ P
    · exact unr_of_cris hν he hP hl (hd P hP hl).1
    · exact unr_off hc hP hl (D.unr P hP hl)
  refine ⟨(hf η).cusp, Hecke.unitary_of _ (hf_norm al fun τ => (W τ).2), fun v => ?_, fun P hP => ⟨?_, fun hl => ?_⟩⟩
  · have p := (hf η).complexParam_cusp_eq LocalCoefficients.locInf v (a (conjugation₂ v.1.embedding) - a v.1.embedding) 0 fun z => by
      rw [co_eq, ← hf_apply_iE al (fun τ => (W τ).2) v.1.embedding z, iE, embeddingCases_complex]
    rw [p]
    obtain ⟨h3, h4⟩ := W v.1.embedding
    rcases h3 with h3 | h3
    · left; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = 1 by omega]
    · right; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = -1 by omega]
  · exact ⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 (hf_unr (un P hP))⟩
  · refine ⟨fun g hg => c1_one θ (D.unr P hP hl g hg), fun φ hφ => ?_⟩
    rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, TotallyRealModularity.hp2, satake_heckeChar_eq_singleton _ (hf_unr (un P hP))]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [hf_unif]
    congr 2
    exact frob_eta hc hP hl (un P hP) hφ

end ModularityOverCMFields.UnramifiedQuadraticCMExtension
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl CP RP Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly c1)
open GaloisComparison (qq)
open TotallyRealModularity (pl hs)
open AutomorphicTensorProduct (Isob cf satI)
open TotallyRealModularity.Se (sat_card)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.UnramifiedQuadraticCMExtension
variable {K M : Fld} [NumberField K] [NumberField M]
theorem ex_ind (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs' : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (cm : IsUnramifiedQuadraticExtension K M) [Algebra K M] (inc : RamanujanSelberg.Inc K M)
    (c : UC M) (sp : ∀ w, (c.1.2.loc w).Sph) (A : Isob K) (uA : AutomorphicTensorProduct.Unit A) (e : TotallyRealFunctoriality.IsWeilInduction cm.le {TotallyRealFunctoriality.ofUnitaryCusp c} A) (v : AutomorphicTensorProduct.Pl K) :
    AutomorphicTensorProduct.SphI A v ∧ satI A v =
      ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = v}, (RamanujanSelberg.satR c.1.2 w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K))) := by
  have p := TotallyRealFunctoriality.ArtinLocalParameters₃.par_ind S hs' hr cm.le c A uA e v
  obtain ⟨u1, u2⟩ := RamanujanSelberg.unramifiedParameterInduction_holds K M cm.le inc (TotallyRealAndCMFunctoriality.cuspidalLocalParameters c).fin v fun w _ => ⟨ram_one cm inc w, (U M c w).1.1 (sp w)⟩
  have p' : LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV K v) A = AutomorphicRepresentationsGL.indFin cm.le (TotallyRealAndCMFunctoriality.cuspidalLocalParameters c).fin v := p
  rw [← p'] at u1 u2
  have un : ∀ π (m : π ∈ A), SymmetricPowerDeduction.Loc.Unr (π.f.par (WeilDeligneTheory.ptV K v)) := fun π m a ha =>
    u1 a (Multiset.mem_bind.2 ⟨π, m, ha⟩)
  let c' : ∀ π, π ∈ A → UC K := fun π m => ⟨π.1, π.2, uA π m⟩
  refine ⟨fun π m => (U K (c' π m) v).1.2 (un π m), ?_⟩
  refine Eq.trans ?_ (u2.trans (finsum_mem_congr rfl fun w _ => ?_))
  · rw [LocalLanglandsCorrespondence.parI, SymmetricPowerDeduction.Loc.sat, Multiset.map_bind]
    refine Multiset.bind_congr fun π m => ?_
    exact ((U K (c' π m) v).2 ((U K (c' π m) v).1.2 (un π m))).symm
  · rw [(U M c w).2 (sp w)]
lemma card_sat (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (s : AutomorphicTensorProduct.SphI A v) : (satI A v).card = AutomorphicTensorProduct.rank A := by
  rw [satI, Multiset.card_bind, AutomorphicTensorProduct.rank]
  congr 1
  exact Multiset.map_congr rfl fun π m => sat_card π.f v (s π m)
lemma natDegree_hs (q : ℕ) (s : Multiset ℂ) : (hs q s).natDegree = s.card := by
  have e : s.map (fun α : ℂ => (X - C (((√q : ℝ) : ℂ) * α) : ℂ[X])) =
      (s.map fun α : ℂ => ((√q : ℝ) : ℂ) * α).map fun a => X - C a := by simp [Multiset.map_map]
  rw [hs, e, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
lemma ae_off' (K : Fld) [NumberField K] (l : ℕ) [Fact l.Prime] : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, (l : Zb) ∉ (WeilDeligneTheory.ptV K v).P :=
  TotallyRealModularity.Se.ae_off K l
theorem seed_of (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs' : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (ha : TotallyRealFunctoriality.WeakInductionRealOrCM) (hx : TotallyRealFunctoriality.X2) : SeedOf :=
    fun cc ch w0 wt l _ K M _ ι θ σ T D irr => by
  obtain ⟨⟨_, cK⟩, ⟨nM, cM⟩⟩ := D.cm
  have cm := cu D
  let _ := (incl cm.le).toAlgebra
  have inc : RamanujanSelberg.Inc K M := fun _ => rfl
  obtain ⟨χ, u, hw, hχ⟩ := chr ι D
  have e : ∀ (k : Fld) [NumberField k] (w : AutomorphicTensorProduct.Pl k), pl k _ (WeilDeligneTheory.ptV k w).max = w := fun k _ w =>
    IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k w).ov
  let c : UC M := ⟨⟨1, χ⟩, one_pos, u⟩
  have sp : ∀ w, (χ.loc w).Sph := fun w => e M w ▸ (hχ _ (WeilDeligneTheory.ptV M w).max).1.2
  have uB : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp c} := fun π m => by rw [Multiset.mem_singleton.1 m]; exact u
  obtain ⟨A, uA, wa⟩ := ha K M cm.le (.inr cK) (.inr cM) {TotallyRealFunctoriality.ofUnitaryCusp c} uB
  have ind := (hx K M cm.le (.inr cK) (.inr cM) A {TotallyRealFunctoriality.ofUnitaryCusp c} uA uB).2 wa
  have ex := ex_ind U S hs' hr cm inc c sp A uA ind
  have fA : ∀ P hP φ, (l : Zb) ∉ P → IsFrob K P φ → (gen T φ⁻¹).val.charpoly.map ι.toRingHom =
      hs (qq K P) (satI A (pl K P hP)) := fun P hP φ hl h => (ex _).2 ▸ frob D inc hχ hP hl h
  have ca := fun v => card_sat A v (ex v).1
  have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have rk : AutomorphicTensorProduct.rank A = 2 := by
    obtain ⟨v, hl⟩ := (ae_off' K l).exists
    have hP := (WeilDeligneTheory.ptV K v).max
    obtain ⟨φ, h⟩ := WeilDeligneTheory.ex_frob K (WeilDeligneTheory.ptV K v).P
    have d := congrArg natDegree (fA _ hP φ hl h)
    rw [e K v, natDegree_hs, ca v, natDegree_map, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at d
    exact d.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (ae_off' K l).mono fun v hl => by
    have hP := (WeilDeligneTheory.ptV K v).max
    obtain ⟨φ, h⟩ := WeilDeligneTheory.ex_frob K (WeilDeligneTheory.ptV K v).P
    exact prod_one D hP hl h ((ca v).trans rk) (e K v ▸ fA _ hP φ hl h)
  have cB : ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI {TotallyRealFunctoriality.ofUnitaryCusp c} w, x = (1, 0) ∨ x = (-1, 0) := fun w x m => by
    have m' : x ∈ χ.parC w := by simpa [TotallyRealFunctoriality.coI, TotallyRealFunctoriality.ofUnitaryCusp] using m
    rcases hw w with h | h <;> rw [h] at m' <;> simp at m' <;> simp [m']
  have co := w0 K A uA rk pr ((wt K M cm.le A {TotallyRealFunctoriality.ofUnitaryCusp c} uA uB).2 wa cB)
  obtain ⟨π, rfl⟩ := ch l K ι A T uA rk co (ind_rep D) irr
    ⟨{l}, fun P hP o _ => ⟨unram D hP (o l (by simp) Fact.out), fun φ h => fA P hP φ (o l (by simp) Fact.out) h⟩⟩
  have uπ : π.Unitary := uA _ (Multiset.mem_singleton_self _)
  have sv : ∀ v, satI {cf π two_pos} v = RamanujanSelberg.satR π v := fun v => Multiset.singleton_bind _ _
  refine ⟨π, ⟨uπ, fun w => by simpa [TotallyRealFunctoriality.coI] using co w, cc K 2 π two_pos uπ (pr.mono fun v h => ?_)⟩,
    fun P hP => ⟨⟨hP, (ex _).1 _ (Multiset.mem_singleton_self _)⟩, fun hl => ⟨unram D hP hl, fun φ h => ?_⟩⟩⟩
  · rwa [sv] at h
  · have := fA P hP φ hl h
    rwa [sv] at this
end ModularityOverCMFields.UnramifiedQuadraticCMExtension
end
end
section
namespace ModularityOverCMFields
theorem seedOf (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (hr : LocalLanglandsCorrespondence.RecS) (ha : TotallyRealFunctoriality.WeakInductionRealOrCM) (hx : TotallyRealFunctoriality.X2) : SeedOf :=
  UnramifiedQuadraticCMExtension.seed_of U S hs hr ha hx
end ModularityOverCMFields
end
