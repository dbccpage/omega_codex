import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
section
open NumberField Matrix
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime]
def twistByAbsTriangularPower (π : FC n) (ω : Hecke π.k) : Hecke π.k := ω.mul (Hecke.abs π.k ((-(∑ i : Fin n, (i : ℤ)) : ℤ) : ℂ))
def dt (ρ : Rep n (Ol l)) (g : G) : (Ol l)ˣ := GeneralLinearGroup.det (ρ g)
def WeilDeligneCompatibleAwayFromL (π : FC n) (ι : Ql l ≃+* ℂ) (ρ : Rep n (Ol l)) : Prop :=
  ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen ρ g).val) = π.normalizedTwistParameter P hP
theorem ne0_of {π : FC n} {ι} {ρ : Rep n (Ol l)} (h : IsGal0 π l ι ρ) : WeilDeligneCompatibleAwayFromL π ι ρ := h.ne
theorem ne0_of' {π : FC n} {ι} {ρ : Rep n (Ol l)} (h : IsLatticeInAttachedGaloisRep π l ι ρ) : WeilDeligneCompatibleAwayFromL π ι ρ := h.2.2
def DetHodgeTateSum : Prop := ∀ (n : ℕ) (π : FC n) (l : ℕ) [Fact l.Prime] ι a (ρ : Rep n (Ol l)) P h, 0 < n →
  π.π.Wt a → IsRep (Gal π.k) ρ → WeilDeligneCompatibleAwayFromL π ι ρ → PadicHodge.deRhamWithHodgeTateWeights n l π.k P ρ h →
  ∀ j, PadicHodge.Ind j P → (h j).sum = (htOf ι a j).sum
def PolMu : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι
  (ρ : Rep n (Ol l)) ν c, IsRep (Gal π.k) ρ → IsSemisimpleOn₂ (Gal π.k) (gen ρ) → WeilDeligneCompatibleAwayFromL π ι ρ → IsConjugateDualPair π F χ → IsGaloisCharacterOfHecke ι χ ν →
  IsCx c → ∃ J : Matrix (Fin n) (Fin n) (Ql l), J.det ≠ 0 ∧ ∀ g ∈ Gal π.k,
    (gen ρ g).valᵀ * J * (gen ρ (c * g * c)).val = (eps l g ^ (1 - (n : ℤ)) * ν g) • J
def PolExp : Prop := ∀ (n : ℕ) (π : FC n) (F : Fld) [NumberField F] (χ : Hecke F) (l : ℕ) [Fact l.Prime] ι
  (ρ : Rep n (Ol l)) ν c (e : ℤ) (J : Matrix (Fin n) (Fin n) (Ql l)), 0 < n → IsRep (Gal π.k) ρ → WeilDeligneCompatibleAwayFromL π ι ρ →
  IsConjugateDualPair π F χ → IsGaloisCharacterOfHecke ι χ ν → IsCx c → J.det ≠ 0 →
  (∀ g ∈ Gal π.k, (gen ρ g).valᵀ * J * (gen ρ (c * g * c)).val = (eps l g ^ e * ν g) • J) → e = 1 - n
def PurityWeightHodgeTateSum : Prop := ∀ (n : ℕ) (π : FC n) a (w : ℝ) P hP, π.π.Wt a → (∀ b ∈ π.normalizedTwistParameter P hP, b.2 = -w / 2) →
  ∀ τ, ((∑ i, a τ i + ∑ i, a (ComplexEmbedding.conjugate τ) i : ℤ) : ℝ) = n * (w - (n - 1))
def DetWeilDeligneAtEll : Prop := ∀ (n : ℕ) (π : FC n) (l : ℕ) [Fact l.Prime] ι (ρ : Rep n (Ol l)) P hP V V', π.π.IsRegularAlgebraic →
  IsRep (Gal π.k) ρ → WeilDeligneCompatibleAwayFromL π ι ρ → PadicHodge.wd l π.k P ρ V → V'.par = π.normalizedTwistParameter P hP →
  ∀ w, ι (V.ρ w).det = (WeilDeligneRep₂.ρ (k := π.k) (P := P) (E := ℂ) (n := n) V' w).det
end LocalCoefficients
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
variable {n l : ℕ} [Fact l.Prime]
theorem det_unip {E : Type} [Field E] {M : Matrix (Fin n) (Fin n) E} (h : IsNilpotent M) : (1 + M).det = 1 := by
  obtain ⟨r, -, e⟩ := Polynomial.isUnit_iff.1 (Matrix.isUnit_charpolyRev_of_isNilpotent h.neg)
  have a := Matrix.eval_charpolyRev (M := -M)
  have b : Polynomial.eval 1 (-M).charpolyRev = (1 + M).det := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; simp [Matrix.one_apply, apply_ite]
  rw [← e] at a b
  simp only [Polynomial.eval_C] at a b
  rw [← b, a]
theorem det_exp {E : Type} [Field E] [CharZero E] {M : Matrix (Fin n) (Fin n) E} (h : IsNilpotent M) :
    (IsNilpotent.exp M).det = 1 := by
  have := det_unip h.isNilpotent_exp_sub_one
  rwa [add_sub_cancel] at this
theorem zpow_sum' {E I : Type} [Field E] [Fintype I] {x : E} (h : x ≠ 0) (a : I → ℤ) : ∏ i, x ^ a i = x ^ ∑ i, a i := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ h]
theorem isLocalCentralCharacter_twist {x : Pt} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} {ω} (h : IsLocalCentralCharacter ρ ω) (z : ℂ) :
    IsLocalCentralCharacter (ρ.tw z) (ω * (Hecke.abs x.k (n * z)).loc x.v) := fun a => by
  change ((‖(GeneralLinearGroup.scalar (Fin n) a).val.det‖ : ℝ) : ℂ) ^ z • ρ.π _ = _
  rw [h a, smul_smul, Hecke.loc_eq]
  congr 1
  change _ = (ω a : ℂ) * ((abI (localIdeleEmbedding₂ x.v a) : ℝ) : ℂ) ^ (n * z)
  rw [Loc.ideleNorm_localEmbedding, mul_comm]
  congr 1
  have p : (0 : ℝ) < ‖(a : x.K)‖ := norm_pos_iff.2 a.ne_zero
  rw [show ‖(GeneralLinearGroup.scalar (Fin n) a).val.det‖ = ‖(a : x.K)‖ ^ n by simp [GeneralLinearGroup.scalar],
    Complex.cpow_def_of_ne_zero (by simp [p.ne']), Complex.cpow_def_of_ne_zero (by simp [p.ne']),
    ← Complex.ofReal_log (by positivity), ← Complex.ofReal_log p.le, Real.log_pow]
  congr 1; push_cast; ring
theorem det_weilDeligne_of_parT (S : SupercuspidalCorrespondenceExists) (π : FC n) {ω} (c : π.π.IsCC ω) (P hP) (V : WeilDeligneRep₂ π.k P ℂ n) (e : V.par = π.normalizedTwistParameter P hP) (w) :
    (V.ρ w).det = (twistByAbsTriangularPower π ω).loc (π.pt P hP).v (weilReciprocityMap (π.pt P hP) w) := by
  have L := LocalCoefficients.locF_holds _ n π.π (π.pt P hP).v
  have := ((LocalCoefficients.recs S).1 (π.pt P hP)).cc _ _ _ n V.ρ (L.2.2.2.2.1 ((1 - (n : ℂ)) / 2)).1
    (isLocalCentralCharacter_twist (L.2.2.2.2.2.1 ω c) _) V.smooth ((LocalCoefficients.wlf.par.chP (π.pt P hP) n V).symm.trans (congrArg _ e)) w
  refine this.trans ?_
  rw [twistByAbsTriangularPower, Hecke.loc_eq, Hecke.loc_eq, Hecke.loc_eq]
  have : (n : ℂ) * ((1 - (n : ℂ)) / 2) = ((-(∑ i : Fin n, (i : ℤ)) : ℤ) : ℂ) := by
    have := Finset.sum_range_id_mul_two n
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) n]
    rcases n with _ | m
    · simp
    · have : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℂ) * 2 = (m + 1) * m := by exact_mod_cast this
      push_cast at *; linear_combination this / 2
  rw [this]; rfl
variable {ι : Ql l ≃+* ℂ} {π : FC n} {ρ : Rep n (Ol l)} {ω : Hecke π.k}
theorem dt_coe_eq_det (g) : ((dt ρ g : Ol l) : Ql l) = (gen ρ g).val.det := by
  simp only [dt, gen, GeneralLinearGroup.val_det_apply]
  exact (RingHom.map_det (algebraMap (Ol l) (Ql l)) _)
theorem isCh_dt_of_isRep {H} (h : IsRep H ρ) : TensorProductLifting.IsCh H (dt ρ) :=
  ⟨fun a ha b hb => by simp only [dt, h.1 a ha b hb, map_mul], by
    simp only [dt_coe_eq_det]; exact continuous_id.matrix_det.comp_continuousOn h.2⟩
theorem det_rc (S : SupercuspidalCorrespondenceExists) (r : IsRep (Gal π.k) ρ) (ne : WeilDeligneCompatibleAwayFromL π ι ρ) (c : π.π.IsCC ω) :
    IsGaloisCharacterOfHecke ι (twistByAbsTriangularPower π ω) fun g => (gen ρ g).val.det := by
  have q := isRep_genericFibre r
  refine ⟨⟨fun a ha b hb => by simp [q.1 a ha b hb], by simp [q.1.one],
    continuous_id.matrix_det.comp_continuousOn q.2⟩, fun P hP hl w => ?_⟩
  obtain ⟨t, e⟩ := (GaloisRepresentationBasics.wd_spec (x := π.pt P hP) hl (isRep_genericFibre (r.mono inf_le_right))).awd.w w
  have := det_weilDeligne_of_parT S π c P hP _ (ne P hP hl) w
  beta_reduce at e ⊢
  rw [e, det_mul, det_exp ((WeilDeligneRep₂.nil _).smul t), mul_one]
  exact (RingHom.map_det ι.toRingHom _).trans this
theorem alg_twistByAbsTriangularPower {a} (w : π.π.Wt a) (c : π.π.IsCC ω) : Alg (twistByAbsTriangularPower π ω) fun τ => ∑ i, a τ i + ∑ i : Fin n, (i : ℤ) := by
  simpa [twistByAbsTriangularPower] using alg_mul (alg_cc w c) (Gal.alg_norm π.k (-(∑ i : Fin n, (i : ℤ))))
theorem sum_ht {k : Fld} (a : (k →+* ℂ) → Fin n → ℤ) (j) : (htOf ι a j).sum =
    ∑ i, a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) i + ∑ i : Fin n, (i : ℤ) := by
  rw [htOf, ← Finset.sum_eq_multiset_sum, Finset.sum_add_distrib, ← Equiv.sum_comp Fin.revPerm fun i : Fin n => (i : ℤ)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.2
  simp [Fin.val_rev]; omega
section
open PadicHodge PadicHodge.W PadicHodge.G
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : LRep p n} {T : LRep p 1}
theorem HB_det_of_HB {δ a} (ho : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (h : HasWeightEigenbasis₂ R δ a) :
    HasWeightEigenbasis₂ T δ fun _ => ∑ i, a i := by
  obtain ⟨U, A, hU, h⟩ := h
  refine ⟨H ⊓ U, GeneralLinearGroup.scalar _ (GeneralLinearGroup.det A), ho.inter hU, fun g hg => ?_⟩
  have := congrArg Matrix.det (h g hg.2)
  rw [det_mul, det_mul, det_diagonal, zpow_sum' (cyclotomicCharacter_padicComplex_ne_zero g)] at this
  erw [← RingHom.map_det, ← RingHom.map_det] at this
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simpa [Matrix.mul_apply, e g hg.1, GeneralLinearGroup.scalar] using this
theorem ht_det {δ M} (t : IsRepL H T) (e : ∀ g ∈ H, (T g).val 0 0 = (R g).val.det) (d : IsHodgeTateLocal H R) (h : HasHT H R δ M) :
    HasHT H T δ {M.sum} := by
  obtain ⟨a, rfl, b⟩ := exists_hodgeTateBasis_of_isHodgeTateLocal d h
  simpa [Finset.sum_eq_multiset_sum] using (HB_det_of_HB t.1 e b).has t
end
theorem det_eq (S : SupercuspidalCorrespondenceExists) (r : IsRep (Gal π.k) ρ) (ne : WeilDeligneCompatibleAwayFromL π ι ρ) (c : π.π.IsCC ω) {b ν}
    (h : IsRChar ι (twistByAbsTriangularPower π ω) b ν) : ∀ g ∈ Gal π.k, ((ν g : Ol l) : Ql l) = (gen ρ g).val.det :=
  Gal.rc_uniq h.rc (det_rc S r ne c)
theorem detHodgeTateSum_of_correspondence (S : SupercuspidalCorrespondenceExists) : DetHodgeTateSum := fun n π l _ ι a ρ P h hn w r ne d j hj => by
  obtain ⟨ω, c⟩ := π.π.exists_cc
  obtain ⟨ν, v⟩ := rChar _ _ (alg_twistByAbsTriangularPower w c) ι
  have b := ((rChar_at_l v P d.1.2.1 d.1.2.2.1).1.2 j hj)
  have := ht_det b.1.1 (fun g hg => (Gal.gen_r1 _ _).trans (det_eq S r ne c v _ hg.2))
    ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (d.2 j hj).1) (d.2 j hj).2
  rw [sum_ht]
  simpa using PadicHodge.W.hasHodgeTateWeights_unique this b.2
end LocalCoefficients.Det
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {π : FC n} {ρ : Rep n (Ol l)}
  {F : Fld} [NumberField F] {χ : Hecke F} {ν : G → Ql l} {c : G}
theorem trZ (r : IsRep (Gal π.k) ρ) (ne : WeilDeligneCompatibleAwayFromL π ι ρ) {P hP} (hl : (l : Zb) ∉ P) (u : Unr (π.normalizedTwistParameter P hP)) (t) {g}
    (hg : g ∈ (π.pt P hP).W) : Z (π.pt P hP) (π.normalizedTwistParameter P hP) t g = ι (gen ρ g).val.trace := by
  have a := (GaloisRepresentationBasics.wd_spec (x := π.pt P hP) hl (isRep_genericFibre (r.mono inf_le_right))).awd
  rw [← ne P hP hl] at u ⊢
  have n0 := (of_unr' ι _ u).1
  have := eq_N0 a n0 ⟨g, hg⟩
  beta_reduce at this
  rw [wdPar, Wf.Z_N0 _ ((Wf.mapN1 _ _).2 n0) t hg, this]
  exact (AddMonoidHom.map_trace ι.toRingHom.toAddMonoidHom _).symm
theorem l_smul {P : Ideal Zb} (s : G) (hl : (l : Zb) ∉ P) : (l : Zb) ∉ s • P := fun m => hl (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 m
  rwa [show s⁻¹ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l] at this)
theorem trC (S : SupercuspidalCorrespondenceExists) (r : IsRep (Gal π.k) ρ) (ne : WeilDeligneCompatibleAwayFromL π ι ρ) (p : Plus F π.k) (hc : IsCx c) {P hP} (hl : (l : Zb) ∉ P)
    (u : Unr (π.normalizedTwistParameter P hP)) (u' : ∀ h, Unr (π.normalizedTwistParameter (c • P) h)) (t) {g} (hg : g ∈ (π.pt P hP).W) :
    Z (π.pt P hP) (Cusp.par (π.pt P hP) π.cc) t g * nrm π.k P (((1 - (n : ℝ)) / 2 : ℝ) : ℂ) g =
      ι (gen ρ (c * g * c)).val.trace := by
  have c2 := La.complexConjugation_sq hc
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right c2
  unfold FC.cc
  split_ifs with cm
  · let σ := (IsCMField.complexConj π.k).toRingEquiv
    have hσ : ∀ a, (σ a : Qb) = c a := La.cc_eq (k := π.k) hc
    have cj : IsConj σ (π.π.cj σ) π.π := by
      have := ((LocalCoefficients.conj _ _ σ n).2 π.π).exists
      rw [Cusp.cj, dif_pos this]; exact this.choose_spec
    have hQ := smul_max hP c
    have e := (parOps S n (π.pt P hP) (π.π.cj σ)).2.2.2.2.2.2 (π.pt _ hQ) c σ π.π rfl hσ cj
    have T := Tr.of σ hσ
    have z : c⁻¹ * (c * g * c) * c = g := by rw [mul_assoc, mul_assoc, c2]; group
    have m : c * g * c ∈ (π.pt _ hQ).W := (trW (x := π.pt P hP) (y := π.pt _ hQ) rfl T).2 (z.symm ▸ hg)
    rw [← trZ r ne (l_smul c hl) (u' hQ) t m, parT_eq_shift_par S, Z_shift, show π.par _ hQ = _ from e,
      Z_tr (x := π.pt P hP) (y := π.pt _ hQ) rfl T _ _ m, z]
    congr 1
    simp only [nrm]
    rw [show deg (π.pt _ hQ).k (π.pt _ hQ).P _ = _ from trd (x := π.pt P hP) (y := π.pt _ hQ) rfl T _, z,
      show GaloisComparison.qq (π.pt _ hQ).k (π.pt _ hQ).P = _ from residue_card_eq (x := π.pt P hP) (y := π.pt _ hQ) rfl T]
    rfl
  · have m := (complexConj_mem_gal_and_sq (p.2.1.resolve_right cm) hc).1
    have mw := ((weil.le (π.pt P hP)).2 hg).2
    have q := (isRep_genericFibre r).1
    rw [q _ (mul_mem m mw) _ m, q _ m _ mw, Units.val_mul, Units.val_mul, trace_mul_cycle, ← Units.val_mul, ← q _ m _ m, c2,
      q.one, Units.val_one, one_mul, ← trZ r ne hl u t hg, parT_eq_shift_par S, Z_shift]
    rfl
theorem tr_pol (S : SupercuspidalCorrespondenceExists) (r : IsRep (Gal π.k) ρ) (ne : WeilDeligneCompatibleAwayFromL π ι ρ) (p : IsConjugateDualPair π F χ) (v : IsGaloisCharacterOfHecke ι χ ν) (hc : IsCx c)
    {g} (hg : g ∈ Gal π.k) :
    (gen ρ (c * g * c)).val.trace = eps l g ^ (1 - (n : ℤ)) * ν g * (gen ρ g⁻¹).val.trace := by
  obtain ⟨p, -, χ', nm, i⟩ := p
  have v' := Gal.isRC_of_isNm (La.P.le p) nm v
  have q := isRep_genericFibre r
  refine dense_frob LocalCoefficients.wlf.cheb π.fd (f := fun g => (gen ρ (c * g * c)).val.trace)
    (f' := fun g => eps l g ^ (1 - (n : ℤ)) * ν g * (gen ρ g⁻¹).val.trace)
    (continuous_id.matrix_trace.comp_continuousOn
      (q.2.comp (f := fun g => c * g * c) (by fun_prop) fun g hg => La.P.conj_mul_conj_mem_gal p hc hg))
    (((((GaloisComparison.eps_cont l).zpow₀ _ fun g => .inl (R.eps_ne g)).continuousOn).mul v'.1.2.2).mul
      (continuous_id.matrix_trace.comp_continuousOn (q.2.comp (f := fun g => g⁻¹) (by fun_prop) fun g hg => inv_mem hg)))
    (ae_mono (ae_and (ae_and (ae_unr S π) (ae_smul (ae_unr S π) c)) (ae_l (l := l))) fun P hP h φ hφ => ι.injective ?_) hg
  have m : φ⁻¹ ∈ (π.pt P hP).W := inv_mem (Subgroup.subset_closure hφ)
  generalize φ⁻¹ = g at m
  have O := parOps S n (π.pt P hP)
  rw [← trC S r ne p hc h.2 (h.1.1 hP).2 (fun e => (h.1.2 e).2) 1 m, ← par_eq_of_cuspIso S (x := π.pt P hP) i, (O _).2.1 χ', (O _).1,
    z_tenP weil, Z_dual weil, Z_parQ LocalCoefficients.wlf (π.pt P hP) (χ'.loc_cont _) 1 ⟨g, m⟩, map_mul, map_mul,
    ← trZ r ne h.2 (h.1.1 hP).2 1 (inv_mem m), parT_eq_shift_par S, Z_shift, nrm_inv weil _ _ m,
    show ι (ν g) = _ from v'.2 P hP h.2 ⟨g, m⟩, La.eps_W (π.pt P hP) h.2 m]
  have : ι ((((π.pt P hP).q : Ql l) ^ deg π.k P g) ^ (1 - (n : ℤ))) *
      nrm π.k P (-((1 - (n : ℝ)) / 2 : ℝ) : ℂ) g = nrm π.k P (((1 - (n : ℝ)) / 2 : ℝ) : ℂ) g := by
    rw [← _root_.zpow_mul, map_zpow₀, map_natCast, ← Complex.cpow_intCast, nrm, nrm]
    refine (Complex.cpow_add _ _ (q_ne weil (π.pt P hP))).symm.trans ?_
    congr 1; push_cast; ring
  have k : ∀ a b e m m' : ℂ, e * m = m' → a * b * m' = e * b * (a * m) := fun a b e m m' h => by rw [← h]; ring
  exact k _ _ _ _ _ this
theorem polMu (S : SupercuspidalCorrespondenceExists) : PolMu := fun n π F _ χ l _ ι ρ ν c r s ne p v hc => by
  have c2 := La.complexConjugation_sq hc
  have q := (isRep_genericFibre r).1
  have le := gal_anti (La.P.le p.1)
  have n0 : ∀ g ∈ Gal π.k, eps l g ^ (1 - (n : ℤ)) * ν g ≠ 0 := fun g hg => mul_ne_zero (zpow_ne_zero _ (R.eps_ne g))
    (left_ne_zero_of_mul_eq_one ((v.1.1 _ (le hg) _ (le (inv_mem hg))).symm.trans (by rw [mul_inv_cancel, v.1.2.1])))
  have cc : ∀ g, c * (c * g * c) * c = g := fun g => by
    rw [show c * (c * g * c) * c = (c * c) * g * (c * c) by group, c2]; group
  let A : Gal π.k →* Mat n (Ql l) :=
    { toFun := fun g => (gen ρ (c * g * c)).val
      map_one' := by simp [c2, q.one]
      map_mul' := fun a b => by
        rw [← Units.val_mul, ← q _ (La.P.conj_mul_conj_mem_gal p.1 hc a.2) _ (La.P.conj_mul_conj_mem_gal p.1 hc b.2),
          show c * a * c * (c * b * c) = c * a * (c * c) * b * c by group, c2]
        simp [mul_assoc] }
  let B : Gal π.k →* Mat n (Ql l) :=
    { toFun := fun g => (eps l g ^ (1 - (n : ℤ)) * ν g) • (gen ρ (g : G)⁻¹).valᵀ
      map_one' := by simp [q.one, v.1.2.1, GaloisComparison.eps_one]
      map_mul' := fun a b => by
        rw [Subgroup.coe_mul, _root_.mul_inv_rev, q _ (inv_mem b.2) _ (inv_mem a.2), Units.val_mul, transpose_mul,
          v.1.1 _ (le a.2) _ (le b.2), GaloisComparison.eps_mul, mul_zpow, smul_mul_smul_comm]
        congr 1; ring }
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ (ρ := A) (ρ' := B) (fun U hU => (s U fun g hg => by
      have := hU ⟨_, La.P.conj_mul_conj_mem_gal p.1 hc hg⟩
      simp only [A, MonoidHom.coe_mk, OneHom.coe_mk, cc] at this
      exact this).imp fun _ h => ⟨fun g => h.1 _ (La.P.conj_mul_conj_mem_gal p.1 hc g.2), h.2⟩)
    (fun U hU => (transpose_semisimple (A := fun g : Gal π.k => (gen ρ g).val)
      (fun V hV => (s V fun g hg => hV ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩) U fun g v hv => by
        have := U.smul_mem (eps l (g : G)⁻¹ ^ (1 - (n : ℤ)) * ν (g : G)⁻¹)⁻¹ (hU g⁻¹ v hv)
        simp only [B, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_inv, inv_inv, smul_mulVec,
          inv_smul_smul₀ (n0 _ (inv_mem g.2))] at this
        exact this).imp fun W h => ⟨fun g v hv => by
          have := W.smul_mem (eps l g ^ (1 - (n : ℤ)) * ν g) (h.1 g⁻¹ v hv)
          rw [← smul_mulVec] at this
          exact this, h.2⟩)
    (funext fun g => (tr_pol S r ne p v hc g.2).trans (by simp [trc, B]))
  refine ⟨X.val, X.det_ne_zero, fun g hg => ?_⟩
  have := hX ⟨g, hg⟩
  simp only [A, B, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [mul_assoc, this, smul_mul_assoc, Matrix.mul_smul, ← mul_assoc, ← transpose_mul, ← Units.val_mul,
    ← q _ (inv_mem hg) _ hg, inv_mul_cancel, q.one]; simp
end LocalCoefficients.Det
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc AutomorphicRepresentationsGL.ZelevinskyClassification
variable {n l : ℕ} [Fact l.Prime]
theorem polExp (S : SupercuspidalCorrespondenceExists) : PolExp := fun n π F _ χ l _ ι ρ ν c e J hn r ne p v hc hJ h => by
  by_contra ee
  have q := isRep_genericFibre r
  have le := gal_anti (La.P.le p.1)
  have u : IsUnit J := (isUnit_iff_isUnit_det _).2 hJ.isUnit
  have t : ∀ g ∈ Gal π.k, (gen ρ (c * g * c)).val.trace = eps l g ^ e * ν g * (gen ρ g⁻¹).val.trace := fun g hg => by
    obtain ⟨X, rfl⟩ := u
    have a := congrArg (fun M => ((X⁻¹).val * (gen ρ g⁻¹).valᵀ * M).trace) (h g hg)
    simp only [← mul_assoc, Matrix.mul_smul, trace_smul] at a
    rw [mul_assoc X⁻¹.val, ← transpose_mul, ← Units.val_mul, ← q.1 _ hg _ (inv_mem hg), mul_inv_cancel, q.1.one,
      trace_mul_cycle] at a
    rw [trace_mul_cycle X⁻¹.val] at a
    simpa using a
  have := dense_frob LocalCoefficients.wlf.cheb π.fd (f := fun g => (gen ρ g⁻¹).val.trace) (f' := fun _ => 0)
    (continuous_id.matrix_trace.comp_continuousOn (q.2.comp (f := fun g => g⁻¹) (by fun_prop) fun g hg => inv_mem hg))
    continuousOn_const (ae_mono (ae_l (l := l)) fun P hP hl φ hφ => by
      have m : φ⁻¹ ∈ (π.pt P hP).W := inv_mem (Subgroup.subset_closure hφ)
      have hg := inv_mem hφ.1
      have a := (t _ hg).symm.trans (tr_pol S r ne p v hc hg)
      have n0 : ν φ⁻¹ ≠ 0 := left_ne_zero_of_mul_eq_one
        ((v.1.1 _ (le hg) _ (le hφ.1)).symm.trans (by rw [inv_mul_cancel, v.1.2.1]))
      by_contra z
      have a := mul_right_cancel₀ n0 (mul_right_cancel₀ z a)
      have q1 := (weil.phi (π.pt P hP)).2.2.1
      rw [La.eps_W (π.pt P hP) hl m, weil_deg_inv₂ weil _ (Subgroup.subset_closure hφ),
        ((weil.ker _ _ (Subgroup.subset_closure hφ)).2).2 hφ, ← _root_.zpow_mul, ← _root_.zpow_mul] at a
      have a : (((π.pt P hP).q : ℚ) ^ (-1 * e)) = ((π.pt P hP).q : ℚ) ^ (-1 * (1 - (n : ℤ))) := by
        refine Rat.cast_injective (α := Ql l) ?_
        push_cast; simpa using a
      have := zpow_right_injective₀ (by positivity) (by exact_mod_cast q1.ne') a
      omega) (one_mem _)
  simp [q.1.one, hn.ne'] at this
section
variable {x : Pt}
def HasDetAbsExponent (x : Pt) (θ : G → ℂ) (u : ℝ) : Prop := ∃ d, HasDeterminantCharacter₂ x θ d ∧ ∀ w : x.W, ‖d w‖ = (x.q : ℝ) ^ (deg x.k x.P w * u)
theorem qpos (x : Pt) : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
theorem HasDetAbsExponent.add {θ θ' u u'} (h : HasDetAbsExponent x θ u) (h' : HasDetAbsExponent x θ' u') : HasDetAbsExponent x (θ + θ') (u + u') := by
  obtain ⟨d, a, b⟩ := h
  obtain ⟨d', a', b'⟩ := h'
  refine ⟨d * d', fun w => ?_, fun w => by rw [Pi.mul_apply, norm_mul, b, b', mul_add, Real.rpow_add (qpos x)]⟩
  obtain ⟨M, c, e⟩ := a w
  obtain ⟨M', c', e'⟩ := a' w
  exact ⟨M + M', fun k => by simp [c, c'], by simp [e, e']⟩
theorem HasDetAbsExponent.zero : HasDetAbsExponent x 0 0 := ⟨1, fun _ => ⟨0, by simp, by simp⟩, by simp⟩
theorem dn_irr (a : BoundedIrreducibleWeilCharacter x.k x.P) : ∃ m : ℕ, a.1 1 = m ∧ ∀ s : ℝ, HasDetAbsExponent x (a.1 * nrm x.k x.P s) (m * s) := by
  obtain ⟨m, τ, -, -, b, e⟩ := a.2
  refine ⟨m, by rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; exact (congrArg trace τ.map_one).trans (by simp), fun s => ?_⟩
  let ρ : x.W →* Mat m ℂ := MonoidHom.mk ⟨fun w => weilNormHom weil x s w • τ w, by simp⟩ fun a b => by
    simp [smul_smul, mul_comm]
  refine ⟨fun w => (ρ w).det, (show ch ρ = a.1 * nrm x.k x.P s from funext fun g => ?_) ▸ ZelevinskyClassification.dt_character_det ρ, fun w => ?_⟩
  · rw [e]
    simp only [ch, subgroupExtendByZero₃, Pi.mul_apply]
    split_ifs with m
    · show (nrm x.k x.P s g • τ ⟨g, m⟩).trace = _
      rw [trace_smul, smul_eq_mul, mul_comm]
    · simp
  · show ‖(nrm x.k x.P s w • τ w).det‖ = _
    rw [det_smul, norm_mul, norm_pow, Ld.det_bdd b, norm_nrm weil, mul_one, ← Real.rpow_mul_natCast (qpos x).le]
    congr 1; simp; ring
theorem dn_par (φ : Par x) : HasDetAbsExponent x (chP x φ) (φ.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum := by
  induction φ using Multiset.induction_on with
  | empty => exact HasDetAbsExponent.zero
  | cons a φ ih =>
    rw [chP, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    refine HasDetAbsExponent.add ?_ ih
    obtain ⟨m, e, h⟩ := dn_irr a.1.1
    have : ∀ J : ℕ, HasDetAbsExponent x (a.1.1.1 * ∑ i ∈ Finset.range J, nrm x.k x.P (a.2 + (a.1.2 : ℂ) / 2 - i))
        (m * (J * (a.2 + (a.1.2 : ℝ) / 2) - J * (J - 1) / 2)) := fun J => by
      induction J with
      | zero => simpa using HasDetAbsExponent.zero
      | succ J ih =>
        rw [Finset.sum_range_succ, mul_add]
        convert ih.add (h (a.2 + (a.1.2 : ℝ) / 2 - J)) using 1
        · push_cast; rfl
        · push_cast; ring
    convert this (a.1.2 + 1) using 1
    · rfl
    have : (locOf x).dim a.1 = m * (a.1.2 + 1) := by
      show ⌊(a.1.1.1 1).re⌋₊ * _ = _
      rw [e]; simp
    rw [this]; push_cast; ring
theorem norm_det (V : WeilDeligneRep₂ x.k x.P ℂ n) (w : x.W) :
    ‖(V.ρ w).det‖ = (x.q : ℝ) ^ (deg x.k x.P w * (V.par.map fun a => ((locOf x).dim a.1 : ℝ) * a.2).sum) := by
  obtain ⟨d, a, b⟩ := dn_par (x := x) V.par
  rw [LocalCoefficients.wlf.par.chP] at a
  exact (congrArg (‖·‖) (congrFun (a.uniq (ZelevinskyClassification.dt_character_det V.ρ)) w).symm).trans (b w)
theorem ex_wd (φ : Par x) (h : parameterDim φ = n) : ∃ V : WeilDeligneRep₂ x.k x.P ℂ n, V.par = φ := by
  subst h
  exact (LocalCoefficients.wlf.par.surj x φ).imp fun _ h => h.2
end
theorem sum_id (n : ℕ) : ((∑ i : Fin n, (i : ℤ) : ℤ) : ℝ) * 2 = n * (n - 1) := by
  have := Finset.sum_range_id_mul_two n
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => i) n]
  rcases n with _ | m
  · simp
  · have : ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℝ) * 2 = (m + 1) * m := by exact_mod_cast this
    push_cast at *; linear_combination this
theorem dimP_parT (S : SupercuspidalCorrespondenceExists) (π : FC n) (P hP) : parameterDim (π.normalizedTwistParameter P hP) = n :=
  (((LocalCoefficients.recs S).1 (π.pt P hP)).dim _ _ ((LocalCoefficients.locF_holds _ n π.π (π.pt P hP).v).2.2.2.2.1 _).1).trans (Fintype.card_fin n)
theorem exp_sum (S : SupercuspidalCorrespondenceExists) (π : FC n) {ω} (c : π.π.IsCC ω) {r : ℝ} (hr : ∀ x, ‖((twistByAbsTriangularPower π ω).χ x : ℂ)‖ = abI x ^ r) (P hP) :
    ((π.normalizedTwistParameter P hP).map fun a => ((locOf (π.pt P hP)).dim a.1 : ℝ) * a.2).sum = r := by
  obtain ⟨V, e⟩ := ex_wd _ (dimP_parT S π P hP)
  obtain ⟨m, d, q1, -⟩ := weil.phi (π.pt P hP)
  have a := norm_det (x := π.pt P hP) V ⟨_, m⟩
  rw [show det (V.ρ ⟨_, m⟩) = _ from det_weilDeligne_of_parT S π c P hP V e ⟨_, m⟩, Hecke.loc_apply, hr,
    show abI _ = _ from La.abs_W LocalCoefficients.wlf.rc (π.pt P hP) ⟨_, m⟩, ← Real.rpow_intCast, ← Real.rpow_mul (qpos _).le, e] at a
  have := (Real.rpow_right_inj (qpos _) (by exact_mod_cast q1.ne')).1 a
  simp only [d] at this
  push_cast at this
  exact (mul_left_cancel₀ (by norm_num) this).symm
theorem purityWeightHodgeTateSum_holds (S : SupercuspidalCorrespondenceExists) : PurityWeightHodgeTateSum := fun n π a w P hP wt h τ => by
  obtain ⟨ω, c⟩ := π.π.exists_cc
  obtain ⟨r, hr⟩ := ((LocalCoefficients.habs π.k).2 (twistByAbsTriangularPower π ω)).1
  have e := exp_sum S π c hr P hP
  rw [Multiset.map_congr rfl (g := fun a => ((locOf (π.pt P hP)).dim a.1 : ℝ) * (-w / 2)) fun a ha => by rw [h a ha],
    Multiset.sum_map_mul_right] at e
  have d := congrArg (Nat.cast (R := ℝ)) (dimP_parT S π P hP)
  rw [parameterDim, Nat.cast_multiset_sum, Multiset.map_map] at d
  replace e : (n : ℝ) * (-w / 2) = r := (congrArg (· * (-w / 2)) d).symm.trans e
  have := Gal.alg_abs _ (alg_twistByAbsTriangularPower wt c) hr τ
  have s := sum_id n
  push_cast at this s ⊢
  linear_combination this - s + 2 * e
end LocalCoefficients.Det
end
end
