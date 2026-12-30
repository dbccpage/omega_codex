import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n : ℕ}
theorem ex_fam (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] (a : ∀ (l : ℕ) [Fact l.Prime], M →+* Ql l) :
    ∃ (E : Emb M) (ι : ∀ (l : ℕ) [Fact l.Prime], HeightOneSpectrum (𝓞 M) → Ql l ≃+* ℂ),
      (∀ (l : ℕ) [Fact l.Prime] lam, (ι l lam).symm.toRingHom.comp M.val.toRingHom = E.e l lam) ∧
      ∀ (l : ℕ) [Fact l.Prime] lam, (∀ x : 𝓞 M, x ∈ lam.asIdeal ↔ ‖a l x‖ < 1) → E.e l lam = a l := by
  have : ∀ (l : ℕ) [Fact l.Prime] (lam : HeightOneSpectrum (𝓞 M)), ∃ e : M →+* Ql l,
      ((l : 𝓞 M) ∈ lam.asIdeal → ∀ x : 𝓞 M, x ∈ lam.asIdeal ↔ ‖e x‖ < 1) ∧
      ((∀ x : 𝓞 M, x ∈ lam.asIdeal ↔ ‖a l x‖ < 1) → e = a l) := fun l _ lam => by
    by_cases h : ∀ x : 𝓞 M, x ∈ lam.asIdeal ↔ ‖a l x‖ < 1
    · exact ⟨a l, fun _ => h, fun _ => rfl⟩
    by_cases h' : (l : 𝓞 M) ∈ lam.asIdeal
    · exact (ex_emb l lam h').imp fun _ e => ⟨fun _ => e, fun c => (h c).elim⟩
    · exact ⟨a l, fun c => (h' c).elim, fun _ => rfl⟩
  choose e h1 h2 using this
  choose ι h3 using fun (l : ℕ) [Fact l.Prime] lam => ex_iota l (e l lam) M.val.toRingHom
  exact ⟨⟨e, h1⟩, ι, h3, h2⟩
theorem residualIrreducibilityDensityOne_of_primeIndexed (K : GaloisRepresentationFacts) (Q : PadicHodgeFacts) (P : ResidualIrreducibilityDensityOneRegular) : ResidualIrreducibilityDensityOne := by
  rintro n k R H fd ⟨M, B, q, fM, hq, h⟩ c
  have := nf k
  have h : Body k R H B q := h
  choose ι₀ _ using fun (l : ℕ) [Fact l.Prime] => (CellEstimates.HeckeCongruences.exists_iota l).elim fun ι => (⟨ι, trivial⟩ : ∃ _, True)
  have key : ∀ a : M →+* ℂ, ∃ L, HasDirichletDensityOne L ∧ ∀ (l : ℕ) [Fact l.Prime] ι, l ∈ L →
      ι.symm.toRingHom.comp M.val.toRingHom = (ι₀ l).symm.toRingHom.comp a →
      Irr (Gal k) (gen (R l ι)) → Irr (Gal k ⊓ Gal (cyc l)) (red (R l ι)) := fun a => by
    obtain ⟨E, ι, h1, h2⟩ := ex_fam M fun l _ => (ι₀ l).symm.toRingHom.comp a
    obtain ⟨Qv, -, w⟩ := h.sys hq K Q (fun τ => (c τ).2) ι E h1
    obtain ⟨L, d, hL⟩ := P n k M E _ w fun τ => (c _).1
    refine ⟨L, d, fun l _ ι' hl e i => ?_⟩
    obtain ⟨lam, hv⟩ := WeilDeligneTheory.R.exists_place ((ι₀ l).symm.toRingHom.comp a)
    obtain ⟨X, hX⟩ := h.iso hq K (ι := ι') (ι' := ι l lam) fun x hx =>
      DFunLike.congr_fun (e.trans ((h1 l lam).trans (h2 l lam hv)).symm) ⟨x, hx⟩
    refine hL l lam ((hv _).2 ?_) hl n _ ⟨(h l ι').1, X.val, ?_, fun g hg => ?_⟩ i
    · simpa using WeilDeligneTheory.R.norm_l_lt (l := l)
    · exact Matrix.mulVec_injective_iff_isUnit.2 X.isUnit
    · show (gen (R l (ι l lam)) g).val * _ = _
      rw [hX g hg, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  choose L d hL using key
  have : Nonempty (M →+* ℂ) := ⟨M.val.toRingHom⟩
  obtain ⟨L', d', s⟩ := dens_all d
  refine ⟨L', d', fun l _ ι hl => hL ((ι₀ l).toRingHom.comp (ι.symm.toRingHom.comp M.val.toRingHom)) l ι
    (s _ hl) ?_⟩
  ext; simp
def cyclotomicPowRep (l : ℕ) [Fact l.Prime] (a : ℤ) : Rep 1 (Ol l) := r1 fun g => A.integralCyclotomicCharacter₂ l g ^ a
theorem cyclotomicPowRep_val {l : ℕ} [Fact l.Prime] (a : ℤ) (g i j) : (gen (cyclotomicPowRep l a) g).val i j = eps l g ^ a := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← A.coe_integralCyclotomicCharacter, ← A.coe_integralUnit_inclusion, ← Units.val_zpow_eq_zpow_val,
    ← map_zpow, A.coe_integralUnit_inclusion]
  simp [cyclotomicPowRep, gen, TensorProductLifting.diagonalCharacters_val₂]
theorem cyclotomicPowRep_crystalline_deRham (Q : PadicHodgeFacts) {k : Fld} (fd : FiniteDimensional ℚ k) {l : ℕ} [Fact l.Prime] (a : ℤ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    PadicHodge.cris 1 l k P (cyclotomicPowRep l a) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l k P (cyclotomicPowRep l a) fun _ => {-a} := by
  obtain ⟨χ, h1, c, d⟩ := PadicHodge.exists_cyc (PadicHodge.local_admissibility_laws l) (fun _ : Fin 1 => 0) (k := k) (P := P) ⟨fd, hP, hl⟩
  obtain rfl : χ = fun _ _ => 1 := funext fun i => funext fun g => Units.ext (Subtype.ext (by simpa using h1 i g))
  refine ⟨by simpa [cyclotomicPowRep] using A.cris_tw (PadicHodge.trans l) (PadicHodge.local_admissibility_laws l) c a, ?_⟩
  simpa using Q.deRhamRestrict 1 l k k P _ (cyclotomicPowRep l a) _ a le_rfl fd (A.isRep_rankOne_iff_isWeilCharacter.2 (A.isWeilCharacter_zpow A.isWeilCharacter_integralCyclotomicCharacter a))
    (PadicHodge.iso_of_eq fun g _ => Units.ext (by ext i j; rw [cyclotomicPowRep_val, cyclotomicTwist_val₃]; simp [gen, TensorProductLifting.diagonalCharacters_val₂, Subsingleton.elim i j])) d
theorem eps_sys (Q : PadicHodgeFacts) (k : Fld) [NumberField k] {M : Type} [Field M] [NumberField M] (E : Emb M) (S a) :
    Sys.IsWeaklyCompatibleSystem (k := k) E ⟨S, fun v => X - C ((Ideal.absNorm v.asIdeal : M) ^ (-a)), fun l _ _ => cyclotomicPowRep l a,
      fun _ => {-a}⟩ := by
  refine ⟨fun v _ => ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩, fun l _ _ _ =>
    ⟨A.isRep_rankOne_iff_isWeilCharacter.2 (A.isWeilCharacter_zpow A.isWeilCharacter_integralCyclotomicCharacter a), semisimple_of_irreducible₈ fun V _ => ?_⟩, fun l _ lam _ P hP _ nl =>
    ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩, fun l _ _ _ P hP hl => ⟨⟨_, (cyclotomicPowRep_crystalline_deRham Q inferInstance a hP hl).2⟩,
    fun _ => (cyclotomicPowRep_crystalline_deRham Q inferInstance a hP hl).1⟩, fun _ => rfl, fun l _ _ _ j _ τ =>
    (Q.ht 1 l k _ _ (fun _ => {-a}) (.refl _ _) fun P hP hl => (cyclotomicPowRep_crystalline_deRham Q inferInstance a hP hl).2).2 _⟩
  · exact (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V
  · ext i j
    rw [cyclotomicPowRep_val, eps_W (k := k) nl (localInertiaGroup_le_weilGroup hg), deg_eq_zero_of_mem_localInertiaGroup hg]; simp [Subsingleton.elim i j]
  · have e : Ideal.absNorm (pv k P hP).asIdeal = GaloisComparison.qq k P := (weil.phi (ptk k P hP)).2.2.2.symm
    show _ = Polynomial.map _ (X - C ((Ideal.absNorm (pv k P hP).asIdeal : M) ^ (-a)))
    rw [e]
    rw [charpoly, det_fin_one, charmatrix_apply_eq, cyclotomicPowRep_val, eps_W (k := k) nl (inv_mem (mem_weilGroup_of_isFrob hφ)), deg_inv (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    simp
theorem frob_res {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (le : k ≤ k') {l : ℕ} [Fact l.Prime]
    {R : Rep n (Ql l)} (hR : IsHom (Gal k) R) {P : Ideal Zb} [P.IsMaximal] (u : Unram k P R) {φ}
    (hφ : IsFrob k' P φ) : ∃ ψ, IsFrob k P ψ ∧ R φ⁻¹ = R ψ⁻¹ ^ relativeResidueDegree₂ k k' P := by
  obtain ⟨ψ, hψ⟩ := ex_frob k P
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  have h1 := frob_dec hψ (weilGroup_le_of_le le (mem_weilGroup_of_isFrob hφ))
  rw [deg_sub le hq (mem_weilGroup_of_isFrob hφ), deg_frob hφ, mul_one, zpow_natCast] at h1
  have := hR _ (pow_mem hψ.1 f) _ (mem_gal_of_mem_localInertiaGroup h1)
  rw [mul_inv_cancel_left, u _ h1, mul_one, hR.pow hψ.1] at this
  exact ⟨ψ, hψ, by rw [hR.inv (Gal_anti le hφ.1), hR.inv hψ.1, this, inv_pow, GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq]⟩
theorem regularAlgebraicEssSelfDual_of_polarized (X : GaloisRepresentationFacts) {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} {π : FC n} {F : Fld} {e : ℤ}
    (hn : 0 < n) (t : IsTotallyReal π.k) (ra : π.π.IsRegularAlgebraic) (hR : IsRepQ (Gal π.k) R) (le : F ≤ π.k)
    (o : PolOddE F e R) (f : HasFr π.k ι R π.sat) : π.RegularAlgebraicEssSelfDual e := by
  obtain ⟨c, hc⟩ : ∃ c, IsCx c := exists_conj (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := ℂ)).toRingHom |>.imp
    fun _ h => ⟨_, h⟩
  obtain ⟨J, -, d, hJ⟩ := o c hc
  obtain ⟨c1, c2⟩ := complexConj_mem_gal_and_sq t hc
  have p := fr_pol X π.fd hR f (s := 1) (by simp) ((n : ℤ) - 1 - e)
    (R c * (GeneralLinearGroup.mkOfDetNeZero J d)⁻¹) fun g hg => by
    have := congrArg ((R c).val * ·) (GaloisRepresentationBasics.inv_pol d (hJ g (gal_anti le hg)))
    simp only [hR.1 _ (mul_mem c1 hg) _ c1, hR.1 _ c1 _ hg, Units.val_mul, mul_smul_comm, ← Matrix.mul_assoc] at this
    rw [← Units.val_mul (R c), ← hR.1 _ c1 _ c1, c2, hR.1.one, Units.val_one, Matrix.one_mul] at this
    simpa [Matrix.mul_assoc] using this
  obtain ⟨k, fd, π⟩ := π
  refine ⟨t, ra, X.satSMO n k fd _ _ ?_⟩
  have : NumberField k := { to_finiteDimensional := fd }
  refine ((p.and (X.satOps n k fd π).1).and ((X.satOps n k fd π.dual).2.1 (e : ℝ))).mono fun Q hQ h => ?_
  have q : (GaloisComparison.qq k Q : ℂ) ≠ 0 := by
    have : 1 < GaloisComparison.qq k Q := (weil.phi (ptP k fd Q hQ)).2.2.1
    exact_mod_cast (by omega)
  have c : ((e : ℤ) : ℂ) = ((e : ℝ) : ℂ) := by simp
  rw [c, h.2, h.1.2, Multiset.map_map]
  conv_rhs => rw [← one_smul G Q, h.1.1]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Function.comp, ← c, ← Int.cast_neg, Complex.cpow_intCast, ← zpow_natCast, Nat.cast_pred hn, mul_assoc,
    ← zpow_add₀ q, ← sub_eq_add_neg]
theorem compatibleSystemPotentialAutomorphy_of_primeIndexed (K : GaloisRepresentationFacts) (Q : PadicHodgeFacts) (P : CompatibleSystemPotAutomorphyTotallyReal) : CompatibleSystemPotentialAutomorphy := by
  rintro n F R H e hn hF ⟨M, B, q, fM, hq, h⟩ c p ⟨L, d, hL⟩
  have := hF.1
  have := nf F
  have h : Body F R H B q := h
  obtain ⟨E, ι, h1, -⟩ := ex_fam M fun l _ => (IsAlgClosed.lift (R := ℚ) (S := M) (M := Ql l)).toRingHom
  obtain ⟨Qv, hQ, w⟩ := h.sys hq K Q (fun τ => (c τ).2) ι E h1
  obtain ⟨π, i, g, t, ra, hs⟩ := P n F M E _ _ hn hF.2 w (eps_sys Q F E _ (-((n : ℤ) - 1 - e))) rfl ⟨_, fun _ => rfl⟩
    (fun l _ lam _ c hc => (p l (ι l lam) c hc).imp fun J h => ⟨h.1, h.2.1, fun g hg => by
      rw [cyclotomicPowRep_val, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (eps_ne g))]; exact h.2.2 g hg⟩)
    (fun τ => (c _).1) ⟨L, d, fun l _ lam _ hl => hL l _ hl⟩
  obtain ⟨σ, hσ⟩ := aut_ext M.val.toRingHom i
  have key : ∀ x hx, Off B x → ∀ (l : ℕ) [Fact l.Prime] ι φ, (l : Zb) ∉ x → IsFrob π.k x φ →
      ((gen (R l ι) φ⁻¹).val.charpoly.map ι.toRingHom).map σ.toRingHom =
        polyOf (SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter x hx)) := fun x hx o l _ ι φ nl hφ => by
    have := π.fd
    obtain ⟨ψ, hψ, e⟩ := frob_res g.1 (isRep_genericFibre (h l ι).1).1 (((h l ι).2.2 x hx).1 nl o).1 hφ
    have c := congrArg (Polynomial.map σ.toRingHom) ((h.charpoly_frobenius_inv_eq₂ ι hx o nl hψ).trans (hQ _).symm)
    rw [Polynomial.map_map _ _ (Qv _), show σ.toRingHom.comp M.val.toRingHom = i from RingHom.ext hσ] at c
    rw [(hs x hx (off_pt.2 o)).2, e]
    show _ = polyOf (((Qv (pv F x hx)).map i).roots.map _)
    rw [← c, Polynomial.map_map, Polynomial.map_map, ← charpoly_map, ← charpoly_map,
      Units.val_pow_eq_pow_val, Matrix.map_pow]
    exact GaloisRepresentationBasics.charpoly_pow₂ (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _)
      IsAlgClosed.card_roots_eq_natDegree).symm _
  refine ⟨π, σ, B, g, ?_, fun x hx o => ⟨(hs x hx (off_pt.2 o)).1, key x hx o⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota 2
  refine regularAlgebraicEssSelfDual_of_polarized K (ι := ι.trans σ) hn t ra ((isRep_genericFibre (h 2 ι).1).mono (gal_anti g.1)) g.1 (p 2 ι)
    ((ForAlmostAllPrimes₂.and ⟨B, fun _ _ o => o⟩ (ae_off 2 Fact.out)).mono fun x hx o =>
      ⟨(((h 2 ι).2.2 x hx).1 o.2 o.1).1.mono g.1, fun φ hφ => ?_⟩)
  rw [FC.sat, dif_pos hx, ← key x hx o.1 2 ι φ o.2 hφ, Polynomial.map_map]; rfl
end AutomorphicRepresentationsGL.LB
