import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem cyclotomic_complexConjugation (h : IsCx c) : eps l c = -1 := by
  obtain ⟨φ, h⟩ := h
  have : ((cyclotomicCharacter Qb l c.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = -1 := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    have l0 : l ^ m ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have : NeZero (l ^ m) := ⟨l0⟩
    have n1 : ‖φ t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hz, map_one]) l0
    obtain ⟨d, hd⟩ : l ^ m ∣ (-1 : ZMod (l ^ m)).val + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by simp)
    refine mul_right_cancel₀ t.ne_zero ?_
    rw [← pow_succ, hd, pow_mul, hz, one_pow]
    refine φ.injective ?_
    show φ (c t * t) = φ 1
    rw [map_mul, h, Complex.conj_mul', n1]; simp
  simp [eps, this]
section
variable {A : Type} [Field A] {r r' : Rep n A} {μ μ' : G → A} {e : A}
theorem polAt_iso (h : Plus F k) (hc : IsCx c) (i : Iso (Gal k) r r') (m : ∀ g ∈ Gal F, μ g = μ' g)
    (p : PolAt k r μ c e) : PolAt k r' μ' c e := by
  obtain ⟨p1, p2, J, s, d, p⟩ := p
  obtain ⟨X, hX⟩ := i
  refine ⟨p1, m c (P.cx h hc) ▸ p2, X⁻¹.valᵀ * J * X⁻¹.val, ?_, ?_, fun g hg => ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, s, Matrix.mul_assoc, Matrix.mul_smul,
      Matrix.smul_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have := (GeneralLinearGroup.det_ne_zero X⁻¹)
    exact mul_ne_zero (mul_ne_zero this d) this
  · have e : ∀ g ∈ Gal k, X⁻¹.val * (r' g).val = (r g).val * X⁻¹.val := fun g hg => by
      rw [hX g hg, ← Units.val_mul, ← Units.val_mul]; congr 1; group
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, Matrix.mul_assoc _ _ (r' _).val, e g hg,
      e _ (P.conj_mul_conj_mem_gal h hc hg), Matrix.transpose_mul, ← m g (gal_anti (P.le h) hg), ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← p g hg]
    simp only [Matrix.mul_assoc]
end
theorem TOdd.isPolarizedPair_of_TOdd {r : Rep n (Ql l)} {μ} (h : IsTotallyOddPolarized k r μ) : IsPolarizedPair k r μ := exists_complexConjugation₂.elim fun c hc => ⟨c, 1, hc, h c hc⟩
theorem todd_iff (h : Plus F k) {e : ℤ} (ev : IsCMField k → Even e) {r : Rep n (Ql l)} :
    IsTotallyOddPolarized k r (nu l k (1 - n + e) n) ↔ PolOddE k e r := by
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  have : IsCMField k → 1 = -nu l k (1 - n + e) n c := fun cm => by
    obtain ⟨a, rfl⟩ := ev cm
    rw [nu, cyclotomic_complexConjugation hc, dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField h cm hc), ← zpow_natCast, ← zpow_add₀ (by simp), Odd.neg_one_zpow ⟨a, by ring⟩,
      neg_neg]
  rw [PolAt, and_iff_right (.inl rfl), and_iff_right this]
  refine exists_congr fun J => and_congr (by rw [one_smul]; rfl) <| and_congr_right fun _ =>
    forall₂_congr fun g hg => ?_
  rw [nu_mem hg, show (n : ℤ) - 1 - e = -(1 - n + e) by ring, _root_.zpow_neg,
    inv_smul_eq_iff₀ (zpow_ne_zero _ (eps_ne g))]
theorem odd_zero (hn : 0 < n) {r : Rep n (Ql l)} : PolOddE k 0 r ↔ PolOdd k r := by
  simp only [PolOddE, PolOdd, sub_zero, ← Nat.cast_pred hn, zpow_natCast]
theorem eq_of_cuspRepIso (B : Bas) (smo : StrongMultiplicityOne₃) [NumberField k] {π π' : Cusp k (Fin n)} (h : CuspRepIso π π') : π = π' := by
  obtain ⟨e, he⟩ := h
  refine smo _ n π π' (.of_forall fun v => (B.locF _ n π' v).2.2.1 _ ?_)
  obtain ⟨g, j, j0, j1, j2⟩ := (B.locF _ n π v).1
  refine ⟨g, π'.1.subtype ∘ₗ e.toLinearMap ∘ₗ j.codRestrict π.1 j1, fun z => j0 (LinearMap.ext fun y => ?_),
    fun y => (e _).2, fun g y => he _ ⟨_, j1 y⟩ ⟨_, j1 _⟩ (j2 g y)⟩
  have : e ⟨j y, j1 y⟩ = 0 := Subtype.ext (LinearMap.congr_fun z y)
  exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 this)
def IsRegularAlgebraicConjSelfDualTwist (π : FC n) (e : ℤ) : Prop := π.π.IsRegularAlgebraic ∧ π.cc = π.π.dual.twAbs e
theorem sd_cm {π : FC n} (cm : IsCMField π.k) : IsRegularAlgebraicConjSelfDualTwist π 0 ↔ π.IsRegularAlgebraicConjSelfDualCM := by
  rw [IsRegularAlgebraicConjSelfDualTwist, FC.cc, dif_pos cm, Int.cast_zero, twAbs_zero]
  exact ⟨fun h => ⟨cm, h⟩, fun ⟨_, h⟩ => h⟩
theorem sd_tr {π : FC n} (t : IsTotallyReal π.k) {e} : IsRegularAlgebraicConjSelfDualTwist π e ↔ π.RegularAlgebraicEssSelfDual e := by
  rw [IsRegularAlgebraicConjSelfDualTwist, FC.cc, dif_neg (not_both π.fd t), FC.RegularAlgebraicEssSelfDual, and_iff_right t, eq_comm]
theorem sd_pol {π : FC n} (h : π.Pol) : IsRegularAlgebraicConjSelfDualTwist π 0 ∧ (IsTotallyReal π.k ∨ IsCMField π.k) :=
  h.elim (fun h => ⟨(sd_cm h.1).2 h, .inr h.1⟩) fun h =>
    ⟨(sd_tr h.1).2 ⟨h.1, h.2.1, by rw [Int.cast_zero, twAbs_zero, h.2.2]⟩, .inl h.1⟩
structure Cx : Prop where
  W : WeilGroupTheorems
  gr : GlobRec
  B : Bas
  G0 : GlobP0
variable (X : Cx)
include X
theorem Cx.K : GaloisRepresentationFacts := galoisRepresentationFacts_of_weilGroupTheorems X.W X.B X.G0
theorem sd_of {π : FC n} [NumberField F] {χ : Hecke F} {ν} {e : ℤ} (ra : π.π.IsRegularAlgebraic) (p : IsConjugateDualPair π F χ)
    (r : IsGaloisCharacterOfHecke ι χ ν) (m : ∀ g ∈ Gal π.k, ν g = eps l g ^ e) : IsRegularAlgebraicConjSelfDualTwist π e := by
  obtain ⟨h, -, χ', nm, i⟩ := p
  refine ⟨ra, (eq_of_cuspRepIso X.B X.G0.smo i).trans ?_⟩
  obtain ⟨k, fd, π⟩ := π
  have : NumberField k := { to_finiteDimensional := fd }
  refine X.K.satSMO n k fd _ _ ((ae_off l Fact.out).mono fun P hP hl => ?_)
  have O := X.K.parOps n (ptk k P hP)
  have : χ'.loc (ptk k P hP).v = (Hecke.abs k e).loc (ptk k P hP).v := MonoidHom.ext fun b => Units.ext (by
    obtain ⟨w', rfl⟩ := X.W.rc.surj (ptk k P hP) b
    have le : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨La.P.le h, rfl⟩
    have mm := (weil.sub _ _ le).1.le w'.2
    refine (congrArg Units.val (nm P hP _ _ (X.W.rc.norm _ _ le ⟨w', mm.1⟩ w' rfl))).trans ?_
    refine (r.2 P hP hl _).symm.trans (Eq.trans ?_ (abs_loc X.W.rc (ptk k P hP) w' e).symm)
    rw [m _ mm.2, eps_W (ptk k P hP) hl w'.2, ← _root_.zpow_mul]; simp)
  simp only [FC.sat, dif_pos hP]
  refine congrArg _ ((O _).2.2.2.1.trans (Eq.trans ?_ (O _).2.2.2.1.symm))
  refine congrArg _ (((O _).2.1 χ').trans (Eq.trans ?_ ((O _).2.1 (Hecke.abs k e)).symm))
  exact congrArg (fun c => SymmetricPowerDeduction.Loc.tenP _ (parameterOfQuasicharacter _ c)) this
theorem of_sd {π : FC n} [NumberField F] (h : Plus F π.k) {e : ℤ} (ev : IsCMField π.k → Even e) (s : IsRegularAlgebraicConjSelfDualTwist π e) :
    ∃ χ : Hecke F, IsPolarizedPair₂ π F χ ∧ ∀ (l : ℕ) [Fact l.Prime] ι, IsGaloisCharacterOfHecke ι χ (nu l π.k e n) := by
  obtain ⟨χ, a1, a2, a3, a4⟩ := ex_chi X.W X.gr h e n
  have sg : ∀ v, ∃ c, IsCx c ∧ (χ.re v (-1) : ℂ) = dl ℂ π.k c ^ n := fun v => by
    obtain ⟨φ, hφ⟩ := ext_emb v.1.embedding
    obtain ⟨c, hc⟩ := exists_conj φ
    refine ⟨c, ⟨φ, hc⟩, a3 v c ⟨φ, ?_, hc⟩ (P.cx h ⟨φ, hc⟩)⟩
    rw [show φ.comp (algebraMap F Qb) = v.1.embedding from RingHom.ext hφ, InfinitePlace.mk_embedding]
  have s1 : IsCMField π.k → ∀ v, χ.re v (-1) = (-1) ^ n := fun cm v => Units.ext (by
    obtain ⟨c, hc, e⟩ := sg v
    rw [e, dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField h cm hc)]; simp)
  refine ⟨χ, ⟨⟨h, fun v v' => ?_, _, a2, s.2 ▸ ⟨.refl _ _, fun _ _ _ h => h⟩⟩, fun cm => ⟨s1 cm, ?_⟩⟩, a1⟩
  · rcases h.2.1 with t | cm
    · obtain ⟨c, hc, e⟩ := sg v
      obtain ⟨c', hc', e'⟩ := sg v'
      exact Units.ext (by rw [e, e', quadraticCharacter_of_mem (complexConj_mem_gal_and_sq t hc).1, quadraticCharacter_of_mem (complexConj_mem_gal_and_sq t hc').1])
    · rw [s1 cm, s1 cm]
  · obtain ⟨a, rfl⟩ := ev cm
    exact ⟨a, fun x => by rw [a4, two_mul]⟩
theorem fr0 {π : FC n} {r : Rep n (Ol l)} (a : IsRep (Gal π.k) r)
    (h : ∀ P hP, (l : Zb) ∉ P → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP) :
    HasFr π.k ι (gen r) π.sat :=
  X.K.satGal.2 n l π ι _ (isRep_genericFibre a) ((ae_off l Fact.out).mono fun Q _ hl hQ => h Q hQ hl)
theorem iso0 {π : FC n} {r r' : Rep n (Ol l)} (h : IsGal0 π l ι r) (h' : IsGal0 π l ι r') :
    Iso (Gal π.k) (gen r) (gen r') :=
  X.K.bn n l _ ι _ _ _ π.fd (isRep_genericFibre h.rep) (isRep_genericFibre h'.rep) h.ss h'.ss (fr0 X h.rep h.ne) (fr0 X h'.rep h'.ne)
theorem rc_uniq [NumberField F] {χ : Hecke F} {ν ν'} (h : IsGaloisCharacterOfHecke ι χ ν) (h' : IsGaloisCharacterOfHecke ι χ ν') :
    ∀ g ∈ Gal F, ν g = ν' g := fun _ hg =>
  GaloisRepresentationBasics.dense_frob X.W.cheb inferInstance h.1.2.2 h'.1.2.2 ((ae_off l Fact.out).mono fun P hP hl φ hφ =>
    have m : φ⁻¹ ∈ (ptk F P hP).W := inv_mem (Subgroup.subset_closure hφ)
    ι.injective ((h.2 P hP hl ⟨_, m⟩).trans (h'.2 P hP hl ⟨_, m⟩).symm)) hg
variable (H : PolarizedGaloisRepExistenceWtDivFour)
include H
theorem ex0 (hn : 0 < n) {π : FC n} (h : Plus F π.k) {e : ℤ} (ev : IsCMField π.k → Even e) (s : IsRegularAlgebraicConjSelfDualTwist π e) :
    (∃ ρ, IsGal0 π l ι ρ) ∧ ∀ ρ, IsGal0 π l ι ρ → IsTotallyOddPolarized π.k (gen ρ) (nu l π.k (1 - n + e) n) := by
  have := P.fd h
  have := nf F
  obtain ⟨χ, p, r⟩ := of_sd X h ev s
  obtain ⟨ρ, ν, a, b, d⟩ := H n π F χ l ι hn s.1 p
  exact ⟨⟨ρ, b⟩, fun ρ' b' c hc => polAt_iso h hc (iso0 X b b')
    (fun g hg => by rw [rc_uniq X a (r l ι) g hg, nu_add]) (d c hc)⟩
theorem gal_of (hn : 0 < n) {π : FC n} {ρ} (g : IsGal0 π l ι ρ) : IsGal π l ι ρ := by
  refine ⟨g.rep, g.ss, ⟨fun p => ?_, fun e p => ?_⟩, g.ne, g.pure, g.dR, g.iw⟩
  · obtain ⟨F, h⟩ := ex_plus π.fd (sd_pol p).2
    exact (odd_zero hn).1 ((todd_iff h fun _ => Even.zero).1
      ((ex0 X H hn h (fun _ => Even.zero) (sd_pol p).1).2 ρ g))
  · have h := plus_self π.fd p.1
    have ev : IsCMField π.k → Even e := fun c => (not_both π.fd p.1 c).elim
    exact (todd_iff h ev).1 ((ex0 X H hn h ev ((sd_tr p.1).2 p)).2 ρ g)
theorem polarizedGaloisRepExistence_holds : PolarizedGaloisRepExistence := fun n π l _ ι hn p => by
  obtain ⟨ρ, g⟩ : ∃ ρ, IsGal0 π l ι ρ := by
    rcases p with p | ⟨e, p⟩
    · obtain ⟨F, h⟩ := ex_plus π.fd (sd_pol p).2
      exact (ex0 X H hn h (fun _ => Even.zero) (sd_pol p).1).1
    · exact (ex0 X H hn (plus_self π.fd p.1) (fun c => (not_both π.fd p.1 c).elim) ((sd_tr p.1).2 p)).1
  exact ⟨ρ, gal_of X H hn g⟩
theorem gal_r (hn : 0 < n) {π : FC n} (p : π.Pol ∨ ∃ e, π.RegularAlgebraicEssSelfDual e) : IsGal0 π l ι (π.r l ι) :=
  have g : IsGal π l ι (π.r l ι) := Classical.epsilon_spec (polarizedGaloisRepExistence_holds X H n π l ι hn p)
  ⟨g.rep, g.ss, g.ne, g.pure, g.dR, g.iw⟩
theorem b2 (H2 : B2') : B2 := fun n π l _ ι P hP o p hl => by
  obtain ⟨F, h⟩ := ex_plus π.fd (sd_pol p).2
  have := La.P.fd h
  have := nf F
  obtain ⟨χ, q, -⟩ := of_sd X h (fun _ => Even.zero) (sd_pol p).1
  obtain ⟨a, ha⟩ := (sd_pol p).1.1
  obtain ⟨ρ, r1, r2, r3⟩ := H2 n π F χ l ι a o.pos ha (.inl o) q.1
  have g := gal_r (ι := ι) X H o.pos (.inl p)
  obtain ⟨Y, hY⟩ := X.K.bn n l _ ι _ _ _ π.fd (isRep_genericFibre r1) (isRep_genericFibre g.rep) r2 g.ss
    (fr0 X r1 fun P hP => (r3 P hP).1) (fr0 X g.rep g.ne)
  obtain ⟨V, v1, v2⟩ := (r3 P hP).2 hl
  refine ⟨V, ⟨⟨π.fd, hP, hl, g.rep.mono inf_le_right⟩, fun j hj => ?_⟩, v2⟩
  exact (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) (v1.2 j hj).1.1 le_rfl fun _ a => hY _ a.2).2.2.2.2 _ _ (v1.2 j hj)
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
theorem transfer_index_two_apply {Γ A : Type} [Group Γ] [CommGroup A] {H : Subgroup Γ} {c : Γ} (hc : c ∉ H) (cc : c * c = 1)
    (idx : ∀ s t, s ∉ H → t ∉ H → s * t ∈ H) :
    ∃ _ : H.FiniteIndex, ∀ (ψ : H →* A) (Ψ : Γ → A), (∀ h : H, ψ h = Ψ h) →
      (∀ g ∈ H, ψ.transfer g = Ψ g * Ψ (c * g * c)) ∧ ψ.transfer c = 1 := by
  have e1 : ∀ g : Γ, (g : Γ ⧸ H) = (1 : Γ) ↔ g ∈ H := fun g => by rw [QuotientGroup.eq]; simp
  have e2 : ∀ q : Γ ⧸ H, q = (1 : Γ) ∨ q = c := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact or_iff_not_imp_left.2 fun n => QuotientGroup.eq.2 (idx _ _ (mt inv_mem_iff.1 (mt (e1 g).2 n)) hc)
  have fin : Finite (Γ ⧸ H) := Set.finite_univ_iff.1 ((Set.toFinite {((1 : Γ) : Γ ⧸ H), (c : Γ ⧸ H)}).subset
    fun q _ => e2 q)
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine ⟨this, fun ψ Ψ h => ?_⟩
  let f : Γ ⧸ H → Γ := fun q => if q = (1 : Γ) then 1 else c
  have hf : ∀ q, (f q : Γ ⧸ H) = q := fun q => by
    by_cases a : q = (1 : Γ)
    · simp [f, a]
    · simp only [f, if_neg a]; exact ((e2 q).resolve_left a).symm
  have ne : ((1 : Γ) : Γ ⧸ H) ≠ c := fun e => hc ((e1 c).1 e.symm)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have key : ∀ g, ψ.transfer g = Ψ (g * f (g⁻¹ : Γ)) * Ψ (c * (g * f (g⁻¹ * c : Γ))) := fun g => by
    rw [MonoidHom.transfer_def ψ ⟨_, Subgroup.isComplement_range_left hf⟩, Subgroup.leftTransversals.diff]
    simp only [h, Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply hf]
    rw [Finset.prod_congr (s₂ := {((1 : Γ) : Γ ⧸ H), (c : Γ ⧸ H)})
      (Finset.ext fun q => by simpa using e2 q) fun _ _ => rfl, Finset.prod_pair ne]
    simp [f, ne.symm, ci]
  refine ⟨fun g hg => ?_, ?_⟩
  · have a : ¬ ((g⁻¹ * c : Γ) : Γ ⧸ H) = (1 : Γ) := fun e => hc ((mul_mem_cancel_left (inv_mem hg)).1 ((e1 _).1 e))
    rw [key]; simp only [f, if_neg a, if_pos ((e1 _).2 (inv_mem hg)), mul_one, mul_assoc]
  · have o : Ψ 1 = 1 := (h 1).symm.trans (map_one ψ)
    rw [key]; simp [f, ci, ne.symm, cc, o]
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ} {R R' : Rep n (Ql l)} {μ : G → Ql l} {e : ℤ}
theorem iso_cyclotomicTwist {H : Subgroup G} (h : Iso H R R') (a : ℤ) : Iso H (twE R a) (twE R' a) :=
  h.imp fun X h g hg => Units.ext (by simp [cyclotomicTwist_val₃, h g hg])
theorem regularAlgebraic_cuspForm_twist_abs_int (K : GaloisRepresentationFacts) {π : FC n} (h : π.π.IsRegularAlgebraic) (a : ℤ) : (π.π.twAbs a).IsRegularAlgebraic := by
  rw [(K.wtOps _ n _).2.2.2.1] at h ⊢
  intro τ
  obtain ⟨M, h1, h2⟩ := h τ
  refine ⟨M.map (· + a), h1.map (add_left_injective _), ?_⟩
  rw [inf_tw _ K, h2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp; ring
def IsAutomorphicConjSelfDualTwist (k : Fld) (e : ℤ) (ι : Ql l ≃+* ℂ) (R : Rep n (Ql l)) : Prop :=
  ∃ (π : FC n) (ρ : Rep n (Ol l)), π.k = k ∧ IsRegularAlgebraicConjSelfDualTwist π e ∧ IsGal0 π l ι ρ ∧ Iso (Gal k) R (gen ρ)
variable (X : Cx)
include X
theorem conjSelfDualTwist_of_polarizedAutomorphic {π : FC n} {ρ} (h : PA F π ι ρ μ) (m : ∀ g ∈ Gal π.k, μ g = eps l g ^ (1 - n + e)) :
    IsRegularAlgebraicConjSelfDualTwist π e ∧ IsGal0 π l ι ρ := by
  obtain ⟨_, χ, ν, a1, a2, a3, a4, a5⟩ := h
  refine ⟨sd_of X a1 a2.1 a3 fun g hg => mul_left_cancel₀ (zpow_ne_zero (1 - (n : ℤ)) (eps_ne g)) ?_, a4⟩
  rw [← a5 g (gal_anti (P.le a2.1.1) hg), m g hg, zpow_add₀ (eps_ne g)]
theorem polarizedAutomorphic_of_conjSelfDualTwist {π : FC n} {ρ} (h : Plus F π.k) (ev : IsCMField π.k → Even e) (s : IsRegularAlgebraicConjSelfDualTwist π e) (g : IsGal0 π l ι ρ)
    (m : ∀ g ∈ Gal F, μ g = nu l π.k (1 - n + e) n g) : PA F π ι ρ μ := by
  have := P.fd h
  have := nf F
  obtain ⟨χ, p, r⟩ := of_sd X h ev s
  exact ⟨this, χ, _, s.1, p, r l ι, g, fun g hg => by rw [m g hg, nu_add]⟩
theorem automorphic_iff_conjSelfDualTwist (h : Plus F k) (ev : IsCMField k → Even e) (m : ∀ g ∈ Gal F, μ g = nu l k (1 - n + e) n g) :
    Aut' F k ι R μ ↔ IsAutomorphicConjSelfDualTwist k e ι R := by
  refine exists₂_congr fun π ρ => and_congr_right fun hk => ?_
  subst hk
  rw [← and_assoc]
  exact and_congr_left fun _ => ⟨fun p => conjSelfDualTwist_of_polarizedAutomorphic X p fun g hg => by
    rw [m g (gal_anti (P.le h) hg), nu_mem hg], fun p => polarizedAutomorphic_of_conjSelfDualTwist X h ev p.1 p.2 m⟩
variable (H : PolarizedGaloisRepExistenceWtDivFour) (hn : 0 < n)
include H hn
omit H hn in
theorem sd_shift {π : FC n} (s : IsRegularAlgebraicConjSelfDualTwist π e) (a : ℤ) : IsRegularAlgebraicConjSelfDualTwist ⟨π.k, π.fd, π.π.twAbs a⟩ (e + 2 * a) := by
  refine ⟨regularAlgebraic_cuspForm_twist_abs_int X.K s.1 a, ?_⟩
  have c1 : FC.cc ⟨π.k, π.fd, π.π.twAbs a⟩ = π.cc.twAbs a := by
    by_cases cm : IsCMField π.k
    · rw [FC.cc, FC.cc, dif_pos cm, dif_pos cm]; exact ArthurClozelStrongLifting.cusp_conj_twAbs _ _ _
    · rw [FC.cc, FC.cc, dif_neg cm, dif_neg cm]
  refine c1.trans ?_
  show _ = (π.π.twAbs a).dual.twAbs _
  rw [s.2, twAbs_dual, twAbs_add, twAbs_add]
  exact congrArg _ (by push_cast; ring)
omit H hn in
theorem sat_shift' (π : FC n) (a : ℤ) : ForAlmostAllPrimes₂ fun P => (π.sat P).map (· * (GaloisComparison.qq π.k P : ℂ) ^ (-a)) =
    FC.sat ⟨π.k, π.fd, π.π.twAbs a⟩ P := by
  refine ((X.K.satOps n π.k π.fd π.π).2.1 a).mono fun P _ h => ?_
  rw [Complex.ofReal_intCast, ← Int.cast_neg, Complex.cpow_intCast] at h
  exact h.symm
theorem shift (h : Plus F k) (ev : IsCMField k → Even e) (a : ℤ) (p : IsAutomorphicConjSelfDualTwist k e ι R) :
    IsAutomorphicConjSelfDualTwist k (e + 2 * a) ι (twE R a) := by
  obtain ⟨π, ρ, rfl, s, g, i⟩ := p
  have s' := sd_shift X s a
  obtain ⟨ρ', g'⟩ := (ex0 (ι := ι) X H hn (π := ⟨π.k, π.fd, π.π.twAbs a⟩) h
    (fun c => (ev c).add (even_two_mul a)) s').1
  refine ⟨⟨π.k, π.fd, π.π.twAbs a⟩, ρ', rfl, s', g', (iso_cyclotomicTwist i a).trans ?_⟩
  obtain ⟨t1, t2, t3⟩ := (X.K.fr n l _ ι _ _ π.fd (isRep_genericFibre g.rep) (fr0 X g.rep g.ne)).2.2.2.2.1 a
  exact X.K.bn n l _ ι _ _ _ π.fd t1 (isRep_genericFibre g'.rep) (t2 g.ss) g'.ss
    ((X.K.fr n l _ ι _ _ π.fd t1 t3).2.1 _ (sat_shift' X π a)) (fr0 X g'.rep g'.ne)
theorem conjSelfDualTwist_iff_of_totallyReal (t : IsTotallyReal k) : IsAutomorphicConjSelfDualTwist k e ι R ↔ IsAutomorphicTotallyReal k e ι R :=
  ⟨fun ⟨π, ρ, hk, s, g, i⟩ => by
    subst hk
    exact ⟨π, rfl, (sd_tr t).1 s, i.trans (iso0 X g (gal_r X H hn (.inr ⟨e, (sd_tr t).1 s⟩)))⟩,
   fun ⟨π, hk, s, i⟩ => ⟨π, _, hk, (sd_tr s.1).2 s, gal_r X H hn (.inr ⟨e, s⟩), i⟩⟩
theorem conjSelfDualTwist_iff_of_cm (t : IsCMField k) : IsAutomorphicConjSelfDualTwist k 0 ι R ↔ Aut k ι R :=
  ⟨fun ⟨π, ρ, hk, s, g, i⟩ => by
    subst hk
    exact ⟨π, rfl, .inl ((sd_cm t).1 s), i.trans (iso0 X g (gal_r X H hn (.inl (.inl ((sd_cm t).1 s)))))⟩,
   fun ⟨π, hk, s, i⟩ => ⟨π, _, hk, (sd_pol s).1, gal_r X H hn (.inl s), i⟩⟩
theorem aut_iff (h : Plus F k) (t : IsCMField k) (a : ℤ)
    (m : ∀ g ∈ Gal F, μ g = nu l k (1 - n + -(2 * a)) n g) : Aut' F k ι R μ ↔ Aut k ι (twE R a) := by
  have ev : IsCMField k → Even (-(2 * a)) := fun _ => (even_two_mul a).neg
  rw [automorphic_iff_conjSelfDualTwist X h ev m, ← conjSelfDualTwist_iff_of_cm X H hn t]
  refine ⟨fun p => by simpa using shift X H hn h ev a p, fun p => ?_⟩
  have := shift X H hn h (fun _ => Even.zero) (-a) p
  have e := cyclotomicTwist_neg_cancel₂ R (-a)
  rw [neg_neg] at e
  simpa [e] using this
theorem polarized_automorphic_iff_of_cm (h : Plus F k) (t : IsCMField k)
    (m : ∀ g ∈ Gal F, μ g = nu l k (1 - n + 0) n g) : Aut' F k ι R μ ↔ Aut k ι R := by
  rw [automorphic_iff_conjSelfDualTwist X h (fun _ => Even.zero) m, conjSelfDualTwist_iff_of_cm X H hn t]
omit X H in
theorem isPolarized_of_polarizedOdd (h : Plus F k) (p : PolOdd k R) : IsPolarizedPair k R (nu l k (1 - n + 0) n) :=
  TOdd.isPolarizedPair_of_TOdd ((todd_iff h fun _ => Even.zero).2 ((odd_zero hn).2 p))
omit hn
theorem automorphyTwist_of_polarized (H1 : PolarizedAutomorphyTwist) : AutomorphyTwist := fun n F E₀ l _ ι R ψ a hn hF hE r p rψ u pc m => by
  obtain ⟨h, cm⟩ := plus_sup hF hE
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have ch : IsHom (Gal (F ⊔ E₀)) ψ := fun a ha b hb => Units.ext (by
    simpa [TensorProductLifting.dg] using congrArg (·.val 0 0) (rψ.1 a ha b hb))
  have := H1 n F _ l ι R _ (fun g => eps l g ^ (-(2 * a : ℤ))) ψ hn h r (nu_chr h _ _) (isPolarized_of_polarizedOdd hn h p) rψ
    ⟨u, fun P hP hl => by
      obtain ⟨k', a1, a2, a3⟩ := pc P hP hl
      obtain ⟨M, d⟩ := PadicHodge.exists_deRham_weights (PadicHodge.local_admissibility_laws l) ⟨a2, hP, hl⟩ fun j hj => (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (a3.2 j hj)
      exact ⟨M, PadicHodge.dR_descent_of_le (PadicHodge.local_admissibility_laws l) ⟨h.1, hP, hl⟩ a1 (rψ.mono inf_le_right) d⟩⟩
    (fun _ => ⟨?_, -a, ⊥, inferInstance, fun g _ => by simp⟩) fun t => (not_both h.1 t cm).elim
  · rw [polarized_automorphic_iff_of_cm X H hn h cm fun _ _ => rfl, aut_iff X H hn h cm a fun g _ => by
      rw [Pi.mul_apply, mul_comm, nu_add]; congr 1; ring] at this
    exact this
  obtain ⟨fi, tr⟩ := transfer_index_two_apply (A := (Ol l)ˣ) (H := (Gal (F ⊔ E₀)).subgroupOf (Gal F)) (c := ⟨c, P.cx h hc⟩)
    (P.complexConj_not_mem_gal_of_isCMField h cm hc) (Subtype.ext (complexConjugation_sq hc)) fun s t => P.idx h s.2 t.2
  let ψ' : (Gal (F ⊔ E₀)).subgroupOf (Gal F) →* (Ol l)ˣ := ⟨⟨fun g => ψ g, ch.one⟩, fun a b => ch _ a.2 _ b.2⟩
  obtain ⟨t1, t2⟩ := tr ψ' (fun g => ψ g) fun _ => rfl
  have k1 : ∀ g : Gal F, g.1 ∈ Gal (F ⊔ E₀) → eps l g ^ (-(2 * a : ℤ)) = ((ψ'.transfer g : (Ol l)ˣ) : Ol l) :=
    fun g hg => by
      rw [t1 g hg, _root_.zpow_neg, show (2 * a : ℤ) = (2 * a : ℕ) by simp, zpow_natCast]
      exact inv_eq_of_mul_eq_one_right (by simpa using m c hc g hg)
  refine ⟨fi, ψ', fun _ => rfl, fun g => ?_⟩
  by_cases hg : g.1 ∈ Gal (F ⊔ E₀)
  · exact k1 g hg
  · have := k1 (g * ⟨c, P.cx h hc⟩) (P.two h hc g.2 hg)
    rw [map_mul, t2, mul_one, Subgroup.coe_mul, GaloisComparison.eps_mul, mul_zpow, cyclotomic_complexConjugation hc,
      Even.neg_one_zpow (even_two_mul _).neg, mul_one] at this
    exact this
omit X H in
theorem nu_res {F F' E₀ : Fld} (le : F ≤ F') (e j) : ∀ g ∈ Gal F', nu l (F ⊔ E₀) e j g = nu l (F' ⊔ E₀) e j g :=
  fun g hg => by simp [nu, dl, mem_Gal_sup, hg, gal_anti le hg]
omit X H in
theorem sol_sup {F F' E₀ : Fld} (hE : FiniteDimensional ℚ ↥(F ⊔ E₀)) (s : SolStep F F') :
    SolStep (F ⊔ E₀) (F' ⊔ E₀) := by
  have := solStep_sup hE s
  rwa [sup_eq_left.2 le_sup_left, sup_right_comm, sup_eq_right.2 s.1] at this
theorem automorphySolubleDescent_of_polarized (H2 : PolarizedAutomorphySolubleBaseChange) : AutomorphySolubleDescent := fun n F F' l _ ι R hn hF hF' s => by
  replace hn := hn.pos
  refine ⟨fun E₀ hE r p i => ?_, fun e r p i => ?_⟩
  · obtain ⟨h, cm⟩ := plus_sup hF hE
    obtain ⟨h', cm'⟩ := plus_sup hF' hE
    rw [← polarized_automorphic_iff_of_cm X H hn h cm fun _ _ => rfl, ← polarized_automorphic_iff_of_cm X H hn h' cm' (nu_res s.1 _ _)]
    exact H2 n F _ F' _ l ι R _ hn h h' (fun _ => cm) (sol_sup h.1 s) r (nu_chr h _ _) (isPolarized_of_polarizedOdd hn h p) i
  · have h := plus_self hF.1 hF.2
    have h' := plus_self hF'.1 hF'.2
    have ev : IsCMField F → Even e := fun c => (not_both hF.1 hF.2 c).elim
    have n' : ¬ IsCMField F' := not_both hF'.1 hF'.2
    rw [← conjSelfDualTwist_iff_of_totallyReal X H hn hF.2, ← conjSelfDualTwist_iff_of_totallyReal X H hn hF'.2, ← automorphic_iff_conjSelfDualTwist X h ev fun _ _ => rfl,
      ← automorphic_iff_conjSelfDualTwist X h' (fun c => (n' c).elim) fun g hg => (nu_mem (gal_anti s.1 hg)).trans (nu_mem hg).symm]
    exact H2 n F _ F' _ l ι R _ hn h h' (fun c => (n' c).elim) s r (nu_chr h _ _) (TOdd.isPolarizedPair_of_TOdd ((todd_iff h ev).2 p)) i
omit H in
theorem isPolarizedPair_nu_of_aut (H : PolarizedGaloisRepExistenceWtDivFour) (hn : 0 < n) (h : Plus F k) (p : Aut k ι R) : IsPolarizedPair k R (nu l k (1 - n + 0) n) := by
  obtain ⟨π, rfl, s, i⟩ := p
  exact TOdd.isPolarizedPair_of_TOdd fun c hc => polAt_iso h hc i.symm (fun _ _ => rfl)
    ((ex0 X H hn h (fun _ => Even.zero) (sd_pol s).1).2 _ (gal_r X H hn (.inl s)) c hc)
theorem automorphyInduction_of_polarized (H4 : PolarizedAutomorphyInduction) : AutomorphyInduction := fun n d F F' E₀ σ l _ ι r R _ on od hF hE cy rr ir ind au => by
  obtain ⟨h, cm⟩ := plus_sup hF hE
  obtain ⟨h', cm'⟩ := plus_sup cy.tr hE
  have hn := Nat.mul_pos on.pos od.pos
  obtain ⟨b, rfl⟩ := od
  have e1 : (n * (2 * b + 1) - n) / 2 = n * b := by
    rw [show n * (2 * b + 1) = 2 * (n * b) + n by ring]; omega
  have := (H4 n _ F _ F' _ σ l ι r R _ on.pos h h' (fun _ => ⟨cm, by simp⟩) (sol_sup h.1 cy.sol) cy.mem
    (fun g hg => ?_) rr ir (nu_chr h _ _) ind (isPolarizedPair_nu_of_aut X H hn h au)
    ((polarized_automorphic_iff_of_cm X H hn h cm fun _ _ => rfl).2 au)).1
  · rw [e1]
    refine (aut_iff X H on.pos h' cm' _ fun g hg => ?_).1 this
    rw [nu_res cy.sol.1 _ _ g hg, nu, nu]
    congr 1
    · congr 1; push_cast; ring
    · rw [mul_comm, pow_mul, pow_succ, pow_mul, sq, dl_mul_self_eq_one, one_pow, one_mul]
  · obtain ⟨ξ, x1, x2, x3⟩ := cy.hom
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    have : ∀ i, (σ i)⁻¹ * g ∈ Gal (F' ⊔ E₀) ↔ ((i.val : ZMod (2 * b + 1)) = (ξ g).toAdd) := fun i => by
      obtain ⟨s1, s2⟩ := mem_Gal_sup.1 (cy.mem i)
      rw [mem_Gal_sup, and_iff_left (mul_mem (inv_mem s2) g2), ← x2 _ (mul_mem (inv_mem s1) g1),
        x1 _ (inv_mem s1) _ g1, x1.inv s1, x3, inv_mul_eq_one]
      rfl
    simp only [this]
    exact ⟨⟨_, ZMod.val_lt (ξ g).toAdd⟩, ZMod.natCast_zmod_val (ξ g).toAdd, fun i hi => Fin.ext
      ((ZMod.val_natCast_of_lt i.2).symm.trans (congrArg ZMod.val hi))⟩
end AutomorphicRepresentationsGL.La
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.La
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {n l : ℕ} [Fact l.Prime] {F k : Fld} {c : G} {ι : Ql l ≃+* ℂ}
theorem exists_potentially_unramified (W : WeilGroupTheorems) (k : Fld) (fd) (P hP) (φ : Par (ptP k fd P hP)) (h : ∀ a ∈ φ, a.1.2 = 0) :
    ∃ k' fd', k ≤ k' ∧ SymmetricPowerDeduction.Loc.Unr (resP (ptP k fd P hP) (ptP k' fd' P hP) 1 φ) := by
  obtain ⟨V, -, e⟩ := W.par.surj _ φ
  have n0 : V.N = 0 := (GaloisRepresentationBasics.N_iff V).2 fun a ha => h a (Multiset.mem_of_le e.le ha)
  obtain ⟨N, fN, hN⟩ := V.smooth
  refine ⟨k ⊔ N, fd_sup fd fN, le_sup_left, ?_⟩
  let x := ptP k fd P hP
  let y := ptP (k ⊔ N) (fd_sup fd fN) P hP
  have le : y.W ≤ x.W := fun g hg => ((weil.sub x y ⟨le_sup_left, rfl⟩).1.le hg).1
  have t : ∀ g : y.W, (g : G) ∈ LocalInertiaGroup y.k y.P → V.ρ (Subgroup.inclusion le g) = 1 := fun g hg =>
    hN _ ⟨hg.1, (mem_Gal_sup.1 hg.2).1⟩ (mem_Gal_sup.1 hg.2).2
  let V' : WeilDeligneRep₂ y.k y.P ℂ _ := ⟨V.ρ.comp (Subgroup.inclusion le), 0, ⟨⊥, inferInstance, fun g a _ => t g a⟩,
    IsNilpotent.zero, fun _ => by simp⟩
  have : resP x y 1 φ = V'.par := GaloisRepresentationBasics.Z_ext fun s g hg => by
    refine (Z_res weil (x := x) (y := y) (s := 1) ⟨le_sup_left, one_mem _, (one_smul _ _).symm⟩ φ s g).trans ?_
    rw [restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, WeilDeligneTheory.P.par_N0 V' rfl,
      invariant_parameterOfCharacter weil y (b := False) ⟨V'.ρ, V'.smooth, False.elim, rfl⟩, ch, subgroupExtendByZero_of_mem₂ _ hg]
    refine (congrArg (Z x · s g) (e.symm.trans (WeilDeligneTheory.P.par_N0 V n0))).trans ?_
    refine (invariant_parameterOfCharacter weil x (b := False) ⟨V.ρ, V.smooth, False.elim, rfl⟩ s g).trans ?_
    rw [ch, subgroupExtendByZero_of_mem₂ _ (le hg)]; rfl
  exact this ▸ (GaloisRepresentationBasics.unr_of V' rfl t).1
theorem norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have b : ∀ g, ‖eps l g‖ ≤ 1 := fun g => let ⟨e, h, _⟩ := eps_res (l := l) g; h ▸ mem_padicClosureIntegers_iff_norm_le_one₂.1 e.2
  have := congrArg norm (GaloisComparison.eps_mul l g g⁻¹)
  rw [mul_inv_cancel, GaloisComparison.eps_one, norm_one, norm_mul] at this
  nlinarith [b g, b g⁻¹, norm_nonneg (eps l g), norm_nonneg (eps l g⁻¹)]
def nuIntegral (l : ℕ) [Fact l.Prime] (k : Fld) (e : ℤ) (j : ℕ) (g : G) : Ol l := ⟨nu l k e j g, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
  rw [nu, norm_mul, norm_zpow, norm_eps, norm_pow]; unfold dl; split_ifs <;> simp)⟩
def nub (l : ℕ) [Fact l.Prime] (k : Fld) (e : ℤ) (j : ℕ) (g : G) : kl l := IsLocalRing.residue _ (nuIntegral l k e j g)
theorem isResidualCharacter_polarization (e j) : IsResidualCharacter F (nu l k e j) (nub l k e j) := fun _ _ => ⟨_, rfl, rfl⟩
theorem ev_nu (h : Plus F k) (m j) : IsCyclotomicPowerModTwoUpToFinite F (nu l k (m + 0) j) m :=
  ⟨0, k, h.1, fun g hg => by rw [nu_mem hg.2]; rfl⟩
theorem polAt_red (hn : 0 < n) (h : Plus F k) (hc : IsCx c) {ρ : Rep n (Ol l)} {μ : G → Ol l}
    (i : Irr (Gal k) (red ρ)) (p : PolAt k (gen ρ) (fun g => μ g) c 1) :
    PolAt k (red ρ) (fun g => IsLocalRing.residue _ (μ g)) c 1 := by
  obtain ⟨-, p2, J, s, d, p⟩ := p
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨⟨a, b⟩, -, m⟩ := Finset.univ.exists_max_image (fun x : Fin n × Fin n => ‖J x.1 x.2‖) Finset.univ_nonempty
  have j0 : J a b ≠ 0 := fun e => d (by
    rw [show J = 0 from Matrix.ext fun i j => norm_le_zero_iff.1 (by simpa [e] using m (i, j) (by simp))]; simp)
  let J0 : Matrix (Fin n) (Fin n) (Ol l) := of fun i j => ⟨J i j / J a b, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (m (i, j) (by simp)) (norm_nonneg _))⟩
  have e0 : (algebraMap (Ol l) (Ql l)).mapMatrix J0 = (J a b)⁻¹ • J := by
    ext i j; simp [J0, div_eq_inv_mul]
  have inj : Function.Injective ((algebraMap (Ol l) (Ql l)).mapMatrix (m := Fin n)) :=
    fun _ _ h => Matrix.map_injective Subtype.val_injective h
  have q : ∀ g ∈ Gal k, (ρ g).valᵀ * J0 * (ρ (c * g * c)).val = μ g • J0 := fun g hg => inj (by
    rw [map_mul, map_mul, e0, Matrix.mul_smul, Matrix.smul_mul]
    refine (congrArg _ (p g hg)).trans ?_
    rw [smul_comm, ← e0]; ext i j; simp)
  let r := (IsLocalRing.residue (Ol l)).mapMatrix (m := Fin n)
  have q' : ∀ g ∈ Gal k, (red ρ g).valᵀ * r J0 * (red ρ (c * g * c)).val =
      IsLocalRing.residue _ (μ g) • r J0 := fun g hg => by
    have := congrArg r (q g hg)
    rw [map_mul, map_mul] at this
    refine this.trans ?_
    ext i j; simp [r]
  refine ⟨.inl rfl, fun cm => ?_, r J0, ?_, ?_, q'⟩
  · rw [← map_neg, ← map_one (IsLocalRing.residue _)]
    exact congrArg _ (Subtype.ext (p2 cm))
  · ext i j
    have := congrFun (congrFun s i) j
    simp only [transpose_apply, one_smul] at this
    simp [r, J0, this]
  rcases i (LinearMap.ker (Matrix.mulVecLin (r J0))) (fun g hg v hv => by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have := congrArg (· *ᵥ v) (q' _ (P.conj_mul_conj_mem_gal h hc hg))
    simp only [show c * (c * g * c) * c = g by
      rw [← mul_assoc, ← mul_assoc, complexConjugation_sq hc, one_mul, mul_assoc, complexConjugation_sq hc, mul_one], smul_mulVec, hv, smul_zero,
      ← mulVec_mulVec] at this
    exact Matrix.eq_zero_of_mulVec_eq_zero (by
      rw [det_transpose]; exact GeneralLinearGroup.det_ne_zero _) this) with h1 | h1
  · intro h0
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv ((Submodule.eq_bot_iff _).1 h1 v hv')
  · have : Pi.single b 1 ∈ LinearMap.ker (Matrix.mulVecLin (r J0)) := h1 ▸ Submodule.mem_top
    have := congrFun this a
    have e : J0 a b = 1 := Subtype.ext (div_self j0)
    simp [r, e] at this
theorem connects_of_iso {P} {a b b' : Rep n (Ol l)} (i : Iso (loc k P) b b') (r : IsRep (loc k P) b')
    (h : LocalLiftingRing.simB phD n l k P a b) : LocalLiftingRing.simB phD n l k P a b' := by
  obtain ⟨fd, hP, r1, -, s1, s2⟩ := h
  have ig := i.gen
  obtain ⟨Y, hY⟩ := i
  have e : ∀ X, ∀ g ∈ loc k P, LocalLiftingRing.cj (X * Y⁻¹) b' g = LocalLiftingRing.cj X b g := fun X g hg => by
    simp only [LocalLiftingRing.cj, hY g hg]; group
  refine ⟨fd, hP, r1, r, fun hl => ?_, fun hl => ?_⟩
  · obtain ⟨X, a1, E, R, ρ, a2, a3, x1, x2, a4, a5, a6⟩ := s1 hl
    exact ⟨X * Y⁻¹, fun g hg => by rw [← a1 g hg, red, red, e X g hg], E, R, ρ, a2, a3, x1, x2, a4,
      fun g hg => by rw [a5 g hg, gen, gen, e X g hg], a6⟩
  · obtain ⟨X, a1, p1, ⟨k', l1, f1, p2⟩, w, d1, d2, k'', l2, f2, E, R, ρ, I, a2, a3, a4, a5, x1, x2, b1, b2, b3⟩ :=
      s2 hl
    have lm : loc k' P ≤ loc k P := inf_le_inf_left _ (gal_anti l1)
    exact ⟨X * Y⁻¹, fun g hg => by rw [← a1 g hg, red, red, e X g hg], p1,
      ⟨k', l1, f1, PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) f1 le_rfl (ig.mono lm) p2⟩, w, d1,
      PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fd le_rfl ig d2, k'', l2, f2, E, R, ρ, I, a2, a3, a4, a5, x1, x2, b1,
      fun g hg => by rw [b2 g hg, gen, gen, e X g hg], b3⟩
variable (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour)
include X H
theorem potDiagonalizablyAutomorphic_of_racsdc (hn : 0 < n) {π : FC n} (h : Plus F π.k) (s : π.IsRegularAlgebraicConjSelfDualCM) (p : π.PD l ι) :
    PotDiagonalizablyAutomorphic F π ι (π.r l ι) (nu l π.k (1 - n + 0) n) :=
  ⟨polarizedAutomorphic_of_conjSelfDualTwist X h (fun _ => Even.zero) ((sd_cm s.1).2 s) (gal_r X H hn (.inl (.inl s))) fun _ _ => rfl,
    fun P hP hl => exists_potentially_unramified X.W π.k π.fd P hP _ (p P hP hl).1, fun P hP hl => (p P hP hl).2⟩
theorem diagonalizableAutomorphyLifting_of_potDiagonalizable (H1 : PotDiagonalizableAutomorphyLifting₂) : PotDiagonalizableAutomorphyLifting := fun n F E₀ l _ ι R π hn hF hE hl z r p u pd i hk s q e => by
  obtain ⟨h, cm⟩ := plus_sup hF hE
  obtain ⟨π', ρ, a1, a2, a3⟩ := H1 n F _ l ι R _ _ hn h cm r (nu_chr h _ _) (ev_nu h _ _) (isPolarized_of_polarizedOdd hn h p) u
    (TensorProductLifting.irr_gen (i.mono inf_le_left)) pd i hl z (isResidualCharacter_polarization _ _)
    ⟨π, _, _, hk, hk ▸ potDiagonalizablyAutomorphic_of_racsdc X H hn (hk ▸ h) s q, e, isResidualCharacter_polarization _ _⟩
  exact (polarized_automorphic_iff_of_cm X H hn h cm fun _ _ => rfl).1 ⟨π', ρ, a1, a2.1, a3⟩
theorem changeOfWeightAndLevel_of_potDiagonalizable (H1 : PotDiagonalizableChangeOfWeightLevel) : ChangeOfWeightAndLevel := fun n F E₀ l _ ι π T ρ hn hF hE hl z hk s q i t1 t2 t3 t4 => by
  obtain ⟨h, cm⟩ := plus_sup hF hE
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have i' := i.mono inf_le_left
  have po : IsTotallyOddPolarized (F ⊔ E₀) (gen (π.r l ι)) (nu l (F ⊔ E₀) (1 - n + 0) n) := hk ▸
    (ex0 X H hn (hk ▸ h) (fun _ => Even.zero) ((sd_cm s.1).2 s)).2 _ (gal_r X H hn (.inl (.inl s)))
  obtain ⟨π', ρ', a1, a2, a3, -, a5, a6⟩ := H1 n F _ l ι _ _ _ T ρ hn h cm hl z
    (fun P hP => ⟨(t1 P hP).1, fun g hg => mem_Gal_sup.2 ⟨hg.2, (t1 P hP).2 hg⟩⟩) t2 (nu_chr h _ _)
    (ev_nu h _ _) (isResidualCharacter_polarization _ _) ⟨c, 1, hc, polAt_red hn h hc (μ := nuIntegral l _ _ _) i' (po c hc)⟩
    (fun P hP o => have b := t3 P hP o
      have m : Ine P ⊓ Gal F ≤ Gal (F ⊔ E₀) := fun g hg => mem_Gal_sup.2 ⟨hg.2, b.2.2 hg⟩
      ⟨b.1, b.2.1, m, fun g hg => by rw [nu_mem (m hg), LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia hP b.1 hg.1, _root_.one_zpow]⟩)
    ⟨π, _, _, hk, hk ▸ potDiagonalizablyAutomorphic_of_racsdc X H hn (hk ▸ h) s q, .refl _ _, isResidualCharacter_polarization _ _⟩ i t4
  obtain ⟨s', g⟩ := conjSelfDualTwist_of_polarizedAutomorphic X (e := 0) a3 fun g hg => nu_mem (a1 ▸ hg)
  have rc := (sd_cm (a1 ▸ cm)).1 s'
  have g' := gal_r (ι := ι) X H hn (.inl (.inl rc))
  have io : Iso (Gal (F ⊔ E₀)) ρ' (π'.r l ι) := ((X.K.lat n l _ h.1).2 _ _ _ (a1 ▸ g.rep.1) (a1 ▸ g'.rep.1)
    (a1 ▸ iso0 X g g')).1 (i'.iso a2.symm)
  exact ⟨π', a1, rc, io.red.symm.trans a2, a5, fun P hP =>
    connects_of_iso (io.mono inf_le_right) ((a1 ▸ g'.rep :).mono inf_le_right) (a6 P hP)⟩
end AutomorphicRepresentationsGL.La
namespace AutomorphicRepresentationsGL
theorem polarized_automorphy_theorems_imp (W : WeilGroupTheorems) (gr : WeilDeligneTheory.GlobRec) (B : Bas) (G0 : GlobP0) (H : PolarizedGaloisRepExistenceWtDivFour) : PolarizedGaloisRepExistence ∧ (B2' → B2) ∧
    (PolarizedAutomorphyTwist → AutomorphyTwist) ∧ (PolarizedAutomorphySolubleBaseChange → AutomorphySolubleDescent) ∧ (PolarizedAutomorphyInduction → AutomorphyInduction) ∧ (PotDiagonalizableAutomorphyLifting₂ → PotDiagonalizableAutomorphyLifting) ∧ (PotDiagonalizableChangeOfWeightLevel → ChangeOfWeightAndLevel) :=
  have X : La.Cx := ⟨W, gr, B, G0⟩
  ⟨La.polarizedGaloisRepExistence_holds X H, La.b2 X H, La.automorphyTwist_of_polarized X H, La.automorphySolubleDescent_of_polarized X H, La.automorphyInduction_of_polarized X H, La.diagonalizableAutomorphyLifting_of_potDiagonalizable X H, La.changeOfWeightAndLevel_of_potDiagonalizable X H⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La
variable {n l : ℕ} [Fact l.Prime]
theorem localGlobalCompatibilityAtLCuspidal_iff : LocalGlobalCompatibilityAtLCuspidal ↔ LocalGlobalCompatibilityAtL ∧ LocalGlobalCorollaryAtL :=
  ⟨fun h => ⟨fun n π F _ χ l _ ι a ρ hn _ => h n π F χ l ι a ρ hn, fun n π F _ χ l _ ι a ρ hn _ => h n π F χ l ι a ρ hn⟩,
    fun h n π F _ χ l _ ι a ρ hn w p => p.1.2.1.elim (fun t => h.2 n π F χ l ι a ρ hn t w p)
      fun t => h.1 n π F χ l ι a ρ hn t w p⟩
theorem b2'_of (r : AttachedGaloisRepExistence) (h : LocalGlobalCompatibilityAtLCuspidal) : B2' := fun n π F _ χ l _ ι a hn w s p =>
  (r n π F χ l ι hn ⟨a, w⟩ p).imp fun ρ q => ⟨q.1, q.2.1, fun P hP => ⟨q.2.2 P hP, h n π F χ l ι a ρ hn w p s q P hP⟩⟩
theorem r2_of {π : FC n} {ι} {ρ} (g : IsGal0 π l ι ρ) : IsLatticeInAttachedGaloisRep π l ι ρ := ⟨g.rep, g.ss, g.ne⟩
theorem iso2 (X : Cx) {π : FC n} {ι} {r r' : Rep n (Ol l)} (h : IsLatticeInAttachedGaloisRep π l ι r) (h' : IsLatticeInAttachedGaloisRep π l ι r') :
    Iso (Gal π.k) (gen r) (gen r') :=
  X.K.bn n l _ ι _ _ _ π.fd (isRep_genericFibre h.1) (isRep_genericFibre h'.1) h.2.1 h'.2.1 (fr0 X h.1 h.2.2) (fr0 X h'.1 h'.2.2)
theorem b2 (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour) (h : LocalGlobalCompatibilityAtLCuspidal) : B2 := fun n π l _ ι P hP o p hl => by
  obtain ⟨F, f⟩ := ex_plus π.fd (sd_pol p).2
  have := La.P.fd f
  have := nf F
  obtain ⟨χ, q, -⟩ := of_sd X f (fun _ => Even.zero) (sd_pol p).1
  obtain ⟨a, ha⟩ := (sd_pol p).1.1
  exact h n π F χ l ι a _ o.pos ha q.1 (.inl o) (r2_of (gal_r X H o.pos (.inl p))) P hP hl
theorem localGlobalCompatibilityAtLCuspidal_of_exists (X : Cx) (H2 : B2') : LocalGlobalCompatibilityAtLCuspidal := fun n π F _ χ l _ ι a ρ hn w p s g P hP hl => by
  obtain ⟨ρ', r1, r2, r3⟩ := H2 n π F χ l ι a hn w s p
  obtain ⟨Y, hY⟩ := iso2 X ⟨r1, r2, fun P hP => (r3 P hP).1⟩ g
  obtain ⟨V, v1, v2⟩ := (r3 P hP).2 hl
  refine ⟨V, ⟨⟨π.fd, hP, hl, g.1.mono inf_le_right⟩, fun j hj => ?_⟩, v2⟩
  exact (PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) (v1.2 j hj).1.1 le_rfl fun _ a => hY _ a.2).2.2.2.2 _ _ (v1.2 j hj)
theorem polP {π : FC n} {F : Fld} [NumberField F] {χ : Hecke F} (p : IsPolarizedPair₂ π F χ) : IsPolarizedPair₃ π F χ :=
  ⟨p.1, fun c => (p.2 c).1⟩
theorem polarizedGaloisRepExistence_of_general (h : PolarizedGaloisRepExistenceGeneral) : PolarizedGaloisRepExistenceWtDivFour := fun n π F _ χ l _ ι hn ra p =>
  let ⟨ρ, ν, _, a, b, c, _⟩ := h n π F χ l ι hn ra (polP p); ⟨ρ, ν, a, b, c⟩
section
variable {A : Type} [Field A] {H H' : Subgroup G} {r s : Rep n A}
theorem irr_iso (i : Iso H r s) (h : Irr H r) : Irr H s := fun V st => by
  obtain ⟨X, hX⟩ := i
  have := h (V.comap X.val.mulVecLin) fun g hg v hv => by
    have := st g hg _ hv
    rw [hX g hg] at this
    simpa [mulVec_mulVec, Matrix.mul_assoc] using this
  have sj : Function.Surjective X.val.mulVecLin := fun y => ⟨X⁻¹.val *ᵥ y, by simp [mulVec_mulVec]⟩
  rw [← Submodule.map_comap_eq_of_surjective sj V]
  exact this.imp (fun e => by rw [e, Submodule.map_bot]) fun e => by
    rw [e, Submodule.map_top, LinearMap.range_eq_top.2 sj]
theorem isSemisimplificationOn_self (h : Irr H r) : IsSemisimplificationOn H r r :=
  ⟨1, fun _ => 0, fun g _ => ⟨fun _ _ h => (lt_irrefl _ h).elim, by simp⟩, fun V st => (h V st).elim
    (fun e => ⟨⊤, fun _ _ _ _ => trivial, e ▸ isCompl_bot_top⟩)
    fun e => ⟨⊥, fun _ _ v hv => by simp_all, e ▸ isCompl_top_bot⟩⟩
theorem iso_of_irreducible_semisimplification (h : IsSemisimplificationOn H r s) (le : H' ≤ H) (i : Irr H' s) : Iso H r s := by
  obtain ⟨X, b, h, -⟩ := h
  have c : ∀ i j, b i = b j := fun x y => by
    let V : Submodule A (Fin n → A) :=
      { carrier := {v | ∀ j, b j ≠ b x → v j = 0}
        add_mem' := fun p q j hj => by simp [p j hj, q j hj]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun _ _ p j hj => by simp [p j hj] }
    rcases i V (fun g hg v hv j hj => by
      show ∑ k, (s g).val j k * v k = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases e : b k = b x
      · rw [((h g (le hg)).2 j k), if_neg (e ▸ hj), zero_mul]
      · rw [hv k e, mul_zero]) with e | e
    · have : Pi.single x (1 : A) ∈ V := fun j hj => Pi.single_eq_of_ne (fun o => hj (congrArg b o)) _
      rw [e] at this
      simpa using congrFun this x
    · by_contra o
      have : Pi.single y (1 : A) ∈ V := e ▸ trivial
      simpa using this y (Ne.symm o)
  exact ⟨X, fun g hg => Units.ext (Matrix.ext fun i j => by rw [(h g hg).2, if_pos (c i j)])⟩
end
theorem residualIrreducibility_of_semisimpleReduction (h : SemisimpleReductionIrreducibility) : ResidualIrreducibilityDensityOneRegular := fun n k _ M _ _ E R w r =>
  (h n k M E R w r).imp fun _ q => ⟨q.1, fun l _ lam a b m s c d =>
    let ⟨_, e, f⟩ := q.2 l lam a b m s c d
    irr_iso ((iso_of_irreducible_semisimplification e inf_le_left f).symm.mono inf_le_left) f⟩
theorem potentialAutomorphy_of_totallyReal (h : TotallyRealPotentialAutomorphy) : CompatibleSystemPotAutomorphyTotallyReal := fun n F _ M _ _ E R μ hn t a b c d p r i => by
  obtain ⟨π, χ, j, q1, q2, q3, _, q4⟩ := h n F M E R μ hn t a b c d (fun l _ lam hl c hc =>
    let ⟨J, s, x, y⟩ := p l lam hl c hc
    ⟨.inl rfl, fun cm => (not_both inferInstance t cm).elim, J, by rw [one_smul]; exact s, x, y⟩) r i
  exact ⟨π, j, q1, q2, q3, fun P hP o => (q4 P hP o).1⟩
theorem clozel (h : ClozelCAlgebraicRationality) : Clozel' := fun K _ _ n π ρ a b =>
  let ⟨⟨⟨I, B, e⟩, f⟩, g⟩ := h K n π ρ a b; ⟨⟨_, I, B, f, e⟩, g⟩
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
section
open NumberField Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory La LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime] {F k E₀ : Fld} {ι : Ql l ≃+* ℂ}
theorem adequate₂ {S : Set (GL (Fin n) (kl l))} (h : Adequate S) : IsAdequateSubgroup S := by
  refine ⟨h.1, h.2.1, fun V a b c => ?_⟩
  obtain ⟨σ, hσ, ho, α, e, e1, e2, e3, e4, x, hx, ht⟩ := h.2.2 V a b c
  have f5 : ∀ v, σ.val *ᵥ (e *ᵥ v) = α • (e *ᵥ v) := fun v => by rw [mulVec_mulVec, e2, smul_mulVec]
  refine ⟨σ, hσ, ?_, α, e, ?_, e1, e3.trans e2.symm, fun v => ⟨fun a => a ▸ f5 v, e4 v⟩, x, hx, ht⟩
  · have := LB.char_kl (l := l)
    have c : ((orderOf σ : ℕ) : kl l) ≠ 0 := fun c => ho ((CharP.cast_eq_zero_iff (kl l) l _).1 c)
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 c one_ne_zero).squarefree ?_
    have : σ.val.mulVecLin = toLinAlgEquiv' σ.val := rfl
    rw [this, Polynomial.aeval_algHom_apply]
    simp [← Units.val_pow_eq_pow_val]
  · obtain ⟨v, hv⟩ : ∃ v, e *ᵥ v ≠ 0 := by
      by_contra! c
      exact ht (by rw [show e = 0 from ext_iff_mulVec.2 fun v => by simp [c]]; simp)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (f5 v), hv⟩
theorem conjugateDual_of_polarized (hn : 0 < n) (hF : TR F) (hE : ImaginaryQuadratic E₀) {R : Rep n (Ol l)} (p : Polar F E₀ R) {μ}
    (m : ∀ g ∈ Gal (F ⊔ E₀), μ g = eps l g ^ (1 - (n : ℤ))) : CjD (F ⊔ E₀) (gen R) μ := fun c hc => by
  obtain ⟨h, cm⟩ := plus_sup hF hE
  obtain ⟨X, hX⟩ := p c (P.cx h hc) fun o => P.complexConj_not_mem_gal_of_isCMField h cm hc (mem_Gal_sup.2 ⟨P.cx h hc, o⟩)
  refine ⟨X, fun g hg => ?_⟩
  have := hX g hg
  rw [inv_eq_of_mul_eq_one_right (complexConjugation_sq hc), ← zpow_natCast, Nat.cast_pred hn] at this
  rw [m g hg, show 1 - (n : ℤ) = -(n - 1) by ring, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (eps_ne g)), this]
theorem conjugateDual_of_totallyOdd {r : Rep n (Ql l)} {μ μ'} (p : IsTotallyOddPolarized k r μ) (m : ∀ g ∈ Gal k, μ' g = μ g) : CjD k r μ' := fun c hc => by
  obtain ⟨-, -, J, -, d, p⟩ := p c hc
  obtain ⟨Y, rfl⟩ := (isUnit_iff_isUnit_det J).2 (Ne.isUnit d)
  refine ⟨Y⁻¹, fun g hg => ?_⟩
  have u : IsUnit ((r g).valᵀ * Y.val) := ((isUnit_transpose _).2 (r g).isUnit).mul Y.isUnit
  refine u.mul_left_cancel ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p g hg, m g hg]
  simp [Matrix.mul_assoc]
theorem thorneMinimalAutomorphyLifting_of_unitary (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour) (h : UnitaryThorneMinimalAutomorphyLifting) : ThorneMinimalAutomorphyLifting := by
  intro n F E₀ l _ ι R R' π hn o hF hE r p ad u hk rc r' i i' s
  obtain ⟨pl, cm⟩ := plus_sup hF hE
  obtain ⟨π', ρ', a, b, c, d⟩ := h n _ l ι R R' _ π hn o pl.1 cm r (conjugateDual_of_polarized (by omega) hF hE p fun _ _ => rfl)
    (adequate₂ ad) u hk rc (gal_r X H (by omega) (.inl (.inl rc))) r' i i' s
  exact ⟨π', a, .inl b, d.trans (a ▸ iso2 X c (r2_of (gal_r X H (by omega) (.inl (.inl b)))))⟩
theorem tr_exp {E : Type} [Field E] [CharZero E] {A N : Mat n E} {s : E} (hN : IsNilpotent N)
    (h : A * N = s • (N * A)) (c : E) : (A * IsNilpotent.exp (c • N)).trace = A.trace := by
  have z : ∀ Y : Mat n E, Y * N = s • (N * Y) → (Y * N).trace = 0 := fun Y h => by
    have p : ∀ j : ℕ, Y ^ j * N = s ^ j • (N * Y ^ j) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul,
          ← pow_succ, mul_assoc]
    have q : ∀ m : ℕ, ∃ t : E, (Y * N) ^ m = t • (N ^ m * Y ^ m) := fun m => by
      induction m with
      | zero => exact ⟨1, by simp⟩
      | succ m ih =>
        obtain ⟨t, ih⟩ := ih
        exact ⟨t * s ^ (m + 1), by
          rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (Y ^ m), ← pow_succ, p, mul_smul_comm, smul_smul,
            ← mul_assoc, ← pow_succ]⟩
    obtain ⟨m, hm⟩ := hN
    obtain ⟨t, ht⟩ := q m
    exact (isNilpotent_trace_of_isNilpotent ⟨m, by rw [ht, hm]; simp⟩).eq_zero
  obtain ⟨m, hm⟩ := hN
  rw [IsNilpotent.exp_eq_sum (k := m + 1) (by rw [smul_pow, pow_succ N, hm]; simp), Finset.sum_range_succ', mul_add,
    trace_add, Finset.mul_sum, trace_sum, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  · rw [mul_smul_comm, smul_pow, mul_smul_comm, trace_smul, trace_smul, pow_succ N, ← mul_assoc, z _ ?_]
    · simp
    · rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc]
theorem tr_of_par {x : Pt} {r : Rep n (Ql l)} (nl : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r) {w} (hw : w ∈ x.W) :
    ι (r w).val.trace = chP x (wdPar x ι fun g => (r g).val) w := by
  obtain ⟨c, e⟩ := (GaloisRepresentationBasics.wd_spec nl hr).awd.w ⟨w, hw⟩
  have := congrArg trace e
  rw [tr_exp (WeilDeligneRep₂.nil _) (WeilDeligneRep₂.rel _ _)] at this
  rw [wdPar, P.character_par]
  simp only at this
  rw [this]
  simp [ch, subgroupExtendByZero₃, hw, WeilDeligneRep₂.map, trace]
theorem thorneOrdinaryAutomorphyLiftingAdequate_of_ordinary (X : Cx) (H : PolarizedGaloisRepExistenceWtDivFour) (h : ThorneOrdinaryAutomorphyLiftingPolarized) : ThorneOrdinaryAutomorphyLiftingAdequate := by
  intro n F E₀ _ l _ E ρ ρ' ι π hn l2 hF hE fE lg r p u od i ad z r' hk rc i' e io
  obtain ⟨pl, cm⟩ := plus_sup hF hE
  have := hF.1
  have := nf F
  have pl' : Plus F π.k := hk ▸ pl
  have sd := (sd_cm rc.1).2 rc
  obtain ⟨χ, q, c⟩ := of_sd X pl' (fun _ => Even.zero) sd
  have g := gal_r (ι := ι) X H hn (.inl (.inl rc))
  have m : (fun g => ((dl (OE E) π.k g ^ n : OE E) : Ql l)) = nu l π.k 0 n := funext fun g => by
    unfold nu dl; split_ifs <;> simp
  have m1 : ∀ g ∈ Gal π.k, nu l π.k 0 n g = 1 := fun g hg => by simp [nu_mem hg]
  obtain ⟨ι', π', _, _, s, a, b, _, _, _, d, Y, hY⟩ := h n F _ l E ρ ρ' (fun g => dl _ π.k g ^ n) (fun g => dl _ π.k g ^ n)
    ι π χ _ hn l2 pl cm fE lg r (m ▸ nu_chr pl' _ _)
    (conjugateDual_of_polarized hn hF hE p fun g hg => by rw [congrFun m g, m1 g (hk ▸ hg), mul_one])
    (fun c c' a b => by simp only [dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField pl' rc.1 a), dl_eq_neg_one_of_not_mem_gal (P.complexConj_not_mem_gal_of_isCMField pl' rc.1 b)]) u od i ad z r' hk sd.1 (polP q)
    ⟨g.rep, g.ss, conjugateDual_of_totallyOdd ((ex0 X H hn pl' (fun _ => Even.zero) sd).2 _ g) fun g hg => by
      rw [← nu_add, ← m]
      , fun P hP nl w hw => by
      rw [← g.ne P hP nl]; exact tr_of_par (x := π.pt P hP) nl (isRep_genericFibre (g.rep.mono inf_le_right)) hw,
      fun P hP hl => ⟨fun a w => g.dR a w P hP hl, fun s => (g.iw P hP hl (s.imp fun _ h => ⟨h.1, fun k hk => h.2 k
        ((Subgroup.closure_le _).2 (fun _ a => a.1) hk)⟩)).2.2 s⟩⟩
    i' (m ▸ c l ι) e (fun _ _ => rfl) io
  refine ⟨ι', π', a, b, fun P hP nl w hw => ?_⟩
  rw [← d.2.2.2.1 P hP nl w (a ▸ hw), hY w ((weil.le (ptk (F ⊔ E₀) P hP)).2 hw).2, Units.val_mul, Units.val_mul,
    trace_units_conj]
end AutomorphicRepresentationsGL.PotentialAutomorphySpecializations
end
end
