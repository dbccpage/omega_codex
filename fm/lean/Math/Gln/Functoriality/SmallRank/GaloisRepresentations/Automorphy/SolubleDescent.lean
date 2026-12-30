import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n : ℕ}
theorem solStep {E F : TotallyRealSubfield} (h : SymmetricPowerDeduction.Gal E F) (s : SymmetricPowerDeduction.Sol E F) : SolStep E.K F.K := by
  have N : ((Gal F.K).subgroupOf (Gal E.K)).Normal := ⟨fun a ha g => h.2 g g.2 a ha⟩
  obtain ⟨m, s⟩ := s
  refine ⟨h.1, F.fd, N, ⟨m, ?_⟩⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact s
theorem IsAutomorphicTotallyReal.iso {l : ℕ} [Fact l.Prime] {k : Fld} {e} {ι : Ql l ≃+* ℂ} {R R' : Rep n (Ql l)} (h : IsAutomorphicTotallyReal k e ι R)
    (i : Iso (Gal k) R R') : IsAutomorphicTotallyReal k e ι R' := h.imp fun _ h => ⟨h.1, h.2.1, i.symm.trans h.2.2⟩
theorem descent (X : GaloisRepresentationFacts) (P : GalP) {ι E F₁} (h : SymmetricPowerDeduction.Gal E F₁) (r : MatrixGaloisRep ι E) (s : SymmetricPowerDeduction.Sol E F₁) (o : Odd r.n)
    (c : r.IsContinuousRep) (t : r.Orth) (i : (r.res h.1).Irred) (a : SymmetricPowerDeduction.AutomorphicData.Aut (W := W0) (r.res h.1)) :
    SymmetricPowerDeduction.AutomorphicData.Aut (W := W0) r := by
  obtain ⟨ρ, hρ, e⟩ := (X.lat r.n ι.l E.K E.fd).1 _ ((cont_iff r).1 c)
  have e' : Iso (Gal F₁.K) (ofG (r.res h.1)) (gen ρ) := (iso_ofGaloisRep_restrict h.1 r).symm.trans (e.mono (gal_anti h.1))
  exact (aut_iff X P r o).2 ((((P.automorphySolubleDescent₂ r.n E.K F₁.K ι.l ι.e ρ o ⟨E.fd, E.tr⟩ ⟨F₁.fd, F₁.tr⟩ (solStep h s)).2 _ hρ
    ((polarizedOdd_iff_isOrthogonalGaloisRep E.tr (isRep_genericFibre hρ).1).2 (((orth_iff r).1 t).iso e)) (irr_iso e' ((irred_iff _).1 i).2)).2
    (((aut_iff X P (r.res h.1) o).1 a).iso e')).iso e.symm)
theorem dens_univ (h : WeilDeligneTheory.Cheb) : HasDirichletDensityOne Set.univ := by
  have := nf ⊥
  let e : 𝓞 (⊥ : Fld) ≃+* 𝓞 ℚ := RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ Qb).toRingEquiv
  have := fin_quot (k := ⊥) (L := ⊥)
  refine den_equiv e.symm _ (den_univ (h ⊥ ⊥ inferInstance ⟨le_rfl, fun g _ _ _ => Gal_bot _⟩ Set.univ
    fun _ _ _ => trivial) ?_)
  rw [Set.ncard_univ]
  exact div_pos (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_pos.2 Nat.card_pos)
theorem regularAlgebraicEssSelfDual_of_orthogonal (X : GaloisRepresentationFacts) (W : WeilDeligneTheory.T.Weil) {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} {π : FC n}
    (hn : 0 < n) (t : IsTotallyReal π.k) (ra : π.π.IsRegularAlgebraic) (hR : IsRepQ (Gal π.k) R) (o : IsOrthogonalGaloisRep π.k R)
    (f : HasFr π.k ι R π.sat) : π.RegularAlgebraicEssSelfDual ((n : ℤ) - 1) := by
  obtain ⟨J, -, d, hJ⟩ := o
  let Y := GeneralLinearGroup.mkOfDetNeZero J d
  have p := fr_pol X π.fd hR f (s := 1) (by simp) 0 Y⁻¹ fun g hg => by
    have e : (R g).valᵀ * Y.val * (R g).val = Y.val := hJ g hg
    have e2 : Y⁻¹.val * (R g).valᵀ * Y.val * (R g).val = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ Y.val, e, Units.inv_mul]
    rw [mul_eq_one_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e2
    rw [zpow_zero, one_smul, one_mul, inv_one, mul_one]
    exact Units.eq_inv_of_mul_eq_one_right e2
  obtain ⟨k, fd, π⟩ := π
  refine ⟨t, ra, X.satSMO n k fd _ _ ?_⟩
  have : NumberField k := { to_finiteDimensional := fd }
  refine ((p.and (X.satOps n k fd π).1).and ((X.satOps n k fd π.dual).2.1 ((n : ℝ) - 1))).mono fun Q hQ h => ?_
  have q : (GaloisComparison.qq k Q : ℂ) ≠ 0 := by
    have : 1 < GaloisComparison.qq k Q := (W.phi (ptP k fd Q hQ)).2.2.1
    exact_mod_cast (by omega)
  have c : (((n : ℤ) - 1 : ℤ) : ℂ) = ((n : ℝ) - 1 : ℝ) := by simp
  rw [c, h.2, h.1.2, Multiset.map_map]
  conv_rhs => rw [← one_smul G Q, h.1.1]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [Function.comp, ← c, ← Int.cast_neg, Complex.cpow_intCast, ← zpow_natCast, Nat.cast_pred hn, mul_assoc,
    ← zpow_add₀ q, add_neg_cancel]
theorem potential_automorphy_of_weaklyCompatible (X : Ctx) {F} (R : ∀ ι, MatrixGaloisRep ι F) (hW : W0.WCS R) (h : ∀ ι, Odd (R ι).n ∧ (R ι).IsContinuousRep ∧ (R ι).Orth ∧
      (∀ v, (W0.HT (R ι) v).Nodup) ∧ (ι.l ≠ 2 → (R ι).Irred)) :
    ∃ (F₁ : TotallyRealSubfield) (h : SymmetricPowerDeduction.Gal F F₁), ∀ ι, ι.l ≠ 2 → ((R ι).res h.1).Irred →
      SymmetricPowerDeduction.AutomorphicData.Aut (W := W0) ((R ι).res h.1) := by
  obtain ⟨n, ρ, H, w, c, i₀⟩ := hW
  have w' := w
  obtain ⟨M, S, q, -, -, w'⟩ := w'
  choose a e i using fun ι : PrimeWithPadicComplexIso => iso_ofGaloisRep_of_iso_toGaloisRep (isRep_genericFibre (w' ι.l ι.e).1).1 (i₀ ι)
  clear i₀
  obtain rfl : R = fun ι => ⟨n, a ι⟩ := funext e
  obtain ⟨ι₀, -⟩ := SymmetricPowerDeduction.exists_padicComplexIso 2 Nat.prime_two
  have hn : Odd n := (h ι₀).1
  have o := fun ι => ((orth_iff _).1 (h ι).2.2.1).iso (i ι)
  obtain ⟨π, σ, B, ga, p, f⟩ := X.P.potentialAutomorphy₃ n F.K ρ H ((n : ℤ) - 1) hn.pos ⟨F.fd, F.tr⟩ w (fun τ => ⟨by
      have := (X.Q.ht n ι₀.l F.K _ _ (fun t => H (ι₀.e.toRingHom.comp t)) (i ι₀).symm
        fun Q hQ hl => (((w' _ ι₀.e).2.2 Q hQ).2 hl).1).2
      have nd := (h ι₀).2.2.2.1 (InfinitePlace.mk τ)
      rw [show W0.HT _ _ = _ from this _, InfinitePlace.embedding_mk_eq_of_isReal
        (IsTotallyReal.complexEmbedding_isReal τ), ← RingHom.comp_assoc] at nd
      simpa using nd, c τ⟩)
    (fun l _ ι => (polarizedOdd_iff_isOrthogonalGaloisRep F.tr (isRep_genericFibre (w' l ι).1).1).2 (o ⟨l, _, ι⟩))
    ⟨_, dens_sdiff X.cheb (dens_univ X.cheb) {2}, fun l _ ι hl =>
      irr_iso (i ⟨l, _, ι⟩) ((irred_iff _).1 ((h ⟨l, _, ι⟩).2.2.2.2 (by simpa using hl.2))).2⟩
  refine ⟨⟨π.k, π.fd, p.1⟩, ga, fun ι _ _ => (aut_iff X.K X.P (MatrixGaloisRep.res (K := ⟨π.k, π.fd, p.1⟩) ga.1 ⟨n, a ι⟩) hn).2 ?_⟩
  have r := (isRep_genericFibre (w' ι.l ι.e).1).mono (gal_anti ga.1)
  have f1 : HasFr π.k (ι.e.trans σ) (gen (ρ ι.l ι.e)) π.sat :=
    ForAlmostAllPrimes₂.mono ((ForAlmostAllPrimes₂.and ⟨S, fun _ _ o => o⟩ ⟨B, fun _ _ o => o⟩).and (ae_off ι.l ι.pr.out)) fun Q hQ o =>
      ⟨((((w' _ ι.e).2.2 Q hQ).1 o.2 o.1.1).1).mono ga.1, fun φ hφ => by
        rw [FC.sat, dif_pos hQ, polyOf, ← (f Q hQ o.1.2).2 _ ι.e φ o.2 hφ, Polynomial.map_map]; rfl⟩
  obtain ⟨⟨k, fd, π'⟩, hk, ra, f2⟩ := fr_change X.K X.P (ι := ι.e) r rfl p.2.1 f1
  obtain rfl : k = π.k := hk
  have p' := regularAlgebraicEssSelfDual_of_orthogonal X.K X.W.weil (π := ⟨_, fd, π'⟩) hn.pos p.1 ra r
    ((o ι).imp fun _ h => ⟨h.1, h.2.1, fun g hg => h.2.2 g (gal_anti ga.1 hg)⟩) f2
  refine IsAutomorphicTotallyReal.iso ⟨⟨_, fd, π'⟩, rfl, p', iso_r X.K X.P hn.pos (.inr ⟨_, p'⟩) r
    (X.K.cliff n _ _ _ _ π.fd ga.1 (isRep_genericFibre (w' ι.l ι.e).1).1 (w' ι.l ι.e).2.1) f2⟩ ?_
  exact ((i ι).symm.mono (gal_anti ga.1)).trans (iso_ofGaloisRep_restrict (K := ⟨π.k, π.fd, p.1⟩) ga.1 ⟨n, a ι⟩)
section
variable (X : GaloisRepresentationFacts) {m : ℕ} (hm : Odd m) (K : TotallyRealSubfield)
abbrev SDc (m : ℕ) (K : TotallyRealSubfield) : Type := {π : Cusp K.K (Fin m) // π.IsRegularAlgebraic ∧ π.dual = π}
def to0 (π : SDc m K) : GaloisComparison.RegularAlgebraicSelfDual W0 m K := ⟨⟨⟨m, π.1⟩, hm.pos, sd_unit _ π.2.2⟩, rfl,
  (world_regularAlgebraic_iff X _).2 ((regularAlgebraic_halfTwist_iff_of_odd _ X hm).2 π.2.1), (world_selfDual_iff _).2 π.2.2⟩
def toGaloisModelCusp (π : SDc m K) : {π : (automorphicGaloisModel m).Cusp // (automorphicGaloisModel m).SD K.K π} :=
  ⟨⟨⟨K.K, K.fd, π.1⟩, π.2.1⟩, (sd_iff X).2 ⟨⟨K.fd, K.tr⟩, rfl, K.tr, π.2⟩⟩
theorem to0_bij : Function.Bijective (to0 X hm K) := by
  refine ⟨fun a b e => Subtype.ext (eq_of_heq (Sigma.mk.inj (show (⟨m, a.1⟩ : Σ n : ℕ, Cusp K.K (Fin n)) = ⟨m, b.1⟩ from congrArg (·.1.1) e)).2), ?_⟩
  rintro ⟨⟨⟨n, π⟩, h⟩, rfl, ra, sd⟩
  exact ⟨⟨π, (regularAlgebraic_halfTwist_iff_of_odd _ X hm).1 ((world_regularAlgebraic_iff X _).1 ra), (world_selfDual_iff _).1 sd⟩, rfl⟩
theorem toGaloisModelCusp_bijective : Function.Bijective (toGaloisModelCusp X (m := m) K) := by
  refine ⟨fun a b e => Subtype.ext (FC.mk_inj (congrArg (·.1.1) e)), ?_⟩
  rintro ⟨⟨⟨k, fd, π⟩, ra⟩, h⟩
  obtain ⟨-, hk, -, h'⟩ := (sd_iff X).1 h
  obtain rfl : k = K.K := hk
  exact ⟨⟨π, h'⟩, rfl⟩
theorem twIso (P : GalP) (π : SDc m K) (ι : PrimeWithPadicComplexIso) :
    GaloisComparison.TwIso (W0.gal ι (to0 X hm K π).1) ((automorphicGaloisModel m).r (toGaloisModelCusp X K π).1 ι.l ι.e) := by
  have p := (regularAlgebraicEssSelfDual_detHalfTwist_iff π.1).2 ⟨(regularAlgebraic_halfTwist_iff_of_odd _ X hm).2 π.2.1, π.2.2⟩
  have g := isGal P (π := ⟨K.K, K.fd, π.1⟩) hm.pos (.inl (.inr ⟨K.tr, π.2⟩)) ι.l ι.e
  have t := (X.fr m ι.l _ ι.e _ _ K.fd (isRep_genericFibre g.rep) (g.fr X)).2.2.2.2.1 (m / 2 : ℕ)
  obtain ⟨Y, hY⟩ := iso_r X P hm.pos (.inr ⟨_, p⟩) t.1 (t.2.1 g.ss)
    ((X.fr m ι.l _ ι.e _ _ K.fd t.1 t.2.2).2.1 _ (((X.satOps m _ K.fd π.1).2.1 (m / 2 : ℕ)).mono fun Q _ h => by
      have c : ((m : ℂ) - 1) / 2 = (((m / 2 : ℕ) : ℝ) : ℂ) := by
        obtain ⟨k, rfl⟩ := hm
        rw [show (2 * k + 1) / 2 = k by omega]; simp
      rw [detHalfTwist, c, h, ← Complex.cpow_intCast, Int.cast_neg, Int.cast_natCast, Complex.ofReal_natCast]))
  obtain ⟨b, e, hb⟩ := exists_toGaloisRep_eq (K := K) ι (isRep_genericFibre (isGal P hm.pos (.inr ⟨_, p⟩) ι.l ι.e).rep).1
  rw [show W0.gal ι (to0 X hm K π).1 = _ from e]
  refine ⟨Y.val, Y⁻¹.val, Y.mul_inv, Y.inv_mul, fun x => ?_⟩
  show b x * _ = _
  rw [hb, hY x x.2, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, cyclotomicTwist_val₃, zpow_natCast]; rfl
def automorphicGaloisCompatibility (P : GalP) : GaloisComparison.SelfDualFormsDictionary (automorphicGaloisModel m) W0 where
  e K := (Equiv.ofBijective _ (to0_bij X hm K)).symm.trans (Equiv.ofBijective _ (toGaloisModelCusp_bijective X K))
  gal K τ ι := by
    obtain ⟨π, rfl⟩ := (to0_bij X hm K).2 τ
    rw [Equiv.trans_apply, Equiv.ofBijective_symm_apply_apply]
    exact twIso X hm K P π ι
end
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open SymmetricPowerDeduction (TotallyRealSubfield PrimeWithPadicComplexIso MatrixGaloisRep GG TotallyRealFieldFinitePlace TotallyRealFieldInfinitePlace Dv)
variable {ι : PrimeWithPadicComplexIso} {K : TotallyRealSubfield} {n n' : ℕ}
theorem psum_inj {M M' : Multiset ℂ} (h : ∀ k : ℕ, (M.map (· ^ k)).sum = (M'.map (· ^ k)).sum) : M = M' := by
  have p : ∀ p : Polynomial ℂ, (M.map p.eval).sum = (M'.map p.eval).sum := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q a b => simp only [Polynomial.eval_add, Multiset.sum_map_add, a, b]
    | monomial k c => simp only [Polynomial.eval_monomial, Multiset.sum_map_mul_left, h]
  ext a
  let q : Polynomial ℂ := ∏ b ∈ (M + M').toFinset.erase a, (Polynomial.X - Polynomial.C b)
  have e : ∀ N : Multiset ℂ, N ≤ M + M' → (N.map q.eval).sum = N.count a * q.eval a := fun N le => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single a, nsmul_eq_mul]
    · intro b hb ne
      rw [Polynomial.eval_prod, Finset.prod_eq_zero (i := b) (Finset.mem_erase.2 ⟨ne, Multiset.mem_toFinset.2
        (Multiset.mem_of_le le (Multiset.mem_toFinset.1 hb))⟩) (by simp), smul_zero]
    · intro h; rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 h), zero_smul]
  have q0 : q.eval a ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun b hb => by simpa [sub_eq_zero] using (Finset.mem_erase.1 hb).1.symm
  have := p q
  rw [e _ le_self_add, e _ le_add_self] at this
  exact_mod_cast mul_right_cancel₀ q0 this
theorem charpoly_eq_polyOf_roots (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly = polyOf A.charpoly.roots :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
    IsAlgClosed.card_roots_eq_natDegree).symm
theorem tr_pow (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  rw [Matrix.trace_eq_sum_roots_charpoly, GaloisRepresentationBasics.charpoly_pow₂ (charpoly_eq_polyOf_roots A) k, GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C]
abbrev kr {A : Type} [CommRing A] (a : Matrix (Fin n) (Fin n) A) (b : Matrix (Fin n') (Fin n') A) :
    Matrix (Fin (n * n')) (Fin (n * n')) A :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) a b)
theorem kroneckerFin_mul {A : Type} [CommRing A] (a a' : Matrix (Fin n) (Fin n) A) (b b' : Matrix (Fin n') (Fin n') A) :
    kr (a * a') (b * b') = kr a b * kr a' b' := by
  simp only [Matrix.mul_kronecker_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
theorem kroneckerFin_one {A : Type} [CommRing A] : kr (1 : Matrix (Fin n) (Fin n) A) (1 : Matrix (Fin n') (Fin n') A) = 1 := by
  simp
theorem kroneckerFin_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : Matrix (Fin n) (Fin n) A)
    (b : Matrix (Fin n') (Fin n') A) : (kr a b).map f = kr (a.map f) (b.map f) := by
  ext i j; simp
def mulM (M M' : Multiset ℂ) : Multiset ℂ := M.bind fun a => M'.map (a * ·)
theorem charpoly_kroneckerFin (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n') (Fin n') ℂ) :
    (kr A B).charpoly = polyOf (mulM A.charpoly.roots B.charpoly.roots) := by
  rw [charpoly_eq_polyOf_roots]
  refine congrArg _ (psum_inj fun k => ?_)
  have : kr A B ^ k = kr (A ^ k) (B ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ, kroneckerFin_mul]
  have t : (kr (A ^ k) (B ^ k)).trace = (A ^ k).trace * (B ^ k).trace := by
    rw [← Matrix.trace_kronecker]
    exact Equiv.sum_comp finProdFinEquiv.symm fun i => Matrix.kroneckerMap (· * ·) (A ^ k) (B ^ k) i i
  rw [← tr_pow, this, t, tr_pow, tr_pow]
  simp [mulM, Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
def krG {A : Type} [CommRing A] (a : GL (Fin n) A) (b : GL (Fin n') A) : GL (Fin (n * n')) A :=
  ⟨kr a.val b.val, kr a⁻¹.val b⁻¹.val, by rw [← kroneckerFin_mul]; simp, by rw [← kroneckerFin_mul]; simp⟩
def tensorRep₃ {A : Type} [CommRing A] (r : Rep n A) (r' : Rep n' A) : Rep (n * n') A := fun g => krG (r g) (r' g)
theorem roots_fix {σ : ℂ ≃+* ℂ} {q : Polynomial ℂ} (h : ∀ i, σ (q.coeff i) = q.coeff i) : q.roots.map σ = q.roots := by
  have e1 : q.map σ.toRingHom = q := Polynomial.ext fun i => by simp [h]
  conv_rhs => rw [← e1]
  exact Polynomial.roots_map_of_injective_of_card_eq_natDegree σ.toRingHom.injective
    IsAlgClosed.card_roots_eq_natDegree
theorem WCS_tenR (Q : PadicHodgeFacts) (C : ChevalleyTensorSemisimple₂) {k : Fld} {R R' H H'} (h : IsWeaklyCompatibleFamily (n := n) k R H) (h' : IsWeaklyCompatibleFamily (n := n') k R' H') :
    IsWeaklyCompatibleFamily k (fun l _ ι => tensorRep₃ (R l ι) (R' l ι)) fun τ => (H τ).bind fun a => (H' τ).map (a + ·) := by
  obtain ⟨M, S, q, fM, hq, h⟩ := h
  obtain ⟨M', S', q', fM', hq', h'⟩ := h'
  refine ⟨M ⊔ M', S ∪ S', fun x => polyOf (mulM (q x).roots (q' x).roots), inferInstance, fun x i => ?_,
    fun l _ ι => ?_⟩
  · refine fixed_mem _ fun σ hσ => ?_
    have e := roots_fix fun i => hσ _ ((le_sup_left : M ≤ _) (hq x i))
    have e' := roots_fix fun i => hσ _ ((le_sup_right : M' ≤ _) (hq' x i))
    have : (polyOf (mulM (q x).roots (q' x).roots)).map σ.toRingHom = polyOf (mulM (q x).roots (q' x).roots) := by
      conv_rhs => rw [← e, ← e']
      simp [polyOf, mulM, Polynomial.map_multiset_prod, Multiset.map_bind, Multiset.bind_map]
    beta_reduce
    conv_rhs => rw [← this]
    simp
  · obtain ⟨r, ss, h⟩ := h l ι
    obtain ⟨r', ss', h'⟩ := h' l ι
    have gv : ∀ g, (gen (tensorRep₃ (R l ι) (R' l ι)) g).val = kr (gen (R l ι) g).val (gen (R' l ι) g).val :=
      fun g => kroneckerFin_map _ _ _
    refine ⟨⟨fun a ha b hb => Units.ext ?_, ?_⟩, C n n' l _ _ _ _ (isRep_genericFibre r).1 (isRep_genericFibre r').1 ss ss' gv,
      fun x hx => ⟨fun nl o => ?_, fun hl => ⟨Q.deRhamTensor₂ n n' l k x _ _ _ _ _ (fun _ => rfl)
        ((h x hx).2 hl).1 ((h' x hx).2 hl).1, fun o => Q.crystalline_tensor n n' l k x _ _ _ (fun _ => rfl)
        (((h x hx).2 hl).2 fun p hp => o p (Finset.mem_union_left _ hp))
        (((h' x hx).2 hl).2 fun p hp => o p (Finset.mem_union_right _ hp))⟩⟩⟩
    · simp only [tensorRep₃, r.1 a ha b hb, r'.1 a ha b hb]; exact kroneckerFin_mul _ _ _ _
    · simp only [gv]
      exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
        (continuousOn_pi.1 (continuousOn_pi.1 r.2 _) _).mul (continuousOn_pi.1 (continuousOn_pi.1 r'.2 _) _)
    · obtain ⟨u, c⟩ := (h x hx).1 nl fun p hp => o p (Finset.mem_union_left _ hp)
      obtain ⟨u', c'⟩ := (h' x hx).1 nl fun p hp => o p (Finset.mem_union_right _ hp)
      refine ⟨fun g hg => Units.ext (by rw [gv, u g hg, u' g hg]; exact kroneckerFin_one), fun φ hφ => ?_⟩
      beta_reduce
      rw [gv, ← Matrix.charpoly_map, kroneckerFin_map, charpoly_kroneckerFin, Matrix.charpoly_map, Matrix.charpoly_map, c φ hφ, c' φ hφ]
theorem ofG_ten_val_eq_kr (r r' : MatrixGaloisRep ι K) {g} (hg : g ∈ Gal K.K) :
    (ofG (r.kroneckerTensorProduct r') g).val = kr (ofG r g).val (ofG r' g).val := by
  rw [ofGaloisRep_val_of_mem _ hg, ofGaloisRep_val_of_mem _ hg, ofGaloisRep_val_of_mem _ hg]; rfl
theorem weaklyCompatible_tensor (Q : PadicHodgeFacts) (C : ChevalleyTensorSemisimple₂) {K} (R R' : ∀ ι, MatrixGaloisRep ι K) (h : W0.WCS R) (h' : W0.WCS R') :
    W0.WCS fun ι => (R ι).kroneckerTensorProduct (R' ι) := by
  obtain ⟨n, ρ, H, w, c, i⟩ := h
  obtain ⟨n', ρ', H', w', c', i'⟩ := h'
  have t := WCS_tenR Q C w w'
  refine ⟨_, _, _, t, fun τ => by simp [c, c'], fun ι => ?_⟩
  obtain ⟨_, _, _, -, -, w⟩ := w
  obtain ⟨_, _, _, -, -, w'⟩ := w'
  obtain ⟨_, _, _, -, -, t⟩ := t
  obtain ⟨a, e, X, hX⟩ := iso_ofGaloisRep_of_iso_toGaloisRep (isRep_genericFibre (w ι.l ι.e).1).1 (i ι)
  obtain ⟨a', e', X', hX'⟩ := iso_ofGaloisRep_of_iso_toGaloisRep (isRep_genericFibre (w' ι.l ι.e).1).1 (i' ι)
  beta_reduce
  rw [e, e']
  refine iso_toGaloisRep_of_iso_ofGaloisRep (r := MatrixGaloisRep.kroneckerTensorProduct ⟨n, a⟩ ⟨n', a'⟩) (isRep_genericFibre (t ι.l ι.e).1).1 ⟨krG X X', fun g hg => Units.ext ?_⟩
  refine (kroneckerFin_map _ _ _).trans (Eq.trans ?_ (congrArg (fun y : Matrix (Fin (n * n')) (Fin (n * n')) (Ql ι.l) =>
      kr (n := n) (n' := n') X.val X'.val * y * kr (n := n) (n' := n') X⁻¹.val X'⁻¹.val)
    (ofG_ten_val_eq_kr ⟨n, a⟩ ⟨n', a'⟩ hg).symm))
  refine Eq.trans ?_ ((kroneckerFin_mul _ _ _ _).trans (congrArg (· * _) (kroneckerFin_mul _ _ _ _)))
  exact congrArg₂ kr (congrArg Units.val (hX g hg)) (congrArg Units.val (hX' g hg))
end AutomorphicRepresentationsGL
end
end
