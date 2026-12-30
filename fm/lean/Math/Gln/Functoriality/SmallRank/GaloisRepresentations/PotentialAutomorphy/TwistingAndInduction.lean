import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
def IsAlgebraicHeckeCharacterOf {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (χ : Gal k →* (Ql l)ˣ) (η : Hecke k) : Prop :=
  (∀ w, ∃ p q : ℤ, ∀ y, η.co w y = y ^ p * uC y ^ q) ∧
  (∀ P v hP ho, (l : Zb) ∉ P → ∀ (w : WW k P) (g : Gal k), (g : G) = w →
    (η.loc v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w) : ℂ) = ι (χ g)) ∧
  ForAlmostAllPrimes₂ fun P => ∀ g : Gal k, (g : G) ∈ Ine P → χ g = 1
theorem IsAlgebraicHeckeCharacterOf.inv {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η) :
    IsAlgebraicHeckeCharacterOf ι χ⁻¹ (η.pow (-1)) := by
  refine ⟨fun w => ?_, fun P v hP ho hl w g e => ?_, h.2.2.mono fun _ _ h g hg => by simp [h g hg]⟩
  · obtain ⟨p, q, h⟩ := h.1 w
    exact ⟨-p, -q, fun y => (show η.co w y ^ (-1 : ℤ) = _ by rw [h]; simp [mul_comm])⟩
  · have := h.2.1 P v hP ho hl w g e
    rw [Hecke.loc_apply] at this ⊢
    show ((η.χ _ ^ (-1 : ℤ) : ℂˣ) : ℂ) = _
    simp [this]
theorem isRep_cyclotomicTwist {H : Subgroup G} {R : Rep n (Ql l)} (hR : IsRepQ H R) (a : ℤ) : IsRepQ H (twE R a) :=
  ⟨fun x hx y hy => Units.ext (by
    rw [Units.val_mul, cyclotomicTwist_val₃, cyclotomicTwist_val₃, cyclotomicTwist_val₃, hR.1 x hx y hy, GaloisComparison.eps_mul, mul_zpow, smul_mul_smul_comm,
      Units.val_mul]), by
    simp only [cyclotomicTwist_val₃]
    exact (((GaloisComparison.eps_cont l).zpow₀ a fun g => .inl (eps_ne g)).continuousOn).smul hR.2⟩
theorem regularAlgebraic_twist_abs_int (K : GaloisRepresentationFacts) {k : Type} [Field k] [NumberField k] {π : Cusp k (Fin n)} (h : π.IsRegularAlgebraic) (a : ℤ) :
    (π.twAbs a).IsRegularAlgebraic := by
  rw [(K.wtOps _ n _).2.2.2.1] at h ⊢
  intro τ
  obtain ⟨M, h1, h2⟩ := h τ
  refine ⟨M.map (· + a), h1.map (add_left_injective _), ?_⟩
  rw [inf_tw _ K, h2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp; ring
variable (X : SolubleAutomorphy)
include X
theorem automorphic_cyclotomicTwist {k : Fld} (fd : FiniteDimensional ℚ k) {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (hR : IsRepQ (Gal k) R)
    (a : ℤ) (h : AutW k ι R) : AutW k ι (twE R a) := by
  have : NumberField k := { to_finiteDimensional := fd }
  obtain ⟨π, ra, f⟩ := h.elim
  have T := (X.K.fr n l k ι R _ fd hR f).2.2.2.2.1 a
  refine ⟨⟨k, fd, π.twAbs a⟩, rfl, regularAlgebraic_twist_abs_int X.K ra a, (X.K.fr n l k ι _ _ fd T.1 T.2.2).2.1 _
    (((X.K.satOps n k fd π).2.1 a).mono fun P _ e => ?_)⟩
  rw [← Complex.ofReal_intCast, e, Complex.ofReal_intCast, ← Int.cast_neg, Complex.cpow_intCast]
theorem IsAlgebraicHeckeCharacterOf.ra {k : Fld} [NumberField k] [IsCMField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    {π : Cusp k (Fin n)} (ra : π.IsRegularAlgebraic) : (π.tw η).IsRegularAlgebraic := by
  have key : ∀ τ, ∃ z : ℤ, (π.tw η).inf τ = (π.inf τ).map (· + (z : ℂ)) := fun τ => by
    have C : ∀ w, ∃ p q : ℤ, (π.tw η).parC w = (π.parC w).map fun a : ℤ × ℂ => (a.1 + (p - q), a.2 + ((p : ℂ) + q) / 2) := fun w =>
      (h.1 w).imp fun p h => h.imp fun q h => ((X.B.locInf k n π).2 w).2.2.1 η _ _ fun y => by
        have y0 := y.ne_zero
        have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simpa using y0
        rw [hecke_det_complexInclusion, h, chC, mul_div_cancel₀ _ two_ne_zero, ← Int.cast_add, Complex.cpow_intCast]
        simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, unitsConj_val]
        rw [show (starRingEnd ℂ) y = ‖(y : ℂ)‖ * ‖(y : ℂ)‖ / y by rw [eq_div_iff y0, ← sq, ← Complex.conj_mul']]
        simp only [div_zpow, mul_zpow, zpow_sub₀ y0, zpow_sub₀ n0, zpow_add₀ n0]
        have := zpow_ne_zero p n0; have := zpow_ne_zero q n0; have := zpow_ne_zero q y0
        field_simp
    rw [((X.K.wtOps k n _).1 τ).1, ((X.K.wtOps k n _).1 τ).1, embeddingParam_eq_embeddingCases, embeddingParam_eq_embeddingCases]
    rcases emb_tri τ with ⟨w, -⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact isEmptyElim w
    · obtain ⟨p, q, e⟩ := C w
      refine ⟨p, ?_⟩
      simp only [embeddingCases_complex, e, pz, Multiset.map_map, Function.comp]
      exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
    · obtain ⟨p, q, e⟩ := C w
      refine ⟨q, ?_⟩
      simp only [embeddingCases_conj, e, pz, Multiset.map_map, Function.comp]
      exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
  rw [(X.K.wtOps _ n _).2.2.2.1] at ra ⊢
  intro τ
  obtain ⟨M, h1, h2⟩ := ra τ
  obtain ⟨a, e⟩ := key τ
  refine ⟨M.map (· + a), h1.map (add_left_injective _), ?_⟩
  rw [e, h2, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => by simp; ring
theorem IsAlgebraicHeckeCharacterOf.sat {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => ∀ φ : Gal k, IsFrob k P φ → FC.sat ⟨k, inferInstance, π.tw η⟩ P =
      (FC.sat ⟨k, inferInstance, π⟩ P).map (· * ι (χ φ⁻¹)) := by
  refine (((X.K.satGal.1 n ⟨k, inferInstance, π⟩).and h.2.2).and (ae_off l Fact.out)).mono fun P hP u φ hφ => ?_
  have u1 := (sph_iff X.K _ P hP).1 (u.1.1 hP).1
  let x := ptk k P hP
  have := (GaloisRepresentationBasics.unramified_tensor_char (x := x) u1 ((X.W.rc.ch1 _ _).2 ⟨_, η.loc_cont x.v, rfl⟩) (c := ι (χ φ⁻¹)) (by simp)
    fun g hg => by
      have g2 : g ∈ Gal k := ((X.W.weil.le x).2 hg).2
      refine (subgroupExtendByZero_of_mem₂ _ hg).trans ((h.2.1 P _ hP _ u.2 ⟨g, hg⟩ ⟨g, g2⟩ rfl).trans ?_)
      have h1 := frob_dec hφ hg
      show _ = _ ^ (-deg k P g)
      generalize deg k P g = d at h1 ⊢
      have h2 := u.1.2 ((φ ^ d)⁻¹ * ⟨g, g2⟩) (by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]; exact mem_inertia_of_mem_localInertiaGroup h1)
      rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at h2
      rw [← h2]; simp).2
  rw [FC.sat, FC.sat, dif_pos hP, dif_pos hP, twistedParam_eq_shift X.K, twistedParam_eq_shift X.K, sat_shift' X.W.weil, sat_shift' X.W.weil]
  refine (congrArg _ ((congrArg _ ((X.K.parOps n x π).2.1 η)).trans this)).trans ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun _ _ => mul_right_comm _ _ _
theorem IsAlgebraicHeckeCharacterOf.aut {k : Fld} [NumberField k] [IsCMField k] {ι : Ql l ≃+* ℂ} {χ : Gal k →* (Ql l)ˣ} {η} (h : IsAlgebraicHeckeCharacterOf ι χ η)
    {R R' : Rep n (Ql l)} (e : ∀ g : Gal k, (R' g).val = (χ g : Ql l) • (R g).val) (a : AutW k ι R) : AutW k ι R' := by
  obtain ⟨π, ra, f⟩ := a.elim
  refine ⟨⟨k, inferInstance, π.tw η⟩, rfl, h.ra X ra, ((ForAlmostAllPrimes₂.and f (h.sat X π)).and h.2.2).mono fun P _ u =>
    ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩⟩
  · rw [e ⟨g, hg.2⟩, u.2 _ hg.1, u.1.1.1 g hg]; simp
  · rw [e ⟨_, inv_mem hφ.1⟩, u.1.2 ⟨φ, hφ.1⟩ hφ, ← Matrix.charpoly_map]
    have := GaloisRepresentationBasics.charpoly_smul₂ (A := (R φ⁻¹).val.map ι.toRingHom)
      (by rw [Matrix.charpoly_map]; exact u.1.1.2 φ hφ) (ι (χ (⟨φ, hφ.1⟩ : Gal k)⁻¹))
    refine Eq.trans (congrArg _ ?_) this
    ext i j; simp
    exact .inl (by rw [← map_inv₀, ← Units.val_inv_eq_inv_val, ← map_inv]; rfl)
theorem exists_hc {k : Fld} [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ) {ψ : G → (Ol l)ˣ}
    (rψ : IsRep (Gal k) (TensorProductLifting.dg (n := 1) fun _ => ψ)) (u : UnrAE k (gen (TensorProductLifting.dg (n := 1) fun _ => ψ)))
    (pc : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → phD.IsPotentiallyCrystalline₂ k P (TensorProductLifting.dg (n := 1) fun _ => ψ)) :
    ∃ (χ : Gal k →* (Ql l)ˣ) (η : Hecke k), IsAlgebraicHeckeCharacterOf ι χ η ∧ ∀ g : Gal k, (χ g : Ql l) = (ψ g : Ol l) := by
  have ch := TensorProductLifting.isRep_diagonalCharacters_iff.1 rψ 0
  let χ : Gal k →* (Ql l)ˣ := (Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom).comp
    (MonoidHom.mk' (fun g => ψ g) fun a b => ch.1 _ a.2 _ b.2)
  have v : ∀ g : Gal k, (χ g : Ql l) = (ψ g : Ol l) := fun _ => rfl
  have e : ∀ g ∈ Gal k, r1 (R.ext1 χ) g = gen (TensorProductLifting.dg (n := 1) fun _ => ψ) g := fun g hg => Units.ext (by
    ext i j; simp [gen, TensorProductLifting.diagonalCharacters_val₂, R.ext1_mem _ hg, v, Subsingleton.elim i 0, Subsingleton.elim j 0])
  obtain ⟨η, a, h1, h2, -, h3, -, h4, -⟩ := algHecke X.cft X.alg (PadicHodge.trans l) ι (χ := χ)
    (R.cont_units (continuousOn_iff_continuous_restrict.1 ch.2)) fun j => by
      obtain ⟨P, h⟩ := PadicHodge.exists_P j
      obtain ⟨k', a1, a2, a3⟩ := pc P h.max (LarsenPink.Ind.mem h)
      obtain ⟨M, d⟩ := PadicHodge.exists_deRham_weights (PadicHodge.local_admissibility_laws l) ⟨a2, h.max, LarsenPink.Ind.mem h⟩ fun j hj => (PadicHodge.local_admissibility_laws l).cris_dR _ _ _ (a3.2 j hj)
      have a := ((PadicHodge.dR_descent_of_le (PadicHodge.local_admissibility_laws l) ⟨inferInstance, h.max, LarsenPink.Ind.mem h⟩ a1 (rψ.mono inf_le_right) d).2 j h).1
      rw [show PadicHodge.localGaloisComap j k P = (Gal k).comap (PadicHodge.res j) from Subgroup.ext fun _ => LarsenPink.mem_localGaloisSubgroup_iff h] at a
      exact ((PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) a.1.1 le_rfl (X := 1) fun _ a => by simpa [PadicHodge.localPullbackRep] using e _ a).2.2.2.1
        ((PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ a)).1
  refine ⟨χ, ⟨η, h1, h2⟩, ⟨fun w => ?_, fun P v hP ho hl w g e => ?_, u.imp fun _ u P hP o g hg => ?_⟩, v⟩
  · have : ∀ τ, ∃ p q : ℤ, ∀ y, R.archimedeanComponentAt τ (iC w y) ^ (-a τ) = y ^ p * uC y ^ q := fun τ => by
      have nr : ¬ (InfinitePlace.mk τ).IsReal := fun h => isEmptyElim (⟨_, h⟩ : RP k)
      rw [R.archimedeanComponentAt, dif_neg nr]
      by_cases c : (⟨.mk τ, InfinitePlace.not_isReal_iff_isComplex.1 nr⟩ : CP k) = w
      · subst c
        split_ifs
        · exact ⟨-a τ, 0, fun y => by simp [iC]⟩
        · exact ⟨0, -a τ, fun y => by simp [iC, uC]⟩
      · exact ⟨0, 0, fun y => by simp [iC, Pi.mulSingle_eq_of_ne c]⟩
    choose p q h using this
    refine ⟨∑ τ, p τ, ∑ τ, q τ, fun y => (h3 (iC w y) rfl fun w => isEmptyElim w).trans ?_⟩
    simp only [h, Finset.prod_mul_distrib]
    congr 1 <;> exact (map_prod (zpowersHom ℂˣ _) (fun τ => Multiplicative.ofAdd _) _).symm
  · rw [Hecke.loc_apply, ← h4 P v hP ho hl w g e, R.eq_of_isLocalIdeleAtFinitePlace (R.localIdele_spec _ _) (isConcentratedAt_localIdeleInclusion v _)]
  · have := congrArg (·.val 0 0) ((e g g.2).trans (u P hP o g ⟨hg, g.2⟩))
    exact Units.ext (by simpa [TensorProductLifting.diagonalCharacters_val₂, R.ext1_coe] using this)
omit X in
theorem semisimple_of_scalar_multiple {H : Subgroup G} {R R' : Rep n (Ql l)} (e : ∀ g ∈ H, ∃ c : Ql l, c ≠ 0 ∧ (R' g).val = c • (R g).val)
    (h : IsSemisimpleOn₂ H R) : IsSemisimpleOn₂ H R' := by
  have st : ∀ V : Submodule (Ql l) (Fin n → Ql l), (∀ g ∈ H, ∀ v ∈ V, (R' g).val *ᵥ v ∈ V) ↔
      ∀ g ∈ H, ∀ v ∈ V, (R g).val *ᵥ v ∈ V := fun V => forall₂_congr fun g hg => forall₂_congr fun v _ => by
    obtain ⟨c, c0, e⟩ := e g hg
    rw [e, Matrix.smul_mulVec, V.smul_mem_iff c0]
  intro V hV
  obtain ⟨V', a, b⟩ := h V ((st V).1 hV)
  exact ⟨V', (st V').2 a, b⟩
theorem of_aut (hn : 0 < n) {k : Fld} {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (h : Aut k ι R) : IsSemisimpleOn₂ (Gal k) R := by
  obtain ⟨π, rfl, p, Y, e⟩ := h
  intro V hV
  obtain ⟨V', a, b⟩ := (isGal X hn (.inl p) ι).ss (V.map (Matrix.GeneralLinearGroup.toLin Y).toLinearEquiv.toLinearMap) (by
    rintro g hg _ ⟨v, hv, rfl⟩
    exact ⟨_, hV g hg v hv, by simp [e g hg, Matrix.mul_assoc]⟩)
  refine ⟨V'.comap (Matrix.GeneralLinearGroup.toLin Y).toLinearEquiv.toLinearMap, fun g hg v hv => ?_, ?_⟩
  · simpa [e g hg, Matrix.mul_assoc] using a g hg _ hv
  · rw [← (Submodule.orderIsoMapComap (Matrix.GeneralLinearGroup.toLin Y).toLinearEquiv).isCompl_iff.symm]
    simpa [Submodule.map_comap_eq_of_surjective (LinearEquiv.surjective _)] using b
theorem _root_.AutomorphicRepresentationsGL.automorphyTwist_holds : AutomorphyTwist := fun n F E₀ l _ ι R ψ a hn hF hE r p rψ u pc m => by
  obtain ⟨fd, _, cm, -⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨χ, η, h, v⟩ := exists_hc X ι rψ u pc
  have r1 := isRep_genericFibre (rep_tw r (TensorProductLifting.isRep_diagonalCharacters_iff.1 rψ 0))
  have r2 : IsRepQ (Gal (F ⊔ E₀)) (twE (gen (TensorProductLifting.tw R ψ)) a) := isRep_cyclotomicTwist r1 a
  have val : ∀ g, (twE (gen (TensorProductLifting.tw R ψ)) a g).val = (eps l g ^ a * ((ψ g : Ol l) : Ql l)) • (gen R g).val := fun g => by
    rw [cyclotomicTwist_val₃, gen_tw, smul_smul, zpow_natCast]
  have nz : ∀ g, eps l g ^ a * ((ψ g : Ol l) : Ql l) ≠ 0 := fun g => mul_ne_zero (pow_ne_zero _ (eps_ne g)) (by simp)
  replace p := (odd_zero hn).2 p
  have p2 : PolOddE (F ⊔ E₀) 0 (twE (gen (TensorProductLifting.tw R ψ)) a) := fun c hc => (p c hc).imp fun J p => ⟨p.1, p.2.1, fun g hg => by
    have e : eps l (c * g * c) = eps l g := by
      obtain ⟨-, -, -, h1, -⟩ := X.K.cmf F E₀ hF hE
      rw [GaloisComparison.eps_mul, GaloisComparison.eps_mul, mul_right_comm, ← GaloisComparison.eps_mul, (h1 c hc).2.2, GaloisComparison.eps_one, one_mul]
    rw [val, val, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_comm, smul_comm _ (_ * _),
      p.2.2 g hg, smul_smul, e, mul_mul_mul_comm, ← pow_add, ← two_mul, m c hc g hg, one_smul]⟩
  refine ⟨fun A => ?_, fun A => ?_⟩
  · have s := of_aut X hn A
    exact (aut_cm X hn hF hE r2 (semisimple_of_scalar_multiple (fun g _ => ⟨_, nz g, val g⟩) s) p2).2 (automorphic_cyclotomicTwist X fd r1 a
      (h.aut X (fun g => by rw [gen_tw, v]) ((aut_cm X hn hF hE (isRep_genericFibre r) s p).1 A)))
  · have s := of_aut X hn A
    refine (aut_cm X hn hF hE (isRep_genericFibre r) (semisimple_of_scalar_multiple (fun g _ => ⟨_, inv_ne_zero (nz g), by
      rw [val, inv_smul_smul₀ (nz g)]⟩) s) p).2 (h.inv.aut X (fun g => ?_)
      (automorphic_cyclotomicTwist X fd r2 (-a) ((aut_cm X hn hF hE r2 s p2).1 A)))
    rw [cyclotomicTwist_val₃, val, smul_smul, smul_smul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, v, _root_.zpow_neg,
      zpow_natCast, ← mul_inv, mul_comm (_ : Ql l) (_ ^ a), inv_mul_cancel₀ (nz g), one_smul]
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n l : ℕ} [Fact l.Prime]
theorem pick {H E : Type} [Group H] [Field E] [CharZero E] {d : ℕ} {ρ ρ' : Fin d → H →* Mat n E}
    (h : ∀ i, Irred (ρ i)) (h' : ∀ i, GaloisRepresentationBasics.IsSemisimpleMatrixRep (ρ' i)) (e : ∀ g, ∑ i, trc (ρ i) g = ∑ i, trc (ρ' i) g) (i) :
    ∃ j, trc (ρ i) = trc (ρ' j) := by
  choose I fI m s r a c1 c2 c3 _ c5 using fun j => GaloisRepresentationBasics.IsSemisimpleMatrixRep.dc n _ (h' j)
  have tr : ∀ j g, trc (ρ' j) g = ∑ x, trc (s j x) g := fun j g => by
    rw [trc, ← mul_one (ρ' j g), ← c5 j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, c2, Matrix.trace_mul_cycle, c3, Matrix.one_mul, trc]
  have := multiset_eq_of_sum_irreducible_eq (M := Finset.univ.val.map fun i => trc (ρ i))
    (M' := Finset.univ.val.map fun x : Σ j, I j => trc (s x.1 x.2)) (by simpa using fun j => ⟨_, _, h j, rfl⟩)
    (fun _ h => by obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; exact ⟨_, _, c1 x.1 x.2, rfl⟩) (by
      funext g
      rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum, Finset.sum_apply, Finset.sum_apply, e,
        Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun j _ => tr j g)
  obtain ⟨⟨j, x⟩, -, hx⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  refine ⟨j, hx.symm.trans (funext fun g => ?_)⟩
  have hm : m j x = n := by simpa [trc] using congrFun hx 1
  have := c2 j x g
  have h3 := c3 j x
  rw [trc, trc, ← mul_one (ρ' j g), ← (Matrix.mul_eq_one_comm_of_equiv (finCongr hm)).1 h3, ← Matrix.mul_assoc, this,
    Matrix.trace_mul_cycle, h3, Matrix.one_mul]
theorem rep_iso {H : Subgroup G} {R R' : Rep n (Ql l)} (e : Iso H R R') (h : IsRepQ H R) : IsRepQ H R' := by
  obtain ⟨Y, e⟩ := e
  exact ⟨fun a ha b hb => by rw [e _ ha, e _ hb, e _ (mul_mem ha hb), h.1 a ha b hb]; group,
    ((continuousOn_const.mul h.2).mul continuousOn_const).congr fun g hg => by rw [e g hg]; rfl⟩
theorem isRep_conj₂ {H : Subgroup G} {R : Rep n (Ql l)} (hR : IsRepQ H R) {s : G} (nm : ∀ g, g ∈ H ↔ s * g * s⁻¹ ∈ H) :
    IsRepQ H fun g => R (s * g * s⁻¹) := ⟨fun a ha b hb => by
  rw [← hR.1 _ ((nm a).1 ha) _ ((nm b).1 hb)]; group, hR.2.comp (by fun_prop) fun g hg => (nm g).1 hg⟩
theorem unitary_of_RACSDC {K : Type} [Field K] [NumberField K] [IsCMField K] {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (cc0 K)).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  exact ⟨s, by have := congrArg Complex.re this; simp at this; linarith, hs⟩
theorem isConjugateDualTwist_of_translate (W : WeilDeligneTheory.T.Weil) {M : Fld} (fM : FiniteDimensional ℚ M) {t : Ideal Zb → Multiset ℂ} {c g : G} {a : ℤ} {d : ℕ}
    (od : Odd d) (iv : ∀ h ∈ Gal M, ForAlmostAllPrimes₂ fun P => t (h • P) = t P) (cc : c * c = 1) (n2 : GaloisRepresentationBasics.Tr c M M)
    (hg : GaloisRepresentationBasics.Tr g M M) (gd : g ^ d ∈ Gal M) (ab : c * g * c⁻¹ * g⁻¹ ∈ Gal M)
    (h : IsConjugateDualTwist M c a t fun P => t (g • P)) : IsConjugateDualTwist M c a t t := by
  have h2 : ForAlmostAllPrimes₂ fun P => t ((g * g) • P) = t P := by
    refine (((ForAlmostAllPrimes₂.smul h g).and (ForAlmostAllPrimes₂.smul h c)).and ((iv _ ab).smul (g * c))).mono fun P hP e => ?_
    beta_reduce at e
    have e3 := e.2
    rw [smul_smul, show c * g * c⁻¹ * g⁻¹ * (g * c) = c * g by group, mul_smul, mul_smul] at e3
    rw [mul_smul, e.1.1, e3, e.1.2, smul_smul, cc, one_smul, hg.qq, n2.qq, Multiset.map_map]
    simp [mul_comm, zpow_ne_zero _ (q_ne W fM hP)]
  have h3 : ∀ m : ℕ, ForAlmostAllPrimes₂ fun P => t ((g * g) ^ m • P) = t P := fun m => by
    induction m with
    | zero => exact ⟨∅, fun _ _ _ => by simp⟩
    | succ m ih => exact ((ih.smul (g * g)).and h2).mono fun P _ e => by rw [pow_succ, mul_smul, e.1, e.2]
  obtain ⟨m, rfl⟩ := od
  refine ((ForAlmostAllPrimes₂.and h ((h3 m).smul g)).and (iv _ gd)).mono fun P _ e => ?_
  beta_reduce at e
  rw [← e.1.1, ← e.1.2, ← e.2, smul_smul, pow_succ, pow_mul, sq]
variable (X : SolubleAutomorphy)
include X
theorem exists_eq_of_sum_satake_eq (hn : 0 < n) {k : Fld} [NumberField k] {d : ℕ} {a b : Fin d → Cusp k (Fin n)} (ua : ∀ j, (a j).Unitary)
    (ub : ∀ j, (b j).Unitary) (e : ForAlmostAllPrimes₂ fun P => ∑ j, FC.sat ⟨k, inferInstance, a j⟩ P =
      ∑ j, FC.sat ⟨k, inferInstance, b j⟩ P) (j) : ∃ i, b j = a i := by
  have := X.G.jacquetShalikaMultiplicityOne k (Finset.univ.val.map fun j => (⟨⟨n, a j⟩, hn, ua j⟩, (1 - (n : ℝ)) / 2))
    (Finset.univ.val.map fun j => (⟨⟨n, b j⟩, hn, ub j⟩, (1 - (n : ℝ)) / 2)) ((GaloisRepresentationBasics.ae_cof e).mono fun v e => by
      have key : ∀ π : Cusp k (Fin n), FC.sat ⟨k, inferInstance, π⟩ (ptV k v).P =
          sat (shift ((1 - (n : ℝ)) / 2) (π.par (ptV k v))) := fun π => by
        rw [FC.sat, dif_pos (ptV k v).max, twistedParam_eq_shift X.K]
        have : ∀ (w : HeightOneSpectrum (𝓞 k)) (ho), w = v → sat (shift ((1 - (n : ℝ)) / 2) (Cusp.par
            ⟨k, inferInstance, w, _, (ptV k v).max, ho⟩ π)) = sat (shift ((1 - (n : ℝ)) / 2) (π.par (ptV k v))) := by
          rintro _ _ rfl; rfl
        exact this _ _ (HeightOneSpectrum.ext (ptV k v).ov)
      simp only [key] at e
      simp only [isobaricSumParameter, Multiset.bind_map]
      exact (multiset_map_finset_sum _ _ _).trans (e.trans (multiset_map_finset_sum _ _ _).symm))
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (this.symm ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
  exact ⟨i, (eq_of_heq (Sigma.mk.inj (congrArg (fun p : UC k × ℝ => p.1.1) hi)).2).symm⟩
theorem tr_eq {k : Fld} (fd : FiniteDimensional ℚ k) {ι : Ql l ≃+* ℂ} {d : ℕ} {ρ ρ' : Fin d → Rep n (Ql l)}
    {t t' : Fin d → Ideal Zb → Multiset ℂ} (r : ∀ i, IsRepQ (Gal k) (ρ i)) (r' : ∀ i, IsRepQ (Gal k) (ρ' i))
    (f : ∀ i, HasFr k ι (ρ i) (t i)) (f' : ∀ i, HasFr k ι (ρ' i) (t' i)) (e : ForAlmostAllPrimes₂ fun P => ∑ i, t i P = ∑ i, t' i P)
    {g} (hg : g ∈ Gal k) : ∑ i, (ρ i g).val.trace = ∑ i, (ρ' i g).val.trace := by
  have bv : ∀ (ρ : Fin d → Rep n (Ql l)) g, ∑ i, (ρ i g).val.trace = (bd ρ g).val.trace := fun ρ g => by
    rw [bd_val, ← Matrix.trace_blockDiagonal]
    exact (finProdFinEquiv.symm.sum_comp fun x => Matrix.blockDiagonal (fun i => (ρ i g).val) x x).symm
  refine GaloisRepresentationBasics.dense_frob X.W.cheb fd (f := fun g => ∑ i, (ρ i g).val.trace) (f' := fun g => ∑ i, (ρ' i g).val.trace)
    (continuousOn_finsetSum _ fun i _ => continuous_id.matrix_trace.comp_continuousOn (r i).2)
    (continuousOn_finsetSum _ fun i _ => continuous_id.matrix_trace.comp_continuousOn (r' i).2)
    (((ForAlmostAllPrimes₂.and (fr_bd f fun g _ => bd_val ρ g) (fr_bd f' fun g _ => bd_val ρ' g)).and e).mono fun P _ h φ hφ => ?_) hg
  have := Polynomial.map_injective _ ι.toRingHom.injective ((h.1.1.2 φ hφ).trans
    ((congrArg polyOf h.2).trans (h.1.2.2 φ hφ).symm))
  rw [bv, bv, trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, this]
theorem regularAlgebraic_of_lift_odd {k k' : Fld} [NumberField k] [NumberField k'] (le : k ≤ k') {d : ℕ} (od : Odd d)
    {π : Cusp k (Fin (n * d))} {p : Fin d → Cusp k' (Fin n)} (s : IsStrongLifting le π p) (ra : π.IsRegularAlgebraic) (j) : (p j).IsRegularAlgebraic := by
  rw [(X.K.wtOps _ _ _).2.2.2.1] at ra ⊢
  intro φ
  obtain ⟨M, h1, h2⟩ := ra (φ.comp (incl le))
  obtain ⟨a, rfl⟩ := od
  have l1 : (p j).inf φ ≤ M.map fun z : ℤ => (z : ℂ) + (((n * (2 * a + 1) : ℕ) : ℂ) - 1) / 2 := by
    rw [← h2, ((X.K.wtOps _ _ _).1 _).1, ((X.K.wtOps _ _ _).1 _).1, s.2.1]
    exact Multiset.map_le_map (Finset.single_le_sum (f := fun j => (p j).parameterAtEmbedding φ) (fun _ _ => zero_le) (Finset.mem_univ j))
  have nd := Multiset.nodup_of_le l1 (h1.map fun _ _ h => by simpa using h)
  have : ∀ z ∈ (p j).inf φ, ∃ y : ℤ, (y : ℂ) + ((n : ℂ) - 1) / 2 = z := fun z hz => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le l1 hz)
    exact ⟨y + n * a, by push_cast; ring⟩
  choose y hy using this
  have e : (p j).inf φ = (((p j).inf φ).pmap y fun _ h => h).map fun z : ℤ => (z : ℂ) + ((n : ℂ) - 1) / 2 := by
    simp [Multiset.map_pmap, hy, Multiset.pmap_eq_map]
  exact ⟨_, Multiset.Nodup.of_map _ (e ▸ nd), e⟩
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {n d l : ℕ} [Fact l.Prime] {F F' E₀ : Fld} {σ : Fin d → G}
theorem ind_tw (c : TensorProductLifting.Cyc d F F' E₀ σ) (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} {R : Rep (n * d) (Ql l)}
    (h : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ r R) {χ : Gal (F ⊔ E₀) →* ℂˣ} (k : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal (F' ⊔ E₀)) :
    Iso (Gal (F ⊔ E₀)) R (twF ι R χ) := by
  let D : (Fin d → ℂˣ) → Matrix (Fin (n * d)) (Fin (n * d)) (Ql l) := fun z =>
    diagonal fun x => ι.symm (z (finProdFinEquiv.symm x).2)
  have hD : ∀ z, D z * D z⁻¹ = 1 := fun z => by simp [D, ← map_mul]
  let z : Fin d → ℂˣ := fun i => χ ⟨σ i, c.mem i⟩
  refine ⟨⟨D z, D z⁻¹, hD z, hD z⁻¹⟩, fun g hg => Units.ext ?_⟩
  rw [characterTwist_val _ _ _ hg]
  show _ = D z * (R g).val * D z⁻¹
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [D, diagonal_mul, mul_diagonal, Equiv.symm_apply_apply, Matrix.smul_apply, h g hg, smul_eq_mul]
  split_ifs with e
  · have := (k (⟨σ i, c.mem i⟩⁻¹ * ⟨g, hg⟩ * ⟨σ j, c.mem j⟩)).2
      (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; exact e)
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at this
    rw [mul_right_comm, ← map_mul, ← Units.val_mul, Pi.inv_apply, show z i = _ from this, mul_inv_cancel_right]
  · simp
variable (X : SolubleAutomorphy)
include X
theorem sat_lift {k k' : Fld} [NumberField k] [NumberField k'] (le : k ≤ k') {κ : ℕ} (hκ : n * d = n + 2 * κ)
    {π : Cusp k (Fin (n * d))} {p : Fin d → Cusp k' (Fin n)} (s : IsStrongLifting le π p) : ForAlmostAllPrimes₂ fun P =>
      (FC.sat ⟨k, inferInstance, π⟩ P).map (· ^ relativeResidueDegree₂ k k' P) =
        ∑ j, (FC.sat ⟨k', inferInstance, p j⟩ P).map (· * (GaloisComparison.qq k' P : ℂ) ^ κ) := by
  refine (X.K.satGal.1 _ ⟨k, inferInstance, π⟩).mono fun P hP u => ?_
  have e := congrArg sat (s.1 P hP)
  have u1 : Unr (π.par (ptk k P hP)) := (X.K.parOps _ (ptk k P hP) π).2.2.2.2.2.1.1 (u hP).1
  replace e := ((satRes X.W).1 (ptk k P hP) (ptk k' P hP) _ ⟨le, rfl⟩ u1).2.symm.trans e
  replace e := e.trans (map_sum (Multiset.mapAddMonoidHom _) _ _)
  have q0 := q_ne X.W.weil (k := k') inferInstance hP
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift X.K, sat_shift' X.W.weil, Multiset.map_map]
  simp only [Function.comp_def, mul_pow]
  generalize hc : (((GaloisComparison.qq (FC.pt ⟨k, inferInstance, π⟩ P hP).k (FC.pt ⟨k, inferInstance, π⟩ P hP).P : ℕ) : ℂ) ^
    (_ : ℂ)) ^ _ = c₀
  refine (Multiset.map_map (· * c₀) (· ^ relativeResidueDegree₂ k k' P) _).symm.trans ((congrArg (Multiset.map (· * c₀)) e).trans ?_)
  rw [multiset_map_finset_sum, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FC.sat, dif_pos hP, twistedParam_eq_shift X.K, sat_shift' X.W.weil, Multiset.map_map (· * _) (· * _)]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, mul_assoc]
  congr 1
  show (((GaloisComparison.qq k P : ℕ) : ℂ) ^ _) ^ _ = ((GaloisComparison.qq k' P : ℕ) : ℂ) ^ _ * _
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ q0,
    residueCard_eq_pow_residueDegree₂ X.K X.W.weil inferInstance inferInstance le hP, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, hκ]
  congr 1; push_cast; ring
theorem exists_induced_of_twist_invariant (hd : d.Prime) (hn : Odd n) (od : Odd d) (hF : TR F) (hE : ImaginaryQuadratic E₀) (c : TensorProductLifting.Cyc d F F' E₀ σ)
    [NumberField ↥(F ⊔ E₀)] [NumberField ↥(F' ⊔ E₀)] {s τ η} (C : CycExt (F ⊔ E₀) (F' ⊔ E₀) d s τ η) {κ : ℕ}
    (hκ : n * d = n + 2 * κ) {π : Cusp ↥(F ⊔ E₀) (Fin (n * d))} (rc : FC.IsRegularAlgebraicConjSelfDualCM ⟨_, inferInstance, π⟩) (e : π.tw η = π) :
    ∃ p : Fin d → Cusp ↥(F' ⊔ E₀) (Fin n), (∀ j, FC.IsRegularAlgebraicConjSelfDualCM ⟨_, inferInstance, p j⟩) ∧ ForAlmostAllPrimes₂ fun P =>
      (FC.sat ⟨_, inferInstance, π⟩ P).map (· ^ relativeResidueDegree₂ (F ⊔ E₀) (F' ⊔ E₀) P) =
        ∑ j, (FC.sat ⟨_, inferInstance, p j⟩ P).map (· * (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ^ κ) := by
  obtain ⟨fL, _, cL, cx, ⟨cc, hcc⟩, -, -, jL⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨fM, _, cM, cx', -, -, -, jM⟩ := X.K.cmf F' E₀ c.tr hE
  have hN := Nat.mul_pos hn.pos hd.pos
  have u := unitary_of_RACSDC rc.2
  obtain ⟨m, π₁, hm, u₁, -, w⟩ := X.ab _ _ d s τ η C hd _ π hN u e
  obtain rfl : n = m := Nat.eq_of_mul_eq_mul_right hd.pos hm
  have up := fun j : Fin d => ArthurClozelStrongLifting.unitary_cj_of_unitary u₁ (τ ^ j.val : _ ≃+* _).symm
  have S := X.a51 _ _ d s τ η C hd _ n d π _ hn.pos rfl u up w
  have pw := sat_lift X C.le hκ S
  have τp : ∀ (i : ℕ) a, ((τ ^ i : _ ≃+* _) a : Qb) = (s ^ i) a := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => intro a; rw [pow_succ, pow_succ, RingAut.mul_apply, ih, C.res]; rfl
  have sj : ∀ j : Fin d, ForAlmostAllPrimes₂ fun P => FC.sat ⟨_, fM, π₁.cj (τ ^ j.val : _ ≃+* _).symm⟩ P =
      FC.sat ⟨_, fM, π₁⟩ ((s ^ j.val)⁻¹ • P) := fun j => (X.K.satOps n _ fM π₁).2.2.1 _ _ fun a => by
    conv_rhs => rw [← (τ ^ j.val : _ ≃+* _).apply_symm_apply a, τp]
    exact ((s ^ j.val).symm_apply_apply _).symm
  have ra := regularAlgebraic_of_lift_odd X C.le od S rc.2.1
  obtain ⟨p, hp⟩ : ∃ p : Fin d → Cusp ↥(F' ⊔ E₀) (Fin n), ∀ j, π₁.cj (τ ^ j.val : _ ≃+* _).symm = p j := ⟨_, fun _ => rfl⟩
  simp only [hp] at pw sj up ra
  clear S w hp
  refine ⟨p, fun j => ?_, pw⟩
  obtain ⟨c1, c2, c3⟩ := cx cc hcc
  have c4 := (cx' cc hcc).1
  have nL : GaloisRepresentationBasics.Tr cc (F ⊔ E₀) (F ⊔ E₀) := conj_gal X.K hF hE c1
  have nM : GaloisRepresentationBasics.Tr cc (F' ⊔ E₀) (F' ⊔ E₀) := conj_gal X.K c.tr hE c4
  have dL := star_cm X hN (jL cc c1 c2) π
  rw [show π.cj _ = π.dual from rc.2.2, Cusp.dual_dual] at dL
  have dM := star_cm X hn.pos (jM cc c4 c2)
  obtain ⟨i, hi⟩ := exists_eq_of_sum_satake_eq X hn.pos up (b := fun j => ((p j).cj (cc0 _)).dual) (fun j => (ArthurClozelStrongLifting.unitary_cj_of_unitary (up j) _).dual)
    ((((pw.and (pw.smul cc)).and dL).and (ForAlmostAllPrimes₂.all Finset.univ fun i => dM (p i))).mono fun P hP e => by
      have q0 := q_ne X.W.weil fM hP
      refine Multiset.map_injective (mul_left_injective₀ (pow_ne_zero κ q0)) ?_
      have e1 := e.1.1.2
      rw [relativeResidueDegree₂, nL.qq, nM.qq, ← relativeResidueDegree₂] at e1
      have e2 := congrArg (Multiset.map fun α => α⁻¹ * (GaloisComparison.qq (F' ⊔ E₀) P : ℂ) ^ (((n * d : ℕ) : ℤ) - 1 - 0)) e1
      rw [Multiset.map_map, multiset_map_finset_sum] at e2
      rw [multiset_map_finset_sum, multiset_map_finset_sum, ← e.1.1.1, e.1.2, Multiset.map_map]
      refine (Multiset.map_congr rfl fun z _ => ?_).trans (e2.trans (Finset.sum_congr rfl fun i _ => ?_))
      · simp only [Function.comp, mul_pow, inv_pow, residueCard_eq_pow_residueDegree₂ X.K X.W.weil fL fM C.le hP, Nat.cast_pow]
        rw [← zpow_natCast (_ ^ _), ← _root_.zpow_mul, ← zpow_natCast (GaloisComparison.qq _ _ : ℂ), ← _root_.zpow_mul,
          mul_comm (relativeResidueDegree₂ _ _ _ : ℤ)]
      · rw [e.2 i (Finset.mem_univ i), Multiset.map_map, Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ => ?_
        simp only [Function.comp, hκ]
        rw [mul_inv, mul_assoc, mul_assoc, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ q0, ← zpow_add₀ q0]
        congr 2; push_cast; ring) j
  have gm : s ^ j.val * (s ^ i.val)⁻¹ ∈ Gal (F ⊔ E₀) := mul_mem (pow_mem C.mem _) (inv_mem (pow_mem C.mem _))
  have d1 := dM (p j)
  rw [show ((p j).cj _).dual = p i from hi] at d1
  refine ⟨cM, ra j, dd (star_eq X (dM (p j)) (isConjugateDualTwist_of_translate X.W.weil fM od (fun h hh => sat_inv X ⟨_, fM, p j⟩ hh) c3 nM
    (mem_gal_iff_conj_mem_of_cyclic c hE gm) (cyc_pow c _ gm) ?_ (((ForAlmostAllPrimes₂.and d1 (sj i)).and ((sj j).smul (s ^ j.val * (s ^ i.val)⁻¹))).mono
      fun P _ e => e.2.trans (by rw [smul_smul, inv_mul_cancel_left]; exact e.1.2.symm.trans e.1.1))))⟩
  generalize s ^ j.val * (s ^ i.val)⁻¹ = g at gm
  refine mem_Gal_sup.2 ⟨?_, mul_mem (Gal_sup_le_right ((nL g).1 gm)) (inv_mem (Gal_sup_le_right gm))⟩
  rw [mul_assoc, mul_assoc, ← mul_assoc g]
  exact mul_mem c4 (by simpa using TensorProductLifting.Cyc.conj c (inv_mem (Gal_sup_le_left gm)) (inv_mem c4))
theorem _root_.AutomorphicRepresentationsGL.automorphy_induction_prime : AutomorphyInductionPrime := fun n d F F' E₀ σ l _ ι r R hd hn od hF hE c rr ir ind au => by
  obtain ⟨fL, _, cL, -⟩ := X.K.cmf F E₀ hF hE
  obtain ⟨fM, _, cM, -⟩ := X.K.cmf F' E₀ c.tr hE
  have hN := Nat.mul_pos hn.pos hd.pos
  obtain ⟨κ, hκ⟩ : ∃ κ, n * d = n + 2 * κ := by
    obtain ⟨a, rfl⟩ := od; exact ⟨n * a, by ring⟩
  rw [show (n * d - n) / 2 = κ by omega]
  have ind' : IsIndN (F ⊔ E₀) (F' ⊔ E₀) σ (gen r) (gen R) := fun g hg a i b j => by
    show algebraMap _ _ ((R g).val _ _) = _
    rw [ind g hg]; split_ifs <;> simp [gen]
  obtain ⟨π, rc, e⟩ : ∃ π : Cusp ↥(F ⊔ E₀) (Fin (n * d)), FC.IsRegularAlgebraicConjSelfDualCM ⟨_, fL, π⟩ ∧
      Iso (Gal (F ⊔ E₀)) (gen R) (gen (FC.r ⟨_, fL, π⟩ l ι)) := by
    obtain ⟨π, hk, p, e⟩ := au
    have rc := racsdc_of_pol X.K hF hE hk p
    obtain ⟨k, fd, π⟩ := π
    obtain rfl : k = F ⊔ E₀ := hk
    exact ⟨π, rc, e⟩
  have gd : Gd ⟨_, fL, π⟩ := .inl (.inl rc)
  have hR := rep_iso e.symm (isRep_genericFibre (isGal X hN gd ι).rep)
  have f := fr_of_iso X hN gd e
  obtain ⟨ξ, x1, x2, x3⟩ := c.hom
  obtain ⟨τ, η, C⟩ := X.cyc (F ⊔ E₀) (F' ⊔ E₀) d ξ (σ ⟨1, hd.one_lt⟩) hd c.le (x1.mono Gal_sup_le_left) (fun g hg => by
    rw [x2 g (Gal_sup_le_left hg), mem_Gal_sup, and_iff_left (Gal_sup_le_right hg)]) (c.mem _) (by simp [x3])
  obtain ⟨χ, kχ, aχ⟩ := C.eta
  obtain ⟨p, rp, pw⟩ := exists_induced_of_twist_invariant X hd hn od hF hE c C hκ rc (X.K.satSMO _ _ fL _ _
    ((X.K.fr _ l _ ι _ _ fL (characterTwist_spec fM ι (fun g => (kχ g).2) hR).1 (fr_tw X fM (fun g => (kχ g).2) aχ hR f)).2.2.1 _
      ((X.K.fr _ l _ ι _ _ fL hR f).1 _ (ind_tw c ι ind' kχ))))
  have fM1 := (X.K.fr _ l _ ι _ _ fL hR f).2.2.2.1 _ c.le fM
  have nm := fun i => mem_gal_iff_conj_mem_of_cyclic c hE (inv_mem (c.mem i))
  have r0 := isRep_genericFibre rr
  have z : Fin d := ⟨0, hd.pos⟩
  obtain ⟨t, ft, -⟩ := exists_fr X.W.weil fM ι r0.1 ((ForAlmostAllPrimes₂.smul fM1 (σ z)).mono fun P _ u g hg => Units.ext (by
    have m := (nm z (σ z * g * (σ z)⁻¹)).2 (by simpa [mul_assoc] using hg.2)
    have := induced_val_eq_blockDiagonal c ind' m
    rw [u.1 _ ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hg.1), m⟩] at this
    ext a b
    simpa [mul_assoc, Matrix.one_apply] using
      (congrFun (congrFun this (finProdFinEquiv (a, z))) (finProdFinEquiv (b, z))).symm))
  have fi := fun i => (X.K.fr n l _ ι _ _ fM r0 ft).2.2.2.2.2.1 (σ i)⁻¹ (nm i)
  have g := fun j => isGal X hn.pos (π := ⟨_, fM, p j⟩) (.inl (.inl (rp j))) ι
  have T := fun j => (X.K.fr n l _ ι _ _ fM (isRep_genericFibre (g j).rep) ((g j).fr X.K)).2.2.2.2.1 (-κ)
  have tr := fun x hx => tr_eq X fM (fun i => isRep_conj₂ r0 (nm i)) (fun j => (T j).1) fi (fun j => (T j).2.2)
    ((((X.K.fr _ l _ ι _ _ fM (hR.mono (gal_anti c.le)) fM1).2.2.1 _
      (fr_bd fi fun g hg => induced_val_eq_blockDiagonal c ind' hg)).and pw).mono fun P _ e => by
        simpa using e.1.symm.trans e.2) (g := x) hx
  have ss : ∀ {A : Rep n (Ql l)} (h : IsHom (Gal (F' ⊔ E₀)) A), IsSemisimpleOn₂ (Gal (F' ⊔ E₀)) A → GaloisRepresentationBasics.IsSemisimpleMatrixRep (GaloisRepresentationBasics.toH h) :=
    fun h s U hU => (s U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩
  have i0 : ∀ i, Irr (Gal (F' ⊔ E₀)) fun x => gen r ((σ i)⁻¹ * x * (σ i)⁻¹⁻¹) := fun i V hV => ir V fun x hx v hv => by
    simpa [mul_assoc] using hV (σ i * x * (σ i)⁻¹) ((nm i _).2 (by simpa [mul_assoc] using hx)) v hv
  obtain ⟨j, hj⟩ := pick (ρ := fun i => GaloisRepresentationBasics.toH (isRep_conj₂ r0 (nm i)).1) (ρ' := fun j => GaloisRepresentationBasics.toH (T j).1.1)
    (fun i => ⟨hn.pos, fun V hV => i0 i V fun x hx => hV ⟨x, hx⟩⟩) (fun j => ss _ ((T j).2.1 (g j).ss))
    (fun x => tr x x.2) ⟨0, hd.pos⟩
  obtain ⟨Y, hY⟩ := GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ss _ (semisimple_of_irreducible₈ (i0 _))) (ss _ ((T j).2.1 (g j).ss)) hj
  have s0 : σ ⟨0, hd.pos⟩ ∈ Gal (F' ⊔ E₀) := by simpa using cyc_s hd.one_lt c ⟨0, hd.pos⟩
  refine ⟨⟨_, fM, p j⟩, rfl, .inl (rp j), Y * (gen r (σ ⟨0, hd.pos⟩))⁻¹, fun x hx => Units.ext ?_⟩
  have h : Y * gen r ((σ ⟨0, hd.pos⟩)⁻¹ * x * (σ ⟨0, hd.pos⟩)⁻¹⁻¹) = twE _ (-κ) x * Y := Units.ext (hY ⟨x, hx⟩)
  rw [inv_inv, r0.1 _ (mul_mem (inv_mem s0) hx) _ s0, r0.1 _ (inv_mem s0) _ hx, r0.1.inv s0, ← mul_inv_eq_iff_eq_mul] at h
  rw [Units.val_mul, Units.val_mul _ (twE _ _ _), cyclotomicTwist_val₃, Matrix.mul_smul, Matrix.smul_mul, ← Units.val_mul,
    ← Units.val_mul, show _ * gen r x * _ = _ from Eq.trans (by group) h, cyclotomicTwist_val₃, smul_smul,
    ← zpow_add₀ (eps_ne x), add_neg_cancel, zpow_zero, one_smul]
end AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers
end
end
