import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclotomicCharacterNorm
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical IntermediateField
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime]
theorem def_fld {k : Fld} {ρ : Rep n (Ql l)} (h : IsRepQ (Gal k) ρ) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ Gal k, ∀ a b, (ρ g).val a b ∈ E := by
  let j : Qb →+* Ql l := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql l)).toRingHom
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc : Continuous fun g : Gal k => (ρ g).val := h.2.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : Gal k | ∀ a b, (ρ g).val a b ∈ ℚ_[l]⟮j y⟯}) (fun y => by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hcl : IsClosed (ℚ_[l]⟮j y⟯ : Set (Ql l)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[l]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage (hc.matrix_elem a b)) (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : Fin n × Fin n => (ρ g).val c.1 c.2
      obtain ⟨y, rfl⟩ := LarsenPink.cofinal j E
      exact Set.mem_iUnion.2 ⟨y, fun a b => hE (a, b)⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Gal k => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : T × Fin n × Fin n => (ρ c.1).val c.2.1 c.2.2
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (j y))
  refine ⟨E ⊔ ℚ_[l]⟮j y⟯, inferInstance, fun g hg a b => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : Gal k) := by
    rw [← h.1 _ x.2 _ (Subtype.prop _)]; simp
  rw [e, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem ((le_sup_left : E ≤ _) (hE (⟨x, hx⟩, a, c)))
    ((le_sup_right : _ ≤ E ⊔ _) (h2 c b))
theorem lift_res (Y : GL (Fin n) (kl l)) :
    ∃ X : GL (Fin n) (Ol l), GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X = Y := by
  choose a ha using fun i j => IsLocalRing.residue_surjective (Y.val i j)
  have e : (IsLocalRing.residue (Ol l)).mapMatrix (of a) = Y.val := by ext i j; exact ha i j
  have : IsUnit (of a) := (isUnit_iff_isUnit_det _).2 ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by
    rw [RingHom.map_det, e]; exact ((isUnit_iff_isUnit_det _).1 Y.isUnit).ne_zero))
  exact ⟨this.unit, Units.ext e⟩
theorem coefficientRingEmbedding_injective (E : Cf l) : Function.Injective (oE E) := Subring.inclusion_injective _
theorem mem_range_oE_of_coe_mem {E : Cf l} {x : Ol l} (h : (x : Ql l) ∈ E) : x ∈ (oE E).range := ⟨⟨x, h, x.2⟩, rfl⟩
theorem large (k : Fld) [NumberField k] : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ j : k →+* Ql l, ∀ a, j a ∈ E := by
  let b := Module.finBasis ℚ k
  obtain ⟨E, fd, h⟩ := LarsenPink.fin_fld fun c : (k →+* Ql l) × Fin _ => c.1 (b c.2)
  refine ⟨E, fd, fun j a => ?_⟩
  rw [← b.sum_repr a, map_sum]
  exact sum_mem fun i _ => by
    rw [map_rat_smul, Rat.smul_def]; exact mul_mem (SubfieldClass.ratCast_mem E _) (h (j, i))
theorem isOrdinaryAt_of_triangularizing_basis (hc : CFT) (ch : Chebotarev) (x : Pt) [IsCMField x.k] {E : Cf l} {R : Rep n (Ol l)} {ρ : Rep n (OE E)}
    (r : IsRep x.D R) (e : ∀ g ∈ x.D, push (oE E) ρ g = R g) {X : GL (Fin n) (Ol l)} {N : Fld}
    (fN : FiniteDimensional ℚ N) (h1 : ∀ g ∈ x.D, (X * R g * X⁻¹).val.BlockTriangular id)
    (h2 : ∀ g ∈ LocalInertiaGroup x.k x.P ⊓ Gal N, ∀ i, (((X * R g * X⁻¹).val i i : Ol l) : Ql l) * eps l g ^ i.val = 1)
    (h3 : ∀ i j, (X.val i j : Ql l) ∈ E) (h4 : ∀ i j, (X⁻¹.val i j : Ql l) ∈ E) : IsOrdinaryAtPlace E x ρ := by
  obtain ⟨Y, rfl⟩ := mem_range_GL (coefficientRingEmbedding_injective E) X (fun i j => mem_range_oE_of_coe_mem (h3 i j)) fun i j => mem_range_oE_of_coe_mem (h4 i j)
  set X := GeneralLinearGroup.map (oE E) Y with hX
  have v : ∀ g ∈ x.D, ∀ i j, oE E ((Y * ρ g * Y⁻¹).val i j) = (X * R g * X⁻¹).val i j := fun g hg i j => by
    rw [← e g hg, hX, push, ← map_inv, ← map_mul, ← map_mul]; rfl
  refine ⟨0, Y, fun _ => antitone_const, fun g hg i j c => coefficientRingEmbedding_injective E ((v g hg i j).trans ((h1 g hg c).trans
    (map_zero _).symm)), ?_⟩
  have := fun i : Fin n => near_one (l := l) hc ch x (ψ := MonoidHom.toHomUnits
    { toFun := fun g : x.D => (((X * R g * X⁻¹).val i i : Ol l) : Ql l)
      map_one' := by simp [r.1.one]
      map_mul' := fun a b => by
        rw [← MulMemClass.coe_mul, ← tri_mul_diag (h1 a a.2) (h1 b b.2), ← Units.val_mul, Subgroup.coe_mul,
          r.1 _ a.2 _ b.2]
        congr 3; group }) (A.continuous_of_continuous_units_val ?_) i fN fun g hg => h2 g hg i
  · filter_upwards [eventually_all.2 this] with α h w hw i
    simp only [Pi.zero_apply, zero_add]
    exact (congrArg Subtype.val (v w ((weil.le x).2 w.2) i i)).trans (h i w hw)
  · let X' := GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) X
    refine (((continuous_const (y := X'.val)).matrix_mul r.2.domRestrict).matrix_mul
      (continuous_const (y := X'⁻¹.val)) |>.matrix_elem i i).congr fun g => ?_
    show (X' * gen R g * X'⁻¹).val i i = _
    simp only [X', gen, ← map_inv, ← map_mul]; rfl
theorem par_of_tr {x : Pt} (ι : Ql l ≃+* ℂ) {r : Rep n (Ql l)} (nl : (l : Zb) ∉ x.P) (hr : IsRepQ x.D r)
    (u : Unram x.k x.P r) {φ : Par x} (uφ : SymmetricPowerDeduction.Loc.Unr φ) (e : ∀ w ∈ x.W, ι (r w).val.trace = chP x φ w) :
    wdPar x ι (fun g => (r g).val) = φ := by
  have a := (GaloisRepresentationBasics.wd_spec nl hr).awd
  have N0 := Wf.N0_of a one_ne_zero fun σ hσ => by simp [u σ hσ]
  obtain ⟨m, V, rfl⟩ : ∃ m, ∃ V : WeilDeligneRep₂ x.k x.P ℂ m, V.par = φ := ⟨_, (P.parFacts.surj x φ).imp fun _ h => h.2⟩
  rw [wdPar, P.par_N0 _ ((Wf.mapN1 _ _).2 N0), P.par_N0 V (GaloisRepresentationBasics.of_unr V uφ).1]
  rw [P.parFacts.chP] at e
  congr 1
  funext g
  by_cases hg : g ∈ x.W
  · rw [← e g hg, GaloisRepresentationBasics.eq_N0 a N0 ⟨g, hg⟩]
    simp [ch, subgroupExtendByZero₃, hg, WeilDeligneRep₂.map, trace]
  · simp [ch, subgroupExtendByZero₃, hg]
theorem ex_sup {I : Type} [Finite I] {E : I → Cf l} (h : ∀ i, FiniteDimensional ℚ_[l] (E i)) :
    ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ i, E i ≤ E' := ⟨⨆ i, E i, inferInstance, le_iSup E⟩
theorem rd {E : Cf l} (ρ : Rep n (OE E)) (g) :
    GeneralLinearGroup.map (kE E).subtype (push (residueMapToResidueField E) ρ g) = red (push (oE E) ρ) g := rfl
theorem exists_ordinary_adequate_model (hc : CFT) (ch : Chebotarev) {k : Fld} [NumberField k] [cm : IsCMField k] {R R' : Rep n (Ol l)}
    (r : IsRep (Gal k) R) (r' : IsRep (Gal k) R') {H : Subgroup G} (le : H ≤ Gal k) (ad : Adequate (red R '' H))
    (ord : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsOrdinaryWeightZero k P R) :
    ∃ (E : Cf l) (ρ ρ' : Rep n (OE E)), FiniteDimensional ℚ_[l] E ∧ (∀ j : k →+* Ql l, ∀ a, j a ∈ E) ∧
      (∀ g ∈ Gal k, push (oE E) ρ g = R g) ∧ (∀ g ∈ Gal k, push (oE E) ρ' g = R' g) ∧
      (∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∈ v.asIdeal → IsOrdinaryAtPlace E (ptV k v) ρ) ∧
      IsAdequateSubgroup (push (residueMapToResidueField E) ρ '' H) := by
  choose X N fN t1 t2 using fun v : WeilDeligneTheory.R.PlacesOverPrime₅ k l => ord _ (ptV k v).max (natCast_mem_point_iff.2 (WeilDeligneTheory.R.mem_Sl.1 v.2))
  choose a ha using IsLocalRing.residue_surjective (R := Ol l)
  obtain ⟨A, fA, hA⟩ : ∃ A : Set (kl l), A.Finite ∧ ∀ g ∈ Gal k, ∀ α, (red R g).val.charpoly.IsRoot α → α ∈ A :=
    ⟨_, (TensorProductLifting.fin_img inferInstance r).biUnion fun σ _ => Polynomial.rootSet_finite σ.val.charpoly (kl l),
      fun g hg α hα => Set.mem_biUnion ⟨g, hg, rfl⟩ (by
        rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
        exact ⟨(charpoly_monic _).ne_zero, hα⟩)⟩
  have := fA.to_subtype
  obtain ⟨E1, f1, h1⟩ := def_fld (isRep_genericFibre r)
  obtain ⟨E2, f2, h2⟩ := def_fld (isRep_genericFibre r')
  obtain ⟨E3, f3, h3⟩ := large (l := l) k
  obtain ⟨E4, f4, h4⟩ := LarsenPink.fin_fld fun c : WeilDeligneTheory.R.PlacesOverPrime₅ k l × Fin n × Fin n => ((X c.1).val c.2.1 c.2.2 : Ql l)
  obtain ⟨E5, f5, h5⟩ := LarsenPink.fin_fld fun c : WeilDeligneTheory.R.PlacesOverPrime₅ k l × Fin n × Fin n => ((X c.1)⁻¹.val c.2.1 c.2.2 : Ql l)
  obtain ⟨E6, f6, h6⟩ := LarsenPink.fin_fld fun c : A => (a c : Ql l)
  obtain ⟨E, fE, l0, l1, l2, l3, l4, l5⟩ : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ E1 ≤ E ∧ E2 ≤ E ∧ E3 ≤ E ∧
      E4 ≤ E ∧ E5 ≤ E ∧ E6 ≤ E := by
    obtain ⟨E, fE, L⟩ := ex_sup (E := ![E1, E2, E3, E4, E5, E6]) fun i => by fin_cases i <;> assumption
    exact ⟨E, fE, L 0, L 1, L 2, L 3, L 4, L 5⟩
  obtain ⟨ρ, hρ⟩ := corestrict (coefficientRingEmbedding_injective E) r.1 fun g hg i j => mem_range_oE_of_coe_mem (l0 (h1 g hg i j))
  obtain ⟨ρ', hρ'⟩ := corestrict (coefficientRingEmbedding_injective E) r'.1 fun g hg i j => mem_range_oE_of_coe_mem (l1 (h2 g hg i j))
  have rρ : ∀ g ∈ Gal k, red (push (oE E) ρ) g = red R g := fun g hg => by simp only [red, hρ g hg]
  refine ⟨E, ρ, ρ', fE, fun j b => l2 (h3 j b), hρ, hρ', fun v hv => ?_, isAdequateSubgroup_of_adequate_map ?_ ?_⟩
  · have : IsCMField (ptV k v).k := cm
    let w : WeilDeligneTheory.R.PlacesOverPrime₅ k l := ⟨v, WeilDeligneTheory.R.mem_Sl.2 hv⟩
    have le : (ptV k v).D ≤ Gal k := inf_le_right
    exact isOrdinaryAt_of_triangularizing_basis hc ch (ptV k v) (R := R) (X := X w) (N := N w) (r.mono le) (fun g hg => hρ g (le hg)) (fN w)
      (t1 w) (t2 w) (fun i j => l3 (h4 (w, i, j))) fun i j => l4 (h5 (w, i, j))
  · rw [Set.image_image, Set.image_congr fun g hg => (rd ρ g).trans (rρ g (le hg))]; exact ad
  · rintro _ ⟨g, hg, rfl⟩ α hα
    have := hA g (le hg) α (by rw [← rρ g (le hg)]; exact hα)
    exact Subfield.subset_closure ⟨⟨a α, l5 (h6 ⟨α, this⟩), (a α).2⟩, ha α⟩
theorem same_red {H : Subgroup G} {R R' : Rep n (Ol l)} (r' : IsRep H R') (i : Iso H (red R) (red R')) :
    ∃ R'', IsRep H R'' ∧ Iso H (gen R') (gen R'') ∧ ∀ g ∈ H, red R'' g = red R g := by
  obtain ⟨Y, hY⟩ := i
  obtain ⟨Z, rfl⟩ := lift_res Y
  have g'' : ∀ g, gen (LocalLiftingRing.cj Z⁻¹ R') g = (GeneralLinearGroup.map (algebraMap _ _) Z)⁻¹ * gen R' g *
      (GeneralLinearGroup.map (algebraMap _ _) Z)⁻¹⁻¹ := fun g => by simp [LocalLiftingRing.cj, gen]
  refine ⟨LocalLiftingRing.cj Z⁻¹ R', ⟨fun a ha b hb => by simp [LocalLiftingRing.cj, r'.1 a ha b hb, mul_assoc], by
    simp only [g'', Units.val_mul]; exact (continuousOn_const.mul r'.2).mul continuousOn_const⟩,
    ⟨_, fun g _ => g'' g⟩, fun g hg => ?_⟩
  have := hY g hg
  simp only [red] at this
  simp [LocalLiftingRing.cj, red, this, mul_assoc]
theorem concl (K : GaloisRepresentationFacts) {π : FC n} {ι : Ql l ≃+* ℂ} {R : Rep n (Ql l)} (r : IsRepQ (Gal π.k) R) (u : UnrAE π.k R)
    (tr : ∀ P hP, (l : Zb) ∉ P → ∀ w ∈ WW π.k P, ι (R w).val.trace = chP (π.pt P hP) (π.normalizedTwistParameter P hP) w) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → wdPar (π.pt P hP) ι (fun g => (R g).val) = π.normalizedTwistParameter P hP := by
  obtain ⟨B, hB⟩ := ((K.satGal.1 n π).and u).and (ae_off l Fact.out)
  refine ⟨B, fun P hP o => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3⟩ := hB P hP o
  exact par_of_tr ι b3 (r.mono inf_le_right) b2 (b1 hP).2.1 (tr P hP b3)
theorem thorneOrdinaryAutomorphyLifting_of_adequate (hc : CFT) (ch : Chebotarev) (K : GaloisRepresentationFacts) (T : ThorneOrdinaryAutomorphyLiftingAdequate) : ThorneOrdinaryAutomorphyLifting := by
  intro n F E₀ l _ ι R R' π hn l2 hF hE r pol u ord irr ad z hk rc io r' i' i
  obtain ⟨fd, nf, cm, -, -, -, cj, -⟩ := K.cmf F E₀ hF hE
  obtain ⟨R'', r'', i'', e''⟩ := same_red r' i
  obtain ⟨E, ρ, ρ', fE, lg, hρ, hρ', od, aq⟩ := exists_ordinary_adequate_model hc ch r r'' inf_le_left ad ord
  have gρ : ∀ g ∈ Gal (F ⊔ E₀), gen (push (oE E) ρ) g = gen R g := fun g hg => by simp only [gen, hρ g hg]
  have rρ : ∀ g ∈ Gal (F ⊔ E₀), red (push (oE E) ρ) g = red R g := fun g hg => by simp only [red, hρ g hg]
  obtain ⟨ι', π', hk', ra, tr⟩ := T n F E₀ l E ρ ρ' ι π hn l2 hF hE fE lg (TensorProductLifting.IsRep.congr r hρ)
    (fun s s1 s2 => (pol s s1 s2).imp fun _ h g hg => by rw [gρ g hg, gρ _ (cj s s1 g hg)]; exact h g hg)
    (u.imp fun _ h P hP o g hg => (gρ g hg.2).trans (h P hP o g hg)) od
    (fun V hV => irr V fun g hg => by rw [← rρ g hg]; exact hV g hg) aq z (TensorProductLifting.IsRep.congr r'' hρ') hk rc
    (((PadicHodge.iso_of_eq fun g hg => by simp only [gen, hρ' g hg]).trans i''.symm).trans i')
    (fun g hg => map_inj (kE E).subtype.injective (by
      rw [rd, rd, rρ g hg, ← e'' g hg]; simp only [red, hρ' g hg])) io
  refine ⟨ι', π', ?_⟩
  rw [← hk'] at r u gρ tr
  obtain ⟨B, hB⟩ := concl K (isRep_genericFibre r) u fun P hP nl w hw => by
    rw [← gρ w ((weil.le (π'.pt P hP)).2 hw).2]; exact tr P hP nl w hw
  exact ⟨B, hk', ra, hB⟩
end AutomorphicRepresentationsGL.LB
