import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.HeckeCrystallineEulerFactor
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.WittCoordinates
namespace ArtinSoluble.L.PatchedFamilies.EulerAxis
open Filter Topology Z Multivectors Crys.CrystallineJets.CrystallineEulerFactor
open C.Zeta (pl)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]} {v : QPlace} {j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p}

set_option maxHeartbeats 1000000 in
theorem euler_tw {π : Form} (av : π.IsPadicAvatar ι χ) (hj : PadicHodge.Ind j v.ideal) (eq : PadicHodge.localGaloisComap j π.K v.ideal = K.fixingSubgroup) {w : Emb p K → ℤ}
    {f ε : Kˣ → PadicAlgCl p} (hf : ∀ u, χ (PadicHodge.res j (art K u)) = algebraMap _ _ (f u * ε u)) {m : ℕ} (m0 : 0 < m) (pw : ∀ u, ε u ^ m = 1) (cr : ∀ u : Kˣ, ‖u.1‖ = 1 → f u = ∏ σ : Emb p K, σ u ^ w σ) :
    π.euler (π.pl v) ≠ 1 → (∀ u : Kˣ, ‖u.1‖ = 1 → ε u = 1) ∧ ∃ z, π.euler (π.pl v) = 1 - .C z * .X ∧ ι z = algebraMap _ _ (f (Par.ϖ K) * ε (Par.ϖ K) / ∏ σ : Emb p K, σ (Par.ϖ K) ^ w σ) := by
  intro n1
  obtain ⟨η, k, h, av⟩ := av.exists_hecke
  have un : η.Unr (pl π.K v) := by_contra fun n => n1 (h.euler_ram n)
  obtain ⟨E, n, le, e⟩ := loc_p h.alg av hj eq
  simp only [hf] at e
  have one (b) : ‖E b‖ = 1 ↔ ‖b‖ = 1 := by simpa only [le_antisymm_iff, map_one, norm_one] using (le b 1).and (le 1 b)
  have lt (b) : ‖E b‖ < 1 ↔ ‖b‖ < 1 := by simpa only [not_le, map_one, norm_one] using (le 1 b).not
  have ne (u : Kˣ) : algebraMap _ ℂ_[p] (∏ σ : Emb p K, σ u ^ n σ) ≠ 0 :=
    (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ((map_ne_zero σ).2 u.ne_zero))
  have ex (u : Kˣ) : ∃ b, E (Units.val b) = u := ⟨u.map E.symm.toMonoidHom, E.apply_symm_apply _⟩
  obtain ⟨N, N0, o⟩ : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (pl π.K v), η.loc (pl π.K v) u ^ N = 1 :=
    (C.Zeta.TateFactors.exists_order (x := WeilDeligneTheory.ptV π.K (pl π.K v)) (η.loc_cont _)).elim fun N h => ⟨N, h⟩
  obtain rfl : w = n := funext fun σ => by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (indep (n := fun σ => (w σ - n σ) * (N * m : ℕ)) (fun u hu => (algebraMap _ ℂ_[p]).injective ?_) σ)).resolve_right (by positivity))
    obtain ⟨b, hb⟩ := ex u
    have b1 := (one b).1 (hb ▸ hu)
    simp only [zpow_mul, zpow_natCast, Finset.prod_pow, fun σ : Emb p K => zpow_sub₀ ((map_ne_zero σ).2 u.ne_zero), Finset.prod_div_distrib]
    rw [← cr u hu, div_pow, show f u ^ (N * m) = (f u * ε u) ^ (N * m) by simp [pow_mul', mul_pow, pw], ← div_pow, pow_mul, map_pow, map_pow, map_div₀, e b u hb, mul_div_cancel_right₀ _ (ne u), ← map_pow, ← Units.val_pow_eq_pow_val,
      o b (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 b1.le) (Valued.toNormedField.one_le_norm_iff.1 b1.ge)))]
    simp
  obtain ⟨b, hb⟩ := ex (Par.ϖ K)
  refine ⟨fun u hu => ?_, η.loc (pl π.K v) b, h.euler_unr (w := pl π.K v) un ?_, by rw [map_div₀, e b _ hb, mul_div_cancel_right₀ _ (ne _)]⟩
  · obtain ⟨b, hb⟩ := ex u
    have := e b u hb
    rwa [cr u hu, un b ((one b).1 (hb ▸ hu)), Units.val_one, map_one, one_mul, map_mul, mul_eq_left₀ (ne _), map_eq_one_iff _ (RingHom.injective _)] at this
  obtain ⟨U, hb⟩ : ∃ U : ArtinSoluble.C.Rec.Unif p K, E b = U.π := ⟨_, hb⟩
  have u : Valued.v (SymplecticTransfer.unif (pl π.K v)).1 = WithZero.exp (-1 : ℤ) := WeilDeligneTheory.F.completion_ord_eq_iff.1 (LocalCoefficients.Loc.od_uniformizer (WeilDeligneTheory.ptV π.K (pl π.K v)))
  refine Eq.trans (b := ‖(SymplecticTransfer.unif (pl π.K v)).1‖) (le_antisymm (a := ‖b.1‖) ?_ ((le _ _).1 (hb ▸ U.max _ ((lt _).2 ?_)))) ?_
  · have := Valued.toNormedField.norm_lt_one_iff.1 ((lt b).1 (hb ▸ U.lt))
    exact Valued.toNormedField.norm_le_iff.2 (le_of_le_of_eq ((WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero (a := (-1 : ℤ)))).1 (this.trans_eq (by decide))) u.symm)
  · exact Valued.toNormedField.norm_lt_one_iff.2 (u.trans_lt (by decide))
  · exact (SymplecticTransfer.norm_unif _).trans (congrArg (fun n : ℕ => (n : ℝ)⁻¹) (PartialLFunctionIdentity.q_eq π _).symm)


set_option maxHeartbeats 1000000 in
theorem loc_all {F : CharactersWithLocalConditions.Fld} [NumberField F] {η : AutomorphicRepresentationsGL.Hecke F} {a} (al : LocalCoefficients.Alg η a) (av : IsPadicAvatar₂ ι η χ) (hj : PadicHodge.Ind j v.ideal) (eq : PadicHodge.localGaloisComap j F v.ideal = K.fixingSubgroup)
    {i} (c : PadicHeckeCharacter.Compat ι i) : ∃ (N : ℕ) (Rel : GQ → Kˣ → Prop), 0 < N ∧ (∀ u, Rel (PadicHodge.res j (art K u)) u) ∧ (∀ y ∈ v.I, y ∈ F.fixingSubgroup → ∃ u, Rel y u ∧ ‖u.1‖ = 1) ∧
    ∀ y u, Rel y u → ∃ (z : ℂ) (x : (PadicAlgCl p ≃+* ℂ) → PadicAlgCl p), (‖u.1‖ = 1 → z ^ N = 1) ∧ χ y = x i ∧ ∀ i, ‖x i‖ = 1 ∧
      x i = i.symm z * ∏ σ : Emb p K, σ u ^ (-a (i.toRingHom.comp (((Construct.extend σ : AutomorphyLiftingStatement.Ql p →+* AutomorphyLiftingStatement.Ql p).comp j).comp (algebraMap F _)))) := by
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := PadicHeckeCharacter.pt F v) hj
  let X : ClassFieldTheory₃.Model K j := ⟨_, e, he, eq⟩
  let E : AdelicSymplecticBasics.Fv F (pl F v) ≃+* K := X.E
  have le := norm_le E X.continuous_E X.continuous_E_symm
  have one (b) : ‖E b‖ = 1 ↔ ‖b‖ = 1 := by simpa only [le_antisymm_iff, map_one, norm_one] using (le b 1).and (le 1 b)
  obtain ⟨N, N0, o⟩ : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (pl F v), η.loc (pl F v) u ^ N = 1 := C.Zeta.TateFactors.exists_order (x := WeilDeligneTheory.ptV F (pl F v)) (η.loc_cont _)
  let R (σ : Emb p K) := ((Construct.extend σ : AutomorphyLiftingStatement.Ql p →+* AutomorphyLiftingStatement.Ql p).comp j).comp (algebraMap F _)
  refine ⟨N, fun g u => ∃ y : (PadicHeckeCharacter.pt F v).W, y.1 = g ∧ E (PadicHeckeCharacter.recip F v y).1 = u, N0, fun u => ?_, fun g I m => ?_, ?_⟩
  · obtain ⟨y, h1, h2⟩ := X.rel_artinMap u
    exact ⟨y, h1, congrArg Units.val h2⟩
  · obtain ⟨y, rfl⟩ : ∃ y : (PadicHeckeCharacter.pt F v).W, y.1 = g := ⟨⟨g, (WeilDeligneTheory.weil.le (PadicHeckeCharacter.pt F v)).1 ⟨I, m⟩⟩, rfl⟩
    obtain ⟨u, hu⟩ := (PadicHeckeCharacter.recip F v y).isUnit.map E
    refine ⟨u, ⟨y, rfl, hu.symm⟩, ?_⟩
    rw [hu, one, PadicHeckeCharacter.norm_recip, show WeilDeligneTheory.deg F v.ideal y = 0 from (WeilDeligneTheory.weil.ker _ _ y.2).1.2 ⟨I, m⟩, zpow_zero]
  rintro _ u ⟨y, rfl, h⟩
  choose ν r using fun i : PadicAlgCl p ≃+* ℂ => LocalCoefficients.rChar η a al i
  have m := PadicHeckeCharacter.mem_grp (K := F) (v := v) y
  have key (i) : ((ν i y).1 : PadicAlgCl p) = i.symm (η.loc (pl F v) (PadicHeckeCharacter.recip F v y)) *
      ∏ τ, (WeilDeligneTheory.R.lAt (i.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) (PadicHeckeCharacter.recip F v y))).1 ^ (-a τ) := (r i).loc v.ideal v.isMaximal y
  generalize PadicHeckeCharacter.recip F v y = b at h key
  refine ⟨η.loc (pl F v) b, fun i => (ν i y).1, fun hu => ?_, av.eqOn (.of_rc c al (r i).rc) _ m, fun i => ⟨PadicHeckeCharacter.char_norm PadicHeckeCharacter.open_grp (PadicHeckeCharacter.char_of_rc (r i).rc) m, (key i).trans ?_⟩⟩
  · have b1 := (one b).1 (h ▸ hu)
    rw [← Units.val_pow_eq_pow_val, o b (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 b1.le) (Valued.toNormedField.one_le_norm_iff.1 b1.ge))), Units.val_one]
  rw [← h]
  refine congrArg (HMul.hMul _) (Eq.trans ?_ (Construct.prod_lAt (v := pl F v) X.E X.continuous_E X.continuous_E_symm R
    (fun σ a => (Construct.extend_apply σ _).symm.trans (congrArg (Construct.extend σ) (he.2.2 a))) b fun τ => -a (i.toRingHom.comp τ)))
  rw [show AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) b = WeilDeligneTheory.R.atF (pl F v) b from LocalCoefficients.Gal.ideleEmbedding_eq _ b]
  exact Fintype.prod_equiv ⟨i.symm.toRingHom.comp, i.toRingHom.comp, fun _ => by ext; simp, fun _ => by ext; simp⟩ _ _
    fun τ => congrArg (fun x => _ ^ (-a x)) (RingHom.ext fun x => (i.apply_symm_apply _).symm)

theorem at_p {F : CharactersWithLocalConditions.Fld} [NumberField F] {B : Z.Base p} {ν k g S} (w : PadicHeckeCharacter.HasSenWeights B ν k) (h : IsChar F.fixingSubgroup S ν)
    (eq : PadicHodge.localGaloisComap (B.emb g) F (B.inducedPlace g).ideal = K.fixingSubgroup) :
    ((∀ s, k (B.loc 1 s * g) = 0) → ∀ y ∈ (B.inducedPlace g).I, y ∈ F.fixingSubgroup → IsOfFinOrder (ν y)) ∧
    ((∀ u : Kˣ, ‖u.1‖ = 1 → ν (B.loc g (art K u)) = 1) → (∀ σ : Emb p K, k (B.loc 1 (Construct.extend σ) * g) = 0) ∧
      ∀ (γ : GQ) (Γ : PadicAlgCl p ≃+* PadicAlgCl p), (∀ x, Γ (B.emb 1 x) = B.emb γ x) →
        ∀ u, ‖Γ.symm (ν (B.loc g (art K u)))‖ * ‖u.1‖ ^ ∑ σ : Emb p K, k (γ * (B.loc 1 (Construct.extend σ) * g)) = 1) := by
  obtain ⟨η, a, al, ek, av⟩ := w.exists_hecke (K := F) h
  obtain ⟨i, c⟩ := PadicHeckeCharacter.exists_compatible_embedding B.ι
  obtain ⟨N, Rel, N0, ra, ri, H⟩ := loc_all al av (B.ind_inducedPlace g) eq c
  have wt (γ : GQ) (Γ : PadicAlgCl p ≃+* PadicAlgCl p) (e : ∀ x, Γ (B.emb 1 x) = B.emb γ x) (s : PadicAbsoluteGaloisGroup₂ p) :
      -(-a) ((Γ.trans i).toRingHom.comp (((s : AutomorphyLiftingStatement.Ql p →+* AutomorphyLiftingStatement.Ql p).comp (B.emb g)).comp (algebraMap F _))) = k (γ * (B.loc 1 s * g)) := by
    rw [ek]
    refine (neg_neg _).trans (congrArg a (RingHom.ext fun x => ?_))
    refine (congrArg (i <| Γ ·) (B.emb_loc 1 s (g x)).symm).trans ((congrArg i (e _)).trans (i.eq_symm_apply.1 (UniformSpace.Completion.coe_injective _ ?_)))
    exact (B.coe_emb _ _).trans (c _ (mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).algHom (Qb.toC : Qb →+* ℂ).toRatAlgHom))).symm
  have key {y u} (r : Rel y u) : ∃ z : PadicAlgCl p, (‖u.1‖ = 1 → z ^ N = 1) ∧ ν y = z * ∏ σ : Emb p K, σ u ^ k (B.loc 1 (Construct.extend σ) * g) ∧
      ∀ (γ : GQ) (Γ : PadicAlgCl p ≃+* PadicAlgCl p), (∀ x, Γ (B.emb 1 x) = B.emb γ x) → ‖Γ.symm z * ∏ σ : Emb p K, σ u ^ k (γ * (B.loc 1 (Construct.extend σ) * g))‖ = 1 := by
    obtain ⟨z, x, o, e, n⟩ := H y u r
    refine ⟨i.symm z, fun h => by rw [← map_pow, o h, map_one], (UniformSpace.Completion.coe_injective _ e).trans
      ((n i).2.trans (congrArg _ (Finset.prod_congr rfl fun σ _ => congrArg _ ((wt 1 (.refl _) (fun _ => rfl) _).trans (by rw [one_mul]))))), fun γ Γ e => ?_⟩
    simp only [← wt γ Γ e]; exact (congrArg norm (n (Γ.trans i)).2).symm.trans (n _).1
  rw [← B.loc_eq_res] at ra
  clear H wt av al eq
  refine ⟨fun z y I m => ?_, fun un => ?_⟩
  · obtain ⟨u, r, n⟩ := ri y I m
    obtain ⟨x, o, e, -⟩ := key r
    simpa only [e, z, zpow_zero, Finset.prod_const_one, mul_one] using isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0, o n⟩
  have z := indep (n := fun σ : Emb p K => k (B.loc 1 (Construct.extend σ) * g) * N) fun u n => by
    obtain ⟨x, o, e, -⟩ := key (ra u)
    simpa only [e, mul_pow, o n, one_mul, one_pow, zpow_mul, zpow_natCast, Finset.prod_pow] using congrArg (· ^ N) (un u n)
  replace z (σ) := (mul_eq_zero.1 (z σ)).resolve_right (by omega)
  refine ⟨z, fun γ Γ hΓ u => ?_⟩
  obtain ⟨x, -, e, n⟩ := key (ra u)
  rw [← n γ Γ hΓ]
  simp only [e, z, zpow_zero, Finset.prod_const_one, mul_one, norm_mul, norm_prod, norm_zpow,
    show ∀ σ : Emb p K, ‖σ u‖ = ‖u.1‖ from fun σ => by rw [← Construct.extend_apply]; exact (spectralNorm_eq_of_equiv _ _).symm]
  refine congrArg _ ?_
  induction (Finset.univ : Finset (Emb p K)) using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (norm_ne_zero_iff.2 u.ne_zero), ih]

theorem exists_form {x : PadicAlgCl p} (ne : x ≠ 0) {S : Set (PadicAlgCl p)} (c : IsCompact S) : ∃ l : PadicAlgCl p →+ ℚ_[p], Continuous l ∧ l x ≠ 0 ∧ ∀ y ∈ S, ‖l y‖ ≤ 1 := by
  obtain ⟨s, cs, d⟩ := TopologicalSpace.exists_countable_dense (PadicAlgCl p)
  obtain ⟨W, l, _, cl, sub, n⟩ := BoundedVanishing.hahn ℚ_[p] cs ne
  obtain ⟨l, n⟩ : ∃ l : PadicAlgCl p →L[ℚ_[p]] ℚ_[p], l x ≠ 0 := ⟨l.comp ((ContinuousLinearMap.id _ _).codRestrict W fun y => closure_minimal sub cl (d y)), n⟩
  obtain ⟨r, r0, hr⟩ := (c.image l.continuous).isBounded.exists_pos_norm_le
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] r
  exact ⟨(a⁻¹ • l).toAddMonoidHom, (a⁻¹ • l).continuous, mul_ne_zero (inv_ne_zero (norm_pos_iff.1 (r0.trans ha))) n,
    fun y m => (norm_mul a⁻¹ (l y)).trans_le (by rw [norm_inv]; exact inv_mul_le_one_of_le₀ ((hr _ ⟨y, m, rfl⟩).trans ha.le) (norm_nonneg _))⟩

end ArtinSoluble.L.PatchedFamilies.EulerAxis
