import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.Satake
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.UnramifiedCharacters
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets.CrystallineEulerFactor
open Filter Topology Z Multivectors
open C.Zeta (pl)
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]} {v : QPlace}
  {j : CharactersWithLocalConditions.Qb →+* AutomorphyLiftingStatement.Ql p}

theorem indep {n : Emb p K → ℤ} (h : ∀ u : Kˣ, ‖u.1‖ = 1 → ∏ σ : Emb p K, σ u ^ n σ = 1) (σ) : n σ = 0 := by
  have z := wt_of_unramified (δ := Loc.algHom n) (fun u hu => by
    rw [Units.ext_iff, Loc.algHom_apply, Units.val_one, ← (algebraMap (PadicAlgCl p) ℂ_[p]).map_one, ← h u hu, map_prod]
    simp only [map_zpow₀]; rfl) σ
  rwa [(Loc.isAlg_algHom n).1 σ, (Loc.isAlg_algHom n).2, Int.cast_eq_zero] at z

theorem norm_lt {A B : Type} [NormedField A] [NormedField B] (E : A ≃+* B) (c : Continuous E) {a b} (h : ‖a‖ < ‖b‖) : ‖E a‖ < ‖E b‖ := by
  have b0 := (norm_nonneg _).trans_lt h
  rw [← div_lt_one (by simpa using b0), ← norm_div, ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at h ⊢
  simpa [Function.comp_def] using (c.tendsto 0).comp h

theorem norm_le {A B : Type} [NormedField A] [NormedField B] (E : A ≃+* B) (c : Continuous E) (c' : Continuous E.symm) (a b) : ‖E a‖ ≤ ‖E b‖ ↔ ‖a‖ ≤ ‖b‖ :=
  le_iff_le_iff_lt_iff_lt.2 ⟨fun h => by simpa using norm_lt E.symm c' h, norm_lt E c⟩

set_option maxHeartbeats 1000000 in
attribute [local irreducible] PadicHodge.res WeilDeligneTheory.weilReciprocityMap WeilDeligneTheory.R.lAt in
theorem loc_p {F : CharactersWithLocalConditions.Fld} [NumberField F] {η : AutomorphicRepresentationsGL.Hecke F} {a} (al : LocalCoefficients.Alg η a) (av : IsPadicAvatar₂ ι η χ) (hj : PadicHodge.Ind j v.ideal)
    (eq : PadicHodge.localGaloisComap j F v.ideal = K.fixingSubgroup) : ∃ (E : AdelicSymplecticBasics.Fv F (pl F v) ≃+* K) (n : Emb p K → ℤ), (∀ a b, ‖E a‖ ≤ ‖E b‖ ↔ ‖a‖ ≤ ‖b‖) ∧
    ∀ b (u : Kˣ), E (Units.val b) = u → χ (PadicHodge.res j (art K u)) = ι (η.loc (pl F v) b) * algebraMap _ ℂ_[p] (∏ σ : Emb p K, σ u ^ n σ) := by
  obtain ⟨e, he⟩ := ClassFieldsTheory.LT.exists_emb (y := PadicHeckeCharacter.pt F v) hj
  let X : ClassFieldTheory₃.Model K j := ⟨_, e, he, eq⟩
  obtain ⟨i, c⟩ := PadicHeckeCharacter.exists_compatible_embedding ι
  obtain ⟨ν, r, hν⟩ := av.exists_rChar c al
  let R (σ : Emb p K) := ((Construct.extend σ : AutomorphyLiftingStatement.Ql p →+* AutomorphyLiftingStatement.Ql p).comp j).comp (algebraMap F _)
  refine ⟨X.E, fun σ => -a (i.toRingHom.comp (R σ)), norm_le (A := AdelicSymplecticBasics.Fv F (pl F v)) X.E X.continuous_E X.continuous_E_symm, fun b u h => ?_⟩
  obtain ⟨y, h1, h2⟩ := X.rel_artinMap u
  have hb : PadicHeckeCharacter.recip F v y = b := Units.ext (X.E.injective ((congrArg Units.val h2).trans h.symm))
  have key : ((ν y).1 : PadicAlgCl p) = i.symm (η.loc (pl F v) (PadicHeckeCharacter.recip F v y)) *
      ∏ τ, (WeilDeligneTheory.R.lAt (i.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) (PadicHeckeCharacter.recip F v y))).1 ^ (-a τ) := r.loc v.ideal v.isMaximal y
  rw [← h1, ← hν y.1 (PadicHeckeCharacter.mem_grp (K := F) (v := v) y), ← c _ (PadicHeckeCharacter.algebraic al _ _), key, hb, UniformSpace.Completion.coe_mul, ← h]
  refine congrArg (HMul.hMul _) <| congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (Eq.trans ?_ (Construct.prod_lAt (v := pl F v) X.E X.continuous_E X.continuous_E_symm R
    (fun σ a => (Construct.extend_apply σ _).symm.trans (congrArg (Construct.extend σ) (he.2.2 a))) b fun τ => -a (i.toRingHom.comp τ)))
  rw [show AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl F v) b = WeilDeligneTheory.R.atF (pl F v) b from LocalCoefficients.Gal.ideleEmbedding_eq _ b]
  exact Fintype.prod_equiv ⟨i.symm.toRingHom.comp, i.toRingHom.comp, fun _ => by ext; simp, fun _ => by ext; simp⟩ _ _
    fun τ => congrArg (fun x => _ ^ (-a x)) (RingHom.ext fun x => (i.apply_symm_apply _).symm)

set_option maxHeartbeats 1000000 in
theorem euler_p {π : Form} (av : π.IsPadicAvatar ι χ) (hj : PadicHodge.Ind j v.ideal) (eq : PadicHodge.localGaloisComap j π.K v.ideal = K.fixingSubgroup) {w : Emb p K → ℤ}
    {f : Kˣ → PadicAlgCl p} (hf : ∀ u, χ (PadicHodge.res j (art K u)) = algebraMap _ _ (f u)) (cr : ∀ u : Kˣ, ‖u.1‖ = 1 → f u = ∏ σ : Emb p K, σ u ^ w σ) :
    ∃ z, π.euler (π.pl v) = 1 - .C z * .X ∧ ι z = algebraMap _ _ (f (Par.ϖ K) / ∏ σ : Emb p K, σ (Par.ϖ K) ^ w σ) := by
  obtain ⟨η, k, h, av⟩ := av.exists_hecke
  obtain ⟨E, n, le, e⟩ := loc_p h.alg av hj eq
  simp only [hf] at e
  have one (b) : ‖E b‖ = 1 ↔ ‖b‖ = 1 := by simpa only [le_antisymm_iff, map_one, norm_one] using (le b 1).and (le 1 b)
  have lt (b) : ‖E b‖ < 1 ↔ ‖b‖ < 1 := by simpa only [not_le, map_one, norm_one] using (le 1 b).not
  have ne (u : Kˣ) : algebraMap _ ℂ_[p] (∏ σ : Emb p K, σ u ^ n σ) ≠ 0 :=
    (map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ ((map_ne_zero σ).2 u.ne_zero))
  have ex (u : Kˣ) : ∃ b, E (Units.val b) = u := ⟨u.map E.symm.toMonoidHom, E.apply_symm_apply _⟩
  obtain ⟨N, N0, o⟩ : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (pl π.K v), η.loc (pl π.K v) u ^ N = 1 :=
    C.Zeta.TateFactors.exists_order (x := WeilDeligneTheory.ptV π.K (pl π.K v)) (η.loc_cont _)
  obtain rfl : w = n := funext fun σ => by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (indep (n := fun σ => (w σ - n σ) * N) (fun u hu => (algebraMap _ ℂ_[p]).injective ?_) σ)).resolve_right (by omega))
    obtain ⟨b, hb⟩ := ex u
    have b1 := (one b).1 (hb ▸ hu)
    simp only [zpow_mul, zpow_natCast, Finset.prod_pow, fun σ : Emb p K => zpow_sub₀ ((map_ne_zero σ).2 u.ne_zero), Finset.prod_div_distrib]
    rw [map_pow, map_div₀, ← cr u hu, e b u hb, mul_div_cancel_right₀ _ (ne u), ← map_pow, ← Units.val_pow_eq_pow_val,
      o b (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 (le_antisymm (Valued.toNormedField.norm_le_one_iff.1 b1.le) (Valued.toNormedField.one_le_norm_iff.1 b1.ge)))]
    simp
  obtain ⟨b, hb⟩ := ex (Par.ϖ K)
  refine ⟨η.loc (pl π.K v) b, h.euler_unr (w := pl π.K v) (fun b b1 => ?_) ?_, by rw [map_div₀, e b _ hb, mul_div_cancel_right₀ _ (ne _)]⟩
  · obtain ⟨u, hu⟩ := b.isUnit.map E
    have := e b u hu.symm
    rw [cr u (hu ▸ (one b).2 b1), right_eq_mul₀ (ne _), map_eq_one_iff _ ι.injective] at this
    exact Units.ext this
  obtain ⟨U, hb⟩ : ∃ U : ArtinSoluble.C.Rec.Unif p K, E b = U.π := ⟨_, hb⟩
  have u : Valued.v (SymplecticTransfer.unif (pl π.K v)).1 = WithZero.exp (-1 : ℤ) := WeilDeligneTheory.F.completion_ord_eq_iff.1 (LocalCoefficients.Loc.od_uniformizer (WeilDeligneTheory.ptV π.K (pl π.K v)))
  refine Eq.trans (b := ‖(SymplecticTransfer.unif (pl π.K v)).1‖) (le_antisymm (a := ‖b.1‖) ?_ ((le _ _).1 (hb ▸ U.max _ ((lt _).2 ?_)))) ?_
  · have := Valued.toNormedField.norm_lt_one_iff.1 ((lt b).1 (hb ▸ U.lt))
    exact Valued.toNormedField.norm_le_iff.2 (le_of_le_of_eq ((WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero (a := (-1 : ℤ)))).1 (this.trans_eq (by decide))) u.symm)
  · exact Valued.toNormedField.norm_lt_one_iff.2 (u.trans_lt (by decide))
  · exact (SymplecticTransfer.norm_unif _).trans (congrArg (fun n : ℕ => (n : ℝ)⁻¹) (PartialLFunctionIdentity.q_eq π _).symm)

end ArtinSoluble.L.Crys.CrystallineJets.CrystallineEulerFactor
