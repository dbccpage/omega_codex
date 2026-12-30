import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularHodgeTateWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistFrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.GoodModelTransport
open TotallyRealModularity.G TotallyRealModularity.ResidualTwistData
variable {l : ℕ} [Fact l.Prime]

theorem ind_ex (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∀ x : Zb, x ∈ P ↔ ‖j x‖ < 1 := by
  let P₀ : Ideal Zb :=
    { carrier := {x | ‖j x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (LocalLiftingRing.B.norm_int j c) (norm_nonneg _) hx }
  have m : ∀ x, x ∈ P₀ ↔ ‖j x‖ < 1 := fun _ => Iff.rfl
  have pr : P₀.IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, m]; simp, fun {a b} hab => by
    by_contra! c
    simp only [m, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  have hp : (l : Zb) ∈ P₀ := by rw [m]; simpa using LocalLiftingRing.B.norm_p (p := l)
  have mx : P₀.IsMaximal := by
    refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
    refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
    have : (l : ℤ) ∈ P₀.comap (algebraMap ℤ Zb) := by simpa using hp
    rw [c] at this
    exact (Fact.out : l.Prime).ne_zero (by simpa using this)
  exact ⟨P₀, mx, hp, m⟩

theorem hasWeight_of_potCrystalline_of_sum_eq {w : ℤ} {μ : HodgeTateWeightFamily l} {F : Fld} {ρ : DworkFamily.St.Rep l 2} (hp : AutomorphyLifting.LiftingStatements.IsPotentiallyCrystallineOfWeights F μ ρ) (hs : ∀ j, (μ j).sum = w) :
    IsRegularPureWeight w μ := fun j => by
  obtain ⟨P, hP, hl, hj⟩ := ind_ex j
  obtain ⟨-, -, nd, cd⟩ := (hp P hP hl).2 j hj
  obtain ⟨a, b, e⟩ := Multiset.card_eq_two.1 cd
  have hne : a ≠ b := by
    rw [e] at nd
    simpa using nd
  have s := hs j
  rw [e] at s
  have s' : a + b = w := by simpa using s
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, s', e⟩
  · exact ⟨b, a, h, by omega, e.trans (Multiset.pair_comm _ _)⟩

theorem tw0 (r : Rep 2 (Ol l)) : TensorProductLifting.tw r (th l 0) = r := by
  funext g
  show TensorProductLifting.dg _ g * r g = r g
  have : TensorProductLifting.dg (fun _ : Fin 2 => th l 0) g = 1 := by
    refine Units.ext ?_
    ext i j
    simp [TensorProductLifting.dg, th, Matrix.one_apply]
  rw [this, one_mul]

theorem potCrystallineRegularWeightRep_of_geometric {p : ℕ} [Fact p.Prime] {w : ℤ} {μ : HodgeTateWeightFamily p} {F : Fld} [NumberField F] {r : Rep 2 (Ol p)}
    (g : G.FontaineMazurStatements.IsGeometricOfWeights w μ F r) : PotCrystallineRegularWeightRep w μ F r := by
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep g.rep hX
  refine ⟨hr, ?_, g.odd, g.det, hasWeight_of_potCrystalline_of_sum_eq g.pcr g.sum, fun P hP hl => ?_⟩
  · obtain ⟨B, hB⟩ := g.unr
    exact ⟨B, fun P hP ho x hx => hB P hP ho x hx⟩
  · obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := g.pcr P hP hl
    exact ⟨⟨F', le, fd, ⟨fd, hP, hl, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
      ⟨⟨inferInstance, hP, hl, hr.mono inf_le_right⟩, fun j hj => ⟨(hd j hj).1, (hd j hj).2.1⟩⟩⟩

theorem auxiliaryCharacterExistence_of_SL2_le_image (hl : 5 ≤ l) {F : Fld} {r : Rep 2 (Ol l)} (hr : IsRep (Gal F) r) {Y : GL (Fin 2) (kl l)}
    (h1 : ∀ g ∈ Gal F, ∀ i j, (Y⁻¹ * red r g * Y).val i j ∈ (⊥ : Subfield (kl l)))
    (h2 : ∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
      ∃ g ∈ Gal F, Y⁻¹ * red r g * Y = s) : LargeResidualData entriesInPrimeField F (red r) ⊥ Y := by
  have := ResidualTwistData.auxiliaryCharacterExistence_twist_bot hl hr 0 (ResidualTwistData.rep_t hr _) h1 h2
  rwa [tw0] at this

theorem sq_zpow (q : ℕ) (w : ℤ) : ((√(q : ℝ) : ℝ) : ℂ) ^ w = (q : ℂ) ^ ((w : ℂ) / 2) := by
  have e : (q : ℂ) ^ ((1 : ℂ) / 2) = ((√(q : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    simp
  rw [← e, ← Complex.cpow_int_mul]
  congr 1
  ring

theorem mod_of {w : ℤ} {μ : HodgeTateWeightFamily l} {F : Fld} [NumberField F] {ι : Ql l ≃+* ℂ} {r : Rep 2 (Ol l)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)}
    (h : IsAttachedUnitaryOfWeight ι w μ r π) (u : RamanujanSelberg.Up) : G.FontaineMazurStatements.IsModularOfWeight w μ F ι (gen r) := by
  obtain ⟨hU, hA, -, B, hB⟩ := h
  obtain ⟨⟨m', hm, φ, hφ⟩, e, fs, fi⟩ := u F ⟨⟨2, π⟩, two_pos, hU⟩
  obtain rfl : m' = 2 := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨φ, hφ, fun j => ?_, B, fun P v hP ho hv => ?_⟩
  · have e := hA (ι.toRingHom.comp j)
    have e2 : ι.symm.toRingHom.comp (ι.toRingHom.comp j) = j := by ext x; simp
    rw [e2] at e
    have e3 : π.inf (ι.toRingHom.comp (j.comp (algebraMap F Qb))) =
        (μ j).map fun x : ℤ => (w : ℂ) / 2 - x := e
    rw [← e3]
    exact fi _
  · obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have q := DworkFamily.SatakeParameterLemmas.q_eq hv
    simp only [q]
    subst e
    refine ⟨_, fs' _ s, fun x hx => ?_⟩
    rw [hf x hx]
    simp only [AutomorphyLifting.E.hp, sq_zpow]

theorem residue_eq_zero_iff_norm_lt_one₅ (y : Ol l) : residue (Ol l) y = 0 ↔ ‖(y : Ql l)‖ < 1 := by
  refine ⟨fun h => ?_, fun h => res_zero h⟩
  by_contra c
  have n1 : ‖(y : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2) (not_lt.1 c)
  have y0 : (y : Ql l) ≠ 0 := fun e => by simp [e] at n1
  let z : Ol l := ⟨(y : Ql l)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv, n1, inv_one])⟩
  have e : y * z = 1 := Subtype.ext (mul_inv_cancel₀ y0)
  have := congrArg (residue (Ol l)) e
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem res1 (x : Ol l) : residue (Ol l) x = 1 ↔ ‖(x : Ql l) - 1‖ < 1 := by
  have := residue_eq_zero_iff_norm_lt_one₅ (x - 1)
  rw [map_sub, map_one, sub_eq_zero] at this
  simpa using this

open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq) in
theorem residualCyclotomic_eq_residue (g : G) : ek l g = residue (Ol l) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : Ol l) := by
  have e : residue (Ol l) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : Ol l) = zmodCastToCharField l (PadicInt.toZMod ((EllipticTateModule.ez l g : ℤ_[l]ˣ) : ℤ_[l])) := by
    rw [← f_eq]
    congr 1
    exact Subtype.ext (WeilDeligneTheory.A.coe_integralCyclotomicCharacter g)
  have e2 : PadicInt.toZMod ((EllipticTateModule.ez l g : ℤ_[l]ˣ) : ℤ_[l]) = eb l g := rfl
  rw [e, e2]
  show ((eb l g).val : kl l) = _
  rw [← map_natCast (zmodCastToCharField l), ZMod.natCast_zmod_val]

theorem residualCyclotomic_mul_det_eq_one {r : Rep 2 (Ol l)} {g : G} (h : ‖eps l g * (gen r g).val.det - 1‖ < 1) :
    ek l g * (red r g).val.det = 1 := by
  have dd : (red r g).val.det = residue (Ol l) (r g).val.det := (RingHom.map_det _ _).symm
  have gd : (gen r g).val.det = (((r g).val.det : Ol l) : Ql l) := (RingHom.map_det (Ol l).subtype _).symm
  rw [residualCyclotomic_eq_residue, dd, ← map_mul, res1]
  rw [gd, ← WeilDeligneTheory.A.coe_integralCyclotomicCharacter] at h
  simpa using h

theorem norm_eps_pow_sub_one_lt_one_of_ek_pow_eq_one {g : G} {m : ℕ} (h : ek l g ^ m = 1) : ‖eps l g ^ m - 1‖ < 1 := by
  rw [residualCyclotomic_eq_residue, ← map_pow, res1] at h
  simpa [WeilDeligneTheory.A.coe_integralCyclotomicCharacter] using h
end TotallyRealModularity.GoodModelTransport
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.G
theorem fontaineMazur_regularWeight_of_finiteInertia (h : FontaineMazurFiniteInertia 6 entriesInPrimeField) (u : RamanujanSelberg.Up) : FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ := by
  intro p _ w μ F _ _ ι r h7 g ⟨Y, y1, y2⟩ hfin
  have t := GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have fi : AutomorphyLifting.HasFiniteInertiaImageAwayFromEll F r := fun P hP hl => DworkFamily.SatakeParameterLemmas.fin_lift g.rep hX (P := P) (by
    have := (hfin P hP hl).image (Matrix.GeneralLinearGroup.map (AutomorphyLifting.LiftingStatements.LadicAlgClValuationRing p).subtype)
    rwa [Set.image_image] at this)
  obtain ⟨π, hπ⟩ := h p w F ι μ r ⊥ Y (by omega) ⟨inferInstance, inferInstance⟩ t fi (GoodModelTransport.auxiliaryCharacterExistence_of_SL2_le_image (by omega) t.rep y1 y2)
  exact GoodModelTransport.mod_of hπ u

theorem fontaineMazur_any_ramification_of_primeField (h : FontaineMazurAnyRamification entriesInPrimeField) (u : RamanujanSelberg.Up) : FontaineMazurStatements.FontaineMazurGL2LargePrime := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 5, ?_⟩
  intro p _ w μ F _ _ ι r hp g ⟨Y, y1, y2⟩ ⟨x, hx, e1, e2⟩
  have t := GoodModelTransport.potCrystallineRegularWeightRep_of_geometric g
  have h5 := le_max_right C 5
  have hc := le_max_left C 5
  obtain ⟨π, hπ⟩ := hC p w F ι μ r ⊥ Y (by omega) ⟨inferInstance, inferInstance⟩ t (GoodModelTransport.auxiliaryCharacterExistence_of_SL2_le_image (by omega) t.rep y1 y2)
    ⟨x, hx, GoodModelTransport.residualCyclotomic_mul_det_eq_one e1, fun m m0 m4 e => e2 m m0 m4 (GoodModelTransport.norm_eps_pow_sub_one_lt_one_of_ek_pow_eq_one e)⟩
  exact GoodModelTransport.mod_of hπ u
end TotallyRealModularity.G
end
end
