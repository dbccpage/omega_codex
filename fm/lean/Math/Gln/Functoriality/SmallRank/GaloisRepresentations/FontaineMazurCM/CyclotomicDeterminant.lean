import Gln.Functoriality.SmallRank.Statements.CMFields.WithoutGenericity
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.Statements.CMFields.CrystallineFontaineMazur
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FiniteLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrimeFieldRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistFrobeniusPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.FormFromModel
section
open NumberField
noncomputable section
namespace ModularityOverCMFields.CyclotomicDeterminantReduction
variable {p : ℕ} [Fact p.Prime]

theorem tr_sq {R : Type} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : M.trace ^ 2 - (M * M).trace = 2 * M.det := by
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem nat_le (n : ℕ) : ‖(n : PadicAlgCl p)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n

theorem two_norm (hp : p ≠ 2) : ‖(2 : PadicAlgCl p)‖ = 1 := by
  have e : (2 : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) ((2 : ℕ) : ℚ_[p]) := by
    rw [map_natCast]; norm_num
  rw [e, show ‖algebraMap ℚ_[p] (PadicAlgCl p) ((2 : ℕ) : ℚ_[p])‖ = ‖((2 : ℕ) : ℚ_[p])‖ from PadicAlgCl.norm_extends p _,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out Nat.prime_two).2 hp

theorem int_lt {z : ℤ} (h : (z : ZMod p) = 0) : ‖(z : PadicAlgCl p)‖ < 1 := by
  obtain ⟨w, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 h
  have e : (((p : ℤ) * w : ℤ) : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (((p : ℤ) * w : ℤ) : ℚ_[p]) := by
    rw [map_intCast]
  rw [e, show ‖algebraMap ℚ_[p] (PadicAlgCl p) (((p : ℤ) * w : ℤ) : ℚ_[p])‖ = ‖(((p : ℤ) * w : ℤ) : ℚ_[p])‖ from
    PadicAlgCl.norm_extends p _]
  have k := (PadicInt.norm_int_lt_one_iff_dvd (p := p) ((p : ℤ) * w)).2 (dvd_mul_right _ _)
  rw [← PadicInt.padic_norm_e_of_padicInt] at k
  simpa using k

theorem sum_lt {x y : PadicAlgCl p} (a : ‖x‖ < 1) (b : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt a b)

theorem det_lt (hp : p ≠ 2) (u : Matrix (Fin 2) (Fin 2) (PadicAlgCl p)) (m : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h1 : ‖u.trace - (m.trace.val : PadicAlgCl p)‖ < 1) (h2 : ‖(u * u).trace - ((m * m).trace.val : PadicAlgCl p)‖ < 1) :
    ‖u.det - (m.det.val : PadicAlgCl p)‖ < 1 := by
  set a : ℕ := m.trace.val
  set b : ℕ := (m * m).trace.val
  set d : ℕ := m.det.val
  have z : (((a : ℤ) ^ 2 - b - 2 * d : ℤ) : ZMod p) = 0 := by
    have := tr_sq m
    push_cast
    simp only [a, b, d, ZMod.natCast_zmod_val]
    rw [← this]; ring
  have hz := int_lt z
  push_cast at hz
  have k1 : ‖u.trace + (a : PadicAlgCl p)‖ ≤ 1 := by
    have : u.trace + (a : PadicAlgCl p) = (u.trace - a) + (2 : PadicAlgCl p) * a := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le ?_)
    rw [norm_mul, two_norm hp, one_mul]
    exact nat_le a
  have k2 : ‖(u.trace - a) * (u.trace + a)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) k1).trans_lt h1
  have t := sum_lt (sum_lt k2 (by rwa [← norm_neg] at h2 : ‖-((u * u).trace - (b : PadicAlgCl p))‖ < 1)) hz
  have e : (u.trace - a) * (u.trace + a) + -((u * u).trace - (b : PadicAlgCl p)) +
      ((a : PadicAlgCl p) ^ 2 - b - 2 * d) = 2 * (u.det - d) := by
    have := tr_sq u
    linear_combination this
  rw [e, norm_mul, two_norm hp, one_mul] at t
  exact t

theorem cyc_of {K : Type} [Field K] [NumberField K] (hp : p ≠ 2) (ρ : TotallyRealModularity.Γ K →* GL (Fin 2) (PadicAlgCl p)) (r : TotallyRealModularity.Γ K →* GL (Fin 2) (ZMod p))
    (dt : ∀ σ : TotallyRealModularity.Γ K, (ρ σ).val.det = algebraMap ℚ_[p] (PadicAlgCl p)
      ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]))
    (tr : ∀ σ : TotallyRealModularity.Γ K, ‖(ρ σ).val.trace - ((r σ).val.trace.val : PadicAlgCl p)‖ < 1) (σ : TotallyRealModularity.Γ K) (ζ : AlgebraicClosure K)
    (hz : ζ ^ p = 1) : σ ζ = ζ ^ (r σ).val.det.val := by
  have h2 := tr (σ * σ)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul] at h2
  have h := det_lt hp _ _ (tr σ) h2
  rw [dt] at h
  set c : ℤ_[p] := ((cyclotomicCharacter (AlgebraicClosure K) p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) with hc
  set d : ℕ := (r σ).val.det.val with hd
  have e : algebraMap ℚ_[p] (PadicAlgCl p) (c : ℚ_[p]) - (d : PadicAlgCl p) =
      algebraMap ℚ_[p] (PadicAlgCl p) ((c - d : ℤ_[p]) : ℚ_[p]) := by simp
  rw [e, show ‖algebraMap ℚ_[p] (PadicAlgCl p) ((c - d : ℤ_[p]) : ℚ_[p])‖ = ‖((c - d : ℤ_[p]) : ℚ_[p])‖ from
    PadicAlgCl.norm_extends p _, PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd] at h
  have k : c - d ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
    exact_mod_cast h
  rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero] at k
  have s := cyclotomicCharacter.spec p σ.toRingEquiv ζ (n := 1) (by rwa [pow_one])
  rw [← hc, k, ZMod.val_natCast, ← pow_eq_pow_mod _ (by rwa [pow_one])] at s
  exact s
end ModularityOverCMFields.CyclotomicDeterminantReduction
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open AutomorphicRepresentationsGL (Cusp Hecke)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.FontaineMazurTranslation
open ModularityOverCMFields.U ModularityOverCMFields.DualFrobeniusEigenvalues
variable {p : ℕ} [Fact p.Prime]

theorem tw0 (r : Rep 2 (Ol p)) {c : ℤ} (hc : c = 0) : TensorProductLifting.tw r (TotallyRealModularity.ResidualTwistData.th p c) = r := funext fun g => by
  subst hc
  show TensorProductLifting.dg _ g * r g = r g
  have h : TotallyRealModularity.ResidualTwistData.th p 0 g = 1 := by simp [TotallyRealModularity.ResidualTwistData.th]
  have e : TensorProductLifting.dg (fun _ : Fin 2 => TotallyRealModularity.ResidualTwistData.th p 0) g = 1 := by
    refine Units.ext ?_
    ext i j
    simp [TensorProductLifting.dg, h, Matrix.one_apply]
  rw [e, one_mul]

theorem res_of (hl : 5 ≤ p) {F : Fld} {r : Rep 2 (Ol p)} (hr : IsRep (Gal F) r)
    (dt : ∀ g ∈ Gal F, eps p g * (gen r g).val.det = 1) (lg : TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r)) :
    ∃ r' : Rep 2 (ZMod p), TotallyRealModularity.IsBigResidualCyclotomicDet F r' ∧ TotallyRealModularity.DualRed (Gal F) r r' := by
  obtain ⟨Y, y1, y2⟩ := lg
  have rs0 := TotallyRealModularity.ResidualTwistData.auxiliaryCharacterExistence_twist_bot hl hr 0 (TotallyRealModularity.ResidualTwistData.rep_t hr 0) y1 y2
  rw [tw0 r rfl] at rs0
  obtain ⟨r', fz, dr, hρ⟩ := TotallyRealModularity.PrimeFieldRepresentation.ex_r rs0 fun g hg => TotallyRealModularity.CyclicDescentNormLemmas.ek_mul_det_red_eq_one (dt g hg)
  refine ⟨r', ⟨fz, dr, fun s hs => ?_⟩, TotallyRealModularity.PrimeFieldRepresentation.io p, Y, fun g hg => ?_⟩
  · have d : (TotallyRealModularity.PrimeFieldRepresentation.mp p (TotallyRealModularity.PrimeFieldRepresentation.it s)).val.det = 1 := by
      have a := TotallyRealModularity.PrimeFieldRepresentation.det_invTranspose_mul_det s
      rw [hs, mul_one] at a
      have b : (TotallyRealModularity.PrimeFieldRepresentation.mp p (TotallyRealModularity.PrimeFieldRepresentation.it s)).val.det = TotallyRealModularity.PrimeFieldRepresentation.io p (TotallyRealModularity.PrimeFieldRepresentation.it s).val.det :=
        (RingHom.map_det (TotallyRealModularity.PrimeFieldRepresentation.io p) _).symm
      rw [b, a, map_one]
    obtain ⟨g, hg, e⟩ := y2 (TotallyRealModularity.PrimeFieldRepresentation.mp p (TotallyRealModularity.PrimeFieldRepresentation.it s)) d fun i j => by
      show TotallyRealModularity.PrimeFieldRepresentation.io p ((TotallyRealModularity.PrimeFieldRepresentation.it s).val i j) ∈ _
      rw [← ZMod.natCast_zmod_val ((TotallyRealModularity.PrimeFieldRepresentation.it s).val i j), map_natCast]
      exact natCast_mem _ _
    refine ⟨g, hg, TotallyRealModularity.PrimeFieldRepresentation.eq_of_invTranspose_eq (TotallyRealModularity.PrimeFieldRepresentation.mp_inj ?_)⟩
    rw [← e, hρ g hg]
    group
  · have := congrArg Units.val (hρ g hg)
    rw [Units.val_mul, Units.val_mul] at this
    exact this

theorem fr {F : Fld} {q : ℕ} (qp : q.Prime) (sq : EllipticTateModule.SplC q F) {Q : Ideal Zb} (hQ : Q.IsMaximal) (a : (q : Zb) ∈ Q)
    {φ : G} (f : IsFrob ⊥ Q φ) : IsFrob F Q φ := by
  have := hQ.isPrime
  have hb := DworkFamily.M.MonodromyResidueSums.card_bot Q q qp a
  have st : φ ∈ Dec Q := ArtinSatoTate.UnramifiedEulerFactors.stab_of hQ.isPrime (by rw [hb]; exact qp.ne_zero) f.2
  exact (DworkFamily.M.MonodromyResidueSums.frob_down F Q hQ φ (sq Q hQ a st) f).2

theorem reg_dual (m : GL (Fin 2) (ZMod p)) (i : ZMod p →+* kl p) (Y : GL (Fin 2) (kl p)) (W : Matrix (Fin 2) (Fin 2) (kl p))
    (hW : W = Y.val * ((m⁻¹.val)ᵀ).map i * Y⁻¹.val) (H : ∀ α β : kl p, W.charpoly = (X - C α) * (X - C β) → α ≠ β) :
    Reg m := by
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  let _ := i.toAlgebra
  let j : AlgebraicClosure (ZMod p) →+* kl p :=
    (IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] kl p).toRingHom
  obtain ⟨α, β, c⟩ := fac W
  obtain ⟨a, b, ab, ha, hb, -, -⟩ := eig j i m Y W hW c
  refine ModularityOverCMFields.U.GenericPrimeChange.reg_of m ab fun e => H α β c ?_
  rw [e, hb] at ha
  exact inv_injective ha.symm ▸ rfl

theorem core (b : Prop) (h5 : 5 ≤ p) (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep 2 (Ol p))
    (G₀ : ModularityOverCMFields.WithoutGenericity.IsCrystallineWeightsZeroOne F r) (lg : TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r)) (gn : ModularityOverCMFields.WithoutGenericity.Generic F (red r))
    (pu : b → ∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ φ, IsFrob F P φ →
      ∃ t : ℝ, ι (gen r φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq F P : ℝ)) :
    ∃ (r' : Rep 2 (ZMod p)) (q : ℕ), HypQ b F ι r q ∧ ResidualDataPrimeField F r r' q := by
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep G₀.rep hX
  have dt : ∀ g ∈ Gal F, eps p g * (gen r g).val.det = 1 := fun g hg => by
    rw [mul_comm]; exact G₀.det g hg
  obtain ⟨r', res, dual⟩ := res_of h5 hr dt lg
  obtain ⟨q, qp, q0, sq, q12, H⟩ := gn
  have sq' : EllipticTateModule.SplC q F := sq
  have gq : ModularityOverCMFields.L.IsDecomposedGenericPrime F (red r) q := ⟨qp, q0, sq', q12, fun Q Q' φ φ' hQ hQ' a a' f f' => by
    obtain ⟨u, ev⟩ := H Q Q' φ φ' hQ hQ' a a' (fr qp sq' hQ a f) (fr qp sq' hQ' a' f')
    exact ⟨fun g hg => u g hg.1, fun α β α' β' c c' => (ev α β α' β' c c').2⟩⟩
  have reg : ∀ (Q : Ideal Zb) (φ : G), Q.IsMaximal → (q : Zb) ∈ Q → IsFrob ⊥ Q φ → Reg (r' φ) := fun Q φ hQ a f => by
    obtain ⟨i, Y, hY⟩ := dual
    have f' := fr qp sq' hQ a f
    exact reg_dual (r' φ) i Y _ (hY φ f'.1) fun α β c => ((H Q Q φ φ hQ hQ a a f' f').2 α β α β c c).1
  have box : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P r := fun P hP hl => by
    have loc : PadicHodge.Loc p F P r := ⟨inferInstance, hP, hl, hr.mono inf_le_right⟩
    refine ⟨⟨loc, fun j hj => (G₀.cr P hP hl j hj).1⟩, fun _ => {0, 1},
      ⟨loc, fun j hj => ⟨TotallyRealModularity.PrimeFieldDeRhamLemmas.deRham_of_crystalline_restrict le_rfl G₀.rep hj (G₀.cr P hP hl j hj).1, (G₀.cr P hP hl j hj).2⟩⟩,
      fun j _ a ha => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  exact ⟨r', q, ⟨hr, G₀.unr, dt, box, ModularityOverCMFields.ModelFieldAutomorphy.imG p F r' r res dual, gq, pu⟩, ⟨res, dual, reg⟩⟩

theorem out (up : RamanujanSelberg.Up) (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep 2 (Ol p))
    (h : IsAttachedToWeightZeroForm F ι r) : TotallyRealModularity.G.FontaineMazurStatements.Modular 1 F ι (gen r) := by
  obtain ⟨π, hW, B, hB⟩ := h
  obtain ⟨⟨m', hm, φ, hφ⟩, e, fs, fi⟩ := up F ⟨⟨2, π⟩, two_pos, hW.1⟩
  obtain rfl : m' = 2 := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨φ, hφ, fun τ => ?_, insert p B, fun P v hP ho hv => ?_⟩
  · have := fi τ
    rw [show π.inf τ = {1 / 2, -1 / 2} from ModularityOverCMFields.ModelFieldAutomorphy.inf_eq_half_of_complexParameter π hW.2.1 τ] at this
    simpa using this
  · obtain ⟨⟨_, s⟩, hf⟩ := hB P hP fun q hq => ho q (Finset.mem_insert_of_mem hq)
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have q := DworkFamily.SatakeParameterLemmas.q_eq hv
    simp only [q]
    subst e
    refine ⟨_, fs' _ s, fun x hx => ?_⟩
    exact TotallyRealModularity.ResidualTwistData.frob_of ι 0 hP (ho p (Finset.mem_insert_self _ _) Fact.out) hx (by
      rw [tw0 r (by simp)]; exact hf.2 x hx)
end ModularityOverCMFields.FontaineMazurTranslation
namespace ModularityOverCMFields.U
open ModularityOverCMFields.FontaineMazurTranslation

theorem fontaine_mazur_transport (up : RamanujanSelberg.Up) : (FontaineMazurCrystalline₂ False → ModularityOverCMFields.WithoutGenericity.FontaineMazurCrystallineCMSplit) ∧ (FontaineMazurCrystalline₂ True → ModularityOverCMFields.WithoutGenericity.FontaineMazurOfRamanujanBound) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C0, h⟩
    refine ⟨max C0 5, fun p _ F _ _ ι r hC sp g lg gn => ?_⟩
    obtain ⟨r', q, hq, rq⟩ := core False (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hC)) F ι r g lg gn False.elim
    exact out up F ι r (h p F ι r r' q (lt_of_le_of_lt (le_max_left _ _) hC) sp hq rq)
  · rintro ⟨C0, h⟩
    refine ⟨max C0 5, fun p _ F _ _ ι r hC sp g lg gn pu => ?_⟩
    obtain ⟨r', q, hq, rq⟩ := core True (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hC)) F ι r g lg gn fun _ => pu
    exact out up F ι r (h p F ι r r' q (lt_of_le_of_lt (le_max_left _ _) hC) sp hq rq)
end ModularityOverCMFields.U
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.U
open ModularityOverCMFields.FontaineMazurTranslation

theorem trV (up : RamanujanSelberg.Up) : TrV := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C0, h⟩
    refine ⟨max C0 5, fun p _ F _ _ ι r hC sp g lg gn => ?_⟩
    obtain ⟨r', q, hq, rq⟩ := core False (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hC)) F ι r g lg gn False.elim
    exact out up F ι r (h p F ι r r' q (lt_of_le_of_lt (le_max_left _ _) hC) sp hq rq)
  · rintro ⟨C0, h⟩
    refine ⟨max C0 5, fun p _ F _ _ ι r hC sp g lg gn pu => ?_⟩
    obtain ⟨r', q, hq, rq⟩ := core True (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hC)) F ι r g lg gn fun _ => pu
    exact out up F ι r (h p F ι r r' q (lt_of_le_of_lt (le_max_left _ _) hC) sp hq rq)
end ModularityOverCMFields.U
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.CyclotomicDeterminantReduction
open ModularityOverCMFields.U ModularityOverCMFields.FontaineMazurTranslation
variable {p : ℕ} [Fact p.Prime]

theorem core (h5 : 5 ≤ p) (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (r : Rep 2 (Ol p))
    (G₀ : ModularityOverCMFields.WithoutGenericity.IsCrystallineWeightsZeroOne F r) (lg : TotallyRealModularity.G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r))
    (gen' : ∀ (r' : Rep 2 (ZMod p)), IsRep (Gal F) r → TotallyRealModularity.IsBigResidualCyclotomicDet F r' → TotallyRealModularity.DualRed (Gal F) r r' →
      (∀ g ∈ Gal F, eps p g * (gen r g).val.det = 1) → ∃ q, L.IsDecomposedGenericPrime F (red r) q ∧ ResidualDataPrimeField F r r' q) :
    ∃ (r' : Rep 2 (ZMod p)) (q : ℕ), HypQ False F ι r q ∧ ResidualDataPrimeField F r r' q := by
  have hX : ∀ x ∈ Gal F, gen r x = 1 * AutomorphyLifting.LiftingStatements.gen r x * 1⁻¹ := fun x _ => by rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep G₀.rep hX
  have dt : ∀ g ∈ Gal F, eps p g * (gen r g).val.det = 1 := fun g hg => by
    rw [mul_comm]; exact G₀.det g hg
  obtain ⟨r', res, dual⟩ := res_of h5 hr dt lg
  obtain ⟨q, gq, rq⟩ := gen' r' hr res dual dt
  have box : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 F P r := fun P hP hl => by
    have loc : PadicHodge.Loc p F P r := ⟨inferInstance, hP, hl, hr.mono inf_le_right⟩
    refine ⟨⟨loc, fun j hj => (G₀.cr P hP hl j hj).1⟩, fun _ => {0, 1},
      ⟨loc, fun j hj => ⟨TotallyRealModularity.PrimeFieldDeRhamLemmas.deRham_of_crystalline_restrict le_rfl G₀.rep hj (G₀.cr P hP hl j hj).1, (G₀.cr P hP hl j hj).2⟩⟩,
      fun j _ a ha => ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp
  exact ⟨r', q, ⟨hr, G₀.unr, dt, box, ModularityOverCMFields.ModelFieldAutomorphy.imG p F r' r res dual, gq, False.elim⟩, rq⟩
end ModularityOverCMFields.CyclotomicDeterminantReduction
namespace ModularityOverCMFields.U
open ModularityOverCMFields.FontaineMazurTranslation ModularityOverCMFields.CyclotomicDeterminantReduction

theorem freeOf (up : RamanujanSelberg.Up) : FreeOf := by
  refine ⟨?_, ?_⟩
  · rintro ⟨C1, ga⟩ ⟨C0, h⟩
    refine ⟨max (max C0 C1) 5, fun p _ F _ _ ι r hC sp g lg => ?_⟩
    have c0 : C0 < p := by omega
    have c1 : C1 < p := by omega
    obtain ⟨r', q, hq, rq⟩ := ModularityOverCMFields.CyclotomicDeterminantReduction.core (by omega) F ι r g lg fun r' hr res dual dt =>
      ga p F r r' c1 inferInstance sp hr res dual dt
    exact out up F ι r (h p F ι r r' q c0 sp hq rq)
  · rintro ⟨C1, gf⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨C0, h⟩
      refine ⟨max (max C0 C1) 2, fun K _ _ _ p _ ρ r ι hC sp ct un dt od lg tr => ?_⟩
      have c0 : C0 < p := by omega
      have c1 : C1 < p := by omega
      have c2 : p ≠ 2 := by omega
      exact h K p ρ r ι c0 sp ct un dt od lg (gf K p r c1 sp lg (cyc_of c2 ρ r dt tr)).1 tr
    · rintro ⟨C0, h⟩
      refine ⟨max (max C0 C1) 2, fun K _ _ _ p _ ρ r ι f' hC sp ct un dt od lg tr w0 e1 e2 => ?_⟩
      have c0 : C0 < p := by omega
      have c1 : C1 < p := by omega
      have c2 : p ≠ 2 := by omega
      exact h K p ρ r ι f' c0 sp ct un dt od lg (gf K p r c1 sp lg (cyc_of c2 ρ r dt tr)).2 tr w0 e1 e2
    · rintro ⟨C0, h⟩
      refine ⟨max C0 C1, fun K _ _ _ p _ r ι f hC sp lg cy pr w0 e1 e2 => ?_⟩
      have c0 : C0 < p := by omega
      have c1 : C1 < p := by omega
      exact h K p r ι f c0 sp lg (gf K p r c1 sp lg cy).2 cy pr w0 e1 e2
end ModularityOverCMFields.U
end
end
