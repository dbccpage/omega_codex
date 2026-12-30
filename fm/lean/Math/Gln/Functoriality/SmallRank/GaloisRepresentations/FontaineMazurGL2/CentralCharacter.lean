import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open scoped Classical ContDiff
open NumberField Matrix Complex
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ArchimedeanCentralCharacter
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
variable {F : Type} [Field F] [NumberField F]
def sg (m : ℕ) : ℝ →* ℂ where
  toFun x := ((SignType.sign x : ℝ) : ℂ) ^ m
  map_one' := by simp
  map_mul' x y := by simp [sign_mul, mul_pow]
theorem signPow_of_pos (m : ℕ) {x : ℝ} (h : 0 < x) : sg m x = 1 := by simp [sg, sign_pos h]
theorem signPow_of_neg (m : ℕ) {x : ℝ} (h : x < 0) : sg m x = (-1) ^ m := by simp [sg, sign_neg h]
theorem contDiffOn_signPow (m : ℕ) : ContDiffOn ℝ ∞ (sg m) {x | x ≠ 0} := fun x hx => by
  refine ContDiffAt.contDiffWithinAt ?_
  rcases (show x ≠ 0 from hx).lt_or_gt with h | h
  · exact (contDiffAt_const (c := (-1 : ℂ) ^ m)).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun y hy => signPow_of_neg m hy)
  · exact (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun y hy => signPow_of_pos m hy)
theorem chR_mul_chR_eq_signPow (k e : ℕ) (u : ℂ) (y : ℝˣ) : chR (k + 1 + e) u y * chR e (-u) y = sg (k + 1) y := by
  have h0 : (y : ℝ) ≠ 0 := y.ne_zero
  have a0 : ((|(y : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [h0]
  have s2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases h0.lt_or_gt with p | p
    · simp [sign_neg p]
    · simp [sign_pos p]
  have c : ((|(y : ℝ)| : ℝ) : ℂ) ^ u * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-u) = 1 := by
    rw [← Complex.cpow_add _ _ a0, add_neg_cancel, Complex.cpow_zero]
  have e2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ (k + 1 + e) * ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ e = sg (k + 1) y := by
    rw [← pow_add, show k + 1 + e + e = (k + 1) + 2 * e by ring, pow_add, pow_mul, s2, one_pow, mul_one]; rfl
  simp only [chR]
  linear_combination ((|(y : ℝ)| : ℝ) : ℂ) ^ u * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-u) * e2 + sg (k + 1) y * c
theorem centralChar_discreteSeries_eq_signPow {π : Cusp F (Fin 2)} (w : RP F) (k : ℕ+) (hW : π.parR w = {(.inr (k, 0), 0)}) {Ω : Hecke F}
    (hΩ : π.IsCC Ω) (y : ℝˣ) : (Ω.re w y : ℂ) = sg (k + 1) y := by
  have hp : HasRealParameter (jR w) π.1 {(.inr (k, 0), 0)} := (LocalHarmonicAnalysis.parR_iff π w _).2 hW.symm
  obtain ⟨β, a, ε, a0, -, ha, hM⟩ := hp
  obtain ⟨i, hi⟩ : ∃ i, β.blk 0 = i := ⟨_, rfl⟩
  have ai : a i = (.inr (k, 0), 0) := by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← ha] at this
    simpa using this
  have c2 : Fintype.card (β.B i) = 2 := by
    rw [a0 i, ai]; rfl
  obtain ⟨x, z, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.two c2
  have b1 : β.blk 1 = i := by
    have x0 : x.1 = 0 := by omega
    have z1 : z.1 = 1 := by omega
    rw [← z1]; exact z.2
  have s0 : realInducingCharacter β a ε 0 = chR (k + 1 + ε i) (((k : ℕ) : ℂ) / 2) := by
    have : ∃ b, (0 : Fin 2) < b ∧ β.blk b = i := ⟨1, by decide, b1⟩
    rw [realInducingCharacter, hi, ai]
    dsimp only
    rw [if_pos this]
    congr 1
    simp
  have s1 : realInducingCharacter β a ε 1 = chR (ε i) (-(((k : ℕ) : ℂ) / 2)) := by
    have : ¬ ∃ b, (1 : Fin 2) < b ∧ β.blk b = i := by
      rintro ⟨b, hb, -⟩; omega
    rw [realInducingCharacter, b1, ai]
    dsimp only
    rw [if_neg this]
    congr 1
    simp
  obtain ⟨p, q⟩ := BaseChangeAndInduction.ThetaCharacterExistence.ccn (χ := realInducingCharacter β a ε) (sg (k + 1)) (contDiffOn_signPow _) (fun y => by
      rw [Fin.prod_univ_two, s0, s1, chR_mul_chR_eq_signPow]) ((Units.coeHom ℂ).comp (Ω.re w)) (fun φ hφ z g => by
      rw [jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hΩ φ hφ, hecke_det_realInclusion]; rfl)
    ⟨_, Submodule.span_mono (fun _ h => h.1), AutomorphicRepresentationsGL.CM.isLieKModule_realStandardModule β a ε, hM⟩
  have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → (Ω.re w y : ℂ) = sg (k + 1) y := fun y h =>
    p (Real.log y) y (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log h])
  rcases y.ne_zero.lt_or_gt with h | h
  · have e : y = -1 * -y := by simp
    have q' : (Ω.re w (-1) : ℂ) = sg (k + 1) (-1) := q
    have n : 0 < ((-y : ℝˣ) : ℝ) := by simpa using h
    rw [signPow_of_neg _ h, e, map_mul, Units.val_mul, pos (-y) n, signPow_of_pos _ n, q', signPow_of_neg _ (by norm_num), mul_one]
  · exact pos y h
theorem apM_two_eq_neg_half_pair (k : ℕ) : PolarisedDeformation.apM 2 k = ({-((k : ℂ) / 2), (k : ℂ) / 2} : Multiset ℂ) := by
  simp only [PolarisedDeformation.apM, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
    Multiset.insert_eq_cons]
  rw [Multiset.cons_swap]
  norm_num
  congr 1 <;> [skip; congr 1] <;> ring
theorem par_D (π : Cusp F (Fin 2)) (hu : π.Unitary) (h : ∀ τ, ∃ k : ℕ, π.inf τ = PolarisedDeformation.apM 2 k) (w : RP F) (k : ℕ)
    (k0 : 0 < k) (hw : π.inf w.1.embedding = PolarisedDeformation.apM 2 k) : π.parR w = {(.inr (⟨k, k0⟩, 0), 0)} := by
  have hz := RamanujanSelberg.JacquetShalikaExponentZero.expR (K := F) ⟨⟨2, π⟩, two_pos, hu⟩ (fun τ z hz => by
    obtain ⟨j, hj⟩ := h τ
    have : z ∈ ({-((j : ℂ) / 2), (j : ℂ) / 2} : Multiset ℂ) := apM_two_eq_neg_half_pair j ▸ hj ▸ hz
    simp at this
    rcases this with rfl | rfl
    · exact ⟨-j, by simp; ring⟩
    · exact ⟨j, by simp; ring⟩) w
  have kp : (0 : ℝ) < k := by exact_mod_cast k0
  rw [CentralCharacterSatake.inf_real, apM_two_eq_neg_half_pair] at hw
  rcases CentralCharacterSatake.dim_sum_two (CentralCharacterSatake.parR_dim π w) with ⟨c, x, e⟩ | ⟨c, c', x, x', e⟩
  · obtain rfl : x = 0 := hz (.inr c, x) (by rw [e]; simp)
    rw [e, CentralCharacterSatake.pz_resRC_inr] at hw
    have s := congrArg Multiset.sum hw
    have m : ((0 : ℝ) : ℂ) + c.2 * I + ((c.1 : ℕ) : ℂ) / 2 ∈ ({-((k : ℂ) / 2), (k : ℂ) / 2} : Multiset ℂ) := hw ▸ by simp
    have t0 : c.2 = 0 := by
      have := congrArg Complex.im s
      simp at this
      linarith
    have k1 : (c.1 : ℕ) = k := by
      have p' : (0 : ℝ) < (c.1 : ℕ) := by exact_mod_cast c.1.pos
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with m | m
      · have := congrArg Complex.re m
        simp at this
        linarith
      · have := congrArg Complex.re m
        simp at this
        exact_mod_cast this
    have ec : c = (⟨k, k0⟩, 0) := Prod.ext (PNat.eq k1) t0
    rw [e, ec]
  · have m : ((k : ℂ) / 2) ∈ pz (restrictRealParameterToComplex (π.parR w)) := hw ▸ by simp
    rw [e, CentralCharacterSatake.pz_resRC_inl_pair] at m
    have x0 := hz (.inl c, x) (by rw [e]; simp)
    have x1 := hz (.inl c', x') (by rw [e]; simp)
    simp only at x0 x1
    subst x0 x1
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with m | m <;> exact absurd (by simpa using congrArg Complex.re m) k0.ne'
theorem signPow_eq_zpow_of_even (k : ℕ) (e : ℤ) (h : Even ((k : ℤ) - e)) (y : ℝˣ) :
    sg (k + 1) y = (((if 0 < (y : ℝ) then 1 else -1 : ℂˣ) ^ (e + 1) : ℂˣ) : ℂ) := by
  rcases y.ne_zero.lt_or_gt with p | p
  · obtain ⟨j, hj⟩ := h
    rw [signPow_of_neg _ p, if_neg p.not_gt, Units.val_zpow_eq_zpow_val, ← zpow_natCast,
      show ((k + 1 : ℕ) : ℤ) = e + 1 + 2 * j by push_cast; linarith, zpow_add₀ (by norm_num), _root_.zpow_mul]
    simp
  · rw [signPow_of_pos _ p, if_pos p]; simp
end TotallyRealModularity.ArchimedeanCentralCharacter
namespace TotallyRealModularity.G
open AutomorphicRepresentationsGL hiding IsCusp
theorem centralCharacterAtInfinity_holds : CentralCharacterAtInfinity := by
  intro e K _ _ π hu h
  obtain ⟨Ω, c⟩ := π.exists_cc
  refine ⟨Ω, c, fun x => ?_⟩
  have re : ∀ (v : RP K) (y : ℝˣ), Ω.re v y = (if 0 < (y : ℝ) then 1 else -1 : ℂˣ) ^ (e + 1) := fun v y => by
    obtain ⟨k, k0, ev, hk⟩ := h v.1.embedding
    exact Units.ext ((ArchimedeanCentralCharacter.centralChar_discreteSeries_eq_signPow v _ (ArchimedeanCentralCharacter.par_D π hu (fun τ => (h τ).imp fun _ t => t.2.2) v k k0 hk) c y).trans
      (ArchimedeanCentralCharacter.signPow_eq_zpow_of_even k e ev y))
  let f : (RP K → ℝˣ) →* ℂˣ := (Ω.χ.comp (MonoidHom.inl _ _)).comp (MonoidHom.inl _ _)
  show f x = _
  rw [← Finset.univ_prod_mulSingle x, map_prod, Finset.univ_prod_mulSingle x]
  exact Finset.prod_congr rfl fun v _ => re v (x v)
end TotallyRealModularity.G
