import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.MinimalSlice
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Topology Filter
noncomputable section
namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.PW DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k]

theorem idem_field {F : Type*} [Field F] {a : F} (h : a * a = a) : a = 0 ∨ a = 1 := by
  by_cases h0 : a = 0
  · exact Or.inl h0
  · right
    have := congrArg (· * a⁻¹) h
    simp only [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
    exact this

theorem norm_nat_inf (v : InfinitePlace k) (n : ℕ) : ‖(n : v.Completion)‖ = n := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _), map_natCast]
  simp

theorem conjOf_cPl (w : RamanujanSelberg.Pl k) : conjOf w = AutomorphyLiftingStatement.conjPlace k w := by
  rw [ArtinGaloisProofs.g1true.conjOf_eq]
  symm
  apply ArtinGaloisProofs.g1true.conjPl_eq
  intro x y hy
  have hx : IsCMField.ringOfIntegersComplexConj k y = x := by
    apply RingOfIntegers.ext
    simp [hy]
  show x ∈ w.asIdeal ↔ IsCMField.ringOfIntegersComplexConj k y ∈ w.asIdeal
  rw [hx]

theorem toNNReal_congr {e₁ e₂ : NNReal} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h : e₁ = e₂) (x : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal h₁ x = WithZeroMulInt.toNNReal h₂ x := by
  subst h; rfl

theorem norm_conj_k (w : RamanujanSelberg.Pl k) (a : k) :
    ‖(algebraMap k (FiniteAdeleRing (𝓞 k) k) (IsCMField.complexConj k a)) w‖ =
      ‖(algebraMap k (FiniteAdeleRing (𝓞 k) k) a) (conjOf w)‖ := by
  change ‖FinitePlace.embedding w (IsCMField.complexConj k a)‖ = ‖FinitePlace.embedding (conjOf w) a‖
  rw [FinitePlace.norm_embedding, FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def, AutomorphyLiftingStatement.val_cPl, conjOf_cPl]
  congr 1
  apply toNNReal_congr
  rw [← conjOf_cPl, ArtinGaloisProofs.g1true.absNorm_conjOf]
section conj
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : IsConj c)

def eF : RamanujanSelberg.Ad k := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (0, 1))
def eI : RamanujanSelberg.Ad k := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (1, 0))
def inF (y : FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (0, y))
def inI (x : InfiniteAdeleRing k) : RamanujanSelberg.Ad k := (show InfiniteAdeleRing k × FiniteAdeleRing (𝓞 k) k from (x, 0))

theorem continuous_finiteAdeleInclusion : Continuous (inF (k := k)) := continuous_const.prodMk continuous_id
theorem continuous_infiniteAdeleInclusion₂ : Continuous (inI (k := k)) := continuous_id.prodMk continuous_const

theorem finiteIdempotent_mul_self₂ : (eF : RamanujanSelberg.Ad k) * eF = eF := Prod.ext (mul_zero _) (mul_one _)
theorem finiteIdempotent_add_infiniteIdempotent₂ : (eF : RamanujanSelberg.Ad k) + eI = 1 := Prod.ext (zero_add _) (add_zero _)
theorem finiteAdeleInclusion_eq_idempotent_mul (y : FiniteAdeleRing (𝓞 k) k) : inF y = eF * inF y := Prod.ext (zero_mul _).symm (one_mul _).symm
theorem infiniteAdeleInclusion_eq_idempotent_mul (x : InfiniteAdeleRing k) : inI x = eI * inI x := Prod.ext (one_mul _).symm (zero_mul _).symm
theorem split_eq (z : RamanujanSelberg.Ad k) : z = inI z.1 + inF z.2 := Prod.ext (add_zero _).symm (zero_add _).symm
theorem finiteAdeleInclusion_natCast (n : ℕ) : inF (n : FiniteAdeleRing (𝓞 k) k) = (n : RamanujanSelberg.Ad k) * eF :=
  Prod.ext (mul_zero _).symm (mul_one _).symm
theorem finiteAdeleInclusion_algebraMap₂ (a : k) : inF (algebraMap k _ a) = algebraMap k (RamanujanSelberg.Ad k) a * eF :=
  Prod.ext (mul_zero _).symm (mul_one _).symm
theorem infiniteAdeleInclusion_algebraMap (a : k) : inI (algebraMap k _ a) = algebraMap k (RamanujanSelberg.Ad k) a * eI :=
  Prod.ext (mul_one _).symm (mul_zero _).symm

include hc in
theorem map_finiteIdempotent_fst₂ : (c eF).1 = 0 := by
  funext v
  have hid : c eF * c eF = c eF := by rw [← map_mul, finiteIdempotent_mul_self₂]
  have hv : (c eF).1 v * (c eF).1 v = (c eF).1 v := congrFun (congrArg Prod.fst hid) v
  rcases idem_field hv with h | h
  · exact h
  exfalso
  let F : FiniteAdeleRing (𝓞 k) k → v.Completion := fun y => (c (inF y)).1 v
  have hF : Continuous F := (continuous_apply v).comp (continuous_fst.comp (hc.1.comp continuous_finiteAdeleInclusion))
  have hn : ∀ n : ℕ, F n = n := fun n => by
    show (c (inF (n : FiniteAdeleRing (𝓞 k) k))).1 v = n
    rw [finiteAdeleInclusion_natCast, map_mul, map_natCast]
    change (n : InfiniteAdeleRing k) v * (c eF).1 v = n
    rw [h, mul_one]
    rfl
  obtain ⟨C, hC⟩ := (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image hF).isBounded.exists_norm_le
  have := hC (F (⌈C⌉₊ + 1 : ℕ)) ⟨_, natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k) _, rfl⟩
  rw [hn, norm_nat_inf] at this
  have := Nat.le_ceil C
  push_cast at *
  linarith

theorem infiniteIdempotent_mul_self₂ : (eI : RamanujanSelberg.Ad k) * eI = eI := Prod.ext (mul_one _) (mul_zero _)

theorem two_pow_inv_tendsto :
    Tendsto (fun n : ℕ => algebraMap k (InfiniteAdeleRing k) ((2 : k) ^ n)⁻¹) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun v => ?_
  have e : ∀ n : ℕ, (algebraMap k (InfiniteAdeleRing k) ((2 : k) ^ n)⁻¹) v = ((2 : v.Completion)⁻¹) ^ n := by
    intro n
    change algebraMap k v.Completion ((2 : k) ^ n)⁻¹ = _
    rw [map_inv₀, map_pow, map_ofNat, inv_pow]
  simp only [e]
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [norm_inv]
  have := norm_nat_inf v 2
  rw [Nat.cast_ofNat] at this
  rw [this]
  norm_num

include hc in
theorem map_infiniteIdempotent_snd₂ : (c eI).2 = 0 := by
  apply AutomorphicRepresentationsGL.ext_ev
  intro w
  change (c eI).2 w = (0 : FiniteAdeleRing (𝓞 k) k) w
  have hid : c eI * c eI = c eI := by rw [← map_mul, infiniteIdempotent_mul_self₂]
  have hw : (c eI).2 w * (c eI).2 w = (c eI).2 w := by
    have := congrArg Prod.snd hid
    exact congrArg (fun y : FiniteAdeleRing (𝓞 k) k => y w) this
  rcases idem_field hw with h | h
  · exact h
  exfalso
  let G : InfiniteAdeleRing k → w.adicCompletion k := fun x => (c (inI x)).2 w
  have hG : Continuous G := (AutomorphicRepresentationsGL.ev_cont w).comp (continuous_snd.comp (hc.1.comp continuous_infiniteAdeleInclusion₂))
  have hconj : ∀ n : ℕ, IsCMField.complexConj k ((2 : k) ^ n)⁻¹ = ((2 : k) ^ n)⁻¹ := fun n => by
    rw [map_inv₀, map_pow, map_ofNat]
  have hGn : ∀ n : ℕ, G (algebraMap k _ ((2 : k) ^ n)⁻¹) = ((2 : w.adicCompletion k) ^ n)⁻¹ := fun n => by
    show (c (inI (algebraMap k _ ((2 : k) ^ n)⁻¹))).2 w = _
    rw [infiniteAdeleInclusion_algebraMap, map_mul, hc.2, hconj]
    change (algebraMap k (FiniteAdeleRing (𝓞 k) k) ((2 : k) ^ n)⁻¹) w * (c eI).2 w = _
    rw [h, mul_one]
    change algebraMap k (w.adicCompletion k) ((2 : k) ^ n)⁻¹ = _
    rw [map_inv₀, map_pow, map_ofNat]
  have h2 : ‖(2 : w.adicCompletion k)‖ ≤ 1 := by
    have := NumberField.HeightOneSpectrum.adicAbv_natCast_le_one k w 2
    rw [← FinitePlace.norm_embedding, map_natCast, Nat.cast_ofNat] at this
    exact this
  have h20 : (2 : w.adicCompletion k) ≠ 0 := two_ne_zero
  have hge : ∀ n : ℕ, 1 ≤ ‖G (algebraMap k _ ((2 : k) ^ n)⁻¹)‖ := fun n => by
    rw [hGn, norm_inv, norm_pow]
    exact one_le_inv₀ (pow_pos (norm_pos_iff.mpr h20) n) |>.mpr (pow_le_one₀ (norm_nonneg _) h2)
  have hT : Tendsto (fun n : ℕ => G (algebraMap k _ ((2 : k) ^ n)⁻¹)) atTop (𝓝 (G 0)) :=
    (hG.tendsto 0).comp two_pow_inv_tendsto
  have hG0 : G 0 = 0 := by
    show (c (inI 0)).2 w = 0
    have : (inI 0 : RamanujanSelberg.Ad k) = 0 := Prod.ext rfl rfl
    rw [this, map_zero]
    rfl
  rw [hG0] at hT
  have := (hT.norm).eventually (gt_mem_nhds (show ‖(0 : w.adicCompletion k)‖ < 1 by simp))
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (hge n) (not_le.mpr hn)

include hc in
theorem map_finiteIdempotent_snd₂ : (c eF).2 = 1 := by
  have := congrArg Prod.snd (show c eF + c eI = 1 by rw [← map_add, finiteIdempotent_add_infiniteIdempotent₂, map_one])
  change (c eF).2 + (c eI).2 = 1 at this
  rwa [map_infiniteIdempotent_snd₂ c hc, add_zero] at this

include hc in
theorem map_infiniteIdempotent_fst₂ : (c eI).1 = 1 := by
  have := congrArg Prod.fst (show c eF + c eI = 1 by rw [← map_add, finiteIdempotent_add_infiniteIdempotent₂, map_one])
  change (c eF).1 + (c eI).1 = 1 at this
  rwa [map_finiteIdempotent_fst₂ c hc, zero_add] at this

def sig (y : FiniteAdeleRing (𝓞 k) k) : FiniteAdeleRing (𝓞 k) k := (c (inF y)).2
def tau (x : InfiniteAdeleRing k) : InfiniteAdeleRing k := (c (inI x)).1

include hc in
theorem map_finiteAdeleInclusion (y : FiniteAdeleRing (𝓞 k) k) : c (inF y) = inF (sig c y) := by
  refine Prod.ext ?_ rfl
  change (c (inF y)).1 = 0
  rw [finiteAdeleInclusion_eq_idempotent_mul, map_mul]
  change (c eF).1 * (c (inF y)).1 = 0
  rw [map_finiteIdempotent_fst₂ c hc, zero_mul]

include hc in
theorem map_infiniteAdeleInclusion (x : InfiniteAdeleRing k) : c (inI x) = inI (tau c x) := by
  refine Prod.ext rfl ?_
  change (c (inI x)).2 = 0
  rw [infiniteAdeleInclusion_eq_idempotent_mul, map_mul]
  change (c eI).2 * (c (inI x)).2 = 0
  rw [map_infiniteIdempotent_snd₂ c hc, zero_mul]

include hc in
theorem sig_alg (a : k) : sig c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  unfold sig
  rw [finiteAdeleInclusion_algebraMap₂, map_mul, hc.2]
  change (algebraMap k (FiniteAdeleRing (𝓞 k) k) (IsCMField.complexConj k a)) * (c eF).2 = _
  rw [map_finiteIdempotent_snd₂ c hc, mul_one]

include hc in
theorem tau_alg (a : k) : tau c (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a) := by
  unfold tau
  rw [infiniteAdeleInclusion_algebraMap, map_mul, hc.2]
  change (algebraMap k (InfiniteAdeleRing k) (IsCMField.complexConj k a)) * (c eI).1 = _
  rw [map_infiniteIdempotent_fst₂ c hc, mul_one]

include hc in
theorem sig_cont : Continuous (sig c) := continuous_snd.comp (hc.1.comp continuous_finiteAdeleInclusion)
include hc in
theorem tau_cont : Continuous (tau c) := continuous_fst.comp (hc.1.comp continuous_infiniteAdeleInclusion₂)

include hc in
theorem sig_sig (y : FiniteAdeleRing (𝓞 k) k) : sig c (sig c y) = y := by
  have := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer ((sig_cont c hc).comp (sig_cont c hc)) continuous_id
    (funext fun a => by
      simp only [Function.comp]
      rw [sig_alg c hc, sig_alg c hc, IsCMField.complexConj_apply_apply]
      rfl)
  exact congrFun this y

instance instT2Inf : T2Space (InfiniteAdeleRing k) :=
  inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))

include hc in
theorem tau_tau (x : InfiniteAdeleRing k) : tau c (tau c x) = x := by
  have := (InfiniteAdeleRing.denseRange_algebraMap k).equalizer ((tau_cont c hc).comp (tau_cont c hc)) continuous_id
    (funext fun a => by
      simp only [Function.comp]
      rw [tau_alg c hc, tau_alg c hc, IsCMField.complexConj_apply_apply]
      rfl)
  exact congrFun this x

include hc in
theorem c_eq (z : RamanujanSelberg.Ad k) : c z = inI (tau c z.1) + inF (sig c z.2) := by
  conv_lhs => rw [split_eq z]
  rw [map_add, map_infiniteAdeleInclusion c hc, map_finiteAdeleInclusion c hc]

include hc in
theorem c_invol (z : RamanujanSelberg.Ad k) : c (c z) = z := by
  rw [c_eq c hc z, map_add, map_infiniteAdeleInclusion c hc, map_finiteAdeleInclusion c hc, tau_tau c hc, sig_sig c hc]
  exact (split_eq z).symm

include hc in
theorem c_norm (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : ‖(c x).2 w‖ = ‖x.2 (conjOf w)‖ := by
  have h1 : (c x).2 = sig c x.2 := by
    rw [c_eq c hc x]
    change 0 + sig c x.2 = sig c x.2
    rw [zero_add]
  rw [h1]
  have := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (f := algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))
    (g := fun y : FiniteAdeleRing (𝓞 k) k => ‖sig c y w‖) (h := fun y : FiniteAdeleRing (𝓞 k) k => ‖y (conjOf w)‖)
    (continuous_norm.comp ((AutomorphicRepresentationsGL.ev_cont w).comp (sig_cont c hc)))
    (continuous_norm.comp (AutomorphicRepresentationsGL.ev_cont (conjOf w)))
    (funext fun a => by
      simp only [Function.comp]
      rw [sig_alg c hc]
      exact norm_conj_k w a)
  exact congrFun this x.2

end conj

theorem conjStd : ArtinGalois.AutomorphicHeckeAnalysis.ConjStd := fun _ _ _ c hc => ⟨c_invol c hc, c_norm c hc⟩

theorem sliceN_of (hB : ArtinGalois.AutomorphicHeckeAnalysis.SlLoc) (hCnt : ArtinGalois.AutomorphicHeckeAnalysis.SlCnt) (hD : ArtinGalois.AutomorphicHeckeAnalysis.SlSum) : ArtinGalois.SliceCentralCharacter.SliceN :=
  assemble (slMin_of conjStd) hB hCnt hD
end ArtinGaloisProofs.SliceMinorEstimates
