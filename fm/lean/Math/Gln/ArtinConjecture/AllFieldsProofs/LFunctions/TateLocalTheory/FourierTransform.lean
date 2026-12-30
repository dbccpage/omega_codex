import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.MeanInvariance
import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.AdditiveCharacter
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Matrix
open scoped Classical
open ArtinAllFieldsProofs.Z (mean nrm localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}


theorem localAdditiveCharacter_eq_of_near (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : ∃ m : K, m ≠ 0 ∧ ∀ (x : w.adicCompletion K) (a : K),
    Valued.v (x - algebraMap K _ a) ≤ w.valuation K m →
      localAdditiveCharacter w x = ArtinSoluble.Z.K.psi K (ArtinSoluble.Z.K.idem {w} * algebraMap K _ a) := by
  obtain ⟨m, hm, h⟩ := ArtinAllFieldsLemmas.AdelicAdditiveCharacter₂.exists_small (K := K) w
  refine ⟨m, hm, fun x a ha => ?_⟩
  have hd : DenseRange (algebraMap K (w.adicCompletion K)) := w.denseRange_algebraMap K
  have : ((𝓝 x).comap (algebraMap K (w.adicCompletion K))).NeBot :=
    comap_neBot fun t ht => by
      obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.1 ht
      obtain ⟨b, hb⟩ := hd.exists_mem_open ho ⟨x, hx⟩
      exact ⟨b, hU hb⟩
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  have hV : ∀ᶠ z in 𝓝 x, Valued.v (x - z) ≤ w.valuation K m :=
    ((ArtinSoluble.Z.K.Ad.isClopen_v w hm).2.preimage (continuous_sub_left x)).mem_nhds (by simp)
  filter_upwards [hV.comap (algebraMap K (w.adicCompletion K))] with y hy
  have hd : w.valuation K (y - a) ≤ w.valuation K m := by
    rw [← ArtinSoluble.Z.K.Ad.v_alg, map_sub]
    have := Valuation.map_sub_le Valued.v ha hy
    rwa [sub_sub_sub_cancel_left] at this
  have e := h (y - a) hd
  rw [map_sub, mul_sub, AddChar.map_sub_eq_div] at e
  exact eq_of_div_eq_one e

theorem localAdditiveCharacter_add (x y : (w.adicCompletion K)) : localAdditiveCharacter w (x + y) = localAdditiveCharacter w x * localAdditiveCharacter w y := by
  obtain ⟨m, hm, h⟩ := localAdditiveCharacter_eq_of_near w
  obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.approx_loc x hm
  obtain ⟨b, hb⟩ := ArtinSoluble.Z.K.Ad.approx_loc y hm
  rw [h x a ha, h y b hb, h (x + y) (a + b) ?_, map_add, mul_add, AddChar.map_add_eq_mul]
  rw [map_add, add_sub_add_comm]
  exact Valuation.map_add_le _ ha hb

theorem localAdditiveCharacter_zero : localAdditiveCharacter w 0 = 1 := by
  obtain ⟨m, -, h⟩ := localAdditiveCharacter_eq_of_near w
  rw [h 0 0 (by simp)]; simp

theorem localAdditiveCharacter_ne_zero (x : (w.adicCompletion K)) : localAdditiveCharacter w x ≠ 0 := fun h => by
  have := localAdditiveCharacter_add (w := w) x (-x)
  rw [add_neg_cancel, localAdditiveCharacter_zero, h, zero_mul] at this
  exact one_ne_zero this

theorem localAdditiveCharacter_nontrivial (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : ∃ x, localAdditiveCharacter w x ≠ 1 := by
  by_contra! h
  obtain ⟨m, -, hn⟩ := localAdditiveCharacter_eq_of_near w
  have all : ∀ z, ArtinSoluble.Z.K.psi K (ArtinSoluble.Z.K.idem {w} * z) = 1 :=
    isClosed_property ArtinSoluble.Z.K.Ad.denseRange_algebraMap
      (isClosed_eq (ArtinSoluble.Z.K.Ad.continuous_psi.comp (continuous_const_mul _)) continuous_const)
      fun a => by rw [← hn (algebraMap K _ a) a (by simp)]; exact h _
  let T : AddSubgroup (Unit → ArtinSoluble.Z.K.Af K) :=
    (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).toAddSubgroup.comap (Pi.evalAddMonoidHom (fun _ => ArtinSoluble.Z.K.Af K) ())
  have e : (T : Set (Unit → ArtinSoluble.Z.K.Af K)) = (fun u => u ()) ⁻¹' (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K : Set (ArtinSoluble.Z.K.Af K)) := rfl
  have ho : IsOpen (T : Set (Unit → ArtinSoluble.Z.K.Af K)) := by
    rw [e]; exact (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂ (k := K)).preimage (continuous_apply (A := fun _ : Unit => ArtinSoluble.Z.K.Af K) ())
  have hc : IsCompact (T : Set (Unit → ArtinSoluble.Z.K.Af K)) := by
    rw [e]; exact (Homeomorph.funUnique Unit (ArtinSoluble.Z.K.Af K)).isCompact_preimage.2 ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have hT := (ArtinSoluble.Z.K.Ad.perp T hc ho).2.2 (fun _ => ArtinSoluble.Z.K.idem {w} * algebraMap K _ π⁻¹) fun u _ => by
    rw [show u ⬝ᵥ (fun _ : Unit => ArtinSoluble.Z.K.idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) π⁻¹)
      = ArtinSoluble.Z.K.idem {w} * (u () * algebraMap K (ArtinSoluble.Z.K.Af K) π⁻¹) by simp [dotProduct]; ring]
    exact all _
  have hv : ArtinSoluble.Z.K.Ad.val w (ArtinSoluble.Z.K.idem {w} * algebraMap K (ArtinSoluble.Z.K.Af K) π⁻¹) ≤ 1 := hT w
  rw [map_mul, ArtinSoluble.Z.K.Ad.val_alg, ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem, if_pos (Set.mem_singleton w), map_one, one_mul, map_inv₀, hπ,
    ← exp_neg, ← exp_zero, exp_le_exp] at hv
  omega

theorem exists_cond (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : ∃ d : ℤ, (∀ x ∈ B w d, localAdditiveCharacter w x = 1) ∧ ∃ x ∈ B w (d - 1), localAdditiveCharacter w x ≠ 1 := by
  obtain ⟨x, hx⟩ := localAdditiveCharacter_nontrivial w
  obtain ⟨N, hN⟩ := exists_mem_B x
  obtain ⟨m, hm, hn⟩ := localAdditiveCharacter_eq_of_near w
  obtain ⟨k, hk⟩ := exists_v (w := w) ((map_ne_zero (algebraMap K (w.adicCompletion K))).2 hm)
  have hP : ∀ x ∈ B w k, localAdditiveCharacter w x = 1 := fun x h => by
    rw [hn x 0 (by rw [map_zero, sub_zero, ← ArtinSoluble.Z.K.Ad.v_alg, hk]; exact h)]
    simp
  obtain ⟨d, hd, least⟩ := Int.exists_least_of_bdd (P := fun n => ∀ x ∈ B w n, localAdditiveCharacter w x = 1)
    ⟨N, fun z hz => by
      by_contra h
      exact hx (hz x (B_mono (le_of_not_ge h) hN))⟩ ⟨k, hP⟩
  refine ⟨d, hd, ?_⟩
  by_contra! h
  have := least (d - 1) h
  omega

theorem inv_psi {d : ℤ} (hd : ∀ x ∈ B w d, localAdditiveCharacter w x = 1) {u : (w.adicCompletion K)} {j : ℤ} (hu : u ∈ B w j) :
    Inv (d - j) (fun x => localAdditiveCharacter w (u * x)) := fun x y hy => by
  simp only [mul_add, localAdditiveCharacter_add, hd _ (by simpa using B_mul hu hy), mul_one]

theorem sc_psi {f : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (u : (w.adicCompletion K)) : IsSchwartzWithLevels (fun x => f x * localAdditiveCharacter w (u * x)) := by
  obtain ⟨d, hd, -⟩ := exists_cond w
  obtain ⟨j, hj⟩ := exists_mem_B u
  exact hf.mul_inv_fun (inv_psi hd hj)

theorem mean_psi {d : ℤ} (hd : ∀ x ∈ B w d, localAdditiveCharacter w x = 1) (hd' : ∃ x ∈ B w (d - 1), localAdditiveCharacter w x ≠ 1) (k : ℤ) (u : (w.adicCompletion K)) :
    mean w (fun x => e w 0 k x * localAdditiveCharacter w (u * x)) = vol w k * e w 0 (d - k) u := by
  by_cases hu : u ∈ B w (d - k)
  · rw [e, if_pos (by simpa using hu), mul_one, vol]
    congr 1; funext x
    by_cases hx : x ∈ B w k
    · rw [hd (u * x) (by simpa using B_mul hu hx), mul_one]
    · simp [e, hx]
  · rw [e, if_neg (by simpa using hu), mul_zero]
    have u0 : u ≠ 0 := fun h => hu (h ▸ zero_mem _)
    obtain ⟨j, hj⟩ := exists_v u0
    have hjk : j < d - k := lt_of_not_ge fun h => hu (B_mono h hj.le)
    obtain ⟨y, hy, hy1⟩ := hd'
    have hk : u⁻¹ * y ∈ B w k := by
      have hz := (mem_B_iff_mul (x := u⁻¹ * y) hj).1 (by rwa [mul_inv_cancel_left₀ u0])
      exact B_mono (by omega) hz
    have hs := sc_psi (sc_e (w := w) 0 k) u
    have h2 := mean_shift (u⁻¹ * y) hs
    have e2 : (fun x => e w 0 k (x + u⁻¹ * y) * localAdditiveCharacter w (u * (x + u⁻¹ * y)))
        = localAdditiveCharacter w y • fun x => e w 0 k x * localAdditiveCharacter w (u * x) := by
      funext x
      simp only [inv_e 0 k x _ hk, Pi.smul_apply, smul_eq_mul, mul_add, localAdditiveCharacter_add, mul_inv_cancel_left₀ u0]
      ring
    rw [e2, mean_smul _ hs] at h2
    by_contra hne
    exact hy1 (mul_right_cancel₀ hne (h2.trans (one_mul _).symm))

def sd (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : ℂ := (ArtinSoluble.X.Katz.selfDual (K := K) {w} : ℂ)

theorem sd_ne (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : sd w ≠ 0 := by
  rw [sd, Complex.ofReal_ne_zero, ArtinSoluble.X.Katz.selfDual, finprod_mem_singleton]
  refine inv_ne_zero (Real.sqrt_ne_zero'.2 (pow_pos ?_ _))
  exact_mod_cast zero_lt_one.trans (nrm_one_lt (w := w))

theorem fourier_e {d : ℤ} (hd : ∀ x ∈ B w d, localAdditiveCharacter w x = 1) (hd' : ∃ x ∈ B w (d - 1), localAdditiveCharacter w x ≠ 1) (a : (w.adicCompletion K)) (k : ℤ) :
    ArtinAllFieldsProofs.Z.fourier w (e w a k) = fun u => sd w * vol w k * (e w 0 (d - k) u * localAdditiveCharacter w (a * u)) := by
  funext u
  have hs := sc_psi (sc_e (w := w) a k) u
  have e2 : (fun x => e w a k (x + a) * localAdditiveCharacter w (u * (x + a)))
      = localAdditiveCharacter w (u * a) • fun x => e w 0 k x * localAdditiveCharacter w (u * x) := by
    funext x
    simp only [e, add_sub_cancel_right, sub_zero, Pi.smul_apply, smul_eq_mul, mul_add, localAdditiveCharacter_add]
    ring
  rw [ArtinAllFieldsProofs.Z.fourier, ← mean_shift a hs, e2, mean_smul _ (sc_psi (sc_e 0 k) u), mean_psi hd hd', mul_comm a u, sd]
  ring

theorem fourier_add {f g : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (hg : IsSchwartzWithLevels g) :
    ArtinAllFieldsProofs.Z.fourier w (f + g) = ArtinAllFieldsProofs.Z.fourier w f + ArtinAllFieldsProofs.Z.fourier w g := by
  funext u
  simp only [ArtinAllFieldsProofs.Z.fourier, Pi.add_apply, ← mul_add]
  rw [← mean_add (sc_psi hf u) (sc_psi hg u)]
  congr 2; funext x; simp [add_mul]

theorem fourier_smul {f : (w.adicCompletion K) → ℂ} (a : ℂ) (hf : IsSchwartzWithLevels f) : ArtinAllFieldsProofs.Z.fourier w (a • f) = a • ArtinAllFieldsProofs.Z.fourier w f := by
  funext u
  simp only [ArtinAllFieldsProofs.Z.fourier, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm, ← mean_smul a (sc_psi hf u)]
  congr 2; funext x; simp [mul_assoc]

variable (c : (HeightOneSpectrum.adicCompletion K w)ˣ →* ℂˣ)

theorem quasiCharacterFun_zero : quasiCharacterFun c (0 : (w.adicCompletion K)) = 0 := dif_pos rfl

theorem cfun_ne_zero {x : (w.adicCompletion K)} (h : x ≠ 0) : quasiCharacterFun c x ≠ 0 := by rw [quasiCharacterFun, dif_neg h]; exact Units.ne_zero _

theorem quasiCharacterFun_mul (x y : (w.adicCompletion K)) : quasiCharacterFun c (x * y) = quasiCharacterFun c x * quasiCharacterFun c y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [quasiCharacterFun_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [quasiCharacterFun_zero]
  rw [quasiCharacterFun, quasiCharacterFun, quasiCharacterFun, dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, ← Units.val_mul, ← map_mul]
  congr 2; ext; rfl

theorem quasiCharacterFun_inv (x : (w.adicCompletion K)) : (quasiCharacterFun c x)⁻¹ = quasiCharacterFun c⁻¹ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [quasiCharacterFun_zero]
  · rw [quasiCharacterFun, quasiCharacterFun, dif_neg hx, dif_neg hx]; simp

theorem quasiCharacterFun_eq_inv_inv {x : (w.adicCompletion K)} (hx : x ≠ 0) : quasiCharacterFun c x = (quasiCharacterFun c x⁻¹)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← quasiCharacterFun_mul, mul_inv_cancel₀ hx, quasiCharacterFun, dif_neg one_ne_zero]
  simp

theorem exists_level (hc : IsLocallyConstant c) : ∃ M : ℤ, 1 ≤ M ∧ ∀ y ∈ B w M, quasiCharacterFun c (1 + y) = 1 := by
  have ho : IsOpen (Units.val '' {u : ((w.adicCompletion K))ˣ | c u = 1}) := Units.isOpenMap_val _ (hc.isOpen_fiber 1)
  have hn : (fun y : (w.adicCompletion K) => 1 + y) ⁻¹' (Units.val '' {u : ((w.adicCompletion K))ˣ | c u = 1}) ∈ 𝓝 (0 : (w.adicCompletion K)) :=
    (ho.preimage (continuous_const_add 1)).mem_nhds ⟨1, map_one c, by simp⟩
  obtain ⟨n, hn⟩ := exists_B_subset hn
  refine ⟨max n 1, le_max_right _ _, fun y hy => ?_⟩
  obtain ⟨u, hu, e⟩ := hn (B_mono (le_max_left _ _) hy)
  rw [quasiCharacterFun, dif_neg (fun h => u.ne_zero (e.trans h)), show Units.mk0 (1 + y) _ = u from Units.ext e.symm, show c u = 1 from hu]
  rfl

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation
