import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Heat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Integration
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.FrameCocycle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries MumfordTateTateForms.LG Family Holomorphic

variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] [FiniteDimensional ℚ K₀]
  {Φ : Raw K₀ n g} (hΦ : Φ.Fam l) {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {z : Fin n → ℂ}

theorem const_mem_regular (c : IntegersAwayFrom₂ K₀ Φ.b) : const hΦ c ∈ regular hΦ :=
  ofReg_mem (hΦ := hΦ) (algebraMap _ _ c)

theorem exists_half : ∃ w ∈ regular hΦ, w * 2 = 1 := by
  obtain ⟨k, hk⟩ := dvd_of_mul_right_dvd hΦ.b_dvd.2.2
  refine ⟨const hΦ (Φ.b : ℂ)⁻¹ * k, mul_mem
    (const_mem_regular hΦ ⟨_, Subring.subset_closure (.inl rfl)⟩) (natCast_mem _ k), ext_value fun y => ?_⟩
  simp only [map_mul, value_const, map_natCast, map_ofNat, map_one, mul_assoc]
  rw [inv_mul_eq_one₀ (Nat.cast_ne_zero.2 hΦ.b_dvd.2.1), hk, Nat.cast_mul, mul_comm, Nat.cast_ofNat]

theorem exists_isFlatFrame (hE : Φ.E = riemannForm ℤ g) (hr : IsParameterSystem Φ r) (hz : z ∈ Φ.T) :
    ∃ (S : ThetaSystem (Holomorphic hΦ) Φ.ι g) (F U : _), S.HasLaw (regular hΦ) F U ∧
      (∀ y : Φ.T, SpecialisesTo Φ r y S (value hΦ y)) ∧
      IsFlatFrame F (frame hΦ z) (regular hΦ) (Holomorphic.deriv hΦ) U := by
  choose θ hθ hH using exists_theta hΦ
  let S : ThetaSystem (Holomorphic hΦ) Φ.ι g := ⟨θ, fun j i => const hΦ (r j i)⟩
  have hS (y : Φ.T) : SpecialisesTo Φ r y S (value hΦ y) := ⟨y.2, (hθ · y), fun _ _ => rfl⟩
  obtain ⟨F, U, L⟩ := exists_hasLaw hΦ hr (ofReg hΦ) ofReg_mem (fun _ _ => ext_value) value_ofReg hS
  have hJ := frame_symplectic hΦ hE hz
  have H (ν) : SolvesHeat (Holomorphic.deriv hΦ ν) ((connection hΦ ν).map (ofReg hΦ)) (regular hΦ) S :=
    ⟨exists_half hΦ, isHamiltonian_of_symplectic _ hJ (deriv_frame hΦ ν), fun _ _ => ofReg_mem _,
      fun _ _ => const_mem_regular hΦ _, fun _ _ => Holomorphic.deriv_const .., (hH · ν)⟩
  exact ⟨S, F, U, L, hS, L.isOver, L.hasCoeffsIn, fun ν => (H ν).mapDeriv_coordinate L, hJ,
    fun ν => ⟨_, deriv_frame hΦ ν, (H ν).mapDeriv_quasiLog L⟩⟩

theorem isTaylorMap [Fact l.Prime] (hz : IsIntegralPoint Φ ι z) :
    IsTaylorMap (regular hΦ) (Holomorphic.deriv hΦ) (ι.comp (value hΦ ⟨z, hz.mem⟩))
      ((map ι).comp (taylor hΦ ⟨z, hz.mem⟩)) where
  constantCoeff_eq _ := congrArg ι (constantCoeff_taylor _)
  map_deriv _ _ := by simp only [RingHom.comp_apply, taylor_deriv, map_pderiv_eq]
  deriv_mem ν _ := deriv_mem ν
  boundedBy _ := norm_coeff_taylor_le hz

omit [FiniteDimensional ℚ K₀] in
theorem map_frame_eq_one (hz : z ∈ Φ.T) : (frame hΦ z).map (ι.comp (value hΦ ⟨z, hz⟩)) = 1 := by
  rw [RingHom.coe_comp, ← Matrix.map_map, map_frame_self, Matrix.map_one _ ι.map_zero ι.map_one]

end Transport
open MvPowerSeries MumfordTateTateForms.LG Transport Holomorphic

variable (p : ℕ) [Fact p.Prime]

theorem horizontal : Horizontal p := by
  intro K₀ n g Φ ι r z Z G y F₀ U₀ F₁ U₁ hy M₀ M₁
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  have := G.std.fin
  have hz := G.integral
  obtain ⟨S, F, U, L, hS, hJ⟩ := exists_isFlatFrame hΦ G.std.E_eq G.parameters hz.mem
  obtain ⟨hU₀, hL₀, -⟩ := M₀.eq_map G (hS ⟨z, hz.mem⟩) L
  obtain ⟨hU₁, hL₁, -⟩ := M₁.eq_map (G.of_inDisc hy) (hS ⟨y, hy.1⟩) L
  obtain rfl := funext hU₀
  obtain rfl := funext hU₁
  obtain ⟨ρ, h1, hρ⟩ := G.exists_radius hy
  refine ⟨⟨ρ, h1, fun i => ⟨fun m => ?_, hJ.isAnalyticElement_coordinate (isTaylorMap hΦ hz)
    (norm_sub_lt_one hy) (fun _ => hasSum_taylor hz hy) i⟩⟩, fun ⟨k, hk⟩ => ⟨?_, fun i => ?_⟩⟩
  · obtain ⟨f, hf, e⟩ := exists_reg (L.hasCoeffsIn i m)
    have e (y : Φ.T) : value hΦ y (coeff m (U i)) = f y := (congrFun e y).symm
    simpa only [map_sub, coeff_map, RingHom.comp_apply, e] using hρ f hf
  · exact LevelRing.C.frameMatrix_isSymplectic hΦ (fun _ => legendre hΦ G.std.E_eq) hz.mem
      ⟨hz.not_dvd, hz.norm_y, hz.norm_d, k, hk⟩ (norm_sub_lt_one hy)
  · have h := hJ.isAnalyticElement_quasiLog (e' := .comp (ι : ℂ →+* ℂ_[p]) (value hΦ ⟨y, hy.1⟩))
      (isTaylorMap hΦ hz) (norm_sub_lt_one hy) (fun _ => hasSum_taylor hz hy)
      (map_frame_eq_one hΦ hz.mem) (k := k)
    simp only [RingHom.comp_apply, taylor_frame, ← hL₀, ← hL₁] at h
    exact h hk i

theorem taylorClasses : TaylorClasses p := by
  intro K₀ n g Φ ι r z Z G F₀ U₀ d i M₀
  obtain ⟨l, hl, hΦ⟩ := G.fam
  have := Fact.mk hl
  have := G.std.fin
  have hz := G.integral
  have hT := isTaylorMap hΦ hz
  obtain ⟨S, F, U, L, hS, hJ⟩ := exists_isFlatFrame hΦ G.std.E_eq G.parameters hz.mem
  obtain ⟨hU₀, hL₀, hF₀⟩ := M₀.eq_map G (hS ⟨z, hz.mem⟩) L
  obtain rfl := funext hU₀
  refine ⟨_, (hJ.isRegularSeries_defect hT (map_frame_eq_one hΦ hz.mem) i d).neg, ?_⟩
  simp only [coeff_defect, RingHom.comp_apply, taylor_frame, coeff_map, ← hL₀, sub_neg_eq_add,
    add_sub_cancel, pderiv_coeff_expansion]
  exact ⟨fun a => hT.boundedBy_expansion (L.isOver.pderiv_mem i a) d,
    hT.boundedBy_coboundary L.isOver hF₀ i d⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison
