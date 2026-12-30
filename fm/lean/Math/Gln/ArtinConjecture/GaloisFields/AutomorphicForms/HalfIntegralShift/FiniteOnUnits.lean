import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeComplexConjugations
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.CentralCharacterValues
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Profinite
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NumberField.AdelicHaarMeasure
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix NumberField.InfinitePlace.Completion Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.Fam.F8B_hk2 (uF uC)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]

theorem cx (w : InfinitePlace K) : w.IsComplex := IsTotallyComplex.isComplex w

def ew (w : InfinitePlace K) : RamanujanSelberg.Ad K →+* ℂ :=
  (ringEquivComplexOfIsComplex (cx w)).toRingHom.comp
    ((Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) w).comp (RingHom.fst _ _))

def eu (w : InfinitePlace K) : (RamanujanSelberg.Ad K)ˣ →* ℂˣ := Units.map (ew w).toMonoidHom

theorem eu_algebraMap_eq_embedding (w : InfinitePlace K) (y : Kˣ) :
    (eu w (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) : ℂ) = w.embedding y := by
  show ringEquivComplexOfIsComplex (cx w) (algebraMap K w.Completion (y : K)) = _
  simp

def ph : ℂˣ →* Circle where
  toFun z := Circle.exp (Complex.arg z)
  map_one' := by simp
  map_mul' x y := by
    rw [← Circle.exp_add]
    exact Circle.ext (by
      rw [Circle.coe_exp, Circle.coe_exp]
      have h := Complex.arg_mul_coe_angle x.ne_zero y.ne_zero
      rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
      obtain ⟨m, hm⟩ := h
      rw [Units.val_mul, show Complex.arg ((x : ℂ) * y) = Complex.arg x + Complex.arg y + 2 * Real.pi * m by linarith]
      push_cast
      rw [add_mul _ _ Complex.I, Complex.exp_add, show 2 * (Real.pi : ℂ) * m * Complex.I = m * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one])

theorem complexPhase_val (z : ℂˣ) : (ph z : ℂ) = (z : ℂ) / (‖(z : ℂ)‖ : ℝ) := by
  rw [eq_div_iff (by simp), mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

def infinityTypeCharacter (k : InfinitePlace K → ℤ) : (RamanujanSelberg.Ad K)ˣ →* Circle :=
  ∏ w, (zpowGroupHom (k w)).comp (ph.comp (eu w))

theorem infinityTypeCharacter_val (k : InfinitePlace K → ℤ) (a : (RamanujanSelberg.Ad K)ˣ) : infinityTypeCharacter k a = ∏ w, (ph (eu w a)) ^ (k w) := by
  simp [infinityTypeCharacter, MonoidHom.finsetProd_apply]

theorem archimedeanIdele_val (w : InfinitePlace K) (z : ℂˣ) :
    ((uC w (cx w) z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1 ∧ ∀ w', ((uC w (cx w) z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w' =
      1 + Pi.single (M := fun w : InfinitePlace K => w.Completion) w ((ringEquivComplexOfIsComplex (cx w)).symm ((z : ℂ) - 1)) w' := by
  rw [uC, RamanujanSelberg.infinitePlaceEmbedding, ← ArtinGaloisProofs.HeckeCharacterOfForm.uu, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
  exact ⟨add_zero _, fun _ => rfl⟩

theorem split_inf (a : (RamanujanSelberg.Ad K)ˣ) (r : (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ)
    (h : ((Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR r : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = (a : RamanujanSelberg.Ad K).2) :
    a = (∏ w, uC w (cx w) (eu w a)) * Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR r := by
  have p1 : ∀ (s : Finset (InfinitePlace K)) (w' : InfinitePlace K),
      ((∏ w ∈ s, uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w' = if w' ∈ s then (a : RamanujanSelberg.Ad K).1 w' else 1 := by
    intro s w'
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, Units.val_mul]
      show ((uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w' * _ = _
      rw [(archimedeanIdele_val w _).2, ih]
      by_cases e : w' = w
      · subst e
        rw [Pi.single_eq_same, if_neg hw, mul_one, if_pos (Finset.mem_insert_self _ _), map_sub, map_one,
          add_sub_cancel]
        exact (ringEquivComplexOfIsComplex (cx w')).symm_apply_apply _
      · rw [Pi.single_eq_of_ne e, add_zero, one_mul]
        exact if_congr (by simp [e]) rfl rfl
  have p2 : ∀ s : Finset (InfinitePlace K),
      ((∏ w ∈ s, uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 = 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | insert w s hw ih =>
      rw [Finset.prod_insert hw, Units.val_mul]
      show ((uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 * _ = _
      rw [(archimedeanIdele_val w _).1, ih, one_mul]
  refine Units.ext (Prod.ext (funext fun w' => ?_) ?_) <;> rw [Units.val_mul]
  · show _ = ((∏ w, uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w' * 1
    rw [p1, mul_one, if_pos (Finset.mem_univ w')]
  · show _ = ((∏ w, uC w (cx w) (eu w a) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 * _
    rw [p2, one_mul]; exact h.symm

theorem half_exp {c : RamanujanSelberg.Form K} (hn : c.n = 1)
    (hr : ∀ τ : K →+* ℂ, ∃ l, RamanujanSelberg.HasInfinitesimalCharacter τ c.φ l ∧ ∀ z ∈ l, ∃ m : ℤ, z + ((1 / 2 : ℝ) : ℂ) = m) :
    ∃ χ : (RamanujanSelberg.Ad K)ˣ →* ℂ, ∃ k : InfinitePlace K → ℤ, (∀ w, Odd (k w)) ∧ (∀ z, ‖χ z‖ = 1) ∧ Continuous χ ∧
      (∀ y : Kˣ, χ (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) = 1) ∧
      ∀ w z, χ (uC w (cx w) z) = ((ph z ^ k w : Circle) : ℂ) := by
  obtain ⟨n, pos, φ, hc⟩ := c
  change n = 1 at hn
  subst hn
  open ArtinGaloisProofs.e_tw ArtinGaloisProofs.F8B_hecke in
  have hφc : ∀ g, φ g = φ 1 * chr hc (GeneralLinearGroup.det g) := fun g => by
    rw [chr_det, mul_div_cancel₀ _ (ArtinGaloisProofs.e_tw.chi_one hc)]
  have key : ∀ w : InfinitePlace K, ∃ k : ℤ, Odd k ∧ ∀ z, ArtinGaloisProofs.e_tw.chr hc (uC w (cx w) z) = ((ph z ^ k : Circle) : ℂ) := by
    intro w
    obtain ⟨l, hl, hm⟩ := hr w.embedding
    obtain ⟨l', hl', hm'⟩ := hr (ComplexEmbedding.conjugate w.embedding)
    have i1 := ArtinGaloisProofs.F8B_hecke.infAt_of (cx w) hl
    have i2 := ArtinGaloisProofs.F8B_hecke.infAt_conj (cx w) hl'
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 i1.1
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 i2.1
    obtain ⟨m, hm⟩ := hm a (Multiset.mem_singleton_self a)
    obtain ⟨m', hm'⟩ := hm' b (Multiset.mem_singleton_self b)
    obtain ⟨hre, h1, h2⟩ := ArtinGaloisProofs.F8B_hecke.place_exps _ _ _ hφc (ArtinGaloisProofs.e_tw.chr_norm hc) (ArtinGaloisProofs.e_tw.chi_one hc) i1 i2
    have ea : a = (m : ℂ) - 1 / 2 := by push_cast at hm; linear_combination hm
    have eb : b = (m' : ℂ) - 1 / 2 := by push_cast at hm'; linear_combination hm'
    have hab : b = -a := by
      have : ((m : ℝ) + m' - 1) = 0 := by
        rw [ea, eb] at hre
        simp at hre
        linarith
      rw [ea, eb]
      have h := congrArg (fun r : ℝ => (r : ℂ)) this
      push_cast at h
      linear_combination h
    refine ⟨2 * m - 1, ⟨m - 1, by ring⟩, fun z => ?_⟩
    have h1' := h1 (Real.log ‖(z : ℂ)‖)
    have h2' := h2 (Complex.arg z)
    simp only [ArtinGaloisProofs.F8B_hecke.fX] at h1' h2'
    rw [uC, ArtinGaloisProofs.F8B_hecke.k_split (RamanujanSelberg.blockScalarDiagonal 1 z : GL (Fin 1) ℂ), map_mul, map_mul, map_mul]
    simp only [show (RamanujanSelberg.blockScalarDiagonal 1 z : GL (Fin 1) ℂ).val 0 0 = (z : ℂ) from by simp [RamanujanSelberg.blockScalarDiagonal]]
    rw [h1', h2', hab, ea, Circle.coe_zpow]
    show _ = (Circle.exp (Complex.arg z) : ℂ) ^ (2 * m - 1)
    rw [Circle.coe_exp, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast; ring
  choose k hk using key
  refine ⟨ArtinGaloisProofs.e_tw.chr hc, k, fun w => (hk w).1, ArtinGaloisProofs.e_tw.chr_norm hc, ?_, ArtinGaloisProofs.e_tw.chr_rat hc, fun w => (hk w).2⟩
  show Continuous fun d => φ (RamanujanSelberg.blockScalarDiagonal 1 d) / φ 1
  exact (hc.cont.comp (ArtinGaloisProofs.HeckeCharacterOfForm.continuous_diagonalUnit)).div_const _

theorem infinityTypeCharacter_fin {χ : (RamanujanSelberg.Ad K)ˣ →* ℂ} {k : InfinitePlace K → ℤ} (hn : ∀ z, ‖χ z‖ = 1) (hc : Continuous χ)
    (hq : ∀ y : Kˣ, χ (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) = 1)
    (hk : ∀ w z, χ (uC w (cx w) z) = ((ph z ^ k w : Circle) : ℂ)) (y : Kˣ) (r : (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ)
    (hr : ((Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR r : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2 =
      ((Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2) :
    ∃ M : ℕ, 0 < M ∧ infinityTypeCharacter k (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) ^ M = 1 := by
  let g : (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ →* ℂ := χ.comp (Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR)
  have gc : Continuous g := hc.comp (Continuous.units_map _ ArtinGaloisProofs.HeckeCharacterOfForm.inR_cont)
  have : TotallyDisconnectedSpace (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ :=
    ⟨fun t _ ht x hx y hy => Units.ext
      ((TotallyDisconnectedSpace.isTotallyDisconnected_univ (α := ArtinGaloisProofs.HeckeCharacterOfForm.R K)) _ (Set.subset_univ _)
        (ht.image _ Units.continuous_val.continuousOn) (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))⟩
  obtain ⟨W, hW, h1W, hsub⟩ := compact_exists_isClopen_in_isOpen (Metric.isOpen_ball.preimage gc)
    (show (1 : (ArtinGaloisProofs.HeckeCharacterOfForm.R K)ˣ) ∈ g ⁻¹' Metric.ball 1 (1 / 2) by simp)
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hW h1W
  have : H.toSubgroup.FiniteIndex := H.toSubgroup.finiteIndex_of_finite_quotient
  refine ⟨H.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, ?_⟩
  have hmem : r ^ H.toSubgroup.index ∈ H.toSubgroup := H.toSubgroup.pow_index_mem r
  have g1 : g (r ^ H.toSubgroup.index) = 1 := ArtinGaloisProofs.HeckeCharacterOfForm.nss fun j => by
    have h := hsub (hH (H.toSubgroup.pow_mem hmem j))
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, map_pow] at h
    exact h
  have e := hq y
  rw [split_inf _ r hr, map_mul, map_prod] at e
  refine Circle.ext ?_
  rw [infinityTypeCharacter_val, Circle.coe_pow, Circle.coe_one, show ((∏ w, ph (eu w _) ^ k w : Circle) : ℂ) = _ from map_prod Circle.coeHom _ _]
  have g1' : χ (Units.map ArtinGaloisProofs.HeckeCharacterOfForm.inR r) ^ H.toSubgroup.index = 1 := by
    rw [← map_pow, ← map_pow]; exact g1
  have e' := congrArg (· ^ H.toSubgroup.index) e
  simp only [mul_pow, g1', mul_one, one_pow, hk] at e'
  exact e'

end ArtinGaloisProofs.HalfIntegralShiftReduction
