import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.IdeleDensity
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8B_cen
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def singleTerm₂ (v : RamanujanSelberg.Pl F) (y : v.adicCompletion F) : RamanujanSelberg.Ad F :=
  (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v y)

theorem val_scalarGL {A : Type} [CommRing A] (z : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) A).val = Matrix.diagonal fun _ => (z : A) := by
  show Matrix.diagonal _ = _
  congr 1
  funext a
  rw [if_pos a.2]

theorem mul_scalarMatrix_comm {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin n) A) : g * RamanujanSelberg.blockScalarDiagonal n z = RamanujanSelberg.blockScalarDiagonal n z * g := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_scalarGL]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem scalarGL_mul₃ {A : Type} [CommRing A] (z w : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal n (z * w) : GL (Fin n) A) = RamanujanSelberg.blockScalarDiagonal n z * RamanujanSelberg.blockScalarDiagonal n w := by
  apply Units.ext
  rw [Units.val_mul, val_scalarGL, val_scalarGL, val_scalarGL, Matrix.diagonal_mul_diagonal, Units.val_mul]

theorem scalarGL_one₂ {A : Type} [CommRing A] : (RamanujanSelberg.blockScalarDiagonal n (1 : Aˣ) : GL (Fin n) A) = 1 := by
  apply Units.ext
  rw [val_scalarGL, Units.val_one, Units.val_one, Matrix.diagonal_one]

theorem continuous_scalarGL : Continuous fun z : (RamanujanSelberg.Ad F)ˣ => (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G F n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun z : (RamanujanSelberg.Ad F)ˣ => (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G F n).val
    simp only [val_scalarGL]
    exact (continuous_pi fun _ => Units.continuous_val).matrix_diagonal
  · show Continuous fun z : (RamanujanSelberg.Ad F)ˣ =>
      Matrix.diagonal fun a : Fin n => if a.val < n then (↑z⁻¹ : RamanujanSelberg.Ad F) else 1
    refine (continuous_pi fun a => ?_).matrix_diagonal
    simp only [a.2, if_true]
    exact Units.continuous_coe_inv

theorem localEmbedding_scalarGL (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n x) = (RamanujanSelberg.blockScalarDiagonal n (loc v x) : RamanujanSelberg.G F n) := by
  apply Units.ext
  rw [val_scalarGL]
  ext i j
  rcases eq_or_ne i j with rfl | h
  · rw [Matrix.diagonal_apply_eq]
    refine ad_ext (fun w => ?_) fun u => ?_
    · show evF w ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i i +
        singleTerm₂ v ((Matrix.diagonal (fun a : Fin n => if a.val < n then (x : v.adicCompletion F) else 1) - 1) i i)) = _
      rw [Matrix.one_apply_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq, if_pos i.2, Matrix.one_apply_eq]
      show (1 : w.adicCompletion F) +
          RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v ((x : v.adicCompletion F) - 1) w =
        RestrictedProduct.mulSingle (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v (x : v.adicCompletion F) w
      by_cases hw : w = v
      · subst hw
        rw [RestrictedProduct.single_eq_same, RestrictedProduct.mulSingle_eq_same]
        ring
      · rw [RestrictedProduct.single_eq_of_ne _ _ hw, RestrictedProduct.mulSingle_eq_of_ne _ _ hw, add_zero]
    · show evI u ((1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i i) + 0 = (1 : u.Completion)
      rw [Matrix.one_apply_eq, map_one, add_zero]
  · rw [Matrix.diagonal_apply_ne _ h]
    show (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad F)) i j +
      singleTerm₂ v ((Matrix.diagonal (fun a : Fin n => if a.val < n then (x : v.adicCompletion F) else 1) - 1) i j) = 0
    rw [Matrix.one_apply_ne h, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h,
      sub_zero, singleTerm₂, RestrictedProduct.single_zero]
    exact zero_add _

theorem apply_dia_uniformizer_mul_of_satake {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a)
    (ϖ : (v.adicCompletion F)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) (g : RamanujanSelberg.G F n) :
    φ (RamanujanSelberg.blockScalarDiagonal n (loc v ϖ) * g) = a.prod * φ g := by
  have e := h.2.2 ϖ hϖ n le_rfl g
  set t : GL (Fin n) (v.adicCompletion F) := RamanujanSelberg.blockScalarDiagonal n ϖ with ht
  set t' : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n := (t : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) with ht'
  have horb : MulAction.orbit (RamanujanSelberg.KO v n) t' = {t'} := by
    apply Set.Subset.antisymm
    · rintro x ⟨c, rfl⟩
      show ((((c : GL (Fin n) (v.adicCompletion F)) * t : GL (Fin n) (v.adicCompletion F))) :
        GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n) = t'
      rw [ht', QuotientGroup.eq, ht, mul_scalarMatrix_comm, _root_.mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem c.2
    · exact Set.singleton_subset_iff.2 (MulAction.mem_orbit_self _)
  have hh : RamanujanSelberg.hecke v t φ g = φ (g * RamanujanSelberg.blockScalarDiagonal n (loc v ϖ)) := by
    rw [RamanujanSelberg.hecke, horb, finsum_mem_singleton]
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) t
    rw [ht', hc, map_mul, ← mul_assoc, h.2.1 _ c.2, ht, localEmbedding_scalarGL]
  rw [hh, mul_scalarMatrix_comm] at e
  rw [e]
  have hc := h.1
  subst hc
  simp [Multiset.esymm, Multiset.powersetCard_self]

def cc (φ : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) (z : (RamanujanSelberg.Ad F)ˣ) : ℂ := φ (RamanujanSelberg.blockScalarDiagonal n z * g) / φ g

variable {φ : RamanujanSelberg.G F n → ℂ}

theorem cc_spec (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z : (RamanujanSelberg.Ad F)ˣ) (g : RamanujanSelberg.G F n) :
    φ (RamanujanSelberg.blockScalarDiagonal n z * g) = cc φ g0 z * φ g := by
  obtain ⟨c, hc⟩ := h.cen z
  rw [cc, hc g0, mul_div_cancel_right₀ _ h0, hc g]

theorem cc_mul (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (z w : (RamanujanSelberg.Ad F)ˣ) :
    cc φ g0 (z * w) = cc φ g0 z * cc φ g0 w := by
  conv_lhs => rw [cc, scalarGL_mul₃, mul_assoc, cc_spec h h0 z, cc_spec h h0 w]
  rw [← mul_assoc, mul_div_cancel_right₀ _ h0]

theorem cc_one {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) : cc φ g0 (1 : (RamanujanSelberg.Ad F)ˣ) = 1 := by
  rw [cc, scalarGL_one₂, one_mul, div_self h0]

theorem centralCharacter_principal_eq_one (h : RamanujanSelberg.IsCuspForm φ) {g0 : RamanujanSelberg.G F n} (h0 : φ g0 ≠ 0) (γ : Fˣ) : cc φ g0 (principalIdeleHom γ) = 1 := by
  have e : (RamanujanSelberg.blockScalarDiagonal n (principalIdeleHom γ) : RamanujanSelberg.G F n) = GeneralLinearGroup.map (algebraMap F (RamanujanSelberg.Ad F)) (RamanujanSelberg.blockScalarDiagonal n γ) := by
    apply Units.ext
    rw [val_scalarGL]
    show _ = (RamanujanSelberg.blockScalarDiagonal n γ : GL (Fin n) F).val.map (algebraMap F (RamanujanSelberg.Ad F))
    rw [val_scalarGL, Matrix.diagonal_map (map_zero _)]
    rfl
  rw [cc, e, h.inv, div_self h0]

theorem cc_eq {ψ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hψ : RamanujanSelberg.IsCuspForm ψ) {g0 g1 : RamanujanSelberg.G F n}
    (h0 : φ g0 ≠ 0) (h1 : ψ g1 ≠ 0) (hex : ∀ᶠ u in cofinite, ∃ a, RamanujanSelberg.Sat u φ a ∧ RamanujanSelberg.Sat u ψ a) (z : (RamanujanSelberg.Ad F)ˣ) :
    cc φ g0 z = cc ψ g1 z := by
  let H : Subgroup (RamanujanSelberg.Ad F)ˣ :=
    { carrier := {z | cc φ g0 z = cc ψ g1 z}
      one_mem' := (cc_one h0).trans (cc_one h1).symm
      mul_mem' := fun {x y} hx hy => by
        show cc φ g0 (x * y) = cc ψ g1 (x * y)
        rw [cc_mul hφ h0, cc_mul hψ h1, show cc φ g0 x = cc ψ g1 x from hx, show cc φ g0 y = cc ψ g1 y from hy]
      inv_mem' := fun {x} hx => by
        have a := cc_mul hφ h0 x x⁻¹
        have b := cc_mul hψ h1 x x⁻¹
        rw [mul_inv_cancel, cc_one h0] at a
        rw [mul_inv_cancel, cc_one h1, ← show cc φ g0 x = cc ψ g1 x from hx] at b
        exact mul_left_cancel₀ (fun e => one_ne_zero (a.trans (by rw [e, zero_mul]))) (a.symm.trans b) }
  have hc : IsClosed (H : Set (RamanujanSelberg.Ad F)ˣ) :=
    isClosed_eq ((hφ.cont.comp (continuous_scalarGL.mul continuous_const)).div_const _)
      ((hψ.cont.comp (continuous_scalarGL.mul continuous_const)).div_const _)
  refine rigid H hc (fun γ => (centralCharacter_principal_eq_one hφ h0 γ).trans (centralCharacter_principal_eq_one hψ h1 γ).symm)
    (Filter.eventually_cofinite.1 hex).toFinset (fun v hv x => ?_) z
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
  obtain ⟨a, ha, hb⟩ := hv
  have hu : ∀ ϖ, RamanujanSelberg.Unif v ϖ → loc v ϖ ∈ H := fun ϖ hϖ => by
    show cc φ g0 (loc v ϖ) = cc ψ g1 (loc v ϖ)
    rw [cc, cc, apply_dia_uniformizer_mul_of_satake ha ϖ hϖ, apply_dia_uniformizer_mul_of_satake hb ϖ hϖ, mul_div_cancel_right₀ _ h0, mul_div_cancel_right₀ _ h1]
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds F n v).2.2.1
  have hx : Valued.v (x : v.adicCompletion F) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  obtain ⟨m, hm⟩ : ∃ m : ℤ, Valued.v (x : v.adicCompletion F) = WithZero.exp m :=
    ⟨_, (WithZero.exp_log hx).symm⟩
  have hu' : RamanujanSelberg.Unif v (ϖ ^ (m + 1) * x) := by
    show Valued.v ((ϖ ^ (m + 1) * x : (v.adicCompletion F)ˣ) : v.adicCompletion F) = _
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, show Valued.v ϖ.val = _ from hϖ, hm,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    congr 1
    rw [smul_eq_mul]
    ring
  have := H.mul_mem (H.inv_mem (H.zpow_mem (hu ϖ hϖ) (m + 1))) (hu _ hu')
  rwa [map_mul, map_zpow, inv_mul_cancel_left] at this

theorem sat_add {u : RamanujanSelberg.Pl F} {ψ χ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat u ψ a) (h' : RamanujanSelberg.Sat u χ a) :
    RamanujanSelberg.Sat u (ψ + χ) a := by
  refine ⟨h.1, fun k hk g => congrArg₂ (· + ·) (h.2.1 k hk g) (h'.2.1 k hk g), fun ϖ hϖ i hi g => ?_⟩
  simp only [RamanujanSelberg.hecke, Pi.add_apply]
  rw [finsum_mem_add_distrib ((RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds F n u).2.2.2 ϖ hϖ i hi).1]
  have e := h.2.2 ϖ hϖ i hi g
  have e' := h'.2.2 ϖ hϖ i hi g
  simp only [RamanujanSelberg.hecke] at e e'
  rw [e, e', mul_add]

theorem sat_smul {u : RamanujanSelberg.Pl F} {ψ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (c : ℂ) (h : RamanujanSelberg.Sat u ψ a) :
    RamanujanSelberg.Sat u (c • ψ) a := by
  refine ⟨h.1, fun k hk g => congrArg (c • ·) (h.2.1 k hk g), fun ϖ hϖ i hi g => ?_⟩
  have e := h.2.2 ϖ hϖ i hi g
  simp only [RamanujanSelberg.hecke] at e
  simp only [RamanujanSelberg.hecke, Pi.smul_apply, smul_eq_mul]
  rw [← mul_finsum_mem, e]
  ring

theorem sat_zero {u : RamanujanSelberg.Pl F} {a : Multiset ℂ} (h : a.card = n) : RamanujanSelberg.Sat u (0 : RamanujanSelberg.G F n → ℂ) a :=
  ⟨h, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp [RamanujanSelberg.hecke]⟩

theorem sat_unique {u : RamanujanSelberg.Pl F} {a b : Multiset ℂ} (h : φ ≠ 0) (ha : RamanujanSelberg.Sat u φ a) (hb : RamanujanSelberg.Sat u φ b) :
    a = b := by
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds F n u).2.2.1
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h
  have hq : 0 < RamanujanSelberg.q u :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero fun e => u.ne_bot (Ideal.absNorm_eq_zero_iff.1 e))
  refine RamanujanSelberg.HeckeCosetSatake.vieta (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have h2 : (√(RamanujanSelberg.q u) : ℂ) ^ (i * (n - i)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
  exact mul_left_cancel₀ h2 (mul_right_cancel₀ hg e)

theorem blk_integrable {i : ℕ} {ψ : RamanujanSelberg.G F n → ℂ} (hc : Continuous ψ) (hb : ∃ C, ∀ g, ‖ψ g‖ ≤ C)
    {μ : Measure (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F)} [μ.IsAddHaarMeasure] {D : Set (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F)}
    (hD : IsAddFundamentalDomain (RamanujanSelberg.UnipotentRadicalParametrization.PS F n i) D μ) (g : RamanujanSelberg.G F n) :
    Integrable (fun x => ψ (RamanujanSelberg.uni x * g)) (μ.restrict D) := by
  obtain ⟨-, p1, -⟩ := (RamanujanSelberg.sanDom F n i).2 μ μ D D hD hD
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using p1⟩
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound ((hc.comp (RamanujanSelberg.UnipotentRadicalParametrization.uni_cont.mul continuous_const)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun x => hC _)

end ArtinGaloisProofs.F8B_cen
