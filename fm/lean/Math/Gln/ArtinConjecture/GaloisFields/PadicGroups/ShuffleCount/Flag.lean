import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.OrbitFiltration
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev LeviIntegralPoints₃ LeviDoubleCoset hfn)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem levi_iwasawa_decomposition₂ {g : GL (Fin n) x.K} (hg : IsLev i g) :
    ∃ p : GL (Fin n) x.K × GL (Fin n) x.K, IsLev i p.1 ∧ p.1.val.BlockTriangular id ∧ p.2 ∈ IntegralLeviSubgroup i ∧ g = p.1 * p.2 := by
  obtain ⟨b, hb, hk⟩ := ArtinGaloisProofs.JacquetEigenFiniteDim.iwasawa g
  have hk' : b⁻¹ * g ∈ RamanujanSelberg.KO x.v n := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk
  have bb : BU i b := fun a c ha hc => hb (show c < a from Fin.lt_def.2 (by omega))
  obtain ⟨bl, z, hbl, eb, hent, -⟩ := lev_split bb
  have hub : bl.val.BlockTriangular id := fun a c hac => by
    by_cases hh : a.val < i ↔ c.val < i
    · rw [hent a c hh]; exact hb hac
    · exact hbl a c (by tauto)
  have hbu : BU i (b⁻¹ * g) := fun a c ha hc => by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    by_cases hd : d.val < i
    · rw [blockUpper_inv bb a d ha hd, zero_mul]
    · rw [hg d c (by simp [hd, hc]), mul_zero]
  obtain ⟨k, z', hk1, ek, -, hkO⟩ := lev_split hbu
  have el : g = bl * k * RamanujanSelberg.uni (cj k⁻¹ z + z') := by
    calc g = b * (b⁻¹ * g) := by group
      _ = bl * (RamanujanSelberg.uni z * k) * RamanujanSelberg.uni z' := by rw [ek, eb]; group
      _ = _ := by rw [blockUnipotent_mul_levi hk1, uni_add]; group
  have hl : IsLev i (RamanujanSelberg.uni (cj k⁻¹ z + z')) := by
    rw [show RamanujanSelberg.uni (cj k⁻¹ z + z') = (bl * k)⁻¹ * g by rw [el]; group]
    exact (TwoBlockLeviSubgroup i).mul_mem ((TwoBlockLeviSubgroup i).inv_mem ((TwoBlockLeviSubgroup i).mul_mem hbl hk1)) hg
  have e0 : cj k⁻¹ z + z' = 0 := funext fun p => by
    have := hl p.1.1 p.1.2 (by have := p.2; omega)
    rwa [uni_ent] at this
  rw [e0, uni_zero, mul_one] at el
  exact ⟨(bl, k), hbl, hub, hkO hk', el⟩

def leviIntegralScalar (C : Fin n → (x.Kˣ →* ℂˣ)) (χ : x.K →*₀ ℂ) (w : Shuffle₂ n i) (g : GL (Fin n) x.K) : ℂ :=
  if hg : IsLev i g then χ (secondBlockDet i (levi_iwasawa_decomposition₂ hg).choose.2) * DiagonalShuffleScalar C w (fun a => (levi_iwasawa_decomposition₂ hg).choose.1.val a a) else 0

theorem transversalIntegral_levi (h : Stab (PS C)) {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) (w : Shuffle₂ n i) (hv : Van i (wt w) f.1)
    {g : GL (Fin n) x.K} (hg : IsLev i g) : TransversalIntegral w (rr g f.1) = leviIntegralScalar C χ w g * TransversalIntegral w f.1 := by
  obtain ⟨hl, hu, hk, e⟩ := (levi_iwasawa_decomposition₂ hg).choose_spec
  rw [leviIntegralScalar, dif_pos hg]
  generalize (levi_iwasawa_decomposition₂ hg).choose.1 = b, (levi_iwasawa_decomposition₂ hg).choose.2 = k at hl hu hk e ⊢
  rw [e, map_mul, Module.End.mul_apply, rr_eq_character_smul_of_mem_Vx hf hk, map_smul, transversalIntegral_smul, transversalIntegral_borel h f.2 w hv hl hu, mul_assoc]

def nu (C : Fin n → (x.Kˣ →* ℂˣ)) (χ : x.K →*₀ ℂ) (w : Shuffle₂ n i) (l : Lev x n i) : ℂ :=
  ∑ δ ∈ (hfn l).2.toFinset, (((if δ.out ∈ LeviDoubleCoset l then 1 else 0 : ℤ)) : ℂ) *
    ((χ (secondBlockDet i δ.out.1))⁻¹ * leviIntegralScalar C χ w δ.out.1)

theorem mk_mem_jacquetEigenspaceRep (h : Stab (PS C)) {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) :
    (Submodule.Quotient.mk f : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) ∈ JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ :=
  Submodule.subset_span ⟨f, rfl, fun l hl => by
    rw [← Submodule.Quotient.mk_smul]
    exact congrArg _ (Subtype.ext (rr_eq_character_smul_of_mem_Vx hf hl))⟩

def OrbitFlag (h : Stab (PS C)) (χ : x.K →*₀ ℂ) (i r : ℕ) : Submodule ℂ (JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ) :=
  ((IntegralLeviEigenspace C i χ ⊓ VanishingBelowSubmodule C i r).map (UnipotentCoinvariantKernel (restrictedRightTranslation (PS C) h) i).mkQ).comap (JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ).subtype

theorem mem_orbitFlag_iff (h : Stab (PS C)) {r : ℕ} {y : JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ} :
    y ∈ OrbitFlag h χ i r ↔ ∃ f ∈ IntegralLeviEigenspace C i χ, Van i r f.1 ∧ Submodule.Quotient.mk f = y.1 :=
  ⟨fun ⟨f, ⟨h1, h2⟩, e⟩ => ⟨f, h1, h2, e⟩, fun ⟨f, h1, h2, e⟩ => ⟨f, ⟨h1, h2⟩, e⟩⟩

theorem exists_rep_leviHecke_transversalIntegral (h : Stab (PS C)) (l : Lev x n i) {r : ℕ} {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) (hv : Van i r f.1) :
    ∃ f' ∈ IntegralLeviEigenspace C i χ, Van i r f'.1 ∧
      (Submodule.Quotient.mk f' : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) = ArtinGaloisProofs.GenEigenPartAdditive.LeviHeckeOnJacquetModule (restrictedRightTranslation (PS C) h) χ l (Submodule.Quotient.mk f) ∧
      ∀ w : Shuffle₂ n i, wt w = r → TransversalIntegral w f'.1 = nu C χ w l * TransversalIntegral w f.1 := by
  let g : Lev x n i ⧸ LeviIntegralPoints₃ x n i → PS C := fun δ =>
    ((if δ.out ∈ LeviDoubleCoset l then 1 else 0 : ℤ) : ℂ) • (χ (secondBlockDet i δ.out.1))⁻¹ • restrictedRightTranslation (PS C) h δ.out.1 f
  let z : PS C := ∑ δ ∈ (hfn l).2.toFinset, g δ
  have hg : ∀ δ, Van i r (g δ).1 := fun δ =>
    (VanishingBelowSubmodule C i r).smul_mem _ ((VanishingBelowSubmodule C i r).smul_mem _ (show restrictedRightTranslation (PS C) h δ.out.1 f ∈ VanishingBelowSubmodule C i r from van_lev hv δ.out.2))
  have hz : z ∈ VanishingBelowSubmodule C i r := Submodule.sum_mem _ fun δ _ => hg δ
  have e : (Submodule.Quotient.mk z : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) =
      ArtinGaloisProofs.GenEigenPartAdditive.LeviHeckeOnJacquetModule (restrictedRightTranslation (PS C) h) χ l (Submodule.Quotient.mk f) := by
    rw [← Submodule.mkQ_apply, map_sum, ArtinGaloisProofs.GenEigenPartAdditive.LeviHeckeOnJacquetModule, ArtinGaloisProofs.JacquetOperatorsCommute.op, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [LinearMap.smul_apply, ArtinGaloisProofs.GenEigenPartAdditive.twistedLeviActionOnJacquet_apply, ArtinGaloisProofs.GenEigenPartAdditive.leviActionOnJacquetModule_mk, ← Int.cast_smul_eq_zsmul ℂ]
    simp only [g, map_smul, Submodule.mkQ_apply]
  have hy : (Submodule.Quotient.mk z : JacquetModuleOfRep (restrictedRightTranslation (PS C) h) i) ∈ JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ := by
    rw [e]; exact ArtinGaloisProofs.GenEigenPartAdditive.leviHeckeOnJacquetModule_mem l (mk_mem_jacquetEigenspaceRep h hf)
  obtain ⟨f', h1, h2, h3⟩ := exists_lift_jacquetEigenspace h hy
  refine ⟨f', h1, h3 r hz, h2.trans e, fun w hw => ?_⟩
  subst hw
  rw [transversalIntegral_eq_of_mk_eq h w (h3 _ hz) hz h2]
  have es : TransversalIntegral w z.1 = ∑ δ ∈ (hfn l).2.toFinset, TransversalIntegralLinearMap C w ⟨g δ, hg δ⟩ := by
    rw [← map_sum]
    show _ = TransversalIntegral w _
    simp only [z, AddSubmonoidClass.coe_finset_sum]
  rw [es, nu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  show TransversalIntegral w (_ • _ • rr δ.out.1 f.1) = _
  rw [transversalIntegral_smul, transversalIntegral_smul, transversalIntegral_levi h hf w hv δ.out.2]
  ring

theorem opE_mem_flag (h : Stab (PS C)) (r : ℕ) (l : Lev x n i) :
    ∀ y ∈ OrbitFlag h χ i r, ArtinGaloisProofs.GenEigenPartAdditive.opE (restrictedRightTranslation (PS C) h) χ l y ∈ OrbitFlag h χ i r := fun y hy => by
  obtain ⟨f, hf, hv, e⟩ := (mem_orbitFlag_iff h).1 hy
  obtain ⟨f', h1, h2, h3, -⟩ := exists_rep_leviHecke_transversalIntegral h l hf hv
  exact (mem_orbitFlag_iff h).2 ⟨f', h1, h2, h3.trans (by rw [e]; rfl)⟩

theorem flag_succ_le (h : Stab (PS C)) (r : ℕ) : OrbitFlag h χ i (r + 1) ≤ OrbitFlag h χ i r := fun y hy => by
  obtain ⟨f, hf, hv, e⟩ := (mem_orbitFlag_iff h).1 hy
  exact (mem_orbitFlag_iff h).2 ⟨f, hf, fun w hw l u hl => hv w (Nat.lt_succ_of_lt hw) l u hl, e⟩

theorem orbitFlag_zero (h : Stab (PS C)) : OrbitFlag h χ i 0 = ⊤ := eq_top_iff.2 fun y _ => by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ y.1
  obtain ⟨f, hf, e, -⟩ := exists_lift_jacquetEigenspace h (a := a) (by rw [ha]; exact y.2)
  exact (mem_orbitFlag_iff h).2 ⟨f, hf, fun w hw => absurd hw (Nat.not_lt_zero _), e.trans ha⟩

theorem flag_eq_bot_of_wt_lt (h : Stab (PS C)) {r : ℕ} (hr : ∀ w : Shuffle₂ n i, wt w < r) : OrbitFlag h χ i r = ⊥ := eq_bot_iff.2 fun y hy => by
  obtain ⟨f, _, hv, e⟩ := (mem_orbitFlag_iff h).1 hy
  have : f = 0 := Subtype.ext (van_all f.2 hr hv)
  exact (Submodule.mem_bot ℂ).2 (Subtype.ext (e.symm.trans (by rw [this]; rfl)))

abbrev AdmissibleShuffle (C : Fin n → (x.Kˣ →* ℂˣ)) (χ : x.K →*₀ ℂ) (i r : ℕ) : Type := {w : Shuffle₂ n i // wt w = r ∧ Adm C χ w}

theorem vr {r : ℕ} (w : AdmissibleShuffle C χ i r) {f : GL (Fin n) x.K → ℂ} (hv : Van i r f) : Van i (wt w.1) f := by
  rw [w.2.1]; exact hv

theorem vr' {r : ℕ} (w : AdmissibleShuffle C χ i r) {f : GL (Fin n) x.K → ℂ} (hv : Van i (wt w.1) f) : Van i r f := by
  rw [← w.2.1]; exact hv

def flagTransversalIntegral (h : Stab (PS C)) (r : ℕ) (y : OrbitFlag h χ i r) (w : AdmissibleShuffle C χ i r) : ℂ := TransversalIntegral w.1 ((mem_orbitFlag_iff h).1 y.2).choose.1

theorem flagTransversalIntegral_eq (h : Stab (PS C)) {r : ℕ} {y : OrbitFlag h χ i r} {f : PS C} (hv : Van i r f.1)
    (e : Submodule.Quotient.mk f = y.1.1) (w : AdmissibleShuffle C χ i r) : flagTransversalIntegral h r y w = TransversalIntegral w.1 f.1 := by
  obtain ⟨-, h2, h3⟩ := ((mem_orbitFlag_iff h).1 y.2).choose_spec
  exact transversalIntegral_eq_of_mk_eq h w.1 (vr w h2) (vr w hv) (h3.trans e.symm)

theorem flagTransversalIntegral_add (h : Stab (PS C)) (r : ℕ) (y y' : OrbitFlag h χ i r) (w : AdmissibleShuffle C χ i r) :
    flagTransversalIntegral h r (y + y') w = flagTransversalIntegral h r y w + flagTransversalIntegral h r y' w := by
  obtain ⟨a, -, h2, h3⟩ := (mem_orbitFlag_iff h).1 y.2
  obtain ⟨b, -, k2, k3⟩ := (mem_orbitFlag_iff h).1 y'.2
  rw [flagTransversalIntegral_eq h (f := a + b) ((VanishingBelowSubmodule C i r).add_mem (x := a) (y := b) h2 k2)
      (by rw [Submodule.Quotient.mk_add, h3, k3, Submodule.coe_add, Submodule.coe_add]),
    flagTransversalIntegral_eq h h2 h3, flagTransversalIntegral_eq h k2 k3, Submodule.coe_add, transversalIntegral_add a.2 b.2 w.1 (vr w h2) (vr w k2)]

theorem flagTransversalIntegral_smul (h : Stab (PS C)) (r : ℕ) (s : ℂ) (y : OrbitFlag h χ i r) (w : AdmissibleShuffle C χ i r) :
    flagTransversalIntegral h r (s • y) w = s * flagTransversalIntegral h r y w := by
  obtain ⟨a, -, h2, h3⟩ := (mem_orbitFlag_iff h).1 y.2
  rw [flagTransversalIntegral_eq h (f := s • a) ((VanishingBelowSubmodule C i r).smul_mem (x := a) s h2)
      (by rw [Submodule.Quotient.mk_smul, h3, SetLike.val_smul, SetLike.val_smul]),
    flagTransversalIntegral_eq h h2 h3, SetLike.val_smul, transversalIntegral_smul]

def phi (h : Stab (PS C)) (r : ℕ) : OrbitFlag h χ i r →ₗ[ℂ] (AdmissibleShuffle C χ i r → ℂ) where
  toFun := flagTransversalIntegral h r
  map_add' y y' := funext (flagTransversalIntegral_add h r y y')
  map_smul' s y := funext (flagTransversalIntegral_smul h r s y)

theorem phi_eq (h : Stab (PS C)) {r : ℕ} {y : OrbitFlag h χ i r} {f : PS C} (hv : Van i r f.1)
    (e : Submodule.Quotient.mk f = y.1.1) (w : AdmissibleShuffle C χ i r) : phi h r y w = TransversalIntegral w.1 f.1 := flagTransversalIntegral_eq h hv e w

theorem phi_surj (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (r : ℕ) :
    Function.Surjective (phi (χ := χ) (i := i) h r) := by
  intro v
  let e : AdmissibleShuffle C χ i r → OrbitFlag h χ i r := fun w =>
    ⟨⟨_, mk_mem_jacquetEigenspaceRep h (testFunction_mem_integralLeviEigenspace hχ hc w.2.2)⟩, (mem_orbitFlag_iff h).2 ⟨_, testFunction_mem_integralLeviEigenspace hχ hc w.2.2, vr' w (testFunction_vanishes_below_weight hχ hc w.1), rfl⟩⟩
  refine ⟨∑ w, v w • e w, funext fun w => ?_⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single w]
  · rw [map_smul, Pi.smul_apply, phi_eq h (vr' w (testFunction_vanishes_below_weight hχ hc w.1)) rfl, transversalIntegral_testFunction hχ hc w.2.2, smul_eq_mul, mul_one]
  · intro w' _ hne
    rw [map_smul, Pi.smul_apply, phi_eq h (vr' w' (testFunction_vanishes_below_weight hχ hc w'.1)) rfl]
    have : TransversalIntegral w.1 (fw C c ϖ χ w'.1) = 0 := by
      rw [TransversalIntegral, show (fun z => fw C c ϖ χ w'.1 (P0 w.1.1 * RamanujanSelberg.uni (ext w.1 z))) = fun _ => 0 from funext fun z => ?_,
        integral_zero]
      have := testFunction_eq_zero_of_wt_le_of_ne (C := C) hχ hc (w := w'.1) (w' := w.1) (le_of_eq (w.2.1.trans w'.2.1.symm))
        (fun e => hne (Subtype.ext e.symm)) (TwoBlockLeviSubgroup i).one_mem (ext w.1 z)
      rwa [mul_one] at this
    rw [this, smul_zero]
  · simp

theorem phi_ker (h : Stab (PS C)) (r : ℕ) :
    Function.Exact (Submodule.inclusion (flag_succ_le (χ := χ) (i := i) h r)) (phi h r) := fun y => by
  constructor
  · intro hy
    obtain ⟨f, hf, hv, e⟩ := (mem_orbitFlag_iff h).1 y.2
    obtain ⟨f', h1, h2, h3⟩ := avg h hf hv fun w hw => by
      by_cases ha : Adm C χ w
      · rw [← phi_eq h hv e ⟨w, hw, ha⟩, hy]; rfl
      · exact transversalIntegral_eq_zero_of_not_adm hf ha
    exact ⟨⟨y.1, (mem_orbitFlag_iff h).2 ⟨f', h1, h2, ((Submodule.Quotient.eq _).2 h3).trans e⟩⟩, Subtype.ext rfl⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨f, hf, hv, e⟩ := (mem_orbitFlag_iff h).1 z.2
    have hv' : Van i r f.1 := fun w hw l u hl => hv w (Nat.lt_succ_of_lt hw) l u hl
    funext w
    rw [phi_eq h hv' e]
    unfold TransversalIntegral
    rw [show (fun z => f.1 (P0 w.1.1 * RamanujanSelberg.uni (ext w.1 z))) = fun _ => 0 from funext fun z => ?_, integral_zero]
    · rfl
    · have := hv w.1 (by rw [w.2.1]; exact Nat.lt_succ_self r) 1 (ext w.1 z) (TwoBlockLeviSubgroup i).one_mem
      rwa [mul_one] at this

def opF (h : Stab (PS C)) (r : ℕ) (l : Lev x n i) : Module.End ℂ (OrbitFlag h χ i r) :=
  (ArtinGaloisProofs.GenEigenPartAdditive.opE (restrictedRightTranslation (PS C) h) χ l).restrict (opE_mem_flag h r l)

theorem phi_op (h : Stab (PS C)) (r : ℕ) (l : Lev x n i) (y : OrbitFlag h χ i r) :
    phi h r (opF h r l y) = fun w => nu C χ w.1 l * phi h r y w := funext fun w => by
  obtain ⟨f, hf, hv, e⟩ := (mem_orbitFlag_iff h).1 y.2
  obtain ⟨f', h1, h2, h3, h4⟩ := exists_rep_leviHecke_transversalIntegral h l hf hv
  rw [phi_eq h hv e, phi_eq h h2 (h3.trans (by rw [e]; rfl)), h4 w.1 w.2.1]

def diagonalOperator {W : Type} (a : W → ℂ) : Module.End ℂ (W → ℂ) where
  toFun v w := a w * v w
  map_add' u v := funext fun w => mul_add _ _ _
  map_smul' s v := funext fun w => mul_left_comm _ _ _

theorem diagonalOperator_apply {W : Type} (a v : W → ℂ) (w : W) : diagonalOperator a v w = a w * v w := rfl

theorem finrank_jointGenEigenspace_diagonal {ι W : Type} [Fintype ι] [Fintype W] (a : ι → W → ℂ) (e : ι → ℂ) :
    Module.finrank ℂ (ArtinGaloisProofs.GenEigenPartAdditive.gs (fun j => diagonalOperator (a j)) e Finset.univ) =
      Nat.card {w : W // ∀ j, a j w = e j} := by
  have hp : ∀ j m (v : W → ℂ) w, ((diagonalOperator (a j) - e j • 1) ^ m) v w =
      (a j w - e j) ^ m * v w := fun j m v w => by
    induction m generalizing v with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [diagonalOperator_apply]; ring
  have hm : ∀ v, v ∈ ArtinGaloisProofs.GenEigenPartAdditive.gs (fun j => diagonalOperator (a j)) e Finset.univ ↔
      ∀ w, (¬ ∀ j, a j w = e j) → v w = 0 := fun v => by
    rw [ArtinGaloisProofs.GenEigenPartAdditive.mem_jointGenEigenspace_iff]
    constructor
    · intro hv w hw
      obtain ⟨j, hj⟩ := not_forall.1 hw
      obtain ⟨m, hm⟩ := hv j (Finset.mem_univ j)
      have := congrFun hm w
      rw [hp] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (sub_ne_zero.2 hj))
    · intro hv j _
      refine ⟨1, funext fun w => ?_⟩
      rw [hp, pow_one, Pi.zero_apply]
      by_cases hw : ∀ j, a j w = e j
      · rw [hw j, sub_self, zero_mul]
      · rw [hv w hw, mul_zero]
  let E : ArtinGaloisProofs.GenEigenPartAdditive.gs (fun j => diagonalOperator (a j)) e Finset.univ ≃ₗ[ℂ]
      ({w : W // ∀ j, a j w = e j} → ℂ) :=
    { toFun := fun v w => v.1 w.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨fun w => if hw : ∀ j, a j w = e j then u ⟨w, hw⟩ else 0, (hm _).2 fun w hw => dif_neg hw⟩
      left_inv := fun v => Subtype.ext (funext fun w => by
        show (if hw : ∀ j, a j w = e j then v.1 w else 0) = v.1 w
        by_cases hw : ∀ j, a j w = e j
        · rw [dif_pos hw]
        · rw [dif_neg hw, (hm _).1 v.2 w hw])
      right_inv := fun u => funext fun w => by simp [w.2] }
  rw [E.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end ArtinGaloisProofs.ShuffleOrbitFiltration
