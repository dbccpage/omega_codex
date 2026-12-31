import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Reciprocity
import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.FiniteOrderCharacters
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.GaloisSideReciprocity
open CharactersWithLocalConditions
variable {F : Type} [Field F] [NumberField F] (k : Fld) [NumberField k] (s : k ≃+* F)

def alg : Algebra F Qb := ((k.val : k →+* Qb).comp (s.symm : F →+* k)).toAlgebra

theorem tower : letI := alg k s; IsScalarTower ℚ F Qb := by
  letI := alg k s
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)

theorem galQ : letI := alg k s; IsGalois F Qb := by
  letI := alg k s
  haveI := tower k s
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, this⟩
  exact inferInstance

def phi : letI := alg k s; Gal(Qb/F) ≃* Gal k := by
  letI := alg k s
  exact
  { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => by
      have := σ.commutes (s x)
      change σ ((s.symm (s x) : k) : Qb) = ((s.symm (s x) : k) : Qb) at this
      simpa using this⟩
    invFun := fun g => { g.1 with commutes' := fun a => (IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ (s.symm a).2 }
    left_inv := fun σ => AlgEquiv.ext fun _ => rfl
    right_inv := fun g => Subtype.ext (AlgEquiv.ext fun _ => rfl)
    map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }

theorem phi_apply (σ) (x : Qb) : ((phi k s σ : Gal k) : G) x = (letI := alg k s; σ x) := rfl

section gal
variable (ψ : Gal k →* ℂˣ)

def psi : letI := alg k s; Gal(Qb/F) →* ℂˣ := letI := alg k s; ψ.comp (phi k s).toMonoidHom

theorem fix_le (hψ : SolubleTowers.HasFiniteLevel₅ ψ) : letI := alg k s; ∃ N : IntermediateField F Qb, FiniteDimensional F N ∧
    N.fixingSubgroup ≤ (psi k s ψ).ker := by
  letI := alg k s
  have := tower k s
  have alg' : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨N, fd, h⟩ := hψ
  let b := Module.finBasis ℚ N
  let S : Set Qb := Set.range fun i => (b i : Qb)
  refine ⟨IntermediateField.adjoin F S, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral, fun σ hσ => ?_⟩
  rw [MonoidHom.mem_ker]
  refine h _ ?_
  intro n
  have e := b.ext (f₁ := (σ.restrictScalars ℚ).toLinearMap.comp N.val.toLinearMap) (f₂ := N.val.toLinearMap)
    fun i => hσ ⟨b i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  exact LinearMap.congr_fun e n

theorem galL (hψ : SolubleTowers.HasFiniteLevel₅ ψ) : letI := alg k s; ∃ (L : IntermediateField F Qb) (_ : FiniteDimensional F L) (_ : IsGalois F L)
    (χ : Gal(L/F) →* ℂˣ), Function.Injective χ ∧ ∀ g : Gal(Qb/F), χ (AlgEquiv.restrictNormalHom L g) = psi k s ψ g := by
  letI := alg k s
  have := galQ k s
  obtain ⟨N, fd, hN⟩ := fix_le k s ψ hψ
  let H : ClosedSubgroup Gal(Qb/F) := ⟨(psi k s ψ).ker, Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono hN N.fixingSubgroup_isOpen)⟩
  have hn : H.Normal := MonoidHom.normal_ker _
  let L := IntermediateField.fixedField H.1
  have hL : L.fixingSubgroup = H.1 := InfiniteGalois.fixingSubgroup_fixedField H
  have gal : IsGalois F L := (InfiniteGalois.normal_iff_isGalois L).1 (by rw [hL]; exact hn)
  have le : L ≤ N := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup N]
    exact fun g => hx ⟨g.1, hN g.2⟩
  have : FiniteDimensional F L :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  let e := InfiniteGalois.normalAutEquivQuotient H
  refine ⟨L, this, gal, (QuotientGroup.kerLift (psi k s ψ)).comp e.symm.toMonoidHom,
    (QuotientGroup.kerLift_injective _).comp e.symm.injective, fun g => ?_⟩
  have : e.symm (AlgEquiv.restrictNormalHom L g) = (g : Gal(Qb/F) ⧸ H.1) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, this]
  rfl
end gal

theorem cardEq {K : Type} [Field K] [NumberField K] (v : RamanujanSelberg.Pl K) :
    Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem frob : letI := alg k s; ∀ (L : IntermediateField F Qb) [NumberField L] [IsGalois F L] (w : RamanujanSelberg.Pl L),
    Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal → ∀ σ : Gal(L/F), IsArithFrobAt (𝓞 F) σ w.asIdeal →
    ∃ (Q : Ideal Zb) (hQ : Q.IsMaximal) (φ : G), (∀ x : 𝓞 k, algebraMap (𝓞 k) Zb x ∈ Q ↔
      algebraMap (𝓞 F) (𝓞 L) (RingOfIntegers.mapRingEquiv s x) ∈ w.asIdeal) ∧
      IsFrob k Q φ ∧ ∃ hg : φ ∈ Gal k, σ = AlgEquiv.restrictNormalHom L ((phi k s).symm ⟨φ, hg⟩) := by
  letI := alg k s
  intro L _ _ w hu σ hσ
  obtain ⟨Q, hQ, mQ⟩ := ArtinReciprocityCharacter.ex_prime (L.val : L →+* Qb) w
  have mk : ∀ x : 𝓞 k, algebraMap (𝓞 k) Zb x ∈ Q ↔
      algebraMap (𝓞 F) (𝓞 L) (RingOfIntegers.mapRingEquiv s x) ∈ w.asIdeal := by
    intro x
    rw [← mQ]
    have e : algebraMap (𝓞 k) Zb x = RingOfIntegers.mapRingHom (L.val : L →+* Qb)
        (algebraMap (𝓞 F) (𝓞 L) (RingOfIntegers.mapRingEquiv s x)) := by
      refine Subtype.ext ?_
      show ((x : k) : Qb) = ((s.symm (s (x : k)) : k) : Qb)
      rw [RingEquiv.symm_apply_apply]
    rw [e]
  have hcard : Nat.card (𝓞 k ⧸ Q.under (𝓞 k)) = Nat.card (𝓞 F ⧸ w.asIdeal.under (𝓞 F)) := by
    have e1 : Q.under (𝓞 k) = (w.asIdeal.under (𝓞 F)).comap (RingOfIntegers.mapRingEquiv s : 𝓞 k →+* 𝓞 F) := by
      ext x
      rw [Ideal.under, Ideal.mem_comap, mk x, Ideal.mem_comap, Ideal.under, Ideal.mem_comap]
      rfl
    rw [e1]
    refine Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv s) ?_).toEquiv
    exact (Ideal.map_comap_of_surjective (RingOfIntegers.mapRingEquiv s : 𝓞 k →+* 𝓞 F)
      (RingOfIntegers.mapRingEquiv s).surjective _).symm
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k Q
  refine ⟨Q, hQ, φ, mk, hφ, hφ.1, ArtinReciprocityCharacter.frob_uniq w hu hσ fun x => ?_⟩
  show (AlgEquiv.restrictNormalHom L ((phi k s).symm ⟨φ, hφ.1⟩)) • x - x ^ _ ∈ w.asIdeal
  have e : RingOfIntegers.mapRingHom (L.val : L →+* Qb) (AlgEquiv.restrictNormalHom L ((phi k s).symm ⟨φ, hφ.1⟩) • x) =
      φ • RingOfIntegers.mapRingHom (L.val : L →+* Qb) x :=
    Subtype.ext (AlgEquiv.restrictNormal_commutes ((phi k s).symm ⟨φ, hφ.1⟩) L x)
  rw [← mQ, map_sub, map_pow, ← hcard, e]
  exact hφ.2 _
end TransferCuspidality.GaloisSideReciprocity
end
end
section
open NumberField Filter IsDedekindDomain Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TransferCuspidality.GL1SatakeParameter
open RamanujanSelberg

theorem gl1_eq_diagonal {R : Type} [CommRing R] (g : GL (Fin 1) R) : g = blockScalarDiagonal (n := 1) 1 (Matrix.GeneralLinearGroup.det g) := by
  refine Units.ext ?_
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, Matrix.det_unique]

theorem gl1_comm {R : Type} [CommRing R] (g h : GL (Fin 1) R) : g * h = h * g := by
  refine Units.ext ?_
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [Matrix.mul_apply, mul_comm]

variable {F : Type} [Field F] [NumberField F] {φ : G F 1 → ℂ}

theorem cuspForm_gl1_mul (hφ : IsCuspForm φ) (g h : G F 1) : φ (g * h) * φ 1 = φ g * φ h := by
  obtain ⟨c, hc⟩ := hφ.cen (Matrix.GeneralLinearGroup.det g)
  have e1 := hc h
  have e2 := hc 1
  rw [← gl1_eq_diagonal, mul_one] at e2
  rw [← gl1_eq_diagonal] at e1
  rw [e1, e2]; ring

theorem one_ne (hφ : IsCuspForm φ) : φ 1 ≠ 0 := by
  intro h0
  refine hφ.ne (funext fun g => ?_)
  obtain ⟨c, hc⟩ := hφ.cen (Matrix.GeneralLinearGroup.det g)
  have := hc 1
  rw [← gl1_eq_diagonal, mul_one] at this
  rw [this, h0, mul_zero]; rfl

theorem near_pi (W : Set (RestrictedProduct (fun v : Pl F => v.adicCompletion F)
      (fun v : Pl F => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite))
    (hW : W ∈ nhds (RestrictedProduct.structureMap _ _ cofinite (1 : Π w : Pl F, w.adicCompletionIntegers F))) :
    ∀ᶠ v : Pl F in cofinite, ∀ x : v.adicCompletion F, ∀ hx : x ∈ v.adicCompletionIntegers F,
      RestrictedProduct.structureMap _ _ cofinite (Function.update (1 : Π w : Pl F, w.adicCompletionIntegers F) v ⟨x, hx⟩) ∈ W := by
  have hA : ∀ w : Pl F, IsOpen (w.adicCompletionIntegers F : Set (w.adicCompletion F)) :=
    fun _ => Valued.isOpen_valuationSubring _
  rw [RestrictedProduct.nhds_eq_map_structureMap hA, Filter.mem_map, nhds_pi, Filter.mem_pi] at hW
  obtain ⟨I, hI, t, ht, hsub⟩ := hW
  filter_upwards [hI.compl_mem_cofinite] with v hv x hx
  refine hsub fun w hw => ?_
  have h : w ≠ v := fun h => hv (h ▸ hw)
  rw [Function.update_of_ne h]
  exact mem_of_mem_nhds (ht w)

theorem fin_near (W : Set (FiniteAdeleRing (𝓞 F) F)) (hW : W ∈ nhds 1) : ∀ᶠ v : Pl F in cofinite,
    ∀ x : v.adicCompletion F, x ∈ v.adicCompletionIntegers F →
      1 + RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v (x - 1) ∈ W := by
  filter_upwards [near_pi W hW] with v h x hx
  have e : 1 + RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v (x - 1) =
      RestrictedProduct.structureMap _ _ cofinite (Function.update (1 : Π w : Pl F, w.adicCompletionIntegers F) v ⟨x, hx⟩) := by
    refine RestrictedProduct.ext _ _ fun w => ?_
    by_cases h : w = v
    · subst h; simp [RestrictedProduct.structureMap_apply]
    · simp [RestrictedProduct.structureMap_apply, h, Pi.single_eq_of_ne h]
  rw [e]
  exact h x hx

theorem jFin00 (v : Pl F) (k : GL (Fin 1) (v.adicCompletion F)) :
    (finitePlaceEmbedding v k).val 0 0 = @HAdd.hAdd (Ad F) (Ad F) (Ad F) _ 1 ((0 : InfiniteAdeleRing F), RestrictedProduct.single
      (fun w : Pl F => w.adicCompletionIntegers F) v (k.val 0 0 - 1)) := by
  simp only [finitePlaceEmbedding, emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply_eq]
  rfl

theorem gl_red (U : Set (G F 1)) (hU : U ∈ nhds 1) : ∃ W ∈ nhds (1 : Ad F), ∀ g : G F 1,
    g.val 0 0 ∈ W → (g⁻¹).val 0 0 ∈ W → g ∈ U := by
  rw [Units.isEmbedding_embedProduct.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨t, ht, hsub⟩ := hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at ht
  obtain ⟨t1, h1, t2, h2, h12⟩ := ht
  let e : Ad F → Matrix (Fin 1) (Fin 1) (Ad F) := fun a => Matrix.of fun _ _ => a
  have ce : Continuous e := continuous_pi fun _ => continuous_pi fun _ => continuous_id
  have e1 : e 1 = 1 := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have ee : ∀ m : Matrix (Fin 1) (Fin 1) (Ad F), e (m 0 0) = m := fun m => by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have m1 : e ⁻¹' t1 ∈ nhds (1 : Ad F) := ce.continuousAt.preimage_mem_nhds (by rw [e1]; exact h1)
  have m2 : (fun a => MulOpposite.op (e a)) ⁻¹' t2 ∈ nhds (1 : Ad F) :=
    (MulOpposite.continuous_op.comp ce).continuousAt.preimage_mem_nhds (by
      show t2 ∈ nhds (MulOpposite.op (e 1)); rw [e1]; exact h2)
  refine ⟨_, Filter.inter_mem m1 m2, fun g a b => hsub (h12 ⟨?_, ?_⟩)⟩
  · have := a.1; simp only [Set.mem_preimage, ee] at this; exact this
  · have := b.2; simp only [Set.mem_preimage, ee] at this; exact this

theorem gl_near (U : Set (G F 1)) (hU : U ∈ nhds 1) :
    ∀ᶠ v : Pl F in cofinite, ∀ k ∈ KO v 1, finitePlaceEmbedding v k ∈ U := by
  obtain ⟨W, hW, hWU⟩ := gl_red U hU
  have hW' : (show Set (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) from W) ∈
      nhds (1 : InfiniteAdeleRing F) ×ˢ nhds (1 : FiniteAdeleRing (𝓞 F) F) := by
    rw [← nhds_prod_eq]; exact hW
  obtain ⟨W1, h1, W2, h2, h12⟩ := Filter.mem_prod_iff.1 hW'
  have key : ∀ᶠ v : Pl F in cofinite, ∀ k : GL (Fin 1) (v.adicCompletion F), k ∈ KO v 1 →
      (finitePlaceEmbedding v k).val 0 0 ∈ W := by
    filter_upwards [fin_near W2 h2] with v hv k hk
    obtain ⟨k', rfl⟩ := hk
    rw [jFin00]
    refine h12 ⟨?_, ?_⟩
    · show (1 : InfiniteAdeleRing F) + 0 ∈ W1
      rw [add_zero]; exact mem_of_mem_nhds h1
    · exact hv _ (k'.val 0 0).2
  filter_upwards [key] with v hv k hk
  refine hWU _ (hv k hk) ?_
  rw [← map_inv]
  exact hv _ (inv_mem hk)

theorem nss (w : ℂ) (h : ∀ j : ℕ, ‖w ^ (2 ^ j) - 1‖ < 1 / 2) : w = 1 := by
  have step : ∀ z : ℂ, ‖z - 1‖ < 1 / 2 → 3 / 2 * ‖z - 1‖ ≤ ‖z ^ 2 - 1‖ := by
    intro z hz
    have e : z ^ 2 - 1 = (z - 1) * (2 + (z - 1)) := by ring
    have t : 2 - ‖z - 1‖ ≤ ‖2 + (z - 1)‖ := by
      have := norm_sub_norm_le (2 + (z - 1)) (-(z - 1))
      simp only [sub_neg_eq_add, add_assoc, norm_neg] at this
      have e2 : ‖(2 : ℂ) + ((z - 1) + (z - 1))‖ = ‖(2 : ℂ) + (z - 1) + (z - 1)‖ := by rw [add_assoc]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      have := norm_sub_norm_le (2 : ℂ) (-(z - 1))
      rw [h2, norm_neg, sub_neg_eq_add] at this
      linarith
    rw [e, norm_mul]
    have := norm_nonneg (z - 1)
    nlinarith
  have grow : ∀ j : ℕ, (3 / 2 : ℝ) ^ j * ‖w - 1‖ ≤ ‖w ^ (2 ^ j) - 1‖ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step _ (h j)
      rw [← pow_mul, ← pow_succ] at this
      rw [pow_succ]
      nlinarith
  by_contra hne
  have pos : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (2 * ‖w - 1‖)) (by norm_num : (1 : ℝ) < 3 / 2)
  have := grow j
  have := h j
  have : (3 / 2 : ℝ) ^ j * ‖w - 1‖ > 1 / 2 := by
    rw [gt_iff_lt, ← div_lt_iff₀ pos]
    calc 1 / 2 / ‖w - 1‖ = 1 / (2 * ‖w - 1‖) := by field_simp
      _ < _ := hj
  linarith

theorem cpow (hφ : IsCuspForm φ) (g : G F 1) (n : ℕ) : φ (g ^ n) / φ 1 = (φ g / φ 1) ^ n := by
  have h1 := one_ne hφ
  induction n with
  | zero => simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]
    have := cuspForm_gl1_mul hφ (g ^ n) g
    field_simp
    linear_combination this

theorem unr (hφ : IsCuspForm φ) : ∀ᶠ v : Pl F in cofinite, ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g := by
  have h1 := one_ne hφ
  let U : Set (G F 1) := (fun g => φ g / φ 1) ⁻¹' Metric.ball 1 (1 / 2)
  have hU : U ∈ nhds 1 := (hφ.cont.div_const _).continuousAt.preimage_mem_nhds
    (by rw [div_self h1]; exact Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [gl_near U hU] with v hv k hk g
  have e : φ (finitePlaceEmbedding v k) / φ 1 = 1 := nss _ fun j => by
    rw [← cpow hφ, ← map_pow]
    have := hv _ (pow_mem hk (2 ^ j))
    simpa [U, Metric.mem_ball, dist_eq_norm] using this
  have e2 : φ (finitePlaceEmbedding v k) = φ 1 := (div_eq_one_iff_eq h1).1 e
  have := cuspForm_gl1_mul hφ g (finitePlaceEmbedding v k)
  rw [e2] at this
  exact mul_right_cancel₀ h1 this

theorem diagonal_mul₂ {R : Type} [CommRing R] (a b : Rˣ) : blockScalarDiagonal (n := 1) 1 (a * b) = blockScalarDiagonal (n := 1) 1 a * blockScalarDiagonal (n := 1) 1 b := by
  refine Units.ext ?_
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, Matrix.mul_apply]

theorem scalarGL_zero {R : Type} [CommRing R] (a : Rˣ) : blockScalarDiagonal (n := 1) 0 a = 1 := by
  refine Units.ext ?_
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal]

theorem unit_mem (v : Pl F) (u : (v.adicCompletion F)ˣ) (hu : Valued.v u.val = 1) : blockScalarDiagonal (n := 1) 1 u ∈ KO v 1 := by
  have h1 : u.val ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hu]
  have h2 : (u⁻¹ : (v.adicCompletion F)ˣ).val ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  let U' : (v.adicCompletionIntegers F)ˣ := ⟨⟨u.val, h1⟩, ⟨_, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨blockScalarDiagonal (n := 1) 1 U', Units.ext ?_⟩
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, U']

theorem unif_eq (hφ : IsCuspForm φ) (v : Pl F) (hv : ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g)
    (a b : (v.adicCompletion F)ˣ) (ha : Unif v a) (hb : Unif v b) :
    φ (finitePlaceEmbedding v (blockScalarDiagonal (n := 1) 1 a)) = φ (finitePlaceEmbedding v (blockScalarDiagonal (n := 1) 1 b)) := by
  have e : a = b * (b⁻¹ * a) := by group
  have hu : Valued.v (b⁻¹ * a).val = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, ha, hb]
    exact inv_mul_cancel₀ (by simp)
  rw [e, diagonal_mul₂, map_mul]
  exact hv _ (unit_mem v _ hu) _

theorem hecke_eq (v : Pl F) (hv : ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (t : GL (Fin 1) (v.adicCompletion F))
    (g : G F 1) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have orb : MulAction.orbit (KO v 1) (t : GL (Fin 1) (v.adicCompletion F) ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      show ((k : GL (Fin 1) (v.adicCompletion F)) * t : GL (Fin 1) (v.adicCompletion F)) = (t : _ ⧸ KO v 1)
      rw [QuotientGroup.eq, gl1_comm, _root_.mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem k.2
    · rintro rfl
      exact MulAction.mem_orbit_self _
  unfold hecke
  rw [orb, finsum_mem_singleton]
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul (KO v 1) t
  rw [eh, map_mul, ← mul_assoc]
  exact hv _ h.2 _

theorem es0 (x : ℂ) : ({x} : Multiset ℂ).esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem es1 (x : ℂ) : ({x} : Multiset ℂ).esymm 1 = x := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem exists_satake_singleton (hφ : IsCuspForm φ) : ∃ c : Pl F → ℂ, ∀ᶠ v in cofinite, Sat v φ {c v} := by
  refine ⟨fun v => if h : ∃ ϖ, Unif v ϖ then φ (finitePlaceEmbedding v (blockScalarDiagonal (n := 1) 1 h.choose)) / φ 1 else 1, ?_⟩
  filter_upwards [unr hφ] with v hv
  refine ⟨Multiset.card_singleton _, hv, fun ϖ hϖ i hi g => ?_⟩
  rw [hecke_eq v hv]
  have h : ∃ ϖ, Unif v ϖ := ⟨ϖ, hϖ⟩
  have h1 := one_ne hφ
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
  · rw [scalarGL_zero, map_one, mul_one, es0]
    simp
  · simp only [dif_pos h, unif_eq hφ v hv h.choose ϖ h.choose_spec hϖ]
    have := cuspForm_gl1_mul hφ g (finitePlaceEmbedding v (blockScalarDiagonal (n := 1) 1 ϖ))
    rw [es1]
    simp
    field_simp
    linear_combination this

end TransferCuspidality.GL1SatakeParameter
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace TransferCuspidality.FiniteOrderHeckeReciprocity
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction CyclicBaseChange CyclicBaseChange.A

theorem key {k : Fld} [NumberField k] (χ : Hecke k) (ψ : Gal k →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ ψ) (ar : AutomorphicRepresentationsGL.IsArt ψ χ) :
    ∀ᶠ u : RamanujanSelberg.Pl k in cofinite, ∀ P hP, (PolarisedDeformation.pt k P hP).v = u → ∀ g : Gal k, IsFrob k P g.1 →
      (((ψ g)⁻¹ : ℂˣ) : ℂ) = cx χ u := by
  obtain ⟨U, B, hB⟩ := SolubleTowers.InductionMatching.matchesAlmostEverywhere_character SolubleTowers.art fl ar
  filter_upwards [FiniteOrderHeckeCharacter.eventually_spherical_satake_hecke χ, ArtinReciprocityCharacter.off_ae k B] with u su ou
  intro P hP e g hg
  have hW : (g : G) ∈ WeilDeligneTheory.WW k P := WeilDeligneTheory.mem_weilGroup_of_isFrob hg
  have := hB P hP (ou P hP e) _ (inv_mem hW)
  rw [WeilDeligneTheory.deg_inv hW, WeilDeligneTheory.deg_frob hg, e, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (inv_mem g.2)] at this
  have e1 : AutomorphicTensorProduct.satI (CMBaseChange.heckeCharIsobaric χ) u = {cx χ u} := by
    rw [CMBaseChange.heckeCharIsobaric, LocalLanglandsCorrespondence.pg.satake_isobaric_singleton₂]; exact su.2
  rw [e1] at this
  simp only [neg_neg, zpow_one, Multiset.map_singleton, Multiset.sum_singleton] at this
  rw [← this, ← map_inv]; rfl

theorem finOrd {k : Fld} [NumberField k] (χ : Hecke k) {n : ℕ} (hn : 0 < n) (h : ∀ᶠ v in cofinite, cx χ v ^ n = 1) :
    IsOfFinOrder χ.χ := by
  have p : χ.pow (n : ℤ) = Hecke.one k := FiniteOrderHeckeCharacter.hecke_ext_of_eventually_localValue_eq (h.mono fun v e => by rw [FiniteOrderHeckeCharacter.heckeLocalValue_pow, FiniteOrderHeckeCharacter.heckeLocalValue_one, e])
  have e : χ.χ ^ (n : ℤ) = χ.χ ^ n := MonoidHom.ext fun g => by simp
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← e]; exact congrArg Hecke.χ p⟩

end TransferCuspidality.FiniteOrderHeckeReciprocity
namespace TransferCuspidality
open FiniteOrderHeckeReciprocity CyclicBaseChange.A CharactersWithLocalConditions

theorem finite_order_character_is_galois : FiniteOrderCharacterIsGalois := by
  intro F _ _ c hc ⟨n, hn, ho⟩
  let i : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let s0 : F ≃+* i.fieldRange := (AlgEquiv.ofInjectiveField i).toRingEquiv
  obtain ⟨k, _, ⟨s⟩⟩ : ∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F) :=
    ⟨i.fieldRange, NumberField.of_ringEquiv F _ s0, ⟨s0.symm⟩⟩
  obtain ⟨pl, hi, hch⟩ := FiniteOrderHeckeCharacter.chr_iff s
  obtain ⟨χ, u, h⟩ := (hch c).1 hc
  have h' : ∀ᶠ v in cofinite, c (pl.symm v) = cx χ v :=
    (pl.symm.injective.tendsto_cofinite.eventually h).mono fun v e => by rw [e, Equiv.apply_symm_apply]
  have fo := finOrd χ hn (by
    filter_upwards [h', pl.symm.injective.tendsto_cofinite.eventually ho] with v a b
    rw [← a]; exact b _ (Multiset.mem_singleton_self _))
  obtain ⟨ψ, fl, ar⟩ := (SolubleTowers.art k).2.1 χ fo
  letI := GaloisSideReciprocity.alg k s
  have := GaloisSideReciprocity.galQ k s
  have := GaloisSideReciprocity.tower k s
  obtain ⟨L, fd, gal, χg, inj, hχg⟩ := GaloisSideReciprocity.galL k s ψ fl
  have : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional ℚ L := Module.Finite.trans F L
  have nf : NumberField L := ⟨⟩
  have comm : IsMulCommutative Gal(L/F) := ⟨⟨fun a b => inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
  refine ⟨L, inferInstance, nf, inferInstance, χg⁻¹, ⟨⟩, ?_⟩
  filter_upwards [h, pl.injective.tendsto_cofinite.eventually (key χ ψ fl ar),
    NonSolubleDescent.BaseChangeCharacterTensor.ev_over (F := F) (ArtinReciprocityCharacter.unr_ae (F := F) (K := L))] with v hcv hk hu σ ⟨w, hw, hfr⟩ j
  have hσ : IsArithFrobAt (𝓞 F) σ w.asIdeal := by
    intro x
    have := hfr x
    rw [← hw, ← GaloisSideReciprocity.cardEq] at this
    exact this
  obtain ⟨Q, hQ, φ, mk, hφ, hg, hσe⟩ := GaloisSideReciprocity.frob k s L w (hu w hw) σ hσ
  have hQu : Q.under (𝓞 k) = (pl v).asIdeal := by
    ext x
    rw [Ideal.under, Ideal.mem_comap, mk x, hi v x, ← hw]
    rfl
  have e := hk Q hQ (HeightOneSpectrum.ext ((PolarisedDeformation.pt k Q hQ).ov.symm.trans hQu)) ⟨φ, hg⟩ hφ
  have hs : χg σ = ψ ⟨φ, hg⟩ := by
    rw [hσe, hχg]
    simp [GaloisSideReciprocity.psi]
  simp only [sing, Multiset.map_singleton, Multiset.sum_singleton, MonoidHom.inv_apply, map_pow, hs, hcv, ← e]
  simp

theorem rk1 : RankOneAlmostUnramified := by
  intro F _ _ μ hμ
  obtain ⟨n, pos, φ, cusp⟩ := μ
  simp only at hμ
  subst hμ
  exact GL1SatakeParameter.exists_satake_singleton cusp
end TransferCuspidality
end
end
