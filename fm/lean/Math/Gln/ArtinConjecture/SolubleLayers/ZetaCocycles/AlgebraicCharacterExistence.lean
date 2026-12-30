import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.Z.PadicHeckeCharacter
open Filter Topology NumberField
open AutomorphicRepresentationsGL (Hecke)
open C.Zeta (pl grp emb)
open PadicHodge (Γ Qp epsL σC)
open P (padicLogarithm toPadicComplex₂)
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {B : Base p}
  {ν : GQ → Qp p} {G : Subgroup GQ} {S : Set QPlace} {k : GQ → ℤ}

variable (p) in
def cy (g : GQ) : Qp p := algebraMap ℤ_[p] _ (cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ)

theorem cyclotomic_isChar_and_hasSenWeights (o : IsOpen (G : Set GQ)) (B : Base p) : IsChar G .univ (cy p) ∧ HasSenWeights B (cy p) 1 := by
  obtain ⟨K, _, rfl⟩ := C.Zeta.exists_field o
  obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
  have r : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke j (Hecke.abs K (1 : ℤ)) (cy p) := by
    have := LocalCoefficients.Gal.rc_abs (k := K) (ι := j) 1
    simp only [zpow_one] at this
    exact this
  exact ⟨char_of_rc r, hasSenWeights_of_reciprocity c (k := 1) (LocalCoefficients.Gal.alg_norm K 1) r⟩

theorem HasSenWeights.padicLog_inertia_eq_zero (w : HasSenWeights B ν k) (h : IsChar (grp K) S ν) {v : QPlace} (hv : v.char ≠ p) {i : GQ}
    (m : i ∈ grp K) (I : i ∈ v.I) : padicLogarithm (ν i) = 0 := by
  obtain ⟨η, a, -, -, av⟩ := w.exists_hecke h
  obtain ⟨j, -⟩ := exists_compatible_embedding B.ι
  obtain ⟨N, fd, hN⟩ := (LocalCoefficients.Gal.wdOf j (pt K v) (η.loc _) (η.loc_cont _)).smooth
  have := Subgroup.quotient_finite_of_isOpen (G := GQ) _ N.fixingSubgroup_isOpen
  obtain ⟨n, n0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (hH := this)) i
  let u : (pt K v).W := ⟨i, (WeilDeligneTheory.weil.le (pt K v)).1 ⟨I, m⟩⟩
  have e : (η.loc _ (recip K v (u ^ n)) : ℂ) = 1 := j.symm.map_eq_one_iff.1
    ((LocalCoefficients.Gal.wdOf_val ..).symm.trans (congrFun₂ (hN (u ^ n) ⟨v.I.pow_mem I n, (grp K).pow_mem m n⟩ hn) 0 0))
  refine (P.padicLogarithm_eq_zero_iff (char_norm open_grp h m)).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, toPadicComplex₂.injective ?_⟩)
  rw [map_pow, map_one, show toPadicComplex₂ (ν i) = _ from av.loc v hv u]
  simpa using congrArg B.ι e

variable (p) in
def near (r : ℝ) (r0 : 0 < r) (r1 : r ≤ 1) : Subgroup (Qp p)ˣ where
  carrier := {x | ‖x.val - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {x y} (a : _ < r) (b : _ < r) := by
    rw [Set.mem_setOf_eq, Units.val_mul, show x.val * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [norm_mul, P.Log.norm_eq_one (a.trans_le r1), one_mul]) a)
  inv_mem' {x} (a : _ < r) := by
    change ‖x⁻¹.val - 1‖ < r
    rwa [show x⁻¹.val - 1 = (1 - x) / x by simp [sub_div], norm_div, P.Log.norm_eq_one (a.trans_le r1), div_one, norm_sub_rev]

theorem exists_root {x : Qp p} (h : ‖x - 1‖ < 1) {n : ℕ} (n0 : n ≠ 0) : ∃ y : Qp p, ‖y - 1‖ < 1 ∧ y ^ n = x := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x n0.bot_lt
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qp p) n
  rw [norm_sub_rev, ← one_pow (M := Qp p) n, hζ.pow_sub_pow_eq_prod_sub_mul 1 y n0.bot_lt, norm_prod] at h
  by_contra c
  exact h.not_ge (Finset.one_le_prod₀ fun z m => le_of_not_gt fun l => c ⟨z * y, by rwa [norm_sub_rev], by
    rw [mul_pow, (Polynomial.mem_nthRootsFinset n0.bot_lt _).1 m, one_mul]⟩)

open ClassFieldsTheory.LA in
theorem exists_small {a : Qp p} (h : ‖a‖ < ‖(p : ℂ_[p])‖) : ∃ x : Qp p, ‖x - 1‖ < ‖(p : Qp p)‖ ∧ padicLogarithm x = a := by
  obtain ⟨u, n, e⟩ := exists_padicLog_eq₂ (y := toPadicComplex₂ a) (by rwa [P.norm_toCp_eq])
  obtain ⟨x, rfl⟩ := P.exists_toCp_eq_of_eventually_fixed (c := u) ((ev_fix a).mono fun g f => eq_of_padicLog_eq₂ (n.σ g) n (by rw [← sigmaC_lg_eq_lg_sigmaC n, e, P.galois_toCp_comm, f]))
  exact ⟨x, P.nr_iff.1 n, toPadicComplex₂.injective ((P.toCp_padicLog_eq_lg n).trans e)⟩

variable (p) in
theorem exists_exp : ∃ E : AddChar (Qp p) (Qp p), Continuous E ∧ ∀ a, ‖E a - 1‖ < 1 ∧ padicLogarithm (E a) = a := by
  let U := near p 1 one_pos le_rfl
  let V := near p ‖(p : Qp p)‖ (P.Log.norm_p_pos (p := p)) (P.Log.norm_p_lt (p := p)).le
  have le : V ≤ U := fun x h => lt_trans h (P.Log.norm_p_lt (p := p))
  have ne : ∀ {x : Qp p}, ‖x - 1‖ < 1 → x ≠ 0 := by rintro _ h rfl; simp at h
  let _ : DivisibleBy (Additive U) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, l, e⟩ := exists_root a.toMul.2 hn
    obtain ⟨z, rfl⟩ := (ne (x := z) l).isUnit
    exact ⟨.ofMul ⟨z, l⟩, Additive.toMul.injective (Subtype.ext (Units.ext e))⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive U)
  let f : Additive V →+ Qp p := .mk' (fun x => padicLogarithm x.toMul.1.val) fun a b =>
    P.padicLogarithm_mul₂ (P.Log.norm_eq_one (le a.toMul.2)) (P.Log.norm_eq_one (le b.toMul.2))
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive U)).extension_property_addMonoidHom f
    ((injective_iff_map_eq_zero _).2 fun a e =>
      Additive.toMul.injective (Subtype.ext (Units.ext (P.eq_one_of_padicLog_eq_zero a.toMul.2 e)))) (Subgroup.inclusion le).toAdditive
  let E : AddChar (Qp p) (Qp p) := ⟨fun a => (h a).toMul.1.val, by simp, by simp⟩
  have lt : ∀ a, ‖E a - 1‖ < 1 := fun a => (h a).toMul.2
  have key : ∀ x : V, E (padicLogarithm x.1.val) = x.1.val := fun x => by
    have := DFunLike.congr_fun hh (.ofMul x)
    simp only [AddMonoidHom.comp_apply, f, AddMonoidHom.mk'_apply, toMul_ofMul] at this
    simp only [E, AddChar.coe_mk, this]; rfl
  have sm : ∀ᶠ a in 𝓝 0, padicLogarithm (E a) = a ∧ ‖a‖ = ‖E a - 1‖ := by
    filter_upwards [tendsto_norm_zero.eventually_lt_const (ClassFieldsTheory.LA.p_pos (p := p))] with a la
    obtain ⟨x, l, rfl⟩ := exists_small la
    have : E (padicLogarithm x) = x := by
      obtain ⟨x, rfl⟩ := (ne (x := x) (l.trans (P.Log.norm_p_lt (p := p)))).isUnit
      exact key ⟨x, l⟩
    rw [this]; exact ⟨rfl, P.norm_padicLogarithm l⟩
  clear_value E
  have t : Tendsto E (𝓝 0) (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_norm_zero.congr' (sm.mono fun _ h => h.2))
  refine ⟨E, continuous_iff_continuousAt.2 fun a => ?_, fun a => ⟨lt a, ?_⟩⟩
  · simpa [ContinuousAt, ← AddChar.map_add_eq_mul] using
      (t.comp ((continuous_sub_right a).tendsto' a 0 (sub_self a))).mul_const (E a)
  · have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (P.Log.norm_p_lt (p := p))).mul_const a
    rw [zero_mul] at this
    obtain ⟨n, e, -⟩ := (this.eventually sm).exists
    rw [← Nat.cast_pow, ← nsmul_eq_mul, E.map_nsmul_eq_pow, P.plog_pow (P.Log.norm_eq_one (lt a)), nsmul_eq_mul] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne _)) e

theorem emb_conj (g : GQ) : ComplexEmbedding.conjugate (emb K g) = emb K (Qb.conj * g) :=
  RingHom.ext fun _ => (Qb.toComplex_conj _).symm

theorem exists_unitary (cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ grp K) (a : (K →+* ℂ) → ℤ) :
    ∃ η : Hecke K, LocalCoefficients.Alg η (-fun τ => a τ - a (ComplexEmbedding.conjugate τ)) := by
  have comm : ∀ (g : GQ) (x : K), Qb.conj (g x) = g (Qb.conj x) := fun g x =>
    g.symm_apply_eq.1 (Qb.conj.symm_apply_eq.1 (cm g⁻¹ x))
  obtain ⟨σ, hσ⟩ : ∃ σ : K →+* K, ∀ (τ : K →+* ℂ) x, starRingEnd ℂ (τ x) = τ (σ x) :=
    ⟨((Qb.conj : Qb →+* Qb).comp (algebraMap K Qb)).codRestrict K fun x =>
      FrobeniusInertiaGalois₂.mem_of_fixed fun g hg => (comm g x).symm.trans (congrArg Qb.conj (FrobeniusInertiaGalois₂.mem_Gal.1 hg x x.2)),
    (C.Zeta.emb_onto K).forall.2 fun g x => (Qb.toComplex_conj _).symm.trans (congrArg Qb.toC (comm g x))⟩
  have cj : ∀ (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) τ, AutomorphicRepresentationsGL.embeddingComponent x (ComplexEmbedding.conjugate τ) = AutomorphicRepresentationsGL.uC (AutomorphicRepresentationsGL.embeddingComponent x τ) := AutomorphicRepresentationsGL.embeddingComponent_conj
  obtain ⟨c, hc⟩ : ∃ c : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ, ∀ x, c x = ∏ τ, (AutomorphicRepresentationsGL.embeddingComponent x τ / AutomorphicRepresentationsGL.embeddingComponent x (ComplexEmbedding.conjugate τ)) ^ a τ :=
    ⟨∏ τ, (WeilDeligneTheory.R.archimedeanComponentAt τ / WeilDeligneTheory.R.archimedeanComponentAt (ComplexEmbedding.conjugate τ)) ^ a τ, fun x => by simp [LocalCoefficients.Gal.archimedeanComponentAt_eq_embeddingComponent]⟩
  obtain ⟨η, -, e⟩ := ArchimedeanWhittakerTheory.HeckeCharacterDensity.hecke_of c
    ((continuous_finsetProd _ fun τ _ => ((AutomorphicRepresentationsGL.continuous_embeddingComponent _).div' (AutomorphicRepresentationsGL.continuous_embeddingComponent _)).zpow _).congr fun x => (hc x).symm)
    (fun x => by simp [hc, cj, AutomorphicRepresentationsGL.uC]) (Units.torsionOrder_pos K) fun u => by
      let y := u / Units.map (RingOfIntegers.mapRingHom σ).toMonoidHom u
      have hy : ∀ τ : K →+* ℂ, AutomorphicRepresentationsGL.embeddingComponent (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K u) τ / AutomorphicRepresentationsGL.embeddingComponent (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K u) (ComplexEmbedding.conjugate τ) =
          Units.complexEmbedding τ y := fun τ => by
        rw [map_div]
        exact congrArg₂ _ (Units.ext (AutomorphicRepresentationsGL.embeddingComponent_ratI _ _)) (Units.ext ((AutomorphicRepresentationsGL.embeddingComponent_ratI _ _).trans (hσ _ _)))
      have t : y ^ Units.torsionOrder K = 1 := (Units.rootsOfUnity_eq_torsion K).ge <| (Units.mem_torsion K).2 fun w => by
        rw [← w.norm_embedding_eq, ← Units.complexEmbedding_apply, ← hy]; simp [cj, AutomorphicRepresentationsGL.uC]
      rw [hc, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun τ _ => by rw [hy, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, t]; simp
  refine ⟨η, ?_⟩
  rintro ⟨x, y⟩ (rfl : y = 1) -
  simp only [e, hc, Pi.neg_apply, neg_neg, LocalCoefficients.Gal.archimedeanComponentAt_eq_embeddingComponent, div_zpow, zpow_sub, ← div_eq_mul_inv, Finset.prod_div_distrib]
  exact congrArg _ (Fintype.prod_bijective _ (ComplexEmbedding.involutive_conjugate K).bijective _ _ fun τ => by
    rw [ComplexEmbedding.involutive_conjugate K τ])

theorem exists_alg (o : IsOpen (G : Set GQ)) (cm : ∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ G)
    (hk : ∀ g, ∀ a ∈ G, k (g * a) = k g) {w : ℤ} (hw : ∀ g, k g + k (Qb.conj * g) = w) :
    ∃ ν, IsChar G {v | v.char = p} ν ∧ HasSenWeights B ν k ∧ ∀ g, ‖ν g - 1‖ < 1 := by
  obtain ⟨hε, wε⟩ := cyclotomic_isChar_and_hasSenWeights o B
  obtain ⟨K, _, rfl⟩ := C.Zeta.exists_field o
  obtain ⟨a, rfl⟩ := (Function.factorsThrough_iff (f := emb K) k).1 fun g h e => by
    simpa using (hk g _ ((C.Zeta.emb_eq_iff K).1 e)).symm
  obtain ⟨η, al⟩ := exists_unitary cm a
  obtain ⟨j, c⟩ := exists_compatible_embedding B.ι
  obtain ⟨ν, r⟩ : ∃ ν, AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke j η ν := ⟨_, (LocalCoefficients.rChar η _ al j).choose_spec.rc⟩
  have hν := char_of_rc r
  have wν := hasSenWeights_of_reciprocity c al r
  obtain ⟨E, cE, hE⟩ := exists_exp p
  have ct : ∀ {ν : GQ → Qp p}, IsChar (grp K) .univ ν → ContinuousOn (fun g => padicLogarithm (ν g)) (grp K) :=
    fun h g m => (P.continuousAt_padicLogarithm (char_norm o h m)).comp_continuousWithinAt (h.cont g m)
  refine ⟨fun g => E (2⁻¹ * (padicLogarithm (ν g) + w * padicLogarithm (cy p g))),
    ⟨cE.comp_continuousOn (((ct hν).add ((ct hε).const_mul _)).const_mul _), by simp [hν.one, hε.one], fun x a y b => ?_,
      fun v hv i m I => by simp [wν.padicLog_inertia_eq_zero hν hv m I, wε.padicLog_inertia_eq_zero hε hv m I]⟩, fun g => ?_, fun _ => (hE _).1⟩
  · rw [← E.map_add_eq_mul, hν.mul x a y b, hε.mul x a y b, P.padicLogarithm_mul₂ (char_norm o hν a) (char_norm o hν b),
      P.padicLogarithm_mul₂ (char_norm o hε a) (char_norm o hε b)]
    congr 1; ring
  · simp only [fun a => (hE a).2]
    refine (congrArg (P.HasWt _ 1) ?_).mp (((wν g).add ((wε g).const_mul w)).const_mul 2⁻¹)
    simp [← hw g, emb_conj]; ring

end ArtinSoluble.Z.PadicHeckeCharacter
