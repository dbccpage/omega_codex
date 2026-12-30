import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.CMEmbeddings
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.CMNormProperness
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.SkolemNoether
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HeckeCharacterExtension₃
variable {K : Type} [Field K] [NumberField K]
instance nontrivialFiniteAdeles : Nontrivial (FiniteAdeles₄ K) := by
  obtain ⟨v⟩ : Nonempty (Pl K) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 K)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField K)⟩⟩
  exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
def inr : (FiniteAdeles₄ K)ˣ →* WeilDeligneTheory.IdeleGroup₄ K := MonoidHom.inr _ _
theorem cont_inr : Continuous (inr (K := K)) := by
  show Continuous fun x : (FiniteAdeles₄ K)ˣ => ((1, x) : WeilDeligneTheory.IdeleGroup₄ K)
  fun_prop
def evJ (w : Pl K) : (FiniteAdeles₄ K)ˣ →* (FinitePlaceCompletion w)ˣ := (evI w).comp inr
theorem continuous_ideleComponent (w : Pl K) : Continuous (evJ w) := (continuous_ideleComponent₄ w).comp cont_inr
theorem coe_ideleComponent (w : Pl K) (x : (FiniteAdeles₄ K)ˣ) : (evJ w x : FinitePlaceCompletion w) = x.val w := coe_ideleComponent₃ w _
variable (K) in
def UnitIdeles₂ : Subgroup (FiniteAdeles₄ K)ˣ := (IdelesUnitOutside₂ ∅).comap inr
theorem mem_unitIdeles_iff₃ {a : (FiniteAdeles₄ K)ˣ} : a ∈ UnitIdeles₂ K ↔ ∀ v : Pl K, Valued.v (a.val v) = 1 := by
  show inr a ∈ IdelesUnitOutside₂ ∅ ↔ _
  rw [mem_idelesUnitOutside₂]
  exact ⟨fun h v => by rw [← coe_ideleComponent]; exact h v (by simp), fun h v _ => by rw [show (evI v) (inr a) = evJ v a from rfl, coe_ideleComponent]; exact h v⟩
theorem isOpen_unitIdeles : IsOpen (UnitIdeles₂ K : Set (FiniteAdeles₄ K)ˣ) := (isOpen_idelesUnitOutside ∅).preimage cont_inr
theorem t2_J : T2Space (FiniteAdeles₄ K)ˣ := by
  have : T2Space (FiniteAdeles₄ K) := inferInstanceAs (T2Space (RestrictedProduct _ _ _))
  infer_instance
theorem isCompact_unitIdeles : IsCompact (UnitIdeles₂ K : Set (FiniteAdeles₄ K)ˣ) := by
  have h : IsCompact {c : (FiniteAdeles₄ K)ˣ | (∀ v, Valued.v (c.val v) ≤ 1) ∧ ∀ v, Valued.v ((c⁻¹).val v) ≤ 1} :=
    (((Homeomorph.refl _).prodCongr MulOpposite.opHomeomorph.symm).isClosedEmbedding.comp
      Units.isClosedEmbedding_embedProduct).isCompact_preimage (cpt_int.prod cpt_int)
  refine h.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_unitIdeles) fun a ha => ?_
  exact ⟨fun v => (mem_unitIdeles_iff₃.1 ha v).le, fun v => (mem_unitIdeles_iff₃.1 (inv_mem ha) v).le⟩
theorem sub_small {s : Set (FiniteAdeles₄ K)ˣ} (hs : s ∈ 𝓝 1) :
    ∃ B : Subgroup (FiniteAdeles₄ K)ˣ, IsOpen (B : Set (FiniteAdeles₄ K)ˣ) ∧ (B : Set (FiniteAdeles₄ K)ˣ) ⊆ s ∧ B ≤ UnitIdeles₂ K := by
  let B : Finset (Pl K × ℤ) → Subgroup (FiniteAdeles₄ K)ˣ := fun T => UnitIdeles₂ K ⊓ ⨅ p : T, (PrincipalUnits₅ p.1.1 p.1.2).comap (evJ p.1.1)
  have mB : ∀ T a, a ∈ B T ↔ a ∈ UnitIdeles₂ K ∧ ∀ p ∈ T, evJ p.1 a ∈ PrincipalUnits₅ p.1 p.2 := fun T a => by
    simp [B, Subgroup.mem_iInf]
  have oB : ∀ T, IsOpen (B T : Set (FiniteAdeles₄ K)ˣ) := fun T => by
    simp only [B, Subgroup.coe_inf, Subgroup.coe_iInf]
    exact isOpen_unitIdeles.inter (isOpen_iInter_of_finite fun p => (isOpen_principalUnits₃ _ _).preimage (continuous_ideleComponent _))
  by_contra hn
  push Not at hn
  have hn' : ∀ T, ∃ a ∈ B T, a ∉ s := fun T => by
    by_contra h
    push Not at h
    exact hn (B T) (oB T) h inf_le_left
  choose a ha ha' using hn'
  have tend : Tendsto (fun T => inr (a T)) atTop (𝓝 1) := by
    refine ClassFieldsTheory.B.tends_unit tendsto_const_nhds (Eventually.of_forall fun T v => ?_) fun v => ?_
    · exact mem_completionUnits_iff_valued.2 (by rw [show (evI v) (inr (a T)) = evJ v (a T) from rfl, coe_ideleComponent]; exact mem_unitIdeles_iff₃.1 ((mB _ _).1 (ha T)).1 v)
    · intro n hn
      obtain ⟨m, hm⟩ := exists_principalUnits_subset hn
      refine Filter.mem_map.2 ?_
      filter_upwards [eventually_ge_atTop ({(v, m)} : Finset (Pl K × ℤ))] with T hT
      exact hm (((mB _ _).1 (ha T)).2 (v, m) (hT (by simp)))
  have t2 : Tendsto a atTop (𝓝 1) := (continuous_snd.tendsto _).comp tend
  obtain ⟨T, hT⟩ := (t2.eventually hs).exists
  exact ha' T hT
theorem pow_small {B : Subgroup (FiniteAdeles₄ K)ˣ} (hB : IsOpen (B : Set (FiniteAdeles₄ K)ˣ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ b ∈ UnitIdeles₂ K, b ^ M ∈ B := by
  have : CompactSpace (UnitIdeles₂ K) := isCompact_iff_compactSpace.1 isCompact_unitIdeles
  have ho : IsOpen ((B.subgroupOf (UnitIdeles₂ K) : Subgroup (UnitIdeles₂ K)) : Set (UnitIdeles₂ K)) := hB.preimage continuous_subtype_val
  have : Finite (UnitIdeles₂ K ⧸ B.subgroupOf (UnitIdeles₂ K)) := Subgroup.quotient_finite_of_isOpen _ ho
  have hf : (B.subgroupOf (UnitIdeles₂ K)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(B.subgroupOf (UnitIdeles₂ K)).index, Nat.pos_of_ne_zero hf.index_ne_zero, fun b hb => ?_⟩
  have := Subgroup.pow_index_mem (B.subgroupOf (UnitIdeles₂ K)) (⟨b, hb⟩ : UnitIdeles₂ K)
  simpa [Subgroup.mem_subgroupOf] using this
theorem div_C (n : ℕ) (hn : n ≠ 0) : Function.Surjective fun a : ℂˣ => a ^ n := fun z => by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) (Nat.pos_of_ne_zero hn)
  have y0 : y ≠ 0 := fun h => z.ne_zero (by rw [← hy, h, zero_pow hn])
  exact ⟨Units.mk0 y y0, Units.ext (by simpa using hy)⟩
def io (K : Type) [Field K] [NumberField K] : Kˣ →* (FiniteAdeles₄ K)ˣ := Units.map (algebraMap K (FiniteAdeles₄ K)).toMonoidHom
theorem mkH (μ : (FiniteAdeles₄ K)ˣ →* ℂˣ) (ho : IsOpen (μ.ker : Set (FiniteAdeles₄ K)ˣ)) (hp : ∀ a, μ (io K a) = 1) :
    ∃ χ : Hecke K, (∀ x, χ.χ (x, 1) = 1) ∧ (∀ t, χ.χ (1, t) = μ t) ∧ IsOpen {t | χ.χ (1, t) = 1} := by
  have hc : Continuous μ := continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ho.mem_nhds (one_mem μ.ker)] with x hx
    exact (MonoidHom.mem_ker.1 hx).symm)
  exact ⟨⟨μ.comp (MonoidHom.snd _ _), hc.comp continuous_snd, fun a => hp a⟩, fun x => map_one μ, fun t => rfl, ho⟩
theorem exists_heckeCharacter_extension {A : Type} [CommGroup A] (j : A →* (FiniteAdeles₄ K)ˣ) (l : A →* ℂˣ) (B : Subgroup (FiniteAdeles₄ K)ˣ)
    (hB : IsOpen (B : Set (FiniteAdeles₄ K)ˣ)) (h : ∀ a x, ∀ b ∈ B, io K a * j x * b = 1 → l x = 1) :
    ∃ χ : Hecke K, (∀ x, χ.χ (x, 1) = 1) ∧ (∀ x, χ.χ (1, j x) = l x) ∧ IsOpen {t | χ.χ (1, t) = 1} := by
  obtain ⟨μ, hμ⟩ := WeilDeligneTheory.B.extend_div div_C (((io K).coprod j).coprod B.subtype)
    (l.comp ((MonoidHom.snd _ _).comp (MonoidHom.fst (Kˣ × A) B))) (by
      rintro ⟨⟨a, x⟩, b⟩ hz
      exact h a x b b.2 hz)
  have h1 : ∀ a, μ (io K a) = 1 := fun a => by simpa using hμ ((a, 1), 1)
  have h2 : ∀ x, μ (j x) = l x := fun x => by simpa using hμ ((1, x), 1)
  have h3 : ∀ b ∈ B, μ b = 1 := fun b hb => by simpa using hμ ((1, 1), ⟨b, hb⟩)
  obtain ⟨χ, c1, c2, c3⟩ := mkH μ (Subgroup.isOpen_mono (fun b hb => MonoidHom.mem_ker.2 (h3 b hb)) hB) h1
  exact ⟨χ, c1, fun x => by rw [c2, h2], c3⟩
end QuaternionJacquetLanglands.HeckeCharacterExtension₃
end
end
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HeckeCharacterExtension₃
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem exists_place_liesOver₃ (v : Pl F) : ∃ w : Pl L, PlaceLiesOverAlong₂ (algebraMap F L) v w := by
  have := v.isMaximal
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun e' => ?_⟩, e⟩
  subst e'
  exact v.ne_bot (by rw [← e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)))
theorem unit_F {e : F} (h : ∀ w : Pl L, Valued.v ((algebraMap L (FiniteAdeles₄ L) (algebraMap F L e)) w) = 1) (v : Pl F) :
    v.valuation F e = 1 := by
  obtain ⟨w, hw⟩ := exists_place_liesOver₃ (L := L) v
  obtain ⟨n, n0, hn⟩ := hw.val
  have := h w
  rw [show (algebraMap L (FiniteAdeles₄ L) (algebraMap F L e)) w = algebraMap L (FinitePlaceCompletion w) (algebraMap F L e) from rfl,
    val_alg, hn] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
theorem unit_L {e : F} (h : ∀ v : Pl F, v.valuation F e = 1) (w : Pl L) :
    Valued.v ((algebraMap L (FiniteAdeles₄ L) (algebraMap F L e)) w) = 1 := by
  obtain ⟨v, hv⟩ := exists_place_below₄ (algebraMap F L) w
  obtain ⟨n, -, hn⟩ := hv.val
  rw [show (algebraMap L (FiniteAdeles₄ L) (algebraMap F L e)) w = algebraMap L (FinitePlaceCompletion w) (algebraMap F L e) from rfl,
    val_alg, hn, h v, one_pow]
theorem cong_nhds (T : Finset (Pl F)) : ∃ s ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∀ x ∈ s, ∀ e : F,
    x.val = algebraMap L (FiniteAdeles₄ L) (algebraMap F L e) → ∀ t ∈ T, t.valuation F (e - 1) < 1 := by
  choose w hw using fun t : Pl F => exists_place_liesOver₃ (L := L) t
  refine ⟨{x | ∀ t ∈ T, evJ (w t) x ∈ PrincipalUnits₅ (w t) (-1)}, (eventually_all_finset T).2 fun t _ =>
    ((isOpen_principalUnits₃ (w t) (-1)).preimage (continuous_ideleComponent (w t))).mem_nhds (by simp), fun x hx e he t ht => ?_⟩
  have h1 : Valued.v (algebraMap L (FinitePlaceCompletion (w t)) (algebraMap F L e) - 1) ≤ exp (-1) := by
    have := (hx t ht).2
    rwa [coe_ideleComponent, he] at this
  obtain ⟨n, n0, hn⟩ := (hw t).val
  have h2 : (w t).valuation L (algebraMap F L (e - 1)) < 1 := by
    rw [← val_alg, map_sub, map_sub, map_one, map_one]
    exact lt_of_le_of_lt h1 (by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num))
  rw [hn] at h2
  by_contra h3
  exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 h3)))
theorem fixF (hd : Module.finrank F L = 2) {x : L} (h : star x = x) : ∃ e : F, x = algebraMap F L e := by
  obtain ⟨δ, s, -, hs, -, hx⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := F) (L := L) hd
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ : ∃ y : L, star y ≠ y := by
      by_contra! h'
      exact IsCMField.complexConj_ne_one L (AlgEquiv.ext h')
    obtain ⟨a', b', rfl⟩ := hx y
    simp [QuaternionJacquetLanglands.AdelicConjugation₂.star_alg] at hy
  obtain ⟨a, b, rfl⟩ := hx x
  have h2 : star (algebraMap F L a + algebraMap F L b * s) = algebraMap F L a - algebraMap F L b * s := by
    rw [star_add, star_mul', QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hs]; ring
  rw [h2] at h
  have h3 : (2 : L) * (algebraMap F L b * s) = 0 := by linear_combination -h
  have hb : algebraMap F L b = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · norm_num at h4
    · exact (mul_eq_zero.1 h4).resolve_right s0
  exact ⟨a, by rw [hb, zero_mul, add_zero]⟩
theorem conj_mem_unitIdeles (C : AdConj L) {x : (FiniteAdeles₄ L)ˣ} (hx : x ∈ UnitIdeles₂ L) : C.u x ∈ UnitIdeles₂ L := mem_unitIdeles_iff₃.2 fun w => by
  have := C.val x.val (conjPlace L w)
  rw [cPl_cPl] at this
  rw [show (C.u x).val w = C.c x.val w from rfl, this]
  exact mem_unitIdeles_iff₃.1 hx _
theorem adConj_algebraMap (C : AdConj L) (a : L) :
    C.c (algebraMap L (FiniteAdeles₄ L) a) = algebraMap L (FiniteAdeles₄ L) (star a) := C.ext a
theorem ext1 (C : AdConj L) (hd : Module.finrank F L = 2) (hC : Continuous C.c) (ψ : U1 C →* ℂˣ)
    (hk : IsOpen (ψ.ker : Set (U1 C)))
    (hr : ∀ (u : U1 C) (a : L), u.1.val = algebraMap L (FiniteAdeles₄ L) a → ψ u = 1) :
    ∃ χ : Hecke L, (∀ x, χ.χ (x, 1) = 1) ∧ (∀ u : U1 C, χ.χ (1, u.1) = ψ u) ∧ IsOpen {t | χ.χ (1, t) = 1} := by
  obtain ⟨O, hO, hOk⟩ := isOpen_induced_iff.1 hk
  have hO1 : (1 : (FiniteAdeles₄ L)ˣ) ∈ O := by
    have : (1 : U1 C) ∈ (ψ.ker : Set (U1 C)) := one_mem ψ.ker
    rw [← hOk] at this; exact this
  have hOψ : ∀ u : U1 C, u.1 ∈ O → ψ u = 1 := fun u hu => by
    have : u ∈ (Subtype.val ⁻¹' O : Set (U1 C)) := hu
    rw [hOk] at this; exact this
  obtain ⟨B1, oB1, sB1, -⟩ := sub_small (hO.mem_nhds hO1)
  obtain ⟨M, M0, hM⟩ := pow_small oB1
  obtain ⟨T, -, hT⟩ := RankinSelbergTheory.chevalley_congruence F ∅ ∅ (2 * M) (by omega)
  obtain ⟨s, hs, hsT⟩ := cong_nhds (L := L) T
  have cu : Continuous C.u := Continuous.units_map _ hC
  have h2 : {b : (FiniteAdeles₄ L)ˣ | b ∈ B1 ∧ b⁻¹ * C.u b⁻¹ ∈ s} ∈ 𝓝 1 := by
    refine inter_mem (oB1.mem_nhds (one_mem B1)) ?_
    have : Continuous fun b : (FiniteAdeles₄ L)ˣ => b⁻¹ * C.u b⁻¹ := continuous_inv.mul (cu.comp continuous_inv)
    exact this.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨B2, oB2, sB2, B2O⟩ := sub_small h2
  refine exists_heckeCharacter_extension (U1 C).subtype ψ B2 oB2 fun a u b hb hab => ?_
  obtain ⟨hb1, hbs⟩ := sB2 hb
  have hu : (u : (FiniteAdeles₄ L)ˣ) * C.u u = 1 := u.2
  have hcu : C.u u = (u : (FiniteAdeles₄ L)ˣ)⁻¹ := eq_inv_of_mul_eq_one_right hu
  have eNa : (io L a * C.u (io L a)).val = algebraMap L (FiniteAdeles₄ L) ((a : L) * star (a : L)) := by
    show algebraMap L (FiniteAdeles₄ L) a * C.c (algebraMap L (FiniteAdeles₄ L) a) = _
    rw [adConj_algebraMap, map_mul]
  have key : io L a * C.u (io L a) = b⁻¹ * C.u b⁻¹ := by
    have e1 : io L a = ((u : (FiniteAdeles₄ L)ˣ) * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hab)
    rw [e1, map_inv, map_mul, hcu, map_inv, mul_inv, mul_inv, inv_inv, mul_comm (u : (FiniteAdeles₄ L)ˣ)⁻¹ b⁻¹, mul_assoc,
      inv_mul_cancel_left]
  obtain ⟨e, he⟩ := fixF hd (x := (a : L) * star (a : L)) (by rw [star_mul', star_star, mul_comm])
  have e0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero, star_eq_zero] at he
    exact a.ne_zero (he.elim id id)
  have hx : (b⁻¹ * C.u b⁻¹).val = algebraMap L (FiniteAdeles₄ L) (algebraMap F L e) := by rw [← key, eNa, he]
  have hcong := hsT _ hbs e hx
  have xOI : b⁻¹ * C.u b⁻¹ ∈ UnitIdeles₂ L := mul_mem (B2O (inv_mem hb)) (conj_mem_unitIdeles C (B2O (inv_mem hb)))
  have hun : ∀ v : Pl F, v.valuation F e = 1 := unit_F fun w => by rw [← hx]; exact mem_unitIdeles_iff₃.1 xOI w
  obtain ⟨β, hβ⟩ := hT (Units.mk0 e e0) (fun v _ => hun v) hcong
  have hβe : e = (β : F) ^ (2 * M) := by
    have := congrArg Units.val hβ
    rwa [Units.val_pow_eq_pow_val] at this
  have hβv : ∀ v : Pl F, v.valuation F (β : F) = 1 := fun v => by
    have := hun v
    rw [hβe, map_pow] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' (by omega)).1 this
  let ε : Lˣ := Units.map (algebraMap F L).toMonoidHom (β ^ M)
  have εv : (ε : L) = algebraMap F L ((β : F) ^ M) := by simp [ε]
  have εB : io L ε ∈ B1 := by
    have : io L (Units.map (algebraMap F L).toMonoidHom β) ∈ UnitIdeles₂ L := mem_unitIdeles_iff₃.2 fun w => unit_L hβv w
    have := hM _ this
    rwa [← map_pow, ← map_pow] at this
  let a' : Lˣ := a * ε⁻¹
  have hse : star (ε : L) = ε := by rw [εv, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg]
  have ha' : (a' : L) * star (a' : L) = 1 := by
    have e2 : (a' : L) * star (a' : L) = ((a : L) * star (a : L)) / ((ε : L) * ε) := by
      simp only [a', Units.val_mul, Units.val_inv_eq_inv_val, star_mul', star_inv₀, hse]; ring
    have β0 : (β : F) ^ (2 * M) ≠ 0 := pow_ne_zero _ β.ne_zero
    rw [e2, he, εv, ← map_mul, ← map_div₀, hβe, ← pow_add, show M + M = 2 * M by ring, div_self β0, map_one]
  have io'U : io L a' ∈ U1 C := by
    show io L a' * C.u (io L a') = 1
    refine Units.ext ?_
    show algebraMap L (FiniteAdeles₄ L) a' * C.c (algebraMap L (FiniteAdeles₄ L) a') = 1
    rw [adConj_algebraMap, ← map_mul, ha', map_one]
  have ψa' : ψ ⟨io L a', io'U⟩ = 1 := hr _ a' rfl
  have haa : a' * ε = a := by simp [a']
  have hq : io L ε * b = (io L a' * u)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    calc io L ε * b * (io L a' * u) = io L a' * io L ε * u * b := by ac_rfl
      _ = io L (a' * ε) * u * b := by rw [(io L).map_mul a' ε]
      _ = 1 := by rw [haa]; exact hab
  have qU : io L ε * b ∈ U1 C := by rw [hq]; exact inv_mem (mul_mem io'U u.2)
  have ψq : ψ ⟨_, qU⟩ = 1 := hOψ _ (sB1 (mul_mem εB hb1))
  have hp : (⟨io L a', io'U⟩ : U1 C) * u * ⟨_, qU⟩ = 1 := Subtype.ext (by
    show io L a' * (u : (FiniteAdeles₄ L)ˣ) * (io L ε * b) = 1
    rw [hq, mul_inv_cancel])
  have := congrArg ψ hp
  rw [map_mul, map_mul, ψa', ψq, one_mul, mul_one, map_one] at this
  exact this
end QuaternionJacquetLanglands.HeckeCharacterExtension₃
end
end
section
open scoped NumberField Topology Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HeckeCharacterExtension₃
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem mem_OI_of_bcI_mem {t : (FiniteAdeles₄ F)ˣ} (h : bcI F L t ∈ UnitIdeles₂ L) : t ∈ UnitIdeles₂ F := mem_unitIdeles_iff₃.2 fun v => by
  obtain ⟨w, hw⟩ := exists_place_liesOver₃ (L := L) v
  obtain ⟨f, hf⟩ := hw.ex
  obtain ⟨n, n0, hn⟩ := hf.val hw
  have := mem_unitIdeles_iff₃.1 h w
  rw [show (bcI F L t).val w = f (t.val v) from Ph_apply_place hf hw _, hn] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
theorem pa (a : F) : FiniteAdeleInclusion₃ F L (algebraMap F _ a) = algebraMap L _ (algebraMap F L a) :=
  IsDedekindDomain.FiniteAdeleRing.ext _ fun u => (ex_algebraMap_fu u).2 a
theorem r_mem {r : L} (hv : ∀ w : Pl L, w.valuation L r = 1) (hn : ∀ φ : L →+* ℂ, ‖φ r‖ = 1) :
    r ∈ {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 1} := by
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) L r fun w => (hv w).le
  exact ⟨y.isIntegral_coe, fun φ => (hn φ).le⟩
theorem norm_map_div_star_eq_one {a : L} (a0 : a ≠ 0) (φ : L →+* ℂ) : ‖φ (a / star a)‖ = 1 := by
  have : φ (star a) = conj (φ a) := IsCMField.complexEmbedding_complexConj L φ a
  have h0 : φ a ≠ 0 := by simpa using a0
  rw [map_div₀, this, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h0)]
theorem ext2 (C : AdConj L) (hd : Module.finrank F L = 2) (hC : Continuous C.c) (hPh : Continuous (FiniteAdeleInclusion₃ F L))
    (hinj : Function.Injective (FiniteAdeleInclusion₃ F L)) (hfix : ∀ x, C.c x = x ↔ x ∈ (FiniteAdeleInclusion₃ F L).range) (ω : Hecke F)
    (hω1 : ∀ x, ω.χ (x, 1) = 1) (hfo : IsOfFinOrder ω.χ) :
    ∃ χ : Hecke L, (∀ x, χ.χ (x, 1) = 1) ∧ ∀ t, χ.χ (1, bcI F L t) = (ω.χ (1, t))⁻¹ := by
  let ωf : (FiniteAdeles₄ F)ˣ →* ℂˣ := ω.χ.comp (MonoidHom.inr _ _)
  have cω : Continuous ωf := ω.cont.comp (continuous_const.prodMk continuous_id : Continuous fun t : (FiniteAdeles₄ F)ˣ => ((1, t) : AutomorphicRepresentationsGL.IdeleGroup₃ F))
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hfo
  have hn' : ∀ t, ωf t ^ n = 1 := fun t => by
    have := congrArg (fun χ : AutomorphicRepresentationsGL.IdeleGroup₃ F →* ℂˣ => χ (1, t)) hn
    simpa [ωf] using this
  let R : Set ℂˣ := {z | z ^ n = 1 ∧ z ≠ 1}
  have Rf : R.Finite := by
    have : ((Polynomial.nthRoots n (1 : ℂ)).toFinset : Set ℂ).Finite := Finset.finite_toSet _
    refine (this.preimage Units.val_injective.injOn).subset fun z hz => ?_
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots n0]
    rw [← Units.val_pow_eq_pow_val, hz.1, Units.val_one]
  have kO : IsOpen (ωf.ker : Set (FiniteAdeles₄ F)ˣ) := by
    have : (ωf.ker : Set (FiniteAdeles₄ F)ˣ) = ωf ⁻¹' Rᶜ := Set.ext fun t => by
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_compl_iff, R, Set.mem_ofPred_eq, not_and,
        not_not]
      exact ⟨fun h _ => h, fun h => h (hn' t)⟩
    rw [this]; exact Rf.isClosed.isOpen_compl.preimage cω
  have _ := t2_J (K := L)
  have cb : Continuous (bcI F L) := Continuous.units_map _ hPh
  have ib : Function.Injective (bcI F L) := fun x y h => Units.ext (hinj (congrArg Units.val h))
  let C0 : Set (FiniteAdeles₄ F)ˣ := (UnitIdeles₂ F : Set (FiniteAdeles₄ F)ˣ) ∩ (ωf.ker : Set (FiniteAdeles₄ F)ˣ)ᶜ
  have C0c : IsCompact C0 := isCompact_unitIdeles.inter_right kO.isClosed_compl
  have s1 : (bcI F L '' C0)ᶜ ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ) := (C0c.image cb).isClosed.isOpen_compl.mem_nhds fun ⟨x, hx, h1⟩ =>
    hx.2 (by rw [← map_one (bcI F L)] at h1; rw [ib h1]; exact one_mem _)
  let R0 : Set L := {x : L | IsIntegral ℤ x ∧ ∀ φ : L →+* ℂ, ‖φ x‖ ≤ 1}
  have R0f : R0.Finite := NumberField.Embeddings.finite_of_norm_le L ℂ 1
  let Z : Set (FiniteAdeles₄ L) := algebraMap L (FiniteAdeles₄ L) '' (R0 \ {1})
  have s2 : {y : (FiniteAdeles₄ L)ˣ | y.val ∉ Z} ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ) :=
    ((R0f.sdiff.image _).isClosed.isOpen_compl.preimage Units.continuous_val).mem_nhds fun ⟨x, hx, h1⟩ => by
      have : x = 1 := (algebraMap L (FiniteAdeles₄ L)).injective (by rw [h1, map_one]; rfl)
      exact hx.2 this
  have cd : Continuous fun b : (FiniteAdeles₄ L)ˣ => b⁻¹ * (C.u b⁻¹)⁻¹ :=
    continuous_inv.mul ((Continuous.units_map _ hC).comp continuous_inv).inv
  have h3 : (fun b : (FiniteAdeles₄ L)ˣ => b⁻¹) ⁻¹' (bcI F L '' C0)ᶜ ∩
      (fun b : (FiniteAdeles₄ L)ˣ => b⁻¹ * (C.u b⁻¹)⁻¹) ⁻¹' {y : (FiniteAdeles₄ L)ˣ | y.val ∉ Z} ∈ 𝓝 1 :=
    inter_mem ((continuous_inv.continuousAt (x := (1 : (FiniteAdeles₄ L)ˣ))).preimage_mem_nhds (by rw [inv_one]; exact s1))
      ((cd.continuousAt (x := 1)).preimage_mem_nhds (by rw [inv_one, map_one, inv_one, mul_one]; exact s2))
  obtain ⟨B, oB, sB, BO⟩ := sub_small h3
  refine (exists_heckeCharacter_extension (bcI F L) ωf⁻¹ B oB fun a t b hb hab => ?_).imp fun χ h => ⟨h.1, h.2.1⟩
  obtain ⟨hb1, hb2⟩ := sB hb
  have bO : b⁻¹ ∈ UnitIdeles₂ L := BO (inv_mem hb)
  have cfix : C.u (bcI F L t) = bcI F L t := Units.ext ((hfix _).2 ⟨_, rfl⟩)
  have e1 : io L a = (bcI F L t * b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hab)
  have hδ : io L a * (C.u (io L a))⁻¹ = b⁻¹ * (C.u b⁻¹)⁻¹ := by
    rw [e1, map_inv, inv_inv, map_mul, cfix, map_inv]
    rw [inv_inv, mul_inv, mul_comm (bcI F L t)⁻¹ b⁻¹, mul_assoc, inv_mul_cancel_left]
  have a0 : (a : L) ≠ 0 := a.ne_zero
  have hval : (io L a * (C.u (io L a))⁻¹).val = algebraMap L (FiniteAdeles₄ L) ((a : L) / star (a : L)) := by
    rw [← map_inv, ← map_inv]
    show algebraMap L (FiniteAdeles₄ L) a * C.c (algebraMap L (FiniteAdeles₄ L) ((a⁻¹ : Lˣ) : L)) = _
    rw [adConj_algebraMap, ← map_mul, Units.val_inv_eq_inv_val, star_inv₀, div_eq_mul_inv]
  have dO : b⁻¹ * (C.u b⁻¹)⁻¹ ∈ UnitIdeles₂ L := mul_mem bO (inv_mem (conj_mem_unitIdeles C bO))
  have hr1 : (a : L) / star (a : L) = 1 := by
    by_contra hne
    refine hb2 ⟨_, ⟨r_mem (fun w => ?_) (norm_map_div_star_eq_one a0), hne⟩, by rw [← hval, hδ]⟩
    rw [← val_alg]
    have := mem_unitIdeles_iff₃.1 dO w
    rwa [← hδ, hval] at this
  have hs : star (a : L) = a := by
    have : star (a : L) ≠ 0 := by simpa using a0
    rw [div_eq_one_iff_eq this] at hr1; exact hr1.symm
  obtain ⟨a1, ha1⟩ := fixF hd hs
  have a10 : a1 ≠ 0 := by rintro rfl; exact a0 (by rw [ha1, map_zero])
  let α : Fˣ := Units.mk0 a1 a10
  have hα : io L a = bcI F L (io F α) := Units.ext (by
    show algebraMap L (FiniteAdeles₄ L) a = FiniteAdeleInclusion₃ F L (algebraMap F (FiniteAdeles₄ F) a1)
    rw [pa, ← ha1])
  have hy : bcI F L (io F α * t) = b⁻¹ := by
    rw [map_mul, ← hα]; exact eq_inv_of_mul_eq_one_left hab
  have yO : io F α * t ∈ UnitIdeles₂ F := mem_OI_of_bcI_mem (by rw [hy]; exact bO)
  have yk : io F α * t ∈ ωf.ker := by
    by_contra hk
    exact hb1 ⟨_, ⟨yO, hk⟩, hy⟩
  have hαk : ωf (io F α) = 1 := by
    have := ω.triv α
    have e2 : AutomorphicRepresentationsGL.principalIdele₂ F α = ((AutomorphicRepresentationsGL.principalIdele₂ F α).1, 1) * (1, io F α) := Prod.ext (by simp) (by simp; rfl)
    rw [e2, map_mul, hω1, one_mul] at this
    exact this
  rw [MonoidHom.mem_ker, map_mul, hαk, one_mul] at yk
  rw [MonoidHom.inv_apply, yk, inv_one]
end QuaternionJacquetLanglands.HeckeCharacterExtension₃
end
end
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
theorem uExt : FormsAdmissibleSemisimple → AdelicHilbert90 → UnitaryCharacterExtension := by
  intro hSS hH F L _ _ _ _ _ C Q hq hd
  obtain ⟨hCc, hPh, hinj, hfix, -⟩ := hH F L C Q hq hd
  refine ⟨fun ψ hk hr => (HeckeCharacterExtension₃.ext1 C hd hCc ψ hk hr).imp fun χ h => ⟨h.1, h.2.1⟩, fun σ hσ => ?_⟩
  obtain ⟨ω, hω1, hfo, hω⟩ := ((hSS F Q).2.2.2 σ hσ).2
  obtain ⟨χ, h1, h2⟩ := HeckeCharacterExtension₃.ext2 C hd hCc hPh hinj hfix ω hω1 hfo
  refine ⟨χ, h1, fun f hf t x => ?_⟩
  rw [hω f hf t x]
  have : χ.χ (1, Units.map (FiniteAdeleInclusion₃ F L).toMonoidHom t) = (ω.χ (1, t))⁻¹ := h2 t
  rw [this, Units.inv_mul_cancel_left]
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField Topology Classical
open NumberField Matrix AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
abbrev sc (z : (FiniteAdeles₄ L)ˣ) : FiniteAdelicGL2 L := GeneralLinearGroup.scalar (Fin 2) z
theorem sc_comm (z : (FiniteAdeles₄ L)ˣ) (x : FiniteAdelicGL2 L) : x * sc z = sc z * x :=
  Units.ext (Matrix.scalar_commute (z : FiniteAdeles₄ L) (fun _ => Commute.all _ _) x.val).symm.eq
theorem sc_mul (a b : (FiniteAdeles₄ L)ˣ) : sc (a * b) = sc a * sc b := map_mul _ a b
variable (C : AdConj L)
def IsUnitaryScaling (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ) : Prop := bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1
variable {C}
theorem Nn_mul {d d' : FiniteAdelicGL2 F} {z z' : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) (h' : IsUnitaryScaling C d' z') : IsUnitaryScaling C (d * d') (z * z') := by
  have : bcI F L (GeneralLinearGroup.det (d * d')) * (z * z' * C.u (z * z')) =
      (bcI F L (GeneralLinearGroup.det d) * (z * C.u z)) * (bcI F L (GeneralLinearGroup.det d') * (z' * C.u z')) := by
    rw [map_mul, map_mul, map_mul]; ac_rfl
  rw [IsUnitaryScaling, this, h, h', one_mul]
theorem Nn_inv {d : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) : IsUnitaryScaling C d⁻¹ z⁻¹ := by
  have : bcI F L (GeneralLinearGroup.det d⁻¹) * (z⁻¹ * C.u z⁻¹) =
      (bcI F L (GeneralLinearGroup.det d) * (z * C.u z))⁻¹ := by
    rw [map_inv, map_inv, map_inv, mul_inv, mul_inv]
  rw [IsUnitaryScaling, this, h, inv_one]
variable (C) in
variable (F) in
structure Dat where
  Φ : U2 C → ℂ
  ρ : (FiniteAdeles₄ L)ˣ →* ℂˣ
  ψ : U1 C →* ℂˣ
  c7 : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔ IsUnitaryScaling C d z
  hz : ∀ (u : U1 C) (g g' : U2 C), g'.1 = g.1 * sc u.1 → Φ g' = ψ u * Φ g
  hρ : ∀ u : U1 C, ρ u.1 = (ψ u)⁻¹
variable (D : Dat F C)
def Dat.gz (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ) (h : IsUnitaryScaling C d z) : U2 C := ⟨bc F L d * sc z, (D.c7 d z).2 h⟩
theorem Dat.unitaryScalingElement_mul {d d' : FiniteAdelicGL2 F} {z z' : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) (h' : IsUnitaryScaling C d' z') :
    D.gz (d * d') (z * z') (Nn_mul h h') = D.gz d z h * D.gz d' z' h' := Subtype.ext (by
  show bc F L (d * d') * sc (z * z') = bc F L d * sc z * (bc F L d' * sc z')
  rw [map_mul, sc_mul, mul_assoc, mul_assoc, ← mul_assoc (bc F L d') (sc z), sc_comm z (bc F L d'), mul_assoc])
theorem Dat.val_indep {d : FiniteAdelicGL2 F} {z z' : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) (h' : IsUnitaryScaling C d z') :
    D.Φ (D.gz d z' h') * D.ρ z' = D.Φ (D.gz d z h) * D.ρ z := by
  have e : z * C.u z = z' * C.u z' := mul_left_cancel (h.trans h'.symm)
  have hu : z' * z⁻¹ ∈ U1 C := by
    show z' * z⁻¹ * C.u (z' * z⁻¹) = 1
    have : z' * z⁻¹ * C.u (z' * z⁻¹) = (z' * C.u z') * (z * C.u z)⁻¹ := by
      rw [map_mul, map_inv, mul_inv]; ac_rfl
    rw [this, ← e, mul_inv_cancel]
  have h1 := D.hz ⟨_, hu⟩ (D.gz d z h) (D.gz d z' h') (by
    show bc F L d * sc z' = bc F L d * sc z * sc (z' * z⁻¹)
    rw [mul_assoc, ← sc_mul, mul_comm z' z⁻¹, mul_inv_cancel_left])
  have h2 : D.ρ z' = D.ρ z * (D.ψ ⟨_, hu⟩)⁻¹ := by
    rw [← D.hρ ⟨_, hu⟩, ← map_mul]
    congr 1
    show z' = z * (z' * z⁻¹)
    rw [mul_comm z' z⁻¹, mul_inv_cancel_left]
  rw [h1, h2, Units.val_mul]
  have : ((D.ψ ⟨_, hu⟩ : ℂˣ) : ℂ) * (((D.ψ ⟨_, hu⟩)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
  linear_combination (D.Φ (D.gz d z h) * (D.ρ z : ℂ)) * this
def Dat.F0 (d : FiniteAdelicGL2 F) : ℂ := if h : ∃ z, IsUnitaryScaling C d z then D.Φ (D.gz d h.choose h.choose_spec) * D.ρ h.choose else 0
theorem Dat.F0_eq {d : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) : D.F0 d = D.Φ (D.gz d z h) * D.ρ z := by
  have hx : ∃ z, IsUnitaryScaling C d z := ⟨z, h⟩
  rw [Dat.F0, dif_pos hx]
  exact D.val_indep h hx.choose_spec
theorem Dat.F0_mul {d d' : FiniteAdelicGL2 F} {z z' : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) (h' : IsUnitaryScaling C d' z') :
    D.F0 (d * d') = D.Φ (D.gz d z h * D.gz d' z' h') * (D.ρ z * D.ρ z' : ℂˣ) := by
  rw [D.F0_eq (Nn_mul h h'), D.unitaryScalingElement_mul h h', map_mul]
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
section
open scoped NumberField Topology Classical
open NumberField Matrix AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable (C : AdConj L) (Q : Quat F)
def IsRationalTimesNormDet (x d : FiniteAdelicGL2 F) : Prop := ∃ γ ∈ Q.Γ, (∃ z, IsUnitaryScaling C d z) ∧ x = γ * d
variable {C Q}
theorem Pp_mul_left_of_mem {γ x d : FiniteAdelicGL2 F} (hγ : γ ∈ Q.Γ) (h : IsRationalTimesNormDet C Q x d) : IsRationalTimesNormDet C Q (γ * x) d := by
  obtain ⟨γ', h1, h2, rfl⟩ := h
  exact ⟨γ * γ', mul_mem hγ h1, h2, by rw [mul_assoc]⟩
theorem Pp_mul_right_of_Nn {x d k : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (hk : IsUnitaryScaling C k z) (h : IsRationalTimesNormDet C Q x d) : IsRationalTimesNormDet C Q (x * k) (d * k) := by
  obtain ⟨γ, h1, ⟨z', h2⟩, rfl⟩ := h
  exact ⟨γ, h1, ⟨_, Nn_mul h2 hk⟩, by rw [mul_assoc]⟩
theorem Pp_self_of_Nn {d : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (h : IsUnitaryScaling C d z) : IsRationalTimesNormDet C Q d d := ⟨1, one_mem _, ⟨z, h⟩, by rw [one_mul]⟩
variable (D : Dat F C) (Q)
def Dat.f (x : FiniteAdelicGL2 F) : ℂ := if h : ∃ d, IsRationalTimesNormDet C Q x d then D.F0 h.choose else 0
variable {Q}
variable (hL : ∀ γ ∈ Q.Γ, ∀ (d : FiniteAdelicGL2 F) (z z' : (FiniteAdeles₄ L)ˣ), IsUnitaryScaling C d z → IsUnitaryScaling C (γ * d) z' → D.F0 (γ * d) = D.F0 d)
include hL
theorem Dat.f_eq {x d : FiniteAdelicGL2 F} (h : IsRationalTimesNormDet C Q x d) : D.f Q x = D.F0 d := by
  have hx : ∃ d, IsRationalTimesNormDet C Q x d := ⟨d, h⟩
  rw [Dat.f, dif_pos hx]
  obtain ⟨γ, h1, ⟨z, h2⟩, e⟩ := h
  obtain ⟨γ', h1', ⟨z', h2'⟩, e'⟩ := hx.choose_spec
  have e2 : hx.choose = (γ'⁻¹ * γ) * d := by
    have e3 : γ' * hx.choose = γ * d := e'.symm.trans e
    rw [mul_assoc, ← e3, inv_mul_cancel_left]
  have h3 := h2'
  rw [e2] at h3 ⊢
  exact hL _ (mul_mem (inv_mem h1') h1) d z _ h2 h3
omit hL in
theorem Dat.f_out {x : FiniteAdelicGL2 F} (h : ¬ ∃ d, IsRationalTimesNormDet C Q x d) : D.f Q x = 0 := dif_neg h
theorem Dat.f_left {γ : FiniteAdelicGL2 F} (hγ : γ ∈ Q.Γ) (x : FiniteAdelicGL2 F) : D.f Q (γ * x) = D.f Q x := by
  by_cases h : ∃ d, IsRationalTimesNormDet C Q x d
  · obtain ⟨d, hd⟩ := h
    rw [D.f_eq hL hd, D.f_eq hL (Pp_mul_left_of_mem hγ hd)]
  · have h' : ¬ ∃ d, IsRationalTimesNormDet C Q (γ * x) d := fun ⟨d, hd⟩ => h ⟨d, by
      have := Pp_mul_left_of_mem (inv_mem hγ) hd
      rwa [inv_mul_cancel_left] at this⟩
    rw [D.f_out h, D.f_out h']
theorem Dat.f_right {K : Subgroup (U2 C)} (hK : ∀ g ∈ K, ∀ x, D.Φ (x * g) = D.Φ x) {k : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ}
    (hk : IsUnitaryScaling C k z) (hg : D.gz k z hk ∈ K) (hz : D.ρ z = 1) (x : FiniteAdelicGL2 F) : D.f Q (x * k) = D.f Q x := by
  by_cases h : ∃ d, IsRationalTimesNormDet C Q x d
  · obtain ⟨d, hd⟩ := h
    rw [D.f_eq hL hd, D.f_eq hL (Pp_mul_right_of_Nn hk hd)]
    obtain ⟨γ, -, ⟨z', h2⟩, -⟩ := hd
    rw [D.F0_mul h2 hk, hK _ hg, hz, mul_one, D.F0_eq h2]
  · have h' : ¬ ∃ d, IsRationalTimesNormDet C Q (x * k) d := fun ⟨d, hd⟩ => h ⟨d * k⁻¹, by
      have := Pp_mul_right_of_Nn (Nn_inv hk) hd
      rwa [mul_inv_cancel_right] at this⟩
    rw [D.f_out h, D.f_out h']
theorem Dat.f_cen (hcu : ∀ t, C.u (bcI F L t) = bcI F L t) (t : (FiniteAdeles₄ F)ˣ) (x : FiniteAdelicGL2 F) :
    (D.ρ (bcI F L t) : ℂ) * D.f Q (x * GeneralLinearGroup.scalar (Fin 2) t) = D.f Q x := by
  set st : FiniteAdelicGL2 F := GeneralLinearGroup.scalar (Fin 2) t with hst
  set b := bcI F L t with hb
  have hcb : C.u b = b := hcu t
  have hdet : GeneralLinearGroup.det st = t ^ 2 := Units.ext (by simp [hst, GeneralLinearGroup.scalar, pow_two])
  have hN : IsUnitaryScaling C st b⁻¹ := by
    show bcI F L (GeneralLinearGroup.det st) * (b⁻¹ * C.u b⁻¹) = 1
    rw [hdet, map_pow, map_inv, hcb, ← hb, pow_two]
    group
  have hbc : bc F L st = sc b := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    show FiniteAdeleInclusion₃ F L ((GeneralLinearGroup.scalar (Fin 2) t).val i j) = (sc b).val i j
    by_cases h : i = j <;> simp [h, GeneralLinearGroup.scalar, hb, bcI]
  have hone : D.gz st b⁻¹ hN = 1 := Subtype.ext (by
    show bc F L st * sc b⁻¹ = 1
    rw [hbc, ← sc_mul, mul_inv_cancel]
    exact map_one _)
  have hN' : IsUnitaryScaling C st⁻¹ b := by simpa using Nn_inv hN
  by_cases h : ∃ d, IsRationalTimesNormDet C Q x d
  · obtain ⟨d, hd⟩ := h
    rw [D.f_eq hL hd, D.f_eq hL (Pp_mul_right_of_Nn hN hd)]
    obtain ⟨γ, -, ⟨z', h2⟩, -⟩ := hd
    rw [D.F0_mul h2 hN, hone, mul_one, D.F0_eq h2, map_inv, Units.val_mul]
    have : (D.ρ b : ℂ) * ((D.ρ b)⁻¹ : ℂˣ) = 1 := Units.mul_inv _
    linear_combination (D.Φ (D.gz d z' h2) * (D.ρ z' : ℂ)) * this
  · have h' : ¬ ∃ d, IsRationalTimesNormDet C Q (x * st) d := fun ⟨d, hd⟩ => h ⟨d * st⁻¹, by
      have := Pp_mul_right_of_Nn hN' hd
      rwa [mul_inv_cancel_right] at this⟩
    rw [D.f_out h, D.f_out h', mul_zero]
omit hL in
theorem Dat.F0_U (g : U2 C) {d : FiniteAdelicGL2 F} {z : (FiniteAdeles₄ L)ˣ} (e : g.1 = bc F L d * sc z) :
    ∃ h : IsUnitaryScaling C d z, D.F0 d = D.Φ g * D.ρ z := by
  have h : IsUnitaryScaling C d z := (D.c7 d z).1 (e ▸ g.2)
  refine ⟨h, ?_⟩
  rw [D.F0_eq h]
  congr 2
  exact Subtype.ext e.symm
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
section
open scoped NumberField Topology Classical
open NumberField Matrix AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable {C : AdConj L} {Q : Quat F} (D : Dat F C)
theorem continuous_baseChange (hPh : Continuous (FiniteAdeleInclusion₃ F L)) : Continuous (bc F L) :=
  Continuous.units_map _ (Continuous.matrix_map continuous_id hPh)
theorem cont_sc : Continuous (sc (L := L)) := by
  have c1 : Continuous fun z : (FiniteAdeles₄ L)ˣ => (sc z).val := by
    have : (fun z : (FiniteAdeles₄ L)ˣ => (sc z).val) = fun z => Matrix.diagonal fun _ => z.val := by
      funext z
      ext i j
      by_cases h : i = j <;> simp [h, GeneralLinearGroup.scalar]
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => Units.continuous_val)
  refine Units.continuous_iff.2 ⟨c1, ?_⟩
  have : (fun z : (FiniteAdeles₄ L)ˣ => ((sc z)⁻¹ : FiniteAdelicGL2 L).val) = (fun z : (FiniteAdeles₄ L)ˣ => (sc z).val) ∘ fun z => z⁻¹ := by
    funext z
    show ((sc z)⁻¹ : FiniteAdelicGL2 L).val = (sc z⁻¹).val
    rw [sc, sc, map_inv]
  exact this ▸ c1.comp continuous_inv
theorem cont_det : Continuous (GeneralLinearGroup.det (n := Fin 2) (R := FiniteAdeles₄ F)) := by
  have c1 : Continuous fun k : FiniteAdelicGL2 F => (GeneralLinearGroup.det k).val := by
    show Continuous fun k : FiniteAdelicGL2 F => k.val.det
    exact Continuous.matrix_det Units.continuous_val
  refine Units.continuous_iff.2 ⟨c1, ?_⟩
  have : (fun k : FiniteAdelicGL2 F => ((GeneralLinearGroup.det k)⁻¹ : (FiniteAdeles₄ F)ˣ).val) =
      (fun k : FiniteAdelicGL2 F => (GeneralLinearGroup.det k).val) ∘ fun k => k⁻¹ := by
    funext k
    show ((GeneralLinearGroup.det k)⁻¹ : (FiniteAdeles₄ F)ˣ).val = (GeneralLinearGroup.det k⁻¹).val
    rw [map_inv]
  exact this ▸ c1.comp continuous_inv
theorem extendedForm_rational_mul_of_isUnitaryScaling (hdet : ∀ e : Q.D, (Q.ι e).det = algebraMap F _ (Q.reducedNorm₂ e))
    (hn : ∀ d : Q.Dˣ, Q.u d ∈ NormDeterminantSubgroup F C → ∃ a : L, algebraMap F L (Q.reducedNorm₂ d) = a * star a)
    (hΔ : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : Lˣ),
      g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a))
    (hl : ∀ δ ∈ Q.ΔU C, ∀ x, D.Φ (δ * x) = D.Φ x) (hρ : ∀ b : Lˣ, D.ρ (HeckeCharacterExtension₃.io L b) = 1) :
    ∀ γ ∈ Q.Γ, ∀ (d : FiniteAdelicGL2 F) (z z' : (FiniteAdeles₄ L)ˣ), IsUnitaryScaling C d z → IsUnitaryScaling C (γ * d) z' → D.F0 (γ * d) = D.F0 d := by
  rintro _ ⟨e, rfl⟩ d z z' h h'
  have hG : Q.u e ∈ NormDeterminantSubgroup F C := by
    refine ⟨z * z'⁻¹, ?_⟩
    have e1 : bcI F L (GeneralLinearGroup.det d) = (z * C.u z)⁻¹ := eq_inv_of_mul_eq_one_left h
    have e2 : bcI F L (GeneralLinearGroup.det (Q.u e * d)) * (z' * C.u z') = 1 := h'
    rw [map_mul, map_mul, e1] at e2
    have e3 : bcI F L (GeneralLinearGroup.det (Q.u e)) = (z * C.u z) * (z' * C.u z')⁻¹ := by
      have e4 := eq_inv_of_mul_eq_one_left e2
      rw [mul_inv_eq_iff_eq_mul] at e4
      rw [e4, mul_comm]
    show z * z'⁻¹ * C.u (z * z'⁻¹) = _
    rw [e3, map_mul, map_inv, mul_inv]; ac_rfl
  obtain ⟨a, ha⟩ := hn e hG
  have fermat_det_isNthPower : (GeneralLinearGroup.det (Q.u e)).val = algebraMap F (FiniteAdeles₄ F) (Q.reducedNorm₂ e) := hdet e.val
  have n0 : Q.reducedNorm₂ e.val ≠ 0 := fun h0 => (GeneralLinearGroup.det (Q.u e)).ne_zero (by rw [fermat_det_isNthPower, h0, map_zero])
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, map_eq_zero] at ha
    exact n0 ha
  let b : Lˣ := (Units.mk0 a a0)⁻¹
  have hbv : (b : L) = a⁻¹ := rfl
  have hNe : IsUnitaryScaling C (Q.u e) (HeckeCharacterExtension₃.io L b) := by
    refine Units.ext ?_
    show FiniteAdeleInclusion₃ F L (GeneralLinearGroup.det (Q.u e)).val * (algebraMap L (FiniteAdeles₄ L) b * C.c (algebraMap L (FiniteAdeles₄ L) b)) = 1
    rw [fermat_det_isNthPower, HeckeCharacterExtension₃.pa, ha, HeckeCharacterExtension₃.adConj_algebraMap, ← map_mul, ← map_mul, hbv, star_inv₀]
    have sa : star a ≠ 0 := by simpa using a0
    field_simp
    exact map_one _
  have hmem : D.gz (Q.u e) (HeckeCharacterExtension₃.io L b) hNe ∈ Q.ΔU C := (hΔ _).2 ⟨e, b, rfl⟩
  rw [D.F0_mul hNe h, hl _ hmem, hρ, one_mul, D.F0_eq h]
theorem f_level (hPh : Continuous (FiniteAdeleInclusion₃ F L)) (hGN : IsOpen (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)))
    (h5 : ∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V', (∃ z, bcI F L t = z * C.u z) →
      ∃ z ∈ V, bcI F L t = z * C.u z)
    (hρo : IsOpen {z | D.ρ z = 1})
    (hL : ∀ γ ∈ Q.Γ, ∀ (d : FiniteAdelicGL2 F) (z z' : (FiniteAdeles₄ L)ˣ), IsUnitaryScaling C d z → IsUnitaryScaling C (γ * d) z' → D.F0 (γ * d) = D.F0 d)
    {K : Subgroup (U2 C)} (oK : IsOpen (K : Set (U2 C))) (hK : ∀ g ∈ K, ∀ x, D.Φ (x * g) = D.Φ x) :
    ∃ K1 : Subgroup (FiniteAdelicGL2 F), IsOpen (K1 : Set (FiniteAdelicGL2 F)) ∧ ∀ k ∈ K1, ∀ x, D.f Q (x * k) = D.f Q x := by
  obtain ⟨O, hO, hOK⟩ := isOpen_induced_iff.1 oK
  have cΛ : Continuous fun p : FiniteAdelicGL2 F × (FiniteAdeles₄ L)ˣ => bc F L p.1 * sc p.2 :=
    ((continuous_baseChange hPh).comp continuous_fst).mul (cont_sc.comp continuous_snd)
  have h1O : (1 : FiniteAdelicGL2 L) ∈ O := by
    have : (1 : U2 C) ∈ (K : Set (U2 C)) := one_mem K
    rw [← hOK] at this
    exact this
  have hpre : (fun p : FiniteAdelicGL2 F × (FiniteAdeles₄ L)ˣ => bc F L p.1 * sc p.2) ⁻¹' O ∈ 𝓝 ((1, 1) : FiniteAdelicGL2 F × (FiniteAdeles₄ L)ˣ) :=
    cΛ.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa [sc] using h1O))
  obtain ⟨N1, hN1, V1, hV1, hsub⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨V', hV', h5'⟩ := h5 (V1 ∩ {z | D.ρ z = 1}) (inter_mem hV1 (hρo.mem_nhds (map_one _)))
  let K1 : Subgroup (FiniteAdelicGL2 F) :=
    { carrier := {k | ∀ x, D.f Q (x * k) = D.f Q x}
      mul_mem' := fun {a b} ha hb x => by rw [← mul_assoc, hb, ha]
      one_mem' := fun x => by rw [mul_one]
      inv_mem' := fun {a} ha x => by
        have := ha (x * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have contDiffAt_section_inv : Continuous fun k : FiniteAdelicGL2 F => (GeneralLinearGroup.det k)⁻¹ := cont_det.inv
  have hN : N1 ∩ (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)) ∩ (fun k : FiniteAdelicGL2 F => (GeneralLinearGroup.det k)⁻¹) ⁻¹' V' ∈ 𝓝 (1 : FiniteAdelicGL2 F) :=
    inter_mem (inter_mem hN1 (hGN.mem_nhds (one_mem _)))
      ((contDiffAt_section_inv.continuousAt (x := 1)).preimage_mem_nhds (by simpa using hV'))
  refine ⟨K1, Subgroup.isOpen_of_mem_nhds K1 (g := 1) (mem_of_superset hN ?_), fun k hk => hk⟩
  rintro k ⟨⟨k1, k2⟩, k3⟩
  obtain ⟨y, hy⟩ := k2
  have hy' : y * C.u y = bcI F L (GeneralLinearGroup.det k) := hy
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := h5' _ k3 ⟨y⁻¹, by
    rw [map_inv, ← hy', map_inv, mul_inv]⟩
  have hNk : IsUnitaryScaling C k z := by
    show bcI F L (GeneralLinearGroup.det k) * (z * C.u z) = 1
    rw [← z3, map_inv, mul_inv_cancel]
  have hg : D.gz k z hNk ∈ K := by
    have hs : (k, z) ∈ (fun p : FiniteAdelicGL2 F × (FiniteAdeles₄ L)ˣ => bc F L p.1 * sc p.2) ⁻¹' O := hsub (show (k, z) ∈ N1 ×ˢ V1 from ⟨k1, z1⟩)
    have h2 : bc F L k * sc z ∈ O := Set.mem_preimage.1 hs
    have h3 : D.gz k z hNk ∈ (K : Set (U2 C)) := by
      rw [← hOK]
      exact h2
    exact h3
  exact D.f_right hL hK hNk hg z2
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
section
open scoped NumberField Topology Classical
open NumberField Matrix AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
open QuaternionJacquetLanglands.QuaternionInnerProduct
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable (F) in
structure Hy (C : AdConj L) (Q : Quat F) : Prop where
  hd : Module.finrank F L = 2
  cC : Continuous C.c
  cPh : Continuous (FiniteAdeleInclusion₃ F L)
  fix : ∀ x, C.c x = x ↔ x ∈ (FiniteAdeleInclusion₃ F L).range
  n5 : ∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V', (∃ z, bcI F L t = z * C.u z) →
    ∃ z ∈ V, bcI F L t = z * C.u z
  oGN : IsOpen (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F))
  c7 : ∀ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), bc F L d * sc z ∈ U2 C ↔ IsUnitaryScaling C d z
  c8 : ∀ g : U2 C, ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ), g.1 = bc F L d * sc z
  dU : ∀ g : U2 C, g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : Lˣ),
    g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a)
  nm : ∀ d : Q.Dˣ, Q.u d ∈ NormDeterminantSubgroup F C → ∃ a : L, algebraMap F L (Q.reducedNorm₂ d) = a * star a
  det : ∀ e : Q.D, (Q.ι e).det = algebraMap F _ (Q.reducedNorm₂ e)
  ss : ∀ W ≤ FormsOfOpenLevel Q.Γ ℂ, (∀ g, ∀ f ∈ W, SymplecticTransfer.rt g f ∈ W) → W ≤ sSup {σ | Const Q.Γ σ ∧ σ ≤ W}
  res : ∀ (σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (χ : Hecke L), Const Q.Γ σ → Pair σ χ → ∀ f ∈ σ, ∃ Φ ∈ Res C σ χ, Ext F C χ f Φ
variable {C : AdConj L} {Q : Quat F}
abbrev Tsum (C : AdConj L) (Q : Quat F) : Submodule ℂ (U2 C → ℂ) :=
  ⨆ p : {p : Submodule ℂ (FiniteAdelicGL2 F → ℂ) × Hecke L // Const Q.Γ p.1 ∧ Pair p.1 p.2}, Res C p.1.1 p.1.2
theorem sc_U (H : Hy F C Q) (u : U1 C) : sc u.1 ∈ U2 C := by
  have h : IsUnitaryScaling C (1 : FiniteAdelicGL2 F) u.1 := by
    show bcI F L (GeneralLinearGroup.det (1 : FiniteAdelicGL2 F)) * (u.1 * C.u u.1) = 1
    rw [map_one, map_one, one_mul]
    exact u.2
  have := (H.c7 1 u.1).2 h
  rwa [map_one, one_mul] at this
def ze (H : Hy F C Q) : U1 C →* U2 C where
  toFun u := ⟨sc u.1, sc_U H u⟩
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.scalar (Fin 2)))
  map_mul' a b := Subtype.ext (sc_mul _ _)
theorem unitaryCenter_mul_comm (H : Hy F C Q) (u : U1 C) (g : U2 C) : ze H u * g = g * ze H u :=
  Subtype.ext (sc_comm u.1 g.1).symm
theorem continuous_unitaryCenter (H : Hy F C Q) : Continuous (ze H) :=
  Continuous.subtype_mk (cont_sc.comp continuous_subtype_val) _
theorem mkD (H : Hy F C Q) {K : Subgroup (U2 C)} (oK : IsOpen (K : Set (U2 C))) {Φ : U2 C → ℂ}
    (hΦ : Φ ∈ FormsOfLevel₃ (Q.ΔU C) ℂ K) (h0 : Φ ≠ 0) (c : U1 C → ℂ) (hc : ∀ z, SymplecticTransfer.rt (ze H z) Φ = c z • Φ) :
    ∃ (χ : Hecke L) (D : Dat F C), D.Φ = Φ ∧ (∀ x, χ.χ (x, 1) = 1) ∧ (∀ z, D.ρ z = χ.χ (1, C.u z)) ∧
      IsOpen {z | D.ρ z = 1} := by
  obtain ⟨x0, hx0⟩ : ∃ x, Φ x ≠ 0 := by
    by_contra! h
    exact h0 (funext h)
  have hΦc : ∀ u x, Φ (x * ze H u) = c u * Φ x := fun u x => congrFun (hc u) x
  have hc1 : c 1 = 1 := by
    have := hΦc 1 x0
    rw [map_one, mul_one] at this
    exact mul_right_cancel₀ hx0 (by rw [one_mul]; exact this.symm)
  have hcm : ∀ a b, c (a * b) = c a * c b := fun a b => by
    have e1 := hΦc (a * b) x0
    rw [map_mul, ← mul_assoc, hΦc b, hΦc a] at e1
    exact mul_right_cancel₀ hx0 (by rw [← e1]; ring)
  let ψ : U1 C →* ℂˣ := (⟨⟨c, hc1⟩, hcm⟩ : U1 C →* ℂ).toHomUnits
  have ψc : ∀ u, (ψ u : ℂ) = c u := fun u => rfl
  have one_of : ∀ u, Φ (x0 * ze H u) = Φ x0 → ψ u = 1 := fun u h => Units.ext (by
    rw [ψc, Units.val_one]
    rw [hΦc] at h
    exact mul_right_cancel₀ hx0 (by rw [h, one_mul]))
  have hk : IsOpen (ψ.ker : Set (U1 C)) := by
    have o1 : IsOpen (K.comap (ze H) : Set (U1 C)) := oK.preimage (continuous_unitaryCenter H)
    exact Subgroup.isOpen_mono (fun u hu => MonoidHom.mem_ker.2 (one_of u (hΦ.2 _ hu x0))) o1
  have hr : ∀ (u : U1 C) (a : L), u.1.val = algebraMap L (FiniteAdeles₄ L) a → ψ u = 1 := fun u a e => by
    have a0 : a ≠ 0 := by
      rintro rfl
      exact u.1.ne_zero (by rw [e, map_zero])
    have hm : ze H u ∈ Q.ΔU C := (H.dU _).2 ⟨1, Units.mk0 a a0, by
      have e2 : Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom (Units.mk0 a a0) = u.1 := Units.ext e.symm
      rw [e2, map_one, map_one, one_mul]
      rfl⟩
    refine one_of u ?_
    rw [← unitaryCenter_mul_comm H u x0]
    exact hΦ.1 _ hm x0
  obtain ⟨χ, h1, h2, h3⟩ := HeckeCharacterExtension₃.ext1 C H.hd H.cC ψ hk hr
  have cu : Continuous C.u := Continuous.units_map _ H.cC
  refine ⟨χ, ⟨Φ, (χ.χ.comp (MonoidHom.inr _ _)).comp C.u, ψ, H.c7, fun u g g' e => ?_, fun u => ?_⟩, rfl, h1,
    fun z => rfl, h3.preimage cu⟩
  · have : g' = g * ze H u := Subtype.ext e
    rw [this, hΦc, ψc]
  · show χ.χ (1, C.u u.1) = (ψ u)⁻¹
    have e1 : C.u u.1 = u.1⁻¹ := eq_inv_of_mul_eq_one_right u.2
    have e2 : ((1, (u.1)⁻¹) : AutomorphicRepresentationsGL.IdeleGroup₃ L) = ((1, u.1) : AutomorphicRepresentationsGL.IdeleGroup₃ L)⁻¹ := Prod.ext (by simp) rfl
    rw [e1, e2, map_inv, h2]
theorem heckeCharacter_conj_principal_eq_one (C : AdConj L) {χ : Hecke L} (h1 : ∀ x, χ.χ (x, 1) = 1) (b : Lˣ) : χ.χ (1, C.u (HeckeCharacterExtension₃.io L b)) = 1 := by
  let b' : Lˣ := Units.map (starRingEnd L).toMonoidHom b
  have e1 : C.u (HeckeCharacterExtension₃.io L b) = HeckeCharacterExtension₃.io L b' := Units.ext (C.ext b)
  have := χ.triv b'
  have e2 : AutomorphicRepresentationsGL.principalIdele₂ L b' = ((AutomorphicRepresentationsGL.principalIdele₂ L b').1, 1) * (1, HeckeCharacterExtension₃.io L b') := Prod.ext (by simp) (by simp; rfl)
  rw [e2, map_mul, h1, one_mul] at this
  rw [e1]
  exact this
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
end
end
section
open scoped NumberField Topology Classical
open NumberField Matrix AutomorphyLiftingStatement UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.QuaternionFormEigenspaces
open QuaternionJacquetLanglands.QuaternionInnerProduct
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable {C : AdConj L} {Q : Quat F}
def Wχ (C : AdConj L) (Q : Quat F) (χ : Hecke L) : Submodule ℂ (FiniteAdelicGL2 F → ℂ) where
  carrier := {h | h ∈ FormsOfOpenLevel Q.Γ ℂ ∧ ∀ (t : (FiniteAdeles₄ F)ˣ) x, (χ.χ (1, Units.map (FiniteAdeleInclusion₃ F L).toMonoidHom t) : ℂ) *
    h (x * GeneralLinearGroup.scalar _ t) = h x}
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun t x => by
    rw [Pi.add_apply, Pi.add_apply, mul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨zero_mem _, fun t x => by simp⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem _ r ha.1, fun t x => by
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, ha.2]⟩
theorem rightTranslation_mem_characterSpace {χ : Hecke L} (g : FiniteAdelicGL2 F) {h : FiniteAdelicGL2 F → ℂ} (hh : h ∈ Wχ C Q χ) : SymplecticTransfer.rt g h ∈ Wχ C Q χ :=
  ⟨rt_mem_SF_complex _ hh.1 g, fun t x => by
    have sF : g * GeneralLinearGroup.scalar (Fin 2) t = GeneralLinearGroup.scalar (Fin 2) t * g :=
      Units.ext (Matrix.scalar_commute (t : FiniteAdeles₄ F) (fun _ => Commute.all _ _) g.val).symm.eq
    show _ * h (x * GeneralLinearGroup.scalar _ t * g) = h (x * g)
    rw [mul_assoc, ← sF, ← mul_assoc, hh.2]⟩
def Eχ (C : AdConj L) (Q : Quat F) (χ : Hecke L) : Submodule ℂ (FiniteAdelicGL2 F → ℂ) where
  carrier := {h | ∃ Ψ ∈ Tsum C Q, Ext F C χ h Ψ}
  add_mem' := fun {a b} ⟨Ψ, h1, h2⟩ ⟨Ψ', h1', h2'⟩ => ⟨Ψ + Ψ', add_mem h1 h1', fun g d z e => by
    rw [Pi.add_apply, add_mul, h2 g d z e, h2' g d z e]; rfl⟩
  zero_mem' := ⟨0, zero_mem _, fun g d z e => by simp⟩
  smul_mem' := fun r a ⟨Ψ, h1, h2⟩ => ⟨r • Ψ, Submodule.smul_mem _ r h1, fun g d z e => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, h2 g d z e]; rfl⟩
theorem W_le_E (H : Hy F C Q) {χ : Hecke L} (h1 : ∀ x, χ.χ (x, 1) = 1) : Wχ C Q χ ≤ Eχ C Q χ := by
  refine (H.ss (Wχ C Q χ) (fun h hh => hh.1) fun g f hf => rightTranslation_mem_characterSpace g hf).trans (sSup_le ?_)
  rintro σ ⟨hσ, hW⟩ f hf
  have hp : Pair σ χ := ⟨h1, fun f hf t x => (hW hf).2 t x⟩
  obtain ⟨Ψ, hΨ, he⟩ := H.res σ χ hσ hp f hf
  exact ⟨Ψ, Submodule.mem_iSup_of_mem (⟨(σ, χ), hσ, hp⟩ :
    {p : Submodule ℂ (FiniteAdelicGL2 F → ℂ) × Hecke L // Const Q.Γ p.1 ∧ Pair p.1 p.2}) hΨ, he⟩
theorem eig_mem (H : Hy F C Q) {K : Subgroup (U2 C)} (oK : IsOpen (K : Set (U2 C))) {Φ : U2 C → ℂ}
    (hΦ : Φ ∈ FormsOfLevel₃ (Q.ΔU C) ℂ K) (c : U1 C → ℂ) (hc : ∀ z, SymplecticTransfer.rt (ze H z) Φ = c z • Φ) : Φ ∈ Tsum C Q := by
  by_cases h0 : Φ = 0
  · rw [h0]; exact zero_mem _
  obtain ⟨χ, D, rfl, h1, hρ, hρo⟩ := mkD H oK hΦ h0 c hc
  have hL := extendedForm_rational_mul_of_isUnitaryScaling D H.det H.nm H.dU hΦ.1 fun b => by rw [hρ]; exact heckeCharacter_conj_principal_eq_one C h1 b
  obtain ⟨K1, oK1, hK1⟩ := f_level (Q := Q) D H.cPh H.oGN H.n5 hρo hL oK hΦ.2
  have hcu : ∀ t, C.u (bcI F L t) = bcI F L t := fun t => Units.ext ((H.fix _).2 ⟨_, rfl⟩)
  have hW : D.f Q ∈ Wχ C Q χ := ⟨(mem_formsOfOpenLevel_iff Q.Γ).2 ⟨K1, oK1, fun γ hγ x => D.f_left hL hγ x, fun k hk x => hK1 k hk x⟩,
    fun t x => by
      have := D.f_cen hL hcu t x
      rw [hρ, hcu] at this
      exact this⟩
  obtain ⟨Ψ, hΨ, he⟩ := W_le_E H h1 hW
  have e : Ψ = D.Φ := funext fun g => by
    obtain ⟨d, z, e⟩ := H.c8 g
    obtain ⟨hN, h2⟩ := D.F0_U g e
    have h3 := he g d z e
    rw [D.f_eq hL (Pp_self_of_Nn hN), h2, hρ] at h3
    exact mul_right_cancel₀ (Units.ne_zero _) h3
  rw [← e]; exact hΨ
end QuaternionJacquetLanglands.QuaternionFormEigenspaces
namespace QuaternionJacquetLanglands
theorem uSpan : Alg → FormsAdmissibleSemisimple → AdelicHilbert90 → UnitaryGroupLatticeProperties → UnitaryCharacterExtension → RestrictionToUnitaryGroup → UnitaryFormsSpannedByQuaternionic := by
  intro hA hS hH hU _ hR F L _ _ _ _ _ C Q hq hd
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10⟩ := hH F L C Q hq hd
  have H : QuaternionFormEigenspaces.Hy F C Q :=
    { hd := hd, cC := h1, cPh := h2, fix := h4, n5 := h5, oGN := h6, c7 := h7,
      c8 := fun g => (h8 g).imp fun d => Exists.imp fun z h => h.1, dU := h9, nm := h10,
      det := fun e => ((hA F Q).2.1 e).2.1, ss := fun W hW hs => (((hS F Q).2.2.1 W hW hs).1),
      res := fun σ χ hσ hp f hf => by
        obtain ⟨Φ, hΦ, -⟩ := ((hR F L C Q hq hd σ χ hσ hp).1 f hf)
        exact ⟨Φ, ((hR F L C Q hq hd σ χ hσ hp).2.1 Φ).2 ⟨f, hf, hΦ⟩, hΦ⟩ }
  have first : FormsOfOpenLevel (Q.ΔU C) ℂ ≤ QuaternionFormEigenspaces.Tsum C Q := by
    refine iSup₂_le fun K oK => ?_
    obtain ⟨X, hX⟩ := (hU F L C Q hq hd).2.2.2.2.2.2.1 K oK
    exact QuaternionFormEigenspaces.eig X hX (QuaternionFormEigenspaces.ze H) (QuaternionFormEigenspaces.unitaryCenter_mul_comm H) _ fun Φ hΦ c hc => QuaternionFormEigenspaces.eig_mem H oK hΦ c hc
  refine ⟨first, fun K η W hK hW => ?_⟩
  refine QuaternionFormEigenspaces.avg (Q.ΔU C) K hK η W hW _ (fun p => (hR F L C Q hq hd _ _ p.2.1 p.2.2).2.2.2.2.1)
    (fun p g f hf => (hR F L C Q hq hd _ _ p.2.1 p.2.2).2.2.2.2.2.2.1 g f hf) fun Φ hΦ => first ((hW Φ).1 hΦ).1
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem pa (a : F) : FiniteAdeleInclusion₃ F L (algebraMap F _ a) = algebraMap L _ (algebraMap F L a) :=
  IsDedekindDomain.FiniteAdeleRing.ext _ fun u => (ex_algebraMap_fu u).2 a
theorem inj : Function.Injective (FiniteAdeleInclusion₃ F L) := fun a b h => by
  have : AdeleTensorHom F L (a ⊗ₜ 1) = AdeleTensorHom F L (b ⊗ₜ 1) := by rw [Ps_tmul, Ps_tmul, h]
  exact Algebra.TensorProduct.includeLeft_injective (S := F) (algebraMap F L).injective (Ps_bij.1 this)
theorem dec {s : L} (sp : ∀ x : L, ∃ a b : F, x = algebraMap F L a + algebraMap F L b * s) (x : FiniteAdeles₄ L) :
    ∃ a b : FiniteAdeles₄ F, x = FiniteAdeleInclusion₃ F L a + FiniteAdeleInclusion₃ F L b * algebraMap L _ s := by
  obtain ⟨z, rfl⟩ := (Ps_bij (E := F) (K := L)).2 x
  induction z with
  | zero => exact ⟨0, 0, by simp⟩
  | add p q a b =>
    obtain ⟨x, y, a⟩ := a
    obtain ⟨x', y', b⟩ := b
    exact ⟨x + x', y + y', by rw [map_add, a, b, map_add, map_add]; ring⟩
  | tmul p q =>
    obtain ⟨a, b, rfl⟩ := sp q
    exact ⟨p * algebraMap F _ a, p * algebraMap F _ b, by
      rw [Ps_tmul, map_add, map_mul, map_mul, map_mul, pa, pa]; ring⟩
theorem c_s (C : AdConj L) {s : L} (hs : star s = -s) : C.c (algebraMap L _ s) = -algebraMap L _ s := by
  rw [C.ext, show IsCMField.complexConj L s = -s from hs, map_neg]
theorem two_s {s : L} (s0 : s ≠ 0) {x : FiniteAdeles₄ L} (h : (2 : FiniteAdeles₄ L) * (x * algebraMap L _ s) = 0) : x = 0 := by
  have : algebraMap L (FiniteAdeles₄ L) (2 * s) * x = 0 := by rw [map_mul, map_ofNat]; linear_combination h
  have := congrArg (algebraMap L (FiniteAdeles₄ L) (2 * s)⁻¹ * ·) this
  simp only [mul_zero] at this
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero s0), map_one, one_mul] at this
theorem c_fix (C : AdConj L) (hd : Module.finrank F L = 2) (x : FiniteAdeles₄ L) : C.c x = x ↔ x ∈ (FiniteAdeleInclusion₃ F L).range := by
  constructor
  · intro h
    obtain ⟨δ, s, e, hs, hδ, sp⟩ := AdelicConjugation₂.gen (F := F) (L := L) hd
    have s0 : s ≠ 0 := by
      rintro rfl
      obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
      have : δ = 0 := (algebraMap F L).injective (by rw [← e]; simp)
      simpa [this] using hδ w
    obtain ⟨a, b, rfl⟩ := dec sp x
    rw [map_add, map_mul, AdelicConjugation₂.adelicConj_baseAdele, AdelicConjugation₂.adelicConj_baseAdele, c_s C hs] at h
    have : FiniteAdeleInclusion₃ F L b = 0 := two_s s0 (by linear_combination -h)
    exact ⟨a, by rw [this]; simp⟩
  · rintro ⟨a, rfl⟩
    exact AdelicConjugation₂.adelicConj_baseAdele C a
theorem desc_M (C : AdConj L) (hd : Module.finrank F L = 2) (m : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L))
    (h : m.map C.c = m) : ∃ a : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F), a.map (FiniteAdeleInclusion₃ F L) = m := by
  have : ∀ i j, ∃ a, FiniteAdeleInclusion₃ F L a = m i j := fun i j =>
    (c_fix C hd _).1 (by simpa using congrFun (congrFun h i) j)
  choose a ha using this
  exact ⟨Matrix.of a, Matrix.ext fun i j => ha i j⟩
theorem desc_G (C : AdConj L) (hd : Module.finrank F L = 2) (h : FiniteAdelicGL2 L)
    (hh : GeneralLinearGroup.map C.c.toRingHom h = h) : ∃ d, h = bc F L d := by
  have h1 : h.val.map C.c = h.val := congrArg Units.val hh
  have h2 : (h⁻¹).val.map C.c = (h⁻¹).val := congrArg Units.val
    (by rw [map_inv, hh] : GeneralLinearGroup.map C.c.toRingHom h⁻¹ = h⁻¹)
  obtain ⟨a, ha⟩ := desc_M (F := F) C hd _ h1
  obtain ⟨b, hb⟩ := desc_M (F := F) C hd _ h2
  have key : ∀ x y : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F), (x * y).map (FiniteAdeleInclusion₃ F L) = 1 → x * y = 1 := fun x y e => by
    refine Matrix.map_injective (inj (F := F) (L := L)) ?_
    change (x * y).map _ = (1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)).map _
    rw [e]; exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  have mm : ∀ x y : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F), (x * y).map (FiniteAdeleInclusion₃ F L) = x.map (FiniteAdeleInclusion₃ F L) * y.map (FiniteAdeleInclusion₃ F L) :=
    fun x y => Matrix.map_mul
  refine ⟨⟨a, b, key _ _ ?_, key _ _ ?_⟩, Units.ext ?_⟩
  · rw [mm, ha, hb]; exact h.mul_inv
  · rw [mm, ha, hb]; exact h.inv_mul
  · exact ha.symm
theorem c_u (C : AdConj L) (z : (FiniteAdeles₄ L)ˣ) : (C.u z).val = C.c z.val := rfl
theorem map_conj_baseChange (C : AdConj L) (d : FiniteAdelicGL2 F) : GeneralLinearGroup.map C.c.toRingHom (bc F L d) = bc F L d := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  exact AdelicConjugation₂.adelicConj_baseAdele (F := F) C _
theorem map_sc (C : AdConj L) (z : (FiniteAdeles₄ L)ˣ) : GeneralLinearGroup.map C.c.toRingHom
    (GeneralLinearGroup.scalar (Fin 2) z) = GeneralLinearGroup.scalar (Fin 2) (C.u z) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  by_cases h : i = j <;> simp [h, GeneralLinearGroup.scalar, c_u]
theorem det_sc (z : (FiniteAdeles₄ L)ˣ) : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z) = z ^ 2 := by
  refine Units.ext ?_
  simp [GeneralLinearGroup.scalar]
theorem det_baseChange₃ (d : FiniteAdelicGL2 F) : GeneralLinearGroup.det (bc F L d) = bcI F L (GeneralLinearGroup.det d) := by
  refine Units.ext ?_
  exact ((FiniteAdeleInclusion₃ F L).map_det d.val).symm
theorem sc_comm (z : (FiniteAdeles₄ L)ˣ) (x : FiniteAdelicGL2 L) : x * GeneralLinearGroup.scalar _ z = GeneralLinearGroup.scalar _ z * x :=
  Units.ext (Matrix.scalar_commute (z : FiniteAdeles₄ L) (fun _ => Commute.all _ _) x.val).symm.eq
theorem sc_inj {a b : (FiniteAdeles₄ L)ˣ} (h : GeneralLinearGroup.scalar (Fin 2) a = GeneralLinearGroup.scalar (Fin 2) b) : a = b := by
  have : (GeneralLinearGroup.scalar (Fin 2) a).val 0 0 = (GeneralLinearGroup.scalar (Fin 2) b).val 0 0 := by rw [h]
  exact Units.ext (by simpa [GeneralLinearGroup.scalar] using this)
theorem c7 (C : AdConj L) (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ) : bc F L d * GeneralLinearGroup.scalar _ z ∈ U2 C ↔
    bcI F L (GeneralLinearGroup.det d) * (z * C.u z) = 1 := by
  have e : θ C (bc F L d * GeneralLinearGroup.scalar _ z) = bc F L d * GeneralLinearGroup.scalar _
      ((bcI F L (GeneralLinearGroup.det d) * C.u z) ⁻¹) := by
    change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom _))⁻¹ *
      GeneralLinearGroup.map C.c.toRingHom _ = _
    rw [map_mul, map_conj_baseChange, map_sc, map_mul, det_baseChange₃, det_sc, ← mul_assoc, ← sc_comm, mul_assoc, ← map_mul]
    congr 2
    rw [sq, mul_inv, mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]
  change θ C _ = _ ↔ _
  rw [e, MonoidHom.id_apply]
  constructor
  · intro h
    rw [mul_comm z, ← mul_assoc]
    exact mul_eq_one_iff_inv_eq.2 (sc_inj (mul_left_cancel h))
  · intro h
    congr 2
    rw [mul_comm z, ← mul_assoc] at h
    exact mul_eq_one_iff_inv_eq.1 h
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem ex_b : ∃ b : 𝓞 L, star (b : L) ≠ b := by
  by_contra! h
  have h' : ∀ a : 𝓞 L, star (algebraMap _ L a) = algebraMap _ L a := h
  have : ∀ x : L, star x = x := fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    rw [star_div₀, h', h']
  exact IsCMField.complexConj_ne_one L (AlgEquiv.ext this)
theorem ex_s : ∃ s : L, s ≠ 0 ∧ star s = -s := by
  obtain ⟨b, hb⟩ := ex_b (L := L)
  exact ⟨star (b : L) - b, sub_ne_zero.2 hb, by rw [star_sub, star_star, neg_sub]⟩
theorem ae_one {x : L} (x0 : x ≠ 0) : ∀ᶠ u : Pl L in cofinite, u.valuation L x = 1 := by
  have h1 := eventually_cofinite.2 (ad_ae (algebraMap L (Ad L) x))
  have h2 := eventually_cofinite.2 (ad_ae (algebraMap L (Ad L) x⁻¹))
  filter_upwards [h1, h2] with u a c
  have a' : u.valuation L x ≤ 1 := (v_alg u x).symm.trans_le a
  have c' : u.valuation L x⁻¹ ≤ 1 := (v_alg u _).symm.trans_le c
  rw [map_inv₀] at c'
  exact le_antisymm a' ((inv_le_one₀ (zero_lt_iff.2 (by simpa using x0))).1 c')
theorem ae_b : ∀ᶠ u : Pl L in cofinite, ∃ b : 𝓞 L, u.valuation L (star (b : L) - b) = 1 := by
  obtain ⟨b, hb⟩ := ex_b (L := L)
  exact (ae_one (sub_ne_zero.2 hb)).mono fun u h => ⟨b, h⟩
theorem loc_h (C : AdConj L) {u : Pl L} (hu : conjPlace L u = u) {s : L} (s0 : s ≠ 0) (hs : star s = -s) (l : Ew L u)
    (hl : l * cw C hu l = 1) : ∃ t : Ew L u, t ≠ 0 ∧ cw C hu t = l * t ∧
      (Valued.v l = 1 → (∃ b : 𝓞 L, u.valuation L (star (b : L) - b) = 1) → Valued.v t = 1) := by
  have hcc : ∀ a, cw C hu (cw C hu a) = a := localConj_localConj₂ C hu hu
  have hT : ∀ x, cw C hu (x + cw C hu l * cw C hu x) = l * (x + cw C hu l * cw C hu x) := fun x => by
    rw [map_add, map_mul, hcc, hcc]
    linear_combination (-cw C hu x) * hl
  by_cases hg : Valued.v l = 1 ∧ ∃ b : 𝓞 L, u.valuation L (star (b : L) - b) = 1
  · obtain ⟨v1, b, hb⟩ := hg
    have cl : Valued.v (cw C hu l) = 1 := (valuation_localConj C hu l).trans v1
    set B := algebraMap L (Ew L u) b with hB
    have Bv : Valued.v B ≤ 1 := (v_alg u _).trans_le (u.valuation_le_one b)
    have cB : cw C hu B = algebraMap L _ (star (b : L)) := cw_algebraMap_eq_algebraMap_star C hu _
    have Dv : Valued.v (cw C hu B - B) = 1 := by rw [cB, hB, ← map_sub, v_alg, hb]
    have t1 : Valued.v ((1 : Ew L u) + cw C hu l * cw C hu 1) ≤ 1 := by
      rw [map_one, mul_one]
      exact (Valuation.map_add _ _ _).trans (max_le (by simp) cl.le)
    by_cases h : Valued.v ((1 : Ew L u) + cw C hu l * cw C hu 1) = 1
    · exact ⟨_, fun e => by rw [e, map_zero] at h; exact zero_ne_one h, hT 1, fun _ _ => h⟩
    have lt : Valued.v ((1 : Ew L u) + cw C hu l * cw C hu 1) < 1 := lt_of_le_of_ne t1 h
    have e : B + cw C hu l * cw C hu B = B * ((1 : Ew L u) + cw C hu l * cw C hu 1) + cw C hu l * (cw C hu B - B) := by
      rw [map_one]; ring
    have v2 : Valued.v (B + cw C hu l * cw C hu B) = 1 := by
      rw [e, Valuation.map_add_eq_of_lt_right, map_mul, cl, Dv, one_mul]
      rw [map_mul, map_mul, cl, Dv, one_mul]
      exact (mul_le_of_le_one_left' Bv).trans_lt lt
    exact ⟨_, fun e => by rw [e, map_zero] at v2; exact zero_ne_one v2, hT B, fun _ _ => v2⟩
  · by_cases h : (1 : Ew L u) + cw C hu l * cw C hu 1 = 0
    · have l1 : cw C hu l = -1 := by rw [map_one, mul_one] at h; linear_combination h
      set S := algebraMap L (Ew L u) s with hS
      have cS : cw C hu S = -S := by rw [hS, cw_algebraMap_eq_algebraMap_star, hs, map_neg]
      refine ⟨_, ?_, hT S, fun a b => absurd ⟨a, b⟩ hg⟩
      rw [cS, l1]
      have : S + -1 * -S = algebraMap L _ (2 * s) := by rw [map_mul, map_ofNat]; ring
      rw [this]
      exact (map_ne_zero _).2 (mul_ne_zero two_ne_zero s0)
    · exact ⟨_, h, hT 1, fun a b => absurd ⟨a, b⟩ hg⟩
theorem ex_z (C : AdConj L) (lam : (FiniteAdeles₄ L)ˣ) (h : lam * C.u lam = 1) : ∃ z : (FiniteAdeles₄ L)ˣ, C.u z = lam * z ∧
    ∀ w, Valued.v (lam.val w) = 1 → (conjPlace L w = w → ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1) →
      Valued.v (z.val w) = 1 := by
  obtain ⟨s, s0, hs⟩ := ex_s (L := L)
  have hl : ∀ u, lam.val u * C.c lam.val u = 1 := fun u => congrArg (fun x : (FiniteAdeles₄ L)ˣ => x.val u) h
  choose t t0 tc tv using fun u (hu : conjPlace L u = u) => loc_h C hu s0 hs (lam.val u)
    (by rw [← c_apply C hu]; exact hl u)
  obtain ⟨T, -, h1, h2⟩ := ex_half (conjPlace L) cPl_cPl {u | conjPlace L u ≠ u} ∅
    (fun x h => ⟨h, fun e => h (cPl_inj e)⟩) (by simp) (by simp)
  obtain ⟨l0, l1⟩ := IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 lam.isUnit
  let f : ∀ u : Pl L, Ew L u := fun u => if h : conjPlace L u = u then t u h else if u ∈ T then 1 else (lam.val u)⁻¹
  have fe : ∀ u (e : conjPlace L u = u), f u = t u e := fun u e => dif_pos e
  have fn : ∀ u, conjPlace L u ≠ u → f u = if u ∈ T then 1 else (lam.val u)⁻¹ := fun u e => dif_neg e
  have fv : ∀ u, Valued.v (lam.val u) = 1 → (conjPlace L u = u → ∃ b : 𝓞 L, u.valuation L (star (b : L) - b) = 1) →
      Valued.v (f u) = 1 := fun u a b => by
    by_cases e : conjPlace L u = u
    · rw [fe u e]; exact tv u e a (b e)
    · rw [fn u e]
      split_ifs
      · simp
      · simp [a]
  obtain ⟨z, hz⟩ := exists_unit (E := L) f (fun u => by
    simp only [f]
    split_ifs with e e'
    · exact t0 u e
    · exact one_ne_zero
    · exact inv_ne_zero (l0 u)) (by
    filter_upwards [l1, ae_b (L := L)] with u a b
    exact fv u a fun _ => b)
  refine ⟨z, Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun u => ?_), fun w a b => by rw [hz w]; exact fv w a b⟩
  rw [c_u, Units.val_mul, ad_mul]
  by_cases e : conjPlace L u = u
  · rw [c_apply C e, hz, fe u e, tc]
  have e' : conjPlace L (conjPlace L u) ≠ conjPlace L u := fun x => e (cPl_inj x)
  rw [c_apply C (cPl_cPl u), hz, hz, fn u e, fn _ e']
  have hu := hl u
  rw [c_apply C (cPl_cPl u)] at hu
  by_cases a : u ∈ T
  · rw [if_pos a, if_neg (h2 u a), map_inv₀, mul_one]
    exact (eq_inv_of_mul_eq_one_left hu).symm
  · rw [if_neg a, if_pos (((h1 u).1 e).resolve_left a), map_one, mul_inv_cancel₀ (l0 u)]
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem exists_liesOver_place (v : Pl F) : ∃ w : Pl L, PlaceLiesOverAlong₂ (algebraMap F L) v w := by
  have := v.isMaximal
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun e' => ?_⟩, e⟩
  subst e'
  exact v.ne_bot (by rw [← e]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)))
theorem int_of {v : Pl F} {w : Pl L} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex (algebraMap F L) f) (h : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    {a : Fv F v} (ha : ‖f a‖ ≤ 1) : ‖a‖ ≤ 1 := by
  obtain ⟨e, e0, he⟩ := hf.val h
  rw [Valued.toNormedField.norm_le_one_iff] at ha ⊢
  rw [he] at ha
  exact (pow_le_one_iff e0).1 ha
theorem desc_K {v : Pl F} {w : Pl L} {f : FinitePlaceCompletion v →+* FinitePlaceCompletion w} (hf : Ex (algebraMap F L) f) (h : PlaceLiesOverAlong₂ (algebraMap F L) v w)
    (x : GL (Fin 2) (Fv F v)) (hx : GeneralLinearGroup.map f x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  obtain ⟨a, b⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => int_of hf h (a i j), fun i j => int_of hf h ?_⟩
  rw [← map_inv] at b
  exact b i j
theorem nv {w : Pl L} (x : Fv L w) (h : ‖x‖ = 1) : Valued.v x = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h.le)
    (not_lt.1 fun e => (Valued.toNormedField.norm_lt_one_iff.2 e).ne h)
theorem vn {w : Pl L} (x : Fv L w) (h : Valued.v x = 1) : ‖x‖ = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h.le)
    (not_lt.1 fun e => (Valued.toNormedField.norm_lt_one_iff.1 e).ne h)
theorem sc_K {w : Pl L} (a : (Fv L w)ˣ) (h : ‖a.val‖ = 1) : GeneralLinearGroup.scalar (Fin 2) a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · by_cases e : i = j <;> simp [e, GeneralLinearGroup.scalar, h]
  · simp [GeneralLinearGroup.scalar, h]
theorem lam_of (C : AdConj L) (G : FiniteAdelicGL2 L) (hG : G ∈ U2 C) : ∃ lam : (FiniteAdeles₄ L)ˣ,
    GeneralLinearGroup.map C.c.toRingHom G = GeneralLinearGroup.scalar _ lam * G ∧
    GeneralLinearGroup.det G = lam⁻¹ ∧ lam * C.u lam = 1 := by
  obtain ⟨lam, hl⟩ : ∃ lam, lam = GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom G) := ⟨_, rfl⟩
  have e : GeneralLinearGroup.scalar _ lam⁻¹ * GeneralLinearGroup.map C.c.toRingHom G = G := by
    rw [hl]; exact hG
  have e1 : GeneralLinearGroup.map C.c.toRingHom G = GeneralLinearGroup.scalar _ lam * G := by
    rw [map_inv] at e; exact inv_mul_eq_iff_eq_mul.1 e
  have e2 : GeneralLinearGroup.det G = lam⁻¹ := by
    have := congrArg GeneralLinearGroup.det e
    rw [map_mul, det_sc, ← hl, sq, mul_assoc, inv_mul_cancel, mul_one] at this
    exact this.symm
  have cc : GeneralLinearGroup.map C.c.toRingHom (GeneralLinearGroup.map C.c.toRingHom G) = G :=
    Units.ext (Matrix.ext fun i j => C.invol _)
  have e3 : lam * C.u lam = 1 := by
    rw [e1, map_mul, map_sc, e1, ← mul_assoc, ← map_mul] at cc
    have := mul_eq_right.1 cc
    rw [mul_comm]
    exact sc_inj (this.trans (map_one _).symm)
  exact ⟨lam, e1, e2, e3⟩
theorem dz (C : AdConj L) (hd : Module.finrank F L = 2) (G : FiniteAdelicGL2 L) (lam z : (FiniteAdeles₄ L)ˣ)
    (e1 : GeneralLinearGroup.map C.c.toRingHom G = GeneralLinearGroup.scalar _ lam * G) (hz : C.u z = lam * z) :
    ∃ d : FiniteAdelicGL2 F, G = bc F L d * GeneralLinearGroup.scalar _ z := by
  obtain ⟨d, hd'⟩ := desc_G (F := F) C hd (GeneralLinearGroup.scalar _ z⁻¹ * G) (by
    rw [map_mul, e1, map_sc, ← mul_assoc, ← map_mul, map_inv, hz, mul_inv, mul_comm lam⁻¹, inv_mul_cancel_right])
  exact ⟨d, by rw [← hd', mul_assoc, sc_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
theorem c8 (C : AdConj L) (hd : Module.finrank F L = 2) (g : U2 C) : ∃ (d : FiniteAdelicGL2 F) (z : (FiniteAdeles₄ L)ˣ),
    g.1 = bc F L d * GeneralLinearGroup.scalar _ z ∧
    ∀ v : Pl F, (∀ w, PlaceLiesOverAlong₂ (algebraMap F L) v w → pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ∧
      (conjPlace L w = w → ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1)) →
      SimpleTraceFormula.cp v d ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ ∀ w, PlaceLiesOverAlong₂ (algebraMap F L) v w → Valued.v (AutomorphicRepresentationsGL.ev w z.val) = 1 := by
  obtain ⟨G, hG⟩ := g
  obtain ⟨lam, e1, e2, e3⟩ := lam_of C G hG
  obtain ⟨z, hz, hv⟩ := ex_z C lam e3
  obtain ⟨d, hG'⟩ := dz (F := F) C hd G lam z e1 hz
  refine ⟨d, z, hG', fun v H => ?_⟩
  have zv : ∀ w, PlaceLiesOverAlong₂ (algebraMap F L) v w → Valued.v (AutomorphicRepresentationsGL.ev w z.val) = 1 := fun w hw => by
    refine hv w ?_ (H w hw).2
    have a := SymplecticTransfer.norm_det_integralGLSubgroup (H w hw).1
    have b : (pw C w ⟨G, hG⟩).val.det = AutomorphicRepresentationsGL.ev w (GeneralLinearGroup.det G).val := ((AutomorphicRepresentationsGL.ev w).map_det G.val).symm
    rw [b, e2] at a
    have c : AutomorphicRepresentationsGL.ev w (lam⁻¹).val * AutomorphicRepresentationsGL.ev w lam.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have c' := congrArg norm c
    rw [norm_mul, a, one_mul, NormOneClass.norm_one] at c'
    exact nv _ c'
  refine ⟨?_, zv⟩
  obtain ⟨w, hw⟩ := exists_liesOver_place (L := L) v
  obtain ⟨f, hf⟩ := hw.ex
  refine desc_K hf hw _ ?_
  have k1 : GeneralLinearGroup.map f (SimpleTraceFormula.cp v d) = SimpleTraceFormula.cp w (bc F L d) :=
    Units.ext (Matrix.ext fun i j => (Ph_apply_place hf hw _).symm)
  rw [k1]
  have k2 : SimpleTraceFormula.cp w (GeneralLinearGroup.scalar (Fin 2) z) = GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom z) := by
    refine Units.ext (Matrix.ext fun i j => ?_)
    by_cases h : i = j <;> simp [h, GeneralLinearGroup.scalar, SimpleTraceFormula.cp]
  have k3 : SimpleTraceFormula.cp w (bc F L d) = pw C w ⟨G, hG⟩ * (GeneralLinearGroup.scalar (Fin 2) (Units.map (AutomorphicRepresentationsGL.ev w).toMonoidHom z))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, ← k2, ← map_mul, ← hG']; rfl
  rw [k3]
  exact mul_mem (H w hw).1 (inv_mem (sc_K _ (vn _ (zv w hw))))
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CMQuadraticNormCharacter
variable {F L : CharactersWithLocalConditions.Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] [Algebra F L]

theorem s_ne {δ : F} {s : L} (e : s * s = algebraMap F L δ) (hδ : ∀ w, AutomorphicRepresentationsGL.reE w δ < 0) : s ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
  have : δ = 0 := (algebraMap F L).injective (by rw [← e]; simp)
  simpa [this] using hδ w

theorem fix_iff (hd : Module.finrank F L = 2) (x : L) : star x = x ↔ ∃ a, algebraMap F L a = x := by
  constructor
  · intro h
    obtain ⟨δ, s, e, hs, hδ, sp⟩ := QuaternionJacquetLanglands.AdelicConjugation₂.gen (F := F) (L := L) hd
    obtain ⟨a, b, rfl⟩ := sp x
    rw [star_add, star_mul', QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, QuaternionJacquetLanglands.AdelicConjugation₂.star_alg, hs] at h
    have h2 : (2 * algebraMap F L b) * s = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : algebraMap F L b = 0 := by
        rcases mul_eq_zero.1 h3 with h4 | h4
        · norm_num at h4
        · exact h4
      exact ⟨a, by rw [this, zero_mul, add_zero]⟩
    · exact absurd h3 (s_ne e hδ)
  · rintro ⟨a, rfl⟩; exact QuaternionJacquetLanglands.AdelicConjugation₂.star_alg a

theorem st (hco : ∀ a : F, ((algebraMap F L a : L) : CharactersWithLocalConditions.Qb) = a) (hd : Module.finrank F L = 2) :
    IsCMFieldIdentification L (algebraMap F L) (IntermediateField.val L).toRingHom :=
  ⟨hco, fun z => ⟨fun h => ⟨⟨z, h⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩, fix_iff hd⟩


theorem e_one (hU : UnitarySimilitudeShimura.Unr L) (hco : ∀ a : F, ((algebraMap F L a : L) : CharactersWithLocalConditions.Qb) = a) (hd : Module.finrank F L = 2)
    {v : HeightOneSpectrum (𝓞 F)} {u : HeightOneSpectrum (𝓞 L)} (h : PlaceLiesOverAlong₂ (algebraMap F L) v u) (hu : conjPlace L u = u)
    {f : FinitePlaceCompletion v →+* FinitePlaceCompletion u} (hf : Ex (algebraMap F L) f) (a : FinitePlaceCompletion v) : Valued.v (f a) = Valued.v a := by
  obtain ⟨e, e0, he⟩ := hf.val h
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h1 := he (algebraMap F (FinitePlaceCompletion v) π)
  rw [hf.2, v_alg, v_alg, (st hco hd).val hU h hu, hπ, ← WithZero.exp_nsmul] at h1
  have : e = 1 := by
    have := WithZero.exp_injective h1
    simp at this
    omega
  rw [he, this, pow_one]

section om
variable (ω : WeilDeligneTheory.IdeleGroup₄ F →* ℤˣ)
def eta (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) : Hecke F where
  χ := (Units.map (Int.castRingHom ℂ).toMonoidHom).comp ω
  cont := by
    refine continuous_of_continuousAt_one _ ?_
    refine (continuousAt_const (y := (1 : ℂˣ))).congr ?_
    filter_upwards [h1.1.mem_nhds (one_mem ω.ker)] with x hx
    simp [MonoidHom.mem_ker.1 hx]
  triv a := by
    show Units.map _ (ω (WeilDeligneTheory.principalIdele₄ F a)) = 1
    rw [h1.2]; exact map_one _
variable {ω}
theorem eta_χ (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) (x) : ((eta ω h1).χ x : ℂ) = ((ω x : ℤ) : ℂ) := rfl

theorem pos (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) : QuaternionJacquetLanglands.Pos (eta ω h1) := fun x hx => by
  rw [Units.ext_iff, eta_χ, (ClassFieldsTheory.openSub F ω.ker h1.1).1 ⟨rfl, hx⟩]; simp
theorem ideleAtPlace_eq_localEmbedding {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (b : (FinitePlaceCompletion v)ˣ) :
    atI v b = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v b :=
  isLocalIdeleAtFinitePlace_unique (isLocalIdeleAtFinitePlace_localIdele v b) ⟨rfl, AutomorphicRepresentationsGL.ev_update_self v 1 b.val, fun _ hw => (AutomorphicRepresentationsGL.ev_update_ne hw 1 b.val).trans rfl⟩
theorem loc_eq (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) (v : HeightOneSpectrum (𝓞 F)) (x : (FinitePlaceCompletion v)ˣ) :
    (((eta ω h1).loc v x : ℂˣ) : ℂ) = ((ω (atI v x) : ℤ) : ℂ) := by
  have : ∃ c : (AdelicSymplecticBasics.Fv F v)ˣ →* ℂˣ, ∀ x, c x = (eta ω h1).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) :=
    ⟨(eta ω h1).χ.comp (atI v), fun x => by rw [MonoidHom.comp_apply, ideleAtPlace_eq_localEmbedding]⟩
  rw [show (eta ω h1).loc v x = (eta ω h1).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x) from Classical.epsilon_spec this x, ← ideleAtPlace_eq_localEmbedding]; rfl
theorem nv1 {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} (x : FinitePlaceCompletion v) (h : ‖x‖ = 1) :
    Valued.v x = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.1 h.le)
    (not_lt.1 fun e => (Valued.toNormedField.norm_lt_one_iff.2 e).ne h)
theorem val_unif {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (-1 : ℤ) := by
  have h0 : (SymplecticTransfer.unif w).val ≠ 0 := (SymplecticTransfer.unif w).ne_zero
  have e : Valued.v (SymplecticTransfer.unif w).val = WithZero.exp (WithZero.log (Valued.v (SymplecticTransfer.unif w).val)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  have n1 := SymplecticTransfer.norm_of_val w e
  have n2 := SymplecticTransfer.norm_unif_zpow w (1 : ℤ)
  rw [zpow_one] at n2
  rw [n2] at n1
  have h1 : WithZero.log (Valued.v (SymplecticTransfer.unif w).val) = -1 :=
    (_root_.zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' n1).symm
  rw [e, h1]
theorem locs (hco : ∀ a : F, ((algebraMap F L a : L) : CharactersWithLocalConditions.Qb) = a) (hd : Module.finrank F L = 2) (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω)
    (h2 : ∀ v, ∃ d : ℤˣ, (∀ a, ω (atI v a) = d ^ od a) ∧ (d ≠ 1 ↔ ∃ u, PlaceLiesOverAlong₂ (algebraMap F L) v u ∧ conjPlace L u = u))
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (hw : PlaceLiesOverAlong₂ (algebraMap F L) v w) :
    (conjPlace L w ≠ w → (eta ω h1).loc v = 1) ∧ (conjPlace L w = w → UnitarySimilitudeShimura.Unr L →
      (eta ω h1).Unr v ∧ (((eta ω h1).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = -1) := by
  obtain ⟨d, hd1, hd2⟩ := h2 v
  refine ⟨fun hn => MonoidHom.ext fun x => Units.ext ?_, fun hf _ => ?_⟩
  · have : d = 1 := by
      by_contra c
      obtain ⟨u, o, f⟩ := hd2.1 c
      exact hn (((st hco hd).uniq o hw f) ▸ f)
    rw [loc_eq, hd1, this, one_zpow]; simp
  · have dm : d = -1 := (Int.units_eq_one_or d).resolve_left fun e => hd2.2 ⟨w, hw, hf⟩ e
    refine ⟨fun x hx => Units.ext ?_, ?_⟩
    · rw [loc_eq, hd1, show od x = 0 by simp [od, nv1 _ hx], zpow_zero]; simp
    · rw [loc_eq, hd1, show od (SymplecticTransfer.unif v) = 1 by simp [od, val_unif], zpow_one, dm]; simp
end om
end QuaternionJacquetLanglands.CMQuadraticNormCharacter
end
end
section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CMQuadraticNormCharacter
variable {F L : CharactersWithLocalConditions.Fld} [NumberField F] [IsTotallyReal F] [NumberField L] [IsCMField L] [Algebra F L]
  {ω : WeilDeligneTheory.IdeleGroup₄ F →* ℤˣ}
theorem pos_triv (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω) (n : (F : Type)ˣ) (hn : ∀ w, 0 < AutomorphicRepresentationsGL.reE w (n : F)) : ω (1, (WeilDeligneTheory.principalIdele₄ F n).2) = 1 := by
  have e : ((1, (WeilDeligneTheory.principalIdele₄ F n).2) : WeilDeligneTheory.IdeleGroup₄ F) = WeilDeligneTheory.principalIdele₄ F n * (((WeilDeligneTheory.principalIdele₄ F n).1)⁻¹, 1) := by
    ext <;> simp
  rw [e, map_mul, h1.2, one_mul]
  refine (ClassFieldsTheory.openSub F ω.ker h1.1).1 ⟨rfl, fun v => ?_⟩
  show 0 < (((WeilDeligneTheory.principalIdele₄ F n).1.1 v)⁻¹ : ℝˣ).val
  rw [Units.val_inv_eq_inv_val]
  exact inv_pos.2 (hn v)
theorem norm_triv (hU : UnitarySimilitudeShimura.Unr L) (hco : ∀ a : F, ((algebraMap F L a : L) : CharactersWithLocalConditions.Qb) = a)
    (hd : Module.finrank F L = 2) (C : AdConj L) (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω)
    (h2 : ∀ v, ∃ d : ℤˣ, (∀ a, ω (atI v a) = d ^ od a) ∧ (d ≠ 1 ↔ ∃ u, PlaceLiesOverAlong₂ (algebraMap F L) v u ∧ conjPlace L u = u))
    (t : (FiniteAdeles₄ F)ˣ) (z : (FiniteAdeles₄ L)ˣ) (hz : QuaternionJacquetLanglands.bcI F L t = z * C.u z) : ω (1, t) = 1 := by
  refine finite_part_eq_one_of_infinite_eq_one h1 (a := (1, t)) fun v => ?_
  obtain ⟨d, hd1, hd2⟩ := h2 v
  rw [hd1]
  by_cases c : d = 1
  · rw [c, one_zpow]
  obtain ⟨u, o, f⟩ := hd2.1 c
  obtain ⟨g, hg⟩ := o.ex
  have e1 := congrArg (fun x : (FiniteAdeles₄ L)ˣ => (x : FiniteAdeles₄ L) u) hz
  simp only [Units.val_mul] at e1
  change FiniteAdeleInclusion₃ F L t.val u = _ at e1
  rw [Ph_apply_place hg o, ad_mul, show (C.u z).val u = C.c z.val u from rfl, c_apply C f] at e1
  have e2 := congrArg Valued.v e1
  rw [e_one hU hco hd o f hg, map_mul, valuation_localConj, ← sq] at e2
  have z0 : Valued.v (z.val u) ≠ 0 := (Valuation.ne_zero_iff _).2 ((FiniteAdeleRing.isUnit_iff.1 z.isUnit).1 u)
  have ev : Even (od (WeilDeligneTheory.evI v ((1, t) : WeilDeligneTheory.IdeleGroup₄ F))) := by
    change Even (-WithZero.log (Valued.v (t.val v)))
    rw [e2, WithZero.log_pow]
    exact ⟨-WithZero.log (Valued.v (z.val u)), by ring⟩
  rw [(Int.units_eq_one_or d).resolve_left c, ev.neg_one_zpow]

theorem det_u (hA : QuaternionJacquetLanglands.Alg) (Q : QuaternionJacquetLanglands.Quat F) (x : Q.Dˣ) : ∃ n : (F : Type)ˣ, (∀ w, 0 < AutomorphicRepresentationsGL.reE w (n : F)) ∧
    (n : F) = Q.reducedNorm₂ x ∧ Matrix.GeneralLinearGroup.det (Q.u x) = (WeilDeligneTheory.principalIdele₄ F n).2 := by
  have hp : ∀ w, 0 < AutomorphicRepresentationsGL.reE w (Q.reducedNorm₂ x) := fun w => by
    rw [(((hA F Q).2.1 x).2.2.2.2.1 w).1]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.2 (x.isUnit.map (Q.φ w)).ne_zero).symm
  obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
  have n0 : Q.reducedNorm₂ x ≠ 0 := fun e => by simpa [e] using hp w
  refine ⟨Units.mk0 _ n0, hp, rfl, Units.ext ?_⟩
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  exact ((hA F Q).2.1 x).2.1
def psi (ω : WeilDeligneTheory.IdeleGroup₄ F →* ℤˣ) : QuaternionJacquetLanglands.FiniteAdelicGL2 F →* ℤˣ := ω.comp ((MonoidHom.inr _ _).comp Matrix.GeneralLinearGroup.det)
theorem psi_apply (d : QuaternionJacquetLanglands.FiniteAdelicGL2 F) : psi ω d = ω (1, Matrix.GeneralLinearGroup.det d) := rfl
theorem mem_normDeterminantSubgroup_iff (C : AdConj L) (d : QuaternionJacquetLanglands.FiniteAdelicGL2 F) : d ∈ QuaternionJacquetLanglands.NormDeterminantSubgroup F C ↔
    ∃ z : (FiniteAdeles₄ L)ˣ, z * C.u z = QuaternionJacquetLanglands.bcI F L (Matrix.GeneralLinearGroup.det d) := Iff.rfl
variable (hU : UnitarySimilitudeShimura.Unr L) (hco : ∀ a : F, ((algebraMap F L a : L) : CharactersWithLocalConditions.Qb) = a)
    (hd : Module.finrank F L = 2) (C : AdConj L) (h1 : ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω)
    (h2 : ∀ v, ∃ d : ℤˣ, (∀ a, ω (atI v a) = d ^ od a) ∧ (d ≠ 1 ↔ ∃ u, PlaceLiesOverAlong₂ (algebraMap F L) v u ∧ conjPlace L u = u))
include hU hco hd h1 h2
theorem le_ker (hA : QuaternionJacquetLanglands.Alg) (Q : QuaternionJacquetLanglands.Quat F) : Q.Γ ⊔ QuaternionJacquetLanglands.NormDeterminantSubgroup F C ≤ (psi ω).ker := by
  refine sup_le ?_ fun d hd' => ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn, -, e⟩ := det_u hA Q x
    rw [MonoidHom.mem_ker, psi_apply, e]
    exact pos_triv h1 n hn
  · obtain ⟨z, hz⟩ := (mem_normDeterminantSubgroup_iff C d).1 hd'
    exact norm_triv hU hco hd C h1 h2 _ z hz.symm

theorem mem_of (hA : QuaternionJacquetLanglands.Alg) (hE : QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion) (Q : QuaternionJacquetLanglands.Quat F)
    (h4 : ∀ a : WeilDeligneTheory.IdeleGroup₄ F, ω a = 1 → ∃ t b, a = WeilDeligneTheory.principalIdele₄ F t * b ∧ (∀ v, ω (atI v (WeilDeligneTheory.evI v b)) = 1) ∧
      ∀ v, 0 < (b.1.1 v : ℝ)) (d : QuaternionJacquetLanglands.FiniteAdelicGL2 F) (hψ : psi ω d = 1) : d ∈ Q.Γ ⊔ QuaternionJacquetLanglands.NormDeterminantSubgroup F C := by
  obtain ⟨t, b, e, b1, b2⟩ := h4 _ hψ
  have tp : ∀ w, 0 < AutomorphicRepresentationsGL.reE w (t : F) := fun w => by
    have e1 := congrArg (fun a : WeilDeligneTheory.IdeleGroup₄ F => (a.1.1 w : ℝ)) e
    have e2 : (1 : ℝ) = AutomorphicRepresentationsGL.reE w (t : F) * (b.1.1 w : ℝ) := e1
    exact (pos_iff_pos_of_mul_pos (e2 ▸ one_pos)).2 (b2 w)
  obtain ⟨x, -, hx⟩ := hE F Q 0 t fun w => by
    have := tp w
    simp only [map_sub, map_pow, map_zero, map_mul, map_ofNat]
    linarith
  have x0 : x ≠ 0 := by
    rintro rfl
    have := ((hA F Q).2.2.2.1 0).2
    rw [map_zero] at this
    exact t.ne_zero (by rw [← hx, this]; simp)
  obtain ⟨n, -, hn, en⟩ := det_u hA Q (Units.mk0 x x0)
  obtain rfl : n = t := Units.ext (hn.trans hx)
  have fin : Matrix.GeneralLinearGroup.det d = (WeilDeligneTheory.principalIdele₄ F n).2 * b.2 := congrArg Prod.snd e
  have hs : C.c (QuaternionJacquetLanglands.bcI F L b.2).val = (QuaternionJacquetLanglands.bcI F L b.2).val := QuaternionJacquetLanglands.AdelicConjugation₂.adelicConj_baseAdele C b.2.val
  obtain ⟨k, hk⟩ := ad_norm C hU (QuaternionJacquetLanglands.bcI F L b.2) hs fun u f => by
    have o := liesOver_placeBelow₂ (algebraMap F L) u
    obtain ⟨g, hg⟩ := o.ex
    obtain ⟨δ, d1, d2⟩ := h2 (und (algebraMap F L) u)
    have c : δ ≠ 1 := d2.2 ⟨u, o, f⟩
    have ev : Even (od (WeilDeligneTheory.evI (und (algebraMap F L) u) b)) := by
      by_contra c'
      have := b1 (und (algebraMap F L) u)
      rw [d1, (Int.units_eq_one_or δ).resolve_left c, (Int.not_even_iff_odd.1 c').neg_one_zpow] at this
      simp at this
    change Even (WithZero.log (Valued.v (FiniteAdeleInclusion₃ F L b.2.val u)))
    rw [Ph_apply_place hg o, e_one hU hco hd o f hg]
    exact even_neg.1 ev
  have hg : (Q.u (Units.mk0 x x0))⁻¹ * d ∈ QuaternionJacquetLanglands.NormDeterminantSubgroup F C := (mem_normDeterminantSubgroup_iff C _).2 ⟨k, by
    rw [map_mul, map_inv, en, fin, inv_mul_cancel_left]
    exact Units.ext ((mul_comm _ _).trans hk.symm)⟩
  have := mul_mem (Subgroup.mem_sup_left (S := Q.Γ) (T := QuaternionJacquetLanglands.NormDeterminantSubgroup F C) ⟨Units.mk0 x x0, rfl⟩) (Subgroup.mem_sup_right hg)
  rwa [mul_inv_cancel_left] at this
end QuaternionJacquetLanglands.CMQuadraticNormCharacter
end
end
section
open scoped NumberField Classical Topology
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
def QuadraticCharacterUnramified : Prop := ForAllCMExtensions fun F L _ _ _ _ C Q => UnitarySimilitudeShimura.Unr L → ∃ η : Hecke F, Pos η ∧
  (∀ d, chD η d = if d ∈ Q.Γ ⊔ NormDeterminantSubgroup F C then 1 else -1) ∧
  ∀ v w, WeilDeligneTheory.F.PlaceLiesOverAlong₂ (algebraMap F L) v w → (conjPlace L w ≠ w → η.loc v = 1) ∧ (conjPlace L w = w → UnitarySimilitudeShimura.Unr L →
    η.Unr v ∧ (η.loc v (SymplecticTransfer.unif v) : ℂ) = -1)
theorem quadraticCharacterUnramified_of_adelicHilbert90 : Alg → CMExtensionsEmbedInQuaternion → AdelicHilbert90 → QuadraticCharacterUnramified := fun hA hE _ F L _ _ _ _ _ C Q hco hd hU => by
  obtain ⟨ω, h1, h2, -, h4⟩ := (CMQuadraticNormCharacter.st hco hd).art hU
  refine ⟨CMQuadraticNormCharacter.eta ω h1, CMQuadraticNormCharacter.pos h1, fun d => ?_, fun v w hw => CMQuadraticNormCharacter.locs hco hd h1 h2 v w hw⟩
  have e : chD (CMQuadraticNormCharacter.eta ω h1) d = ((CMQuadraticNormCharacter.psi ω d : ℤ) : ℂ) := rfl
  rw [e]
  split_ifs with m
  · rw [MonoidHom.mem_ker.1 (CMQuadraticNormCharacter.le_ker hU hco hd C h1 h2 hA Q m)]; simp
  · have : CMQuadraticNormCharacter.psi ω d ≠ 1 := fun c => m (CMQuadraticNormCharacter.mem_of hU hco hd C h1 h2 hA hE Q h4 d c)
    rw [(Int.units_eq_one_or _).resolve_left this]; simp
namespace CMQuadraticNormCharacter
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
theorem exists_unitIdele_norm_eq_of_unramified (C : AdConj K) (hU : Unr K) (s : (Ad K)ˣ) (hs : C.c s = s) (hv : ∀ u, Valued.v (s.val u) = 1) :
    ∃ k : (Ad K)ˣ, (∀ u, Valued.v (k.val u) = 1) ∧ s.val = C.c k * k := by
  obtain ⟨T, -, h1, h2⟩ := ex_half (conjPlace K) cPl_cPl {u | conjPlace K u ≠ u} ∅
    (fun x h => ⟨h, fun e => h (cPl_inj e)⟩) (by simp) (by simp)
  obtain ⟨s0, -⟩ := FiniteAdeleRing.isUnit_iff.1 s.isUnit
  choose t ht using fun u hu => loc_norm C hU hu (s.val u) (s0 u)
    ((c_apply C hu _).symm.trans (by rw [hs])) (by rw [hv u]; simp)
  have vt : ∀ u hu, Valued.v (t u hu) = 1 := fun u hu => by
    have := congrArg Valued.v (ht u hu)
    rw [hv, map_mul, valuation_localConj, ← sq] at this
    exact (pow_eq_one_iff_left two_ne_zero).1 this
  obtain ⟨k, hk⟩ := exists_unit (E := K) (fun u => if h : conjPlace K u = u then t u h else if u ∈ T then s.val u else 1)
    (fun u => by
      split_ifs with h h'
      · intro e; exact s0 u (by rw [← ht u h, e, mul_zero])
      · exact s0 u
      · exact one_ne_zero) (.of_forall fun u => by
      split_ifs with h h'
      exacts [vt u h, hv u, map_one _])
  refine ⟨k, fun u => ?_, FiniteAdeleRing.ext _ fun u => ?_⟩
  · rw [hk]
    split_ifs with h h'
    exacts [vt u h, hv u, map_one _]
  rw [ad_mul]
  by_cases h : conjPlace K u = u
  · rw [c_apply C h, hk, dif_pos h, ht]
  have h' : conjPlace K (conjPlace K u) ≠ conjPlace K u := fun e => h (cPl_inj e)
  rw [c_apply C (cPl_cPl u), hk, hk, dif_neg h, dif_neg h']
  by_cases a : u ∈ T
  · rw [if_pos a, if_neg (h2 u a), map_one, one_mul]
  · rw [if_neg a, if_pos (((h1 u).1 h).resolve_left a), mul_one, ← c_apply, hs]
end CMQuadraticNormCharacter
theorem uNm : AdelicHilbert90 → UNm := fun _ F L _ _ _ _ _ C _ _ _ hU t ht => by
  obtain ⟨k, hk, e⟩ := CMQuadraticNormCharacter.exists_unitIdele_norm_eq_of_unramified C hU (bcI F L t) (AdelicConjugation₂.adelicConj_baseAdele C t.val) fun u => by
    obtain ⟨m, -, hm⟩ := (ex_algebraMap_fu (E := F) u).val (liesOver_placeBelow₂ _ u)
    change Valued.v (FiniteAdeleInclusion₃ F L t.val u) = 1
    rw [Ph_apply_place (ex_algebraMap_fu u) (liesOver_placeBelow₂ _ u), hm, show Valued.v (t.val (und (algebraMap F L) u)) = 1 from ht _, one_pow]
  exact ⟨k, hk, Units.ext (e.trans (mul_comm _ _))⟩
end QuaternionJacquetLanglands
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev reE)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable (L) in
def J (Q : Quat F) : Q.D →+* Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L) := (FiniteAdeleInclusion₃ F L).mapMatrix.comp Q.ι.toRingHom
theorem J_smul (Q : Quat F) (a : F) (d : Q.D) : J L Q (a • d) = algebraMap F L a • J L Q d := by
  refine Matrix.ext fun i j => ?_
  change FiniteAdeleInclusion₃ F L (Q.ι (a • d) i j) = algebraMap F L a • FiniteAdeleInclusion₃ F L (Q.ι d i j)
  rw [map_smul]
  change FiniteAdeleInclusion₃ F L (a • Q.ι d i j) = _
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, pa]
theorem span_form (Q : Quat F) {δ : F} {s : L} (e : s * s = algebraMap F L δ)
    (sp : ∀ x : L, ∃ a b : F, x = algebraMap F L a + algebraMap F L b * s) {m : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L)}
    (hm : m ∈ Submodule.span L (Set.range fun d : Q.D => (Q.ι d).map (FiniteAdeleInclusion₃ F L))) :
    ∃ d1 d2, m = J L Q d1 + s • J L Q d2 := by
  induction hm using Submodule.span_induction with
  | mem x h =>
    obtain ⟨d, rfl⟩ := h
    exact ⟨d, 0, by rw [map_zero, smul_zero, add_zero]; rfl⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [map_add, map_add]; module⟩
  | smul a x _ hx =>
    obtain ⟨d1, d2, rfl⟩ := hx
    obtain ⟨a1, a2, rfl⟩ := sp a
    refine ⟨a1 • d1 + (a2 * δ) • d2, a2 • d1 + a1 • d2, ?_⟩
    rw [map_add, map_add, J_smul, J_smul, J_smul, J_smul, map_mul, ← e]
    module
theorem det_map_add_smul_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R' →+* R) (A B : Matrix (Fin 2) (Fin 2) R') (S : R) :
    (A.map φ + S • B.map φ).det = φ A.det + S * φ (A.adjugate * B).trace + S ^ 2 * φ B.det := by
  simp [det_fin_two, adjugate_fin_two, trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring
theorem det_form (hA : QuaternionJacquetLanglands.Alg) (Q : Quat F) (s : L) (d1 d2 : Q.D) :
    ∃ n : L, (J L Q d1 + s • J L Q d2).det = algebraMap L _ n := by
  obtain ⟨-, h1, -⟩ := hA F Q
  have e : (s • J L Q d2) = algebraMap L (FiniteAdeles₄ L) s • J L Q d2 := (algebraMap_smul _ _ _).symm
  refine ⟨algebraMap F L (Q.reducedNorm₂ d1) + s * algebraMap F L (Q.trd ((algebraMap F _ (Q.trd d1) - d1) * d2)) +
    s ^ 2 * algebraMap F L (Q.reducedNorm₂ d2), ?_⟩
  rw [e]
  change ((Q.ι d1).map (FiniteAdeleInclusion₃ F L) + _ • (Q.ι d2).map (FiniteAdeleInclusion₃ F L)).det = _
  rw [det_map_add_smul_map, (h1 d1).2.1, (h1 d2).2.1, (h1 d1).2.2.2.1, ← map_mul, (h1 _).1, pa, pa, pa]
  simp only [map_add, map_mul, map_pow]
theorem sc_val (X : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ L)) (a : Lˣ) :
    X * (GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a)).val = (a : L) • X := by
  refine Matrix.ext fun i j => ?_
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.mul_diagonal, Algebra.smul_def, mul_comm]
theorem sc_mul (x y : FiniteAdelicGL2 L) (a b : (FiniteAdeles₄ L)ˣ) : x * GeneralLinearGroup.scalar _ a * (y * GeneralLinearGroup.scalar _ b) =
    x * y * GeneralLinearGroup.scalar _ (a * b) := by
  rw [map_mul, mul_assoc, ← mul_assoc (GeneralLinearGroup.scalar _ a), ← sc_comm]
  simp only [mul_assoc]
theorem h90 {s : L} (s0 : s ≠ 0) (hs : star s = -s) {l : L} (h : l * star l = 1) : ∃ t : L, t ≠ 0 ∧ star t = l * t := by
  by_cases e : 1 + star l = 0
  · have l1 : star l = -1 := by linear_combination e
    refine ⟨s + star l * star s, ?_, ?_⟩
    · rw [l1, hs]
      have : s + -1 * -s = 2 * s := by ring
      rw [this]
      exact mul_ne_zero two_ne_zero s0
    · rw [star_add, star_mul', star_star, star_star]
      linear_combination (-star s) * h
  · refine ⟨_, e, ?_⟩
    rw [star_add, star_one, star_star]
    linear_combination -h
theorem gen_mem (hA : QuaternionJacquetLanglands.Alg) (C : AdConj L) (hd : Module.finrank F L = 2) (Q : Quat F) (G : FiniteAdelicGL2 L) (hG : G ∈ U2 C)
    (hm : G.val ∈ Submodule.span L (Set.range fun d : Q.D => (Q.ι d).map (FiniteAdeleInclusion₃ F L))) :
    ∃ (d : Q.Dˣ) (a : Lˣ), G = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a) := by
  obtain ⟨δ, s, e, hs, hδ, sp⟩ := AdelicConjugation₂.gen (F := F) (L := L) hd
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
    have : δ = 0 := (algebraMap F L).injective (by rw [← e]; simp)
    simpa [this] using hδ w
  obtain ⟨lam, e1, e2, e3⟩ := lam_of C G hG
  obtain ⟨d1, d2, hm'⟩ := span_form Q e sp hm
  obtain ⟨n, hn⟩ := det_form hA Q s d1 d2
  rw [← hm'] at hn
  have hdet : algebraMap L (FiniteAdeles₄ L) n * lam.val = 1 := by
    rw [← hn]
    have h3 : G.val.det = (lam⁻¹).val := congrArg Units.val e2
    rw [h3]
    exact lam.inv_mul
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hdet
    exact zero_ne_one hdet
  have hl : lam.val = algebraMap L _ n⁻¹ := by
    have h3 : algebraMap L (FiniteAdeles₄ L) n⁻¹ * algebraMap L (FiniteAdeles₄ L) n = 1 := by
      rw [← map_mul, inv_mul_cancel₀ n0, map_one]
    linear_combination (algebraMap L (FiniteAdeles₄ L) n⁻¹) * hdet - lam.val * h3
  have hll : n⁻¹ * star n⁻¹ = 1 := by
    refine (algebraMap L (FiniteAdeles₄ L)).injective ?_
    have h3 : algebraMap L (FiniteAdeles₄ L) (star n⁻¹) = C.c lam.val := by rw [hl, C.ext]; rfl
    rw [map_mul, map_one, ← hl, h3]
    exact congrArg Units.val e3
  obtain ⟨t, t0, ht⟩ := h90 s0 hs hll
  obtain ⟨a, ha⟩ : ∃ a : Lˣ, a.val = t := ⟨Units.mk0 t t0, rfl⟩
  obtain ⟨D, hD⟩ := dz (F := F) C hd G lam (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a) e1 (Units.ext (by
    rw [c_u, Units.val_mul, hl]
    change C.c (algebraMap L _ a.val) = _ * algebraMap L _ a.val
    rw [C.ext, ha, ← map_mul, ← ht]; rfl))
  have h1 : G.val = t • (bc F L D).val := by rw [hD, Units.val_mul, sc_val, ha]
  have h2 : (bc F L D).val ∈ Submodule.span L (Set.range fun d : Q.D => (Q.ι d).map (FiniteAdeleInclusion₃ F L)) := by
    have : (bc F L D).val = t⁻¹ • G.val := by rw [h1, smul_smul, inv_mul_cancel₀ t0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ hm
  obtain ⟨f1, f2, hf⟩ := span_form Q e sp h2
  have ent : ∀ i j, (bc F L D).val i j = FiniteAdeleInclusion₃ F L (Q.ι f1 i j) + FiniteAdeleInclusion₃ F L (Q.ι f2 i j) * algebraMap L _ s := fun i j => by
    rw [hf]
    change FiniteAdeleInclusion₃ F L (Q.ι f1 i j) + s • FiniteAdeleInclusion₃ F L (Q.ι f2 i j) = _
    rw [Algebra.smul_def, mul_comm]
  have z2 : Q.ι f2 = 0 := Matrix.ext fun i j => by
    have c1 : C.c ((bc F L D).val i j) = (bc F L D).val i j := AdelicConjugation₂.adelicConj_baseAdele C _
    rw [ent, map_add, map_mul, AdelicConjugation₂.adelicConj_baseAdele, AdelicConjugation₂.adelicConj_baseAdele, c_s C hs] at c1
    exact inj (L := L) ((two_s s0 (by linear_combination -c1)).trans (map_zero _).symm)
  have f20 : f2 = 0 := Q.ι.toRingHom.injective (z2.trans (map_zero Q.ι).symm)
  have bJ : (bc F L D).val = J L Q f1 := by rw [hf, f20, map_zero, smul_zero, add_zero]
  have f10 : f1 ≠ 0 := by
    rintro rfl
    rw [map_zero] at bJ
    have := (bc F L D).mul_inv
    rw [bJ, zero_mul] at this
    exact zero_ne_one this
  refine ⟨Units.mk0 f1 f10, a, ?_⟩
  rw [hD]
  congr 1
  exact Units.ext bJ
def PS (C : AdConj L) (Q : Quat F) : Subgroup (U2 C) where
  carrier := {g | ∃ (d : Q.Dˣ) (a : Lˣ), g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a)}
  mul_mem' := by
    rintro _ _ ⟨d, a, h⟩ ⟨d', a', h'⟩
    refine ⟨d * d', a * a', ?_⟩
    rw [Subgroup.coe_mul, h, h', sc_mul]
    simp only [map_mul]
  one_mem' := ⟨1, 1, by simp⟩
  inv_mem' := by
    rintro _ ⟨d, a, h⟩
    refine ⟨d⁻¹, a⁻¹, ?_⟩
    rw [Subgroup.coe_inv, h, _root_.mul_inv_rev, ← map_inv, ← sc_comm]
    simp only [map_inv]
theorem c9 (hA : QuaternionJacquetLanglands.Alg) (C : AdConj L) (hd : Module.finrank F L = 2) (Q : Quat F) (g : U2 C) :
    g ∈ Q.ΔU C ↔ ∃ (d : Q.Dˣ) (a : Lˣ),
      g.1 = bc F L (Q.u d) * GeneralLinearGroup.scalar _ (Units.map (algebraMap L (FiniteAdeles₄ L)).toMonoidHom a) := by
  constructor
  · intro h
    have : Q.ΔU C ≤ PS C Q := (Subgroup.closure_le _).2 fun g hg => gen_mem hA C hd Q g.1 g.2 hg
    exact this h
  · rintro ⟨d, a, h⟩
    refine Subgroup.subset_closure ?_
    change g.1.val ∈ Submodule.span L (Set.range fun d : Q.D => (Q.ι d).map (FiniteAdeleInclusion₃ F L))
    rw [h, Units.val_mul, sc_val]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d.val, rfl⟩)
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev reE)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem hasse' {δ n : F} (hδ : ∀ w, reE w δ < 0) (hn : ∀ w, 0 < reE w n)
    (h : ∀ w : Pl F, ∃ x y : Fv F w, x ^ 2 - algebraMap F _ δ * y ^ 2 = algebraMap F _ n) :
    ∃ x y : F, x ^ 2 - δ * y ^ 2 = n := by
  obtain ⟨w0⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.nonempty_realPlaces (F := F)
  have : Fact (∀ r : F, r ^ 2 ≠ δ + 0 * r) := ⟨fun r hr => by
    have := hδ w0
    rw [show δ = r ^ 2 by simpa using hr.symm, map_pow] at this
    exact absurd this (not_lt.2 (sq_nonneg _))⟩
  have : Algebra.IsQuadraticExtension F (QuadraticAlgebra F δ 0) := ⟨QuadraticAlgebra.finrank_eq_two _ _⟩
  have n0 : n ≠ 0 := fun e => by simpa [e] using hn w0
  obtain ⟨y, hy⟩ := ClassFieldsTheory.hasseNorm F (QuadraticAlgebra F δ 0) inferInstance n n0 (fun w => by
    obtain ⟨x, y, e⟩ := h w
    exact ⟨_, (QuaternionJacquetLanglands.CMFieldEmbedding₂.norm_baseChange_quadraticAlgebra δ x y).trans e⟩) fun φ => by
    let _ := φ.toAlgebra
    obtain ⟨w, hw⟩ := QuaternionJacquetLanglands.CMFieldEmbedding₂.exists_realPlace_eq_embedding φ
    have p : 0 ≤ φ n := by rw [← hw]; exact (hn w).le
    refine ⟨_, (QuaternionJacquetLanglands.CMFieldEmbedding₂.norm_baseChange_quadraticAlgebra δ (Real.sqrt (φ n)) 0).trans ?_⟩
    rw [Real.sq_sqrt p]; simp
  refine ⟨y.re, y.im, ?_⟩
  rw [← hy, ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid F _).symm y]
  refine ((congrArg _ ?_).trans (QuaternionJacquetLanglands.CMFieldEmbedding₂.norm_baseChange_quadraticAlgebra (k := F) δ y.re y.im)).symm
  apply (Algebra.TensorProduct.lid F _).injective
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
theorem c10 (hA : QuaternionJacquetLanglands.Alg) (C : AdConj L) (hd : Module.finrank F L = 2) (Q : Quat F) (d : Q.Dˣ)
    (h : Q.u d ∈ NormDeterminantSubgroup F C) : ∃ a : L, algebraMap F L (Q.reducedNorm₂ d) = a * star a := by
  obtain ⟨δ, s, e, hs, hδ, sp⟩ := AdelicConjugation₂.gen (F := F) (L := L) hd
  obtain ⟨-, h1, -⟩ := hA F Q
  obtain ⟨z, hz⟩ := h
  have hz' : z.val * C.c z.val = FiniteAdeleInclusion₃ F L (algebraMap F _ (Q.reducedNorm₂ d.val)) := by
    have := congrArg Units.val hz
    rw [← (h1 d.val).2.1]
    exact this
  obtain ⟨x, y, hxy⟩ := dec sp z.val
  rw [hxy, map_add, map_mul, AdelicConjugation₂.adelicConj_baseAdele, AdelicConjugation₂.adelicConj_baseAdele, c_s C hs] at hz'
  have key : x ^ 2 - algebraMap F _ δ * y ^ 2 = algebraMap F _ (Q.reducedNorm₂ d.val) := by
    refine inj (L := L) ?_
    rw [← hz', map_sub, map_mul, map_pow, map_pow, pa, ← e, map_mul]
    ring
  have hn : ∀ w, 0 < reE w (Q.reducedNorm₂ d.val) := fun w => by
    rw [((h1 d.val).2.2.2.2.1 w).1]
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_eq_zero.not.2 ((map_ne_zero _).2 d.ne_zero)))
  obtain ⟨X, Y, hXY⟩ := hasse' hδ hn fun w => ⟨x w, y w, congrArg (fun t : FiniteAdeles₄ F => t w) key⟩
  refine ⟨algebraMap F L X + algebraMap F L Y * s, ?_⟩
  rw [star_add, star_mul', AdelicConjugation₂.star_alg, AdelicConjugation₂.star_alg, hs, ← hXY, map_sub, map_mul, map_pow, map_pow, ← e]
  ring
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical
open NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev reE)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem sqrt_near {v : Pl F} {ε : ℝ} (hε : 0 < ε) : ∃ ε' > 0, ∀ t : Fv F v, ‖t - 1‖ < ε' →
    ∃ r, r ^ 2 = t ∧ ‖r - 1‖ < ε := by
  have h2 : (0 : ℝ) < ‖(2 : Fv F v)‖ := norm_pos_iff.2 two_ne_zero
  have h4 : (0 : ℝ) < ‖(4 : Fv F v)‖ := norm_pos_iff.2 (by norm_num)
  refine ⟨min ‖(4 : Fv F v)‖ (ε * ‖(2 : Fv F v)‖), lt_min h4 (mul_pos hε h2), fun t ht => ?_⟩
  obtain ⟨s, rfl⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.exists_sq (lt_of_lt_of_le ht (min_le_left _ _))
  have hp : ‖s - 1‖ * ‖s + 1‖ < ε * ‖(2 : Fv F v)‖ := by
    rw [← norm_mul, show (s - 1) * (s + 1) = s ^ 2 - 1 by ring]
    exact lt_of_lt_of_le ht (min_le_right _ _)
  have hm : ‖(2 : Fv F v)‖ ≤ max ‖s + 1‖ ‖-(s - 1)‖ := by
    have := IsUltrametricDist.norm_add_le_max (s + 1) (-(s - 1))
    rwa [show s + 1 + -(s - 1) = 2 by ring] at this
  rw [norm_neg] at hm
  by_cases h : ‖(2 : Fv F v)‖ ≤ ‖s + 1‖
  · refine ⟨s, rfl, ?_⟩
    by_contra! c
    have := mul_le_mul c h h2.le (norm_nonneg _)
    linarith
  · have h' : ‖(2 : Fv F v)‖ ≤ ‖s - 1‖ := by
      rcases le_max_iff.1 hm with a | a
      · exact absurd a h
      · exact a
    refine ⟨-s, by ring, ?_⟩
    rw [show -s - 1 = -(s + 1) by ring, norm_neg]
    by_contra! c
    have := mul_le_mul h' c hε.le (norm_nonneg _)
    linarith
theorem und_cPl (w : Pl L) : und (algebraMap F L) (conjPlace L w) = und (algebraMap F L) w :=
  placeUnder_eq_of_liesOver₂ (AdelicConjugation₂.liesOver_conjPlace (liesOver_placeBelow₂ _ w))
theorem valuation_baseChangeIdele_eq_one (t : (FiniteAdeles₄ F)ˣ) (ht : t ∈ HeckeCharacterExtension₃.UnitIdeles₂ F) (w : Pl L) : Valued.v ((bcI F L t).val w) = 1 := by
  obtain ⟨e, -, he⟩ := (ex_algebraMap_fu (E := F) w).val (liesOver_placeBelow₂ _ w)
  change Valued.v (fu w (t.val _)) = 1
  rw [he, HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 ht, one_pow]
theorem mk_norm (C : AdConj L) (t R : (FiniteAdeles₄ F)ˣ) (S : Set (Pl F)) (ht : t ∈ HeckeCharacterExtension₃.UnitIdeles₂ F) (hR : R ∈ HeckeCharacterExtension₃.UnitIdeles₂ F)
    (hRt : ∀ v ∈ S, R.val v ^ 2 = t.val v)
    (fx : ∀ w (hw : conjPlace L w = w), und (algebraMap F L) w ∉ S →
      ∃ y : Ew L w, cw C hw y * y = (bcI F L t).val w ∧ Valued.v y = 1) :
    ∃ z : (FiniteAdeles₄ L)ˣ, bcI F L t = z * C.u z ∧ z ∈ HeckeCharacterExtension₃.UnitIdeles₂ L ∧
      ∀ w, und (algebraMap F L) w ∈ S → z.val w = (bcI F L R).val w := by
  choose y hy1 hy2 using fx
  obtain ⟨T, -, h1, h2⟩ := ex_half (conjPlace L) cPl_cPl {u | conjPlace L u ≠ u} ∅
    (fun x h => ⟨h, fun e => h (cPl_inj e)⟩) (by simp) (by simp)
  let f : ∀ w : Pl L, Ew L w := fun w => if hs : und (algebraMap F L) w ∈ S then (bcI F L R).val w else
    if h : conjPlace L w = w then y w h hs else if w ∈ T then (bcI F L t).val w else 1
  have fS : ∀ w (hs : und (algebraMap F L) w ∈ S), f w = (bcI F L R).val w := fun w hs => dif_pos hs
  have fF : ∀ w (hs : und (algebraMap F L) w ∉ S) (h : conjPlace L w = w), f w = y w h hs := fun w hs h => by
    simp only [f, dif_neg hs, dif_pos h]
  have fT : ∀ w (hs : und (algebraMap F L) w ∉ S) (h : conjPlace L w ≠ w), f w = if w ∈ T then (bcI F L t).val w else 1 :=
    fun w hs h => by simp only [f, dif_neg hs, dif_neg h]
  have fv : ∀ w, Valued.v (f w) = 1 := fun w => by
    by_cases hs : und (algebraMap F L) w ∈ S
    · rw [fS w hs]; exact valuation_baseChangeIdele_eq_one R hR w
    by_cases h : conjPlace L w = w
    · rw [fF w hs h]; exact hy2 w h hs
    rw [fT w hs h]
    split_ifs
    · exact valuation_baseChangeIdele_eq_one t ht w
    · exact map_one _
  obtain ⟨z, hz⟩ := exists_unit (E := L) f (fun w e => by simpa [e] using fv w)
    (Eventually.of_forall fv)
  refine ⟨z, Units.ext (IsDedekindDomain.FiniteAdeleRing.ext _ fun w => ?_), HeckeCharacterExtension₃.mem_unitIdeles_iff₃.2 fun w => by
    rw [hz]; exact fv w, fun w hs => (hz w).trans (fS w hs)⟩
  rw [Units.val_mul, ad_mul, c_u]
  by_cases hs : und (algebraMap F L) w ∈ S
  · have hs' : und (algebraMap F L) (conjPlace L w) ∈ S := by rwa [und_cPl]
    rw [c_apply C (cPl_cPl w), hz, hz, fS w hs, fS _ hs', ← c_apply C (cPl_cPl w), show (bcI F L R).val = FiniteAdeleInclusion₃ F L R.val from rfl, AdelicConjugation₂.adelicConj_baseAdele]
    change fu w (t.val _) = fu w (R.val _) * fu w (R.val _)
    rw [← map_mul, ← sq, hRt _ hs]
  have hs' : und (algebraMap F L) (conjPlace L w) ∉ S := by rwa [und_cPl]
  by_cases h : conjPlace L w = w
  · rw [c_apply C h, hz, fF w hs h, mul_comm]; exact (hy1 w h hs).symm
  have h' : conjPlace L (conjPlace L w) ≠ conjPlace L w := fun x => h (cPl_inj x)
  rw [c_apply C (cPl_cPl w), hz, hz, fT w hs h, fT _ hs' h']
  by_cases a : w ∈ T
  · rw [if_pos a, if_neg (h2 w a), map_one, mul_one]
  · rw [if_neg a, if_pos (((h1 w).1 h).resolve_left a), one_mul, ← c_apply C (cPl_cPl w),
      show (bcI F L t).val = FiniteAdeleInclusion₃ F L t.val from rfl, AdelicConjugation₂.adelicConj_baseAdele]
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter WithZero
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev reE)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
theorem nbT {K : Type} [Field K] [NumberField K] {s : Set (FiniteAdeles₄ K)ˣ} (hs : s ∈ 𝓝 1) :
    ∃ T : Finset (Pl K × ℤ), ∀ a ∈ HeckeCharacterExtension₃.UnitIdeles₂ K, (∀ p ∈ T, HeckeCharacterExtension₃.evJ p.1 a ∈ PrincipalUnits₅ p.1 p.2) → a ∈ s := by
  by_contra hn
  push Not at hn
  choose a ha hT ha' using hn
  have tend : Tendsto (fun T => HeckeCharacterExtension₃.inr (a T)) atTop (𝓝 1) := by
    refine ClassFieldsTheory.B.tends_unit tendsto_const_nhds (Eventually.of_forall fun T v => ?_) fun v => ?_
    · exact mem_completionUnits_iff_valued.2 (HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 (ha T) v)
    · intro n hn
      obtain ⟨m, hm⟩ := exists_principalUnits_subset hn
      refine Filter.mem_map.2 ?_
      filter_upwards [eventually_ge_atTop ({(v, m)} : Finset (Pl K × ℤ))] with T hT'
      exact hm (hT T (v, m) (hT' (by simp)))
  have t2 : Tendsto a atTop (𝓝 1) := (continuous_snd.tendsto _).comp tend
  obtain ⟨T, hT'⟩ := (t2.eventually hs).exists
  exact ha' T hT'
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem v_one {v : Pl F} {r : Fv F v} (h : ‖r - 1‖ < 1) : Valued.v r = 1 := by
  have e : r = 1 + (r - 1) := by ring
  have h1 : Valued.v (r - 1) < 1 := Valued.toNormedField.norm_lt_one_iff.1 h
  rw [e, Valuation.map_add_eq_of_lt_left, map_one]
  rwa [map_one]
theorem exists_unit_norm_eq_of_unramified_local (C : AdConj L) {u : Pl L} (hu : conjPlace L u = u) (hb : ∃ b : 𝓞 L, u.valuation L (star (b : L) - b) = 1)
    (s : Ew L u) (hs : cw C hu s = s) (h1 : Valued.v s = 1) : ∃ t, cw C hu t * t = s ∧ Valued.v t = 1 := by
  let _ := placeCompletionStarRing C hu
  obtain ⟨b, hb⟩ := hb
  have hv : ∀ x : Ew L u, Valued.v (star x) = Valued.v x := valuation_localConj C hu
  have hf : Finite (IsLocalRing.ResidueField (u.adicCompletionIntegers L)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have hN := norm_onto hv hf (int_cpt u) (cont_val u) (continuous_localConj C hu) (b := algebraMap L _ (b : L))
    ((v_alg _ _).trans_le (u.valuation_le_one b)) (by
      rw [← hb, ← v_alg, map_sub (algebraMap L _), ← cw_algebraMap_eq_algebraMap_star C hu]; rfl)
  obtain ⟨t, ht⟩ := hN s hs h1
  refine ⟨t, ht, ?_⟩
  have := congrArg Valued.v ht
  rw [map_mul, hv, h1, ← sq] at this
  exact (pow_eq_one_iff_left two_ne_zero).1 this
end QuaternionJacquetLanglands.IdelicHilbertNinety
end
end
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField Matrix AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A UnitaryTraceComparison.CMClassFieldTheory Filter WithZero
open AutomorphicRepresentationsGL (FiniteAdeles₄ ev reE)
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.IdelicHilbertNinety
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
theorem mkR (t : (FiniteAdeles₄ F)ˣ) (S : Set (Pl F)) (r : ∀ v : Pl F, Fv F v)
    (hr : ∀ v ∈ S, Valued.v (r v) = 1 ∧ r v ^ 2 = t.val v) :
    ∃ R : (FiniteAdeles₄ F)ˣ, R ∈ HeckeCharacterExtension₃.UnitIdeles₂ F ∧ ∀ v ∈ S, R.val v = r v := by
  let f : ∀ v : Pl F, Fv F v := fun v => if v ∈ S then r v else 1
  have fv : ∀ v, Valued.v (f v) = 1 := fun v => by
    simp only [f]; split_ifs with h
    · exact (hr v h).1
    · exact map_one _
  obtain ⟨R, hR⟩ := exists_unit (E := F) f (fun v e => by simpa [e] using fv v) (Eventually.of_forall fv)
  exact ⟨R, HeckeCharacterExtension₃.mem_unitIdeles_iff₃.2 fun v => by rw [hR]; exact fv v, fun v hv => (hR v).trans (if_pos hv)⟩
theorem open_W (S : Set (Pl F)) (hS : S.Finite) (ε : Pl F → ℝ) :
    IsOpen {t : (FiniteAdeles₄ F)ˣ | t ∈ HeckeCharacterExtension₃.UnitIdeles₂ F ∧ ∀ v ∈ S, ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε v} :=
  HeckeCharacterExtension₃.isOpen_unitIdeles.inter (by
    have e : {t : (FiniteAdeles₄ F)ˣ | ∀ v ∈ S, ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε v} =
        ⋂ v ∈ S, {t : (FiniteAdeles₄ F)ˣ | ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε v} := by ext; simp
    change IsOpen {t : (FiniteAdeles₄ F)ˣ | ∀ v ∈ S, ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε v}
    rw [e]
    exact hS.isOpen_biInter fun v _ => isOpen_lt (continuous_norm.comp
      ((Units.continuous_val.comp (HeckeCharacterExtension₃.continuous_ideleComponent v)).sub continuous_const)) continuous_const)
theorem one_W (S : Set (Pl F)) (ε : Pl F → ℝ) (hε : ∀ v, 0 < ε v) :
    (1 : (FiniteAdeles₄ F)ˣ) ∈ {t : (FiniteAdeles₄ F)ˣ | t ∈ HeckeCharacterExtension₃.UnitIdeles₂ F ∧ ∀ v ∈ S, ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε v} :=
  ⟨one_mem _, fun v _ => by rw [map_one, Units.val_one, sub_self, norm_zero]; exact hε v⟩
theorem c6 (C : AdConj L) : IsOpen (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)) := by
  set B := {w : Pl L | conjPlace L w = w ∧ ¬ ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1}
  have hB : B.Finite := (eventually_cofinite.1 ae_b).subset fun w hw => hw.2
  set S := und (algebraMap F L) '' B
  have hS : S.Finite := hB.image _
  choose ε' hε' hsq using fun v : Pl F => sqrt_near (v := v) one_pos
  have sub : GeneralLinearGroup.det ⁻¹' {t : (FiniteAdeles₄ F)ˣ | t ∈ HeckeCharacterExtension₃.UnitIdeles₂ F ∧ ∀ v ∈ S, ‖(HeckeCharacterExtension₃.evJ v t : FinitePlaceCompletion v) - 1‖ < ε' v} ⊆
      (NormDeterminantSubgroup F C : Set (FiniteAdelicGL2 F)) := by
    rintro g ⟨ht, hW⟩
    have : ∀ v ∈ S, ∃ r, r ^ 2 = (GeneralLinearGroup.det g).val v ∧ ‖r - 1‖ < 1 := fun v hv =>
      hsq v _ (by rw [← HeckeCharacterExtension₃.coe_ideleComponent]; exact hW v hv)
    choose! r hr1 hr2 using this
    obtain ⟨R, hR, hRv⟩ := mkR _ S r (fun v hv => ⟨v_one (hr2 v hv), hr1 v hv⟩)
    obtain ⟨z, hz, -, -⟩ := mk_norm C _ R S ht hR (fun v hv => by rw [hRv v hv, hr1 v hv]) fun w hw hs => by
      have hb : ∃ b : 𝓞 L, w.valuation L (star (b : L) - b) = 1 := by
        by_contra nb; exact hs ⟨w, ⟨hw, nb⟩, rfl⟩
      exact exists_unit_norm_eq_of_unramified_local C hw hb _ (by rw [← c_apply C hw, show (bcI F L _).val = FiniteAdeleInclusion₃ F L _ from rfl, AdelicConjugation₂.adelicConj_baseAdele])
        (valuation_baseChangeIdele_eq_one _ ht w)
    exact ⟨z, hz.symm⟩
  exact Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (((open_W S hS ε').preimage
    GeneralLinearGroup.continuous_det).mem_nhds (by rw [Set.mem_preimage, map_one]; exact one_W S ε' hε')) sub)
theorem c5 (C : AdConj L) : ∀ V ∈ 𝓝 (1 : (FiniteAdeles₄ L)ˣ), ∃ V' ∈ 𝓝 (1 : (FiniteAdeles₄ F)ˣ), ∀ t ∈ V',
    (∃ z, bcI F L t = z * C.u z) → ∃ z ∈ V, bcI F L t = z * C.u z := by
  intro V hV
  obtain ⟨T, hT⟩ := nbT hV
  set m : ℤ := -1 - ∑ p ∈ T, |p.2|
  have hm : ∀ p ∈ T, m ≤ p.2 := fun p hp => by
    have a := Finset.single_le_sum (f := fun p : Pl L × ℤ => |p.2|) (fun _ _ => abs_nonneg _) hp
    have b := neg_abs_le p.2
    have c : (0 : ℤ) ≤ ∑ p ∈ T, |p.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have m1 : m ≤ -1 := by
    have c : (0 : ℤ) ≤ ∑ p ∈ T, |p.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set S : Set (Pl F) := ((T.image fun p => und (algebraMap F L) p.1 : Finset (Pl F)) : Set (Pl F))
  have hS : S.Finite := Finset.finite_toSet _
  have hN : ∀ v : Pl F, ∃ ε > 0, ∀ x : Fv F v, ‖x - 1‖ < ε → Valued.v (x - 1) ≤ exp m := fun v => by
    have : {y : FinitePlaceCompletion v | Valued.v y ≤ exp m} ∈ 𝓝 (0 : FinitePlaceCompletion v) := (open_le v m).mem_nhds (by simp)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 this
    exact ⟨ε, hε, fun x hx => hb (by rwa [Metric.mem_ball, dist_zero_right])⟩
  choose ε hε hεN using hN
  choose ε' hε' hsq using fun v : Pl F => sqrt_near (v := v) (hε v)
  refine ⟨_, (open_W S hS ε').mem_nhds (one_W S ε' hε'), fun t ⟨ht, hW⟩ ⟨z, hz⟩ => ?_⟩
  have : ∀ v ∈ S, ∃ r, r ^ 2 = t.val v ∧ ‖r - 1‖ < ε v := fun v hv =>
    hsq v _ (by rw [← HeckeCharacterExtension₃.coe_ideleComponent]; exact hW v hv)
  choose! r hr1 hr2 using this
  have hrv : ∀ v ∈ S, Valued.v (r v - 1) ≤ exp m := fun v hv => hεN v _ (hr2 v hv)
  have lt1 : ∀ v ∈ S, Valued.v (r v - 1) < 1 := fun v hv =>
    (hrv v hv).trans_lt (lt_of_le_of_lt (exp_le_exp.2 m1) (by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)))
  have hr1' : ∀ v ∈ S, Valued.v (r v) = 1 := fun v hv => by
    have e : r v = 1 + (r v - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact lt1 v hv
  obtain ⟨R, hR, hRv⟩ := mkR t S r (fun v hv => ⟨hr1' v hv, hr1 v hv⟩)
  obtain ⟨z', hz', hOI, hS'⟩ := mk_norm C t R S ht hR (fun v hv => by rw [hRv v hv, hr1 v hv]) fun w hw _ => by
    have e := congrArg (fun x : (FiniteAdeles₄ L)ˣ => x.val w) hz
    simp only [Units.val_mul, ad_mul, c_u, c_apply C hw] at e
    refine ⟨z.val w, by rw [e, mul_comm], ?_⟩
    have e2 := congrArg Valued.v e
    rw [valuation_baseChangeIdele_eq_one t ht w, map_mul, valuation_localConj, ← sq] at e2
    exact (pow_eq_one_iff_left two_ne_zero).1 e2.symm
  refine ⟨z', hT z' hOI fun p hp => ?_, hz'⟩
  have hu : und (algebraMap F L) p.1 ∈ S := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)
  refine ⟨?_, ?_⟩
  · rw [HeckeCharacterExtension₃.coe_ideleComponent]; exact HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 hOI p.1
  · rw [HeckeCharacterExtension₃.coe_ideleComponent, hS' _ hu]
    change Valued.v (fu (E := F) p.1 (R.val _) - 1) ≤ exp p.2
    rw [hRv _ hu, ← map_one (fu (E := F) p.1), ← map_sub]
    obtain ⟨e, e0, he⟩ := (ex_algebraMap_fu (E := F) p.1).val (liesOver_placeBelow₂ _ p.1)
    rw [he]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ]
    calc _ ≤ Valued.v (r _ - 1) := mul_le_of_le_one_left' (pow_le_one' (lt1 _ hu).le k)
      _ ≤ exp m := hrv _ hu
      _ ≤ exp p.2 := exp_le_exp.2 (hm p hp)
end QuaternionJacquetLanglands.IdelicHilbertNinety
open QuaternionJacquetLanglands.IdelicHilbertNinety in
theorem QuaternionJacquetLanglands.hil (hA : QuaternionJacquetLanglands.Alg) : QuaternionJacquetLanglands.AdelicHilbert90 := by
  intro F L _ _ _ _ _ C Q _ hd
  exact ⟨DefiniteUnitaryGroup.cont_c C, UnitaryBaseChange.UnitaryTorusNorm.continuous_adeleBaseChangeHom, inj, c_fix C hd, c5 C, c6 C, c7 C, c8 C hd, c9 hA C hd Q, c10 hA C hd Q⟩
end
end
