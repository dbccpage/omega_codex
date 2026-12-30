import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.HilbertWeightRaising
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F]

theorem exists_unif (v : RamanujanSelberg.Pl F) : ∃ ϖ : (Fv F v)ˣ, Unif v ϖ := by
  obtain ⟨p, hp⟩ := v.valuation_exists_uniformizer F
  have h : Valued.v (p : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hp]
  refine ⟨Units.mk0 _ fun h0 => ?_, h⟩
  rw [h0, map_zero] at h
  exact WithZero.zero_ne_coe h

theorem nat_q_pos (v : RamanujanSelberg.Pl F) : 0 < Ideal.absNorm v.asIdeal :=
  Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem q_ne (v : RamanujanSelberg.Pl F) : (q v : ℂ) ≠ 0 := by
  have : q v = (Ideal.absNorm v.asIdeal : ℝ) := rfl
  rw [this]; exact_mod_cast (nat_q_pos v).ne'

theorem q_cast (v : RamanujanSelberg.Pl F) : (q v : ℂ) = (Ideal.absNorm v.asIdeal : ℕ) := by
  have : q v = (Ideal.absNorm v.asIdeal : ℝ) := rfl
  rw [this]; simp

theorem ab_pos (y : (FiniteAdeles₄ F)ˣ) : 0 < ab y := by
  refine finprod_induction (p := fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun v => ?_
  exact norm_pos_iff.2 ((y.isUnit.map (ev v)).ne_zero)

theorem sq_ne (y : (FiniteAdeles₄ F)ˣ) : ((√(ab y) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (ab_pos y)).ne'

instance quotFin (v : RamanujanSelberg.Pl F) : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _

section TTs
variable {H : Type} [Group H] {V : Type} [AddCommMonoid V] (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (j : GLv (Fin 2) v →* H)
theorem TT_eq (φ : H → V) (g : H) : TT v ϖ j φ g =
    (∑ b : 𝓞 F ⧸ v.asIdeal, φ (g * j (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) + φ (g * j (dd 1 ϖ)) := by
  unfold TT; rw [finsum_eq_sum_of_fintype]
end TTs

theorem diagonal_mul_eq_mul_diagonal {A : Type} [CommRing A] (a a' d d' : Aˣ) : dd (a * a') (d * d') = dd a d * dd a' d' := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [dd]

theorem diagonal_mem_maximalCompact_of_valuation_one (v : RamanujanSelberg.Pl F) (u : (Fv F v)ˣ) (hu : Valued.v u.val = 1) :
    (dd u 1 : GLv (Fin 2) v) ∈ RamanujanSelberg.KO v 2 ∧ (dd 1 u : GLv (Fin 2) v) ∈ RamanujanSelberg.KO v 2 := by
  have h1 : u.val ∈ v.adicCompletionIntegers F := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le
  have h2 : (u⁻¹).val ∈ v.adicCompletionIntegers F := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one])
  have h0 := (v.adicCompletionIntegers F).zero_mem
  have h3 := (v.adicCompletionIntegers F).one_mem
  constructor <;> refine (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun a b => ?_ <;>
    fin_cases a <;> fin_cases b <;> simp [dd, h1, h0, h3, Units.val_inv_eq_inv_val] <;> simpa using h2

theorem TT_unif {H : Type} [Group H] {V : Type} [AddCommMonoid V] {v : RamanujanSelberg.Pl F} (j : GLv (Fin 2) v →* H) (φ : H → V)
    (hφ : ∀ u ∈ RamanujanSelberg.KO v 2, ∀ g, φ (g * j u) = φ g) {ϖ ϖ' : (Fv F v)ˣ} (h : Unif v ϖ) (h' : Unif v ϖ') (g : H) :
    TT v ϖ' j φ g = TT v ϖ j φ g := by
  obtain ⟨u, rfl⟩ : ∃ u, ϖ' = ϖ * u := ⟨ϖ⁻¹ * ϖ', by simp⟩
  have hu : Valued.v u.val = 1 := by
    have h1 : Valued.v (ϖ * u).val = Valued.v ϖ.val := by rw [h', h]
    rw [Units.val_mul, map_mul] at h1
    have h0 : Valued.v ϖ.val ≠ 0 := by simp
    exact mul_left_cancel₀ h0 (h1.trans (mul_one _).symm)
  obtain ⟨k1, k2⟩ := diagonal_mem_maximalCompact_of_valuation_one v u hu
  rw [TT_eq, TT_eq]
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    have : (dd (ϖ * u) 1 : GLv (Fin 2) v) = dd ϖ 1 * dd u 1 := by rw [← diagonal_mul_eq_mul_diagonal, mul_one]
    rw [this, ← mul_assoc, map_mul, ← mul_assoc, hφ _ k1]
  · have : (dd 1 (ϖ * u) : GLv (Fin 2) v) = dd 1 ϖ * dd 1 u := by rw [← diagonal_mul_eq_mul_diagonal, mul_one]
    rw [this, map_mul, ← mul_assoc, hφ _ k2]

def TkL (k : ℕ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) : FourierCoefficientFamily F →ₗ[ℂ] FourierCoefficientFamily F where
  toFun := NormalisedHeckeOperator₃ k v ϖ
  map_add' a b := by
    funext g
    simp only [NormalisedHeckeOperator₃, TT_eq, Pi.add_apply, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' t a := by
    funext g
    simp only [NormalisedHeckeOperator₃, TT_eq, Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum, ← smul_add]
    rw [smul_comm]

theorem heckeLinearMap_apply (k : ℕ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (a : FourierCoefficientFamily F) : TkL k v ϖ a = NormalisedHeckeOperator₃ k v ϖ a := rfl

def NormalisedCoefficientsLinearMap (k : ℕ) : FourierCoefficientFamily F →ₗ[ℂ] ((FiniteAdeles₄ F)ˣ → ℂ) where
  toFun a y := AA k a y
  map_add' a b := by funext y; simp [AA, add_div]
  map_smul' t a := by funext y; simp [AA, mul_div_assoc]

theorem AL_apply_eq_AA (k : ℕ) (a : FourierCoefficientFamily F) (y : (FiniteAdeles₄ F)ˣ) : NormalisedCoefficientsLinearMap k a y = AA k a y := rfl

theorem ideleCoefficient_smul_eq (k : ℕ) (t : ℂ) (a : FourierCoefficientFamily F) (y : (FiniteAdeles₄ F)ˣ) : AA k (t • a) y = t * AA k a y := by
  have := congrFun ((NormalisedCoefficientsLinearMap k).map_smul t a) y
  simpa [AL_apply_eq_AA] using this

section red
variable {k : Type} [Field k] (red : ComplexAlgebraicIntegers →+* k)
theorem int_of_R {R : Subring ℂ} (hR : Module.Finite ℤ R) {x : ℂ} (hx : x ∈ R) : IsIntegral ℤ x := by
  have h := Algebra.IsIntegral.isIntegral (R := ℤ) (⟨x, hx⟩ : R)
  exact h.map (R.subtype.toIntAlgHom)

theorem rd_eq_of_eq_add_char_mul (p : ℕ) [CharP k p] {x z r : ℂ} (hz : IsIntegral ℤ z) (hr : IsIntegral ℤ r) (hx : x = z + p * r) :
    rd red x = rd red z := by
  have hp : IsIntegral ℤ (p : ℂ) := by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (p : ℤ))
  have hx' : IsIntegral ℤ x := hx ▸ hz.add (hp.mul hr)
  rw [rd, rd, dif_pos hx', dif_pos hz]
  have : (⟨x, hx'⟩ : ComplexAlgebraicIntegers) = ⟨z, hz⟩ + (p : ComplexAlgebraicIntegers) * ⟨r, hr⟩ := Subtype.ext (by simpa using hx)
  rw [this, map_add, map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul, add_zero]
end red

theorem coprime_of_notMem (v : RamanujanSelberg.Pl F) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∉ v.asIdeal) :
    Nat.Coprime p (Ideal.absNorm v.asIdeal) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have := Fact.mk hp
  have hc : Nat.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← hc] at hd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hd
  have hm : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have h1 : (p : 𝓞 F ⧸ v.asIdeal) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx]; exact addOrderOf_nsmul_eq_zero x
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hx
    exact hp.one_lt.ne hx
  have h2 : (p : 𝓞 F ⧸ v.asIdeal) = 0 := (mul_eq_zero.1 h1).resolve_right hx0
  apply hv
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simpa using h2

theorem fermat (v : RamanujanSelberg.Pl F) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∉ v.asIdeal) :
    ∃ m : ℤ, ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ^ (4 * (p - 1)) = 1 + p * m := by
  have := Fact.mk hp
  have hc := coprime_of_notMem v hp hv
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc ((ZMod.natCast_eq_zero_iff _ p).1 h)
  have h1 := ZMod.pow_card_sub_one_eq_one h0
  have h2 : ((((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ^ (4 * (p - 1)) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [mul_comm, pow_mul, h1]; simp
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h2
  exact ⟨m, by linarith⟩

theorem over_finite (p : ℕ) (hp : p.Prime) : {v : RamanujanSelberg.Pl F | (p : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have h0 : (Ideal.span {(p : 𝓞 F)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact Ideal.dvd_span_singleton.2 hv
end SolubleTowers.H.HilbertWeightRaising
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.HilbertWeightRaising
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F]

theorem cong_mul [IsTotallyReal F] (hSer : FourierSeriesBasicProperties) (p : ℕ) (R : Subring ℂ) (a b : FourierCoefficientFamily F) (w : ℕ) (ha : IsParallelWeightModularForm 1 a) (ha0 : ∀ g, a g 0 = 0)
    (hcoef : ∀ (y : (FiniteAdeles₄ F)ˣ) (ξ : Fˣ), Pos (ξ : F) →
      a (dd y 1) ξ = ((√(ab y) : ℝ) : ℂ) ^ 1 * AA 1 a (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * y))
    (hR : ∀ y, AA 1 a y ∈ R) (hb : IsParallelWeightModularForm w b)
    (hb0 : ∀ y : (FiniteAdeles₄ F)ˣ, b (dd y 1) 0 = ((√(ab y) : ℝ) : ℂ) ^ w ∧
      ∀ ξ ≠ 0, ∃ m : ℤ, b (dd y 1) ξ = ((√(ab y) : ℝ) : ℂ) ^ w * (p * m)) (y : (FiniteAdeles₄ F)ˣ) :
    ∃ r ∈ R, AA (1 + w) (mulC a b) y = AA 1 a y + p * r := by
  obtain ⟨-, -, -, s4, -⟩ := hSer F
  have hs := sq_ne y
  set g : FiniteAdelicGL2₂ F := dd y 1 with hg
  set s : ℂ := ((√(ab y) : ℝ) : ℂ) with hsd
  have hfin : {η | a g η * b g (1 - η) ≠ 0}.Finite := (s4 (a g) (b g) (ha.1 g) (hb.1 g)).2.1 1
  have claim : ∀ η : F, ∃ r ∈ R, η ≠ 1 → a g η * b g (1 - η) / s ^ (1 + w) = p * r := by
    intro η
    by_cases h1 : η = 1
    · exact ⟨0, R.zero_mem, fun h => absurd h1 h⟩
    by_cases h0 : a g η = 0
    · exact ⟨0, R.zero_mem, fun _ => by simp [h0]⟩
    have hη0 : η ≠ 0 := by
      rintro rfl
      exact h0 (ha0 g)
    have hpos : Pos η := by
      obtain ⟨N, A, C, -, hc⟩ := ha.1 g
      exact ((hc η).1 h0).1.resolve_left hη0
    obtain ⟨m, hm⟩ := (hb0 y).2 (1 - η) (sub_ne_zero.2 (Ne.symm h1))
    have hA := hcoef y (Units.mk0 η hη0) hpos
    refine ⟨m * AA 1 a (FiniteAdeleRing.unitEmbedding (𝓞 F) F (Units.mk0 η hη0) * y),
      R.mul_mem (intCast_mem R m) (hR _), fun _ => ?_⟩
    simp only [Units.val_mk0] at hA
    rw [show a g η = s ^ 1 * _ from hA, show b g (1 - η) = s ^ w * (p * m) from hm, pow_add]
    field_simp
  choose r hr hr' using claim
  have h1 : a g 1 * b g (1 - 1) / s ^ (1 + w) = AA 1 a y := by
    rw [sub_self, show b g 0 = s ^ w from (hb0 y).1, pow_add, show AA 1 a y = a g 1 / s ^ 1 from rfl]
    field_simp
  refine ⟨∑ η ∈ hfin.toFinset.erase 1, r η, R.sum_mem fun η _ => hr η, ?_⟩
  have hsum : (∑ᶠ η, a g η * b g (1 - η)) = ∑ η ∈ insert 1 (hfin.toFinset.erase 1), a g η * b g (1 - η) := by
    refine finsum_eq_sum_of_support_subset _ fun η hη => ?_
    by_cases e : η = 1
    · simp [e]
    · simp only [Finset.coe_insert, Finset.coe_erase, Set.Finite.coe_toFinset]
      exact Or.inr ⟨hη, e⟩
  show (∑ᶠ η, a g η * b g (1 - η)) / s ^ (1 + w) = _
  rw [hsum, Finset.sum_insert (by simp), add_div, h1, Finset.sum_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun η hη => hr' η (Finset.ne_of_mem_erase hη)

theorem cong_abs {Y : Type} (R : Subring ℂ) (p : ℕ) (A1 AG : Y → ℂ) (hA1 : ∀ y, A1 y ∈ R) (hc : ∀ y, ∃ r ∈ R, AG y = A1 y + p * r)
    (e : Prop) (y y1 y2 : Y) (c Q lam : ℂ) (m : ℤ) (hQ : Q = 1 + p * m) (hcR : c ∈ R) (hl : lam ∈ R)
    (h1 : lam * A1 y = (if e then A1 y1 else 0) + c * A1 y2) :
    ∃ r ∈ R, (if e then AG y1 else 0) + Q * c * AG y2 = lam * AG y + p * r := by
  obtain ⟨r1, m1, e1⟩ := hc y1
  obtain ⟨r2, m2, e2⟩ := hc y2
  obtain ⟨r3, m3, e3⟩ := hc y
  have hp : (p : ℂ) ∈ R := natCast_mem R p
  have hm : (m : ℂ) ∈ R := intCast_mem R m
  have hQR : Q ∈ R := by
    rw [hQ]; exact R.add_mem R.one_mem (R.mul_mem hp hm)
  refine ⟨(if e then r1 else 0) + m * c * A1 y2 + Q * c * r2 - lam * r3, ?_, ?_⟩
  · refine R.sub_mem (R.add_mem (R.add_mem ?_ (R.mul_mem (R.mul_mem hm hcR) (hA1 _))) (R.mul_mem (R.mul_mem hQR hcR) m2)) (R.mul_mem hl m3)
    split_ifs
    · exact m1
    · exact R.zero_mem
  · rw [e1, e2, e3, hQ]
    split_ifs at h1 ⊢ <;> linear_combination -h1

theorem Q_eq (v : RamanujanSelberg.Pl F) (w : ℕ) : (q v : ℂ) ^ (1 + w) / (q v : ℂ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ w := by
  have h := q_ne v
  rw [pow_add, pow_one, mul_div_cancel_left₀ _ h, q_cast]

theorem raiseC (hSer : FourierSeriesBasicProperties) (hHk : HkC) (hLev : ExistsLevelSubgroup) (hFin : CuspFormBoundedFiniteDetermination) (hMul : CuspFormMulModularForm) (hThE : ThE) (hIn4 : EigenformNormalization) (hDS : DeligneSerreLifting₂) : RaiseC := by
  intro F _ _ _ S K ω a lam R p k _ _ red hp hR hLevK hU hCu ha hEg hlam
  obtain ⟨S1, K1, a1, hS1, hL1, hC1, hE1, hAR, y0, hy0⟩ := hIn4 F 1 S K ω a lam R one_pos hLevK hCu ha hEg hlam
  obtain ⟨b, Kb, hbM, hKbo, hbK, hbZ, hb⟩ := hThE F p hp
  obtain ⟨S₀, hH⟩ := hHk F
  obtain ⟨S2, K2, hS2, hK2, hL2⟩ := hLev F (K1 ⊓ Kb) (S1 ∪ (over_finite (F := F) p hp).toFinset ∪ S₀) (hL1.1.inter hKbo)
  have hC2 : IsHilbertCuspForm 1 K2 ω a1 := ⟨hC1.1, hC1.2.1, fun u hu => hC1.2.2.1 u (hK2 hu).1, hC1.2.2.2⟩
  set w := 4 * (p - 1) with hw
  set G := mulC a1 b with hGd
  have hG : IsHilbertCuspForm (1 + w) K2 ω G := hMul F 1 w K2 ω a1 b hC2 hbM (fun u hu g => hbK u (hK2 hu).2 g) hbZ
  obtain ⟨-, W, hW, hWf⟩ := hFin F (1 + w) K2 ω hL2.1 hU
  have hnS : ∀ {v}, v ∉ S2 → v ∉ S1 ∧ v ∉ S ∧ v ∉ S2 ∪ S₀ ∧ (p : 𝓞 F) ∉ v.asIdeal := fun {v} hv => by
    have h1 : ∀ {x}, x ∈ S1 ∪ (over_finite (F := F) p hp).toFinset ∪ S₀ → x ∈ S2 := fun h => hS2 h
    refine ⟨fun h => hv (h1 (by simp [h])), fun h => hv (h1 (by simp [hS1 h])), ?_, fun h => hv (h1 (by simp [h]))⟩
    simp only [Finset.mem_union, not_or]
    exact ⟨hv, fun h => hv (h1 (by simp [h]))⟩
  choose ϖ₀ hϖ₀ using exists_unif (F := F)
  have hcl := fun (x : FourierCoefficientFamily F) (hx : x ∈ W) => hH (1 + w) S2 K2 ω x hL2 ((hW x).1 hx)
  have hcl1 := hH 1 S2 K2 ω a1 hL2 hC2
  have hTW : ∀ i : {v : RamanujanSelberg.Pl F // v ∉ S2}, ∀ x ∈ W, TkL (1 + w) i.1 (ϖ₀ i.1) x ∈ W := fun i x hx =>
    (hW _).2 ((hcl x hx).2.2 i.1 (hnS i.2).2.2.1 _ (hϖ₀ _)).1
  let T : {v : RamanujanSelberg.Pl F // v ∉ S2} → Module.End ℂ W := fun i => (TkL (1 + w) i.1 (ϖ₀ i.1)).restrict (hTW i)
  have hTv : ∀ i (x : W), (T i x).1 = NormalisedHeckeOperator₃ (1 + w) i.1 (ϖ₀ i.1) x.1 := fun i x => rfl
  let c : W →ₗ[ℂ] ((FiniteAdeles₄ F)ˣ → ℂ) := (NormalisedCoefficientsLinearMap (1 + w)).comp W.subtype
  have hc : ∀ x y, c x y = AA (1 + w) x.1 y := fun x y => rfl
  have hGW : G ∈ W := (hW G).2 hG
  have hcong := cong_mul hSer p R a1 b w hC1.1 hC1.2.1 hcl1.1 hAR hbM hb
  have hT : ∀ (i : {v : RamanujanSelberg.Pl F // v ∉ S2}) y, ∃ r ∈ R, AA (1 + w) (NormalisedHeckeOperator₃ (1 + w) i.1 (ϖ₀ i.1) G) y = lam i.1 * AA (1 + w) G y + p * r := by
    intro i y
    obtain ⟨m, hm⟩ := fermat i.1 hp (hnS i.2).2.2.2
    have e1 := ((hcl G hGW).2.2 i.1 (hnS i.2).2.2.1 _ (hϖ₀ _)).2.2.1 y
    have e2 := (hcl1.2.2 i.1 (hnS i.2).2.2.1 _ (hϖ₀ _)).2.2.1 y
    rw [hE1 i.1 (hnS i.2).1 _ (hϖ₀ _), ideleCoefficient_smul_eq] at e2
    have hq : (q i.1 : ℂ) ^ 1 / (q i.1 : ℂ) = 1 := by rw [pow_one, div_self (q_ne _)]
    rw [hq, one_mul] at e2
    rw [e1, Q_eq]
    refine cong_abs R p (AA 1 a1) (AA (1 + w) G) hAR hcong _ y _ _ _ _ _ m ?_ ((hlam i.1 (hnS i.2).2.1).2 _ (hϖ₀ _)) (hlam i.1 (hnS i.2).2.1).1 e2
    exact_mod_cast hm
  obtain ⟨x, hx0, hx⟩ := hDS W (FiniteAdeles₄ F)ˣ {v : RamanujanSelberg.Pl F // v ∉ S2} R c T p k red ⟨G, hGW⟩ (fun i => lam i.1) hp hR
    ((injective_iff_map_eq_zero c).2 fun z hz => Subtype.ext ((hcl z.1 z.2).2.1 fun y => congrFun hz y))
    (fun i j => LinearMap.ext fun z => Subtype.ext
      (((hcl z.1 z.2).2.2 i.1 (hnS i.2).2.2.1 _ (hϖ₀ _)).2.2.2 j.1 (hnS j.2).2.2.1 _ (hϖ₀ _)))
    (fun i y => by
      have hq : ((Ideal.absNorm i.1.asIdeal : ℕ) : ℂ) ^ w * (ω (at1 i.1 (ϖ₀ i.1)) : ℂ) ∈ R :=
        R.mul_mem (R.pow_mem (natCast_mem R _) _) ((hlam i.1 (hnS i.2).2.1).2 _ (hϖ₀ _))
      refine ⟨(if ‖ev i.1 y.val‖ ≤ 1 then Finsupp.single (y * at1 i.1 (ϖ₀ i.1)) 1 else 0) +
        Finsupp.single (y * (at1 i.1 (ϖ₀ i.1))⁻¹) (((Ideal.absNorm i.1.asIdeal : ℕ) : ℂ) ^ w * (ω (at1 i.1 (ϖ₀ i.1)) : ℂ)), fun y' => ?_, fun z => ?_⟩
      · rw [Finsupp.add_apply]
        refine R.add_mem ?_ ?_
        · split_ifs
          · rw [Finsupp.single_apply]
            split_ifs
            · exact R.one_mem
            · exact R.zero_mem
          · simp [R.zero_mem]
        · rw [Finsupp.single_apply]
          split_ifs
          · exact hq
          · exact R.zero_mem
      · show AA (1 + w) (NormalisedHeckeOperator₃ (1 + w) i.1 (ϖ₀ i.1) z.1) y = _
        rw [((hcl z.1 z.2).2.2 i.1 (hnS i.2).2.2.1 _ (hϖ₀ _)).2.2.1 y, Q_eq,
          Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp)]
        congr 1
        split_ifs
        · rw [Finsupp.sum_single_index (by simp), one_mul]
          rfl
        · simp)
    (fun y => by
      obtain ⟨r, hr, e⟩ := hcong y
      show AA (1 + w) G y ∈ R
      rw [e]
      exact R.add_mem (hAR y) (R.mul_mem (natCast_mem R p) hr))
    ⟨y0, by
      obtain ⟨r, hr, e⟩ := hcong y0
      rw [hy0] at e
      have : rd red (c ⟨G, hGW⟩ y0) = rd red 1 := rd_eq_of_eq_add_char_mul red p isIntegral_one (int_of_R hR hr) e
      rw [this, rd, dif_pos isIntegral_one]
      have : (⟨1, isIntegral_one⟩ : ComplexAlgebraicIntegers) = 1 := rfl
      rw [this, map_one]
      exact one_ne_zero⟩
    (fun i => ⟨(hlam i.1 (hnS i.2).2.1).1, fun y => by
      obtain ⟨r, hr, e⟩ := hT i y
      have hGy : AA (1 + w) G y ∈ R := by
        obtain ⟨r', hr', e'⟩ := hcong y
        rw [e']
        exact R.add_mem (hAR y) (R.mul_mem (natCast_mem R p) hr')
      exact rd_eq_of_eq_add_char_mul red p (int_of_R hR (R.mul_mem (hlam i.1 (hnS i.2).2.1).1 hGy)) (int_of_R hR hr) e⟩)
  choose l0 hl0 hl0' using hx
  refine ⟨S2, K2, x.1, fun v => if h : v ∉ S2 then l0 ⟨v, h⟩ else 0, ?_, hL2, (hW _).1 x.2, ?_, ?_, ?_⟩
  · intro v hv
    exact hS2 (by simp [hS1 hv])
  · exact fun h => hx0 (Subtype.ext h)
  · intro v hv ϖ hϖ
    have hCx := (hW _).1 x.2
    have h1 : NormalisedHeckeOperator₃ (1 + w) v ϖ x.1 = NormalisedHeckeOperator₃ (1 + w) v (ϖ₀ v) x.1 := by
      funext g
      unfold NormalisedHeckeOperator₃
      rw [TT_unif (localToFiniteAdelicGL2₂ v) x.1 (fun u hu g => hCx.2.2.1 _ ((hL2.2 v hv).1 u hu) g) (hϖ₀ v) hϖ g]
    rw [h1]
    beta_reduce
    rw [dif_pos hv]
    exact congrArg Subtype.val (hl0 ⟨v, hv⟩)
  · intro v hv
    simp only [dif_pos hv]
    exact hl0' ⟨v, hv⟩
end SolubleTowers.H.HilbertWeightRaising
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.HilbertWeightRaising
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F]

theorem gr_zero : HasPolynomialGrowthCoeffs (0 : F → ℂ) := ⟨1, 0, 0, one_pos, fun ξ => ⟨by simp, by simp⟩⟩

section ser
variable [IsTotallyReal F] (hSer : FourierSeriesBasicProperties)
include hSer
theorem gr_add {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') : HasPolynomialGrowthCoeffs (c + c') := by
  obtain ⟨-, -, -, -, s5, -⟩ := hSer F
  simpa using s5 c c' 1 h h'
theorem gr_smul {c : F → ℂ} (t : ℂ) (h : HasPolynomialGrowthCoeffs c) : HasPolynomialGrowthCoeffs (t • c) := by
  obtain ⟨-, -, -, -, s5, -⟩ := hSer F
  simpa using s5 0 c t gr_zero h
theorem ser_add {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') {z : Pt F} (hz : Up z) : ser (c + c') z = ser c z + ser c' z := by
  obtain ⟨s1, -⟩ := hSer F
  unfold ser
  simp only [Pi.add_apply, add_mul]
  exact (s1 c z h hz).of_norm.tsum_add (s1 c' z h' hz).of_norm
omit hSer [IsTotallyReal F] in
theorem ser_smul (t : ℂ) (c : F → ℂ) (z : Pt F) : ser (t • c) z = t * ser c z := by
  unfold ser
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left
theorem gr_sum {ι : Type} (s : Finset ι) (f : ι → F → ℂ) (h : ∀ i, HasPolynomialGrowthCoeffs (f i)) : HasPolynomialGrowthCoeffs (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using gr_zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact gr_add hSer (h i) ih
theorem ser_sum {ι : Type} (s : Finset ι) (f : ι → F → ℂ) (h : ∀ i, HasPolynomialGrowthCoeffs (f i)) {z : Pt F} (hz : Up z) :
    ser (∑ i ∈ s, f i) z = ∑ i ∈ s, ser (f i) z := by
  induction s using Finset.induction_on with
  | empty => simp [ser]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ser_add hSer (h i) (gr_sum hSer s f h) hz, ih]
end ser

def xx (g : FiniteAdelicGL2₂ F) (z : Pt F) : GK F 2 := ((fun w => mz (z w), 1), g)

theorem adelicPoint_mul (g u : FiniteAdelicGL2₂ F) (z : Pt F) : xx (g * u) z = xx g z * finitePartInclusionGL2 u := by
  simp [xx, finitePartInclusionGL2]

theorem inf2_mul_xx (g u : FiniteAdelicGL2₂ F) (z : Pt F) : finitePartInclusionGL2 u * xx g z = xx (u * g) z := by
  simp [xx, finitePartInclusionGL2]

theorem cl_eq (k : ℕ) (φ : GK F 2 → ℂ) (g : FiniteAdelicGL2₂ F) (z : Pt F) :
    cl k φ g z = φ (xx g z) / (∏ w, ((√(z w).im : ℝ) : ℂ)) ^ k := rfl

theorem isHilbertCuspForm_one_of_series_eq [IsTotallyReal F] (hSer : FourierSeriesBasicProperties) (φ : GK F 2 → ℂ) (K : Subgroup (FiniteAdelicGL2₂ F)) (ω : (FiniteAdeles₄ F)ˣ →* ℂˣ) (a : FourierCoefficientFamily F) (hM : IsParallelWeightModularForm 1 a)
    (h0 : ∀ g, a g 0 = 0) (hcl : ∀ g z, Up z → ser (a g) z = cl 1 φ g z) (hK : ∀ u ∈ K, ∀ g, φ (g * finitePartInclusionGL2 u) = φ g)
    (hZ : ∀ z g, φ (finitePartInclusionGL2 (dd z z) * g) = ω z * φ g) : IsHilbertCuspForm 1 K ω a := by
  obtain ⟨-, s2, -⟩ := hSer F
  refine ⟨hM, h0, fun u hu g => s2 _ _ (hM.1 _) (hM.1 _) fun z hz => ?_, fun t g => s2 _ _ (hM.1 _) (gr_smul hSer _ (hM.1 _)) fun z hz => ?_⟩
  · rw [hcl _ _ hz, hcl _ _ hz, cl_eq, cl_eq, adelicPoint_mul, hK u hu]
  · rw [ser_smul, hcl _ _ hz, hcl _ _ hz, cl_eq, cl_eq, ← inf2_mul_xx g (dd t t) z, hZ, mul_div_assoc]

theorem sq_mul (v : RamanujanSelberg.Pl F) : ((√(q v) : ℝ) : ℂ) * ((√(q v) : ℝ) : ℂ) = (q v : ℂ) := by
  have : (0 : ℝ) ≤ q v := by
    have : q v = (Ideal.absNorm v.asIdeal : ℝ) := rfl
    rw [this]; positivity
  rw [← ofReal_mul, Real.mul_self_sqrt this]

theorem heckeOperator_eq_smul_of_eigen [IsTotallyReal F] (hSer : FourierSeriesBasicProperties) (φ : GK F 2 → ℂ) (a : FourierCoefficientFamily F) (hM : IsParallelWeightModularForm 1 a) (hcl : ∀ g z, Up z → ser (a g) z = cl 1 φ g z)
    (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (lam : ℂ) (hT : ∀ g, TT v ϖ (finitePlaceEmbeddingGL v) φ g = (√(q v) : ℝ) * lam * φ g) : NormalisedHeckeOperator₃ 1 v ϖ a = lam • a := by
  obtain ⟨-, s2, -⟩ := hSer F
  funext g
  have hG : HasPolynomialGrowthCoeffs (∑ b : 𝓞 F ⧸ v.asIdeal, a (g * localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) := gr_sum hSer _ _ fun _ => hM.1 _
  refine s2 _ _ ?_ (gr_smul hSer _ (hM.1 _)) fun z hz => ?_
  · simp only [NormalisedHeckeOperator₃, TT_eq]
    exact gr_smul hSer _ (gr_add hSer hG (hM.1 _))
  · simp only [NormalisedHeckeOperator₃, TT_eq, Pi.smul_apply]
    rw [ser_smul, ser_smul, ser_add hSer hG (hM.1 _) hz, ser_sum hSer _ _ (fun _ => hM.1 _) hz, hcl _ _ hz]
    simp only [hcl _ _ hz, cl_eq, adelicPoint_mul]
    have h1 := hT (xx g z)
    rw [TT_eq] at h1
    rw [← Finset.sum_div, ← add_div]
    change _ * ((∑ b : 𝓞 F ⧸ v.asIdeal, φ (xx g z * finitePlaceEmbeddingGL v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1)) +
      φ (xx g z * finitePlaceEmbeddingGL v (dd 1 ϖ))) / _) = _
    rw [h1]
    have hq := q_ne v
    have h2 := sq_mul v
    field_simp
    rw [pow_two, h2]
end SolubleTowers.H.HilbertWeightRaising
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.HilbertWeightRaising
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F]

theorem scalar_diagonal_central {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin 2) A) : dd z z * g = g * dd z z := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem localEmbedding_scalar_eq (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : localToFiniteAdelicGL2₂ v (dd x x) = dd (at1 v x) (at1 v x) := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  show upd v ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) a b) ((dd x x).val a b) = (dd (at1 v x) (at1 v x)).val a b
  have h0 : upd v (0 : FiniteAdeles₄ F) 0 = 0 := ext_ev fun w => by
    by_cases h : w = v
    · subst h; simp [ev_update_self]
    · simp [ev_update_ne h]
  fin_cases a <;> fin_cases b <;> simp [dd, h0] <;> rfl

theorem esymm0 (α β : ℂ) : ({α, β} : Multiset ℂ).esymm 0 = 1 := by simp [Multiset.esymm]
theorem esymm1 (α β : ℂ) : ({α, β} : Multiset ℂ).esymm 1 = α + β := by
  simp [Multiset.esymm, Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one, add_comm]
theorem esymm2 (α β : ℂ) : ({α, β} : Multiset ℂ).esymm 2 = α * β := by
  simp [Multiset.esymm, Multiset.insert_eq_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one]

theorem roots (s P : ℂ) : ∃ α β : ℂ, α + β = s ∧ α * β = P := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ 2 - 4 * P) (n := 2) two_pos
  exact ⟨(s + d) / 2, (s - d) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hd⟩

section out
variable {a : FourierCoefficientFamily F} {φ : GK F 2 → ℂ}
  (hO : ∀ (J : Type) [Fintype J] (c : J → ℂ) (h : J → FiniteAdelicGL2₂ F), (∀ g, ∑ j, c j • a (g * h j) = 0) → ∀ g, ∑ j, c j * φ (g * finitePartInclusionGL2 (h j)) = 0)
include hO
theorem apply_mul_finite_eq_of_coefficient_smul (t : ℂ) (u : FiniteAdelicGL2₂ F) (h : ∀ g, a (g * u) = t • a g) (g : GK F 2) : φ (g * finitePartInclusionGL2 u) = t * φ g := by
  have := hO (Fin 2) ![1, -t] ![u, 1] (fun g => by simp [Fin.sum_univ_two, h g]) g
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, one_mul] at this
  linear_combination this

theorem sat_of (hE : HkE) {kk w : ℕ} (hkw : kk = 1 + w) {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} (hC : IsHilbertCuspForm kk K ω a) (v : RamanujanSelberg.Pl F)
    (hv : ∀ u ∈ RamanujanSelberg.KO v 2, localToFiniteAdelicGL2₂ v u ∈ K) (e : RamanujanSelberg.G F 2 ≃ₜ* GK F 2) (he : ∀ k, e (RamanujanSelberg.finitePlaceEmbedding v k) = finitePlaceEmbeddingGL v k) (l P α β : ℂ)
    (hT : ∀ ϖ, Unif v ϖ → NormalisedHeckeOperator₃ kk v ϖ a = l • a) (hP : ∀ ϖ, Unif v ϖ → (ω (at1 v ϖ) : ℂ) = P) (hαβ : α * β = P)
    (hl : l = ((√(q v) : ℝ) : ℂ) ^ w * (α + β)) : RamanujanSelberg.Sat v (fun g => φ (e g)) {α, β} := by
  have hinv : ∀ u ∈ RamanujanSelberg.KO v 2, ∀ g : GK F 2, φ (g * finitePlaceEmbeddingGL v u) = φ g := fun u hu g => by
    have := apply_mul_finite_eq_of_coefficient_smul hO 1 (localToFiniteAdelicGL2₂ v u) (fun g => by simpa using hC.2.2.1 _ (hv u hu) g) g
    rw [one_mul] at this
    exact this
  refine ⟨by simp, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [map_mul, he]
    exact hinv k hk _
  let ψ : GLv (Fin 2) v → ℂ := fun h => φ (e g * finitePlaceEmbeddingGL v h)
  have hψ : ∀ u ∈ RamanujanSelberg.KO v 2, ∀ h, ψ (h * u) = ψ h := fun u hu h => by
    simp only [ψ, map_mul, ← mul_assoc]
    exact hinv u hu _
  obtain ⟨c1, c2, c3, -⟩ := hE F v ϖ ψ hϖ hψ
  have hk : ∀ t : GLv (Fin 2) v, RamanujanSelberg.hecke v t (fun g => φ (e g)) g =
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v 2) (t : _ ⧸ RamanujanSelberg.KO v 2), ψ h.out := fun t => by
    simp only [RamanujanSelberg.hecke, ψ, map_mul, he]
  have hs := sq_mul v
  have hq := q_ne v
  have hs0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := fun h => hq (by rw [← hs, h, zero_mul])
  interval_cases i
  · rw [hk, c3, esymm0]
    simp [ψ]
  · rw [hk, c1, TT_eq]
    set τ : ℂ := ((√(q v) : ℝ) : ℂ) ^ kk / (q v : ℂ) with hτd
    have hτ : τ ≠ 0 := div_ne_zero (pow_ne_zero _ hs0) hq
    have hc : ∀ g' : FiniteAdelicGL2₂ F, (∑ b : 𝓞 F ⧸ v.asIdeal, a (g' * localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) + a (g' * localToFiniteAdelicGL2₂ v (dd 1 ϖ)) =
        (l / τ) • a g' := fun g' => by
      have h1 := congrFun (hT ϖ hϖ) g'
      simp only [NormalisedHeckeOperator₃, TT_eq, Pi.smul_apply] at h1
      rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hτ, one_smul]
    have h2 := hO (Option (Option (𝓞 F ⧸ v.asIdeal))) (fun j => j.elim (-(l / τ)) fun _ => 1)
      (fun j => j.elim 1 fun o => o.elim (localToFiniteAdelicGL2₂ v (dd 1 ϖ)) fun b => localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))
      (fun g' => by
        simp only [Fintype.sum_option, Option.elim, one_smul, mul_one]
        rw [add_comm (a (g' * localToFiniteAdelicGL2₂ v (dd 1 ϖ))), hc g']
        simp) (e g)
    simp only [Fintype.sum_option, Option.elim, one_mul, map_one, mul_one] at h2
    have key : (∑ b : 𝓞 F ⧸ v.asIdeal, φ (e g * finitePlaceEmbeddingGL v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1))) + φ (e g * finitePlaceEmbeddingGL v (dd 1 ϖ)) =
        l / τ * φ (e g) := by
      have h3 : (∑ b : 𝓞 F ⧸ v.asIdeal, φ (e g * finitePartInclusionGL2 (localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) _ b.out) * dd ϖ 1)))) + φ (e g * finitePartInclusionGL2 (localToFiniteAdelicGL2₂ v (dd 1 ϖ))) =
        l / τ * φ (e g) := by linear_combination h2
      exact h3
    simp only [one_mul, MonoidHom.id_apply, ψ]
    rw [key, esymm1, hτd, hl, hkw, ← hs, pow_add]
    norm_num
    field_simp
    simp
  · rw [hk, c2]
    have h1 : ψ (dd ϖ ϖ) = (ω (at1 v ϖ) : ℂ) * φ (e g) := by
      have := apply_mul_finite_eq_of_coefficient_smul hO (ω (at1 v ϖ) : ℂ) (dd (at1 v ϖ) (at1 v ϖ)) (fun g' => by
        rw [← scalar_diagonal_central]; exact hC.2.2.2 _ g') (e g)
      rw [← localEmbedding_scalar_eq] at this
      exact this
    rw [h1, hP ϖ hϖ, esymm2, hαβ]
    simp
end out
end SolubleTowers.H.HilbertWeightRaising
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
namespace HilbertWeightRaising
theorem zeta_ring (m : ℕ) (hm : 0 < m) : ∃ R : Subring ℂ, Module.Finite ℤ R ∧ ∀ z : ℂ, z ^ m = 1 → z ∈ R := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m := ⟨_, Complex.isPrimitiveRoot_exp m hm.ne'⟩
  have hi : IsIntegral ℤ ζ := hζ.isIntegral hm
  refine ⟨(Algebra.adjoin ℤ {ζ}).toSubring, ?_, fun z hz => ?_⟩
  · have h := hi.fg_adjoin_singleton
    exact Module.Finite.iff_fg.2 h
  · have := NeZero.mk hm.ne'
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact Subring.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) i
end HilbertWeightRaising

theorem raiseC (hSer : FourierSeriesBasicProperties) (hHk : HkC) (hLev : ExistsLevelSubgroup) (hFin : CuspFormBoundedFiniteDetermination) (hMul : CuspFormMulModularForm) (hThE : ThE) (hIn4 : EigenformNormalization) (hDS : DeligneSerreLifting₂) : RaiseC :=
  HilbertWeightRaising.raiseC hSer hHk hLev hFin hMul hThE hIn4 hDS

theorem raise (hRC : RaiseC) (h1 : WeightOneHolomorphy) (h2 : FiniteVectorHeckeData) (h3 : CoefficientsOfHolomorphicFunction) (hOut : Out) (hInf : HolomorphicInfinitesimalCharacter) (hHk : HkE) (hSer : FourierSeriesBasicProperties) : Raise := by
  intro F _ _ _ π m p k _ _ red hU hinf hodd hm hsat hp
  obtain ⟨φ, hφ, hφ0, hHol⟩ := h1 F π hU hinf hodd
  obtain ⟨hCb, S, K, ω, hLev, hUω, hKφ, hZφ, hS⟩ := h2 F π hU φ hφ hφ0
  obtain ⟨a, ha0, haM, haC, hacl⟩ := h3 F 1 φ K one_pos hCb hHol hLev.1 hKφ
  have hCu : IsHilbertCuspForm 1 K ω a := HilbertWeightRaising.isHilbertCuspForm_one_of_series_eq hSer φ K ω a haM haC hacl hKφ hZφ
  have hbad := Filter.eventually_cofinite.1 hsat
  have hn : ∀ {v}, v ∉ S ∪ hbad.toFinset → v ∉ S ∧ ∀ z ∈ RamanujanSelberg.satR π v, z ^ m = 1 := fun {v} hv => by
    simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hv
    exact hv
  have hLev1 : Lev (S ∪ hbad.toFinset) K := ⟨hLev.1, fun v hv => hLev.2 v (hn hv).1⟩
  have hEg : IsHeckeEigenform₂ F 1 (S ∪ hbad.toFinset) a (fun v => (RamanujanSelberg.satR π v).sum) := fun v hv ϖ hϖ =>
    HilbertWeightRaising.heckeOperator_eq_smul_of_eigen hSer φ a haM hacl v ϖ _ ((hS v (hn hv).1).2.2 ϖ hϖ).2
  obtain ⟨R, hRf, hR⟩ := HilbertWeightRaising.zeta_ring m hm
  obtain ⟨S', K', a', l, hS', hL', hC', ha', hE', hred⟩ := hRC F (S ∪ hbad.toFinset) K ω a _ R p k red hp hRf hLev1 hUω hCu ha0 hEg
    (fun v hv => ⟨multiset_sum_mem _ fun z hz => hR z ((hn hv).2 z hz), fun ϖ hϖ => by
      rw [((hS v (hn hv).1).2.2 ϖ hϖ).1]
      exact multiset_prod_mem _ fun z hz => hR z ((hn hv).2 z hz)⟩)
  obtain ⟨φ', hCb', hHol', hcl', hrel⟩ := hOut F _ K' ω a' hL'.1 hUω hC' ha'
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison F 2
  have hB := RamanujanSelberg.isoB F 2 e hE
  have hfc : RamanujanSelberg.IsCuspForm (fun g => φ' (e g)) := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom F 2 e φ' hE hCb'
  refine ⟨⟨2, two_pos, _, hfc⟩, rfl, fun τ => (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e φ' τ _ hE).2 (hInf F _ φ' hCb' hHol' τ), ?_⟩
  have hfin : ∀ᶠ v in cofinite, v ∉ S' ∪ S := by
    rw [Filter.eventually_cofinite]
    refine (S' ∪ S).finite_toSet.subset fun v hv => ?_
    exact Finset.mem_coe.2 (not_not.1 hv)
  filter_upwards [hfin] with v hv
  have hv1 : v ∉ S' := fun h => hv (Finset.mem_union_left _ h)
  have hv2 : v ∉ S := fun h => hv (Finset.mem_union_right _ h)
  have hs0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := fun h => HilbertWeightRaising.q_ne v (by rw [← HilbertWeightRaising.sq_mul, h, zero_mul])
  obtain ⟨α, β, hs, hP⟩ := HilbertWeightRaising.roots ((l v : ℂ) / ((√(q v) : ℝ) : ℂ) ^ (4 * (p - 1))) (RamanujanSelberg.satR π v).prod
  have hl : (l v : ℂ) = ((√(q v) : ℝ) : ℂ) ^ (4 * (p - 1)) * (α + β) := by
    rw [hs]; field_simp
  refine ⟨α, β, l v, ?_, hP, hl, hred v hv1⟩
  exact HilbertWeightRaising.sat_of hrel hHk rfl hC' v (fun u hu => (hL'.2 v hv1).1 u hu) e (hB.2.1 v) _ _ α β (hE' v hv1)
    (fun ϖ hϖ => ((hS v hv2).2.2 ϖ hϖ).1) hP hl
end SolubleTowers.H
end
end
