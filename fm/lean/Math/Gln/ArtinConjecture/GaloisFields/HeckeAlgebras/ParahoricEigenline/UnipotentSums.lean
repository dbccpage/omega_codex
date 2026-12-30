import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.DiagonalElements
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev Sub (i : ℕ) (l : GL (Fin n) x.K) : Subgroup ↥(NO (x := x) (n := n) i) :=
  ((NO (x := x) (n := n) i).map (MulAut.conj l).toMonoidHom).subgroupOf (NO i)

theorem mem_Sub {i : ℕ} {l : GL (Fin n) x.K} {h : ↥(NO (x := x) (n := n) i)} :
    h ∈ Sub i l ↔ l⁻¹ * h.1 * l ∈ NO i := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨m, hm, e⟩
    rw [← e]; simpa [mul_assoc] using hm
  · exact fun hm => ⟨_, hm, by simp [mul_assoc]⟩

theorem lt_one_le_exp {a : WithZero (Multiplicative ℤ)} (h : a < 1) : a ≤ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [← WithZero.exp_log ha] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    exact WithZero.exp_le_exp.2 (by omega)

theorem v_le_unif {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {a : x.K} :
    Valued.v ((ϖ : x.K)⁻¹ * a) ≤ 1 ↔ Valued.v a < 1 := by
  rw [map_mul, map_inv₀, show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu,
    inv_mul_le_one₀ (WithZero.exp_pos)]
  refine ⟨fun h => lt_of_le_of_lt h ?_, lt_one_le_exp⟩
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)

abbrev ScaledBlockPositions (i : ℕ) (p : Fin n → Prop) : Type := {q : RamanujanSelberg.Blk n i // p q.1.1 ∧ ¬ p q.1.2}

theorem unipotentIndex_uniformizerDiagonal {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) :
    idx i (dg ϖ p) = x.q ^ Nat.card (ScaledBlockPositions i p) := by
  let κ := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)
  have hint : ∀ (h : ↥(NO (x := x) (n := n) i)) (q : RamanujanSelberg.Blk n i), Valued.v (h.1.val q.1.1 q.1.2) ≤ 1 := fun h q => by
    obtain ⟨u, hu', e⟩ := mem_integralUnipotent_iff_exists.1 h.2
    rw [e, uni_apply]; exact hu' q
  let f : ↥(NO (x := x) (n := n) i) → (ScaledBlockPositions i p → κ) := fun h q => IsLocalRing.residue _ ⟨_, hint h q.1⟩
  have hrel : ∀ a b : ↥(NO (x := x) (n := n) i), a⁻¹ * b ∈ Sub i (dg ϖ p) ↔ f a = f b := fun a b => by
    obtain ⟨u, hu', ea⟩ := mem_integralUnipotent_iff_exists.1 a.2
    obtain ⟨w, hw', eb⟩ := mem_integralUnipotent_iff_exists.1 b.2
    rw [mem_Sub, Subgroup.coe_mul, Subgroup.coe_inv, ea, eb, ← uni_neg, ← uni_add,
      show (dg ϖ p)⁻¹ * RamanujanSelberg.uni (-u + w) * dg ϖ p = (dg ϖ p)⁻¹ * RamanujanSelberg.uni (-u + w) * (dg ϖ p)⁻¹⁻¹ by rw [inv_inv],
      conj_uni ((TwoBlockLeviSubgroup i).inv_mem (isLev_dg i ϖ p))]
    have hc : ∀ q : RamanujanSelberg.Blk n i, cj (dg ϖ p)⁻¹ (-u + w) q = (dv ϖ p q.1.1)⁻¹ * (w q - u q) * dv ϖ p q.1.2 := fun q => by
      have := uni_apply (-u + w) q
      rw [cj, inv_inv, inv_dg_mul_mul_dg_apply]
      simp only [RamanujanSelberg.blk, Matrix.of_apply, q.2.1, q.2.2, true_and, dite_true, Pi.add_apply, Pi.neg_apply]
      ring
    constructor
    · intro h
      funext q
      obtain ⟨z, hz, ez⟩ := mem_integralUnipotent_iff_exists.1 h
      have h1 := hz q.1
      rw [← uni_apply z q.1, ← ez, uni_apply, hc, dv, dv, if_pos q.2.1, if_neg q.2.2, mul_one, v_le_unif hu] at h1
      refine (sub_eq_zero.1 ?_).symm
      rw [← map_sub, AutomorphyLiftingStatement.nonunit_iff]
      show Valued.v (b.1.val _ _ - a.1.val _ _) < 1
      rwa [eb, ea, uni_apply, uni_apply]
    · intro h
      refine mem_integralUnipotent_iff_exists.2 ⟨_, fun q => ?_, rfl⟩
      rw [hc]
      have h0 : Valued.v (w q - u q) ≤ 1 := Valuation.map_sub_le (Valued.v) (hw' q) (hu' q)
      by_cases hq : p q.1.1 ∧ ¬ p q.1.2
      · rw [dv, dv, if_pos hq.1, if_neg hq.2, mul_one, v_le_unif hu]
        have := sub_eq_zero.2 (congrFun h ⟨q, hq⟩).symm
        rw [← map_sub, AutomorphyLiftingStatement.nonunit_iff] at this
        change Valued.v (b.1.val _ _ - a.1.val _ _) < 1 at this
        rwa [eb, ea, uni_apply, uni_apply] at this
      · have hiff : p q.1.1 ↔ p q.1.2 := ⟨fun h1 => by tauto, hp _ _ q.2.1 q.2.2⟩
        rw [show dv ϖ p q.1.2 = dv ϖ p q.1.1 by simp only [dv, hiff], mul_right_comm,
          inv_mul_cancel₀ (uniformizerDiagonalEntry_ne_zero ϖ p _), one_mul]
        exact h0
  let g : (↥(NO (x := x) (n := n) i) ⧸ Sub i (dg ϖ p)) → (ScaledBlockPositions i p → κ) :=
    Quotient.lift f fun a b hab => (hrel a b).1 (QuotientGroup.leftRel_apply.1 hab)
  have hg : Function.Bijective g := by
    refine ⟨fun a b => ?_, fun φ => ?_⟩
    · induction a using QuotientGroup.induction_on with | _ a => ?_
      induction b using QuotientGroup.induction_on with | _ b => ?_
      exact fun e => QuotientGroup.eq.2 ((hrel a b).2 e)
    · choose r hr using fun q => IsLocalRing.residue_surjective (R := x.v.adicCompletionIntegers x.F) (φ q)
      let u : RamanujanSelberg.Blk n i → x.K := fun q => if hq : p q.1.1 ∧ ¬ p q.1.2 then (r ⟨q, hq⟩).1 else 0
      refine ⟨QuotientGroup.mk ⟨RamanujanSelberg.uni u, mem_integralUnipotent_iff_exists.2 ⟨u, fun q => ?_, rfl⟩⟩, funext fun q => ?_⟩
      · simp only [u]; split_ifs with hq
        · exact (r ⟨q, hq⟩).2
        · simp
      · show IsLocalRing.residue _ _ = φ q
        rw [← hr q]; congr 1
        refine Subtype.ext ?_
        show (RamanujanSelberg.uni u).val _ _ = _
        rw [uni_apply]; simp only [u, dif_pos q.2]
  show Subgroup.index (Sub i (dg ϖ p)) = _
  rw [Subgroup.index, Nat.card_eq_of_bijective g hg, Nat.card_fun, AutomorphyLiftingStatement.card_res]
  rfl

theorem unipotentIndex_uniformizerDiagonal_ne_zero {i : ℕ} {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) {p : Fin n → Prop} (hp : IsBlockPositivePredicate i p) :
    idx i (dg ϖ p) ≠ 0 := by
  rw [unipotentIndex_uniformizerDiagonal hu hp]
  exact pow_ne_zero _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨_, mem_nonZeroDivisors_of_ne_zero x.v.ne_bot⟩)

theorem unipotentIndex_integralLevi_mul {i : ℕ} {l k k' : GL (Fin n) x.K} (hk : k ∈ IntegralLeviSubgroup i) (hk' : k' ∈ IntegralLeviSubgroup i) :
    idx i (k * l * k') = idx i l := by
  let c : ↥(NO (x := x) (n := n) i) →* ↥(NO (x := x) (n := n) i) :=
    { toFun := fun h => ⟨k⁻¹ * h.1 * k⁻¹⁻¹, integralUnipotent_conj_mem (inv_mem hk) h.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hc : Function.Surjective c := fun h =>
    ⟨⟨k * h.1 * k⁻¹, integralUnipotent_conj_mem hk h.2⟩, Subtype.ext (by simp [c, mul_assoc])⟩
  have : Sub i (k * l * k') = (Sub i l).comap c := by
    ext h
    rw [Subgroup.mem_comap, mem_Sub, mem_Sub]
    show _ ↔ l⁻¹ * (k⁻¹ * h.1 * k⁻¹⁻¹) * l ∈ NO i
    constructor <;> intro H
    · have := integralUnipotent_conj_mem hk' H
      simpa [mul_assoc] using this
    · have := integralUnipotent_conj_mem (inv_mem hk') H
      simpa [mul_assoc] using this
  show (Sub i (k * l * k')).index = (Sub i l).index
  rw [this, Subgroup.index_comap_of_surjective _ hc]

theorem fin_of_idx {i : ℕ} {l : GL (Fin n) x.K} (h : idx i l ≠ 0) :
    Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i l) := Nat.finite_of_card_ne_zero h

def IsFixedByIntegralUnipotent (σ : LocalCorrespondence.Irr x n) (i : ℕ) (v : σ.V) : Prop := ∀ h ∈ NO i, σ.π h v = v

theorem quotientFunction_mk {σ : LocalCorrespondence.Irr x n} {i : ℕ} {v : σ.V} (hv : IsFixedByIntegralUnipotent σ i v) {l : GL (Fin n) x.K}
    (h : ↥(NO (x := x) (n := n) i)) :
    σ.π ((Quotient.out (QuotientGroup.mk (s := Sub i l) h)).1 * l) v = σ.π (h.1 * l) v := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (Sub i l) h
  rw [hm, Subgroup.coe_mul, show h.1 * m.1.1 * l = (h.1 * l) * (l⁻¹ * m.1.1 * l) by group, map_mul,
    Module.End.mul_apply, hv _ (mem_Sub.1 m.2)]

def starL (σ : LocalCorrespondence.Irr x n) (i : ℕ) (l : GL (Fin n) x.K) : σ.V →ₗ[ℂ] σ.V :=
  if h : Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i l) then
    have := Fintype.ofFinite (↥(NO (x := x) (n := n) i) ⧸ Sub i l)
    ∑ q : ↥(NO (x := x) (n := n) i) ⧸ Sub i l, σ.π ((Quotient.out q).1 * l)
  else 0

theorem starL_eq {σ : LocalCorrespondence.Irr x n} {i : ℕ} {l : GL (Fin n) x.K}
    (h : Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i l)) (v : σ.V) : starL σ i l v = star σ i l v := by
  rw [starL, dif_pos h, LinearMap.sum_apply]; unfold ArtinGalois.ParahoricJacquetModule.star
  exact (@finsum_eq_sum_of_fintype _ _ _ (Fintype.ofFinite _) _).symm

theorem star_comp {σ : LocalCorrespondence.Irr x n} {i : ℕ} {v : σ.V} (hv : IsFixedByIntegralUnipotent σ i v) {a b : GL (Fin n) x.K}
    (ha : ∀ u ∈ NO i, a * u * a⁻¹ ∈ NO i) (hb : ∀ u ∈ NO i, b * u * b⁻¹ ∈ NO i)
    [Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i a)] [Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i b)] :
    starL σ i a (starL σ i b v) = star σ i (a * b) v := by
  let conjA : ↥(NO (x := x) (n := n) i) → ↥(NO (x := x) (n := n) i) := fun h => ⟨a * h.1 * a⁻¹, ha _ h.2⟩
  let Φ : (↥(NO (x := x) (n := n) i) ⧸ Sub i a) × (↥(NO (x := x) (n := n) i) ⧸ Sub i b) →
      ↥(NO (x := x) (n := n) i) ⧸ Sub i (a * b) := fun q => QuotientGroup.mk (q.1.out * conjA q.2.out)
  have hΦ : Function.Bijective Φ := by
    refine ⟨?_, fun q => ?_⟩
    · rintro ⟨q1, q2⟩ ⟨r1, r2⟩ e
      have e' := mem_Sub.1 (QuotientGroup.eq.1 e)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjA] at e'
      have h1 : q1 = r1 := by
        rw [← Quotient.out_eq q1, ← Quotient.out_eq r1]
        refine QuotientGroup.eq.2 (mem_Sub.2 ?_)
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        have := mul_mem (mul_mem q2.out.2 (hb _ e')) (inv_mem r2.out.2)
        simpa [mul_assoc] using this
      subst h1
      refine Prod.ext rfl ?_
      rw [← Quotient.out_eq q2, ← Quotient.out_eq r2]
      refine QuotientGroup.eq.2 (mem_Sub.2 ?_)
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      simpa [mul_assoc] using e'
    · induction q using QuotientGroup.induction_on with | _ h => ?_
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (Sub i a) h
      have hw : a⁻¹ * (m.1.1⁻¹) * a ∈ NO i := by simpa [mul_assoc] using inv_mem (mem_Sub.1 m.2)
      let w : ↥(NO (x := x) (n := n) i) := ⟨_, hw⟩
      obtain ⟨m', hm'⟩ := QuotientGroup.mk_out_eq_mul (Sub i b) w
      refine ⟨⟨QuotientGroup.mk h, QuotientGroup.mk w⟩, QuotientGroup.eq.2 (mem_Sub.2 ?_)⟩
      have := inv_mem (mem_Sub.1 m'.2)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, conjA, hm, hm', w]
      simpa [mul_assoc] using this
  have := Fintype.ofFinite (↥(NO (x := x) (n := n) i) ⧸ Sub i a)
  have := Fintype.ofFinite (↥(NO (x := x) (n := n) i) ⧸ Sub i b)
  rw [starL_eq ‹Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i a)›, starL_eq ‹Finite (↥(NO (x := x) (n := n) i) ⧸ Sub i b)›,
    ]
  unfold ArtinGalois.ParahoricJacquetModule.star
  rw [← finsum_eq_of_bijective Φ hΦ (fun q => rfl), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [quotientFunction_mk hv, ← Module.End.mul_apply, ← map_mul, Subgroup.coe_mul]
  simp [conjA, mul_assoc]

theorem star_mul_right {σ : LocalCorrespondence.Irr x n} {i : ℕ} {v : σ.V} (hv : IsFixedByIntegralUnipotent σ i v) {l k : GL (Fin n) x.K}
    (hk : k ∈ IntegralLeviSubgroup i) : star σ i (l * k) v = star σ i l (σ.π k v) := by
  have hS : Sub i (l * k) = Sub i l := by
    ext h
    rw [mem_Sub, mem_Sub]
    constructor <;> intro H
    · simpa [mul_assoc] using integralUnipotent_conj_mem hk H
    · simpa [mul_assoc] using integralUnipotent_conj_mem (inv_mem hk) H
  refine finsum_eq_of_bijective (Subgroup.quotientEquivOfEq hS) (Equiv.bijective _) fun q => ?_
  induction q using QuotientGroup.induction_on with | _ h => ?_
  have hv' : IsFixedByIntegralUnipotent σ i (σ.π k v) := fun u hu => by
    rw [← Module.End.mul_apply, ← map_mul, show u * k = k * (k⁻¹ * u * k⁻¹⁻¹) by group, map_mul,
      Module.End.mul_apply, hv _ (integralUnipotent_conj_mem (inv_mem hk) hu)]
  rw [quotientFunction_mk hv, Subgroup.quotientEquivOfEq_mk, quotientFunction_mk hv', ← Module.End.mul_apply, ← map_mul, mul_assoc]
