import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.DeligneLanglandsConstants.Homomorphism
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.SupportsOfSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.RationalField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace LocalConstantsConclusion
open LocalConstantHomomorphism ArtinMapAndLocalConstantLaws
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] {p : Nat.Primes} {t : K →+* PadicAlgCl p} {t' : E →+* PadicAlgCl p} {v : Pl K}

def Fits (e : AddChar (Weil t → ℂ) Circle) : Prop := e 1 = 1 ∧ ∀ P : Piece t, IsTate P.ξ (e P.char)
variable {e e' : AddChar (Weil t → ℂ) Circle} {d : ℕ} {σ : Weil t → ℂ}

theorem Fits.unique [Footing] (h : Fits e) (h' : Fits e') (c : Automorphic.IsChar d σ) : e σ = e' σ :=
  generated (S := e.toAddMonoidHom.eqLocus e'.toAddMonoidHom) (h.1.trans h'.1.symm) (fun P => (tate _ _ P.ξ).1.unique (h.2 P) (h'.2 P)) c

theorem exists_residueCpow_eq_zpow [Footing] (hv : PlaceOf t v) (P : Piece t) : ∃ f : ℤ, ∀ s, qs P.u s = qs v s ^ f := by
  obtain ⟨R, L⟩ := s_laws
  obtain ⟨g, m, a⟩ := ((LocalArtinMap₄.lawsAt L P.t').deg _ P.artin.1).2
  obtain ⟨f, b⟩ := Int.natCast_dvd_natCast.1 (a ▸ ((LocalArtinMap₄.lawsAt L t).deg _ hv).1 g (weil_le P m))
  have : q P.u = q v ^ f := by
    rw [q, q, show Ideal.absNorm _ = _ from Twisted.DecompositionGroups₂.norm_eq hv, show Ideal.absNorm _ = _ from Twisted.DecompositionGroups₂.norm_eq P.artin.1, b, pow_mul, Nat.cast_pow _ f]
  exact ⟨f, fun s => by rw [qs, qs, this, zpow_natCast, ← cpow_nat_mul, q]; exact_mod_cast (natCast_cpow_natCast_mul ..).symm⟩

theorem Fits.monomial [Footing] (h : Fits e) (hv : PlaceOf t v) (c : Automorphic.IsChar d σ) : ∃ k : ℤ, ∀ y : ℝ, (e (σ * normPow t y) : ℂ) = qs v (y * I) ^ k * e σ := by
  have q0 (y : ℝ) : qs v (y * I) ≠ 0 := norm_ne_zero_iff.1 ((norm_residueCpow_imaginary y).trans_ne one_ne_zero)
  let S : AddSubgroup (Weil t → ℂ) :=
    { carrier := {σ | ∃ k : ℤ, ∀ y : ℝ, (e (σ * normPow t y) : ℂ) = qs v (y * I) ^ k * e σ}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨j, a⟩ ⟨k, b⟩ => ⟨j + k, fun y => by simp only [add_mul, e.map_add_eq_mul, Circle.coe_mul, a, b, zpow_add₀ (q0 y)]; ring⟩
      neg_mem' := fun ⟨j, a⟩ => ⟨-j, fun y => by simp only [neg_mul, e.map_neg_eq_inv, Circle.coe_inv, a, _root_.zpow_neg, mul_inv]⟩ }
  have m (P : Piece t) : full P ∈ S := by
    obtain ⟨k, a⟩ := tate_twist P (h.2 P)
    obtain ⟨f, b⟩ := exists_residueCpow_eq_zpow hv P
    refine ⟨f * k, fun y => ?_⟩
    have := a y _ (h.2 _)
    simp only [char_twist, char_eq P, e.map_sub_eq_div, Circle.coe_div, ← mul_div_assoc, div_left_inj' (Circle.coe_ne_zero _)] at this
    rw [this, b, _root_.zpow_mul]
  exact generated (S := S) (have ⟨P, a, _⟩ := exists_trivial t; a ▸ m P) (fun P => char_eq P ▸ S.sub_mem (m P) (m (withChar P 1))) c

theorem isChar {a : Weil t →ₜ* (kv v)ˣ} (ξ : (kv v)ˣ →ₜ* Circle) : Automorphic.IsChar 1 fun w => (ξ (a w) : ℂ) :=
  Automorphic.isChar_one_iff.2 ⟨continuous_subtype_val.comp (ξ.comp a).continuous, by simp, by simp⟩

theorem fits [Footing] {ε : Constants} (h : IsDeligneLanglands ε) (t : K →+* PadicAlgCl p) : Fits (ε t) := by
  have one {E : Type} [Field E] [NumberField E] (t : E →+* PadicAlgCl p) : ε t 1 = 1 :=
    have ⟨v, hv⟩ := PlaceOfEmbedding₆.place t
    have ⟨a, ha, _⟩ := (classField E p t v hv).1
    ((tate E v 1).2 _ ((h.tate E p t v a 1 _ ha).2 rfl)).1 rfl
  refine ⟨one t, fun P => (h.tate _ p _ _ _ _ _ P.artin).2 ((h.ind K _ p t P.t' 1 _ 1 (weil_le P) (isChar P.ξ) Automorphic.isChar_one).trans ?_)⟩
  rw [AddChar.map_sub_eq_div, one, div_one]

theorem tower {F : Type} [Field F] [NumberField F] {t₀ : F →+* PadicAlgCl p} (le : Weil t' ≤ Weil t) (le' : Weil t ≤ Weil t₀) {φ : Weil t' → ℂ} (c : IsClass φ) :
    induce t t₀ (induce t' t φ) = induce t' t₀ φ := by
  obtain ⟨_, a⟩ := rules t t₀
  obtain ⟨_, b⟩ := rules t' t
  obtain ⟨_, -⟩ := rules t' t₀
  exact (congrArg Automorphic.ind (b.inflate _ (Subgroup.subgroupOfEquivOfLe le').toMonoidHom (fun w => φ ⟨w.1.1, w.2⟩) (MulEquiv.surjective _)
    fun g h => c ⟨g.1.1, g.2⟩ ⟨h.1.1, h.2⟩).symm).trans (a.tower ((Weil t').subgroupOf _) (fun w => φ ⟨w.1.1, w.2⟩) (fun _ m => le m) fun g h => c ⟨g.1.1, g.2⟩ ⟨h.1.1, h.2⟩)

theorem weil_rat : Weil t ≤ Weil (Rat.castHom (PadicAlgCl p)) := (WeilGroupSubfields.weil_le t (algebraMap ℚ K)).trans (congrArg Weil (Subsingleton.elim _ _)).le

theorem exists_constants [Footing] (e : ∀ p : Nat.Primes, AddChar (Weil (Rat.castHom (PadicAlgCl p)) → ℂ) Circle) (h : ∀ p, Fits (e p)) : ∃ ε : Constants, IsDeligneLanglands ε := by
  refine ⟨fun {_ _ _ p} t => (e p).compAddMonoidHom ((induceHom t _).comp (.mk' (fun σ w => σ w - σ 1) fun _ _ => funext fun _ => add_sub_add_comm ..)),
    fun K _ _ p t v a ξ z ha => ?_, fun K E _ _ _ _ p t t' d σ σ' le c c' => ?_⟩
  · have := (h p).2 { E := K, t' := t, lies := Subsingleton.elim _ _, u := v, a := a, artin := ha, ξ := ξ }
    change IsTate ξ z ↔ z = e p (induce t _ fun w => (ξ (a w) : ℂ) - ξ (a 1))
    rw [map_one, map_one]
    exact ⟨fun g => (tate _ _ ξ).1.unique g this, fun g => g ▸ this⟩
  · have z : (σ - σ') 1 = 0 := sub_eq_zero.2 (c.map_one.trans c'.map_one.symm)
    have z' : induce t' t (σ - σ') 1 = 0 := finsum_eq_zero_of_forall_eq_zero fun x => by
      simp only [mul_one, inv_mul_cancel, one_mem, dite_true]; exact z
    change e p (induce t _ fun w => _ - induce t' t (σ - σ') 1) = e p (induce t' _ fun w => _ - (σ - σ') 1)
    simp only [z, z', sub_zero]
    exact congrArg _ (tower le weil_rat fun g h => congrArg₂ (· - ·) (c.map_conj g h) (c'.map_conj g h))

variable [AdeleTopologyProperties K]
theorem epsilon_mem (L : EpsilonFactors₂.LocalDataRules K) (Y : RealIsobaricSum K) {D} (hD : IsDif D) : Pairs.epsilon Y D v ∈ GodementJacquetLocalFactors.laurent v := by
  obtain ⟨d, hd, -⟩ := L.dif
  have q0 := one_pos.trans (EpsilonFactors₂.Loc.q1 v)
  convert (GodementJacquetLocalFactors.laurent v).smul_mem (EpsilonFactors₂.root Y v * exp ((EpsilonFactors₂.cond Y v + Y.rank * d v) * Real.log (q v) / 2)) (Submodule.subset_span ⟨EpsilonFactors₂.cond Y v + Y.rank * d v, rfl⟩)
  funext s
  simp only [Pairs.epsilon, hd D hD, NormTwistShift.cpow_eq q0 (pow_pos q0 _), Pi.smul_apply, smul_eq_mul, qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 q0.ne'), ← ofReal_log q0.le,
    ← exp_int_mul, mul_assoc, ← exp_add, Real.log_pow]
  congr 2; push_cast; ring

variable {ε : Constants} {R R' : Family} (k : GoodField K) (L : Laws R) (i : Inputs K R) (h : IsDeligneLanglands ε) (r : GoodFieldModel.IsRecAt K R')
include k L i h r
theorem sums [Footing] : GodementJacquetIsobaricEpsilonFactors K R' ε := by
  intro Y γ D p t v y hY hD hv
  obtain ⟨e, e1, e2, e3⟩ := s_hom K k R p t v L hv (s_support K k R L i).2
  obtain ⟨a, ha, -⟩ := (classField K p t v hv).1
  have u := ((L.2.choose_spec K).1 k).1.parameters
  have c : Automorphic.IsChar _ (onWeil t (R t γ) * normPow t y) := ((u.1.char p t Y γ hY).comp (.mk' (fun w : Weil t => ⟨(w.1, 1), w.2⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm))
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)).mul ((isChar _).of_eq rfl (absPow_artin ha y))
  rw [factor, show onWeil t (R' t γ) = onWeil t (R t γ) from funext fun w => u.2.1 R R' u.1 r p t γ ((api K).sat _ _ hY).1 _ w.2, (fits h t).unique ⟨e1, e3⟩ c,
    shift k L hv e2 hY hD, div_mul_cancel₀ _ (norm_ne_zero_iff.1 ((norm_monodromy ..).trans_ne one_ne_zero))]

theorem ofPairs [Footing] : OfPairs K R' ε := by
  intro f f' le p t v μ ψ ϖ V V' _ _ _ _ π π' j j' hv s u c c' F
  have hf := (GodementJacquetLocalFactors.s_model K _ _ _ _ _ c).1
  have hf' := (GodementJacquetLocalFactors.s_model K _ _ _ _ _ c').1
  obtain ⟨⟨Y, hY⟩, H⟩ := i.pairs.1 f f' le hf hf'
  obtain ⟨_, ⟨_, D, _, _, hD, -⟩, -⟩ := (tate K v 1).1
  obtain ⟨x, a, b⟩ := H Y D v μ ψ ϖ V V' π π' j j' hY hD s u c c'
  have m : ∀ g ∈ CompletionLanglandsSubgroup t, R' t (Pairs.product f f') g = F g := (r.mul _ _ (weaklyAutomorphic_satake_of_eigen hf) (weaklyAutomorphic_satake_of_eigen hf')).2 p t
  have l := r.factor p t v _ ((api K).sat _ _ hY).1 hv
  refine ⟨x, _, _, epsilon_mem (all k L).2.1 Y hD, a, ⟨l.1, fun g hg n hn => .trans ?_ (l.2 g hg n hn)⟩, fun y => (sums k L i h r Y _ D p t v y hY hD hv).trans ?_, b⟩
  · exact MeasureTheory.setAverage_congr_fun ((Uniq.isOpen_embeddingStabilizer t).preimage (by fun_prop)).measurableSet (.of_forall fun τ hτ => (m _ (mul_mem hg hτ)).symm)
  · rw [factor, factor, show onWeil t F = _ from funext fun w => (m _ w.2).symm]; rfl

end LocalConstantsConclusion
open LocalConstantsConclusion

theorem s_end [Footing] : St_end := by
  intro R L i
  have := Main.Top.s_Ra_adelesLocallyCompact ℚ
  have (p : Nat.Primes) : ∃ e : AddChar (Weil (Rat.castHom (PadicAlgCl p)) → ℂ) Circle, Fits e :=
    have ⟨v, hv⟩ := PlaceOfEmbedding₆.place (Rat.castHom (PadicAlgCl p))
    (s_hom ℚ GoodFieldModel.goodField_rat R p _ v L hv (s_support ℚ GoodFieldModel.goodField_rat R L (i ℚ GoodFieldModel.goodField_rat)).2).imp fun _ h => ⟨h.1, h.2.2⟩
  choose e he using this
  obtain ⟨ε, h⟩ := exists_constants e he
  exact ⟨ε, h, fun K _ _ _ => ⟨fun p t v d σ hv c => ⟨fun ε' h' => (fits h' t).unique (fits h t) c, (fits h t).monomial hv c⟩,
    fun R' k r => ⟨sums k L (i K k) h r, ofPairs k L (i K k) h r⟩⟩⟩

end GeneralLinearForms.Deligne
