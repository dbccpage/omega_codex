import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DiscreteSeriesParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.GeometricLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.InducedRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IrreducibleSubquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CasselmanCriteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.DegreeAndFrobenius
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

namespace SteinbergParameter
open GaussianFoundations.Lie QuaternionForms.Spin in
theorem trivial_of_ker (r : S3 →* Matrix (Fin 2) (Fin 2) ℂ) {c : S3} (h : c ≠ 1) (hc : r c = 1) (x) : r x = 1 := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ pin := not_forall.1 fun a => pin_ne_top ((Subgroup.eq_top_iff' _).2 a)
  have top {M : Type} [Monoid M] (f : S3 →* M) (a : Commute (f g) (f S3.I)) (x) : f x = 1 := by
    have b : g * S3.I * g⁻¹ * S3.I⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, a.eq, ← map_mul, ← map_mul, ← map_mul]; simp
    have c : g * S3.I * g⁻¹ * S3.I⁻¹ ∉ Subgroup.center S3 := fun c => hg (mem_pin_iff_conj.2 (conj_mem_circle.2 (by simpa [mem_center, mul_inv_eq_iff_eq_mul (b := S3.I)] using c)))
    obtain e | e | e := normal f.ker
    exacts [(c (bot_le (a := Subgroup.center S3) (e ▸ b))).elim, (c (e ▸ b)).elim, (Subgroup.eq_top_iff' _).1 e x]
  obtain e | e | e := normal r.ker
  · exact (h (Subgroup.mem_bot.1 (e ▸ hc))).elim
  · have a : r S3.I * r S3.I = 1 := by
      rw [← map_mul, ← MonoidHom.mem_ker, e, mem_center]
      exact .inr (Subtype.ext (by ext <;> simp [S3.I]))
    have b : r S3.I * adjugate (r S3.I) = 1 := by rw [mul_adjugate, show (r S3.I).det = 1 from top (detMonoidHom.comp r) (Commute.all ..) _, one_smul]
    have d := left_inv_eq_right_inv a b
    rw [adjugate_fin_two] at d
    have : r S3.I = scalar _ (r S3.I 1 1) := by
      ext i j; fin_cases i <;> fin_cases j
      exacts [congrFun₂ d 0 0, self_eq_neg.1 (congrFun₂ d 0 1), self_eq_neg.1 (congrFun₂ d 1 0), rfl]
    exact top r (this ▸ (scalar_commute _ (Commute.all _) _).symm) x
  · exact (Subgroup.eq_top_iff' _).1 e x

variable {K : Type} [Field K] [NumberField K] {v : Pl K} (L : Place v)
variable (v) in
abbrev chi (s : ℂ) : Irr v 1 := (Irr.one v one_pos).twist (absHom s) (continuous_absHom s)
theorem order_chi {s c : ℂ} {k : ℕ} (h : (chi v s).Exponent L k c) : order v c = k * s.re := by
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.1
  · simp [(JacquetExponents.exponent_zero _).1 h, order_one]
  · rw [(JacquetExponents.exponent_iff (c := absPow s L.ϖ) _ le_rfl (half_of_le le_rfl) fun x => by simp [det_partialScalar, absHom]).1 h, order_absPow L.unif]; simp
theorem levi_chi (a b y) : levi (chi v (-(1 / 2))) (chi v (1 / 2)) a b y = y := by
  induction y with
  | add _ _ i j => rw [map_add, i, j]
  | tmul x y =>
    rw [levi_tmul, sqrtDelta_eq, twistRep_apply, twistRep_apply, TensorProduct.smul_tmul_smul, smul_smul, mul_mul_mul_comm]
    simp [absHom, neg_div, absPow_neg, absPow_ne_zero]
include L in
theorem exists_discrete [AdeleTopologyProperties K] : ∃ π : Irr v 2, π.Discrete ∧ ¬ π.Supercuspidal := by
  obtain ⟨⟨I, ℓ, hI⟩, H⟩ := s_induced L 2 1 1 rfl (chi v (-(1 / 2))) (chi v (1 / 2))
  replace H := H I ℓ hI
  obtain ⟨f, hf⟩ := H.frobenius (Irr.one v two_pos).toAdm (TensorProduct.lid ℂ ℂ).symm.toLinearMap fun g a b x _ => (levi_chi a b _).symm
  have ker (x) (a : x ∈ f.range.toSubmodule) (b : ℓ x = 0) : x = 0 := by
    obtain ⟨z, rfl⟩ := a
    rw [(TensorProduct.lid ℂ ℂ).symm.map_eq_zero_iff.1 ((hf z).symm.trans b), map_zero]
  have p := (I.proj f.range).isIntertwining _ _
  have key (k c) (a : (I.quot f.range).Exponent L k c) : order v c = if k = 1 then 1 / 2 else 0 := by
    obtain ⟨e, x, b, d⟩ : ∃ e x, I.Eigenvector L k c e x ∧ (k = 1 → ℓ x = 0) := by
      by_cases b : k = 1
      · obtain ⟨-, e, z, a⟩ := b ▸ a
        obtain ⟨y, i, rfl⟩ : z ∈ (I.fixed e).map (I.proj f.range).toLinearMap := I.map_fixed e _ p (I.proj_surjective _) ▸ a.fixed
        let x := y - f (TensorProduct.lid ℂ ℂ (ℓ y))
        have j : (I.proj f.range).toLinearMap y = (I.proj f.range).toLinearMap x := by
          rw [map_sub, eq_comm, sub_eq_self]; exact (I.proj_eq_zero _).2 ⟨_, rfl⟩
        have l : ℓ x = 0 := by rw [map_sub, hf]; simp
        have i' : Fixed I.ρ (e.grp 2) x := (I.fixed e).sub_mem i fun g _ => (f.isIntertwining _ _ g _).symm
        rw [j] at a
        refine ⟨e, x, b ▸ ⟨a.1, fun o => a.2.1 (by rw [o, map_zero]), sub_eq_zero.1 (ker _ ((I.proj_eq_zero _).1 ?_) ?_)⟩, fun _ => l⟩
        · exact (map_sub (I.proj f.range).toLinearMap ..).trans (by rw [I.map_T e L 1 _ p, a.2.2, map_smul, sub_self])
        · rw [map_sub, JacquetExponents.apply_T (JacquetInducedEmbedding.eigenmap_of_jacquet L H.value.1) i', map_smul, l, smul_zero, smul_zero, sub_zero]
      · exact (JacquetExponents.subquotient (I.subquotient_quot _) a).2.imp fun e => .imp fun x d => ⟨d, (b · |>.elim)⟩
    obtain ⟨i, j, c₁, c₂, rfl, rfl, s, t, u⟩ := s_geometric L 2 1 1 rfl I _ _ ℓ k c e x hI a.1 b
    rw [order_mul (left_ne_zero_of_mul b.1) (right_ne_zero_of_mul b.1), order_chi L s, order_chi L t]
    have := s.1; have := t.1
    interval_cases i <;> interval_cases j <;> simp_all
  obtain ⟨e⟩ := Level.nonempty v
  obtain ⟨x, a⟩ := (H.sections (fun z => if ‖z‖ ≤ ‖e.1‖ then 1 else 0) ((1 : ℂ) ⊗ₜ (1 : ℂ))
    (by simp only [← mem_closedBall_zero_iff]; exact (LocallyConstant.charFn ℂ (IsUltrametricDist.isClopen_closedBall (0 : Blk 2 1 → kv v) (norm_ne_zero_iff.2 e.2.1))).isLocallyConstant)
    (.intro (isCompact_closedBall 0 ‖e.1‖) fun z b => ite_eq_right (by simpa using b))).exists
  have b := H.eigen e _ x _ a (tmul_ne_zero one_ne_zero one_ne_zero) (fun a _ b _ => levi_chi a b _) ((JacquetExponents.exponent_top _).2 rfl)
  have c : I.proj f.range x ≠ 0 := fun c => b.2.1 (ker x ((I.proj_eq_zero _).1 c) (by
    simpa using a.1 1 (Nat.lt_one_iff.2 (cornerRank_eq_zero.2 fun i j s t => mem_parab.1 (parab 1).one_mem i j t s))))
  obtain ⟨π, S, hx, F, d⟩ := (s_simple v).quotient 2 (I.quot f.range) _ two_pos c
  have q := F.isIntertwining _ _
  have o (k c) (a : π.Exponent L k c) := key k c (JacquetExponents.subquotient ⟨S, F, π.surjective (f := F.toLinearMap) q fun z => d congr($z _)⟩ a)
  refine ⟨π, ((s_decay L).discrete 2 π).2 ⟨fun k c a => ?_, fun k c s t a => ?_⟩, fun h => ((s_decay L).supercuspidal 2 π).1 h 1 _ one_pos one_lt_two
    ⟨one_le_two, e, _, Adm.Eigenvector.map (π := (I.quot f.range).sub S) ⟨b.1, fun z => c (congrArg Subtype.val z), Subtype.ext ?_⟩ F.toLinearMap q d⟩⟩
  · rw [o k c a]; split_ifs <;> simp_all
  · rw [o k c a, ite_eq_left (by omega)]; positivity
  · exact (Adm.map_T ((I.quot f.range).sub S) (σ := I.quot f.range) e L 1 S.toSubmodule.subtype (fun _ _ => rfl) _).trans (b.map (I.proj f.range).toLinearMap p c).2.2
end SteinbergParameter

theorem s_steinberg [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) {par : Map v t} (hpar : ByLimits L R par) : St_steinberg par := by
  intro g a b
  obtain ⟨π, c, d⟩ := SteinbergParameter.exists_discrete L
  refine ⟨_, ⟨2, π, c.1, rfl⟩, fun e => d ((s_discrete H hpar 2 π c).2.2 fun x y f => ?_)⟩
  beta_reduce at e ⊢
  obtain ⟨r, -, u, i⟩ := hpar.isChar c.1
  have s (g : CompletionLanglandsSubgroup t) (a : g.1.1 = 1) : g = BoundedParameterInverseRoots.spin g.1.2 := Subtype.ext (Prod.ext a rfl)
  have j : r g = 1 := congrArg Subtype.val (Link.Artin.eq_one_of_trace ⟨r g, u g⟩ (by rw [i, e, hpar.map_one c.1]))
  have k := SteinbergParameter.trivial_of_ker (r.comp BoundedParameterInverseRoots.spin) (c := g.1.2) (fun z => b (by rw [s g a, z, map_one])) ((congrArg r (s g a)).symm.trans j) (x⁻¹ * y).1.2
  rw [← i, ← i, ← mul_inv_cancel_left x y, map_mul, s (x⁻¹ * y) (inv_mul_eq_one.2 f), show r (BoundedParameterInverseRoots.spin _) = 1 from k, mul_one]

end GeneralLinearForms.LocalBijection
