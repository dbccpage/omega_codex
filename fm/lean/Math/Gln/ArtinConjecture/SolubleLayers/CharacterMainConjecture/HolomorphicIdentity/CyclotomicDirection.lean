import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IwasawaFunctions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.DeepLocalComponents
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {ψ : Z.Twist K}

variable (p) in
def continuousCyclotomicCharacter : 𝔾 p →ₜ* (Qp p)ˣ := .comp ⟨Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom,
  Continuous.units_map _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)⟩ (eps p)

theorem exists_eps_eq_one_not_isOfFinOrder_of_wt_ne (pt : IsPt T ψ) {a b} (ne : B.wt ψ a ≠ B.wt ψ b) : ∃ g : K.toSubgroup, eps p g = 1 ∧ ¬ IsOfFinOrder (ψ g) := by
  by_contra! h
  have pr : ∀ x y : K.toSubgroup, P.padicLogarithm (continuousCyclotomicCharacter p x).1 * P.padicLogarithm (ψ y).1 = P.padicLogarithm (ψ x).1 * P.padicLogarithm (continuousCyclotomicCharacter p y).1 :=
    Crit.DeepGammaFactors.log_prop ψ ((continuousCyclotomicCharacter p).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩) (fun g => by
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (y := 1) ((pt.pro g).ne.trans_eq norm_one.symm)
        rwa [sub_add_cancel, norm_one, max_eq_right (pt.pro g).le] at this)
      (fun g => ⟨(eps p g).1, PadicInt.norm_units _, rfl⟩) fun g z => h _ (Units.ext (Subtype.ext
        ((algebraMap ℚ_[p] (Qp p)).injective ((congrArg Units.val z).trans (map_one _).symm))))
  have key (g : GQ) {u v : Qp p} (H : ∀ y : K.toSubgroup, u * P.padicLogarithm (ψ y).1 = v * P.padicLogarithm (continuousCyclotomicCharacter p y).1) : u * B.wt ψ g = v := by
    have o := B.isOpen_locSub g K
    rw [B.wt_def, ← mul_one v]
    refine ((((B.isChar_locChar ψ g).hasWt o 1).const_mul u).congr ?_).unique (P.HasWt.eps.const_mul v)
    filter_upwards [o.mem_nhds (one_mem _)] with r hr
    rw [P.logOf, P.logOf, show B.locChar ψ g r = ψ ⟨B.dec g r, hr⟩ from dif_pos hr, H, epsL, ← B.eps_dec g]; rfl
  exact ne ((one_mul _).symm.trans (key a fun x => by rw [← key b (pr x)]; ring))

theorem exists_deriv (hT : IsLevel K T) (pt : IsPt T ψ) : ∃ d : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+ Qp p,
    (∀ a b, d (a * b) = evalAlgebraic T ψ a * d b + d a * evalAlgebraic T ψ b) ∧ (∀ g : K.toSubgroup, eps p g = 1 → d (Iwasawa.of _ (toCl _ T g)) = 0) ∧
    ∀ {fr : Frame t K} {i} (D : Pres T fr i), (∀ k, evalAlgebraic T ψ (D.r k) = 0) → ∃ k, d (D.r k) ≠ 0 := by
  have := System.zpFinite hT
  obtain ⟨χ, hχ⟩ : ∃ χ : Z.Twist K, ∀ g : K.toSubgroup, (χ g).1 = algebraMap ℤ_[p] _ (eps p g) :=
    ⟨(continuousCyclotomicCharacter p).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩, fun _ => rfl⟩
  obtain ⟨L, eL⟩ : ∃ L : K.toSubgroup → ℚ_[p], ∀ x, algebraMap _ (Qp p) (L x) = P.padicLogarithm (χ x).1 :=
    ⟨fun x => P.padicLogarithm ((eps p x : ℤ_[p]) : ℚ_[p]), fun x => hχ x ▸ (P.padicLog_algebraMap (PadicInt.norm_units _)).symm⟩
  have co : Continuous L := (algebraMap_isometry ℚ_[p] (Qp p)).comp_continuous_iff.1 ((P.continuous_padicLog_char₂ χ).congr fun x => (eL x).symm)
  have add (x y) : L (x * y) = L x + L y := (algebraMap _ (Qp p)).injective (by simp only [map_add, eL, P.padicLog_char_mul])
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn co.continuousOn
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] M
  have c0 : c ≠ 0 := norm_pos_iff.1 (((norm_nonneg _).trans (hM 1 trivial)).trans_lt hc)
  obtain ⟨f, cf, hf⟩ : ∃ f : K.toSubgroup → ℤ_[p], Continuous f ∧ ∀ x, (f x : ℚ_[p]) = L x / c :=
    ⟨fun x => ⟨L x / c, by rw [norm_div]; exact div_le_one_of_le₀ ((hM x trivial).trans hc.le) (norm_nonneg _)⟩, continuous_induced_rng.2 (co.div_const c), fun _ => rfl⟩
  have f0 (x) : f x = 0 ↔ P.padicLogarithm (χ x).1 = 0 := by rw [← eL, ← PadicInt.coe_eq_zero, hf, map_eq_zero, div_eq_zero_iff, or_iff_left c0]
  have f1 (x : K.toSubgroup) (h : eps p x = 1) : f x = 0 := by simp [f0, hχ, h]
  obtain ⟨δ, hδ⟩ := exists_coords (T := T) (σ := Unit) (γ := ⟨.mk' (fun x => .ofAdd fun _ => f x) fun x y => funext fun _ =>
    show f (x * y) = f x + f y from PadicInt.ext (by simp [hf, add, add_div]), continuous_pi fun _ => cf⟩)
    fun w hw x hx => funext fun _ => f1 x (Place.eps_eq_one_of_mem_I (fun k => hw (hT.pPlaces_subset k)) hx)
  obtain ⟨l, hl⟩ : ∃ l : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p], ∀ g, (l (toCl _ T g)).toAdd = f g :=
    ⟨(Aux.mulHom (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) ()) (continuous_apply ())).comp δ, fun g => congrFun (hδ g) ()⟩
  obtain ⟨d, hd⟩ : ∃ d : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+ Qp p, ∀ a, d a = PowerSeries.coeff 1 (ser (evalAlgebraic T ψ) l a) :=
    ⟨.mk' (fun a => PowerSeries.coeff 1 (ser (evalAlgebraic T ψ) l a)) (by simp), fun _ => rfl⟩
  have der (a b) : d (a * b) = evalAlgebraic T ψ a * d b + d a * evalAlgebraic T ψ b := by simp [hd, PowerSeries.coeff_one_mul]; ring
  have dof (g) : d (Iwasawa.of _ (toCl _ T g)) = ψ g * algebraMap _ (Qp p) (f g) := by simp [hd, bin, hl, evalAlgebraic_of hT pt]
  have dc (a : ℤ_[p]) : d (algebraMap _ _ a) = 0 := by simp [hd]
  refine ⟨d, der, fun g h => by simp [dof, f1 g h], fun {fr i} D z => ?_⟩
  by_contra! h
  refine zero_ne_one ((zero_mul (1 : Qp p)).symm.trans ((((P.HasWt.eps (s := 1)).const_mul 0).congr ?_).unique P.HasWt.eps))
  filter_upwards [(Loc.isOpen_H fr i).mem_nhds (one_mem _)] with g hg
  obtain ⟨a, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (D.span.ge (Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩))
  replace e := congrArg d e
  simp only [map_sum, der, h, z, mul_zero, add_zero, Finset.sum_const_zero, map_sub, dc, sub_zero, dof, zero_eq_mul, Units.ne_zero, false_or] at e
  have := (f0 _).1 (PadicInt.coe_eq_zero.1 ((map_eq_zero (algebraMap ℚ_[p] (Qp p))).1 e))
  rw [hχ, inK_of_mem (show decAt B (fr.base i) g ∈ K.toSubgroup from (Loc.H_eq fr i).le hg)] at this
  rw [zero_mul, ← this, P.logOf]; congr 1; simp [decAt, B.eps_dec]; rfl

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
