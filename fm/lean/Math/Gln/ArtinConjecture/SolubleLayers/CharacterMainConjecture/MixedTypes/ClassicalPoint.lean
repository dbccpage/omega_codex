import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Local
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderSequences

noncomputable section
namespace ArtinSoluble.C.Mix.Wt0
open Iwasawa System Expansion PowerSeries Finset
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ ψ : Z.Twist K}

variable (T) in
def gpow (a : ℤ_[p]) (g : K.toSubgroup) [IsFiniteZpModule p (Cl K.toSubgroup T)] : K.toSubgroup := (toCl_surjective _ T (pw _ a (toCl _ T g))).choose

@[simp] theorem toCl_gpow_eq_pw [IsFiniteZpModule p (Cl K.toSubgroup T)] (a : ℤ_[p]) (g : K.toSubgroup) : toCl _ T (gpow T a g) = pw _ a (toCl _ T g) :=
  (toCl_surjective _ T _).choose_spec

theorem onZero_of [IsFiniteZpModule p (Cl K.toSubgroup T)] (hχ : IsPt T χ) (h : fr.OnZero χ) (a : ℤ_[p]) {n : ℕ} (hn : 0 < n)
    (e : ∀ g, ψ g ^ n = χ (gpow T a g) ^ n) : fr.OnZero ψ := by
  obtain ⟨F, hF⟩ := PointsOnArcs.descend hχ
  have lg : ∀ (χ : Z.Twist K) g (n : ℕ), P.padicLogarithm (χ g ^ n).1 = n * P.padicLogarithm (χ g).1 := fun χ g n => P.plog_pow (P.Log.norm_char χ g) n
  have key : ∀ g, P.padicLogarithm (ψ g).1 = algebraMap ℚ_[p] (Qp p) a * P.padicLogarithm (χ g).1 := fun g => by
    obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_zpow (p := p) (toCl K.toSubgroup T g)
    rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') ((lg ψ g n).symm.trans (e g ▸ lg χ _ n)), ← hF, ← hF, toCl_gpow_eq_pw, ← hf, padicPower_apply_one]
    exact (P.padicLog_char_eq_sum (σ := Unit) (F.comp (f.comp ⟨(Pi.evalAddMonoidHom (fun _ => ℤ_[p]) ()).toMultiplicative,
      continuous_apply (A := fun _ => ℤ_[p]) ()⟩)) fun _ => a).trans (Fintype.sum_unique _)
  intro i s m
  have w := ((AtZero.loc_char fr i χ).hasWt (AtZero.H_open fr i) s).const_mul (algebraMap ℚ_[p] (Qp p) a)
  rw [h i s m, mul_zero] at w
  exact P.HasWt.wt_eq ((congrArg (P.HasWt · s 0) (funext fun g => key _)).mpr w)

theorem exists_fin_branch (hT : IsLevel K T) (h : IsPt T χ) : ∃ χ₀, IsPt T χ₀ ∧ IsOfFinOrder χ₀ ∧ OnBranch T χ₀ χ := by
  obtain ⟨F, hF⟩ := PointsOnArcs.descend h
  obtain ⟨E, c, hE⟩ := Z.PadicHeckeCharacter.exists_exp p
  have l1 : P.padicLogarithm (1 : Qp p) = 0 := (P.padicLogarithm_eq_zero_iff norm_one).2 .one
  obtain ⟨ψ, e⟩ : ∃ ψ : Z.Twist K, ∀ g, (ψ g).1 = E (P.padicLogarithm (χ g).1) :=
    let f : K.toSubgroup →* Qp p := ⟨⟨fun g => E (P.padicLogarithm (χ g).1), by simp [l1]⟩, fun a b =>
      (congrArg E (P.padicLog_char_mul χ a b)).trans (E.map_add_eq_mul _ _)⟩
    ⟨⟨f.toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (c.comp (P.continuous_padicLog_char₂ χ))⟩, fun _ => rfl⟩
  have one : ∀ g, IsOfFinOrder (χ g) → (χ * ψ⁻¹) g = χ g := fun g f => mul_eq_left.2 (inv_eq_one.2 (Units.ext ((e g).trans (by
    simp [(P.padicLogarithm_eq_zero_iff (P.Log.norm_char χ g)).2 (Units.isOfFinOrder_val.2 f)]))))
  have pt : IsPt T (χ * ψ⁻¹) := ⟨fun w n g m => (one g (h.unr w n g m ▸ .one)).trans (h.unr w n g m), fun g =>
    (Z.PadicHeckeCharacter.near p 1 one_pos le_rfl).mul_mem (x := χ g) (y := (ψ g)⁻¹) (h.pro g) (inv_mem (show ‖(ψ g).1 - 1‖ < 1 from e g ▸ (hE _).1))⟩
  have fin : ∀ g, IsOfFinOrder ((χ * ψ⁻¹) g) := fun g => Units.isOfFinOrder_val.1 ((P.padicLogarithm_eq_zero_iff (P.Log.norm_char _ g)).1 (by
    change P.padicLogarithm ((χ g).1 * (ψ g)⁻¹.1) = 0
    rw [Units.val_inv_eq_inv_val, ← div_eq_mul_inv, P.padicLogarithm_div (P.Log.norm_char χ g) (P.Log.norm_char ψ g), e, (hE _).2, sub_self]))
  refine ⟨_, pt, ?_, h, fun g f => ?_⟩
  · obtain ⟨G, hG⟩ := PointsOnArcs.descend pt
    obtain ⟨s, d⟩ := Cl.fg (K := K) hT.1
    have : ∀ g, IsOfFinOrder (G g) := (toCl_surjective _ T).forall.2 fun g => hG g ▸ fin g
    refine PointsOnArcs.fin_iff.2 ⟨∏ g ∈ s, orderOf (G g), prod_pos fun g _ => (this g).orderOf_pos, fun g => hG g ▸ ?_⟩
    exact Subgroup.topologicalClosure_minimal _ (t := ((powMonoidHom (∏ g ∈ s, orderOf (G g))).comp G.toMonoidHom).ker)
      ((Subgroup.closure_le _).2 fun g m => orderOf_dvd_iff_pow_eq_one.1 (dvd_prod_of_mem (fun g => orderOf (G g)) m))
      (isClosed_eq (G.continuous.pow _) continuous_const) (d.ge (Subgroup.mem_top (toCl _ T g)))
  · exact (one g (hF g ▸ F.toMonoidHom.isOfFinOrder f)).symm

variable (fr) in
theorem exists_eta (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (fr' : Frame t.bar K) :
    ∃ η e : Z.Twist K, IsPt (pPlaces p) η ∧ IsPt (pPlaces p) e ∧ (∀ g, ((η g : Qp p) : ℂ_[p]) = t.eta (toAbsoluteGalois p g)) ∧
      (∀ g, (e g : Qp p) = (eps p g : ℤ_[p]) • 1) ∧ (∀ g, (up e g : 𝕌 p) = Z.ofZp p (eps p g)) ∧ fr.OnZero η ∧ fr'.OnZero (e / η) := by
  obtain ⟨η, pt, hη, -⟩ := AtZero.exists_eta (T := pPlaces p) fixed fr ht hK (isLevel_pPlaces K.toSubgroup)
  obtain ⟨e, he⟩ : ∃ e : Z.Twist K, ∀ g, (e g).1 = algebraMap ℤ_[p] _ (eps p g) :=
    ⟨⟨(Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom).comp ((eps p).toMonoidHom.comp K.toSubgroup.subtype),
      (Continuous.units_map (algebraMap ℤ_[p] (Qp p)).toMonoidHom ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)).comp
        ((eps p).continuous.comp continuous_subtype_val)⟩, fun _ => rfl⟩
  have wt : ∀ {ν k} {χ : Z.Twist K}, Z.PadicHeckeCharacter.HasSenWeights B ν k → (∀ g, (χ g).1 = ν (toAbsoluteGalois p g)) → ∀ {t : Typ B} (fr : Frame t K) i s,
      P.wt (fr.loc χ i) s = k (toAbsoluteGalois p (B.dec 1 s * fr.base i)) := fun {ν k χ} w q t fr i s => by
    have l : ∀ g s, B.loc g s = g⁻¹ * B.loc 1 s * g := fun g s => by rw [← B.loc_mul_left, one_mul]
    refine (P.wtHom_congr ?_).trans ((w.all (toAbsoluteGalois p (fr.base i)) s).wtHom_eq.trans (by simp [l (toAbsoluteGalois p _), mul_assoc]))
    filter_upwards [(AtZero.H_open fr i).mem_nhds (one_mem _)] with g m
    refine congrArg P.padicLogarithm ((congrArg Units.val (AtZero.loc_eq fr i χ ⟨g, m⟩)).trans ((q _).trans ?_))
    simp [l (toAbsoluteGalois p _), AtZero.dc, decAt]
  obtain ⟨o, ν, -, w, q⟩ := Z.PadicHeckeCharacter.isAlg_iff.1 ht.isEta.alg
  replace q := fun g => P.toPadicComplex₂.injective ((hη g).trans (q _ (hK _ g.2)).symm)
  refine ⟨η, e, pt, ⟨fun w n g m => Units.ext (by simp [he, Place.eps_eq_one_of_mem_I n m]), fun g => ?_⟩, hη,
    fun g => (he g).trans (Algebra.algebraMap_eq_smul_one _), fun g => congrArg emb (he g), fun i s n => ?_, fun i s n => ?_⟩
  · rw [he, ← map_one (algebraMap ℤ_[p] (Qp p)), ← map_sub]
    exact (norm_algebraMap' (Qp p) ((eps p g - 1 : ℤ_[p]) : ℚ_[p])).trans_lt ((PadicInt.norm_lt_one_iff_dvd _).2 (mu _ g.2))
  · rw [wt w q, Set.indicator_of_notMem (by exact n), Int.cast_zero]
  · refine (P.wt_mul (AtZero.H_open fr' i) (AtZero.loc_char fr' i e) (AtZero.loc_char fr' i η⁻¹)).trans ?_
    rw [show fr'.loc η⁻¹ i = (fr'.loc η i)⁻¹ from rfl, P.wt_inv (AtZero.H_open fr' i) (AtZero.loc_char fr' i η), wt w q,
      wt (Z.PadicHeckeCharacter.cyclotomic_isChar_and_hasSenWeights o B).2 he, Set.indicator_of_mem (not_not.1 n), add_neg_cancel]

end ArtinSoluble.C.Mix.Wt0
