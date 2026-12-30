import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.IdentityTheoremConjugates
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscCharacters
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.PowerSeries
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.FieldTheory.Galois.Infinite
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGaloisProofs.TranslateSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ]

theorem norm_one_add {x : Qp p} (h : ‖x‖ < 1) : ‖1 + x‖ = 1 := Log.norm_eq_one (by simpa using h)

theorem norm_chi (χ : Chars p σ) (g : Multiplicative (σ → ℤ_[p])) : ‖((χ g : (Qp p)ˣ) : Qp p)‖ = 1 := by
  refine congr_fun (Disc.dense_ofNat.equalizer (g := fun g => ‖((χ g : (Qp p)ˣ) : Qp p)‖) (h := fun _ => (1 : ℝ))
    (by fun_prop) continuous_const (funext fun n => ?_)) g
  simp [Disc.apply_ofNat, norm_prod, norm_pow, norm_one_add (Disc.coord_lt χ _)]

theorem padicLog_prod_pow (n : σ → ℕ) (x : σ → Qp p) (h : ∀ i, ‖x i‖ = 1) :
    padicLogarithm (∏ i, x i ^ n i) = ∑ i, (n i : Qp p) * padicLogarithm (x i) := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction with
  | empty => simpa using plog_pow (x := (1 : Qp p)) norm_one 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, padicLogarithm_mul₂ (by simp [norm_pow, h]) (by simp [norm_prod, norm_pow, h]),
      plog_pow (h i), ih]

theorem plog_character_eq_sum (χ : Chars p σ) (g : Multiplicative (σ → ℤ_[p])) :
    padicLogarithm ((χ g : (Qp p)ˣ) : Qp p) = ∑ i, ((g.toAdd i : ℚ_[p]) : Qp p) * padicLogarithm (1 + coord χ i) := by
  refine congr_fun (Disc.dense_ofNat.equalizer (g := fun g => padicLogarithm ((χ g : (Qp p)ˣ) : Qp p))
    (h := fun g => ∑ i, ((g.toAdd i : ℚ_[p]) : Qp p) * padicLogarithm (1 + coord χ i)) ?_ ?_ (funext fun n => ?_)) g
  · exact continuous_iff_continuousAt.2 fun g => (continuousAt_padicLogarithm (norm_chi χ g)).comp
      (f := fun g => ((χ g : (Qp p)ˣ) : Qp p)) (by fun_prop)
  · refine continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_algebraMap ℚ_[p] (Qp p)).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_toAdd))).mul continuous_const
  · simp only [Function.comp, Disc.apply_ofNat]
    rw [padicLog_prod_pow _ _ fun i => norm_one_add (Disc.coord_lt χ i)]
    simp [Disc.ofNat]

theorem plog_one_add_coord_of_isOfFinOrder {θ : Chars p σ} (h : IsOfFinOrder θ) (i : σ) : padicLogarithm (1 + coord θ i) = 0 := by
  classical
  refine (padicLogarithm_eq_zero_iff (norm_one_add (Disc.coord_lt θ i))).2 ?_
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  have := congrArg (fun χ : Chars p σ => ((χ (.ofAdd (Pi.single i 1)) : (Qp p)ˣ) : Qp p)) e
  simpa [ArtinSoluble.P.coord, ContinuousMonoidHom.pow_apply] using this

theorem plog_coord_mul_of_isOfFinOrder {θ : Chars p σ} (h : IsOfFinOrder θ) (χ : Chars p σ) (i : σ) :
    padicLogarithm (1 + coord (θ * χ) i) = padicLogarithm (1 + coord χ i) := by
  rw [Disc.coord_mul, show 1 + (coord θ i + (1 + coord θ i) * coord χ i) = (1 + coord θ i) * (1 + coord χ i) by ring,
    padicLogarithm_mul₂ (norm_one_add (Disc.coord_lt θ i)) (norm_one_add (Disc.coord_lt χ i)), plog_one_add_coord_of_isOfFinOrder h, zero_add]

variable {f : ℕ}

theorem wt_eq (hT : @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _) (L : ArtinSoluble.P.Layer p f σ) (w : L.W) (s : Γ p) :
    ∃ b : σ → Qp p, ∀ χ : Chars p σ, wt (along (L.π w) χ) s = ∑ i, padicLogarithm (1 + coord χ i) * b i := by
  have ho := (L.isExt w).1
  have hh (i : σ) : IsHom (L.G w) fun g => ((L.π w g i : ℚ_[p]) : Qp p) :=
    ⟨fun a ha b hb => by simp [(L.isHom w).1 a ha b hb],
      (continuous_algebraMap ℚ_[p] (Qp p)).comp_continuousOn
        (continuous_subtype_val.comp_continuousOn ((continuous_apply i).comp_continuousOn (L.isHom w).2))⟩
  choose b hb using fun i => (hT _ _ ho (hh i) s).exists
  refine ⟨b, fun χ => ?_⟩
  have hl : (fun g => padicLogarithm ((along (L.π w) χ g : (Qp p)ˣ) : Qp p)) =
      fun g => ∑ i, padicLogarithm (1 + coord χ i) * ((L.π w g i : ℚ_[p]) : Qp p) := funext fun g => by
    rw [along, plog_character_eq_sum]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hs := HasWt.sum (s := s) Finset.univ fun i => (hb i).const_mul (padicLogarithm (1 + coord χ i))
  have hl' : IsHom (L.G w) fun g => ∑ i, padicLogarithm (1 + coord χ i) * ((L.π w g i : ℚ_[p]) : Qp p) :=
    ⟨fun a ha b hb => by rw [← Finset.sum_add_distrib]; simp only [(hh _).1 a ha b hb, mul_add],
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hh i).2⟩
  rw [wt, wtHom, hl]
  exact (hT _ _ ho hl' s).unique (Classical.epsilon_spec ⟨_, hs⟩) hs

theorem exists_field (L : ArtinSoluble.P.Layer p f σ) (χ₀ : Chars p σ) :
    ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧
      (∀ (w : L.W) (x : Qp p), (∀ g ∈ L.G w, g x = x) → ∀ s : Γ p, s x ∈ E) ∧ ∀ i, coord χ₀ i ∈ E := by
  have h (w : L.W) := (krullTopology_mem_nhds_one_iff_of_normal ℚ_[p] (Qp p) _).1
    ((L.isExt w).1.mem_nhds (L.G w).one_mem)
  choose F hF hN hsub using h
  let A := IntermediateField.adjoin ℚ_[p] (Set.range (coord χ₀))
  have : FiniteDimensional ℚ_[p] A :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨(⨆ w, F w) ⊔ A, inferInstance, fun w x hx s => ?_,
    fun i => le_sup_right (a := ⨆ w, F w) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  refine le_sup_left (b := A) (le_iSup F w ?_)
  have hxF : x ∈ F w := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (F w)]
    exact fun g => hx g.1 (hsub w g.2)
  have := hN w
  exact ((IntermediateField.normal_iff_forall_map_le' (F := ℚ_[p]) (L := Qp p)).1 this s) ⟨x, hxF, rfl⟩

theorem countable_fin : {θ : Chars p σ | IsOfFinOrder θ}.Countable := by
  classical
  have hS : {x : Qp p | IsOfFinOrder (1 + x)}.Countable := by
    refine (Set.countable_iUnion fun n : ℕ =>
      ((Polynomial.nthRootsFinset (n + 1) (1 : Qp p)).finite_toSet.countable.image fun z => z - 1)).mono fun x hx => ?_
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
    refine Set.mem_iUnion.2 ⟨n - 1, 1 + x, ?_, by ring⟩
    rw [Nat.sub_add_cancel hn]
    exact (Polynomial.mem_nthRootsFinset hn (1 : Qp p)).2 e
  refine Set.MapsTo.countable_of_injOn (f := fun θ : Chars p σ => coord θ)
    (t := Set.univ.pi fun _ => {x : Qp p | IsOfFinOrder (1 + x)}) (fun θ hθ i _ => ?_) (fun a _ b _ e => ?_)
    (Set.countable_univ_pi fun _ => hS)
  · obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hθ
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
    have := congrArg (fun χ : Chars p σ => ((χ (.ofAdd (Pi.single i 1)) : (Qp p)ˣ) : Qp p)) e
    simpa [ArtinSoluble.P.coord, ContinuousMonoidHom.pow_apply] using this
  · exact (Disc.unique_char (coord a) (Disc.coord_lt a)).unique rfl e.symm

end
end ArtinGaloisProofs.TranslateSeries
