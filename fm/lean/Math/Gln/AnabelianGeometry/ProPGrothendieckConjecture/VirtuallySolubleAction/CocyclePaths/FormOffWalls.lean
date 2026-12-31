import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_padicInt_character_of_order_pow (n : ℕ) : ∃ e : Multiplicative ℤ_[p] →* ℂ_[p], IsLocallyConstant e ∧ IsPrimitiveRoot (e (ofAdd 1)) (p ^ n) ∧ (∀ a, e a ^ p ^ n = 1) ∧ ∀ a, e a = 1 → ‖a.toAdd‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : NeZero ((p ^ n : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have k : ∀ a : ℤ_[p], PadicInt.toZModPow n a = 0 ↔ ‖a‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun a => by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have lc : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    have : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (Nat.cast_pos.2 hp.out.pos) _
    filter_upwards [Metric.closedBall_mem_nhds a this] with b hb
    rw [← sub_eq_zero, ← map_sub, k]
    exact mem_closedBall_iff_norm.1 hb
  refine ⟨((AddChar.zmodChar _ hz.pow_eq_one).compAddMonoidHom (PadicInt.toZModPow n).toAddMonoidHom).toMonoidHom, (lc.comp (AddChar.zmodChar _ hz.pow_eq_one)).comp_continuous continuous_toAdd, ?_, fun a => ?_, fun a h => (k _).1 ?_⟩
  · have := AddChar.zmodChar_apply' hz.pow_eq_one 1
    rw [Nat.cast_one, pow_one] at this
    show IsPrimitiveRoot (AddChar.zmodChar _ hz.pow_eq_one (PadicInt.toZModPow n 1)) _
    rwa [map_one, this]
  · show (z ^ _) ^ _ = 1
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  · exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt ((hz.pow_eq_one_iff_dvd _).1 h) (ZMod.val_lt _))
theorem gt_off {W : Type} [Group W] [TopologicalSpace W] (L : W →* Multiplicative ℤ_[p]) (S : Finset W) (hS : ∀ y ∈ S, ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ l y ≠ 1) :
    ∃ m : W →* Multiplicative ℤ_[p], Continuous m ∧ ∀ y ∈ S, (L * m ^ p) y ≠ 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, continuous_const, by simp⟩
  | insert y S _ ih =>
    obtain ⟨m, c, h⟩ := ih fun y s => hS y (Finset.mem_insert_of_mem s)
    obtain ⟨l, d, k⟩ := hS y (Finset.mem_insert_self ..)
    have f : (⋃ s ∈ insert y S, {t : ℕ | (L * (m * l ^ t) ^ p) s = 1}).Finite := (Finset.finite_toSet _).biUnion fun s hs => Set.Subsingleton.finite fun t a t' b => by
      have a := congrArg toAdd a
      have b := congrArg toAdd b
      simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, toAdd_mul, toAdd_pow, nsmul_eq_mul, toAdd_one] at a b
      by_cases z : (l s).toAdd = 0
      · refine absurd (toAdd.injective ?_) (h s ((Finset.mem_insert.1 hs).resolve_left fun e => k (toAdd.injective (e ▸ z))))
        simpa [z] using a
      · have : (p : ℤ_[p]) * (l s).toAdd * ((t : ℤ_[p]) - t') = 0 := by linear_combination a - b
        exact Nat.cast_injective (R := ℤ_[p]) (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) z)))
    obtain ⟨t, ht⟩ := f.exists_notMem
    exact ⟨m * l ^ t, (c.mul (d.pow t)).congr fun _ => by simp, fun s hs e => ht (Set.mem_biUnion hs e)⟩
theorem exists_character_generating_torsion {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] {h : ℕ} {x : Fin h → V} {χ : V →* MvPowerSeries (Fin h) ℤ_[p]} (u : IsUniversalCharacterBasis x χ) (R : Pt p (Fin h → V) → Prop) (g : HoldsAtGeneralFiniteOrderPoints R) :
    ∀ᶠ n in atTop, ∃ Ψ ∈ FiniteOrderCharacters₂ p _, R Ψ ∧ Ψ ^ p ^ n = 1 ∧ ∀ ζ ∈ FiniteOrderCharacters₂ p V, ζ ^ p ^ n = 1 → ζ ∈ Submonoid.closure (Set.range fun i => Ψ.comp (MonoidHom.mulSingle _ i)) := by
  obtain ⟨S, hS, hR⟩ := g
  have c0 : ∀ y, constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₄ u ((constantCoeff.toMonoidHom.comp χ).eqLocus 1)
    (isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.2.2.2.1) continuous_const) fun i => show constantCoeff (χ _) = 1 by simp [u.2.2.2.2.1]
  let l : Fin h → V →* Multiplicative ℤ_[p] := fun i => .mk' (fun y => ofAdd (coeff (.single i 1) (χ y))) fun u v => by rw [map_mul, mvPowerSeries_coeff_single_one_mul, c0, c0, one_mul, mul_one, add_comm, ofAdd_add]
  have cl : ∀ i, Continuous (l i) := fun i => continuous_ofAdd.comp ((WithPiTopology.continuous_coeff _ _).comp u.2.2.2.1)
  have lx : ∀ i j, l i (x j) = if i = j then ofAdd 1 else 1 := fun i j => by
    show ofAdd (coeff (.single i 1) (χ (x j))) = _
    rw [u.2.2.2.2.1]
    split_ifs with e <;> simp [e, coeff_one, coeff_index_single_X]
  clear_value l
  let L : (Fin h → V) →* Multiplicative ℤ_[p] := ∏ i, (l i).comp (Pi.evalMonoidHom _ i)
  have eL : ∀ y, L y = ∏ i, l i (y i) := fun y => by simp [L]
  have cL : Continuous L := (continuous_finsetProd _ fun i _ => (cl i).comp (continuous_apply i)).congr fun y => (eL y).symm
  have sL : ∀ i y, L (Pi.mulSingle i y) = l i y := fun i y => by
    rw [eL, Finset.prod_eq_single i (fun k _ n => by simp [n]) (by simp)]; simp
  clear_value L
  obtain ⟨m, cm, hm⟩ := gt_off L S fun y s => by simpa using hS y s
  have cM : Continuous (L * m ^ p : _ →* _) := (cL.mul (cm.pow p)).congr fun _ => by simp
  have t : Tendsto (fun n : ℕ => (p : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)).inv_tendsto_atTop.congr fun n => by simp
  filter_upwards [(eventually_all_finset S).2 fun y s => t.eventually (gt_mem_nhds (norm_pos_iff.2 (show ((L * m ^ p) y).toAdd ≠ 0 from hm y s)))] with n hn
  obtain ⟨e, le, pe, ee, ke⟩ := exists_padicInt_character_of_order_pow (p := p) n
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have lΨ : e.comp (L * m ^ p) ∈ FiniteOrderCharacters₂ p _ := le.comp_continuous cM
  refine ⟨_, lΨ, hR _ lΨ (fun b k => show e _ = 1 by rw [k _ cM, map_one]) fun y s a => (hn y s).not_ge (ke _ a), MonoidHom.ext fun y => (MonoidHom.pow_apply ..).trans (ee _), fun ζ z a => ?_⟩
  set M := Submonoid.closure (Set.range fun i => (e.comp (L * m ^ p)).comp (MonoidHom.mulSingle (fun _ => V) i))
  have st : ∀ ζ : Pt p V, Continuous ζ → ζ ^ p ^ n = 1 → ∃ μ ∈ M, ∃ ζ' : Pt p V, Continuous ζ' ∧ ζ' ^ p ^ n = 1 ∧ ζ = μ * ζ' ^ p := fun ζ z a => by
    choose k _ hk using fun i => pe.eq_pow_of_pow_eq_one (show ζ (x i) ^ p ^ n = 1 by simpa using DFunLike.congr_fun a (x i))
    have b : ∀ y, ζ y = e.comp (∏ i, l i ^ k i) y := mem_closed_subgroup_of_generators_mem₄ u (ζ.eqLocus _) (isClosed_eq z (le.continuous.comp
      ((continuous_finsetProd Finset.univ fun i _ => (cl i).pow (k i)).congr fun y => by simp))) fun j => show ζ (x j) = e ((∏ i, l i ^ k i) (x j)) by simp [lx, ← hk]
    refine ⟨_, M.prod_mem (t := Finset.univ) fun i _ => pow_mem (Submonoid.subset_closure (Set.mem_range_self i)) (k i), e.comp (∏ i, (m.comp (MonoidHom.mulSingle (fun _ => V) i))⁻¹ ^ k i), le.continuous.comp
      ((continuous_finsetProd Finset.univ fun i _ => (cm.comp (continuous_mulSingle i)).inv.pow (k i)).congr fun y => by simp), MonoidHom.ext fun y => (MonoidHom.pow_apply ..).trans (ee _), MonoidHom.ext fun y => ?_⟩
    simp only [b, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mulSingle_apply, sL, ← map_pow e, ← map_prod e, ← map_mul e]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact congrArg e (Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm (k i), pow_mul, ← mul_pow, inv_pow, mul_inv_cancel_right])
  have it : ∀ j, ∃ μ ∈ M, ∃ ζ' : Pt p V, Continuous ζ' ∧ ζ' ^ p ^ n = 1 ∧ ζ = μ * ζ' ^ p ^ j := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, ζ, IsLocallyConstant.continuous z, a, by simp⟩
    | succ j ih =>
      obtain ⟨μ, s, η, c, d, r⟩ := ih
      obtain ⟨μ', s', η', c', d', r'⟩ := st η c d
      exact ⟨μ * μ' ^ p ^ j, mul_mem s (pow_mem s' _), η', c', d', by rw [r, r', mul_pow, ← pow_mul, ← pow_succ', mul_assoc]⟩
  obtain ⟨μ, s, η, -, d, r⟩ := it n
  rwa [r, d, mul_one]
omit hp in
theorem gt_of : TorsionBasesOffWalls := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 _ U₀ _ _ U _ oU
  obtain ⟨a1, a2, a3, h, x, χ, a4⟩ := (kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U oU oU).1
  exact ⟨h, exists_character_generating_torsion ⟨a1, a2, a3, a4⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
