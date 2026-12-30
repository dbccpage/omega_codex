import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open PadicInt Filter Topology
variable {p : ℕ} [Fact p.Prime] {X Y : Type}

theorem toZModPow_eq_zero_iff_pow_dvd₃ (j : ℕ) (x : ℤ_[p]) : toZModPow j x = 0 ↔ (p : ℤ_[p]) ^ j ∣ x := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

theorem padicInt_pow_dvd_iff_norm_le₂ (j : ℕ) (x : ℤ_[p]) : (p : ℤ_[p]) ^ j ∣ x ↔ ‖x‖ ≤ (p : ℝ) ^ (-(j : ℤ)) := by
  rw [norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem continuous_toZModPow₂ (j : ℕ) : Continuous (toZModPow j : ℤ_[p] → ZMod (p ^ j)) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have : (0 : ℝ) < (p : ℝ) ^ (-(j : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds x this] with y hy
  rw [← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff_pow_dvd₃, padicInt_pow_dvd_iff_norm_le₂, ← dist_eq_norm]; exact hy

def reduceFunModPow (p : ℕ) [Fact p.Prime] (X Y : Type) (j : ℕ) : (X → Y → ℤ_[p]) →+ (X → Y → ZMod (p ^ j)) :=
  ((toZModPow j).toAddMonoidHom.compLeft Y).compLeft X

theorem reduction_apply_eq_toZModPow (j : ℕ) (f : X → Y → ℤ_[p]) (x y) : reduceFunModPow p X Y j f x y = toZModPow j (f x y) := rfl

theorem continuous_reduceFunModPow (j : ℕ) : Continuous (reduceFunModPow p X Y j) :=
  continuous_pi fun x => continuous_pi fun y => (continuous_toZModPow₂ j).comp ((continuous_apply y).comp (continuous_apply x))

theorem reduceFunModPow_eq_zero_iff_dvd (j : ℕ) (f : X → Y → ℤ_[p]) : reduceFunModPow p X Y j f = 0 ↔ ∀ x y, (p : ℤ_[p]) ^ j ∣ f x y := by
  simp only [funext_iff, reduction_apply_eq_toZModPow, Pi.zero_apply, toZModPow_eq_zero_iff_pow_dvd₃]

theorem reduceFunModPow_eq_zero_iff_smul (j : ℕ) (f : X → Y → ℤ_[p]) : reduceFunModPow p X Y j f = 0 ↔ ∃ g, f = (p : ℤ_[p]) ^ j • g := by
  rw [reduceFunModPow_eq_zero_iff_dvd]
  exact ⟨fun h => by choose g hg using h; exact ⟨g, funext fun x => funext fun y => hg x y⟩, by rintro ⟨g, rfl⟩ x y; exact ⟨g x y, rfl⟩⟩

theorem padicInt_prime_ne_zero₂ : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

variable (F : ℕ → Submodule ℤ_[p] (X → Y → ℤ_[p]))

theorem card_map_reduceFunModPow_succ (h1 : ∀ j f, reduceFunModPow p X Y j f = 0 → f ∈ F j) (h2 : ∀ j f, (p : ℤ_[p]) • f ∈ F (j + 1) ↔ f ∈ F j) (j : ℕ) :
    Nat.card ((F (j + 1)).toAddSubgroup.map (reduceFunModPow p X Y (j + 1))) =
      Nat.card ((F j).toAddSubgroup.map (reduceFunModPow p X Y j)) * Nat.card ((F (j + 1)).toAddSubgroup.map (reduceFunModPow p X Y 1)) := by
  have e1 : (reduceFunModPow p X Y j).ker = (reduceFunModPow p X Y (j + 1)).ker.comap (DistribSMul.toAddMonoidHom _ (p : ℤ_[p])) := by
    ext f
    simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, reduceFunModPow_eq_zero_iff_dvd, DistribSMul.toAddMonoidHom_apply, Pi.smul_apply, smul_eq_mul, pow_succ', mul_dvd_mul_iff_left padicInt_prime_ne_zero₂]
  have e2 : (F j).toAddSubgroup.map (DistribSMul.toAddMonoidHom _ (p : ℤ_[p])) = (reduceFunModPow p X Y 1).ker ⊓ (F (j + 1)).toAddSubgroup := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨(reduceFunModPow_eq_zero_iff_smul 1 _).2 ⟨g, by rw [pow_one]; rfl⟩, (h2 j g).2 hg⟩
    · rintro ⟨a, b⟩
      obtain ⟨g, rfl⟩ := (reduceFunModPow_eq_zero_iff_smul 1 _).1 a
      rw [pow_one] at b ⊢
      exact ⟨g, (h2 j g).1 b, rfl⟩
  simp only [← AddSubgroup.relIndex_ker]
  rw [e1, AddSubgroup.relIndex_comap, e2, ← AddSubgroup.inf_relIndex_right (reduceFunModPow p X Y 1).ker, AddSubgroup.relIndex_mul_relIndex _ _ _ ?_ inf_le_right]
  exact fun f hf => ⟨(reduceFunModPow_eq_zero_iff_dvd 1 f).2 fun x y => (pow_dvd_pow _ (Nat.le_add_left 1 j)).trans ((reduceFunModPow_eq_zero_iff_dvd _ f).1 hf x y), h1 _ f hf⟩

theorem exists_mem_of_antitone_isClosed_padicInt_fun (t : ℕ → Set (X → Y → ℤ_[p])) (h1 : ∀ i, t (i + 1) ⊆ t i) (h2 : ∀ i, (t i).Nonempty) (h3 : ∀ i, IsClosed (t i)) : ∃ f, ∀ i, f ∈ t i := by
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t h1 h2 (h3 0).isCompact h3
  exact ⟨f, Set.mem_iInter.1 hf⟩

theorem finite_of_saturated_of_finite_reduction (L : Submodule ℤ_[p] (X → Y → ℤ_[p])) (hs : ∀ f, (p : ℤ_[p]) • f ∈ L → f ∈ L) [Finite (L.toAddSubgroup.map (reduceFunModPow p X Y 1))] : Module.Finite ℤ_[p] L := by
  have := Fintype.ofFinite (L.toAddSubgroup.map (reduceFunModPow p X Y 1))
  choose v hv hq using fun a : L.toAddSubgroup.map (reduceFunModPow p X Y 1) => a.2
  let φ := Fintype.linearCombination ℤ_[p] v
  have hφ : Continuous φ := by
    show Continuous fun c : _ → ℤ_[p] => ∑ i, c i • v i
    fun_prop
  have hM : ∀ j, ∀ f ∈ L, ∃ m ∈ LinearMap.range φ, ∃ g ∈ L, f - m = (p : ℤ_[p]) ^ j • g := by
    intro j f hf
    induction j with
    | zero => exact ⟨0, zero_mem _, f, hf, by simp⟩
    | succ j ih =>
      obtain ⟨m, hm, g, hg, e⟩ := ih
      let a : L.toAddSubgroup.map (reduceFunModPow p X Y 1) := ⟨_, g, hg, rfl⟩
      obtain ⟨g', e'⟩ := (reduceFunModPow_eq_zero_iff_smul 1 (g - v a)).1 (by rw [map_sub, hq, sub_self])
      rw [pow_one] at e'
      refine ⟨m + (p : ℤ_[p]) ^ j • v a, add_mem hm (Submodule.smul_mem _ _ ?_), g', hs _ (e' ▸ sub_mem hg (hv a)), ?_⟩
      · rw [Fintype.range_linearCombination]; exact Submodule.subset_span ⟨a, rfl⟩
      · rw [pow_succ, mul_smul, ← e', smul_sub, ← e, sub_sub]
  have e : L = LinearMap.range φ := by
    refine le_antisymm (fun f hf => ?_) (by rw [Fintype.range_linearCombination]; exact Submodule.span_le.2 (Set.range_subset_iff.2 hv))
    obtain ⟨m, hm⟩ := exists_mem_of_antitone_isClosed_padicInt_fun (fun j => Set.range φ ∩ {m | reduceFunModPow p X Y j (f - m) = 0})
      (fun j m h => ⟨h.1, (reduceFunModPow_eq_zero_iff_dvd j _).2 fun x y => (pow_dvd_pow _ j.le_succ).trans ((reduceFunModPow_eq_zero_iff_dvd _ _).1 h.2 x y)⟩)
      (fun j => by obtain ⟨m, hm, g, -, e⟩ := hM j f hf; exact ⟨m, hm, (reduceFunModPow_eq_zero_iff_smul j _).2 ⟨g, e⟩⟩)
      fun j => (isCompact_range hφ).isClosed.inter (isClosed_eq ((continuous_reduceFunModPow j).comp (continuous_const.sub continuous_id)) continuous_const)
    have : f - m = 0 := funext fun x => funext fun y => ext_of_toZModPow.1 fun j => (congrFun (congrFun (hm j).2 x) y).trans (map_zero _).symm
    rw [sub_eq_zero.1 this]; exact (hm 0).1
  rw [e]; infer_instance

theorem card_reduction_le_pow_finrank (L : Submodule ℤ_[p] (X → Y → ℤ_[p])) [Module.Finite ℤ_[p] L] : Nat.card (L.toAddSubgroup.map (reduceFunModPow p X Y 1)) ≤ p ^ Module.finrank ℤ_[p] L := by
  let b := Module.finBasis ℤ_[p] L
  let s : (Fin (Module.finrank ℤ_[p] L) → ZMod (p ^ 1)) → X → Y → ZMod (p ^ 1) := fun c x y => ∑ i, c i * toZModPow 1 ((b i).1 x y)
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : (L.toAddSubgroup.map (reduceFunModPow p X Y 1) : Set _) ⊆ Set.range s := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨fun i => toZModPow 1 (b.repr ⟨f, hf⟩ i), funext fun x => funext fun y => ?_⟩
    have := congrArg (fun g : L => toZModPow 1 (g.1 x y)) (b.sum_repr ⟨f, hf⟩)
    simpa [s, reduction_apply_eq_toZModPow, -Module.Basis.sum_repr] using this
  refine (Nat.card_mono (Set.finite_range s) h).trans ((Finite.card_range_le s).trans ?_)
  simp

theorem card_reduction_le_pow_finrank_iInf (h0 : ∀ j, F (j + 1) ≤ F j) (h1 : ∀ j f, reduceFunModPow p X Y j f = 0 → f ∈ F j) (h2 : ∀ j f, (p : ℤ_[p]) • f ∈ F (j + 1) ↔ f ∈ F j)
    (h3 : Finite ((F 1).toAddSubgroup.map (reduceFunModPow p X Y 1))) : Module.Finite ℤ_[p] (⨅ j, F j : Submodule _ _) ∧
      ∃ C, ∀ k, Finite ((F k).toAddSubgroup.map (reduceFunModPow p X Y k)) ∧ Nat.card ((F k).toAddSubgroup.map (reduceFunModPow p X Y k)) ≤ p ^ (k * Module.finrank ℤ_[p] (⨅ j, F j : Submodule _ _) + C) := by
  have an : Antitone F := antitone_nat_of_succ_le h0
  have fin : ∀ G ≤ F 1, Finite (G.toAddSubgroup.map (reduceFunModPow p X Y 1)) := fun G hG =>
    Set.Finite.subset (s := SetLike.coe ((F 1).toAddSubgroup.map (reduceFunModPow p X Y 1))) h3 (Set.image_mono hG)
  have fL := fin _ (iInf_le F 1)
  have fg : Module.Finite ℤ_[p] (⨅ j, F j : Submodule _ _) := finite_of_saturated_of_finite_reduction _ fun f hf => (Submodule.mem_iInf _).2 fun j => (h2 j f).1 ((Submodule.mem_iInf _).1 hf _)
  have fk : ∀ k, Finite ((F k).toAddSubgroup.map (reduceFunModPow p X Y k)) := by
    intro k
    induction k with
    | zero =>
      have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
      infer_instance
    | succ k ih =>
      have := fin _ (an (Nat.le_add_left 1 k))
      exact Nat.finite_of_card_ne_zero (by rw [card_map_reduceFunModPow_succ F h1 h2]; exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
  have cl : ∀ k, IsClosed (F k : Set (X → Y → ℤ_[p])) := by
    intro k
    have : (F k : Set (X → Y → ℤ_[p])) = reduceFunModPow p X Y k ⁻¹' ((F k).toAddSubgroup.map (reduceFunModPow p X Y k) : Set _) := by
      refine Set.Subset.antisymm (fun f hf => ⟨f, hf, rfl⟩) ?_
      rintro f ⟨g, hg, e⟩
      have := add_mem (h1 k (f - g) (by rw [map_sub, e, sub_self])) hg
      rwa [sub_add_cancel] at this
    rw [this]
    exact (Set.Finite.isClosed (fk k)).preimage (continuous_reduceFunModPow k)
  have st : ∀ᶠ j in atTop, ∀ a : (F 1).toAddSubgroup.map (reduceFunModPow p X Y 1), a.1 ∈ (F j).toAddSubgroup.map (reduceFunModPow p X Y 1) → a.1 ∈ (⨅ j, F j).toAddSubgroup.map (reduceFunModPow p X Y 1) := by
    refine eventually_all.2 fun a => ?_
    by_cases h : ∀ j, a.1 ∈ (F j).toAddSubgroup.map (reduceFunModPow p X Y 1)
    · obtain ⟨f, hf⟩ := exists_mem_of_antitone_isClosed_padicInt_fun (fun j => SetLike.coe (F j) ∩ {f | reduceFunModPow p X Y 1 f = a.1}) (fun j f h => ⟨h0 j h.1, h.2⟩) h
        fun j => (cl j).inter (isClosed_eq (continuous_reduceFunModPow 1) continuous_const)
      exact Eventually.of_forall fun _ _ => ⟨f, (Submodule.mem_iInf _).2 fun j => (hf j).1, (hf 0).2⟩
    · obtain ⟨j, hj⟩ := not_forall.1 h
      filter_upwards [eventually_ge_atTop j] with i hi ⟨f, hf, e⟩
      exact absurd ⟨f, an hi hf, e⟩ hj
  obtain ⟨j0, hj⟩ := eventually_atTop.1 st
  have hp := (Fact.out : p.Prime).one_lt
  refine ⟨fg, ∑ k ∈ Finset.range (j0 + 1), Nat.card ((F k).toAddSubgroup.map (reduceFunModPow p X Y k)), fun k => ⟨fk k, ?_⟩⟩
  have sm : ∀ k ≤ j0, Nat.card ((F k).toAddSubgroup.map (reduceFunModPow p X Y k)) ≤ p ^ (k * Module.finrank ℤ_[p] (⨅ j, F j : Submodule _ _) +
      ∑ k ∈ Finset.range (j0 + 1), Nat.card ((F k).toAddSubgroup.map (reduceFunModPow p X Y k))) := fun k hk =>
    ((Finset.single_le_sum (f := fun k => Nat.card ((F k).toAddSubgroup.map (reduceFunModPow p X Y k))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans (Nat.le_add_left _ _)).trans (Nat.lt_pow_self hp).le
  induction k with
  | zero => exact sm 0 j0.zero_le
  | succ k ih =>
    rcases le_total (k + 1) j0 with h | h
    · exact sm _ h
    · rw [card_map_reduceFunModPow_succ F h1 h2, add_mul, one_mul, add_right_comm, pow_add _ (_ + _)]
      refine Nat.mul_le_mul ih (le_trans (Nat.card_mono (t := SetLike.coe ((⨅ j, F j).toAddSubgroup.map (reduceFunModPow p X Y 1))) fL fun a ha => ?_) (card_reduction_le_pow_finrank _))
      exact hj _ h ⟨a, Set.image_mono (an (Nat.le_add_left 1 k)) ha⟩ ha
end ProPGrothendieck.KummerCharacters₂.E
