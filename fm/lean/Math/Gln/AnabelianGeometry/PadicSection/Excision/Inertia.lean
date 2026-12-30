import Gln.AnabelianGeometry.PadicSection.Excision.Residue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open IsLocalRing

namespace Inertia
variable {k C : Type} [Field k] [Field C] [Algebra k C]

variable (k) in
theorem finite_extensions [FiniteDimensional k C] (O : ValuationSubring C) :
    {O' : ValuationSubring C | ∀ a, algebraMap k C a ∈ O' ↔ algebraMap k C a ∈ O}.Finite := by
  obtain ⟨w, rfl⟩ := exists_comap_eq (E := AlgebraicClosure C) O
  refine (Set.finite_range fun ι : C →ₐ[k] AlgebraicClosure C => w.comap ι.toRingHom).subset
    fun O' h => ?_
  obtain ⟨w', rfl⟩ := exists_comap_eq (E := AlgebraicClosure C) O'
  obtain ⟨g, hg⟩ := exists_conj (F := k) (w := w') (w' := w) h
  exact ⟨g.toAlgHom.comp (IsScalarTower.toAlgHom k C _), SetLike.ext fun _ => hg _⟩

theorem finite_poles (hC : IsCurve k C) (f : C) :
    {O : ValuationSubring C | IsPlace k O ∧ f ∉ O}.Finite := by
  by_contra! h
  obtain ⟨O, hO, hf⟩ := h.nonempty
  have := hC.isAlgebraic_adjoin (x := f⁻¹) fun h => hf (hO.mem_of_isAlgebraic (IsAlgebraic.inv_iff.1 h))
  have : Algebra.EssFiniteType k C := by
    obtain ⟨t, -, _⟩ := hC.finite
    have := IntermediateField.essFiniteType_iff.2
      (IntermediateField.fg_adjoin_of_finite (F := k) (Set.finite_singleton t))
    exact .comp k k⟮t⟯ C
  have := Algebra.EssFiniteType.of_comp k k⟮f⁻¹⟯ C
  have : FiniteDimensional k⟮f⁻¹⟯ C := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have zero {w : ValuationSubring C} (hw : f ∉ w) : f⁻¹ ∈ w.nonunits :=
    w.mem_nonunits_iff_or.2 (.inr (by rwa [inv_inv]))
  exact h ((finite_extensions k⟮f⁻¹⟯ O).subset fun O' h' a => Basic.mem_iff_of_mem_adjoin h'.1 hO
    (inv_ne_zero fun e : f = 0 => hf (e ▸ O.zero_mem)) (zero h'.2) (zero hf) a.2)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W Z : X.Cover} {v v' w : ValuationSubring X.Ω}
  {σ : X.Galois} {f s s' : X.Ω} {n : ℕ}

theorem isPadic_of_le (hv : X.IsPadic v) (hw : w ≤ v) : X.IsPadic w := by
  refine fun a => ⟨fun h => (hv a).1 (hw h), fun h => ?_⟩
  obtain ⟨m, -, hm⟩ := PadicInt.exists_mem_range (p := p) ⟨a, h⟩
  have hm : ‖a - m‖ < 1 := PadicInt.mem_nonunits.1 hm
  suffices algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k (a - m)) ∈ w by
    simpa using add_mem this (natCast_mem w m)
  rcases eq_or_ne (a - m) 0 with h0 | h0
  · simp [h0]
  refine (w.mem_or_inv_mem _).resolve_right fun h => ?_
  rw [← map_inv₀, ← map_inv₀] at h
  exact hm.not_ge ((inv_le_one₀ (norm_pos_iff.2 h0)).1 (norm_inv (a - m) ▸ (hv _).1 (hw h)))

theorem eq_of_le_of_le (hv : X.IsTypeTwo v) (hv' : X.IsTypeTwo v') (h : w ≤ v) (h' : w ≤ v') :
    v = v' := by
  suffices key : ∀ {v v'}, X.IsTypeTwo v → X.IsTypeTwo v' → w ≤ v → w ≤ v' → v' ≤ v from
    (key hv' hv h' h).antisymm (key hv hv' h h')
  intro v v' hv hv' h h' f hf
  by_contra hfv
  have h0 : f ≠ 0 := fun e => hfv (e ▸ v.zero_mem)
  have hp0 : (p : X.Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : v.valuation (p : X.Ω) < 1 := hv.isPadic.natCast_mem_nonunits.2 dvd_rfl
  have hp' : v'.valuation (p : X.Ω) < 1 := hv'.isPadic.natCast_mem_nonunits.2 dvd_rfl
  rw [← ValuationSubring.valuation_le_one_iff] at hf hfv
  obtain ⟨n, m, hn, e⟩ := exists_pow_valuation_eq hv h0
  have pos := v.valuation.pos_iff.2 hp0
  have hm : m < 0 := (one_lt_zpow_iff_right_of_lt_one₀ pos hp).1 (e ▸ one_lt_pow₀ (not_le.1 hfv) hn)
  have small : f ^ n * f ^ n * p ∈ v'.nonunits := by
    rw [v'.mem_nonunits_iff, map_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_left' (mul_le_one' (pow_le_one' hf n) (pow_le_one' hf n))).trans_lt hp'
  have := h (w.nonunits_subset (ValuationSubring.nonunits_le_nonunits.2 h' small))
  rw [← v.valuation_le_one_iff, map_mul, map_mul, map_pow, e, ← zpow_add₀ pos.ne',
    ← zpow_add_one₀ pos.ne', zpow_le_one_iff_right_of_lt_one₀ pos hp] at this
  omega

theorem smul_eq_of_le (hv : X.IsTypeTwo v) (h : w ≤ v) (h' : σ • w ≤ v) : σ • v = v :=
  eq_of_le_of_le (hv.smul σ) hv (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 h) h'

theorem smul_lt (hσ : σ • v = v) (h : w < v) : σ • w < v :=
  hσ ▸ (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 h.le).lt_of_ne (by simpa using h.ne)

theorem exists_place [Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)] (hv : X.IsTypeTwo v)
    (hW : X.geometric ≤ W) (hw : w < v) :
    ∃ O : ValuationSubring (residueCurve W v), IsPlace (AlgebraicClosure (ZMod p)) O ∧
      ∀ (f : v) (u : residueCurve W v), residue v f = u → (u ∈ O ↔ f.1 ∈ w) := by
  obtain ⟨O, hO⟩ := exists_residue_valuationSubring hw.le
  have key (f : v) (u : residueCurve W v) (e : residue v f = u) :
      u ∈ O.comap (algebraMap (residueCurve W v) _) ↔ f.1 ∈ w := by rw [← hO, e]; rfl
  refine ⟨_, ⟨fun e => ?_, fun a => ?_⟩, key⟩
  · obtain ⟨σ, -, rfl⟩ := mem_fibre_iff_smul.1 (show w ∈ X.fibre W v from fun f hf =>
      ⟨fun h => hw.le h, fun h => (key ⟨f, h⟩ ⟨_, (mem_residueCurve hW).2 ⟨⟨f, h⟩, hf, rfl⟩⟩ rfl).1
        (e ▸ ValuationSubring.mem_top _)⟩)
    exact hw.ne (smul_eq_of_le hv le_rfl hw.le)
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨ζ, n, hn, hζ, e⟩ := exists_teichmuller (v := v) ha
    exact (key ζ _ e).2 (((isPadic_of_le hv.isPadic hw.le).mem_iff hv.isPadic
      (isAlgebraic_of_pow_eq_one (by rintro rfl; simp at hn) hζ)).2 ζ.2)

theorem exists_sub_mem_nonunits (hv : X.IsTypeTwo v) (hw : w < v) (hf : f ∈ w) :
    ∃ c, IsAlgebraic X.k c ∧ f - c ∈ w.nonunits := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := X.F) f)
  obtain ⟨O, hO, key⟩ := exists_place (W := X.F⟮f⟯ ⊔ X.geometric) hv le_sup_right hw
  let g : v := ⟨f, hw.le hf⟩
  let u : residueCurve (X.F⟮f⟯ ⊔ X.geometric) v := ⟨residue v g, (mem_residueCurve le_sup_right).2
    ⟨g, le_sup_left (a := X.F⟮f⟯) (IntermediateField.mem_adjoin_simple_self _ f), rfl⟩⟩
  obtain ⟨a, ha⟩ : ∃ a : AlgebraicClosure (ZMod p), u - algebraMap _ _ a ∈ O.nonunits := by
    obtain ⟨φ, hφ⟩ := exists_red (isCurve_residueCurve X.F⟮f⟯ hv)
      ((Algebra.ofId _ _).comp IsAlgClosed.lift) hO
    exact ⟨_, (hφ ⟨u, (key g u rfl).2 hf⟩ _).1 rfl⟩
  obtain ⟨c, hc, e⟩ : ∃ c : v, IsAlgebraic X.k c.1 ∧ residue v c = algebraMap _ _ a := by
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, isAlgebraic_zero, by simp⟩
    obtain ⟨ζ, n, hn, hζ, e⟩ := exists_teichmuller (v := v) ha
    exact ⟨ζ, isAlgebraic_of_pow_eq_one (by rintro rfl; simp at hn) hζ, e⟩
  refine ⟨c, hc, w.mem_nonunits_iff_or.2 (or_iff_not_imp_left.2 fun h0 hi => ?_)⟩
  have one : residue v ⟨_, hw.le hi⟩ * (u - algebraMap _ _ a).1 = 1 := by
    have : (⟨_, hw.le hi⟩ * (g - c) : v) = 1 := Subtype.ext (inv_mul_cancel₀ h0)
    have := congrArg (residue v) this
    rwa [map_mul, map_sub, e, map_one] at this
  rcases O.mem_nonunits_iff_or.1 ha with h | h
  · simp [h] at one
  · exact h ((key _ _ (eq_inv_of_mul_eq_one_left one)).2 hi)

theorem eventually_mem_fibre (Z : X.Cover) [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) (hw : w < v) :
    ∀ᶠ δ : X.Galois in 𝓝 1, δ • v = v → δ • w ∈ X.fibre (Z ⊔ X.geometric) w := by
  obtain ⟨_⟩ := nonempty_algebra_residueField hv.isPadic
  have hW : X.geometric ≤ Z ⊔ X.geometric := le_sup_right
  obtain ⟨O, hO, key⟩ := exists_place hv hW hw
  choose lift _ hlift using fun u : residueCurve (Z ⊔ X.geometric) v => (mem_residueCurve hW).1 u.2
  have same (u) : ∀ᶠ δ : X.Galois in 𝓝 1, (lift u).1 ∈ δ • w ↔ u ∈ O := by
    filter_upwards [(stabilizer_isOpen_of_isIntegral (K := X.F) (lift u).1).mem_nhds (one_mem _)]
      with δ (h : δ _ = _)
    rw [← h, apply_mem_smul, key _ u (hlift u)]
  have apart (O' : ValuationSubring (residueCurve (Z ⊔ X.geometric) v)) :
      ∀ᶠ δ : X.Galois in 𝓝 1, (∀ u, u ∈ O' ↔ (lift u).1 ∈ δ • w) → O' = O := by
    by_cases h : O' = O
    · simp [h]
    obtain ⟨u, hu⟩ := not_forall.1 (mt SetLike.ext h)
    exact (same u).mono fun δ h h' => (hu ((h' u).trans h)).elim
  obtain ⟨u, hu⟩ : ∃ u, u ∉ O := not_forall.1 fun h => hO.ne (eq_top_iff.2 fun u _ => h u)
  filter_upwards [same u, (finite_poles (isCurve_residueCurve Z hv) u).eventually_all.2
    fun O' _ => apart O'] with δ h₁ h₂ hδ f hf
  obtain ⟨O', hO', key'⟩ := exists_place hv hW (smul_lt hδ hw)
  obtain rfl := h₂ O' ⟨hO', by rwa [key' _ u (hlift u), h₁]⟩ fun u => key' _ u (hlift u)
  by_cases h : f ∈ v
  · have hm := (mem_residueCurve hW).2 ⟨⟨f, h⟩, hf, rfl⟩
    exact (key' ⟨f, h⟩ ⟨_, hm⟩ rfl).symm.trans (key ⟨f, h⟩ ⟨_, hm⟩ rfl)
  · exact iff_of_false (fun h' => h ((smul_lt hδ hw).le h')) fun h' => h (hw.le h')

theorem tame_eq {ζ ζ' : X.Ω} (hv : X.IsTypeTwo v) (hw : w < v) (hg : σ ∈ X.geometric.fixingSubgroup)
    (hσ : σ • w = w) (hn : ¬ p ∣ n) (h0 : s ≠ 0) (e : w.valuation s' = w.valuation s)
    (hs : σ s = ζ * s) (hs' : σ s' = ζ' * s') (hζ : ζ ^ n = 1) (hζ' : ζ' ^ n = 1) : ζ' = ζ := by
  have unit : w.valuation (s' / s) = 1 := by rw [map_div₀, e, div_self (by simpa using h0)]
  obtain ⟨c, hc, h⟩ := exists_sub_mem_nonunits hv hw ((w.valuation_le_one_iff _).1 unit.le)
  have h' : σ (s' / s - c) - (s' / s - c) ∈ w.nonunits :=
    sub_mem ((valuation_apply_of_smul_eq hσ _).trans_lt h) h
  rw [map_sub, mem_fixingSubgroup_geometric.1 hg c hc, sub_sub_sub_cancel_right, map_div₀, hs, hs',
    mul_div_mul_comm, ← sub_one_mul, w.mem_nonunits_iff, map_mul, unit, mul_one] at h'
  exact eq_of_div_eq_one (eq_of_pow_eq_of_valuation_lt (isPadic_of_le hv.isPadic hw.le) hn
    (by simp [div_pow, hζ, hζ']) (by rwa [map_one]))

theorem smul_mem_fibre_adjoin (hn : n ≠ 0) (h0 : s ≠ 0) (hs : s ^ n ∈ W)
    (hmin : ∀ i < n, i ≠ 0 → ∀ h ∈ W, w.valuation s ^ i ≠ w.valuation h) (hσ : σ ∈ W.fixingSubgroup) :
    σ⁻¹ • w ∈ X.fibre (W⟮s⟯.restrictScalars X.F) w := by
  intro f hf
  obtain ⟨a, rfl⟩ : ∃ a : ℕ → W, f = ∑ i ∈ .range n, a i * s ^ i := by
    have hint : IsIntegral W s := Algebra.IsIntegral.isIntegral s
    obtain ⟨P, hP, h⟩ := (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨f, hf⟩
    have hle := Polynomial.natDegree_le_natDegree
      (minpoly.min W s (Polynomial.monic_X_pow_sub_C ⟨_, hs⟩ hn) (by simp))
    rw [Polynomial.natDegree_X_pow_sub_C] at hle
    exact ⟨P.coeff, ((congrArg Subtype.val h).trans
      (Polynomial.aeval_algHom_apply W⟮s⟯.val _ P).symm).trans
        (Polynomial.aeval_eq_sum_range' (hP.trans_le hle) s)⟩
  have hσs : w.valuation (σ s) = w.valuation s := (pow_left_inj₀ zero_le zero_le hn).1 (by
    rw [← map_pow, ← map_pow, ← map_pow]; exact congrArg _ (hσ ⟨_, hs⟩))
  have distinct {i j} (hij : i < j) (hj : j < n)
      (e : w.valuation (a i * s ^ i) = w.valuation (a j * s ^ j)) : w.valuation (a j * s ^ j) = 0 := by
    by_contra h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
    simp only [map_mul, map_pow] at e h
    refine hmin d (by omega) (by omega) _ (div_mem (a i).2 (a (i + d)).2) ?_
    rw [map_div₀, eq_div_iff (left_ne_zero_of_mul h)]
    exact mul_right_cancel₀ (pow_ne_zero i (w.valuation.ne_zero_iff.2 h0)) (by rw [e, pow_add]; ac_rfl)
  obtain ⟨j, hj, hmax⟩ := (Finset.range n).exists_max_image (fun i => w.valuation (a i * s ^ i))
    (by simpa using hn)
  have key (b : ℕ → X.Ω) (hb : ∀ i, w.valuation (b i) = w.valuation (a i * s ^ i)) :
      w.valuation (∑ i ∈ .range n, b i) = w.valuation (a j * s ^ j) := by
    by_cases hz : w.valuation (a j * s ^ j) = 0
    · exact (w.valuation.map_sum_le fun i hi => (hb i).trans_le (hmax i hi)).antisymm (hz ▸ zero_le)
    refine (w.valuation.map_sum_eq_of_lt hj fun i hi => ?_).trans (hb j)
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    rw [hb, hb]
    refine (hmax i hi.1).lt_of_ne fun e => hz ?_
    rcases Ne.lt_or_gt hi.2 with h | h
    exacts [distinct h (Finset.mem_range.1 hj) e, e ▸ distinct h (Finset.mem_range.1 hi.1) e.symm]
  rw [← apply_mem_smul (σ := σ), smul_inv_smul, ← w.valuation_le_one_iff, ← w.valuation_le_one_iff,
    map_sum, key _ fun i => ?_, key _ fun _ => rfl]
  simp only [map_mul, map_pow, hσs, show σ (a i) = a i from hσ (a i)]

theorem exists_valuation_eq (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hw : w < v) (hn : ¬ p ∣ n)
    (h0 : s ≠ 0) (hs : s ^ n ∈ W) (hfix : ∀ σ ∈ decomposition W w, σ s = s) :
    ∃ h ∈ W, w.valuation s = w.valuation h := by
  classical
  have ex : ∃ d, d ≠ 0 ∧ ∃ h ∈ W, w.valuation s ^ d = w.valuation h :=
    ⟨n, by rintro rfl; simp at hn, _, hs, (map_pow _ _ _).symm⟩
  obtain ⟨d, ⟨hd, h, hh, e⟩, hmin⟩ := Nat.findX ex
  have hs0 := w.valuation.ne_zero_iff.2 h0
  have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero <| by_contra fun hr =>
    hmin _ (Nat.mod_lt n (Nat.pos_of_ne_zero hd)) ⟨hr, _, div_mem hs (pow_mem hh (n / d)), by
      rw [map_div₀, map_pow, map_pow, ← e, ← pow_mul, eq_div_iff (pow_ne_zero _ hs0), ← pow_add,
        Nat.mod_add_div]⟩
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq h (Nat.pos_of_ne_zero hd)
  rw [map_pow, pow_left_inj₀ zero_le zero_le hd] at e
  have hr : r ≠ 0 := w.valuation.ne_zero_iff.1 (e ▸ hs0)
  refine ⟨r, mem_iff_forall_fixed.2 fun σ hσ => ?_, e⟩
  obtain ⟨τ, hτ, hτw⟩ := mem_fibre_iff_smul.1 (smul_mem_fibre_adjoin (w := w) hd hr hh
    (fun i hi hi0 h hh e' => hmin i hi ⟨hi0, h, hh, e ▸ e'⟩) hσ)
  have hD : σ * τ ∈ decomposition W w := mem_decomposition.2
    ⟨mul_mem hσ fun f => hτ ⟨f, W⟮r⟯.algebraMap_mem f⟩, by rw [mul_smul, hτw, smul_inv_smul]⟩
  refine eq_of_div_eq_one (tame_eq hv hw (le_iff_fixingSubgroup_le.1 hW hD.1) hD.2
    (fun h => hn (h.trans hdn)) h0 e.symm (by rw [hfix _ hD, one_mul]) ?_ (one_pow d) ?_)
  · rw [div_mul_cancel₀ _ hr]
    exact congrArg σ (hτ ⟨r, IntermediateField.mem_adjoin_simple_self W r⟩)
  · rw [div_pow, ← map_pow, show σ (r ^ d) = r ^ d from hσ ⟨_, hh⟩, div_self (pow_ne_zero _ hr)]

end Inertia
end MainClauses.AnabelianReciprocity.PadicSection.Excision
