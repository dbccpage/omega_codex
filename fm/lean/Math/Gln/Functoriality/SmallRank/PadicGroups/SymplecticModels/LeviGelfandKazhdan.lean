import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.WhittakerUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.OpenCell
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
theorem dd_ne_zero₂ (a : SymplecticIndex₂ n) : GelfandKazhdan.dd v n a ≠ 0 := left_ne_zero_of_mul_eq_one (diagonalSign_mul_self a)
theorem exists_s {f : SymplecticIndex₂ n → ℤ} (hf : ∀ a, f a.swap = -f a) (mo : ∀ a b, ρ n a ≤ ρ n b → f a ≤ f b) :
    ∃ (s : Sp n (Fv F v)) (ω : Equiv.Perm (SymplecticIndex₂ n)), (∀ a, Sg s a (ω a)) ∧ (∀ a, f (ω a) = -f a) ∧
      ∀ b ∈ BorelUnipotentSp n v, (∀ i j, f i ≠ f j → (s * b * s⁻¹).val i j = 0) →
        s * b * s⁻¹ ∈ BorelUnipotentSp n v ∧ genericCharacterArg 2⁻¹ (s * b * s⁻¹) = genericCharacterArg 2⁻¹ b := by
  obtain ⟨ω, h, sw⟩ := exists_sorting_perm_comm_swap (fun a => -f a) fun a => by rw [hf]
  have hb : ∀ a b, f a = f b → (ρ n (ω a) < ρ n (ω b) ↔ ρ n a < ρ n b) := fun a b e => by simp [h, e]
  have fω : ∀ a, f (ω a) = -f a := fun a => by
    have := congrFun (Tuple.unique_monotone (f := fun x => -f ((ρ n).symm x))
      (σ := (ρ n).symm.trans (ω.symm.trans (ρ n))) (τ := Fin.revPerm) (fun x y l => by
        obtain ⟨a, rfl⟩ := (ω.trans (ρ n)).surjective x
        obtain ⟨b, rfl⟩ := (ω.trans (ρ n)).surjective y
        have := mt (h b a).2 (not_lt.2 l)
        simp only [Function.comp, Equiv.trans_apply, Equiv.symm_apply_apply]; omega) fun x y l => by
        obtain ⟨a, rfl⟩ := (ρ n).surjective x
        obtain ⟨b, rfl⟩ := (ρ n).surjective y
        simpa [← ρ_swap, hf] using mo a b l) (ρ n (ω a))
    simpa [← ρ_swap, hf, eq_comm] using this
  have cen : ∀ a, f a = 0 → ω a = a := fun a e => by
    have m : StrictMono fun x : {x // f ((ρ n).symm x) = 0} =>
        (⟨ρ n (ω ((ρ n).symm x.1)), by simp [fω, x.2]⟩ : {x // f ((ρ n).symm x) = 0}) := fun x y l =>
      (hb _ _ (x.2.trans y.2.symm)).2 (by simpa using l)
    simpa using congrArg Subtype.val (le_antisymm (m.apply_le (x := ⟨ρ n a, by simpa using e⟩)) m.le_apply)
  have co : ∀ a b, f a = f b → (cons (ω a) (ω b) ↔ cons a b) := fun a b e => by
    rw [cons_iff, cons_iff, hb a b e]
    refine and_congr_right fun l => ⟨fun H c x y => ?_, fun H c x y => ?_⟩
    · have := mo _ _ x.le; have := mo _ _ y.le
      exact H _ ((hb a c (by omega)).2 x) ((hb c b (by omega)).2 y)
    · obtain ⟨c, rfl⟩ := ω.surjective c
      have := mo _ _ x.le; have := mo _ _ y.le
      simp only [fω] at *
      exact H _ ((hb a c (by omega)).1 x) ((hb c b (by omega)).1 y)
  let k : SymplecticIndex₂ n → Fv F v := fun a => if 0 < f a then et v a * et v (ω a) else 1
  have k0 : ∀ a, k a * k a = 1 := fun a => by
    have := et_sq (v := v) a; have := et_sq (v := v) (ω a)
    simp only [k]; split_ifs <;> grind
  obtain ⟨s, hs⟩ := exists_mon (v := v) ω sw (fun a => GelfandKazhdan.dd v n a * GelfandKazhdan.dd v n (ω a) * k a) fun a => by
    have := et_swap (v := v) a; have := et_swap (v := v) (ω a)
    have := et_sq (v := v) a; have := et_sq (v := v) (ω a); have := symplecticSign_mul_self₂ (v := v) a
    have e : et v a * et v (ω a) * k a * k a.swap = 1 := by
      simp only [k, hf, sw]
      rcases lt_trichotomy 0 (f a) with c | c | c
      · rw [if_pos c, if_neg (by omega)]; grind
      · rw [if_neg (by omega), if_neg (by omega), cen a c.symm]; grind
      · rw [if_neg (by omega), if_pos (by omega)]; grind
    rw [sw]; unfold et at e; grind
  refine ⟨s, ω, fun a => (hs a).1, fω, fun b hN hL => ?_⟩
  have N' : s * b * s⁻¹ ∈ BorelUnipotentSp n v := mem_borelUnipotentSp.2 fun i j l => by
    by_cases e : f i = f j
    · exact mon_one (fun a => (hs a).1) (mem_borelUnipotentSp.1 hN _ _ (not_lt.1 (mt (hb i j e).1 (not_lt.2 l))))
    · rw [hL i j e, one_apply_ne (by rintro rfl; exact e rfl)]
  refine ⟨N', mul_left_cancel₀ (two_ne_zero) ?_⟩
  rw [two_mul_genericArgument N', two_mul_genericArgument hN, ← Equiv.sum_comp ω fun i => ∑ j, if cons i j then _ * _ * b.val i j else _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp ω fun j => if cons (ω i) j then _ else _]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : f i = f j
  · simp only [co i j e]; split_ifs with c
    · rw [monomial_conj_val fun a => (hs a).1, (hs i).2, (hs j).2, show k j = k i by
        simp only [k, e, et_cons c, et_cons ((co i j e).2 c), neg_mul_neg]]
      have := diagonalSign_mul_self (v := v) i; have := diagonalSign_mul_self (v := v) j; have := diagonalSign_mul_self (v := v) (ω j)
      have := left_ne_zero_of_mul_eq_one (k0 i); have := dd_ne_zero₂ (v := v) j; have := dd_ne_zero₂ (v := v) (ω j)
      field_simp; grind
    · rfl
  · simp [hL i j e, (mon_ne (fun a => (hs a).1) b i j).1 (hL i j e)]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {φ : G →* Sp n (Fv F v)} {ν : Fin n → ℤ}
theorem cη_N {a : Sp n (Fv F v)} (ha : a ∈ BorelUnipotentSp n v) : cη a⁻¹ ∈ BorelUnipotentSp n v ∧ genericCharacterArg 2⁻¹ (cη a⁻¹) = genericCharacterArg 2⁻¹ a := by
  refine ⟨mem_unipotentRadicalSp.2 fun i j e => ?_, by rw [genericArgument_conj_eq_neg, genericCharacterArg_inv _ ha, neg_neg]⟩
  rw [cη_val, mem_unipotentRadicalSp.1 (inv_mem ha) i j e]
  by_cases z : i = j
  · subst z; rw [one_apply_eq, mul_one, et_sq]
  · simp [one_apply_ne z]
theorem exists_gelfandKazhdanData_levi (hc : Continuous χ) (h1 : χ ≠ 1) (hφ : IsClosedEmbedding φ) (hr : ∀ g, g ∈ leviSp v ν ↔ ∃ a, φ a = g)
    (mo : ∀ a b, ρ n a ≤ ρ n b → wtL ν a ≤ wtL ν b) :
    ∃ P τ d S, GelfandKazhdanData P ((BorelUnipotentSp n v).comap φ) τ (fun g => kS χ (φ g)) d S := by
  obtain ⟨s, ω, hs, fω, hN⟩ := exists_s (v := v) (doubledWeight_swap ν) mo
  have eN : localUnipotentRadicalSp v (lB n) = BorelUnipotentSp n v := by rw [BorelUnipotentSp, ← weight_borelCocharacter]
  have sL : ∀ x ∈ leviSp v ν, s * x * s⁻¹ ∈ leviSp v ν := fun x hx => mem_leviSp.2 fun i j e =>
    (mon_ne hs x i j).2 (mem_leviSp.1 hx _ _ (by rw [fω, fω]; omega))
  have cL : ∀ x ∈ leviSp v ν, cη x⁻¹ ∈ leviSp v ν := fun x hx => mem_leviSp.2 fun i j e => by
    rw [cη_val, mem_leviSp.1 (inv_mem hx) i j e]; simp
  have bad : ∀ r ∈ leviSp v ν, ∀ a ∈ BorelUnipotentSp n v, ∀ b ∈ BorelUnipotentSp n v, a * (r * s) = r * s * b →
      a ∈ leviSp v ν ∧ s * b * s⁻¹ ∈ leviSp v ν := fun r hr a ha b hb e => by
    have e' : s * b * s⁻¹ = r⁻¹ * a * r := by rw [mul_assoc r⁻¹, ← mul_inv_cancel_right (a * r) s, mul_assoc a, e]; group
    have lp : ∀ x ∈ leviSp v ν, x ∈ parabolicSp v (-ν) := fun x hx => mem_parabolicSp.2 fun i j l =>
      mem_leviSp.1 hx i j fun c => by rcases i with i | i <;> rcases j with j | j <;> simp [wtL] at l c <;> omega
    have p : r⁻¹ * a * r ∈ parabolicSp v (-ν) := mul_mem (mul_mem (lp _ (inv_mem hr)) (mem_parabolicSp.2 fun i j l =>
      by_contra fun c => by
        have := mo _ _ (rank_le_of_mem_borelUnipotentSp ha c)
        rcases i with i | i <;> rcases j with j | j <;> simp [wtL] at l this <;> omega)) (lp _ hr)
    have q : s * b * s⁻¹ ∈ leviSp v ν := mem_leviSp.2 fun i j c => by_contra fun z => by
      have := mo _ _ (rank_le_of_mem_borelUnipotentSp hb (mt (mon_ne hs b i j).2 z))
      rw [fω, fω] at this
      refine z (mem_parabolicSp.1 (e' ▸ p) i j ?_)
      rcases i with i | i <;> rcases j with j | j <;> simp [wtL] at c this ⊢ <;> omega
    exact ⟨by simpa [e', mul_assoc] using mul_mem (mul_mem hr q) (inv_mem hr), q⟩
  have ts : cη s⁻¹ = s := (weyl_fixed_or_not_relevant_symplectic h1 hs).resolve_right fun ⟨a, ha, b, hb, e, k⟩ => k (by
    have := (hN b hb (mem_leviSp.1 (bad 1 (one_mem _) a ha b hb (by simpa using e)).2)).2
    rw [kS, kS, ← this, ← e, mul_inv_cancel_right])
  choose τ hτ using fun g : G => (hr _).1 (sL _ (cL _ ((hr _).2 ⟨g, rfl⟩)))
  have cc : Continuous (cη : Sp n (Fv F v) → _) := continuous_symplectic_of_entries fun a b => by
    simp only [cη_val]; exact (continuous_const.mul (continuous_symplectic_entry a b)).mul continuous_const
  have := hφ.continuous
  rw [← eN]
  refine ⟨_, τ, exists_gelfandKazhdanData_comap hφ hr ⟨hφ.isInducing.continuous_iff.2 ?_, fun a b => hφ.injective ?_,
    fun a => hφ.injective ?_⟩ ?_ ?_ fun r π hπ => ?_⟩
  · exact ((continuous_const.mul (cc.comp this.inv)).mul continuous_const).congr fun g => (hτ g).symm
  · rw [map_mul, hτ, hτ, hτ, map_mul, _root_.mul_inv_rev, cη_mul]; group
  · have : cη s = s⁻¹ := by rw [← _root_.inv_inj, ← cη_inv, ts, inv_inv]
    rw [hτ, hτ, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, cη_mul, cη_mul, ts, this, ← cη_inv, cη_cη, inv_inv]
    group
  · rw [eN]; have k := character_unipotentRadicalSp (n := n) hc
    exact ⟨k.lc.comp_continuous this, fun a ha b hb => by rw [map_mul]; exact k.mul _ ha _ hb, by simp [kS]⟩
  · rw [eN]; intro a ha
    have := hN _ (cη_N ha).1 (mem_leviSp.1 (sL _ (cL _ ((hr _).2 ⟨a, rfl⟩))))
    exact ⟨by rw [Subgroup.mem_comap, hτ]; exact this.1, by rw [kS, hτ, this.2, (cη_N ha).2, kS]⟩
  · rw [eN]
    refine (weyl_fixed_or_not_relevant_symplectic h1 (r := φ r * s) (π := π.trans ω) fun a => (hπ a).mul (hs _)).imp (fun e => hφ.injective ?_)
      fun ⟨a, ha, b, hb, e, k⟩ => ?_
    · rw [_root_.mul_inv_rev, cη_mul, ts] at e
      rw [hτ, e, mul_inv_cancel_right]
    · obtain ⟨x, y⟩ := bad _ ((hr _).2 ⟨r, rfl⟩) a ha b hb e
      obtain ⟨a', rfl⟩ := (hr _).1 x
      obtain ⟨b', eb⟩ := (hr _).1 y
      have := hN b hb (mem_leviSp.1 y)
      refine ⟨a', ha, b', by rw [Subgroup.mem_comap, eb]; exact this.1, hφ.injective ?_, by rwa [eb, kS, kS, this.2]⟩
      rw [map_mul, map_mul, eb, ← mul_inv_cancel_right (φ a' * φ r) s, mul_assoc (φ a'), e]; group
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals GelfandKazhdan Jac
section abs
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem mod_aut (θ : G ≃* G) (c : Continuous θ) (c' : Continuous θ.symm) (g : G) :
    Measure.modularCharacter (θ g) = Measure.modularCharacter g := by
  let μ : Measure G := Measure.haar
  have := θ.isHaarMeasure_map μ c c'
  have h := Measure.map_right_mul_eq_modularCharacterFun_smul (μ.map θ) (θ g)
  have h2 := congrArg (Measure.map θ) (Measure.map_right_mul_eq_modularCharacterFun_smul μ g)
  rw [Measure.map_map c.measurable (by fun_prop), Measure.map_smul _ c.measurable.aemeasurable] at h2
  rw [Measure.map_map (by fun_prop) c.measurable, show (· * θ g) ∘ θ = θ ∘ (· * g) from funext fun x => by simp,
    h2] at h
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds (1 : G)
  have := congrArg (· K) h
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at this
  exact (ENNReal.coe_inj.1 ((ENNReal.mul_left_inj (Measure.measure_pos_of_mem_nhds _ k2).ne'
    k1.measure_lt_top.ne).1 this)).symm
theorem exists_twisted_functional_extension {N : Subgroup G} (hN : Jac.IsExhaustedByCompactSubgroups N) {κ} (hκ : Chr N κ) {π : Representation ℂ G V} {σ : Representation ℂ G W}
    (hs : Smooth π) (hσ : Smooth σ) (T : V →ₗ[ℂ] W) (hT : Function.Injective T)
    (e : ∀ g x, T (π g x) = σ g (T x)) {l : V →ₗ[ℂ] ℂ} (hl : ∀ u ∈ N, ∀ x, κ u * l (π u x) = l x) :
    ∃ Λ : W →ₗ[ℂ] ℂ, (∀ u ∈ N, ∀ x, κ u * Λ (σ u x) = Λ x) ∧ ∀ x, Λ (T x) = l x := by
  classical
  let S : Set W := {w | ∃ u ∈ N, ∃ η, w = κ u • σ u η - η}
  obtain ⟨Λ, hΛ⟩ : l ∈ LinearMap.range ((Submodule.span ℂ S).mkQ ∘ₗ T).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x h
    obtain ⟨s, hs1, hs2⟩ := Submodule.mem_span_finite_of_mem_span ((Submodule.Quotient.mk_eq_zero _).1 h)
    choose! u hu η hη using hs1
    obtain ⟨J, a, b, c⟩ := hN (s.image u) (by
      rintro _ h; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h; exact hu hw)
    have A : AD π J κ := ⟨hs, b, hκ.mono a⟩
    have A' : AD σ J κ := ⟨hσ, b, hκ.mono a⟩
    have z : av A' (T x) = 0 := (Submodule.span_le (p := LinearMap.ker (av A'))).2 (fun w hw => by
      rw [SetLike.mem_coe, LinearMap.mem_ker, hη hw, map_sub,
        average_smul_action A' (c (Finset.mem_image_of_mem u hw)), sub_self]) hs2
    have z' : T (av A x) = av A' (T x) := GelfandKazhdan.dual_ext fun ℓ => by
      rw [show ℓ (T (av A x)) = _ from linear_av_eq_integral A x (ℓ ∘ₗ T), linear_av_eq_integral]; simp [e]
    rw [← map_average_eq_of_forall A l (y := x) (z := l x) fun j hj => by rw [map_smul, smul_eq_mul, hl j (a hj)],
      hT (z'.trans (z.trans (map_zero T).symm)), map_zero]
  refine ⟨Λ ∘ₗ (Submodule.span ℂ S).mkQ, fun u hu η => ?_, fun x => LinearMap.congr_fun hΛ x⟩
  have : (Submodule.span ℂ S).mkQ (κ u • σ u η - η) = 0 := (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.subset_span ⟨u, hu, η, rfl⟩)
  have := congrArg Λ this
  rwa [map_sub, map_sub, map_smul, map_smul, map_zero, sub_eq_zero, smul_eq_mul] at this
end abs
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {μ : SymplecticIndex₂ n → ℤ}
instance : LocallyCompactSpace ((spD v n).L μ) := locallyCompactSpace_closed_subgroup ((spD v n).L_closed _)
theorem mem_L {g : Sp n (Fv F v)} : g ∈ (spD v n).L μ ↔ ∀ a b, μ a ≠ μ b → g.val a b = 0 := mem_weightLeviGL (g := symplecticToGL g)
theorem isMulRightInvariant_levi (h : μ ∈ (spD v n).Λ) (m : Measure ((spD v n).L μ)) [m.IsHaarMeasure] : m.IsMulRightInvariant := by
  let t : (spD v n).L μ → (spD v n).L μ := fun g => ⟨⟨(g⁻¹).1.valᵀ, SymplecticGroup.transpose_mem (g⁻¹).1.2⟩,
    mem_L.2 fun a b e => mem_L.1 (g⁻¹).2 b a e.symm⟩
  have tm : ∀ a b, t (a * b) = t a * t b := fun a b => Subtype.ext (Subtype.ext (by
    simp only [t, _root_.mul_inv_rev, Subgroup.coe_mul, mul_val, transpose_mul]))
  have tt : ∀ a, t (t a) = a := fun a => by
    have : t a⁻¹ * t a = 1 := by rw [← tm, inv_mul_cancel]; exact Subtype.ext (Subtype.ext (by simp [t]))
    refine Subtype.ext (Subtype.ext ?_)
    simp only [t] at this ⊢
    rw [← eq_inv_of_mul_eq_one_left this]; simp
  have tc : Continuous t := (continuous_symplectic_of_entries fun a b => (continuous_symplectic_entry b a).comp
    (continuous_subtype_val.comp continuous_inv)).subtype_mk _
  let D := (spD v n).levi μ h
  refine right_of_mod m fun g => ?_
  obtain ⟨k, a, ν, b, k', c, rfl⟩ := D.cartan g
  have := mod_aut ⟨⟨t, t, tt, tt⟩, tm⟩ tc tc (D.t ν)
  rw [show (⟨⟨t, t, tt, tt⟩, tm⟩ : _ ≃* _) (D.t ν) = (D.t ν)⁻¹ from Subtype.ext (Subtype.ext (by
    show ((D.t ν)⁻¹).1.valᵀ = _
    rw [← D.t_neg b, show (D.t (-ν)).1.val = (D.φ (D.t (-ν))).val from rfl, D.φ_t (neg_mem b), uniformizerTorus_val,
      diagonal_transpose]))] at this
  rw [map_mul, map_mul, mod_compactOpen D.K_cpt D.K_open a, mod_compactOpen D.K_cpt D.K_open c, one_mul, mul_one]
  refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
  rw [pow_two]; nth_rewrite 1 [← this]; rw [← map_mul, inv_mul_cancel, map_one]
theorem uniq_L (hc : Continuous χ) (h1 : χ ≠ 1) (h : μ ∈ (spD v n).Λ) {w : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)}
    (hw : ∀ a, Sg w a (π a)) (sw : ∀ a, π a.swap = (π a).swap) (mo : ∀ a b, ρ n (π a) ≤ ρ n (π b) → μ a ≤ μ b)
    {σ : Representation ℂ ((spD v n).L μ) W} (hs : Smooth σ) (hi : Irred σ) (cu : ((spD v n).levi μ h).Cusp σ)
    {l l' : W →ₗ[ℂ] ℂ} (hl : ∀ g : (spD v n).L μ, w⁻¹ * g * w ∈ BorelUnipotentSp n v → ∀ y, l (σ g y) = kS χ (w⁻¹ * g.1 * w) * l y)
    (hl' : ∀ g : (spD v n).L μ, w⁻¹ * g * w ∈ BorelUnipotentSp n v → ∀ y, l' (σ g y) = kS χ (w⁻¹ * g.1 * w) * l' y) (h0 : l ≠ 0) :
    ∃ c : ℂ, l' = c • l := by
  let D := (spD v n).levi μ h
  have := hi.1
  obtain ⟨ξ, x1, x2⟩ := D.exists_tw (D.cen_scalar hs hi)
  have hs' := D.smooth_tw x1 hs
  have hc' := D.cusp_tw x1 cu
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal hs' (irr_tw hi) (D.cusp_cpt hs' hc') x2
  let φ : (spD v n).L μ →* Sp n (Fv F v) := (MulAut.conj w⁻¹).toMonoidHom.comp (Subgroup.subtype _)
  have eφ : ∀ g, φ g = w⁻¹ * g * w := fun g => by simp [φ]
  have hμ : ∀ a : SymplecticIndex₂ n, μ a.swap = -μ a := h
  have e : ∀ a, wtL (fun i => μ (π.symm (.inl i))) (π a) = μ a := fun a => by
    rw [symplecticWeight_eq_of_swap (μ := fun a => μ (π.symm a)) fun a => by
      obtain ⟨a, rfl⟩ := π.surjective a; simp [← sw, hμ]]; simp
  obtain ⟨P, τ, d, S, H⟩ := exists_gelfandKazhdanData_levi (φ := φ) (ν := fun i => μ (π.symm (.inl i))) hc h1
    (((Homeomorph.mulLeft w⁻¹).trans (Homeomorph.mulRight w⁻¹⁻¹)).isClosedEmbedding.comp
      ((spD v n).L_closed μ).isClosedEmbedding_subtypeVal) (fun g => ⟨fun a => ⟨⟨w * g * w⁻¹, mem_L.2 fun i j c =>
        (mon_ne hw g i j).2 (mem_leviSp.1 a _ _ (by rwa [e, e]))⟩, by simp [eφ, mul_assoc]⟩, by
      rintro ⟨a, rfl⟩
      refine mem_leviSp.2 fun i j c => ?_
      obtain ⟨i, rfl⟩ := π.surjective i; obtain ⟨j, rfl⟩ := π.surjective j
      rw [← mon_ne hw, eφ]; simpa [mul_assoc] using mem_L.1 a.2 i j (by rwa [e, e] at c)⟩) fun a b => by
    obtain ⟨a, rfl⟩ := π.surjective a; obtain ⟨b, rfl⟩ := π.surjective b
    rw [e, e]; exact mo a b
  have t : ∀ u ∈ (BorelUnipotentSp n v).comap φ, ξ u = 1 := fun u hu => x1 u (D.U_le_G0 (μ := fun a => wtB n (π a))
    (fun a => by show wtB n (π a.swap) = _; rw [sw, borelWeight_swap]) (mem_unipotentRadicalGL.2 fun i j c => by
      have := mon_one hw (mem_unipotentRadicalSp.1 hu _ _ c)
      show u.1.val i j = _
      simpa [eφ, mul_assoc] using this))
  have := isMulRightInvariant_levi h Measure.haar
  exact UnitaryFormData.uniq ⟨fun s a => let ⟨m, _, b⟩ := D.exists_J a; ⟨_, D.J_open m, D.J_cpt m, b⟩,
    D.cusp_adm hs' (irr_tw hi) hc', hp.1, hp.2.1, hp.2.2⟩ H
    (fun u _ => by rw [kS, map_inv₀, ← mul_inv]; simp [Complex.mul_conj, Circle.normSq_coe]) Measure.haar (irr_tw hi)
    (fun u a x => by simp [t u a, hl u (eφ u ▸ a), eφ]) (fun u a x => by simp [t u a, hl' u (eφ u ▸ a), eφ]) h0
theorem exists_cells_parabolicSp (lam : Fin n → ℤ) : ∃ (N : ℕ) (w : Fin N → Sp n (Fv F v)),
    Cells (parabolicSp v lam) (BorelUnipotentSp n v) w ∧ ∀ j, IsSignedPermutation v (w j) := by
  obtain ⟨N, w, a, b, c, d⟩ := order_cells (parabolicSp_closed (v := v) lam) (unipotentRadicalSp_closed (wtB n)) finite_signedPermutations.toFinset ∅
    isOpen_empty (by simp) fun g _ => by
      obtain ⟨w, ⟨π, a⟩, p, hp, q, hq, e⟩ := exists_bruhat_decomposition_leviSp 0 lam (lB n) ⟨g, lev_zero g⟩
      refine ⟨w.1, finite_signedPermutations.mem_toFinset.2 ⟨π, a⟩, WhittakerFunctionals.mem_doubleCoset_iff_exists_mul.2 ⟨p.1 * (w.1 * pj (lB n) q.1 * w.1⁻¹),
        mul_mem hp (mem_parabolicSp.2 fun i j l => (mon_ne (fun a' => (a a').2) _ i j).2 (mem_leviSp.1 (leviProjection_mem_leviSp hq) _ _ (by
          rw [weight_borelCocharacter]; exact borelWeight_injective.ne (π.injective.ne (by rintro rfl; simp at l))))),
        (pj (lB n) q.1)⁻¹ * q.1, by rw [← weight_borelCocharacter]; exact pj_inv_mul_mem_uSp hq, ?_⟩⟩
      rw [show g = p.1 * w.1 * q.1 from congrArg Subtype.val e]; group
  exact ⟨N, w, ⟨b, fun g => c g (by simp), fun j => by simpa [OO] using d j⟩,
    fun j => finite_signedPermutations.mem_toFinset.1 (a j).1⟩
theorem good_bad (h1 : χ ≠ 1) (hμ : ∀ a : SymplecticIndex₂ n, μ a.swap = -μ a) {w x : Sp n (Fv F v)} {π : Equiv.Perm (SymplecticIndex₂ n)}
    (hw : ∀ a, Sg w a (π a)) (mo : ∀ a b, ρ n (π a) ≤ ρ n (π b) → μ a ≤ μ b) (hx : IsSignedPermutation v x) :
    (∀ i j, μ i < μ j → (x * w⁻¹).val i j = 0) ∨ ∃ r ∈ BorelUnipotentSp n v, Rad μ (x * r * x⁻¹).val ∧ χ (genericCharacterArg 2⁻¹ r) ≠ 1 := by
  obtain ⟨ω, ε, sp⟩ := SPerm.sp hx
  have hx : ∀ a, Sg x a (ω a) := fun a b e => (sp.2 a b).trans (if_neg e)
  by_cases H : ∃ a b, cons (ω a) (ω b) ∧ μ b < μ a
  · obtain ⟨a, b, c, l⟩ := H
    obtain ⟨t, ht⟩ : ∃ c, χ c ≠ 1 := by
      by_contra h; push Not at h; exact h1 (DFunLike.ext _ _ h)
    have lt := (cons_iff.1 c).1
    have ne : ω a ≠ ω b := fun e => lt.ne (by rw [e])
    refine .inr ⟨rtE ne (GelfandKazhdan.dd v n (ω a) * GelfandKazhdan.dd v n (ω b) * t), rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 lt) _,
      fun i j e => mon_one hx ?_, ?_⟩
    · rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero]
      · simp only [← sp.swap, EmbeddingLike.apply_eq_iff_eq]; rintro ⟨rfl, rfl⟩; simp only [hμ] at e; omega
      · simp only [EmbeddingLike.apply_eq_iff_eq]; rintro ⟨rfl, rfl⟩; omega
    · rwa [genericArgument_rootElement ne lt, if_pos (show _ = _ from c), ← mul_assoc, mul_mul_mul_comm, diagonalSign_mul_self, diagonalSign_mul_self, one_mul, one_mul]
  · push Not at H
    have := Tuple.unique_monotone (f := fun x => μ ((ρ n).symm x))
      (σ := (ρ n).symm.trans (ω.symm.trans (ρ n))) (τ := (ρ n).symm.trans (π.symm.trans (ρ n)))
      ((monotone_iff_forall_covBy _).2 fun x y l => by
        obtain ⟨a, rfl⟩ := (ω.trans (ρ n)).surjective x
        obtain ⟨b, rfl⟩ := (ω.trans (ρ n)).surjective y
        simpa using H a b (Nat.covBy_iff_add_one_eq.1 (Fin.covBy_iff.1 l)).symm) fun x y l => by
        obtain ⟨a, rfl⟩ := (π.trans (ρ n)).surjective x
        obtain ⟨b, rfl⟩ := (π.trans (ρ n)).surjective y
        simpa using mo a b l
    refine .inl fun i j l => ((hx i).mul (c := π.symm (ω i)) (by simpa using (hw (π.symm (ω i))).inv)) j ?_
    rintro rfl
    have := congrFun this (ρ n (ω i))
    simp at this; omega
theorem whittaker_functional_unique_Sp (hc : Continuous χ) (h1 : χ ≠ 1) {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π) (hi : Irred π)
    {l l' : V →ₗ[ℂ] ℂ} (hl : ∀ u ∈ BorelUnipotentSp n v, ∀ y, l (π u y) = kS χ u * l y)
    (hl' : ∀ u ∈ BorelUnipotentSp n v, ∀ y, l' (π u y) = kS χ u * l' y) (h0 : l ≠ 0) : ∃ c : ℂ, l' = c • l := by
  obtain ⟨μ, h, B, hB, s1, s2, s3, s4⟩ := (spD v n).exists_supp hs hi
  have q0 : Function.Surjective (B.mkQ ∘ₗ (LB.cv π ((spD v n).U μ)).mkQ) :=
    B.mkQ_surjective.comp (Submodule.mkQ_surjective _)
  generalize B.mkQ ∘ₗ (LB.cv π ((spD v n).U μ)).mkQ = q at s4 q0
  generalize quo _ B hB = σ at s1 s2 s3 s4
  have hμ : ∀ a : SymplecticIndex₂ n, μ a.swap = -μ a := h
  obtain ⟨lam, rfl⟩ : ∃ lam, wtL lam = μ := ⟨_, symplecticWeight_eq_of_swap hμ⟩
  obtain ⟨ω, o1, sw⟩ := exists_sorting_perm_comm_swap _ hμ
  have mo : ∀ a b, ρ n (ω a) ≤ ρ n (ω b) → wtL lam a ≤ wtL lam b := fun a b e =>
    not_lt.1 fun c => not_lt.2 e ((o1 b a).2 (.inl c))
  obtain ⟨w, hw⟩ := exists_mon (v := v) ω sw (Sum.elim (fun _ => 1) fun i => sg _ (ω (.inl i))) (by
    rintro (a | a)
    · simpa [show sg (Fv F v) (.inl a : SymplecticIndex₂ n) = 1 from rfl] using WhittakerFunctionals.symplecticSign_mul_self₂ (v := v) (ω (.inl a))
    · rw [show ω (.inr a) = _ from sw (.inl a), GelfandKazhdan.symplecticSign_swap₂]
      simpa [show sg (Fv F v) (.inr a : SymplecticIndex₂ n) = -1 from rfl] using WhittakerFunctionals.symplecticSign_mul_self₂ (v := v) (ω (.inl a)))
  replace hw := fun a => (hw a).1
  let pr : parabolicSp v lam →* (spD v n).L (wtL lam) :=
    { toFun := fun p => ⟨pj lam p.1, mem_L.2 (mem_leviSp.1 (leviProjection_mem_leviSp p.2))⟩
      map_one' := Subtype.ext leviProjection_one
      map_mul' := fun p q => Subtype.ext (leviProjection_mul p.2 q.2) }
  let E : Representation ℂ (parabolicSp v lam) _ := σ.comp pr
  have hE : Smooth E := smooth_comp s1 _ ((continuousOn_iff_continuous_domRestrict.1 continuousOn_leviProjection).subtype_mk _)
  have cV : IsClosed (BorelUnipotentSp n v : Set (Sp n (Fv F v))) := unipotentRadicalSp_closed _
  have ex := exh (φ := MonoidHom.id (Sp n (Fv F v))) IsClosedEmbedding.id (lB n)
  rw [show (localUnipotentRadicalSp v (lB n)).comap (MonoidHom.id _) = BorelUnipotentSp n v by rw [BorelUnipotentSp, ← weight_borelCocharacter]; rfl] at ex
  have hBig := big_of cV ex
  obtain ⟨κ, hκ, eκ⟩ : ∃ κ, Ch (BorelUnipotentSp n v) κ ∧ ∀ a ∈ BorelUnipotentSp n v, κ a = χ (genericCharacterArg 2⁻¹ a) := by
    obtain ⟨m, hm⟩ := exists_Kvc ((((char_lc hc).comp_continuous (continuous_genericCharacterArg 2⁻¹)).eventually_eq (1 : Sp n (Fv F v))))
    exact exists_smoothCharacter_extension _ (fun a ha b hb => by rw [genericCharacterArg_mul _ ha hb, AddChar.map_add_eq_mul, Circle.coe_mul])
      _ (Kvc_open m) fun a _ ha => by simpa using hm _ ha
  have kk : ∀ a ∈ BorelUnipotentSp n v, ∀ x y : ℂ, κ a * x = y ↔ x = kS χ a * y := fun a ha x y => by
    rw [eκ a ha, kS, eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _)]
  obtain ⟨N, x, C, mw⟩ := exists_cells_parabolicSp (v := v) lam
  obtain ⟨j0, e0⟩ := C.cov w
  have cW : IsClosed ((BorelUnipotentSp n v ⊓ Pw (parabolicSp v lam) w : Subgroup _) : Set (Sp n (Fv F v))) :=
    cV.inter ((parabolicSp_closed lam).preimage (f := fun x => w * x * w⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hBig
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (hBig.sub cW inf_le_left)
  have S : Setup (parabolicSp v lam) (BorelUnipotentSp n v) ν ν₁ κ (Function.update x j0 w) j0 :=
    ⟨hBig, hν, by simpa using hν₁, hκ, parabolicSp_closed _, cV, C.congr fun j => by
      by_cases e : j = j0
      · subst e; simpa using e0
      · rw [Function.update_of_ne e]; exact self_mem_doubleCoset₂ _⟩
  have hb : ∀ j ≠ j0, Bad (BorelUnipotentSp n v) κ E (Function.update x j0 w j) := fun j hj => by
    rw [Function.update_of_ne hj]
    rcases good_bad h1 hμ hw mo (mw j) with h | ⟨r, hr, a, b⟩
    · refine (C.ne j j0 hj ?_).elim
      rw [← doubleCoset_eq_of_mem₂ e0]; exact mem_Z.2 ⟨_, mem_parabolicSp.2 h, 1, one_mem _, by simp⟩
    · exact ⟨r, hr, uSp_le _ (mem_uSp.2 a), by
        rw [show E _ = σ 1 from congrArg σ (Subtype.ext (pj_eq_one_of_mem_uSp (g := x j * r * (x j)⁻¹) (mem_uSp.2 a))), map_one],
        by rw [eκ r hr]; simpa [Circle.coe_eq_one] using b⟩
  have qp : ∀ (p : parabolicSp v lam) y, q (π p y) = E p (q y) := fun p y => by
    rw [← mul_inv_cancel_left (pj lam p.1) p.1, LB.pi_mul]
    exact (s4.1 (pr p) _).trans (congrArg _ (s4.2 _ (mem_unipotentRadicalGL.2 (mem_uSp.1 (pj_inv_mul_mem_uSp p.2))) y))
  have ri : IsRightInvariantSpace (compactInductionSubmodule E Set.univ) := fun g f hf => rt_mem_compactInductionSubmodule hf fun _ _ => trivial
  let T : V →ₗ[ℂ] compactInductionSubmodule E Set.univ :=
    { toFun := fun y => ⟨fun g => q (π g y), smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 hs y).mono fun k e => funext fun g => by
          simp only [rt, LB.pi_mul, e]), fun p g => by beta_reduce; rw [LB.pi_mul, qp], ⟨Kv n v, isCompact_integralSp, fun g _ => by
          obtain ⟨p, k, a, b, rfl⟩ := (spD v n).iwa _ h g
          exact Set.mul_mem_mul (mem_parabolicSp.2 a) (symplecticToGL_K.1 b)⟩, fun _ _ => trivial⟩
      map_add' := fun a b => Subtype.ext (funext fun g => by simp)
      map_smul' := fun a b => Subtype.ext (funext fun g => by simp) }
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun y e => by
    have := s2.1
    obtain ⟨z, hz⟩ := exists_ne (0 : _ ⧸ B)
    obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one ℂ hz
    obtain ⟨z, rfl⟩ := q0 z
    exact irr_zero hi (l := m ∘ₗ q) (fun c => by simpa [hm] using LinearMap.congr_fun c z) fun g => by
      simp [show q (π g y) = 0 from congrFun (congrArg Subtype.val e) g]
  have ext : ∀ l : V →ₗ[ℂ] ℂ, (∀ u ∈ BorelUnipotentSp n v, ∀ y, l (π u y) = kS χ u * l y) → ∃ L : (Sp n (Fv F v) → _ ⧸ B) →ₗ[ℂ] ℂ,
      (∀ u ∈ BorelUnipotentSp n v, ∀ f ∈ compactInductionSubmodule E Set.univ, κ u * L (rt u f) = L f) ∧ ∀ y, L (T y).1 = l y := fun l hl => by
    obtain ⟨Λ, a, b⟩ := exists_twisted_functional_extension (fun S hS => ex S S.finite_toSet.isCompact hS) ⟨hκ.lc, hκ.mul, hκ.one⟩ hs
      (rep_smooth ri fun f hf => hf.1) T inj (fun g y => Subtype.ext (funext fun a => by
        show q _ = q _; rw [LB.pi_mul])) fun u hu y => (kk u hu _ _).2 (hl u hu y)
    obtain ⟨L, rfl⟩ := LinearMap.exists_extend Λ
    exact ⟨L, fun u hu f hf => a u hu ⟨f, hf⟩, b⟩
  obtain ⟨L, a, b⟩ := ext l hl
  obtain ⟨L', a', b'⟩ := ext l' hl'
  have tw : ∀ ℓ, TW (BorelUnipotentSp n v) κ E (Function.update x j0 w j0) ℓ → ∀ g : (spD v n).L (wtL lam),
      w⁻¹ * g.1 * w ∈ BorelUnipotentSp n v → ∀ y, ℓ (σ g y) = kS χ (w⁻¹ * g.1 * w) * ℓ y := fun ℓ H g hg y => by
    have gl := mem_leviSp.2 (mem_L.1 g.2)
    rw [Function.update_self] at H
    have := H _ hg (by simpa [mul_assoc] using leviSp_le _ gl) y
    rwa [kk _ hg, show E _ = σ g from congrArg σ (Subtype.ext (by simpa [pr, mul_assoc] using pj_eq_self_of_mem_leviSp gl))] at this
  by_cases z : ∃ lam, lam ≠ 0 ∧ TW (BorelUnipotentSp n v) κ E (Function.update x j0 w j0) lam
  · obtain ⟨ℓ, z0, z⟩ := z
    obtain ⟨Λ, hΛ⟩ := exists_Lam (P := parabolicSp v lam) (ν₁ := ν₁) hBig hν hκ (Function.update x j0 w j0) ℓ
    have M := (S.main hb hE small_symplectic z z0 (fun ℓ' z' => uniq_L hc h1 h hw sw mo s1 s2 s3 (tw _ z) (tw _ z') z0) hΛ).2.2
    obtain ⟨c, e⟩ := M L a
    obtain ⟨c', e'⟩ := M L' a'
    have : c ≠ 0 := fun k => h0 (LinearMap.ext fun y => by rw [← b, e _ (T y).2, k]; simp)
    exact ⟨c' / c, LinearMap.ext fun y => by
      rw [LinearMap.smul_apply, ← b, ← b', e _ (T y).2, e' _ (T y).2, smul_eq_mul]; field_simp⟩
  · refine (h0 (LinearMap.ext fun y => ?_)).elim
    have := S.uniq hb hE (lam := 0) (fun ℓ k => ⟨0, by_contra fun c => z ⟨ℓ, by simpa using c, k⟩⟩) (T y).2
      ((ev_mem hBig (one_mem _)).mono fun _ _ _ => by simp [WhittakerFunctionals.TwistedAverage])
    rw [← b]
    exact (Submodule.span_le (p := LinearMap.ker L)).2 (by
      rintro _ ⟨u, hu, f, hf, rfl⟩; simp [a u hu f hf]) this
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
