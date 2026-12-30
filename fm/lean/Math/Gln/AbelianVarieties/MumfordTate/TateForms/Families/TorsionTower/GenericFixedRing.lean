import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelInvertible
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.IntegrallyClosed

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem gen_pt {𝔉 : Families} (h : Φ.Fam l) (S : Subring (BaseFunction Φ)) (hS : S ≤ AnalyticFunctionRing h) [Countable S] : ∃ τ : Φ.T, ∀ f ∈ S, f τ = 0 → f = 0 := by
  classical
  haveI : LocallyCompactSpace Φ.T := h.dom.1.locallyCompactSpace
  haveI : Nonempty Φ.T := h.dom.2.1.nonempty.to_subtype
  have hA : ∀ f : S, IsAnalyticOnBase Φ f.1 := fun f => hS f.2
  have hc : ∀ f : S, Continuous f.1 := fun f => by
    have h2 : Continuous (Φ.T.restrict (ext Φ f.1)) := continuousOn_iff_continuous_restrict.1 (hA f).continuousOn
    convert h2 using 1
    funext τ; exact (ext_apply f.1 τ).symm
  have hz : ∀ f : S, f.1 ≠ 0 → Dense {τ : Φ.T | f.1 τ ≠ 0} := fun f hf => by
    rw [dense_iff_inter_open]
    rintro V hV ⟨τ₀, hτ₀⟩
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    apply hf
    have hev : ext Φ f.1 =ᶠ[nhds τ₀.1] 0 := by
      filter_upwards [(hW.inter h.dom.1).mem_nhds ⟨hτ₀, τ₀.2⟩] with x hx
      have hn : (⟨x, hx.2⟩ : Φ.T) ∉ {τ : Φ.T | f.1 τ ≠ 0} := fun hm =>
        (Set.eq_empty_iff_forall_notMem.1 hE) ⟨x, hx.2⟩ ⟨hx.1, hm⟩
      simp only [Set.mem_setOf_eq, not_not] at hn
      rw [Pi.zero_apply, ← hn]; exact ext_apply f.1 ⟨x, hx.2⟩
    have h0 := (hA f).eqOn_zero_of_preconnected_of_eventuallyEq_zero h.dom.2.1.isPreconnected τ₀.2 hev
    funext τ; rw [← ext_apply f.1 τ]; exact h0 τ.2
  let U : S → Set Φ.T := fun f => {τ | f.1 τ ≠ 0} ∪ {_τ | f.1 = 0}
  have hUo : ∀ f, IsOpen (U f) := fun f =>
    (isOpen_ne_fun (hc f) continuous_const).union (by by_cases hf : f.1 = 0 <;> simp [hf])
  have hUd : ∀ f, Dense (U f) := fun f => by
    by_cases hf : f.1 = 0
    · rw [show U f = Set.univ from Set.eq_univ_of_forall fun _ => Or.inr hf]; exact dense_univ
    · exact (hz f hf).mono Set.subset_union_left
  obtain ⟨τ, hτ⟩ := (dense_iInter_of_isOpen hUo hUd).nonempty
  refine ⟨τ, fun f hf h0 => ?_⟩
  rcases Set.mem_iInter.1 hτ ⟨f, hf⟩ with h1 | h1
  · exact absurd h0 h1
  · exact h1

theorem levelRing_le_analyticFunctionRing (h : Φ.Fam l) : LevelRing Φ K N ≤ AnalyticFunctionRing h := by
  refine Subring.closure_le.2 ?_
  rintro f (hf | rfl | ⟨m, i, rfl⟩)
  · exact regularSubring_le_analyticSubring h hf
  · exact const_mem_analyticSubring h (ee (1 / N))
  · exact thetaJet_mem_analytic h m i 0

theorem countable_subring_closure {R : Type} [CommRing R] {s : Set R} (hs : s.Countable) :
    ((Subring.closure s : Subring R) : Set R).Countable := by
  haveI := hs.to_subtype
  have hle : Subring.closure s ≤ (FreeCommRing.lift (fun x : s => (x : R))).range :=
    Subring.closure_le.2 fun x hx => ⟨FreeCommRing.of ⟨x, hx⟩, by simp⟩
  refine (Set.countable_range (FreeCommRing.lift (fun x : s => (x : R)))).mono fun y hy => ?_
  obtain ⟨z, hz⟩ := hle hy
  exact ⟨z, hz⟩

theorem levelRing_countable {𝔉 : Families} (h : Std Φ K l) : Countable (LevelRing Φ K N) := by
  haveI : FiniteDimensional ℚ K := h.fin
  have hK : (K : Set ℂ).Countable := by
    haveI : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
    exact Set.countable_coe_iff.1 this
  have hOb : ((IntegersAwayFrom₂ K 1 : Subring ℂ) : Set ℂ).Countable := hK.mono fun x hx => (mem_localizedIntegers_one_iff.1 hx).1
  have hPol : ((Pol Φ K : Subring (BaseFunction Φ)) : Set (BaseFunction Φ)).Countable := by
    refine countable_subring_closure (Set.Countable.union ?_ (Set.countable_range _))
    refine (hOb.image fun c => (fun _ : Φ.T => c)).mono ?_
    rintro f ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  have hReg : ((RegK Φ K : Subring (BaseFunction Φ)) : Set (BaseFunction Φ)).Countable :=
    countable_subring_closure (hPol.union (((Set.countable_singleton _).insert _).insert _))
  have hD : {f | ∃ m i, f = dz Φ N m i 0}.Countable := by
    refine (Set.countable_range (fun p : (Fin (g + g) → ℤ) × Φ.ι => dz Φ N p.1 p.2 0)).mono ?_
    rintro f ⟨m, i, rfl⟩; exact ⟨(m, i), rfl⟩
  exact (countable_subring_closure (hReg.union (hD.insert _))).to_subtype

theorem fixes_pointField_of_fixes_regular_values (h : Std Φ K l) (τ : Φ.T) (σ : ℂ ≃+* ℂ) (hσ : ∀ f ∈ RegK Φ K, σ (f τ) = f τ) :
    ∀ z ∈ Φ.fld τ, σ z = z := by
  let F : IntermediateField ℚ ℂ := (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)).toIntermediateField
    (fun q => by simp [RingHom.eqLocusField])
  have hF : ∀ z, z ∈ F ↔ σ z = z := fun z => Iff.rfl
  have hO : ∀ c ∈ IntegersAwayFrom₂ K 1, σ c = c := fun c hc =>
    hσ (fun _ => c) (pol_le (Subring.subset_closure (.inl ⟨c, hc, rfl⟩)))
  haveI : FiniteDimensional ℚ K := h.fin
  have hK : ∀ x ∈ K, σ x = x := fun x hx => by
    have hQ : IsAlgebraic ℚ x := by
      have := (Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x, hx⟩ : K)).map K.val
      exact this.isAlgebraic
    haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    obtain ⟨y, hy0, hy⟩ := (hQ.restrictScalars ℤ).exists_integral_multiple
    have hmem : y • x ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨by rw [zsmul_eq_mul]; exact mul_mem (intCast_mem K y) hx, hy⟩
    have := hO _ hmem
    rw [zsmul_eq_mul, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 hy0) this
  have hle : Φ.fld τ ≤ F := by
    refine sup_le (fun x hx => hK x (h.le hx)) (IntermediateField.adjoin_le_iff.2 ?_)
    refine Set.insert_subset_iff.2 ⟨?_, Set.range_subset_iff.2 fun i => ?_⟩
    · exact hσ (fun τ : Φ.T => Φ.a τ) (Subring.subset_closure (.inr (Set.mem_insert _ _)))
    · exact hσ (yy Φ i) (pol_le (Subring.subset_closure (.inr ⟨i, rfl⟩)))
  exact fun z hz => hle hz

theorem flatTheta_apply_zero (i : Φ.ι) (x) (y) : Φ.Ψ i x y 0 =
    exp (-(1 / 2) * ((Φ.η y *ᵥ x) ⬝ᵥ (Φ.P y *ᵥ x))) * Φ.θ i y (Φ.P y *ᵥ x) := by
  simp only [Raw.Ψ, add_zero, dotProduct_smul, smul_eq_mul]
  congr 2; ring

theorem exp_symplecticForm_eq_rootOfUnity_zpow {k : ℕ} (E : Matrix (Fin k) (Fin k) ℤ) (m m' : Fin k → ℤ) :
    exp (2 * Real.pi * I * IntMatrixBilinearForm E (rq N m) (zc m')) = ee (1 / N) ^ (∑ i, ∑ j, m i * E i j * m' j) := by
  rw [ee, ← Complex.exp_int_mul]
  congr 1
  simp only [IntMatrixBilinearForm, rq, zc]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem isPrimitiveRoot_exp_one_div (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / N)) N := by
  have := Complex.isPrimitiveRoot_exp N hN
  convert this using 2
  rw [ee]; push_cast; ring

theorem law_at (h : Std Φ K l) (hN : N ≠ 0) (τ : Φ.T) (σ : ℂ ≃+* ℂ) (hσ : ∀ f ∈ RegK Φ K, σ (f τ) = f τ) :
    ∃ (U : Mx g ℤ) (e : ℕ), (∀ m i, σ (dz Φ N m i 0 τ) = dz Φ N (U *ᵥ m) i 0 τ) ∧ σ (ee (1 / N)) = ee (1 / N) ^ e ∧
      (U.map (↑) : Mx g (ZMod N))ᵀ * Φ.E.map (↑) * U.map (↑) = (e : ZMod N) • Φ.E.map (↑) := by
  haveI : NeZero N := ⟨hN⟩
  have hfix := fixes_pointField_of_fixes_regular_values h τ σ hσ
  obtain ⟨Θ, -, hΘE, hΘP, hΘη, hΘθ⟩ := h.fam.klein τ τ.2
  obtain ⟨U, -, h1, h2⟩ := Θ.law σ hfix N hN
  have hζ := isPrimitiveRoot_exp_one_div (N := N) hN
  obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ (ee (1 / N))) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨U, e, fun m i => ?_, he.symm, ?_⟩
  · rw [thetaJet_zero, thetaJet_zero]
    simp only [Raw.Y]
    rw [flatTheta_apply_zero, flatTheta_apply_zero]
    have key := h1 (8 • m) i
    simp only [hΘη, hΘP, hΘθ] at key
    rw [key, Matrix.mulVec_smul]
  · have hm : (Uᵀ * Φ.E * U).map (Int.castRingHom (ZMod N)) =
        (U.map (Int.castRingHom (ZMod N)))ᵀ * Φ.E.map (Int.castRingHom (ZMod N)) * U.map (Int.castRingHom (ZMod N)) := by
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    simp only [Int.coe_castRingHom] at hm
    rw [← hm]
    ext s t
    have key := h2 (Pi.single s 1) (Pi.single t 1)
    rw [hΘE, exp_symplecticForm_eq_rootOfUnity_zpow, exp_symplecticForm_eq_rootOfUnity_zpow, map_zpow₀, ← he, ← zpow_natCast, ← _root_.zpow_mul] at key
    have hA : ∑ i, ∑ j, (Pi.single s 1 : Fin (g + g) → ℤ) i * Φ.E i j * (Pi.single t 1 : Fin (g + g) → ℤ) j = Φ.E s t := by
      simp [Pi.single_apply]
    have hB : ∑ i, ∑ j, (U *ᵥ Pi.single s 1) i * Φ.E i j * (U *ᵥ Pi.single t 1) j = (Uᵀ * Φ.E * U) s t := by
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hA, hB] at key
    have hne : ee (1 / N) ≠ 0 := hζ.ne_zero hN
    have hd : (N : ℤ) ∣ (Uᵀ * Φ.E * U) s t - (e : ℤ) * Φ.E s t := by
      rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hne, ← key, div_self (zpow_ne_zero _ hne)]
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← sub_eq_zero]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).2 hd
    push_cast at this
    exact this

theorem exists_levelRing_value_eq_conj (h : Std Φ K l) (hN : N ≠ 0) (τ : Φ.T) (σ : ℂ ≃+* ℂ) (hσ : ∀ f ∈ RegK Φ K, σ (f τ) = f τ) :
    ∀ f ∈ LevelRing Φ K N, ∃ f' ∈ LevelRing Φ K N, f' τ = σ (f τ) := by
  obtain ⟨U, e, h1, h2, -⟩ := law_at h hN τ σ hσ
  intro f hf
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | rfl | ⟨m, i, rfl⟩
    · exact ⟨x, regularRing_le_levelRing Φ K N hx, (hσ x hx).symm⟩
    · exact ⟨ze Φ N ^ e, pow_mem (rootOfUnity_mem_levelRing Φ K N) _, by simp only [Pi.pow_apply, ze]; exact h2.symm⟩
    · exact ⟨dz Φ N (U *ᵥ m) i 0, thetaJet_zero_mem_levelRing Φ K N _ _, (h1 m i).symm⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', by simp [ex, ey]⟩
  | neg x _ hx =>
    obtain ⟨x', hx', ex⟩ := hx
    exact ⟨-x', neg_mem hx', by simp [ex]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', ex⟩ := hx
    obtain ⟨y', hy', ey⟩ := hy
    exact ⟨x' * y', mul_mem hx' hy', by simp [ex, ey]⟩

theorem lift_aut (h : Std Φ K l) (hN : N ≠ 0) (τ : Φ.T) (hτ : ∀ f ∈ LevelRing Φ K N, f τ = 0 → f = 0) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ f ∈ RegK Φ K, σ (f τ) = f τ) : ∃ s : LevelRing Φ K N ≃+* LevelRing Φ K N, Over Φ K s ∧ ∀ f, (s f).1 τ = σ (f.1 τ) := by
  have inj : ∀ f g : LevelRing Φ K N, f.1 τ = g.1 τ → f = g := fun f g e => by
    have := hτ (f - g).1 (f - g).2 (by simp [e])
    exact sub_eq_zero.1 (Subtype.ext this)
  have hσ' : ∀ f ∈ RegK Φ K, σ.symm (f τ) = f τ := fun f hf => σ.symm_apply_eq.2 (hσ f hf).symm
  obtain ⟨φ, φe⟩ : ∃ φ : LevelRing Φ K N → LevelRing Φ K N, ∀ f, (φ f).1 τ = σ (f.1 τ) := by
    choose F hF hFe using exists_levelRing_value_eq_conj h hN τ σ hσ
    exact ⟨fun f => ⟨F f.1 f.2, hF _ _⟩, fun f => hFe _ _⟩
  obtain ⟨ψ, ψe⟩ : ∃ ψ : LevelRing Φ K N → LevelRing Φ K N, ∀ f, (ψ f).1 τ = σ.symm (f.1 τ) := by
    choose F hF hFe using exists_levelRing_value_eq_conj h hN τ σ.symm hσ'
    exact ⟨fun f => ⟨F f.1 f.2, hF _ _⟩, fun f => hFe _ _⟩
  let eqv : LevelRing Φ K N ≃ LevelRing Φ K N := ⟨φ, ψ, fun f => inj _ _ (by rw [ψe, φe, σ.symm_apply_apply]),
    fun f => inj _ _ (by rw [φe, ψe, σ.apply_symm_apply])⟩
  have hmul : ∀ f g, eqv (f * g) = eqv f * eqv g := fun f g => inj _ _ (by
    show (φ (f * g)).1 τ = (φ f * φ g).1 τ
    rw [φe]; simp only [Subring.coe_mul, Pi.mul_apply, map_mul]; rw [φe, φe])
  have hadd : ∀ f g, eqv (f + g) = eqv f + eqv g := fun f g => inj _ _ (by
    show (φ (f + g)).1 τ = (φ f + φ g).1 τ
    rw [φe]; simp only [Subring.coe_add, Pi.add_apply, map_add]; rw [φe, φe])
  refine ⟨RingEquiv.mk eqv hmul hadd, fun f hf => inj _ _ ?_, fun f => φe f⟩
  show (φ f).1 τ = f.1 τ
  rw [φe, hσ _ hf]

theorem levelRing_aut_symplectic_similitude_law (h : Std Φ K l) (hN : N ≠ 0) (s : LevelRing Φ K N ≃+* LevelRing Φ K N) (hs : Over Φ K s) :
    ∃ (U : Mx g ℤ) (e : ℕ), (∀ m i, (s ⟨_, thetaJet_zero_mem_levelRing Φ K N m i⟩).1 = dz Φ N (U *ᵥ m) i 0) ∧ (s ⟨_, rootOfUnity_mem_levelRing Φ K N⟩).1 = ze Φ N ^ e ∧
      (U.map (↑) : Mx g (ZMod N))ᵀ * Φ.E.map (↑) * U.map (↑) = (e : ZMod N) • Φ.E.map (↑) := by
  haveI := levelRing_countable (N := N) h
  obtain ⟨τ, hτ⟩ := gen_pt h.fam (LevelRing Φ K N) (levelRing_le_analyticFunctionRing h.fam)
  haveI : IsDomain (LevelRing Φ K N) := isDomain_of_le_analyticSubring h.fam (levelRing_le_analyticFunctionRing h.fam)
  let ev : LevelRing Φ K N →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (LevelRing Φ K N).subtype
  have hev : ∀ x, ev x = x.1 τ := fun _ => rfl
  have inj : Function.Injective ev := fun f g e => by
    have := hτ (f - g).1 (f - g).2 (by show f.1 τ - g.1 τ = 0; rw [← hev, ← hev, e, sub_self])
    exact sub_eq_zero.1 (Subtype.ext this)
  obtain ⟨σ, hσ⟩ := aut_dom ev (ev.comp s.toRingHom) inj (inj.comp s.injective)
  have hσs : ∀ x, (s x).1 τ = σ (x.1 τ) := fun x => (hσ x).symm
  have hσR : ∀ f ∈ RegK Φ K, σ (f τ) = f τ := fun f hf => by
    have := hσs ⟨f, regularRing_le_levelRing Φ K N hf⟩
    rw [hs _ hf] at this
    exact this.symm
  obtain ⟨U, e, h1, h2, h3⟩ := law_at h hN τ σ hσR
  refine ⟨U, e, fun m i => ?_, ?_, h3⟩
  · have e1 : s ⟨_, thetaJet_zero_mem_levelRing Φ K N m i⟩ = ⟨_, thetaJet_zero_mem_levelRing Φ K N (U *ᵥ m) i⟩ := inj (by
      rw [hev, hev, hσs]; exact h1 m i)
    rw [e1]
  · have e1 : s ⟨_, rootOfUnity_mem_levelRing Φ K N⟩ = ⟨_, rootOfUnity_mem_levelRing Φ K N⟩ ^ e := inj (by
      rw [hev, hev, hσs, SubmonoidClass.coe_pow, Pi.pow_apply]; exact h2)
    rw [e1, SubmonoidClass.coe_pow]

theorem mem_regular_of_isIntegral_of_fixed (h : Std Φ K l) (hN : N ≠ 0) (f : LevelRing Φ K N) (hf : IsIntegral (RegK Φ K) f.1)
    (e : ∀ s : LevelRing Φ K N ≃+* LevelRing Φ K N, Over Φ K s → s f = f) : f.1 ∈ RegK Φ K := by
  haveI := levelRing_countable (N := N) h
  obtain ⟨τ, hτ⟩ := gen_pt h.fam (LevelRing Φ K N) (levelRing_le_analyticFunctionRing h.fam)
  haveI : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  haveI : IsIntegrallyClosed (RegK Φ K) := reg_closed h
  haveI : Countable (RegK Φ K) := (Subring.inclusion_injective (regularRing_le_levelRing Φ K N)).countable
  let evR : RegK Φ K →+* ℂ := (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ).comp (RegK Φ K).subtype
  have injR : Function.Injective evR := fun x y hxy => by
    have := hτ (x.1 - y.1) (sub_mem (regularRing_le_levelRing Φ K N x.2) (regularRing_le_levelRing Φ K N y.2))
      (by simp only [Pi.sub_apply]; exact sub_eq_zero.2 hxy)
    exact Subtype.ext (sub_eq_zero.1 this)
  letI : Algebra (FractionRing (RegK Φ K)) ℂ := (IsFractionRing.lift injR).toAlgebra
  have hj : ∀ r : RegK Φ K, algebraMap (FractionRing (RegK Φ K)) ℂ (algebraMap (RegK Φ K) _ r) = r.1 τ :=
    fun r => IsFractionRing.lift_algebraMap injR r
  haveI : Countable (FractionRing (RegK Φ K)) :=
    (IsLocalization.mk'_surjective (S := FractionRing (RegK Φ K)) (nonZeroDivisors (RegK Φ K))).countable
  obtain ⟨q, hq⟩ := fixed_mem (F := FractionRing (RegK Φ K)) (x := f.1 τ) fun γ => by
    have hγ : ∀ r ∈ RegK Φ K, γ.toRingEquiv (r τ) = r τ := fun r hr => by
      have := γ.commutes (algebraMap (RegK Φ K) _ ⟨r, hr⟩)
      rw [hj] at this
      exact this
    obtain ⟨s, hs, hsf⟩ := lift_aut h hN τ hτ γ.toRingEquiv hγ
    show γ.toRingEquiv (f.1 τ) = f.1 τ
    rw [← hsf f, e s hs]
  have hqi : IsIntegral (RegK Φ K) q := by
    obtain ⟨p, hpm, hp⟩ := hf
    refine ⟨p, hpm, (algebraMap (FractionRing (RegK Φ K)) ℂ).injective ?_⟩
    have h1 := congrArg (Pi.evalRingHom (fun _ : Φ.T => ℂ) τ) hp
    rw [Polynomial.hom_eval₂, map_zero] at h1
    rw [Polynomial.hom_eval₂, map_zero, hq]
    rw [← h1]
    congr 1
    exact RingHom.ext fun r => (hj r).trans rfl
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hqi
  have hfr : f.1 = r.1 := by
    have := hτ (f.1 - r.1) (sub_mem f.2 (regularRing_le_levelRing Φ K N r.2))
      (by rw [Pi.sub_apply, ← hq, ← hr, hj, sub_self])
    exact sub_eq_zero.1 this
  rw [hfr]; exact r.2

end MumfordTateTateForms.LG
