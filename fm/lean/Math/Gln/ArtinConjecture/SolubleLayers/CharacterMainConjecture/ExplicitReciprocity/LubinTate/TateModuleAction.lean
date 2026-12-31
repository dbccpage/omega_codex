import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Coordinate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ProPCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

namespace Dwork₂

theorem galois_eq_pow_of_Fb {N : ℕ} (h : ∀ z : Qp p, ‖z‖ ≤ 1 → ‖g z - z ^ N‖ < 1) {y : Fl p} (hy : PadicHodge.IsFrobeniusPeriodic y) : σF g y = y ^ N := by
  refine (hy.σ g).eq (hy.imp fun n h => ⟨h.1, by rw [pow_right_comm y, h.2]⟩) ?_
  obtain ⟨n, n0, e⟩ := hy
  obtain ⟨b, hb⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (y.untilt : ℂ_[p])) ⟨Polynomial.X ^ p ^ n - Polynomial.X, Polynomial.monic_X_pow_sub (by
    rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_pow n0.ne' hp.out.one_lt), by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, ← SubmonoidClass.coe_pow, ← map_pow, e, sub_self]⟩
  rw [tiltNorm_sub_lt_one_iff_untilt, untilt_σF, map_pow, SubmonoidClass.coe_pow]
  change ‖σC g (y.untilt : ℂ_[p]) - _‖ < 1
  rw [← hb, σC_coe, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, ← map_sub, norm_algebraMap']
  exact h b (by rw [← PadicComplex.norm_extends, hb]; exact nOC _)

theorem hasDeg (M : Model K) (δ : K.fixingSubgroup →ₜ* 𝒢) (h : ∀ g (a : Kˣ), (g, a) ∈ M.R → ‖(a : K)‖ = 1 → δ g = 1) {F}
    (hF : (F, .mk0 U.π U.ne) ∈ M.R) (g) : HasDeg U.f (δ F⁻¹) (σF g.1) (δ g) := by
  let _ : TopologicalSpace (Fl p) := ⊥
  have : DiscreteTopology (Fl p) := ⟨rfl⟩
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  let Θ (g : K.fixingSubgroup) := (δ g, fun y : {y : Fl p // PadicHodge.IsFrobeniusPeriodic y} => σF g.1 y)
  have c : Continuous Θ := δ.continuous.prodMk (continuous_pi fun y => Continuous.comp (g := fun g => σF g y.1) (continuous_iff_continuousAt.2 fun g => by
    obtain ⟨H, o, e⟩ := y.2.sm
    rw [ContinuousAt, ← map_mul_left_nhds_one g, tendsto_map'_iff]
    exact tendsto_nhds_of_eventually_eq ((o.eventually_mem H.one_mem).mono fun u m => (σF_mul _ _ _).trans (congrArg _ (e u m)))) continuous_subtype_val)
  have m : Θ g ∈ closure (Set.range fun n : ℕ => Θ (F⁻¹ ^ n)) := by
    rw [← closure_closure]
    refine map_mem_closure c (M.dense g) fun g ⟨a, m⟩ => ?_
    obtain ⟨n, u, u1, -, rfl⟩ := ClassFieldTheory₂.exists_unit U a
    obtain ⟨i, rfl⟩ := mul_left_surjective (F ^ n) g
    have m : (i, u) ∈ M.R := (M.R.mul_mem_cancel_left (zpow_mem hF n)).1 (by rwa [mul_comm u] at m)
    have e : Θ (F ^ n * i) = Θ (F ^ n) := Prod.ext (by simp only [Θ, map_mul, h i u m u1, mul_one]) (funext fun y =>
      (σF_mul _ _ _).trans (congrArg _ ((galois_eq_pow_of_Fb (N := 1) (by simpa [Deg] using M.deg_iff.2 ⟨u, u1, m⟩) y.2).trans (pow_one _))))
    rw [e]
    exact map_mem_closure c ((closure_range_zpow_eq_pow F⁻¹).le (subset_closure ⟨-n, by simp⟩)) (Set.forall_mem_range.2 fun n => ⟨n, rfl⟩)
  have t := tendsto_comap (f := fun n : ℕ => Θ (F⁻¹ ^ n)) (x := 𝓝 (Θ g))
  refine ⟨_, comap_neBot fun V h => ?_, t.fst_nhds.congr fun n => map_pow δ _ n, fun y n n0 e => ?_⟩
  · obtain ⟨_, h, n, rfl⟩ := mem_closure_iff_nhds.1 m V h
    exact ⟨n, h⟩
  have t := t.snd_nhds.apply_nhds ⟨y, n, n0, e⟩
  rw [nhds_discrete (Fl p), tendsto_pure] at t
  have f := galois_eq_pow_of_Fb ((M.isFrob_iff (g := F⁻¹)).1 ((M.frob_iff U).2 (M.isSymbol U hF).frob)) ⟨n, n0, e⟩
  have k (m : ℕ) : σF (F⁻¹ ^ m).1 y = y ^ (p ^ U.f) ^ m := by
    induction m with
    | zero => simp [σF_one]
    | succ m ih => rw [pow_succ, Subgroup.coe_mul, σF_mul, f, map_pow, ih, M.q_eq U, pow_succ, pow_mul]
  exact t.mono fun m e => e.symm.trans (k m)

theorem fix_emb (g : K.fixingSubgroup) (a : K) : σC g.1 (emb K 1 a) = emb K 1 a := (σC_coe _ _).trans (congrArg _ (g.2 a))

theorem exists_char (M : Model K) (hL : L.IsStd U) (two : 2 ≤ Module.finrank ℚ_[p] K) {v} (hv : L.IsBase (fun _ => emb K 1) v) :
    ∃ ρ : K.fixingSubgroup →* K, Continuous ρ ∧ ∀ g, ‖ρ g‖ = 1 ∧ (∀ b, σC g.1 (L.D.T v 0 b) = L.D.T (ρ g • v) 0 b) ∧ (IsSymbol U g → ρ g = 1) ∧
      ∀ a : Kˣ, (g, a) ∈ M.R → ‖(a : K)‖ = 1 → ρ g = a := by
  have ex (g : K.fixingSubgroup) : ∃ r : K, ∀ (a : K) i b, L.D.T ((r * a) • v) i b = σC g.1 (L.D.T (a • v) i b) := by
    obtain ⟨φ, T, q⟩ := CoverConjugation.exists_linear two hv hL (g := g.1) (j := 0) fun z h => by
      obtain ⟨a, -, rfl⟩ := CoverConjugation.exists_digit U (emb K 1) h
      rw [fix_emb, pow_zero, pow_one]
    have q := (q (emb K 1) v).2 (by simpa using hv.zeros.zero 0 1)
    rw [show (σCa g.1).comp (emb K 1) = emb K 1 from AlgHom.ext (fix_emb g)] at q
    obtain ⟨r, e⟩ := CoverConjugation.exists_smul hv q
    exact ⟨r, fun a i b => by rw [mul_comm, mul_smul, ← e, ← map_smul, T, pow_zero, pow_one]⟩
  obtain ⟨ρ, T⟩ : ∃ ρ : K.fixingSubgroup →* K, ∀ g (a : K) i b, L.D.T ((ρ g * a) • v) i b = σC g.1 (L.D.T (a • v) i b) := by
    choose ρ T using ex
    have inj {a b : K} (h : ∀ i e, L.D.T ((a * 1) • v) i e = L.D.T ((b * 1) • v) i e) : a = b :=
      hv.zeros.inj (L.D.inj (by ext i e; simpa only [mul_one] using h i e))
    exact ⟨⟨⟨ρ, inj fun _ _ => by rw [T, Subgroup.coe_one, σC_one, one_mul]⟩, fun g h => inj fun _ _ => by simp only [mul_assoc, T, Subgroup.coe_mul, σC_mul]⟩, T⟩
  obtain ⟨Z, h, z, nz⟩ := exists_proj hL two hv
  have P := par U 1
  have E (g) (a : K) : Z ((ρ g * a) • v) = σC g.1 (Z (a • v)) := by
    have S := (Disc.isSeries_coeff (Disc.mem_hol h.mem)).sum
    refine (S _).unique (((S (a • v)).map (σC g.1) (CoverConjugation.continuous_σC _)).congr_fun fun b => ?_)
    obtain ⟨c, e⟩ := mem_map.1 (Disc.coeff_mem IsRingOfIntegersOfClosed.closed h.mem b).1
    simp only [Function.comp_apply, ← e, RingHom.map_mul, fix_emb, Disc.mon, Fin.prod_univ_one, T]
  obtain ⟨t, ht, tw⟩ : ∃ t : ℕ → Qp p, (∀ n, Z ((U.π / U.π ^ n) • v) = t n) ∧ ClassFieldsTheory.LT.Tow (U.π : Qp p) (p ^ U.f) t := by
    suffices ∀ u, ClassFieldsTheory.LT.Tow (algebraMap (Qp p) ℂ_[p] U.π) (p ^ U.f) u →
      ∃ t : ℕ → Qp p, (∀ n, u n = algebraMap _ _ (t n)) ∧ ClassFieldsTheory.LT.Tow (U.π : Qp p) (p ^ U.f) t from this _ (h.tow z nz)
    intro u tw
    have this (n) : ∃ t : Qp p, algebraMap _ _ t = u n := by
      induction n with
      | zero => exact ⟨0, by rw [tw.1, map_zero]⟩
      | succ n ih =>
        obtain ⟨t, e⟩ := ih
        refine exists_padicAlgClosure_coe_eq_of_isIntegral ⟨_, Polynomial.monic_X_pow_add (n := p ^ U.f) ((Polynomial.degree_linear_le (a := (U.π : Qp p)) (b := -t)).trans_lt
          (Nat.one_lt_cast.2 P.two)), ?_⟩
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
        rw [map_neg]; linear_combination tw.2.2 n - e
    choose t e using this
    exact ⟨t, fun n => (e n).symm, by
      simpa only [ClassFieldsTheory.LT.Tow, ← e, ← RingHom.map_pow, ← RingHom.map_mul, ← RingHom.map_add, ne_eq, map_eq_zero, (RingHom.injective _).eq_iff] using tw⟩
  have cl {g : K.fixingSubgroup} {a : K} {n} (e : (g.1 (t n) : ℂ_[p]) = Z (a • (U.π / U.π ^ n) • v)) : ‖ρ g - a‖ < ‖U.π ^ n / U.π‖ := by
    rwa [← σC_coe, ← ht, ← E, smul_smul, h.eq_iff z nz, ← sub_mul, ← inv_div, ← div_eq_mul_inv, norm_div,
      div_lt_one (norm_pos_iff.2 (div_ne_zero (pow_ne_zero _ U.ne) U.ne))] at e
  have lim := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one U.lt).div_const U.π).norm
  rw [zero_div, norm_zero] at lim
  have eq {g : K.fixingSubgroup} {a : K} (e : ∀ n, (g.1 (t n) : ℂ_[p]) = Z (a • (U.π / U.π ^ n) • v)) : ρ g = a :=
    sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' lim fun n => (cl (e n)).le))
  have ge (g) : 1 ≤ ‖ρ g‖ := by
    rwa [← not_lt, ← mul_one (ρ g), ← sub_zero (ρ g * 1), ← h.eq_iff z nz, E, zero_smul, one_smul, h.zero, map_eq_zero]
  refine ⟨ρ, continuous_of_tendsto_nhds_one ρ (Metric.tendsto_nhds.2 fun ε e => ?_), fun g => ⟨le_antisymm ?_ (ge g),
    fun b => by rw [← mul_one (ρ g), T, one_smul], fun S => eq fun n => ?_, fun a m a1 => eq fun n => ?_⟩⟩
  · obtain ⟨n, l⟩ := (lim.eventually_lt_const e).exists
    filter_upwards [((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (t n)).preimage continuous_subtype_val).mem_nhds (x := (1 : K.fixingSubgroup)) rfl] with g hg
    rw [dist_eq_norm]; exact (cl (by rw [one_smul, ht]; exact congrArg _ hg)).trans l
  · exact (le_mul_of_one_le_right (norm_nonneg _) (ge g⁻¹)).trans (by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one])
  · rw [one_smul, ht, S.tower n]
    induction n with
    | zero => exact tw.1
    | succ n ih => rw [Function.iterate_succ_apply, tw.2.2, ih]
  · obtain ⟨w, hw, ea⟩ := M.mem_R.1 m
    obtain ⟨π, u, e⟩ := M.exists_pi U
    have n1 := (congrArg norm ea).trans a1
    obtain ⟨r, hr⟩ := ClassFieldsTheory.LT.exO ((M.norm_eq_one _).1 n1).le
    obtain ⟨c, b⟩ := (ClassFieldsTheory.LT.lr u).ex r
    rw [h.br (ClassFieldsTheory.LT.norm_integerEmbedding_le_one M.emb.2.1) (M.q_eq U ▸ b) (congrArg (ClassFieldsTheory.LT.cC p) e) (a := a) (congrArg (ClassFieldsTheory.LT.cC p) ((congrArg M.e hr).trans ea)),
      ← ClassFieldsTheory.LT.ev_eq M.emb.2.1, ht]
    exact ClassFieldsTheory.ltRec ClassFieldsTheory.classFieldTheory_of_reciprocity p M.x M.j M.e _ t M.emb u (by rwa [← e, ← M.q_eq U] at tw) g w _ hw ((M.norm_rec w).1 n1) (hr ▸ ClassFieldsTheory.LT.isBr_inO_iff_exists_map_eq.2 ⟨c, b, rfl⟩) n

end Dwork₂

theorem exists_action (A : Ab K 𝒢) (hL : L.IsStd U) {v} (hv : L.IsBase (fun _ => emb K 1) v) : ∃ ρ : K.fixingSubgroup →* Kˣ, ∀ g, ‖(ρ g : K)‖ = 1 ∧
    (∀ b, σC g.1 (L.D.T v 0 b) = L.D.T ((ρ g : K) • v) 0 b) ∧ HasDeg U.f (A.art (.mk0 U.π U.ne)) (σF g.1) (A.art (ρ g) / A.gal g) := by
  obtain ⟨M⟩ : Nonempty (Model K) := inferInstance
  obtain ⟨ρ, c, h⟩ := Dwork₂.exists_char M hL A.two_le_finrank hv
  obtain ⟨F, hF⟩ := M.surj (.mk0 U.π U.ne)
  have := IsFiniteZpModule.isTopologicalGroup (G := 𝒢)
  obtain ⟨δ, e⟩ : ∃ δ : K.fixingSubgroup →ₜ* 𝒢, ∀ g, δ g = A.art (ρ.toHomUnits g) / A.gal g :=
    ⟨⟨A.art.toMonoidHom.comp ρ.toHomUnits / A.gal.toMonoidHom,
      (A.art.continuous.comp (f := ρ.toHomUnits) (Units.isEmbedding_val₀.continuous_iff.2 c)).div' A.gal.continuous⟩, fun _ => rfl⟩
  refine ⟨ρ.toHomUnits, fun g => ⟨(h g).1, (h g).2.1, ?_⟩⟩
  have := Dwork₂.hasDeg M δ (fun g a m l => by rw [e, show ρ.toHomUnits g = a from Units.ext ((h g).2.2.2 a m l), A.art_eq_gal_of_mem_R M m, div_self']) hF g
  rwa [map_inv, e, e, show ρ.toHomUnits F = 1 from Units.ext ((h F).2.2.1 (M.isSymbol U hF)), map_one, inv_div, div_one, ← A.art_eq_gal_of_mem_R M hF] at this

end ArtinSoluble.C.Rec.Leg
