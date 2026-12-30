import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.CliffordLatticesPolarisations
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
section
open Matrix MvPolynomial Filter Topology
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {n l : ℕ} [Fact l.Prime]
theorem lat {k : Fld} {R : Rep n (Ql l)} (hR : IsRepQ (Gal k) R) :
    ∃ ρ : Rep n (Ol l), IsRep (Gal k) ρ ∧ Iso (Gal k) R (gen ρ) := by
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  let M : (Fin n → Gal k × Fin n) → Matrix (Fin n) (Fin n) (Ql l) := fun x => of fun i j => (R (x j).1).val i (x j).2
  have hc : Continuous fun g : Gal k => (R g).val := continuousOn_iff_continuous_restrict.1 hR.2
  have hM : Continuous M := continuous_pi fun i => continuous_pi fun j => by
    have : Continuous fun y : Gal k × Fin n => (R y.1).val i y.2 :=
      continuous_prod_of_discrete_right.2 fun b => (continuous_apply b).comp ((continuous_apply i).comp hc)
    exact this.comp (continuous_apply j)
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn ⟨fun j => (1, j), trivial⟩ hM.matrix_det.norm.continuousOn
  have h0 : (M x).det ≠ 0 := fun e => by
    have := hx (Set.mem_univ fun j => (1, j))
    have e1 : M (fun j => (1, j)) = 1 := by ext i j; simp [M, hR.1.one]
    simp only [Set.mem_setOf_eq, e, e1, det_one, norm_one, norm_zero] at this
    exact absurd this (by norm_num)
  have key : ∀ g ∈ Gal k, ∀ i c, ‖((M x)⁻¹ * (R g).val) i c‖ ≤ 1 := fun g hg i c => by
    have e := congrFun (det_smul_inv_mulVec_eq_cramer (M x) (fun a => (R g).val a c) h0.isUnit) i
    have e2 : M (Function.update x i (⟨g, hg⟩, c)) = (M x).updateCol i fun a => (R g).val a c := by
      ext a b; by_cases h : b = i
      · subst h; simp [M]
      · simp [M, h]
    have := hx (Set.mem_univ (Function.update x i (⟨g, hg⟩, c)))
    simp only [Set.mem_setOf_eq, e2] at this
    rw [← cramer_apply, ← e, Pi.smul_apply, norm_smul] at this
    exact (mul_le_iff_le_one_right (norm_pos_iff.2 h0)).1 this
  let X : GL (Fin n) (Ql l) := GeneralLinearGroup.mkOfDetNeZero _ h0
  have key2 : ∀ g ∈ Gal k, ∀ i j, (X⁻¹ * R g * X).val i j ∈ Ol l := fun g hg i j => by
    have := key (g * (x j).1) (mul_mem hg (x j).1.2) i (x j).2
    rw [hR.1 g hg _ (x j).1.2, Units.val_mul, ← Matrix.mul_assoc, mul_apply] at this
    rw [mem_padicClosureIntegers_iff_norm_le_one₂, Units.val_mul, Units.val_mul, mul_apply, coe_units_inv]
    exact this
  have ex : ∀ g, ∃ Y : GL (Fin n) (Ol l), g ∈ Gal k →
      GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) Y = X⁻¹ * R g * X := fun g => by
    by_cases hg : g ∈ Gal k
    · let A : ∀ g ∈ Gal k, Matrix (Fin n) (Fin n) (Ol l) := fun g hg => of fun i j => ⟨_, key2 g hg i j⟩
      have hA : ∀ g hg, (A g hg).map (algebraMap (Ol l) (Ql l)) = (X⁻¹ * R g * X).val := fun _ _ => rfl
      have : A g hg * A g⁻¹ (inv_mem hg) = 1 := by
        apply Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective
        simp only [Matrix.map_mul, hA, ← Units.val_mul, hR.1.inv hg]
        rw [show X⁻¹ * R g * X * (X⁻¹ * (R g)⁻¹ * X) = 1 by group]
        exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
      exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, fun _ => Units.ext (hA g hg)⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose ρ hρ using ex
  refine ⟨ρ, ⟨fun a ha b hb => gen_inj ?_, ?_⟩, X⁻¹, fun g hg => by rw [inv_inv]; exact hρ g hg⟩
  · rw [map_mul, hρ a ha, hρ b hb, hρ _ (mul_mem ha hb), hR.1 a ha b hb]; simp [mul_assoc]
  · refine ContinuousOn.congr (f := fun g => X⁻¹.val * (R g).val * X.val)
      ((continuousOn_const.mul hR.2).mul continuousOn_const) fun g hg => ?_
    simp only [gen, hρ g hg, Units.val_mul]
lemma l_pos (m : ℕ) : 0 < ‖(l : Ql l)‖ ^ m :=
  pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) m
lemma l_lt : ‖(l : Ql l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
lemma norm_le_of_dvd {m : ℕ} {x : Ol l} (h : (l : Ol l) ^ m ∣ x) : ‖(x : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m := by
  obtain ⟨y, rfl⟩ := h
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (l_pos m).le (mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2)
lemma bound {Λ J : Type} [Fintype J] (a : Λ → Ol l) (b : J → Λ → Ol l) (m : ℕ)
    (h : ∀ Q, (∀ j, eval (b j) Q = 0) → ((l : Ol l) ^ m) ∣ eval a Q) :
    ∃ ε > 0, ∀ Q, (∀ j, ‖((eval (b j) Q : Ol l) : Ql l)‖ < ε) → ‖((eval a Q : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m := by
  let f : MvPolynomial Λ (Ol l) → J → Ql l := fun Q j => (eval (b j) Q : Ol l)
  obtain ⟨s, q, -, h1, h2⟩ := exists_linearIndependent' (Ql l) f
  have : Finite s := h2.finite
  have := Fintype.ofFinite s
  obtain ⟨L, hL⟩ := (Fintype.linearCombination (Ql l) (f ∘ q)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 h2.fintypeLinearCombination_injective)
  obtain ⟨ε, e0, he⟩ := Metric.continuousAt_iff.1 (L.continuous_on_pi.continuousAt (x := 0)) _ (l_pos (l := l) m)
  refine ⟨ε, e0, fun Q hQ => norm_le_of_dvd ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (h1.ge (Submodule.subset_span ⟨Q, rfl⟩))
  have e : L (f Q) = c := by rw [← hc]; exact LinearMap.congr_fun hL c
  have := he (x := f Q) (by rw [dist_zero_right, pi_norm_lt_iff e0]; exact hQ)
  rw [map_zero, dist_zero_right, e, pi_norm_lt_iff (l_pos m)] at this
  have l0 : (l : Ql l) ^ m ≠ 0 := by rw [← norm_pos_iff, norm_pow]; exact l_pos m
  let c' : s → Ol l := fun i => ⟨c i / l ^ m, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div, norm_pow, div_le_one (l_pos m)]; exact (this i).le)⟩
  have := h (Q - C ((l : Ol l) ^ m) * ∑ i, C (c' i) * q i) fun j => by
    apply Subtype.val_injective
    have := congrFun hc j
    simp only [Finset.sum_apply, f, Function.comp, Pi.smul_apply, smul_eq_mul] at this
    simp only [map_sub, map_mul, map_sum, eval_C, Finset.mul_sum]
    push_cast
    rw [← this, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c']; field_simp
  rw [map_sub, map_mul, eval_C] at this
  exact (dvd_sub_left (dvd_mul_right _ _)).1 this
lemma tend {α σ : Type} {F : Filter α} {x : α → σ → Ol l} {y : σ → Ol l}
    (h : ∀ i, Tendsto (fun d => (x d i : Ql l)) F (𝓝 (y i))) (Q : MvPolynomial σ (Ol l)) :
    Tendsto (fun d => ((eval (x d) Q : Ol l) : Ql l)) F (𝓝 (eval y Q : Ol l)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using tendsto_const_nhds
  | add p q a b => simpa using a.add b
  | mul_X p i a => simpa using a.mul (h i)
theorem limit {H : Subgroup G} {Λ : Type} (a : Λ → Ol l) {J : ℕ → Type} [∀ m, Fintype (J m)]
    (t : ∀ m, J m → G → Ol l) (b : ∀ m, J m → Λ → Ol l) {D : Set G} (P : G → MvPolynomial Λ (Ol l))
    (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D) (ht : ∀ m j, ContinuousOn (fun g => (t m j g : Ql l)) H)
    (h : ∀ m Q, (∀ j, eval (b m j) Q = 0) → ((l : Ol l) ^ m) ∣ eval a Q)
    (hP : ∀ d ∈ D, ∀ m j, t m j d = eval (b m j) (P d)) (E' : IntermediateField ℚ_[l] (Ql l))
    [FiniteDimensional ℚ_[l] E'] (hE : ∀ d ∈ D, ((eval a (P d) : Ol l) : Ql l) ∈ E') :
    ∃ T : H → Ol l, ∀ m, ∃ ε > 0, ∀ Q : MvPolynomial (Λ ⊕ H) (Ol l),
      (∀ j, ‖((eval (Sum.elim (b m j) fun g : H => t m j g) Q : Ol l) : Ql l)‖ < ε) →
        ‖((eval (Sum.elim a T) Q : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m := by
  have nb : ∀ g : H, (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  have tt : ∀ m j (g : H), Tendsto (fun d => ((eval (b m j) (P d) : Ol l) : Ql l)) (𝓝[D] (g : G)) (𝓝 (t m j g)) :=
    fun m j g => Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp only [hP d hd])
      ((ht m j g g.2).mono hD).tendsto
  have ex : ∀ g : H, ∃ x : Ol l, Tendsto (fun d => ((eval a (P d) : Ol l) : Ql l)) (𝓝[D] (g : G)) (𝓝 x) := fun g => by
    have : FiniteDimensional ℚ_[l] E'.toSubmodule := ‹FiniteDimensional ℚ_[l] E'›
    obtain ⟨x, -, hx⟩ := E'.toSubmodule.complete_of_finiteDimensional
      (map (fun d => ((eval a (P d) : Ol l) : Ql l)) (𝓝[D] (g : G)))
      (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e0 => by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e0 (l_lt (l := l))
        obtain ⟨δ, d0, hδ⟩ := bound a (b m) m (h m)
        have : ∀ᶠ d in 𝓝[D] (g : G), ∀ j, dist ((eval (b m j) (P d) : Ol l) : Ql l) (t m j g) < δ / 2 :=
          eventually_all.2 fun j => Metric.tendsto_nhds.1 (tt m j g) _ (half_pos d0)
        refine ⟨_, image_mem_map this, ?_⟩
        rintro _ ⟨d, hd, rfl⟩ _ ⟨d', hd', rfl⟩
        have := hδ (P d - P d') fun j => by
          rw [map_sub]; push_cast
          rw [← dist_eq_norm]
          exact dist_triangle_right _ _ _ |>.trans_lt (by linarith [hd j, hd' j])
        rw [map_sub] at this; push_cast at this
        rw [dist_eq_norm]; exact this.trans_lt hm⟩)
      (le_principal_iff.2 (mem_map.2 (eventually_nhdsWithin_of_forall hE)))
    exact ⟨⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 (le_of_tendsto' (Tendsto.norm hx) fun d => mem_padicClosureIntegers_iff_norm_le_one₂.1 (eval a (P d)).2)⟩, hx⟩
  choose T hT using ex
  refine ⟨T, fun m => ?_⟩
  obtain ⟨δ, d0, hδ⟩ := bound a (b m) m (h m)
  refine ⟨δ, d0, fun Q hQ => ?_⟩
  let F := Filter.pi fun g : H => 𝓝[D] (g : G)
  have key : ∀ (x : Λ → Ol l) (y : H → Ol l),
      (∀ g : H, Tendsto (fun d => ((eval x (P d) : Ol l) : Ql l)) (𝓝[D] (g : G)) (𝓝 (y g))) →
      Tendsto (fun d : H → G => ‖((eval x (bind₁ (Sum.elim X fun g => P (d g)) Q) : Ol l) : Ql l)‖) F
        (𝓝 ‖((eval (Sum.elim x y) Q : Ol l) : Ql l)‖) := fun x y hy => by
    simp only [eval_bind]
    refine (tend (fun i => ?_) Q).norm
    rcases i with i | g
    · simp
    · exact (hy g).comp (tendsto_eval_pi _ g)
  refine le_of_tendsto (key a T hT) ?_
  filter_upwards [eventually_all.2 fun j => (key (b m j) _ (tt m j)).eventually_lt_const (hQ j)] with d hd
  exact hδ _ hd
end UnitarySimilitudeShimura.IdempotentLifting₂
end
end
section
open Matrix MvPolynomial Filter Topology
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.IdempotentLifting₂
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {n l : ℕ} [Fact l.Prime]
lemma clear {σ : Type} (Q : MvPolynomial σ (Ql l)) : ∃ (c : Ql l) (Q' : MvPolynomial σ (Ol l)), c ≠ 0 ∧ c ∈ Ol l ∧
    ∀ x : σ → Ol l, ((eval x Q' : Ol l) : Ql l) = c * eval (fun i => (x i : Ql l)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rcases (Ol l).mem_or_inv_mem a with h | h
    · exact ⟨1, C ⟨a, h⟩, one_ne_zero, one_mem _, fun x => by simp⟩
    · by_cases e : a = 0
      · exact ⟨1, 0, one_ne_zero, one_mem _, fun x => by simp [e]⟩
      · exact ⟨a⁻¹, 1, inv_ne_zero e, h, fun x => by simp [e]⟩
  | add p q a b =>
    obtain ⟨c, p', c0, c1, hp⟩ := a
    obtain ⟨d, q', d0, d1, hq⟩ := b
    refine ⟨c * d, C ⟨d, d1⟩ * p' + C ⟨c, c1⟩ * q', mul_ne_zero c0 d0, mul_mem c1 d1, fun x => ?_⟩
    simp only [map_add, map_mul, eval_C]
    push_cast
    rw [hp, hq]; ring
  | mul_X p i a =>
    obtain ⟨c, p', c0, c1, hp⟩ := a
    refine ⟨c, p' * X i, c0, c1, fun x => ?_⟩
    simp only [map_mul, eval_X]
    push_cast
    rw [hp]; ring
lemma tr_gen (ρ : Rep n (Ol l)) (g) : (gen ρ g).val.trace = ((ρ g).val.trace : Ol l) :=
  (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)) (ρ g).val).symm
lemma semisimple_of_iso {H : Subgroup G} {R R' : Rep n (Ql l)} (e : Iso H R R') (h : IsSemisimpleOn₂ H R) : IsSemisimpleOn₂ H R' := by
  obtain ⟨X, hX⟩ := e
  intro V hV
  let φ : (Fin n → Ql l) ≃ₗ[Ql l] (Fin n → Ql l) := (Matrix.GeneralLinearGroup.toLin X).toLinearEquiv
  have hφ : ∀ g ∈ H, ∀ v, φ ((R g).val *ᵥ v) = (R' g).val *ᵥ φ v := fun g hg v => by
    change X.val *ᵥ _ = _ *ᵥ (X.val *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, hX g hg, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  obtain ⟨W, w, c⟩ := h (V.comap φ.toLinearMap) fun g hg v hv => by
    change φ _ ∈ V
    rw [hφ g hg]; exact hV g hg _ hv
  refine ⟨W.map φ.toLinearMap, fun g hg => ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, w g hg v hv, hφ g hg v⟩
  · have := (Submodule.orderIsoMapComap φ).isCompl c
    have e : Submodule.orderIsoMapComap φ (V.comap φ.toLinearMap) = V :=
      Submodule.map_comap_eq_of_surjective φ.surjective V
    rwa [e] at this
end UnitarySimilitudeShimura.IdempotentLifting₂
namespace UnitarySimilitudeShimura
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL IdempotentLifting₂
theorem lim : Lim := by
  intro l _ N k Λ a J _ r b D P hD hc hr h hP ⟨E', fd, hE⟩
  have ht : ∀ m j, ContinuousOn (fun g => (((r m j g).val.trace : Ol l) : Ql l)) (Gal k) := fun m j => by
    simp only [← tr_gen]
    exact (continuous_id.matrix_trace).comp_continuousOn (hr m j).2
  obtain ⟨T, hT⟩ := limit a (fun m j g => (r m j g).val.trace) b P hD hc ht h hP E' hE
  have ex : ∀ Q : MvPolynomial (Λ ⊕ Gal k) (Ol l),
      (∀ m j, eval (Sum.elim (b m j) fun g : Gal k => (r m j g).val.trace) Q = 0) →
      eval (Sum.elim a T) Q = 0 := fun Q hQ => by
    apply Subtype.val_injective
    refine norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (l_lt (l := l)))
      fun m => ?_)
    obtain ⟨ε, e0, he⟩ := hT m
    exact he Q fun j => by simpa [hQ] using e0
  have cT : Continuous fun g => (T g : Ql l) := continuous_iff_continuousAt.2 fun g =>
    Metric.tendsto_nhds.2 fun ε e0 => by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e0 (l_lt (l := l))
      obtain ⟨δ, d0, hδ⟩ := hT m
      filter_upwards [eventually_all.2 fun j =>
        Metric.tendsto_nhds.1 ((ht m j).domRestrict.tendsto g) δ d0] with x hx
      have := hδ (X (.inr x) - X (.inr g)) fun j => by simpa [dist_eq_norm] using hx j
      rw [dist_eq_norm]
      exact lt_of_le_of_lt (by simpa using this) hm
  obtain ⟨ρ, h1, h2, s, _, g, C, h3⟩ := taylor (N := N) (fun g => (T g : Ql l)) fun Q hQ => by
    obtain ⟨c, Q', c0, -, hQ'⟩ := clear Q
    have := ex (rename .inr Q') fun m j => by
      apply Subtype.val_injective
      rw [eval_rename, hQ']
      have := hQ { toFun := fun g : Gal k => (gen (r m j) g).val
                   map_one' := by simp [(hr m j).1.gen.one]
                   map_mul' := fun x y => by simp [(hr m j).1.gen _ x.2 _ y.2] }
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, tr_gen] at this
      simp [this]
    rw [eval_rename] at this
    have e := hQ' T
    rw [show eval T Q' = 0 from this] at e
    exact (mul_eq_zero.1 e.symm).resolve_left c0
  let R0 : AutomorphyLiftingStatement.Rep N (Ql l) := fun g => if h : g ∈ Gal k then ρ.toHomUnits ⟨g, h⟩ else 1
  have r0 : ∀ g h, (R0 g).val = ρ ⟨g, h⟩ := fun g h => by simp [R0, h]
  obtain ⟨R, hR, iso⟩ := IdempotentLifting₂.lat (k := k) (R := R0) ⟨fun x hx y hy => Units.ext (by
      rw [Units.val_mul, r0 _ hx, r0 _ hy, r0 _ (mul_mem hx hy), ← map_mul]; rfl),
    continuousOn_iff_continuous_domRestrict.2 (by
      have : (Gal k : Set G).domRestrict (fun g => (R0 g).val) = fun x : Gal k => ∑ i, (T (x * g i) : Ql l) • C i :=
        funext fun x => (r0 _ x.2).trans (h3 _)
      rw [this]
      exact continuous_finsetSum _ fun i _ => (cT.comp (continuous_mul_const _)).smul continuous_const)⟩
  refine ⟨R, hR, semisimple_of_iso iso fun V hV => ?_, ?_, fun σ hσ e => ?_⟩
  · obtain ⟨W, w, c⟩ := h2 V fun g v hv => by rw [← r0 _ g.2]; exact hV _ g.2 v hv
    exact ⟨W, fun g hg v hv => by rw [r0 _ hg]; exact w _ v hv, c⟩
  · obtain ⟨X, hX⟩ := iso
    have : (fun g : Gal k => (R g).val.trace) = T := funext fun g => Subtype.val_injective (by
      rw [← tr_gen, hX _ g.2, Units.val_mul, Units.val_mul, trace_units_conj, r0 _ g.2, h1])
    rw [this]; exact ex
  · obtain ⟨Y, hY⟩ := iso
    have : R0 σ = 1 := Units.ext (by
      rw [r0 _ hσ, Units.val_one, ← map_one ρ, h3, h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := ex (X (.inr (⟨σ, hσ⟩ * g i)) - X (.inr (g i))) fun m j => by
        simp [(hr m j).1 _ hσ _ (g i).2, e]
      simp only [map_sub, eval_X, Sum.elim_inr, sub_eq_zero] at this
      rw [this, one_mul])
    apply gen_inj
    rw [map_one]
    exact (hY σ hσ).trans (by simp [this])
end UnitarySimilitudeShimura
end
end
