import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.Homomorphisms
noncomputable section
namespace ArtinSoluble.C.Lev
open Lines Module Filter

theorem eventually_injective {κ V Y : Type} [Field κ] [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
    [AddCommGroup Y] [Module κ Y] (F G : V →ₗ[κ] Y) (h : ∀ v, F v = 0 → v = 0) :
    ∀ᶠ x : κ in cofinite, ∀ v, G v = x • F v → v = 0 := by
  obtain ⟨B, hB⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  filter_upwards [(Module.End.finite_hasEigenvalue (B ∘ₗ G)).eventually_cofinite_notMem] with x hx v e
  exact by_contra fun hv => hx (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (by
    rw [LinearMap.comp_apply, e, _root_.map_smul, ← LinearMap.comp_apply, hB]; rfl), hv⟩)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {S T X Z : Set (Place p)} {v w : Place p}
  {ι : Type} {q : Marked p} {Q : ι → Marked p} {h : K.toSubgroup → ℚ_[p]}

structure Rigid (T Z : Set (Place p)) (l : K.toSubgroup → ℚ_[p]) : Prop where
  ne : ∀ w ∈ Z, ¬ Zero l w.D
  span : ∀ h, IsHom T h → (∀ w ∈ Z, ∃ a, ∀ g : K.toSubgroup, ↑g ∈ w.D → h g = a * l g) → ∃ a, ∀ g, h g = a * l g

theorem IsHom.prime_D {R : Type} [NormedCommRing R] {h : K.toSubgroup → R} (a : IsHom S h) (hw : w ∈ v.prime K)
    (e : Zero h w.D) : Zero h v.D := by
  obtain ⟨k, hk, rfl⟩ := hw
  lift k to K.toSubgroup using hk
  exact fun g hg => by simpa [a.mul, a.inv] using e (k * g * k⁻¹) (Place.conj_mem_D_smul.2 hg)

theorem exists_values (hQ : IsNew K (pPlaces p) Q) (ho : Aux.Onto K ℚ_[p] (pPlaces p ∪ primes K Q) X)
    (μ : ι → ℚ_[p] × ℚ_[p]) : ∃ k : K.toSubgroup → ℚ_[p], IsHom (E.P ∪ primes K Q ∪ X) k ∧
      (∀ w ∈ pPlaces p, ¬ Zero k w.D) ∧ ∀ i, k (inK K (Q i).τ) = (μ i).1 ∧ k (inK K (Q i).φ) = (μ i).2 := by
  have hp := isLevel_pPlaces K.toSubgroup
  obtain ⟨n, v, hv⟩ := hp.toIsPrimeSet.exists_reps
  choose u hu hu' using fun j => (v j).exists_unramChar K
  choose f hf hf' _ using fun i => (hQ.deep i).exists_coords
  have cc : Continuous fun x : ℤ_[p] => (x : ℚ_[p]) := continuous_subtype_val
  let L (i) : ℤ_[p] × ℤ_[p] →+ ℚ_[p] := .mk' (fun x => x.1 * (μ i).1 + x.2 * (μ i).2) fun a b => by simp; ring
  have cL (i) : Continuous (L i) := (cc.fst'.mul continuous_const).add (cc.snd'.mul continuous_const)
  obtain ⟨F, h1, -, h2⟩ := ho (Sum.elim v fun i => (Q i).w)
    (Sum.rec (fun j => .inl (hv.mem j)) fun i => .inr (Bundle.mem_primes _ Q i)) (Bundle.inj_sum hQ hp.stable hv.mem hv.inj)
    (Sum.rec (fun j => (Aux.mulHom (.mk' _ PadicInt.coe_add) cc).comp (u j)) fun i => (Aux.mulHom (L i) (cL i)).comp (f i))
  have a : IsHom _ fun g => (F g).toAdd := ⟨by simp, F.continuous, h2⟩
  have e1 (j) (x : ↥((v j).D ⊓ K)) : (F ⟨x, x.2.2⟩).toAdd = ((u j x).toAdd : ℤ_[p]) := h1 (.inl j) ⟨x, x.2.2⟩ x.2.1
  have e2 (i) (x : ↥((Q i).w.D ⊓ K)) : (F ⟨x, x.2.2⟩).toAdd = L i (f i x).toAdd := h1 (.inr i) ⟨x, x.2.2⟩ x.2.1
  have mem {D : Subgroup (𝔾 p)} (g : K.toSubgroup) (hg : ↑g ∈ D) : ↑g ∈ D ⊓ K := ⟨hg, g.2⟩
  refine ⟨_, a.shrink fun w x y => ?_, fun w hw e => ?_, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hv.surj w (by simp only [Set.mem_union] at x y; tauto)
    exact a.prime_I hj fun g hg => (e1 j ⟨g, mem g ((v j).I_le_D hg)⟩).trans (by rw [hu j _ hg]; rfl)
  · obtain ⟨j, hj⟩ := hv.surj w hw
    obtain ⟨φ, hφ⟩ := (v j).exists_isFrob K
    have := (e1 j ⟨φ, mem ⟨φ, hφ.mem⟩ hφ.mem_D⟩).symm.trans (a.prime_D hj e _ hφ.mem_D)
    rw [hu' j _ hφ] at this; simp at this
  · refine (e2 i ⟨_, mem _ (Bundle.τ_smul (hQ.deep i))⟩).trans ?_
    rw [hf i _ (Bundle.coe_τ (hQ.deep i))]; simp [L]
  · refine (e2 i ⟨_, mem _ (Bundle.φ_smul (hQ.deep i))⟩).trans ?_
    rw [hf' i _ (Bundle.coe_φ (hQ.deep i))]; simp [L]

theorem exists_aux [Finite ι] (hp : p ≠ 2) (hK : K ≤ E.E) (hQ : IsNew K (pPlaces p) Q)
    (a : IsHom (E.P ∪ primes K Q) h) (h0 : h ≠ 0) : ∃ (n : ℕ) (Y : Fin n → Marked p),
      IsNew K (pPlaces p ∪ primes K Q) Y ∧ (∀ j, h (inK K (Y j).φ) ≠ 0) ∧
        Aux.Onto K ℚ_[p] (pPlaces p ∪ primes K Q) (primes K Y) := by
  have hP := isLevel_pPlaces K.toSubgroup
  obtain ⟨v, hv⟩ := E.nonempty_Pbar
  have := mt (a.eq_zero hv.1 (not_or_intro hv.2 fun e => Bundle.not_mem_of_primes hQ hP.stable e hv.1)) h0
  simp only [Zero, not_forall] at this
  obtain ⟨g, hg, hne⟩ := this
  obtain ⟨X, hX, hd, ho⟩ := Aux.exists_onto_rat (𝒜 := (↑) '' {g | h g ≠ 0}) hp (E.complex.mono hK) (Bundle.level hP Q)
    (K.isOpen.isOpenMap_subtype_val _ (isOpen_ne.preimage a.cont)) ⟨g, ⟨g, hne, rfl⟩, g.2, hg⟩
  obtain ⟨n, Y, hY, rfl⟩ := exists_marked hX.primeSet hd (Set.disjoint_right.1 hX.disjoint)
  refine ⟨n, Y, hY, fun j => ?_, ho⟩
  obtain ⟨_, ⟨b, hb, rfl⟩, -, e⟩ := hX.cl_frob (Bundle.mem_primes _ Y j) (hY.deep j).isFrob
  obtain ⟨d, -, l, hl⟩ := a.scale
  rwa [hl, ← cl_coe, Bundle.coe_φ (hY.deep j), e _ (Set.union_subset_union_left _ E.P_subset), cl_coe, ← hl]

variable (K) in
def dir (q : Marked p) (μ : ℚ_[p] × ℚ_[p]) : (K.toSubgroup → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] :=
  μ.1 • LinearMap.proj (inK K q.φ) - μ.2 • LinearMap.proj (inK K q.τ)

theorem dir_apply (μ) : dir K q μ h = μ.1 * h (inK K q.φ) - μ.2 * h (inK K q.τ) := rfl

variable (E K) in
def sel (Q : ι → Marked p) (μ : ι → ℚ_[p] × ℚ_[p]) : Submodule ℚ_[p] (K.toSubgroup → ℚ_[p]) :=
  homs K ℚ_[p] (E.P ∪ primes K Q) ⊓ ⨅ i, LinearMap.ker (dir K (Q i) (μ i))

variable {μ : ι → ℚ_[p] × ℚ_[p]}

theorem mem_selmer_iff_dir_eq_zero : h ∈ sel E K Q μ ↔ IsHom (E.P ∪ primes K Q) h ∧ ∀ i, dir K (Q i) (μ i) h = 0 :=
  and_congr Iff.rfl (Submodule.mem_iInf _)

variable [Fintype ι]

omit [Fact p.Prime] in
theorem primeSet (K : LimitField p) (Q : ι → Marked p) : IsPrimeSet K (primes K Q) := Bundle.isPrimeSet_iUnion _ _

theorem exists_cut (hp : p ≠ 2) (hK : K ≤ E.E) (hQ : IsNew K (pPlaces p) Q) (hμ : ∀ i, μ i ≠ 0)
    (hb : finrank ℚ_[p] (homs K ℚ_[p] (E.P ∪ primes K Q)) ≤ Fintype.card ι + 1) (h2 : 1 < finrank ℚ_[p] (sel E K Q μ)) :
    ∃ q : Marked p, q.IsDeep K ∧ q.w ∉ pPlaces p ∪ primes K Q ∧
      finrank ℚ_[p] (sel E K (Option.elim' q Q) (Option.elim' (1, 0) μ)) + 1 = finrank ℚ_[p] (sel E K Q μ) := by
  classical
  have := finite_homs hK ((E.isPrimeSet_P hK).union (primeSet K Q))
  have : FiniteDimensional ℚ_[p] (sel E K Q μ) := Module.finite_of_finrank_pos (by omega)
  have rn {Y : Type} [AddCommGroup Y] [Module ℚ_[p] Y] (C : Submodule ℚ_[p] (K.toSubgroup → ℚ_[p]))
      [FiniteDimensional ℚ_[p] C] (f : _ →ₗ[ℚ_[p]] Y) :
      finrank ℚ_[p] (C.map f) + finrank ℚ_[p] ↥(C ⊓ LinearMap.ker f) = finrank ℚ_[p] C := by
    rw [← (f.domRestrict C).finrank_range_add_finrank_ker, LinearMap.range_domRestrict,
      ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]; rfl
  obtain ⟨h, hh, h0⟩ := (sel E K Q μ).ne_bot_iff.1 fun e => by rw [e, finrank_bot] at h2; omega
  let F := LinearMap.pi fun i => dir K (Q i) (μ i)
  obtain ⟨c, c0, hc⟩ := ((homs K ℚ_[p] (E.P ∪ primes K Q)).map F).exists_le_ker_of_lt_top (Ne.lt_top fun e => by
    have := rn (homs K ℚ_[p] (E.P ∪ primes K Q)) F
    rw [e, LinearMap.ker_pi, ← sel, finrank_top, finrank_fintype_fun_eq_card] at this; omega)
  obtain ⟨n, Y, hY, hφ, ho⟩ := exists_aux hp hK hQ hh.1 h0
  obtain ⟨j, hj⟩ : ∃ j, ∀ k, IsHom (E.P ∪ primes K Q ∪ (Y j).w.prime K) k → c (F k) = 0 → k (inK K (Y j).τ) = 0 := by
    by_contra! H
    choose k hk ck tk using H
    refine c0 (LinearMap.ext fun y => ?_)
    have sol (i) : ∃ ν : ℚ_[p] × ℚ_[p], (μ i).1 * ν.2 - (μ i).2 * ν.1 = y i := by
      by_cases e : (μ i).1 = 0
      · have : (μ i).2 ≠ 0 := fun e' => hμ i (Prod.ext e e')
        exact ⟨(-y i / (μ i).2, 0), by simp; field_simp⟩
      · exact ⟨(0, y i / (μ i).1), by simp; field_simp⟩
    choose ν hν using sol
    obtain ⟨m, hm, -, e⟩ := exists_values (E := E) hQ ho ν
    have m1 : m - ∑ j, (m (inK K (Y j).τ) / k j (inK K (Y j).τ)) • k j ∈ homs K ℚ_[p] (E.P ∪ primes K Q ∪ primes K Y) :=
      sub_mem hm (sum_mem fun j _ => Submodule.smul_mem _ _ ((hk j).mono
        (Set.union_subset_union_right _ fun w hw => Set.mem_iUnion.2 ⟨j, hw⟩)))
    have m2 := hc ⟨_, IsHom.drop m1 hY.deep fun j => by
      rw [Pi.sub_apply, Finset.sum_apply, Fintype.sum_eq_single j fun i hi => ?_]
      · simp [tk]
      rw [Pi.smul_apply, (hk i).tau_eq (hY.deep j), smul_zero]
      rintro (e | ⟨g, hg, e⟩)
      exacts [hY.not_mem j (e.imp_left (E.P_subset ·)), hi (hY.inj i j g hg e)], rfl⟩
    have m3 : F m = y := funext fun i => by simp [F, dir_apply, e, hν]
    simpa [ck, m3] using m2
  refine ⟨Y j, hY.deep j, hY.not_mem j, ?_⟩
  have es : E.P ∪ primes K (Option.elim' (Y j) Q) = E.P ∪ primes K Q ∪ (Y j).w.prime K := by
    rw [primes, Set.iUnion_option, Set.union_assoc, Set.union_comm (primes _ _)]; rfl
  let f : (K.toSubgroup → ℚ_[p]) →ₗ[ℚ_[p]] ℚ_[p] := dir K (Y j) (1, 0)
  have e : sel E K (Option.elim' (Y j) Q) (Option.elim' (1, 0) μ) = sel E K Q μ ⊓ LinearMap.ker f := by
    ext k
    rw [Submodule.mem_inf, mem_selmer_iff_dir_eq_zero, mem_selmer_iff_dir_eq_zero, es, Option.forall]
    exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a.shrink fun w x y => a.tau (hY.deep j)
      (hj k a (by rw [show F k = 0 from funext d, _root_.map_zero])) (x.resolve_left y), d⟩, b⟩,
      fun ⟨⟨a, d⟩, b⟩ => ⟨a.mono Set.subset_union_left, b, d⟩⟩
  rw [e, ← rn (sel E K Q μ) f, Ideal.eq_top_of_isUnit_mem ((sel E K Q μ).map f) ⟨h, hh, rfl⟩
    (by simpa [f, dir_apply] using hφ j), finrank_top, finrank_self, add_comm]

theorem deep_of_mem {Q : ι → Marked p} (hQ : IsNew K S Q) (hw : w ∈ primes K Q) : w.IsDeep K := by
  obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 hw
  exact (hQ.deep i).deep.smul hg

theorem rigid_of_line (hp : p ≠ 2) (hK : K ≤ E.E) (hQ : IsNew K (pPlaces p) Q) (hμ : ∀ i, μ i ≠ 0)
    (h1 : finrank ℚ_[p] (sel E K Q μ) = 1) : ∃ (T : Set (Place p)) (l : K.toSubgroup → ℚ_[p]), IsLevel K T ∧
      (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧ IsHom T l ∧ Rigid T (T \ E.P) l := by
  obtain ⟨⟨h, hh⟩, h0, hs⟩ := finrank_eq_one_iff'.1 h1
  replace h0 : h ≠ 0 := by simpa using h0
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h0
  obtain ⟨n, Y, hY, hφ, ho⟩ := exists_aux hp hK hQ hh.1 h0
  obtain ⟨k, hk, kp, kQ⟩ := exists_values (E := E) hQ ho μ
  have hT := Bundle.level (Bundle.level (isLevel_pPlaces K.toSubgroup) Q) Y
  obtain ⟨m, v, hv⟩ := hT.toIsPrimeSet.exists_reps
  have := finite_homs hK (((E.isPrimeSet_P hK).union (primeSet K Q)).union (primeSet K Y))
  let V := homs K ℚ_[p] (E.P ∪ primes K Q ∪ primes K Y) ⊓ ⨅ i, LinearMap.ker (dir K (Q i) (μ i))
  let V₀ := V ⊓ LinearMap.ker (LinearMap.proj g₀)
  let F (l : K.toSubgroup → ℚ_[p]) := (LinearMap.pi fun j => dir K (Y j) (l (inK K (Y j).τ), l (inK K (Y j).φ))).domRestrict V₀
  have e1 := eventually_injective (F h) (F k) fun u e => by
    obtain ⟨c, hc⟩ := hs ⟨u.1, IsHom.drop u.2.1.1 hY.deep fun j => by
      simpa [F, dir_apply, hφ, IsHom.tau_eq hh.1 (hY.deep j) fun e => hY.not_mem j (e.imp_left (E.P_subset ·))]
        using congrFun e j, u.2.1.2⟩
    replace hc : c • h = u := congrArg Subtype.val hc
    rw [(mul_eq_zero_iff_right hg₀).1 ((congrFun hc g₀).trans u.2.2), zero_smul] at hc
    exact Subtype.ext hc.symm
  have e2 (g) (e : ¬ (h g = 0 ∧ k g = 0)) : ∀ᶠ x : ℚ_[p] in cofinite, (k - x • h) g ≠ 0 := by
    filter_upwards [eventually_cofinite_ne (k g / h g)] with x hx
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; grind
  have e3 (w) (hw : w ∈ pPlaces p ∪ primes K Q ∪ primes K Y) : ∀ᶠ x : ℚ_[p] in cofinite, ¬ Zero (k - x • h) w.D := by
    by_contra H
    have z (g : K.toSubgroup) (hg : ↑g ∈ w.D) : h g = 0 ∧ k g = 0 :=
      by_contra fun e => H ((e2 g e).mono fun x a b => a (b g hg))
    rcases hw with (hw | hw) | hw
    · exact kp w hw fun g hg => (z g hg).2
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
      have := hk.prime_D hi fun g hg => (z g hg).2
      exact hμ i (Prod.ext ((kQ i).1.symm.trans (this _ (Bundle.τ_smul (hQ.deep i))))
        ((kQ i).2.symm.trans (this _ (Bundle.φ_smul (hQ.deep i)))))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
      exact hφ j (IsHom.prime_D hh.1 hj (fun g hg => (z g hg).1) _ (Bundle.φ_smul (hY.deep j)))
  obtain ⟨x, x1, x2, x3⟩ := (e1.and ((e2 g₀ fun e => hg₀ e.1).and (eventually_all.2 fun i => e3 _ (hv.mem i)))).exists
  have hl : k - x • h ∈ V := sub_mem ⟨hk, (Submodule.mem_iInf _).2 fun i => by simp [dir_apply, kQ, mul_comm]⟩
    (V.smul_mem x ⟨IsHom.mono hh.1 Set.subset_union_left, hh.2⟩)
  have ek (g) : k g = (k - x • h) g + x * h g := by simp
  generalize k - x • h = l at *
  refine ⟨_, l, hT, fun w hw => hw.1.elim (fun e => deep_of_mem hQ (e.resolve_left hw.2)) (deep_of_mem hY),
    IsHom.mono hl.1 (by gcongr; exact E.P_subset),
    fun w hw e => (hv.surj w hw.1).elim fun i hi => x3 i (IsHom.prime_D hl.1 hi e), fun u hu H => ⟨u g₀ / l g₀, fun g => ?_⟩⟩
  have loc {q : Marked p} (hq : q.IsDeep K) (hw : q.w ∈ pPlaces p ∪ primes K Q ∪ primes K Y) :
      ∃ a, u (inK K q.τ) = a * l (inK K q.τ) ∧ u (inK K q.φ) = a * l (inK K q.φ) :=
    (H _ ⟨hw, fun e => hq.moving.not_mem_pPlaces (E.P_subset e)⟩).imp fun a e =>
      ⟨e _ (Bundle.τ_smul hq), e _ (Bundle.φ_smul hq)⟩
  have uV : u ∈ V := ⟨hu.shrink fun w a b g hg => by
    obtain ⟨c, hc⟩ := H w ⟨a, fun e => b (.inl (.inl e))⟩
    rw [hc g (w.I_le_D hg), hl.1.unr w b g hg, mul_zero], (Submodule.mem_iInf _).2 fun i => by
    obtain ⟨a, a1, a2⟩ := loc (hQ.deep i) (.inl (.inr (Bundle.mem_primes _ Q i)))
    have := (Submodule.mem_iInf _).1 hl.2 i
    rw [LinearMap.mem_ker, dir_apply] at this ⊢
    rw [a1, a2]; linear_combination a * this⟩
  have := x1 ⟨u - (u g₀ / l g₀) • l, V.sub_mem uV (V.smul_mem _ hl), by simp [x2]⟩ (funext fun j => by
    obtain ⟨a, a1, a2⟩ := loc (hY.deep j) (.inr (Bundle.mem_primes _ Y j))
    change dir K _ _ (u - _) = x * dir K _ _ (u - _)
    simp only [dir_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a1, a2, ek]; ring)
  exact sub_eq_zero.1 congr(($this).1 g)

theorem exists_rigid (hp : p ≠ 2) (hK : K ≤ E.E) : ∃ (T : Set (Place p)) (l : K.toSubgroup → ℚ_[p]), IsLevel K T ∧
    (∀ w ∈ T \ pPlaces p, w.IsDeep K) ∧ IsHom T l ∧ Rigid T (T \ E.P) l := by
  obtain ⟨X, hX, hd, hb⟩ := exists_bound hK
  by_contra H
  have key (r : ℕ) : ∀ (ι : Type) [Fintype ι] (Q : ι → Marked p) (μ : ι → _), IsNew K (pPlaces p) Q → X ⊆ primes K Q →
      (∀ i, μ i ≠ 0) → finrank ℚ_[p] (sel E K Q μ) ≠ r + 1 := by
    induction r with
    | zero => exact fun ι _ Q μ hQ _ hμ e => H (rigid_of_line hp hK hQ hμ e)
    | succ r ih =>
      intro ι _ Q μ hQ hXQ hμ e
      obtain ⟨q, hq, hw, e'⟩ := exists_cut hp hK hQ hμ (hb ι Q hQ hXQ) (by omega)
      refine ih _ (Option.elim' q Q) (Option.elim' (1, 0) μ)
        ⟨Option.rec hq hQ.deep, Option.rec (fun e => hw (.inl e)) hQ.not_mem, ?_⟩
        (hXQ.trans (Set.iUnion_mono' fun i => ⟨some i, le_rfl⟩)) (Option.rec (by simp) hμ) (by omega)
      rintro (_ | i) (_ | j) g hg e
      · rfl
      · exact (hw (.inr (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩))).elim
      · exact (hw (.inr (Set.mem_iUnion.2 ⟨i, g, hg, e⟩))).elim
      · rw [hQ.inj i j g hg e]
  obtain ⟨n, Q, hQ, rfl⟩ := exists_marked hX hd fun w hw => (hd w hw).1.not_mem_pPlaces
  obtain ⟨Y, hY, hd', ho⟩ := Aux.exists_onto_rat hp (E.complex.mono hK) (Bundle.level (isLevel_pPlaces K.toSubgroup) Q)
    isOpen_univ ⟨1, trivial, one_mem _, map_one _⟩
  obtain ⟨k, hk, k0, -⟩ := exists_values (E := E) hQ ho 0
  have deep (w) (hw : w ∈ primes K Q ∪ Y) : w.IsDeep K := hw.elim (hd w) (hd' w)
  obtain ⟨m, Q', hQ', e⟩ := exists_marked (hX.union hY.primeSet) deep fun w hw => (deep w hw).1.not_mem_pPlaces
  have ex (i) : ∃ μ ≠ 0, dir K (Q' i) μ k = 0 := by
    by_cases e : k (inK K (Q' i).τ) = 0
    · exact ⟨(0, 1), by simp, by simp [dir_apply, e]⟩
    · exact ⟨(k (inK K (Q' i).τ), k (inK K (Q' i).φ)), by simp [e], by simp [dir_apply, mul_comm]⟩
  choose μ hμ hμk using ex
  have := finite_homs hK ((E.isPrimeSet_P hK).union (primeSet K Q'))
  have : FiniteDimensional ℚ_[p] (sel E K Q' μ) := Submodule.finiteDimensional_inf_left _ _
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (mt Submodule.finrank_eq_zero.1 ((sel E K Q' μ).ne_bot_iff.2
    ⟨k, mem_selmer_iff_dir_eq_zero.2 ⟨by rwa [e, ← Set.union_assoc], hμk⟩, fun e => k0 _ E.v_mem fun g _ => congrFun e g⟩))
  exact key r _ Q' μ hQ' (e ▸ Set.subset_union_left) hμ hr

end ArtinSoluble.C.Lev
