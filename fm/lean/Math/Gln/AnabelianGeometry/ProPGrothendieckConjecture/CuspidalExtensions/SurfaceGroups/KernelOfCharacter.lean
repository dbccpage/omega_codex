import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.HandleNormalForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q]

theorem power_condition_of_isProPGroup (hK : SurfaceGroupBasicProperties) (hQ : IsProPGroup₃ p Q) : spP p Q := by
  intro b s
  obtain ⟨c, hc, -⟩ := (hK.2.2.1 p).2.2 Q hQ b
  refine ⟨c (ofAdd s), by rw [← hc, ← map_mul c, ← map_mul c, mul_comm], fun H hH hb => ?_, fun l => ?_⟩
  · refine (PadicInt.denseRange_natCast (p := p)).induction_on (p := fun s => c (ofAdd s) ∈ H) s
      (hH.preimage (c.continuous_toFun.comp continuous_ofAdd)) fun n => ?_
    have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
    rw [this, map_pow, hc]
    exact H.pow_mem hb n
  · have := map_apply_ofAdd_eq_conj_of_one c (ContinuousMonoidHom.id _) l.toMonoidHom l.continuous_toFun (toAdd (l b)) 1 (by simp [hc]) s
    have h2 : l (c (ofAdd s)) = ofAdd (toAdd (l b) * s) := by simpa using this
    rw [h2, toAdd_ofAdd, mul_comm]

theorem exists_system_character_normalForm (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p (g + 1) 0 Q) (e : Q →ₜ* Multiplicative ℤ_[p]) : ∃ T : ProPSurfaceGroup p (g + 1) 0 Q,
    (∀ i, toAdd (e (T.a i)) = 0) ∧ (∀ i : Fin g, toAdd (e (T.b i.succ)) = 0) ∧ (IsUnit (toAdd (e (T.b 0))) → toAdd (e (T.b 0)) = 1) ∧
    ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om l m = S.om l m := by
  obtain ⟨a, b, L, h, ha, hb, hL⟩ := exists_handleMove_normalForm (power_condition_of_isProPGroup hK S.pro) e (List.ofFn fun i : Fin g => (S.a i.succ, S.b i.succ)) (S.a 0, S.b 0)
  rw [← List.ofFn_succ (f := fun i => (S.a i, S.b i))] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨f, hf⟩ : ∃ f : Fin (g + 1) → Q × Q, (a, b) :: L = List.ofFn f := by
    rw [List.length_ofFn] at h1
    generalize (a, b) :: L = M at h1
    generalize g + 1 = n at h1
    subst h1
    exact ⟨M.get, (List.ofFn_get M).symm⟩
  rw [hf] at h2 h3 h4
  rw [List.ofFn_succ, List.cons.injEq] at hf
  simp only [List.map_ofFn, List.sum_ofFn, List.forall_mem_ofFn_iff, Function.comp_def] at h2 h3 h4
  obtain ⟨T, k1, k2, -⟩ := hK.2.2.2.2.2.1 p (g + 1) 0 Q S (fun i => (f i).1) (fun i => (f i).2) S.c (by
    have := S.one
    unfold rel at this ⊢
    rw [h2, this]) (by
    set H := Subgroup.closure (Set.range (fun i => (f i).1) ∪ Set.range (fun i => (f i).2) ∪ Set.range fun i => S.c i (ofAdd 1))
    have := h3 H.topologicalClosure H.isClosed_topologicalClosure fun i =>
      ⟨H.le_topologicalClosure (Subgroup.subset_closure (.inl (.inl ⟨i, rfl⟩))),
        H.le_topologicalClosure (Subgroup.subset_closure (.inl (.inr ⟨i, rfl⟩)))⟩
    rw [← dense_closure]
    refine (hK.1 p (g + 1) 0 Q S).mono ?_
    refine (Subgroup.closure_le H.topologicalClosure).2 ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [(this i).1, (this i).2, i.elim0])
  rw [hf.2, List.forall_mem_ofFn_iff] at hL
  have ea : (f 0).1 = a := by rw [← hf.1]
  have eb : (f 0).2 = b := by rw [← hf.1]
  refine ⟨T, fun i => ?_, fun i => ?_, ?_, fun l m => ?_⟩
  · rw [k1]
    refine Fin.cases ?_ (fun i => (hL i).1) i
    simpa only [ea] using ha
  · rw [k2]; exact (hL i).2
  · simpa only [k2, eb] using hb
  · simp only [ProPSurfaceGroup.om, k1, k2]; exact h4 l m

theorem exists_padic_character_eq_on_generators (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (u v : Fin g → ℤ_[p]) : ∃ e : Q →ₜ* Multiplicative ℤ_[p],
    (∀ i, toAdd (e (S.a i)) = u i) ∧ ∀ i, toAdd (e (S.b i)) = v i := by
  have := (hK.2.2.1 p).1
  obtain ⟨e, ⟨h1, h2, -⟩, -⟩ := hK.2.1 p g 0 Q S (Multiplicative ℤ_[p]) (hK.2.2.1 p).2.1 (fun i => ofAdd (u i)) (fun i => ofAdd (v i)) Fin.elim0 (by
    simp [rel])
  exact ⟨e, fun i => by simp [h1], fun i => by simp [h2]⟩

theorem exists_cupForm_eq_eval (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (q : Q) : ∃ e : Q →ₜ* Multiplicative ℤ_[p], ∀ l : Q →ₜ* Multiplicative ℤ_[p], S.om l e = toAdd (l q) := by
  choose α h1 h2 using fun j => exists_padic_character_eq_on_generators hK S (Pi.single j 1) 0
  choose β h3 h4 using fun j => exists_padic_character_eq_on_generators hK S 0 (Pi.single j 1)
  obtain ⟨e, h5, h6⟩ := exists_padic_character_eq_on_generators hK S (fun i => -toAdd (β i q)) fun i => toAdd (α i q)
  refine ⟨e, fun l => ?_⟩
  let f : Q →* Multiplicative ℤ_[p] :=
    { toFun := fun q => ofAdd (∑ i, (toAdd (l (S.a i)) * toAdd (α i q) + toAdd (l (S.b i)) * toAdd (β i q)))
      map_one' := by simp
      map_mul' := fun x y => by
        rw [← ofAdd_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, toAdd_mul]; ring }
  have hf : Continuous f := by
    change Continuous fun q => ofAdd (∑ i, (toAdd (l (S.a i)) * toAdd (α i q) + toAdd (l (S.b i)) * toAdd (β i q)))
    fun_prop
  have := continuous_hom_ext_of_topological_generators (hK.1 p g 0 Q S) f l.toMonoidHom hf l.continuous_toFun (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [f, h1, h3, Pi.single_apply, -ofAdd_sum]
    · simp [f, h2, h4, Pi.single_apply, -ofAdd_sum]
    · exact i.elim0)
  have h7 : l q = f q := by rw [this]; rfl
  rw [h7]
  simp [f, ProPSurfaceGroup.om, h5, h6]

theorem isLocallyConstant_padicInt_toZMod₃ : IsLocallyConstant (PadicInt.toZMod (p := p)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [Metric.ball_mem_nhds a one_pos] with b hb
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
  exact mem_ball_iff_norm.1 hb

theorem exists_character_ker_le_of_index_eq_prime (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (U : OpenSubgroup Q) (hU : U.toSubgroup.index = p) :
    ∃ e : Q →ₜ* Multiplicative ℤ_[p], ∀ x, toAdd (e x) = 0 → x ∈ U := by
  have hp : p.Prime := Fact.out
  obtain ⟨l, h1, h2, h3⟩ : ∃ l : Q →* Multiplicative (ZMod p), IsLocallyConstant l ∧ (∀ x ∈ U.toSubgroup, l x = 1) ∧ l ≠ 1 := by
    by_contra h
    push Not at h
    have := ((hK.2.2.2.1 p Q S.pro U.toSubgroup).1 h).closure_eq
    rw [IsClosed.closure_eq (s := (U.toSubgroup : Set Q)) U.isClosed, Subgroup.coe_eq_univ] at this
    rw [this, Subgroup.index_top] at hU
    exact hp.one_lt.ne hU
  have hle : U.toSubgroup ≤ l.ker := h2
  have hk : l.ker ≤ U.toSubgroup := by
    have h4 := Subgroup.relIndex_mul_index hle
    rw [hU] at h4
    rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ h4) with h | h
    · rw [Subgroup.index_eq_one, MonoidHom.ker_eq_top_iff] at h
      exact (h3 h).elim
    · rw [h, mul_left_eq_self₀, Subgroup.relIndex_eq_one] at h4
      exact h4.resolve_right hp.ne_zero
  choose s hs using ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  obtain ⟨e, h5, h6⟩ := exists_padic_character_eq_on_generators hK S (fun i => s (toAdd (l (S.a i)))) fun i => s (toAdd (l (S.b i)))
  let f : Q →* Multiplicative (ZMod p) :=
    { toFun := fun q => ofAdd (PadicInt.toZMod (toAdd (e q)))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hf : Continuous f := continuous_ofAdd.comp (isLocallyConstant_padicInt_toZMod₃.continuous.comp (continuous_toAdd.comp e.continuous_toFun))
  have := continuous_hom_ext_of_topological_generators (hK.1 p g 0 Q S) f l hf h1.continuous (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [f, h5, hs]
    · simp [f, h6, hs]
    · exact i.elim0)
  refine ⟨e, fun x hx => hk ?_⟩
  rw [MonoidHom.mem_ker, ← this]
  simp [f, hx]
end

theorem characterKernel_of_surfaceGroupBasicProperties : SurfaceGroupBasicProperties → PrimitiveClassStandardisation := by
  intro hK p _ g Q _ _ _ S
  refine ⟨fun q l₀ hl => ?_, fun U hU => ?_⟩
  · obtain ⟨e, he⟩ := exists_cupForm_eq_eval hK S q
    obtain ⟨T, h1, h2, h3, h4⟩ := exists_system_character_normalForm hK S e
    have h5 : ∀ l : Q →ₜ* Multiplicative ℤ_[p], toAdd (l q) = toAdd (l (T.a 0)) * toAdd (e (T.b 0)) := fun l => by
      rw [← he, ← h4, ProPSurfaceGroup.om, Fin.sum_univ_succ]
      simp only [h1, h2, mul_zero, sub_zero, Finset.sum_const_zero, add_zero]
    refine ⟨T, fun l => ?_, h4⟩
    have := h5 l
    rw [h3 (isUnit_of_mul_isUnit_right (h5 l₀ ▸ hl)), mul_one] at this
    exact toAdd.injective this
  · obtain ⟨e, he⟩ := exists_character_ker_le_of_index_eq_prime hK S U hU
    obtain ⟨T, h1, h2, -, h4⟩ := exists_system_character_normalForm hK S e
    refine ⟨T, fun i => he _ (h1 i), fun i hi => he _ ?_, h4⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact h2 j
end ProPGrothendieck.CuspidalExtension
