import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
theorem rel_central_eq_one_iff_sum_eq_zero {R : Type} [CommRing R] {g n : ℕ} (u v : Fin g → mu_H R) (w : Fin n → R) : rel u v (fun i => mu_c (ofAdd (w i))) = 1 ↔
    ∑ i, ((u i).x * (v i).y - (v i).x * (u i).y) + ∑ i, ((u i).x' * (v i).y' - (v i).x' * (u i).y') + ∑ i, w i = 0 := by
  have h (i) : u i * v i * (u i)⁻¹ * (v i)⁻¹ = mu_c (ofAdd ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y'))) := by
    change _ = mu_H.mk _ _ _ _ _
    ext <;> simp only [mu_m, mu_i, toAdd_ofAdd] <;> ring
  have : rel u v (fun i => mu_c (ofAdd (w i))) = mu_c (ofAdd (∑ i, ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y')) + ∑ i, w i)) := by
    rw [rel, ofAdd_add, map_mul, ofAdd_sum, ofAdd_sum, ← List.prod_ofFn, ← List.prod_ofFn, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    simp [h, Function.comp_def]
  rw [this, Finset.sum_add_distrib]
  exact ⟨fun h => congrArg mu_H.z h, fun h => by rw [h]; exact map_one _⟩
theorem eq_central_of_isConj {R : Type} [CommRing R] (r : Multiplicative R) (x : mu_H R) (h : IsConj (mu_c r) x) : x = mu_c r := by
  obtain ⟨y, rfl⟩ := isConj_iff.1 h
  change y * mu_H.mk _ _ _ _ _ * y⁻¹ = mu_H.mk _ _ _ _ _
  ext <;> simp only [mu_m, mu_i] <;> ring
section
variable {p : ℕ} [Fact p.Prime] {g n n' : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]
  (T : ProPSurfaceGroup p g n' P) (S : ProPSurfaceGroup p g n F) (φ : P →ₜ* F)
omit [Pf P] in
theorem surfaceCharacter_key (l m l' m' : F →ₜ* Multiplicative ℤ_[p]) (τ : Fin n → ℤ_[p]) (τ' : Fin n' → ℤ_[p])
    (h1 : ∀ i t, l (S.c i t) = 1) (h2 : ∀ i t, m (S.c i t) = 1) (h3 : ∀ i t, l' (S.c i t) = 1) (h4 : ∀ i t, m' (S.c i t) = 1)
    (H : ∀ k (t : F →* mu_H (ZMod (p ^ k))), IsLocallyConstant t → (∀ i, t (S.c i (ofAdd 1)) = mu_c (ofAdd (PadicInt.toZModPow k (τ i)))) →
      ∀ i, t (φ (T.c i (ofAdd 1))) = mu_c (ofAdd (PadicInt.toZModPow k (τ' i))))
    (h : S.om l m + S.om l' m' + ∑ i, τ i = 0) : T.om (l ∘ φ) (m ∘ φ) + T.om (l' ∘ φ) (m' ∘ φ) + ∑ i, τ' i = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r := PadicInt.toZModPow (p := p) k
  have : Finite (mu_H (ZMod (p ^ k))) := Finite.of_equiv _ mu_e.symm
  let f (q : F) : mu_H (ZMod (p ^ k)) := ⟨r (toAdd (l q)), r (toAdd (l' q)), r (toAdd (m q)), r (toAdd (m' q)), 0⟩
  obtain ⟨t, ⟨t0, t1, t2, t3⟩, -⟩ := S.univ (mu_H (ZMod (p ^ k))) (IsPGroup.of_card (n := k + (k + (k + (k + k)))) (by
    rw [Nat.card_congr mu_e]; simp [pow_add])) (fun i => f (S.a i)) (fun i => f (S.b i)) (fun i => mu_c (ofAdd (r (τ i)))) (by
      rw [rel_central_eq_one_iff_sum_eq_zero]; simpa [ProPSurfaceGroup.om] using congrArg r h)
  have lc (l : F →ₜ* Multiplicative ℤ_[p]) : IsLocallyConstant fun q => r (toAdd (l q)) := (isLocallyConstant_toZModPow₉ k).comp_continuous (by fun_prop)
  have e := locallyConstant_hom_ext_of_dense_closure S.dense (mu_p.comp t) (MonoidHom.mk' (fun q => mu_p (f q)) fun a b => by simp [mu_p, f, ← ofAdd_add])
    (t0.comp mu_p) (((lc l).prodMk ((lc l').prodMk ((lc m).prodMk (lc m')))).comp ofAdd) (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact congrArg mu_p (t1 i)
      · exact congrArg mu_p (t2 i)
      · refine (congrArg mu_p (t3 i)).trans ?_
        simp [mu_p, mu_c, f, h1, h2, h3, h4])
  have e' (q) : ((t q).x, (t q).x', (t q).y, (t q).y') = ((f q).x, (f q).x', (f q).y, (f q).y') := DFunLike.congr_fun e q
  simp only [Prod.mk.injEq] at e'
  have h2 := map_rel T.a T.b (fun i => T.c i (ofAdd 1)) (t.comp φ.toMonoidHom)
  rw [T.one, map_one, eq_comm] at h2
  replace h2 := (rel_central_eq_one_iff_sum_eq_zero _ _ fun i => r (τ' i)).1 ((congrArg _ (funext fun i => (H k t t0 t3 i).symm)).trans h2)
  simp only [MonoidHom.comp_apply, e'] at h2
  simpa [ProPSurfaceGroup.om] using h2
omit [Pf F] in
theorem map_eq_one_of_mem_closure_normalClosure_cusps {D : Type} [Group D] (t : F →* D) (ht : IsLocallyConstant t) (h : ∀ i, t (S.c i (ofAdd 1)) = 1) (x : F)
    (hx : x ∈ closure (Subgroup.normalClosure (Set.range fun i' => S.c i' (ofAdd 1)) : Set F)) : t x = 1 :=
  closure_minimal (t := (t.ker : Set F)) (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; exact h i)) (ht.isClosed_fiber 1) hx
theorem exists_padic_character_trivial_on_cusps (u v : Fin g → ℤ_[p]) : ∃ l : F →ₜ* Multiplicative ℤ_[p], (∀ i, l (S.a i) = ofAdd (u i)) ∧ (∀ i, l (S.b i) = ofAdd (v i)) ∧ ∀ i t, l (S.c i t) = 1 := by
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨l, ⟨a1, a2, a3⟩, -⟩ := surfaceUniversalProperty_holds p _ _ F S (Multiplicative ℤ_[p]) (padicPowersInProPGroups_holds p).2.1 (fun i => ofAdd (u i)) (fun i => ofAdd (v i)) (fun _ => 1) (by simp [rel])
  exact ⟨l, a1, a2, fun i t => map_ofAdd_eq_ofAdd_mul_of_map_one l.toMonoidHom l.continuous _ 1 1 (a3 i) (toAdd t)⟩
end
theorem surfaceGroups_EO_holds : TwoSurfaceGroupsLemma := by
  classical
  intro p _ g n n' P F _ _ _ _ _ _ T S φ
  rcases g with _ | g
  · exact ⟨0, fun _ => ⟨fun l m _ _ => by simp [ProPSurfaceGroup.om], fun _ h => absurd h (lt_irrefl _), fun _ _ _ h => absurd h (lt_irrefl _)⟩⟩
  obtain ⟨l0, a1, a2, a3⟩ := exists_padic_character_trivial_on_cusps S (Pi.single 0 1) 0
  obtain ⟨m0, b1, b2, b3⟩ := exists_padic_character_trivial_on_cusps S 0 1
  have h0 : S.om l0 m0 = 1 := by simp [ProPSurfaceGroup.om, a1, a2, b1, b2, Fin.sum_univ_succ]
  refine ⟨T.om (l0 ∘ φ) (m0 ∘ φ), fun hc => ?_⟩
  have k1 : ∀ l m : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l (S.c i t) = 1) → (∀ i t, m (S.c i t) = 1) →
      T.om (l ∘ φ) (m ∘ φ) = T.om (l0 ∘ φ) (m0 ∘ φ) * S.om l m := fun l m hl hm => by
    let l' : F →ₜ* Multiplicative ℤ_[p] :=
      { toFun t := ofAdd (-S.om l m * toAdd (l0 t)), map_one' := by simp, map_mul' s t := by rw [map_mul l0, toAdd_mul, mul_add, ofAdd_add], continuous_toFun := by fun_prop }
    have hl' (q) : toAdd (l' q) = -S.om l m * toAdd (l0 q) := rfl
    have e : T.om (l' ∘ φ) (m0 ∘ φ) = -S.om l m * T.om (l0 ∘ φ) (m0 ∘ φ) := by
      rw [ProPSurfaceGroup.om, ProPSurfaceGroup.om.eq_1 T, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp, hl']; ring
    have e' : S.om l' m0 = -S.om l m * S.om l0 m0 := by
      rw [ProPSurfaceGroup.om, ProPSurfaceGroup.om.eq_1 S l0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hl']; ring
    have := surfaceCharacter_key T S φ l m l' m0 0 0 hl hm (fun i t => toAdd.injective (by rw [hl', a3]; simp)) b3
      (fun k t t0 t3 i => by simpa using map_eq_one_of_mem_closure_normalClosure_cusps S t t0 (fun i => by simpa using t3 i) _ (hc i)) (by rw [e', h0]; simp)
    rw [e] at this
    simp only [Pi.zero_apply, Finset.sum_const_zero] at this
    linear_combination this
  refine ⟨k1, fun hs _ => ?_, fun v s hn _ h1 h2 => ?_⟩
  · have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
    let r := PadicInt.toZModPow (p := p) 1
    obtain ⟨σ, hσ⟩ := (ZMod.ringHom_surjective r).hasRightInverse
    choose L L1 L2 L3 using fun w : (Fin (g + 1) → ZMod (p ^ 1)) × (Fin (g + 1) → ZMod (p ^ 1)) => exists_padic_character_trivial_on_cusps S (σ ∘ w.1) (σ ∘ w.2)
    let ρ (w) : F →* Multiplicative (ZMod (p ^ 1)) := (AddMonoidHom.toMultiplicative r.toAddMonoidHom).comp (L w).toMonoidHom
    have lc (w) : IsLocallyConstant (ρ w) := ((isLocallyConstant_toZModPow₉ 1).comp_continuous (f := fun q => toAdd (L w q)) (by fun_prop)).comp ofAdd
    have hρ (w q) : ρ w q = ofAdd (r (toAdd (L w q))) := rfl
    let Φ (w) : (Fin (g + 1) → ZMod (p ^ 1)) × (Fin (g + 1) → ZMod (p ^ 1)) := (fun i => r (toAdd (L w (φ (T.a i)))), fun i => r (toAdd (L w (φ (T.b i)))))
    have hi : Function.Injective Φ := fun w w' h => by
      have e := locallyConstant_hom_ext_of_dense_closure T.dense ((ρ w).comp φ.toMonoidHom) ((ρ w').comp φ.toMonoidHom) ((lc w).comp_continuous φ.continuous) ((lc w').comp_continuous φ.continuous) (by
        rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact congrArg ofAdd (congrFun (congrArg Prod.fst h) i)
        · exact congrArg ofAdd (congrFun (congrArg Prod.snd h) i)
        · exact (map_eq_one_of_mem_closure_normalClosure_cusps S _ (lc w) (fun i => by simp [hρ, L3]) _ (hc i)).trans (map_eq_one_of_mem_closure_normalClosure_cusps S _ (lc w') (fun i => by simp [hρ, L3]) _ (hc i)).symm)
      have e' : ∀ q, ρ w q = ρ w' q := hs.forall.2 fun q => DFunLike.congr_fun e q
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · simpa [hρ, L1, hσ _] using e' (S.a i)
      · simpa [hρ, L2, hσ _] using e' (S.b i)
    obtain ⟨w, hw⟩ := Finite.injective_iff_surjective.1 hi (Pi.single 0 1, 0)
    obtain ⟨w', hw'⟩ := Finite.injective_iff_surjective.1 hi (0, 1)
    have := congrArg r (k1 _ _ (L3 w) (L3 w'))
    simp only [Φ, Prod.mk.injEq, funext_iff] at hw hw'
    have e : r (T.om (L w ∘ φ) (L w' ∘ φ)) = 1 := by simp [ProPSurfaceGroup.om, hw, hw', Fin.sum_univ_succ]
    by_contra hu
    have z : r (T.om (l0 ∘ φ) (m0 ∘ φ)) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]; exact hu
    rw [e, map_mul, z, zero_mul] at this
    exact one_ne_zero this
  · have := surfaceCharacter_key T S φ l0 m0 1 1 (Pi.single ⟨0, hn⟩ (-1)) (Pi.single (s ⟨0, hn⟩) (-v)) a3 b3 (fun _ _ => rfl) (fun _ _ => rfl)
      (fun k t t0 t3 i => ?_) (by rw [h0]; simp [ProPSurfaceGroup.om])
    · have e : T.om ((1 : F →ₜ* Multiplicative ℤ_[p]) ∘ φ) ((1 : F →ₜ* Multiplicative ℤ_[p]) ∘ φ) = 0 := by simp [ProPSurfaceGroup.om]
      rw [e] at this
      simpa [add_neg_eq_zero] using this
    by_cases hi : i ∈ Set.range s
    · obtain ⟨i, rfl⟩ := hi
      have e : (Pi.single (s ⟨0, hn⟩) (-v) : Fin n' → ℤ_[p]) (s i) = v * (Pi.single ⟨0, hn⟩ (-1) : Fin n → ℤ_[p]) i := by
        simp [Pi.single_apply]
      rw [e]
      have t4 := t3 i
      generalize (Pi.single ⟨0, hn⟩ (-1) : Fin n → ℤ_[p]) i = a at t4
      refine eq_central_of_isConj _ _ ?_
      have sc : ∀ v : ℤ_[p], t (S.c i (ofAdd v)) = mu_c (ofAdd (PadicInt.toZModPow k (v * a))) := fun v => by
        let _ : TopologicalSpace (mu_H (ZMod (p ^ k))) := ⊥
        have : DiscreteTopology (mu_H (ZMod (p ^ k))) := ⟨rfl⟩
        refine PadicInt.denseRange_natCast.induction_on v (isClosed_eq ?_ ?_) fun m => ?_
        · exact t0.continuous.comp ((S.c i).continuous.comp continuous_ofAdd)
        · exact (((isLocallyConstant_toZModPow₉ k).comp_continuous (f := fun v => v * a) (by fun_prop)).comp fun z => mu_c (ofAdd z)).continuous
        · rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, t4, ← map_pow, ← ofAdd_nsmul]; simp
      rw [← sc]
      exact t.map_isConj (h1 i)
    · rw [h2 i hi, Pi.single_eq_of_ne (fun h => hi ⟨_, h.symm⟩)]; simp
end ProPGrothendieck.CuspidalExtension
