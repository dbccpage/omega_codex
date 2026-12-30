import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness

namespace ArtinSoluble.R.Main

open IsLocalRing

structure LocalExt (Λ : Type) [CommRing Λ] where
  A : Type
  [commRing : CommRing A]
  [isLocalRing : IsLocalRing A]
  [isNoetherianRing : IsNoetherianRing A]
  [isAdicComplete : IsAdicComplete (maximalIdeal A) A]
  [algebra : Algebra Λ A]
  isLocalHom : IsLocalHom (algebraMap Λ A)
  injective : Function.Injective (algebraMap Λ A)
  residue : ∀ a : A, ∃ l : Λ, a - algebraMap Λ A l ∈ maximalIdeal A

attribute [instance] LocalExt.commRing LocalExt.isLocalRing LocalExt.isNoetherianRing LocalExt.isAdicComplete
  LocalExt.algebra LocalExt.isLocalHom

variable {Λ B : Type} [CommRing Λ] [CommRing B] [Algebra Λ B]

noncomputable def LocalExt.quot [Nontrivial Λ] (E : LocalExt Λ) (J : Ideal E.A)
    (h : J.comap (algebraMap Λ E.A) = ⊥) : LocalExt Λ :=
  have hinj : Function.Injective (algebraMap Λ (E.A ⧸ J)) := (injective_iff_map_eq_zero _).2 fun a ha =>
    Ideal.mem_bot.1 (h.le (Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ha)))
  haveI : Nontrivial (E.A ⧸ J) := hinj.nontrivial
  haveI : IsLocalRing (E.A ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  { A := E.A ⧸ J
    isAdicComplete := (CA.isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).isAdicComplete
    isLocalHom := RingHom.isLocalHom_comp (Ideal.Quotient.mk J) (algebraMap Λ E.A)
    injective := hinj
    residue := fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨l, hl⟩ := E.residue a
      exact ⟨l, map_nonunit (Ideal.Quotient.mk J) _ hl⟩ }

theorem LocalExt.exists_domain [IsDomain Λ] (E : LocalExt Λ) :
    ∃ (D : LocalExt Λ) (q : E.A →ₐ[Λ] D.A), IsDomain D.A ∧ Function.Surjective q := by
  obtain ⟨P, hP, h⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective E.injective ⊥
    (by simp [IsDomain.minimalPrimes_eq_singleton_bot])
  exact ⟨E.quot P h, Ideal.Quotient.mkₐ Λ P, Ideal.Quotient.isDomain P, Ideal.Quotient.mk_surjective⟩

theorem exists_eval {σ : Type} [Finite σ] (I : Ideal B) [IsAdicComplete I B] (a : σ → B) (ha : ∀ i, a i ∈ I) :
    ∃ e : MvPowerSeries σ Λ →ₐ[Λ] B, (∀ i, e (.X i) = a i) ∧
      ∀ f, e f - algebraMap Λ B (MvPowerSeries.constantCoeff f) ∈ I := by
  let _ : WithIdeal B := ⟨I⟩
  let _ : WithIdeal Λ := ⟨⊥⟩
  have : DiscreteTopology Λ := is_bot_adic_iff.1 rfl
  have hI : IsAdic I := rfl
  obtain ⟨_, _⟩ := hI.isAdicComplete_iff.1 ‹_›
  have : ContinuousSMul Λ B := continuousSMul_of_algebraMap _ _ continuous_of_discreteTopology
  have h : MvPowerSeries.HasEval a := ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (ha i), by simp⟩
  refine ⟨MvPowerSeries.aeval h, fun i => by simp [MvPowerSeries.coe_aeval], fun f => ?_⟩
  classical
  have hs := (MvPowerSeries.hasSum_aeval (R := Λ) h f).sub
    (hasSum_ite_eq (0 : σ →₀ ℕ) (algebraMap Λ B (MvPowerSeries.constantCoeff f)))
  have hc : IsClosed (I : Set B) := AddSubgroup.isClosed_of_isOpen I.toAddSubgroup (by
    simpa using (isAdic_iff.1 hI).1 1)
  refine hc.mem_of_tendsto hs (.of_forall fun s => I.sum_mem fun d _ => ?_)
  by_cases hd : d = 0
  · simp [hd, Algebra.smul_def]
  · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hd
    simp only [hd, if_false, sub_zero]
    exact I.smul_of_tower_mem _ (Ideal.prod_mem _ hi
      (I.pow_mem_of_mem (ha i) _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))))

section Chevalley

variable {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
  (I : Ideal B) [IsHausdorff I B] (j : A →+* B)

theorem eq_zero_of_mem_pow {b : B} (h : ∀ n, b ∈ I ^ n) : b = 0 :=
  IsHausdorff.haus ‹_› b fun n => by simpa [SModEq.zero] using h n

theorem exists_comap_le (hj : Function.Injective j) (n : ℕ) : ∃ m, (I ^ m).comap j ≤ maximalIdeal A ^ n := by
  refine CA.chevalley (fun m => (I ^ m).comap j)
    (Antitone.directed_ge fun a b h => Ideal.comap_mono (Ideal.pow_le_pow_right h)) ?_ n
  refine eq_bot_iff.2 fun x hx => hj ?_
  rw [map_zero]
  exact eq_zero_of_mem_pow I fun n => Ideal.mem_iInf.1 hx n

theorem mem_range_of_approx (hj : Function.Injective j) (hk : maximalIdeal A ≤ (I.comap j).radical) {b : B}
    (h : ∀ n, ∃ a, j a - b ∈ I ^ n) : ∃ a, j a = b := by
  choose a ha using h
  choose m hm using exists_comap_le I j hj
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hk (Ideal.fg_of_isNoetherianRing _)
  let M n := n + ∑ i ∈ Finset.range (n + 1), m i
  have hM {i n} (h : i ≤ n) : j (a (M n)) - b ∈ I ^ m i := Ideal.pow_le_pow_right (le_add_left
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega)))) (ha _)
  obtain ⟨x, hx⟩ := IsPrecomplete.prec (I := maximalIdeal A) inferInstance (f := fun n => a (M n))
    (fun {i n} h => by
      simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact hm i (by simpa using sub_mem (hM le_rfl) (hM h)))
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hx
  refine ⟨x, sub_eq_zero.1 (eq_zero_of_mem_pow I fun n => ?_)⟩
  have h1 : j (a (M (k * n + n)) - x) ∈ I ^ n := Ideal.le_comap_pow j n (Ideal.pow_right_mono hk n (by
    rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega) (hx (k * n + n))))
  have h2 : j (a (M (k * n + n))) - b ∈ I ^ n := Ideal.pow_le_pow_right (by simp only [M]; omega) (ha _)
  simpa using sub_mem h2 h1

end Chevalley

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

variable (Λ) in
noncomputable def LocalExt.powerSeries (σ : Type) [Finite σ] : LocalExt Λ where
  A := MvPowerSeries σ Λ
  isLocalHom := ⟨fun a ha => by simpa [MvPowerSeries.algebraMap_apply] using ha.map MvPowerSeries.constantCoeff⟩
  injective := fun a b h => by simpa [MvPowerSeries.algebraMap_apply] using congrArg MvPowerSeries.constantCoeff h
  residue := fun f => ⟨f.constantCoeff, by
    simp [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply]⟩

variable (I : Ideal B) [IsAdicComplete I B] (hinj : Function.Injective (algebraMap Λ B))
  (hI : maximalIdeal Λ ≤ (I.comap (algebraMap Λ B)).radical)

include hinj hI

theorem exists_localExt {σ : Type} [Finite σ] (a : σ → B) (ha : ∀ i, ∃ l, a i - algebraMap Λ B l ∈ I) :
    ∃ (E : LocalExt Λ) (j : E.A →ₐ[Λ] B), Function.Injective j ∧ (∀ i, ∃ x, j x = a i) ∧
      maximalIdeal E.A ≤ (I.comap j.toRingHom).radical := by
  choose l hl using ha
  obtain ⟨e, he, he0⟩ := exists_eval (Λ := Λ) I _ hl
  have hk : (RingHom.ker e).comap (algebraMap Λ (MvPowerSeries σ Λ)) = ⊥ :=
    eq_bot_iff.2 fun x hx => hinj (by simpa using hx)
  refine ⟨(LocalExt.powerSeries Λ σ).quot _ hk, Ideal.kerLiftAlg e, Ideal.kerLiftAlg_injective e,
    fun i => ⟨Ideal.Quotient.mk (RingHom.ker e) (.X i + algebraMap Λ _ (l i)), ?_⟩, fun x hx => ?_⟩
  · change e _ = _
    simp [he]
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := RingHom.ker e) x
    have h0 : f.constantCoeff ∈ maximalIdeal Λ := fun h =>
      hx ((MvPowerSeries.isUnit_iff_constantCoeff.2 h).map (Ideal.Quotient.mk (RingHom.ker e)))
    rw [← Ideal.comap_radical] at hI ⊢
    change e f ∈ I.radical
    simpa using I.radical.add_mem (Ideal.le_radical (he0 f)) (hI h0)

theorem exists_descent {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι B)
    (hres : ∀ g i k, ∃ l, ρ g i k - algebraMap Λ B l ∈ I) {s : Set G} (hs : s.Finite)
    (hgen : ∀ n g, ∃ h ∈ Subgroup.closure s, ∀ i k, ρ h i k - ρ g i k ∈ I ^ n) :
    ∃ (E : LocalExt Λ) (j : E.A →ₐ[Λ] B) (ρ' : G →* Matrix ι ι E.A), Function.Injective j ∧
      (∀ g i k, j (ρ' g i k) = ρ g i k) ∧ maximalIdeal E.A ≤ (I.comap j.toRingHom).radical ∧
      ∀ n, ∃ m, (I ^ m).comap j.toRingHom ≤ maximalIdeal E.A ^ n := by
  have := (hs.union hs.inv).to_subtype
  obtain ⟨E, j, hj, hx, hk⟩ := exists_localExt I hinj hI
    (fun x : ↥(s ∪ s⁻¹) × ι × ι => ρ x.1 x.2.1 x.2.2) fun _ => hres ..
  have h1 : ∀ h ∈ Subgroup.closure s, ∀ i k, ρ h i k ∈ j.range := by
    intro h hh
    induction hh using Subgroup.closure_induction'' with
    | mem g hg => exact fun i k => hx (⟨g, .inl hg⟩, i, k)
    | inv_mem g hg => exact fun i k => hx (⟨g⁻¹, .inr (by simpa)⟩, i, k)
    | one => intro i k; rw [map_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
    | mul a b _ _ ha hb =>
      intro i k; rw [map_mul, Matrix.mul_apply]; exact sum_mem fun _ _ => mul_mem (ha ..) (hb ..)
  have h2 : ∀ g i k, ∃ x, j x = ρ g i k := fun g i k => mem_range_of_approx I j.toRingHom hj hk fun n => by
    obtain ⟨h, hh, e⟩ := hgen n g
    obtain ⟨x, hx⟩ := h1 h hh i k
    exact ⟨x, hx ▸ e i k⟩
  choose r hr using h2
  refine ⟨E, j, ⟨⟨fun g => Matrix.of (r g), ?_⟩, fun a b => ?_⟩, hj, hr, hk, exists_comap_le I _ hj⟩
  · ext i k; apply hj; simp [hr, Matrix.one_apply]
  · ext i k; apply hj; simp [hr, Matrix.mul_apply]

end ArtinSoluble.R.Main
