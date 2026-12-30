import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial Filter Topology IntermediateField

private abbrev germUltrafilter : Ultrafilter ℕ := hyperfilter ℕ
private abbrev ultrapowerField : Type := Germ (germUltrafilter : Filter ℕ) kk
private def ultrapowerMk : (ℕ → kk) →+* ultrapowerField := Germ.coeRingHom _

private def germTendsto (g : ultrapowerField) (z : ℂ) : Prop :=
  ∃ u : ℕ → kk, ultrapowerMk u = g ∧ Tendsto (fun m => (u m : ℂ)) (germUltrafilter : Filter ℕ) (𝓝 z)

private theorem ultrapowerMk_eq_iff {u v : ℕ → kk} : ultrapowerMk u = ultrapowerMk v ↔ u =ᶠ[(germUltrafilter : Filter ℕ)] v :=
  Germ.coe_eq

private theorem ultrapowerMk_surjective : Function.Surjective ultrapowerMk := fun g =>
  Germ.inductionOn g (fun u => ⟨u, rfl⟩)

private theorem tendsto_of_germTendsto {u : ℕ → kk} {z : ℂ} (h : germTendsto (ultrapowerMk u) z) :
    Tendsto (fun m => (u m : ℂ)) (germUltrafilter : Filter ℕ) (𝓝 z) := by
  obtain ⟨v, hv, h⟩ := h
  exact h.congr' ((ultrapowerMk_eq_iff.1 hv).mono fun m hm => by simp only [hm])

private theorem germTendsto_add {g h : ultrapowerField} {y z : ℂ} (a : germTendsto g y) (b : germTendsto h z) :
    germTendsto (g + h) (y + z) := by
  obtain ⟨u, rfl, a⟩ := a
  obtain ⟨v, rfl, b⟩ := b
  exact ⟨u + v, map_add _ _ _, by simpa using a.add b⟩

private theorem germTendsto_mul {g h : ultrapowerField} {y z : ℂ} (a : germTendsto g y) (b : germTendsto h z) :
    germTendsto (g * h) (y * z) := by
  obtain ⟨u, rfl, a⟩ := a
  obtain ⟨v, rfl, b⟩ := b
  exact ⟨u * v, map_mul _ _ _, by simpa using a.mul b⟩

private theorem germTendsto_inv {g : ultrapowerField} {y : ℂ} (a : germTendsto g y) (hy : y ≠ 0) : germTendsto g⁻¹ y⁻¹ := by
  obtain ⟨u, rfl, a⟩ := a
  exact ⟨u⁻¹, rfl, by simpa using a.inv₀ hy⟩

private theorem eq_zero_of_germTendsto_zero {y : ℂ} (a : germTendsto 0 y) : y = 0 := by
  have : germTendsto (ultrapowerMk 0) y := by rwa [map_zero]
  have h := tendsto_of_germTendsto this
  simp only [Pi.zero_apply, ZeroMemClass.coe_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

private theorem germTendsto_const (a : kk) : germTendsto (ultrapowerMk fun _ => a) a := ⟨_, rfl, tendsto_const_nhds⟩

private theorem den_ac : IsAlgClosed kk :=
  (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed

private theorem den_dense (x : ℂ) : ∃ g, germTendsto g x := by
  have hI : Complex.I ∈ kk := by
    change Complex.I ∈ algebraicClosure ℚ ℂ
    rw [mem_algebraicClosure_iff]
    refine ⟨X ^ 2 + C 1, X_pow_add_C_ne_zero two_pos _, by simp⟩
  have hr : ∀ r : ℝ, ∃ g, germTendsto g r := by
    intro r
    obtain ⟨u, -, -, hu⟩ := Real.exists_seq_rat_strictMono_tendsto r
    refine ⟨_, fun m => (u m : kk), rfl, ?_⟩
    have := (Complex.continuous_ofReal.tendsto r).comp hu
    refine (this.mono_left (Nat.hyperfilter_le_atTop)).congr fun m => by simp
  obtain ⟨a, ha⟩ := hr x.re
  obtain ⟨b, hb⟩ := hr x.im
  exact ⟨_, by simpa using germTendsto_add ha (germTendsto_mul hb (germTendsto_const ⟨_, hI⟩))⟩

private theorem den_near (p : kk[X]) (hp : p.Monic) (hd : 0 < p.natDegree) (x : ℂ) :
    ∃ r : kk, p.eval r = 0 ∧ ‖x - r‖ ^ p.natDegree ≤ ‖aeval x p‖ := by
  classical
  have := den_ac
  have hs := IsAlgClosed.splits p
  have hc : p.roots.card = p.natDegree := hs.natDegree_eq_card_roots.symm
  have hne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos, hc]; exact hd
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image _ (fun r : kk => ‖x - r‖₊) hne
  rw [Multiset.mem_toFinset] at hr
  refine ⟨r, (mem_roots hp.ne_zero).1 hr, ?_⟩
  have h1 : ‖aeval x p‖₊ = (p.roots.map fun s : kk => ‖x - s‖₊).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hp]
    rw [map_multiset_prod, Multiset.map_map]
    change nnnormHom _ = _
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ => ?_
    simp
    rfl
  have h2 := Multiset.pow_card_le_prod (s := p.roots.map fun s : kk => ‖x - s‖₊) (a := ‖x - r‖₊)
    (by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hy
      exact hmin s (Multiset.mem_toFinset.2 hs))
  rw [← h1, Multiset.card_map, hc] at h2
  exact_mod_cast h2

private theorem den_root {K : Type} [Field K] [Algebra K ℂ] [Algebra K ultrapowerField]
    (hK : ∀ y : K, germTendsto (algebraMap K ultrapowerField y) (algebraMap K ℂ y)) (p : K[X]) (hp : p.Monic)
    (hd : 0 < p.natDegree) (x : ℂ) (hx : aeval x p = 0) : ∃ g, germTendsto g x ∧ aeval g p = 0 := by
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective ultrapowerMk_surjective (p.map (algebraMap K ultrapowerField))) (hp.map _)
  rw [natDegree_map] at hqd
  have hm : ∀ m, (q.map (Pi.evalRingHom _ m)).natDegree = p.natDegree := fun m => by
    rw [hqm.natDegree_map, hqd]
  choose r hr hle using fun m =>
    den_near (q.map (Pi.evalRingHom _ m)) (hqm.map _) (by rw [hm]; exact hd) x
  have hco : ∀ i, Tendsto (fun m => ((q.coeff i m : kk) : ℂ)) (germUltrafilter : Filter ℕ)
      (𝓝 (algebraMap K ℂ (p.coeff i))) := fun i => by
    apply tendsto_of_germTendsto
    rw [← coeff_map, hq, coeff_map]
    exact hK _
  have hlim : Tendsto (fun m => aeval x (q.map (Pi.evalRingHom _ m))) (germUltrafilter : Filter ℕ) (𝓝 0) := by
    rw [← hx, aeval_eq_sum_range]
    simp only [aeval_eq_sum_range, hm, Algebra.smul_def, coeff_map]
    exact tendsto_finsetSum _ fun i _ => (hco i).mul tendsto_const_nhds
  refine ⟨ultrapowerMk r, ⟨r, rfl, ?_⟩, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlim _ (pow_pos hε p.natDegree)] with m h
    rw [dist_zero_right] at h
    have h2 := hle m
    rw [hm] at h2
    rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ _ hε.le (h2.trans_lt h)
  · rw [aeval_def, eval₂_eq_eval_map, ← hq, eval_map, eval₂_hom]
    have : q.eval r = 0 := by
      funext m
      have := hr m
      rw [eval_map] at this
      exact (eval₂_hom (Pi.evalRingHom _ m) r).symm.trans this
    rw [this, map_zero]

private theorem den_aeval {K : Type} [Field K] [Algebra K ℂ] [Algebra K ultrapowerField]
    (hK : ∀ y : K, germTendsto (algebraMap K ultrapowerField y) (algebraMap K ℂ y)) {g : ultrapowerField} {x : ℂ}
    (h : germTendsto g x) (p : K[X]) : germTendsto (aeval g p) (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hK a
  | add p q hp hq => simpa using germTendsto_add hp hq
  | monomial n a ih => simpa [pow_succ, ← mul_assoc] using germTendsto_mul ih h

private theorem den_step {K : Type} [Field K] [Algebra K ℂ] [Algebra K ultrapowerField]
    (hK : ∀ y : K, germTendsto (algebraMap K ultrapowerField y) (algebraMap K ℂ y)) (x : ℂ) :
    ∃ ψ : K⟮x⟯ →ₐ[K] ultrapowerField, ∀ y, germTendsto (ψ y) y := by
  have h1 : ∃ ψ : K⟮x⟯ →ₐ[K] ultrapowerField, germTendsto (ψ (AdjoinSimple.gen K x)) x := by
    by_cases hx : IsAlgebraic K x
    · have hi := hx.isIntegral
      obtain ⟨g, hg, h0⟩ := den_root hK _ (minpoly.monic hi) (minpoly.natDegree_pos hi) x
        (minpoly.aeval K x)
      refine ⟨(algHomAdjoinIntegralEquiv K hi).symm
        ⟨g, mem_aroots.2 ⟨minpoly.ne_zero hi, h0⟩⟩, ?_⟩
      rw [algHomAdjoinIntegralEquiv_symm_apply_gen]
      exact hg
    · obtain ⟨g, hg⟩ := den_dense x
      have ht : Transcendental K g := by
        rintro ⟨p, hp, h0⟩
        have := den_aeval hK hg p
        rw [h0] at this
        exact hx ⟨p, hp, eq_zero_of_germTendsto_zero this⟩
      refine ⟨(K⟮g⟯.val.comp (RatFunc.algEquivOfTranscendental g ht).toAlgHom).comp
        (RatFunc.algEquivOfTranscendental x hx).symm.toAlgHom, ?_⟩
      change germTendsto ((RatFunc.algEquivOfTranscendental g ht
        ((RatFunc.algEquivOfTranscendental x hx).symm (AdjoinSimple.gen K x)) : K⟮g⟯) : ultrapowerField) x
      rw [RatFunc.algEquivOfTranscendental_symm_gen x hx, RatFunc.algEquivOfTranscendental_X]
      exact hg
  obtain ⟨ψ, hψ⟩ := h1
  refine ⟨ψ, fun ⟨y, hy⟩ => ?_⟩
  induction hy using adjoin_induction with
  | mem y hy => obtain rfl : y = x := hy; exact hψ
  | algebraMap a =>
    have := ψ.commutes a
    exact this ▸ hK a
  | add y z hy hz a b => exact map_add ψ ⟨y, hy⟩ ⟨z, hz⟩ ▸ germTendsto_add a b
  | mul y z hy hz a b => exact map_mul ψ ⟨y, hy⟩ ⟨z, hz⟩ ▸ germTendsto_mul a b
  | inv y hy a =>
    by_cases h : y = 0
    · subst h; simpa using a
    · exact map_inv₀ ψ ⟨y, hy⟩ ▸ germTendsto_inv a h

private theorem den_hom (S : Finset ℂ) : ∃ ψ : adjoin kk (S : Set ℂ) →+* ultrapowerField,
    (∀ a : kk, ψ (algebraMap kk _ a) = ultrapowerMk fun _ => a) ∧ ∀ y, germTendsto (ψ y) y := by
  refine induction_on_adjoin_finset S (fun K => ∃ ψ : K →+* ultrapowerField,
    (∀ a : kk, ψ (algebraMap kk _ a) = ultrapowerMk fun _ => a) ∧ ∀ y, germTendsto (ψ y) y) ?_ ?_
  · let ψ := (ultrapowerMk.comp (Pi.constRingHom ℕ kk)).comp (botEquiv kk ℂ).toAlgHom.toRingHom
    have h : ∀ a : kk, ψ (algebraMap kk _ a) = ultrapowerMk fun _ => a := fun a => by
      simp [ψ]; rfl
    refine ⟨ψ, h, fun y => ?_⟩
    obtain ⟨a, rfl⟩ := (botEquiv kk ℂ).symm.surjective y
    rw [botEquiv_symm, h]
    exact germTendsto_const a
  · rintro K x - ⟨φ, h1, h2⟩
    let _ := φ.toAlgebra
    obtain ⟨ψ, hψ⟩ := den_step (K := K) h2 x
    refine ⟨ψ.toRingHom, fun a => ?_, hψ⟩
    rw [← h1]
    exact ψ.commutes (algebraMap kk K a)

theorem b1_den : AlgebraicPointsDense := by
  classical
  intro n _ c η hη
  have := Fintype.ofFinite n
  obtain ⟨ψ, h1, h2⟩ := den_hom (Finset.univ.image c)
  let e : n → adjoin kk ((Finset.univ.image c : Finset ℂ) : Set ℂ) := fun i =>
    ⟨c i, subset_adjoin _ _ (by simp)⟩
  choose u hu hl using fun i => h2 (e i)
  have key : ∀ F : MvPolynomial n kk, ψ (MvPolynomial.aeval e F) =
      ultrapowerMk fun m => MvPolynomial.aeval (fun i => u i m) F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a => simpa using h1 a
    | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add]; congr 1; funext m; simp
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, ← hu, ← map_mul]; congr 1; funext m; simp
  have ev : ∀ F : MvPolynomial n kk, MvPolynomial.aeval c F = 0 →
      ∀ᶠ m in (germUltrafilter : Filter ℕ), MvPolynomial.aeval (fun i => (u i m : ℂ)) F = 0 := by
    intro F hF
    have h0 : MvPolynomial.aeval e F = 0 := by
      apply (algebraMap _ ℂ).injective
      rw [← MvPolynomial.aeval_algebraMap_apply, map_zero]
      exact hF
    have h := key F
    rw [h0, map_zero, ← map_zero ultrapowerMk] at h
    filter_upwards [ultrapowerMk_eq_iff.1 h] with m hm
    have := MvPolynomial.aeval_algebraMap_apply ℂ (fun i => u i m) F
    rw [← hm, Pi.zero_apply, map_zero] at this
    exact this
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval c : MvPolynomial n kk →ₐ[kk] ℂ))
  have e1 : ∀ᶠ m in (germUltrafilter : Filter ℕ), ∀ F ∈ s,
      MvPolynomial.aeval (fun i => (u i m : ℂ)) F = 0 := by
    rw [eventually_all_finset]
    intro F hF
    apply ev
    have : F ∈ RingHom.ker (MvPolynomial.aeval c : MvPolynomial n kk →ₐ[kk] ℂ) :=
      hs ▸ Submodule.subset_span hF
    exact this
  have e2 : ∀ᶠ m in (germUltrafilter : Filter ℕ), ∀ i, ‖(u i m : ℂ) - c i‖ < η := by
    rw [eventually_all]
    intro i
    simpa [dist_eq_norm] using Metric.tendsto_nhds.1 (hl i) η hη
  obtain ⟨m, m1, m2⟩ := (e1.and e2).exists
  refine ⟨fun i => u i m, fun i => ⟨(u i m).2, m2 i⟩, fun F hF => ?_⟩
  have hle : RingHom.ker (MvPolynomial.aeval c : MvPolynomial n kk →ₐ[kk] ℂ) ≤
      RingHom.ker (MvPolynomial.aeval (fun i => (u i m : ℂ)) : MvPolynomial n kk →ₐ[kk] ℂ) := by
    rw [← hs]
    exact Submodule.span_le.2 fun G hG => m1 G hG
  exact hle hF

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
