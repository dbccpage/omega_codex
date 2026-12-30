import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.Part01

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F G : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] [Group G] [TopologicalSpace G] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
theorem continuous_of_isClosed_graph₂ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {f : X → Y} {S : Set (X × Y)} (c : IsClosed S) (h : ∀ z, z ∈ S ↔ f z.1 = z.2) : Continuous f := continuous_iff_isClosed.2 fun D d => by
  convert isClosedMap_fst_of_compactSpace _ (c.inter (d.preimage continuous_snd)) using 1
  ext; simp [h]
def K0 : Subgroup P where
  carrier := {f | f ∈ Λ.H 1 ∧ ∀ k r, Λ.pr 1 f k (.const _ r) = 0}
  one_mem' := ⟨one_mem _, fun _ _ => (Λ.ker _ _ (one_mem _)).1 (one_mem _) _ _⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun k r => by rw [Λ.mul _ _ _ _ a.1 _ b.1, a.2, b.2, add_zero]⟩
  inv_mem' a := ⟨inv_mem a.1, fun k r => by rw [filtration_pr_inv₂ Λ _ _ _ _ a.1, a.2, neg_zero]⟩
theorem k0_m {f} (h : f ∈ K0 Λ) (l) (o : f ∈ Λ.H (l + 1)) : M0 (Λ.pr (l + 1) f) := l.casesOn (fun o => ⟨Λ.ms _ _ o, h.2⟩) (fun l => nn_mass Λ l f) o
theorem k0_l (h2 : Λ.J2) {a} (ha : a ≠ 0) {f} (m : f ∈ K0 Λ) (j) (h : f * A.c a * f⁻¹ * (A.c a)⁻¹ ∈ Λ.H (j + 2)) : f ∈ Λ.H (j + 1) := by
  induction j with
  | zero => exact m.1
  | succ l ih =>
    have h1 := ih (Λ.anti _ h)
    have m0 := k0_m Λ m l h1
    refine (Λ.ker _ _ h1).2 fun k φ => ?_
    obtain ⟨f, c, rfl⟩ := exists_continuous_lift_locallyConstant_zmod φ
    refine apply_eq_zero_of_forall_toZModPow_mul_eq_zero m0.1 ha f c (fun k => (CL_of p F l _ (fun _ _ => 0) ⟨Mz_toZModPow_mul m0.1 a, fun k r => by rw [m0.2, mul_zero]⟩ fun k φ ψ hψ => ?_).2 (fun _ _ => rfl) k _) k
    rw [← h2 l _ h1 a k φ ψ hψ, (Λ.ker _ _ (Λ.anti _ h)).1 h]
theorem k0_u (h2 : Λ.J2) {a} (ha : a ≠ 0) {f f'} (m : f ∈ K0 Λ) (m' : f' ∈ K0 Λ) (h : f * A.c a * f⁻¹ = f' * A.c a * f'⁻¹) : f = f' := (inv_mul_eq_one.1 (Λ.sep _ fun j => Λ.anti _
  (k0_l Λ h2 ha (mul_mem (inv_mem m') m) j (by rw [show f'⁻¹ * f * A.c a * (f'⁻¹ * f)⁻¹ = f'⁻¹ * (f * A.c a * f⁻¹) * f' by group, h]; simp [mul_assoc])))).symm
theorem commutator_cusp_mem_filtration_succ {j f} (h : f ∈ Λ.H j) (a) : f * A.c a * f⁻¹ * (A.c a)⁻¹ ∈ Λ.H (j + 1) := by simpa [mul_assoc] using inv_mem (Λ.comm _ _ (map_lastCusp_eq_one A a) _ h)
theorem pr_mul_conj_eq_pr {j a t f} (u : a ∈ Λ.H (j + 1)) (v : t ∈ A.N) (h : f ∈ Λ.H j) (k φ) : Λ.pr j (a * (t * f * t⁻¹)) k φ = Λ.pr j f k φ := by
  rw [Λ.mul _ _ _ _ (Λ.anti _ u) _ ((Λ.no _).conj_mem _ h t), (Λ.ker _ _ (Λ.anti _ u)).1 u, zero_add, filtration_pr_conj₂ Λ _ k φ φ _ _ h fun s => by rw [show A.φ t = 1 from v]; simp]
variable {x : Multiplicative ℤ_[p] →ₜ* P} {σ : G →* MulAut P} {ac : G →* MulAut F} {χ : G →* ℤ_[p]ˣ} {C : Multiplicative ℤ_[p] →ₜ* G} (h : IsTwoCuspAction A x σ ac χ C)
include h
omit [Pf F] in
theorem IsTwoCuspAction.c1 (e) : Continuous (σ e) := h.ct.comp (continuous_const.prodMk continuous_id)
theorem IsTwoCuspAction.c2 (e) : Continuous (ac e) := (A.φ.continuous.isClosedMap.isQuotientMap A.φ.continuous A.onto).continuous_iff.2 ((A.φ.continuous.comp (h.c1 e)).congr (h.ph e))
omit [Pf F] in
theorem IsTwoCuspAction.en (e) {j f} (o : f ∈ Λ.H j) : σ e f ∈ Λ.H j ∧ ∀ k φ ψ, IsScaledPullback (χ e ^ j) (ac e ∘ ·) φ ψ → Λ.pr j (σ e f) k φ = Λ.pr j f k ψ := Λ.en (σ e).toMonoidHom (χ e) (ac e) ⟨h.c1 e, fun q => (h.sy e).elim fun κ a =>
  ⟨σ e q * κ, by rw [map_mul, h.ph, show A.φ κ = 1 from a.1, mul_one], show σ e _ = _ by rw [map_mul, map_mul, map_inv, a.2, mul_one]; group⟩⟩ j f o
omit [Pf F] in
theorem IsTwoCuspAction.enC (s) {j f} (o : f ∈ Λ.H j) (k φ ψ) (e : IsScaledPullback 1 (cj A x s) φ ψ) : Λ.pr j (σ (C s) f) k φ = Λ.pr j f k ψ := (h.en Λ _ o).2 k φ ψ (by rwa [(h.ac1 s).1, (h.ac1 s).2, one_pow])
omit [Pf F] in
theorem IsTwoCuspAction.cj {k} (m : k ∈ A.N) : IsTwoCuspAction A (.comp ⟨(MulAut.conj k).toMonoidHom, continuous_mulAut_conj₂ k⟩ x) ((MulAut.conj (MulAut.conj k)).toMonoidHom.comp σ) ac χ C := by
  have e : ∀ e q, (MulAut.conj (MulAut.conj k)).toMonoidHom.comp σ e q = k * σ e (k⁻¹ * q * k) * k⁻¹ := fun _ _ => rfl
  have f : ∀ s, ContinuousMonoidHom.comp ⟨(MulAut.conj k).toMonoidHom, continuous_mulAut_conj₂ k⟩ x s = k * x s * k⁻¹ := fun _ => rfl
  replace m : A.φ k = 1 := m
  refine ⟨(continuous_const.mul (h.ct.comp (f := fun z : G × P => (z.1, k⁻¹ * z.2 * k)) (by fun_prop))).mul continuous_const, fun a q => by rw [e]; simp [m, h.ph], fun a t => by rw [e, f, f, ← h.sx]; simp [mul_assoc], fun a => (h.sy a).elim fun κ o =>
    ⟨k * σ a k⁻¹ * κ, show A.φ _ = 1 by simp [m, h.ph, show A.φ κ = 1 from o.1], fun t => by rw [e, map_mul, map_mul, o.2, map_inv]; group⟩, h.cc, fun s => by rw [f]; simpa [m] using h.ac1 s, h.inf, h.lf⟩
theorem IsTwoCuspAction.ka (h2 : Λ.J2) : ∃ κ : G → P, (∀ e, κ e ∈ K0 Λ ∧ ∀ t, σ e (A.c t) = κ e * A.c (χ e * t) * (κ e)⁻¹) ∧ (∀ a b, κ (a * b) = σ a (κ b) * κ a) ∧ Continuous fun e : χ.ker => κ e := by
  choose κ k1 k2 using fun e => show ∃ κ ∈ K0 Λ, ∀ t, σ e (A.c t) = κ * A.c (χ e * t) * κ⁻¹ by
    obtain ⟨κ, a, b⟩ := h.sy e
    obtain ⟨u, w⟩ := Mz_exists_total_mass (Λ.ms _ _ (Λ.one.ge a))
    exact ⟨κ * A.c (-u), ⟨mul_mem (Λ.one.ge a) (k2_c1 Λ _), fun k r => by rw [Λ.mul _ _ _ _ (Λ.one.ge a) _ (k2_c1 Λ _), w, Λ.pt]; simp⟩, fun t => by rw [b, mul_assoc κ (A.c (-u)), ← lastCusp_add, add_comm, lastCusp_add]; group⟩
  refine ⟨κ, fun e => ⟨k1 e, k2 e⟩, fun a b => k0_u Λ h2 (a := χ (a * b) * 1) (by simp) (k1 _) (mul_mem ⟨(h.en Λ a (k1 b).1).1, fun k r => ((h.en Λ a (k1 b).1).2 k _ (.const _ _) fun _ => rfl).trans ((k1 b).2 k _)⟩ (k1 a)) (by
    rw [← k2, map_mul, MulAut.mul_apply, k2, map_mul, map_mul, map_inv, k2, map_mul, Units.val_mul, mul_assoc (χ a : ℤ_[p])]; group), ?_⟩
  have q : ∀ e : χ.ker, σ e (A.c 1) = κ e * A.c 1 * (κ e)⁻¹ := fun e => by rw [k2, show χ e = 1 from e.2]; simp
  refine continuous_of_isClosed_graph₂ (S := {z : χ.ker × P | (z.2 ∈ Λ.H 1 ∧ ∀ k r, Λ.pr 1 z.2 k (.const _ r) = 0) ∧ σ z.1 (A.c 1) = z.2 * A.c 1 * z.2⁻¹}) ?_
    fun z => ⟨fun e => k0_u Λ h2 one_ne_zero (k1 _) e.1 ((q _).symm.trans e.2), fun (e : κ z.1 = z.2) => show _ ∧ _ from e ▸ ⟨k1 _, q _⟩⟩
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (((Λ.cl 1).preimage continuous_snd).inter (isClosed_iInter fun k => isClosed_iInter fun r => ((Λ.lc 1 k _).isClosed_fiber 0).preimage continuous_snd)).inter
    (isClosed_eq (h.ct.comp (f := fun z : χ.ker × P => (z.1.1, A.c 1)) (by fun_prop)) (by fun_prop))
omit [Pf F] in
theorem IsTwoCuspAction.tp {e j} (u : χ e = 1) (v : σ e (A.c 1) * (A.c 1)⁻¹ ∈ Λ.H j) : ∀ t ∈ TwoCuspSubgroup A x, σ e t * t⁻¹ ∈ Λ.H j :=
  have := h.c1 e
  Subgroup.topologicalClosure_minimal _ (t := ⟨⟨⟨{t | σ e t * t⁻¹ ∈ Λ.H j}, fun {a b} c d => by simpa [mul_assoc] using mul_mem ((Λ.no j).conj_mem _ d (σ e a)) c⟩, by simp⟩,
    fun {a} c => by simpa [mul_assoc] using (Λ.no j).conj_mem _ (inv_mem c) a⁻¹⟩) ((Subgroup.closure_le _).2 (Set.pair_subset (show _ ∈ Λ.H j by simp [h.sx, u]) v)) ((Λ.cl j).preimage (f := fun t => σ e t * t⁻¹) (by fun_prop))
omit [Pf F] in
theorem IsTwoCuspAction.nf {j e} (o : ¬ IsOfFinOrder (χ e)) {r} (r0 : r ≠ 0) (q) {t : Fin j → F} (a : MulAut.conj q ∘ ac (e ^ r) ∘ t = t) : t = 1 := funext fun i => by_contra fun b =>
  o (.of_pow (map_pow χ e r ▸ h.lf _ q⁻¹ _ b (by nth_rw 2 [← congrFun a i]; simp [-map_pow, mul_assoc])) r0)
variable (si : InvariantMeasuresOnCusp) (su : SU) (j1 : Λ.J1) (j2 : Λ.J2) (ij : Function.Injective (A.φ ∘ x)) (ml : ∀ q s, s ≠ 1 → Commute q (A.φ (x s)) → ∃ t, q = A.φ (x t))
include si su j1 j2 ij ml
theorem IsTwoCuspAction.fx {s j f} (s1 : s ≠ 1) (v : σ (C s) (A.c 1) * (A.c 1)⁻¹ ∈ Λ.H (j + 1)) (m : f ∈ A.N) (o : σ (C s) f * f⁻¹ ∈ Λ.H (j + 1)) : ∃ t ∈ TwoCuspSubgroup A x, t⁻¹ * f ∈ Λ.H (j + 1) := by
  induction j with
  | zero => exact ⟨1, one_mem _, Λ.one.ge (by simpa using m)⟩
  | succ j ih =>
    obtain ⟨t, a, b⟩ := ih (Λ.anti _ v) (Λ.anti _ o)
    obtain ⟨t', a', b'⟩ := su p g n P F A Λ x j1 j2 ij ml j _ b fun k => si p g n P F A Λ x j1 j2 ij ml _ _ k s s1 (Λ.ms _ _ b) fun φ ψ e => by
      rw [← h.enC Λ s b k φ ψ e, ← pr_mul_conj_eq_pr Λ (mul_mem (h.tp Λ (h.ac1 s).1 v _ (inv_mem a)) ((Λ.no _).conj_mem _ o t⁻¹)) (one_mem _) b]
      exact congrArg (Λ.pr _ · k φ) (by rw [map_mul]; group)
    exact ⟨t * t', mul_mem a a', by rwa [mul_inv_rev, mul_assoc]⟩
theorem IsTwoCuspAction.step (co : CuspBoundaries) {j} (v : σ (C (ofAdd 1)) (A.c 1) * (A.c 1)⁻¹ ∈ Λ.H (j + 2)) : ∃ k ∈ A.N, σ (C (ofAdd 1)) (k * A.c 1 * k⁻¹) * (k * A.c 1 * k⁻¹)⁻¹ ∈ Λ.H (j + 3) := by
  obtain ⟨κ, k1, k2, k3⟩ := h.ka Λ j2
  have q : ∀ s, σ (C s) (A.c 1) = κ (C s) * A.c 1 * (κ (C s))⁻¹ := fun s => by rw [(k1 _).2, (h.ac1 s).1]; simp
  have o1 := k0_l Λ j2 one_ne_zero (k1 _).1 j (q _ ▸ v)
  have kc : Continuous fun t : ℤ_[p] => κ (C (ofAdd t)) := k3.comp (C.continuous.subtype_mk fun s => (h.ac1 s).1)
  have iv : ∀ {k} (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ s t, φ (T.cj A x s t) = φ t) → ∀ s, IsScaledPullback 1 (T.cj A x s) φ φ := fun φ a s t => by rw [a, map_one, one_mul]
  have os : ∀ k φ, (∀ s t, φ (T.cj A x s t) = φ t) → ∀ t, κ (C (ofAdd t)) ∈ Λ.H (j + 1) ∧ Λ.pr (j + 1) (κ (C (ofAdd t))) k φ - PadicInt.toZModPow k t * Λ.pr (j + 1) (κ (C (ofAdd 1))) k φ = 0 := fun k φ a =>
    k2_Z _ (((Λ.cl _).preimage kc).inter ((((Λ.lc _ k φ).comp_continuous kc).sub ((isLocallyConstant_toZModPow₉ k).mul (.const _))).isClosed_fiber 0)) fun m => by
      induction m with
      | zero => simp [show κ 1 = 1 by simpa using k2 1 1, (Λ.ker _ 1 (one_mem _)).1 (one_mem _)]
      | succ m ih =>
        rw [Nat.cast_succ, ofAdd_add, map_mul, k2, Λ.mul _ _ _ _ (h.en Λ _ o1).1 _ ih.1, h.enC Λ _ o1 k φ φ (iv φ a _), map_add, map_one (PadicInt.toZModPow k)]
        exact ⟨mul_mem (h.en Λ _ o1).1 ih.1, by linear_combination ih.2⟩
  have eq : ∀ e k φ ψ, (∀ s t, φ (T.cj A x s t) = φ t) → IsScaledPullback ((χ e ^ j :) : ℤ_[p]) (ac e ∘ ·) φ ψ → Λ.pr (j + 1) (κ (C (ofAdd 1))) k φ = Λ.pr (j + 1) (κ (C (ofAdd 1))) k ψ := fun e k φ ψ a b => by
    obtain ⟨u1, u2⟩ := os k φ a (χ e)
    have r : σ (C (ofAdd (χ e : ℤ_[p]))) (κ e) * κ (C (ofAdd (χ e : ℤ_[p]))) = σ e (κ (C (ofAdd 1))) * κ e := by rw [← k2, ← k2, ← mul_one (χ e : ℤ_[p]), ← h.cc, inv_mul_cancel_right]
    have w := q _ ▸ commutator_cusp_mem_filtration_succ Λ u1 1
    obtain ⟨t, t1, t2⟩ := h.fx Λ si su j1 j2 ij ml (s := ofAdd (χ e : ℤ_[p])) (χ e).ne_zero (Λ.anti _ w) (Λ.one.le (k1 e).1.1) (by
      rw [eq_mul_inv_of_mul_eq r, mul_assoc, mul_assoc, ← mul_assoc (κ e)]; exact mul_mem (h.en Λ _ o1).1 ((Λ.no _).conj_mem _ (inv_mem u1) _))
    have z := (h.en Λ (C (ofAdd (χ e : ℤ_[p]))) t2).1
    have y := pr_mul_conj_eq_pr Λ (h.tp Λ (h.ac1 _).1 w t t1) (t := t) (by simpa using mul_mem (Λ.one.le (k1 e).1.1) (inv_mem (k2_N Λ _ t2))) (mul_mem (mul_mem z u1) (inv_mem t2)) k φ
    rw [Λ.mul _ _ _ _ (mul_mem z u1) _ (inv_mem t2), Λ.mul _ _ _ _ z _ u1, h.enC Λ _ t2 k φ φ (iv φ a _), filtration_pr_inv₂ Λ _ _ _ _ t2, show _ * (t * _ * t⁻¹) = σ e (κ (C (ofAdd 1))) by
      rw [← mul_inv_eq_of_eq_mul r, map_mul, map_inv]; group, (h.en Λ e o1).2 k φ (ψ.map (PadicInt.toZModPow k (χ e) * ·)) fun t => by simp [b t, pow_succ', mul_assoc], Mz_map_const_mul (Λ.ms _ _ o1) _ ψ _ fun _ => rfl] at y
    exact ((χ e).isUnit.map (PadicInt.toZModPow k)).mul_left_cancel (by linear_combination -y - u2)
  have kp : ∀ e s, ∃ t, ac e (A.φ.comp x s) = A.φ.comp x t := fun e s => ⟨_, (h.ph e _).symm.trans (congrArg A.φ (h.sx e s.toAdd))⟩
  obtain ⟨e, e1⟩ := h.inf
  obtain ⟨f, f1, f2⟩ := co p g n P F A Λ x j1 j2 ij ml j _ o1 fun k φ a => by
    replace a := conj_invariant_of_invariant_generator (A.φ.comp x) φ fun t => (by simpa using a t : φ t = _).symm
    obtain _ | j := j
    · refine (sub_eq_zero.1 ((Mz_map_sub (Λ.ms _ _ o1) ..).symm.trans ?_)).trans ((k1 (C (ofAdd 1))).1.2 k (φ 1))
      exact measure_eq_zero_of_conj_invariant A ac h.c2 _ kp (Λ.ms _ _ o1) {1} (fun t b H c => by_contra fun i => (exists_pow_mem_of_index_ne_zero₂ H i e).elim fun r d => (c _ d.2).elim fun s w => b (h.nf e1 d.1 _ w)) (fun φ ψ e a b => eq e k φ ψ a (by rwa [pow_zero])) (φ - .const _ (φ 1))
        (fun s t => congrArg (· - φ 1) (a s t)) (by rintro _ rfl; exact sub_self (φ 1))
    obtain ⟨S, -⟩ := quotientRelation_QS_holds p g n P F A
    exact measure_eq_zero_of_scaledPullback_invariant (fun s t => ∃ z, T.cj A x z s = t) _ (ac e ∘ ·) (χ e ^ (j + 1)) (Λ.ms _ _ o1) (continuous_comp_left_tuple _ (h.c2 e)) (mt (·.of_pow j.succ_ne_zero) e1)
      (by rintro t _ ⟨z, rfl⟩; exact (kp e z).imp fun w d => (congrArg (MulAut.conj · ∘ _) d.symm).trans (aut_comp_conj_comp (ac e) _ t).symm) (fun k φ => by simpa using k2_per S 1 _ (h.c2 e) φ)
      (fun k φ ψ b => eq e k φ ψ fun s t => (b _ _ ⟨s, rfl⟩).symm) k φ (by rintro t _ ⟨z, rfl⟩; exact (a z t).symm)
  have z := inv_mem (h.en Λ (C (ofAdd 1)) f1).1
  refine ⟨f⁻¹, inv_mem (k2_N Λ _ f1), ?_⟩
  convert (Λ.no _).conj_mem _ (commutator_cusp_mem_filtration_succ Λ ((Λ.ker _ _ (mul_mem (mul_mem f1 z) o1)).2 fun k φ => ?_) 1) f⁻¹ using 1
  · rw [map_mul, map_mul, q, inv_inv, map_inv]; group
  obtain ⟨ψ, b⟩ := exists_Tv_of_continuous 1 _ (continuous_comp_left_tuple _ (continuous_mulAut_conj₂ (A.φ (x (ofAdd 1))))) φ
  rw [Λ.mul _ _ _ _ (mul_mem f1 z) _ o1, Λ.mul _ _ _ _ f1 _ z, filtration_pr_inv₂ Λ _ _ _ _ (h.en Λ _ f1).1, h.enC Λ _ f1 k φ ψ b, f2 k φ ψ b]; ring
end ProPGrothendieck.MarkedExtensions₂.T
