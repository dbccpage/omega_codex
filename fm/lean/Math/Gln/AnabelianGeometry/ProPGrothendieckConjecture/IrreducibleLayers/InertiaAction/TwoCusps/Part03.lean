import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.TwoCusps.MassZero

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem exists_eq_one_of_isClosed_of_filtration {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A) {K : Set P} (c : IsClosed K) {f : P → P} (d : Continuous f) (i : ℕ)
    (h : ∀ j, ∃ k ∈ K, f k ∈ Λ.H (j + i)) : ∃ k ∈ K, f k = 1 := by
  have cl := fun j => c.inter ((Λ.cl (j + i)).preimage d)
  obtain ⟨k, a⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => K ∩ f ⁻¹' Λ.H (j + i)) (fun j f o => ⟨o.1, filtration_antitone₂ Λ (by omega) o.2⟩) h (cl 0).isCompact cl
  exact ⟨k, (Set.mem_iInter.1 a 0).1, Λ.sep _ fun j => filtration_antitone₂ Λ (Nat.le_add_right j i) (Set.mem_iInter.1 a j).2⟩
theorem exists_pow_fixes_locallyConstant_homs {G R M : Type} [Group G] [TopologicalSpace G] [Pf G] [Group R] [Finite R] [Group M] [Finite M] (D : Subgroup G) [D.Normal] (t : IsTopologicallyFinitelyGenerated₂ D) (u : G →* M) (e : G) :
    ∃ r ≠ 0, u (e ^ r) = 1 ∧ ∀ l : D →* R, IsLocallyConstant l → ∀ d, l (MulAut.conjNormal (e ^ r) d) = l d := by
  obtain ⟨Y, y⟩ := Tg_top_of_Tg t
  have : Finite {l : D →* R // IsLocallyConstant l} := .of_injective (fun l (y : Y) => l.1 y) fun a b h => Subtype.ext (locallyConstant_hom_ext_of_dense_closure (dense_iff_closure_eq.2 y.symm) _ _ a.2 b.2 fun z m => congrFun h ⟨z, m⟩)
  obtain ⟨a, b, n, h⟩ := Finite.exists_ne_map_eq_of_infinite fun r : ℕ => (u (e ^ r), fun l : {l : D →* R // IsLocallyConstant l} => (⟨l.1.comp (MulAut.conjNormal (e ^ r)).toMonoidHom,
    l.2.comp_continuous (((continuous_mulAut_conj₂ (e ^ r)).comp continuous_subtype_val).subtype_mk _)⟩ : {l : D →* R // IsLocallyConstant l}))
  wlog w : b < a generalizing a b
  · exact this b a n.symm h.symm (by omega)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' w.le
  refine ⟨r, by omega, by simpa [pow_add] using congrArg Prod.fst h, fun l c => (MulAut.conjNormal (e ^ b)).surjective.forall.2 fun d => ?_⟩
  rw [← MulAut.mul_apply, ← map_mul, ← pow_add]
  exact congrArg (·.2 ⟨l, c⟩ |>.1 d) h
theorem fixesConjugateOfLastCusp_of (si : InvariantMeasuresOnCusp) (su : SU) (co : CuspBoundaries) : FixesConjugateOfLastCusp := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x j1 j2 ij ml G _ _ _ σ ac χ C h
  have := h.c1 (C (ofAdd 1))
  refine (exists_eq_one_of_isClosed_of_filtration Λ (Λ.one ▸ Λ.cl 1) (f := fun k => σ (C (ofAdd 1)) (k * A.c 1 * k⁻¹) * (k * A.c 1 * k⁻¹)⁻¹) (by fun_prop) 2 fun j => ?_).imp fun k o => ⟨o.1, mul_inv_eq_one.1 o.2⟩
  induction j with
  | zero => exact (h.sy (C (ofAdd 1))).elim fun κ o => ⟨1, one_mem _, by simpa [o.2, (h.ac1 _).1] using commutator_cusp_mem_filtration_succ Λ (Λ.one.ge o.1) 1⟩
  | succ j ih =>
    obtain ⟨k, a, b⟩ := ih
    have e : ∀ s, A.φ (k⁻¹ * x s * k⁻¹⁻¹) = A.φ (x s) := fun s => by simp [show A.φ k = 1 from a]
    obtain ⟨k', a', b'⟩ := (h.cj (inv_mem a)).step Λ si su j1 j2 (fun s t o => ij ((e s).symm.trans (o.trans (e t)))) (fun q s u v => (ml q s u (e s ▸ v)).imp fun t o => o.trans (e t).symm) co (j := j)
      (by simpa [mul_assoc] using (Λ.no _).conj_mem _ b k⁻¹)
    exact ⟨k * k', mul_mem a a', by simpa [mul_assoc, Nat.add_right_comm j 1 2] using (Λ.no _).conj_mem _ b' k⟩
theorem lastCuspFixedPoints_of (si : InvariantMeasuresOnCusp) (su : SU) : LastCuspFixedPoints := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x j1 j2 ij ml G _ _ _ σ ac χ C h z
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  obtain ⟨κ, k1, k2, k3⟩ := h.ka Λ j2
  replace z : ∀ s, σ (C s) (A.c 1) = A.c 1 := fun s => k2_Z (fun t => σ (C (ofAdd t)) (A.c 1) = A.c 1) (isClosed_eq (h.ct.comp (C.continuous.prodMk continuous_const)) continuous_const)
    (fun m => by rw [k2_nat, map_pow]; exact (MulAction.stabilizer (MulAut P) (A.c 1)).pow_mem z m) s.toAdd
  have f1 : ∀ s ≠ 1, ∀ f ∈ A.N, σ (C s) f = f → f ∈ TwoCuspSubgroup A x := fun s s1 f a b => (exists_eq_one_of_isClosed_of_filtration Λ (Subgroup.isClosed_topologicalClosure _) (f := (·⁻¹ * f)) (by fun_prop) 1 fun j =>
    h.fx Λ si su j1 j2 ij ml s1 (by simp [z]) a (by simp [b])).elim fun t o => inv_mul_eq_one.1 o.2 ▸ o.1
  have kN := fun e => Λ.one.le (k1 e).1.1
  have k0 : ∀ s, κ (C s) = 1 := fun s => k0_u Λ j2 one_ne_zero (k1 _).1 (one_mem _) (by simpa only [z, (h.ac1 s).1, Units.val_one, one_mul, inv_one, mul_one] using ((k1 (C s)).2 1).symm)
  have kT : ∀ e, κ e ∈ TwoCuspSubgroup A x := fun e => f1 (ofAdd (χ e * 1 : ℤ_[p])) (by simp) _ (kN e) (by rw [← mul_one (σ _ _), ← k0, ← k2, ← h.cc, inv_mul_cancel_right, k2, k0, map_one, one_mul])
  refine ⟨f1, fun e => ⟨_, kT e, by rw [(k1 e).2, mul_one]⟩, fun f a t b => padicInt_eq_zero_of_toZModPow t fun k => ?_, fun D _ tg d e m => ?_⟩
  · obtain ⟨V, v⟩ := not_forall.1 (mt (fun o => ij (a₁ := ofAdd 1) (a₂ := 1) (eq_of_forall_openNormal_quotient_eq o)) (by simp))
    let φ : LocallyConstant (Fin 1 → F) (ZMod (p ^ k)) := (LocallyConstant.indicator (.const F 1) V.isClopen).comap ⟨(· 0), continuous_apply 0⟩
    have u : ∀ t, φ t = Set.indicator V.toSubgroup 1 (t 0) := fun _ => rfl
    have c := inv_mem (k2_c1 Λ t)
    replace a := Λ.one.ge a
    obtain ⟨ψ, w⟩ := exists_Tv_of_continuous 1 (A.φ (x (ofAdd 1)) • · : (Fin 1 → F) → _) (by fun_prop) φ
    have := h.enC Λ (ofAdd 1) a k φ φ fun t => by
      classical
      rw [map_one, one_mul]; exact if_congr (V.isNormal'.mem_comm_iff.trans (by simp)).symm rfl rfl
    rw [show σ _ f = A.c t * f * (x (ofAdd 1) * (A.c t)⁻¹ * (x (ofAdd 1))⁻¹) by rw [map_mul, h.sx, (h.ac1 _).1, Units.val_one, one_mul] at b; rw [eq_mul_inv_of_mul_eq b]; group,
      Λ.mul _ _ _ _ (mul_mem (k2_c1 Λ t) a) _ ((Λ.no 1).conj_mem _ c _), Λ.mul _ _ _ _ (k2_c1 Λ t) _ a, filtration_pr_conj₂ Λ _ k φ ψ _ _ c w, filtration_pr_inv₂ Λ _ _ _ _ (k2_c1 Λ t), Λ.pt, Λ.pt, w, u, u,
      Pi.one_apply, Set.indicator_of_mem (one_mem _), Set.indicator_of_notMem (by simpa using v)] at this
    simpa using this
  have q : ∀ e ∈ D, σ e (A.c 1) = κ e * A.c 1 * (κ e)⁻¹ := fun e m => by rw [(k1 e).2, show χ e = 1 from d m]; simp
  suffices ∀ j, ∀ e ∈ D, κ e ∈ Λ.H (j + 1) by simp [q e m, Λ.sep _ fun j => Λ.anti _ (this j e m)]
  intro j
  induction j with
  | zero => exact fun e _ => (k1 e).1.1
  | succ j ih =>
    have t := fun e m => h.tp Λ (d m) (q e m ▸ commutator_cusp_mem_filtration_succ Λ (ih e m) 1)
    obtain ⟨e, e1⟩ := h.inf
    refine fun a m => (Λ.ker _ _ (ih a m)).2 fun k φ => ?_
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    obtain ⟨r, r0, r1, r2⟩ := exists_pow_fixes_locallyConstant_homs (R := Multiplicative (ZMod (p ^ k))) D tg ((Units.map (PadicInt.toZModPow k).toMonoidHom).comp χ) e
    refine (sub_eq_zero.1 ((Mz_map_sub (Λ.ms _ _ (ih a m)) ..).symm.trans ?_)).trans ((k0_m Λ (k1 a).1 _ (ih a m)).2 k (φ 1))
    refine measure_eq_zero_of_infinite_orbits A (ac (e ^ r)) ⟨h.c2 _, (h.c2 (e ^ r)⁻¹).congr fun _ => by rw [map_inv]; rfl⟩ (Λ.ms _ _ (ih a m)) {1} (fun t s s0 o => h.nf e1 (mul_ne_zero r0 s0) 1 (by simpa [pow_mul] using o)) (fun φ ψ o => ?_) _ (by rintro _ rfl; exact sub_self (φ 1))
    have y := (MulAut.conjNormal (e ^ r) (⟨a, m⟩ : D)).2
    refine (r2 (.mk' (fun b : D => ofAdd (Λ.pr (j + 1) (κ b) k φ)) fun b c => ?_) ((Λ.lc _ k φ).comp_continuous (k3.comp (continuous_inclusion d))) ⟨a, m⟩).symm.trans ((pr_mul_conj_eq_pr Λ (t _ y _ (kT (e ^ r))) (kN (e ^ r)) (ih _ y) k φ).symm.trans
      (.trans (congrArg (Λ.pr _ · k φ) ?_) ((h.en Λ (e ^ r) (ih a m)).2 k φ ψ fun s => by rw [o, Units.val_pow_eq_pow_val, map_pow (PadicInt.toZModPow k), show PadicInt.toZModPow k _ = 1 from congrArg Units.val r1, map_one, one_pow])))
    · rw [Subgroup.coe_mul, k2, mul_comm (ofAdd _), ← ofAdd_add, ← Λ.mul _ _ _ _ (ih _ c.2) _ (ih _ b.2), ← pr_mul_conj_eq_pr Λ (t _ b.2 _ (kT c)) (one_mem _) (mul_mem (ih _ c.2) (ih _ b.2))]
      exact congrArg (ofAdd <| Λ.pr _ · k φ) (by group)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right, ← k2, MulAut.conjNormal_apply, inv_mul_cancel_right, k2, mul_inv_cancel_right]
end ProPGrothendieck.MarkedExtensions₂.T
