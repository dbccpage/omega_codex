import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.CorrectedWord
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.InvariantTestFunctions

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
theorem dC_castSucc {Q : Type} [Group Q] {g n : ℕ} (x y : Fin g → Q) (z : Fin (n + 1) → Q) (i : Fin n) :
    dC x y z i.castSucc = dC x y (fun k => z k.castSucc) i := by
  rw [dC, dC, wc, wc, List.ofFn_succ' z, List.concat_eq_append, List.take_append_of_le_length (by simp)]
  rfl
theorem mulSingle_apply_mem_subgroup {Q I : Type} [Group Q] [DecidableEq I] {V : Subgroup Q} {v : Q} (hv : v ∈ V) (i k : I) : (Pi.mulSingle i v : I → Q) k ∈ V := by
  rw [Pi.mulSingle_apply]; split_ifs
  exacts [hv, one_mem _]
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A)
omit [Pf P] [Pf F] in
theorem kernelMeasureFiltration_antitone {i j : ℕ} (h : i ≤ j) : Λ.H j ≤ Λ.H i := antitone_nat_of_succ_le Λ.anti h
omit [Pf P] [Pf F] in
theorem filtration_le_normal (j : ℕ) : Λ.H j ≤ A.N := Λ.zero ▸ kernelMeasureFiltration_antitone Λ (Nat.zero_le j)
omit [Pf P] [Pf F] in
theorem commutator_kernel_mem_filtration_succ (j : ℕ) (q f : P) (hq : q ∈ A.N) (hf : f ∈ Λ.H j) : f * q * f⁻¹ * q⁻¹ ∈ Λ.H (j + 1) := by
  have := inv_mem (Λ.comm j q hq f hf)
  convert this using 1; group
omit [Pf P] [Pf F] in
theorem isClosed_filtration_tuples (j : ℕ) : IsClosed {s : (Fin g → P) × (Fin g → P) × (Fin (n + 1) → P) | (∀ i, s.1 i ∈ Λ.H j) ∧ (∀ i, s.2.1 i ∈ Λ.H j) ∧ ∀ i, s.2.2 i ∈ Λ.H j} := by
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun i => ?_).inter ((isClosed_iInter fun i => ?_).inter (isClosed_iInter fun i => ?_)) <;>
    exact (Λ.cl j).preimage (by fun_prop)
theorem exists_correctedRelator_mem_succ (hT : FreeActionEquivariantMap) (tf : ∀ (x : F) (k : ℕ), 0 < k → x ^ k = 1 → x = 1) (h1 : Λ.J1) (S : ProPSurfaceGroup p g n F) (x y : Fin g → P) (z : Fin (n + 1) → P) (j : ℕ)
    (hx : ∀ i, A.φ (x i) = S.a i) (hy : ∀ i, A.φ (y i) = S.b i) (hz : ∀ i, A.φ (z i.castSucc) = S.c i (ofAdd 1)) (hr : rel x y z ∈ Λ.H (j + 1))
    (kl : ∀ k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + 1) (rel x y z) k φ = 0) :
    ∃ a b c, (∀ i, a i ∈ Λ.H (j + 1)) ∧ (∀ i, b i ∈ Λ.H (j + 1)) ∧ (∀ i, c i ∈ Λ.H (j + 1)) ∧ correctedRelator x y z a b c ∈ Λ.H (j + 2) := by
  have := Λ.no (j + 2)
  have hN := Λ.no (j + 1)
  let π := QuotientGroup.mk' (Λ.H (j + 2))
  have : ((Λ.H (j + 1)).map π).Normal := hN.map π (QuotientGroup.mk'_surjective _)
  have ad (a b a' b' : Fin g → P) (c c' : Fin (n + 1) → P) (h : (∀ i, a i ∈ Λ.H (j + 1)) ∧ (∀ i, b i ∈ Λ.H (j + 1)) ∧ (∀ i, c i ∈ Λ.H (j + 1)))
      (h' : (∀ i, a' i ∈ Λ.H (j + 1)) ∧ (∀ i, b' i ∈ Λ.H (j + 1)) ∧ (∀ i, c' i ∈ Λ.H (j + 1))) :
      π (correctedRelator x y z (a * a') (b * b') (c * c') * (rel x y z)⁻¹) = π (correctedRelator x y z a b c * (rel x y z)⁻¹) * π (correctedRelator x y z a' b' c' * (rel x y z)⁻¹) := by
    simp only [map_mul, map_inv, map_correctedRelator, map_rel, Pi.mul_apply]
    rw [← mul_assoc, ← correctedRelator_mul _ _ _ ((Λ.H (j + 1)).map π) _ _ _ _ _ _ _ (fun i => ⟨_, h.1 i, rfl⟩) (fun i => ⟨_, h.2.1 i, rfl⟩) (fun i => ⟨_, h.2.2 i, rfl⟩)
      (fun i => ⟨_, h'.1 i, rfl⟩) (fun i => ⟨_, h'.2.1 i, rfl⟩) (fun i => ⟨_, h'.2.2 i, rfl⟩)]
    · rfl
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have : π (u * v * u⁻¹ * v⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 (Λ.comm _ u (filtration_le_normal Λ _ hu) v hv)
      simp only [map_mul, map_inv] at this
      rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  let W : Subgroup P :=
    { carrier := {s | ∃ a b c, ((∀ i, a i ∈ Λ.H (j + 1)) ∧ (∀ i, b i ∈ Λ.H (j + 1)) ∧ (∀ i, c i ∈ Λ.H (j + 1))) ∧ π (correctedRelator x y z a b c * (rel x y z)⁻¹) = π s}
      mul_mem' := by
        rintro s s' ⟨a, b, c, h, e⟩ ⟨a', b', c', h', e'⟩
        exact ⟨a * a', b * b', c * c', ⟨fun i => mul_mem (h.1 i) (h'.1 i), fun i => mul_mem (h.2.1 i) (h'.2.1 i), fun i => mul_mem (h.2.2 i) (h'.2.2 i)⟩,
          by rw [ad _ _ _ _ _ _ h h', e, e', map_mul]⟩
      one_mem' := ⟨1, 1, 1, ⟨fun _ => one_mem _, fun _ => one_mem _, fun _ => one_mem _⟩, by rw [correctedRelator_one, mul_inv_cancel]⟩
      inv_mem' := by
        rintro s ⟨a, b, c, h, e⟩
        have h' : (∀ i, a⁻¹ i ∈ Λ.H (j + 1)) ∧ (∀ i, b⁻¹ i ∈ Λ.H (j + 1)) ∧ (∀ i, c⁻¹ i ∈ Λ.H (j + 1)) :=
          ⟨fun i => inv_mem (h.1 i), fun i => inv_mem (h.2.1 i), fun i => inv_mem (h.2.2 i)⟩
        refine ⟨a⁻¹, b⁻¹, c⁻¹, h', ?_⟩
        have := ad _ _ _ _ _ _ h' h
        rw [inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, correctedRelator_one, mul_inv_cancel, map_one, e] at this
        rw [map_inv]; exact eq_inv_of_mul_eq_one_left this.symm }
  have cl : IsClosed (W : Set P) := by
    have := (((isClosed_filtration_tuples Λ (j + 1)).prod (Λ.cl (j + 2))).isCompact.image
      (f := fun s => correctedRelator x y z s.1.1 s.1.2.1 s.1.2.2 * (rel x y z)⁻¹ * s.2)
      ((((continuous_correctedRelator x y z).comp continuous_fst).mul continuous_const).mul continuous_snd)).isClosed
    convert this using 1
    ext s
    constructor
    · rintro ⟨a, b, c, h, e⟩
      exact ⟨((a, b, c), _), ⟨h, QuotientGroup.eq.1 e⟩, mul_inv_cancel_left _ _⟩
    · rintro ⟨⟨⟨a, b, c⟩, f⟩, ⟨h, hf⟩, rfl⟩
      exact ⟨a, b, c, h, QuotientGroup.eq.2 (by simpa [mul_assoc] using hf)⟩
  have le : W ≤ Λ.H (j + 1) := by
    rintro s ⟨a, b, c, h, e⟩
    simpa [mul_assoc] using mul_mem (correctedRelator_mul_relator_inv_mem x y z _ a b c h.1 h.2.1 h.2.2) (Λ.anti _ (QuotientGroup.eq.1 e))
  have ge : Λ.H (j + 2) ≤ W := fun s hs => ⟨1, 1, 1, ⟨fun _ => one_mem _, fun _ => one_mem _, fun _ => one_mem _⟩, by
    rw [correctedRelator_one, mul_inv_cancel, map_one]; exact ((QuotientGroup.eq_one_iff _).2 hs).symm⟩
  let G : Subgroup P :=
    { carrier := {q | ∀ f ∈ Λ.H (j + 1), f * q * f⁻¹ * q⁻¹ ∈ W}
      mul_mem' := fun {q q'} h h' f hf => by
        have := mul_mem (h' f hf) (h _ (hN.conj_mem f hf q'))
        convert this using 1; group
      one_mem' := fun f hf => by simp
      inv_mem' := fun {q} h f hf => by
        have := inv_mem (h _ (hN.conj_mem f hf q⁻¹))
        convert this using 1; group }
  have Gc : IsClosed (G : Set P) := by
    change IsClosed {q | ∀ f ∈ Λ.H (j + 1), f * q * f⁻¹ * q⁻¹ ∈ W}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ => cl.preimage (by fun_prop)
  have o : ∀ {I : Type} (i : I), (1 : I → P) i ∈ Λ.H (j + 1) := fun _ => one_mem _
  have Gt (q : P) : q ∈ G := by
    have c2 : IsClosed ((G.map A.φ.toMonoidHom : Subgroup F) : Set F) := (Gc.isCompact.image A.φ.continuous).isClosed
    have : A.φ q ∈ G.map A.φ.toMonoidHom := by
      refine c2.closure_subset_iff.2 ((Subgroup.closure_le _).2 ?_) (S.dual.dense (A.φ q))
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · refine ⟨dA x y i, inv_mem_iff.1 fun f hf => ⟨_, _, _, ⟨mulSingle_apply_mem_subgroup (hN.conj_mem f hf _) i, o, o⟩, by rw [correctedRelator_mulSingle_fst, inv_inv]⟩, ?_⟩
        rw [map_firstGeneratorFamily, S.dual_a]; congr 1 <;> funext i
        exacts [hx i, hy i]
      · refine ⟨dB x y i, fun f hf => ⟨_, _, _, ⟨o, mulSingle_apply_mem_subgroup (hN.conj_mem f hf _) i, o⟩, by rw [correctedRelator_mulSingle_snd]⟩, ?_⟩
        rw [map_secondGeneratorFamily, S.dual_b]; congr 1 <;> funext i
        exacts [hx i, hy i]
      · refine ⟨dC x y z i.castSucc, inv_mem_iff.1 fun f hf => ⟨_, _, _, ⟨o, o, mulSingle_apply_mem_subgroup (hN.conj_mem f hf _) i.castSucc⟩, by rw [correctedRelator_mulSingle_cusp, inv_inv]⟩, ?_⟩
        dsimp only
        rw [dC_castSucc, map_thirdGeneratorFamily, S.dual_c1]; congr 1 <;> funext i
        exacts [hx i, hy i, hz i]
    obtain ⟨q', h, e⟩ := this
    have : q'⁻¹ * q ∈ G := fun f hf => ge (commutator_kernel_mem_filtration_succ Λ _ _ f (by
      change A.φ.toMonoidHom _ = 1
      rw [map_mul, map_inv, e]; exact inv_mul_cancel _) hf)
    simpa using mul_mem h this
  obtain ⟨a, b, c, h, e⟩ := inv_mem (key_mem_of_invariant_proj_eq_zero Λ hT tf h1 j W cl le ge Gt _ hr kl)
  refine ⟨a, b, c, h.1, h.2.1, h.2.2, (QuotientGroup.eq_one_iff _).1 ?_⟩
  rw [map_mul] at e
  exact mul_eq_right.1 e
theorem pr_correctedRelator_eq_zero (h1 : Λ.J1) (h2 : Λ.J2) (h3 : Λ.J3) (x y : Fin g → P) (z : Fin (n + 1) → P) (u : ℤ_[p]ˣ) (j : ℕ) (q : P)
    (hq : z (Fin.last n) = q * A.c u * q⁻¹) (hr : rel x y z ∈ Λ.H (j + 2)) :
    ∃ c, (∀ i, c i ∈ Λ.H (j + 1)) ∧ correctedRelator x y z 1 1 c ∈ Λ.H (j + 2) ∧
      ∀ k (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + 2) (correctedRelator x y z 1 1 c) k φ = 0 := by
  obtain ⟨γ, hγ, e⟩ := h3 j _ hr
  have hm := Λ.ms _ γ hγ
  obtain ⟨δ, hδ, e'⟩ := (h1 j (fun k φ => PadicInt.toZModPow k (-(u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Λ.pr (j + 1) γ k φ)
    ⟨fun k φ ψ => by simp only [hm.1, mul_add], fun k k' θ φ ψ h => by simp only [addMonoidHom_toZModPow_mul, hm.2 k k' θ φ ψ h]⟩).1
    fun a h0 ha k φ ψ h => by simp only [(h1 j _ hm).2 ⟨γ, hγ, rfl⟩ a h0 ha k φ ψ h, mul_zero]
  have hc := commutator_kernel_mem_filtration_succ Λ _ _ δ (map_lastCusp_eq_one A u) hδ
  have E : correctedRelator x y z 1 1 (Pi.mulSingle (Fin.last n) (q * δ * q⁻¹)) =
      (wc x y z (Fin.last n) * q) * (δ * A.c u * δ⁻¹ * (A.c u)⁻¹) * (wc x y z (Fin.last n) * q)⁻¹ * rel x y z := by
    rw [← mul_inv_eq_iff_eq_mul, correctedRelator_mulSingle_cusp_conj, hq]; group
  have hc' := (Λ.no _).conj_mem _ hc (wc x y z (Fin.last n) * q)
  refine ⟨_, mulSingle_apply_mem_subgroup ((Λ.no _).conj_mem δ hδ q) (Fin.last n), E ▸ mul_mem hc' hr, fun k φ hφ => ?_⟩
  let ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
    φ.comap ⟨fun t => Fin.snoc t 1, continuous_id.finSnoc continuous_const⟩ - φ.comap ⟨fun t => Fin.cons 1 t, continuous_const.finCons continuous_id⟩
  rw [E, Λ.mul _ _ _ _ hc' _ hr, filtration_pr_conj Λ _ _ φ φ _ _ hc fun t => (hφ _ t).symm, e k φ hφ, h2 j δ hδ u k φ ψ fun _ => rfl,
    h2 j γ hγ 1 k φ ψ fun _ => rfl, e']
  dsimp only
  rw [← mul_assoc, ← map_mul, ← add_mul, ← map_add]
  simp
theorem correctedRelator_correctedRelator {Q : Type} [Group Q] {g n : ℕ} (x y : Fin g → Q) (z : Fin n → Q) (a b a' b' : Fin g → Q) (c c' : Fin n → Q) :
    correctedRelator (fun i => a i * x i) (fun i => b i * y i) (fun i => c i * z i * (c i)⁻¹) a' b' c' = correctedRelator x y z (a' * a) (b' * b) (c' * c) := by
  simp only [correctedRelator, Pi.mul_apply, mul_assoc, mul_inv_rev]
theorem FJc_of : FreeActionEquivariantMap → CentralisersProcyclicMalnormal → FJc := by
  intro hT hZ p _ g n P F _ _ _ _ _ _ A Λ h1 h2 h3 S x y z u j hx hy hz ⟨q, _, hq⟩ hr kl
  have tf (d : F) (k : ℕ) (hk : 0 < k) (h : d ^ k = 1) : d = 1 := by
    by_contra ne
    obtain ⟨w, wi, hw, -⟩ := hZ p g n F S d A.hyp ne
    obtain ⟨t, rfl⟩ := (hw d).1 (Commute.refl d)
    rw [← map_pow, ← map_one w] at h
    have : k • toAdd t = 0 := congrArg toAdd (wi h)
    have : t = 1 := (smul_eq_zero.1 this).resolve_left hk.ne'
    exact ne (by rw [this, map_one])
  have k1 {v : P} (h : v ∈ Λ.H (j + 1)) : A.φ v = 1 := filtration_le_normal Λ _ h
  have st (i : ℕ) : ∃ a b c, ((∀ l, a l ∈ Λ.H (j + 1)) ∧ (∀ l, b l ∈ Λ.H (j + 1)) ∧ ∀ l, c l ∈ Λ.H (j + 1)) ∧ correctedRelator x y z a b c ∈ Λ.H (j + i + 1) ∧
      ∀ k (φ : LocallyConstant (Fin (j + i + 1) → F) (ZMod (p ^ k))), (∀ (s : F) t, φ (s • t) = φ t) → Λ.pr (j + i + 1) (correctedRelator x y z a b c) k φ = 0 := by
    induction i with
    | zero => exact ⟨1, 1, 1, ⟨fun _ => one_mem _, fun _ => one_mem _, fun _ => one_mem _⟩, by rw [correctedRelator_one]; exact ⟨hr, kl⟩⟩
    | succ i ih =>
      obtain ⟨a, b, c, h, hr, kl⟩ := ih
      obtain ⟨a', b', c', ha, hb, hc, hr'⟩ := exists_correctedRelator_mem_succ Λ hT tf h1 S _ _ _ (j + i) (fun l => by rw [map_mul, k1 (h.1 l), one_mul, hx])
        (fun l => by rw [map_mul, k1 (h.2.1 l), one_mul, hy]) (fun l => by simp only [map_mul, map_inv, k1 (h.2.2 _), hz]; simp) hr kl
      rw [correctedRelator_correctedRelator] at hr'
      obtain ⟨d, hd, H⟩ := pr_correctedRelator_eq_zero Λ h1 h2 h3 _ _ _ u (j + i) ((c' * c) (Fin.last n) * q) (by simp only [hq]; group) hr'
      rw [correctedRelator_correctedRelator] at H
      have le := kernelMeasureFiltration_antitone Λ (show j + 1 ≤ j + i + 1 by omega)
      exact ⟨_, _, _, ⟨fun l => mul_mem (one_mem _) (mul_mem (le (ha l)) (h.1 l)), fun l => mul_mem (one_mem _) (mul_mem (le (hb l)) (h.2.1 l)),
        fun l => mul_mem (le (hd l)) (mul_mem (le (hc l)) (h.2.2 l))⟩, H⟩
  have Cc (i : ℕ) := (isClosed_filtration_tuples Λ (j + 1)).inter ((Λ.cl (j + i + 1)).preimage (continuous_correctedRelator x y z))
  obtain ⟨⟨a, b, c⟩, hs⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun i s hs => by exact ⟨hs.1, Λ.anti _ hs.2⟩) (fun i => by obtain ⟨a, b, c, h, hr, -⟩ := st i; exact ⟨(a, b, c), h, hr⟩) (Cc 0).isCompact Cc
  rw [Set.mem_iInter] at hs
  exact ⟨a, b, c, fun i => ⟨(hs 0).1.1 i, (hs 0).1.2.1 i⟩, (hs 0).1.2.2, Λ.sep _ fun i => kernelMeasureFiltration_antitone Λ (by omega) (hs i).2⟩
end ProPGrothendieck.CuspidalExtension
