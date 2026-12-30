import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.OverconvergentValues
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinSoluble.L.Vec.CoefficientExtension₂

theorem exists_sum_nebentypus_eigenfunctions (C : Type) {Z X V : Type} [Field C] [IsAlgClosed C] [CharZero C] [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [CompactSpace Z] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [AddCommGroup V] [Module C V] (c : Z →* X) (hc : Continuous c)
    {Φ : X → V} (h1 : IsLocallyConstant Φ) (h2 : HasCompactSupport Φ) : ∃ (I : Type) (_ : Fintype I) (ϰ : I → Z →* Cˣ) (Ψ : I → X → V),
      (∀ i, IsLocallyConstant (Ψ i) ∧ HasCompactSupport (Ψ i)) ∧ (∀ i z k, (ϰ i z : C) • Ψ i (c z * k) = Ψ i k) ∧ Φ = ∑ i, Ψ i := by
  classical
  let H : Subgroup Z := {
    carrier := {z | ∀ k, Φ (c z * k) = Φ k}
    one_mem' := by simp
    mul_mem' a b k := by rw [map_mul, mul_assoc, a, b]
    inv_mem' a k := by rw [← a]; simp }
  have ev : ∀ᶠ z in 𝓝 1, ∀ k ∈ tsupport Φ, Φ (c z * k) = Φ k := h2.eventually_forall_of_forall_eventually fun k _ => by
    simpa [sub_eq_zero] using ((h1.comp_continuous (hc.fst'.mul continuous_snd)).sub (h1.comp_continuous continuous_snd)).eventually_eq (1, k)
  have : Finite (Z ⧸ H) := H.quotient_finite_of_isOpen <| H.isOpen_of_mem_nhds (g := 1) <| by
    filter_upwards [ev, (continuous_inv.tendsto' 1 1 inv_one).eventually ev] with z a b k
    by_contra n
    exact n ((image_eq_zero_of_notMem_tsupport fun m => n (by simpa using (b _ m).symm)).trans
      (image_eq_zero_of_notMem_tsupport (mt (a k) n)).symm)
  obtain ⟨T, hT⟩ : ∃ T : Z ⧸ H → X → V, ∀ z : Z, T z = fun k => Φ (c z * k) := ⟨fun q k => Φ (c q.out * k), fun z => funext fun k => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H z
    dsimp only; rw [e, mul_comm z, map_mul, mul_assoc, h.2]⟩
  let _ := Fintype.ofFinite (Z ⧸ H)
  have : NeZero (Monoid.exponent (Z ⧸ H) : C) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  let _ := Fintype.ofFinite (Z ⧸ H →* Cˣ)
  refine ⟨Z ⧸ H →* Cˣ, inferInstance, (·.comp (QuotientGroup.mk' H)), fun i => ∑ q, ((i q : C) / Fintype.card (Z ⧸ H →* Cˣ)) • T q,
    fun i => ?_, fun i z k => ?_, ?_⟩
  · refine Finset.sum_induction _ (fun Ψ : X → V => IsLocallyConstant Ψ ∧ HasCompactSupport Ψ) (fun _ _ a b => ⟨a.1.add b.1, a.2.add b.2⟩)
      ⟨.const 0, .zero⟩ fun q _ => QuotientGroup.induction_on q fun z => ?_
    rw [hT]
    generalize (i z : C) / _ = a
    exact ⟨(h1.comp_continuous (continuous_const_mul (c z))).comp (a • ·),
      (h2.comp_homeomorph (.mulLeft (c z))).comp_left (g := (a • ·)) (smul_zero a)⟩
  · simp only [Finset.sum_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (.mulRight (z : Z ⧸ H)) _ _ fun q => QuotientGroup.induction_on q fun w => ?_
    simp only [Equiv.coe_mulRight, Pi.smul_apply]
    rw [map_mul, ← QuotientGroup.mk_mul, hT, hT, smul_smul]
    exact congrArg₂ _ (by simp; ring) (by simp [mul_assoc])
  · rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Finset.sum_div]
    rw [Fintype.sum_eq_single 1]
    · simpa using (hT 1).symm
    intro q hq
    obtain ⟨i, hi⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ C hq
    have : ∑ i : Z ⧸ H →* Cˣ, (i q : C) = 0 :=
      sum_hom_units_eq_zero ((Units.coeHom C).comp (MonoidHom.eval q)) fun e => hi (Units.ext (DFunLike.congr_fun e i))
    simp [this]

theorem exists_linear {R M P ι : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (v : ι → M) (w : ι → P)
    (s : Surjective (Finsupp.linearCombination R v)) (h : ∀ (s : Finset ι) (c : ι → R), ∑ i ∈ s, c i • v i = 0 → ∑ i ∈ s, c i • w i = 0) :
    ∃ L : M →ₗ[R] P, ∀ i, L (v i) = w i := by
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination R w) (fun c hc => h c.support c hc) ∘ₗ
    ((Finsupp.linearCombination R v).quotKerEquivOfSurjective s).symm.toLinearMap, fun i => ?_⟩
  rw [show v i = Finsupp.linearCombination R v (.single i 1) by simp, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact (Finsupp.linearCombination_single ..).trans (one_smul ..)

section
variable {σ O Λ : Type} [CommRing O] [IsLocalRing O] [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ] (s : Finset σ) (r : σ → Λ)

theorem exists_res_form [IsLocalHom (algebraMap O Λ)] {c : σ → O} (h : IsUnit (∑ i ∈ s, r i * algebraMap O Λ (c i))) :
    ∃ z : σ → O, IsUnit (∑ i ∈ s, z i * c i) ∧ ∀ d : σ → O, IsUnit (∑ i ∈ s, z i * d i) → IsUnit (∑ i ∈ s, r i * algebraMap O Λ (d i)) := by
  simp only [← residue_ne_zero_iff_isUnit] at h ⊢
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (ResidueField O) h
  choose z hz using fun i => residue_surjective (l (residue Λ (r i)))
  have e (d : σ → O) : residue O (∑ i ∈ s, z i * d i) = l (residue Λ (∑ i ∈ s, r i * algebraMap O Λ (d i))) := by
    simp only [map_sum, map_mul, hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm]; rfl
  exact ⟨z, e c ▸ hl, fun d => mt fun k => by rw [e, k, map_zero]⟩

open Bdry in
theorem disjoint {R R' : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R'] [IsNoetherianRing R']
    [Algebra O R] [Algebra Λ R'] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'} {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'}
    (hF : Extends F f) (loc : ∀ a, IsUnit (f a) → IsUnit a) (hf : ∀ c, f (algebraMap O R c) = algebraMap Λ R' (algebraMap O Λ c))
    (hI : ∀ c ∈ maximalIdeal O, algebraMap O R c ∈ I) (hI' : ∀ c ∈ maximalIdeal Λ, algebraMap Λ R' c ∈ I') (hT : T ∈ maximalIdeal R)
    (dec : ∀ a : R, ∃ (c : O) (b : R), ∃ j ∈ I, a = algebraMap O R c + j + T * b) {z : σ → O}
    (hz : ∀ d : σ → O, IsUnit (∑ i ∈ s, z i * d i) → IsUnit (∑ i ∈ s, r i * algebraMap O Λ (d i))) {x : σ → Bdry I T}
    (h : ∑ i ∈ s, z i • x i ∉ ideal I T) : IsUnit (∑ i ∈ s, r i • F (x i)) := by
  have I1 : I ≤ maximalIdeal R := le_maximalIdeal (by rintro rfl; simp [ideal, Ideal.map_top] at h)
  have key (n : ℕ) (a : σ → R) (k : ¬ IsUnit (algebraMap R' (Bdry I' T') (∑ i ∈ s, r i • f (a i)))) :
      ∃ b, ∑ i ∈ s, z i • a i - T ^ n * b ∈ I := by
    induction n generalizing a with
    | zero => exact ⟨∑ i ∈ s, z i • a i, by simp⟩
    | succ n ih =>
      choose c b j hj e using fun i => dec (a i)
      rw [show ∑ i ∈ s, r i • f (a i) = algebraMap Λ R' (∑ i ∈ s, r i * algebraMap O Λ (c i)) + ∑ i ∈ s, r i • f (j i) +
        f T * ∑ i ∈ s, r i • f (b i) by simp [e, hf, Algebra.smul_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]] at k
      have nu : ¬ IsUnit (∑ i ∈ s, r i * algebraMap O Λ (c i)) := fun u => k <| .map _ <| notMem_maximalIdeal.1 <| by
        rw [Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ (maximalIdeal R') (mt (loc T) hT)),
          Ideal.add_mem_iff_left _ (sum_mem fun i _ => (maximalIdeal R').smul_of_tower_mem _ (mt (loc _) (I1 (hj i))))]
        exact notMem_maximalIdeal.2 (u.map _)
      refine (ih b fun u => k (isUnit_of_sub_mem (((isUnit_T I T).map F).mul u) ?_)).imp fun d hd => ?_
      · rw [hF.eq, ← map_mul, ← map_sub, add_sub_cancel_right]
        exact Ideal.mem_map_of_mem _ (add_mem (hI' _ nu) (sum_mem fun i _ => I'.smul_of_tower_mem _ (hF.le (hj i))))
      convert add_mem (add_mem (hI _ (mt (hz c) nu)) (sum_mem (t := s) fun i _ => I.smul_of_tower_mem (z i) (hj i))) (I.mul_mem_left T hd) using 1
      simp [e, Algebra.smul_def, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_left_comm _ T]; ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i ∈ s, ∃ a, x i - algebraMap R _ a * inv I T ^ m ∈ ideal I T :=
    Eventually.exists (f := atTop) <| s.eventually_all.2 fun i _ => by
      obtain ⟨a, m, k⟩ := approx_one (x i)
      exact (eventually_ge_atTop m).mono fun n l => ⟨T ^ (n - m) * a, by rwa [term_eq a l]⟩
  choose! a ha using hm
  by_contra nu
  replace key n := key n a fun u => nu <| isUnit_of_sub_mem (u.mul ((isUnit_inv.pow m).map F)) <| by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun i hi => ?_
    rw [smul_eq, Algebra.smul_def, map_mul, mul_assoc, ← mul_sub, ← hF.eq, ← map_mul, ← map_sub]
    exact Ideal.mul_mem_left _ _ (hF.mem (ha i hi))
  have : ∑ i ∈ s, z i • a i ∈ I := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine IsHausdorff.haus' (I := maximalIdeal R) _ fun n => SModEq.zero.2 ?_
    obtain ⟨b, e⟩ := key n
    rw [(Submodule.Quotient.eq I).2 e, ← smul_eq_mul, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hT n) trivial
  refine h ((Submodule.sub_mem_iff_left _ ((ideal I T).mul_mem_right (inv I T ^ m) (Ideal.mem_map_of_mem _ this))).1 ?_)
  rw [map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine sum_mem fun i hi => ?_
  rw [smul_eq, Algebra.smul_def, map_mul, mul_assoc, ← mul_sub]
  exact Ideal.mul_mem_left _ _ (ha i hi)

variable {p : ℕ} [Fact p.Prime] {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
  [IsFiniteZpModule p H] [IsNoetherianRing O] [PComplete p O] [IsNoetherianRing Λ] [PComplete p Λ] {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H}
open Iwasawa

omit [Algebra O Λ] in
theorem map_smul' (hφ : E.IsHom E' φ) (j : O →+* Λ) [IsLocalHom j] (c : O) (x : E.𝔸 O) : Edge.map hφ j (c • x) = j c • Edge.map hφ j x := by
  rw [smul_eq, smul_eq, map_mul, Edge.map_algebraMap]; congr 2; simp

theorem decomp (hD : E.D = ⊤) (a : Iwasawa O G) : ∃ (c : O) (b : _), ∃ j ∈ E.I O, a = algebraMap O _ c + j + E.T O * b := by
  have h1 : augIdeal O (insert E.γ {d | d ∈ E.D ∧ E.ℓ d = 1}) ≤ Ideal.span {E.T O} ⊔ E.I O := by
    refine augIdeal_le.2 ?_
    rintro g (rfl | hg)
    exacts [Ideal.mem_sup_left (Ideal.mem_span_singleton_self _), Ideal.mem_sup_right (E.of_sub_one_mem_I O hg.1 hg.2)]
  rw [← augIdeal_topologicalClosure (p := p)] at h1
  have h2 : RingHom.ker (aug O G) ≤ Ideal.span {E.T O} ⊔ E.I O := (ker_aug (p := p)).trans_le <| augIdeal_le.2 fun g _ =>
    h1 (of_sub_one_mem_augIdeal (E.mem_of_norm_le E.γ_mem (hD.ge trivial) (E.norm_le _ (hD.ge trivial)) (Subgroup.isClosed_topologicalClosure _)
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl)))
      fun x a b => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr ⟨a, b⟩))))
  obtain ⟨b, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 (@h2 (a - algebraMap O _ (aug O G a)) (by simp))
  exact ⟨aug O G a, b, j, hj, by linear_combination -e⟩

theorem exists_unit_form (hD : E.D = ⊤) (hφ : E.IsHom E' φ) [IsLocalHom (algebraMap O Λ)] {c : σ → O}
    (h : IsUnit (∑ i ∈ s, r i * algebraMap O Λ (c i))) : ∃ z : σ → O, IsUnit (∑ i ∈ s, z i * c i) ∧
      ∀ x : σ → E.𝔸 O, IsUnit (∑ i ∈ s, z i • x i) → IsUnit (∑ i ∈ s, r i • Edge.map hφ (algebraMap O Λ) (x i)) :=
  (exists_res_form s r h).imp fun z k => ⟨k.1, fun x u =>
    disjoint s r (f := (push Λ φ).toRingHom.comp (mapCoeff G (algebraMap O Λ))) ⟨Edge.map_algebraMap hφ _, hφ.I_le _⟩
      (fun a u => .of_map (mapCoeff G (algebraMap O Λ)) _ (.of_map (push Λ φ) _ u)) (by simp) (fun _ => E.algebraMap_mem_I)
      (fun _ => E'.algebraMap_mem_I) (fun u => by simpa [Edge.T] using u.map (aug O G)) (decomp hD) k.2 ((E.isUnit_iff hD).1 u)⟩

end
end ArtinSoluble.L.Vec.CoefficientExtension₂
