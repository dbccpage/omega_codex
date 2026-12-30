import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Logarithm

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Cocycle

open Matrix Iwasawa Topology Filter

variable {p : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]

theorem exists_eq_sub {Y : Type*} [MulAction G Y] (c : G → Y → ℤ_[p])
    (hc : ∀ γ γ' y, c (γ * γ') y = c γ (γ' • y) + c γ' y) (h : ∀ᶠ γ in 𝓝 1, ∀ y, c γ y = 0) :
    ∃ a : Y → ℤ_[p], ∀ γ y, c γ y = a y - a (γ • y) := by
  obtain ⟨s, hs, ho, h1⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  have fix (γ : G) (y : Y) (hy : γ • y = y) : c γ y = 0 := by
    have pow (m : ℕ) : c (γ ^ m) y = m * c γ y := by
      induction m with
      | zero => simpa using hs 1 h1 y
      | succ m ih => rw [pow_succ, hc, hy, ih]; push_cast; ring
    have := hs _ (hN (N.toSubgroup.pow_index_mem γ)) y
    rw [pow] at this
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)
  have (y : Y) : ∃ γ : G, γ • y = (Quotient.mk (MulAction.orbitRel G Y) y).out :=
    Quotient.mk_out (s := MulAction.orbitRel G Y) y
  choose t ht using this
  refine ⟨fun y => c (t y) y, fun γ y => ?_⟩
  have e : t (γ • y) • γ • y = t y • y := by
    rw [ht, ht, Quotient.sound (s := MulAction.orbitRel G Y) (MulAction.mem_orbit y γ)]
  have := hc (t (γ • y) * γ * (t y)⁻¹) (t y) y
  rw [fix _ (t y • y) (by rw [mul_smul, inv_smul_smul, mul_smul, e]), inv_mul_cancel_right, hc] at this
  linear_combination this

section Additive

variable [IsTopologicalGroup T] [CompactSpace T] {α : G → T →ₜ* T} (one : ∀ x, α 1 x = x)
  (mul : ∀ γ γ' x, α (γ * γ') x = α γ (α γ' x)) {l : G → Iwasawa p T}
  (hl : ∀ γ γ', l (γ * γ') = l γ + Iwasawa.map p (α γ) (l γ'))

include one mul hl

theorem exists_proj_eq (N : OpenNormalSubgroup T) (hN : ∀ γ, ∀ x ∈ N, α γ x ∈ N)
    (h : ∀ᶠ γ in 𝓝 1, proj p N (l γ) = 0) :
    ∃ a, ∀ γ, proj p N (l γ) = proj p N (Iwasawa.map p (α γ) a - a) := by
  classical
  let _ : MulAction G (T ⧸ N.toSubgroup) :=
    { smul γ := QuotientGroup.map _ _ (α γ).toMonoidHom (hN γ)
      one_smul := QuotientGroup.forall_mk.2 fun x => congrArg QuotientGroup.mk (one x)
      mul_smul γ γ' := QuotientGroup.forall_mk.2 fun x => congrArg QuotientGroup.mk (mul γ γ' x) }
  have key (γ : G) (y : T ⧸ N.toSubgroup) (a : Iwasawa p T) :
      (proj p N (Iwasawa.map p (α γ) a)).coeff (γ • y) = (proj p N a).coeff y := by
    induction a using Iwasawa.induction_on with
    | closed => exact isClosed_eq ((continuous_coeff _ _).comp (continuous_map _)) (continuous_coeff _ _)
    | of x =>
      have : (α γ x : T ⧸ N.toSubgroup) = γ • (x : T ⧸ N.toSubgroup) := rfl
      simp [map_of, proj_of, this, Finsupp.single_apply]
    | add a b ha hb => simp [ha, hb]
  obtain ⟨c, hc⟩ := exists_eq_sub (fun γ y => (proj p N (l γ)).coeff (γ • y))
    (fun γ γ' y => by simp [hl, mul_smul, key]) (h.mono fun γ hγ y => by simp [hγ])
  obtain ⟨a, ha⟩ := proj_surjective (p := p) N (.ofCoeff (Finsupp.equivFunOnFinite.symm c))
  refine ⟨a, fun γ => ?_⟩
  ext y
  obtain ⟨y, rfl⟩ := MulAction.surjective γ y
  simp [hc, key, ha]

theorem exists_eq_map_sub (cont : Continuous fun z : G × T => α z.1 z.2)
    (h : ∀ N, ∀ᶠ γ in 𝓝 1, proj p N (l γ) = 0) : ∃ a, ∀ γ, l γ = Iwasawa.map p (α γ) a - a := by
  let Z (N : OpenNormalSubgroup T) :=
    {a | ∀ γ, proj p N (l γ) = proj p N (Iwasawa.map p (α γ) a - a)}
  have mono {N N' : OpenNormalSubgroup T} (h : N.toSubgroup ≤ N'.toSubgroup) : Z N ⊆ Z N' :=
    fun a ha γ => proj_eq_of_le h (ha γ)
  have closed (N) : IsClosed (Z N) := by
    simp only [Z, MonoidAlgebra.ext_iff, Finsupp.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun γ => isClosed_iInter fun y =>
      isClosed_eq continuous_const ((continuous_coeff _ _).comp ((continuous_map _).sub continuous_id))
  have nonempty (N) : (Z N).Nonempty := by
    let C : Subgroup T := ⨅ γ, N.toSubgroup.comap (α γ).toMonoidHom
    have mem (x) : x ∈ C ↔ ∀ γ, α γ x ∈ N := Subgroup.mem_iInf
    have : ∀ᶠ x in 𝓝 (1 : T), ∀ γ ∈ Set.univ, α γ x ∈ N :=
      isCompact_univ.eventually_forall_of_forall_eventually fun γ _ =>
        (N.isOpen.preimage (cont.comp continuous_swap)).mem_nhds (by simp)
    have ho : IsOpen (C : Set T) :=
      C.isOpen_of_mem_nhds (this.mono fun x hx => (mem x).2 fun γ => hx γ trivial)
    obtain ⟨a, ha⟩ := exists_proj_eq one mul hl ⟨⟨C, ho⟩, inferInstance⟩
      (fun γ x hx => (mem _).2 fun γ' => mul γ' γ x ▸ (mem x).1 hx _) (h _)
    exact ⟨a, mono (fun x hx => one x ▸ (mem x).1 hx 1) ha⟩
  have : Nonempty (OpenNormalSubgroup T) := ⟨⟨⊤, inferInstance⟩⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z
    (fun N N' => ⟨N ⊓ N', mono inf_le_left, mono inf_le_right⟩) nonempty
    (fun N => (closed N).isCompact) closed
  exact ⟨a, fun γ => Iwasawa.ext fun N => Set.mem_iInter.1 ha N γ⟩

end Additive

theorem proj_integralLog [IsFree p T] (hp : p ≠ 2) {u : Iwasawa p T} (hu : augmentation p T u = 1)
    {N : OpenNormalSubgroup T} (h : proj p N u = proj p N 1) : proj p N (integralLog u) = 0 := by
  have h' : proj p N (frobeniusLift u) = proj p N (frobeniusLift 1) := by
    rw [frobeniusLift, proj_map, proj_map, proj_eq_of_le (fun x hx => ?_) h]
    exact show IsFree.powerMap (p : ℤ_[p]) x ∈ N.toSubgroup from
      IsFree.powerMap_natCast (p := p) p x ▸ pow_mem hx p
  ext y
  refine IsHausdorff.haus (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p]) _
    fun m => ?_
  obtain ⟨c, hc⟩ := isLogRatio_integralLog hp hu m
  have e : p ^ (m + 1) • proj p N (integralLog u) = p ^ (m + 1) • p ^ (m + 1) • proj p N (-c) := by
    have := congrArg (proj p N) hc
    simp only [map_sub, map_mul, map_pow, map_add, h, h', map_one, one_pow, map_natCast] at this
    simp only [nsmul_eq_mul, Nat.cast_pow, map_neg]
    linear_combination -this
  replace e := congrArg (·.coeff y) e
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply] at e
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, nsmul_right_injective (pow_ne_zero _ (NeZero.ne p)) e, nsmul_eq_mul,
    Nat.cast_pow]
  exact (pow_dvd_pow _ m.le_succ).mul_right _

variable {g : ℕ} (ρ : FullRepresentation p g G)

theorem eventually_eq_one [NeZero g] (ψ : G →* ℤ_[p])
    (h : ∀ γ v, v ≠ 0 → (ρ.hom γ)ᵀ *ᵥ v = v → ψ γ = 1) : ∀ᶠ γ in 𝓝 1, ψ γ = 1 := by
  have lift (w : Fin g ⊕ Fin g → ℤ_[p]) (hw : w ≠ 0) (a : ℤ_[p]) :
      ∃ t, ψ t = 1 ∧ ∀ x, (ρ.hom t)ᵀ *ᵥ x = x + (a * Symplectic.form w x) • w := by
    obtain ⟨t, ht⟩ := ρ.full _ (SymplecticGroup.transpose_mem (Symplectic.transvection_mem w a))
    refine ⟨t, h t w hw ?_, fun x => ?_⟩ <;>
      simp [ht, Symplectic.transvection_mulVec, Symplectic.form_self]
  let v : Fin g ⊕ Fin g → ℤ_[p] := Pi.single (.inl 0) 1
  have key (γ : G) (hγ : IsUnit (Symplectic.form v ((ρ.hom γ)ᵀ *ᵥ v))) : ψ γ = 1 := by
    set v' := (ρ.hom γ)ᵀ *ᵥ v with hv'
    have e : Symplectic.form (v - v') v' = Symplectic.form v v' := by
      rw [Symplectic.form, sub_dotProduct]
      exact sub_eq_self.2 (Symplectic.form_self v')
    obtain ⟨a, ha⟩ := hγ.exists_left_inv
    obtain ⟨t, h1, ht⟩ := lift (v - v')
      (sub_ne_zero.2 fun e => hγ.ne_zero (e ▸ Symplectic.form_self v)) a
    simpa [h1] using h (γ * t) v (by simp [v])
      (by rw [map_mul, transpose_mul, ← mulVec_mulVec, ← hv', ht, e, ha]; simp)
  obtain ⟨t, h1, ht⟩ := lift (Pi.single (.inr 0) 1) (by simp) 1
  have cont : Continuous fun γ => Symplectic.form v ((ρ.hom (γ * t))ᵀ *ᵥ v) := by
    unfold Symplectic.form
    fun_prop
  filter_upwards [(Units.isOpen.preimage cont).mem_nhds (x := 1)
    (by rw [Set.mem_preimage, one_mul, ht]; simp [Symplectic.form, v, J, mulVec_add])] with γ hγ
  simpa [h1] using key _ hγ

variable {ρ} {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])} {α : G → T →ₜ* T}
  (hα : ∀ γ x, (b (α γ x)).toAdd = ρ.hom γ *ᵥ (b x).toAdd) {δ : G → Iwasawa p T}

include hα

theorem act_eq (γ : G) (x : T) : α γ x = b.symm (.ofAdd (ρ.hom γ *ᵥ (b x).toAdd)) := by
  simp [← hα]

theorem continuous_act : Continuous fun z : G × T => α z.1 z.2 := by
  simp only [act_eq hα]
  exact b.symm.continuous.comp <| continuous_ofAdd.comp <|
    ρ.hom.continuous.fst'.matrix_mulVec (continuous_toAdd.comp b.continuous.snd')

theorem exists_coboundary (hp : p ≠ 2) (hδ : ∀ γ γ', δ (γ * γ') = δ γ * Iwasawa.map p (α γ) (δ γ'))
    (haug : ∀ γ, augmentation p T (δ γ) = 1) (hker : ∀ γ, ρ.hom γ = 1 → δ γ = 1)
    (h : ∀ N, ∀ᶠ γ in 𝓝 1, proj p N (δ γ) = proj p N 1) :
    ∃ u, augmentation p T u = 1 ∧ ∀ γ, u * δ γ = Iwasawa.map p (α γ) u := by
  have := IsFree.of_equiv_pi b
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  have aug (γ γ') := (augmentation_map (α γ) _).trans (haug γ')
  obtain ⟨z, hz⟩ := ρ.full (-1) (SymplecticGroup.neg_mem (one_mem _))
  have inv (x) : α z x = x⁻¹ := by simp [act_eq hα, hz, neg_mulVec]
  have sq : Function.Bijective fun x : T => x ^ 2 := by
    have h2 : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 <|
      PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
    convert (IsFree.powerEquiv (T := T) h2.unit).bijective
    exact (IsFree.powerMap_natCast 2 _).symm
  obtain ⟨a, ha, hl⟩ : ∃ a ∈ augmentationIdeal p T ^ 2,
      ∀ γ, integralLog (δ γ) = Iwasawa.map p (α γ) a - a := by
    obtain ⟨a, hl⟩ := exists_eq_map_sub (α := α) (l := fun γ => integralLog (δ γ))
      (by simp [act_eq hα]) (by simp [act_eq hα])
      (fun γ γ' => by rw [hδ, integralLog_mul hp (haug _) (aug _ _), map_integralLog hp _ (haug _)])
      (continuous_act hα) fun N => (h N).mono fun γ => proj_integralLog hp (haug γ)
    have e := (mem_sq_iff.1 (integralLog_mem_sq hp (haug z))).2
    rw [hl, barycentre_sub, barycentre_map, inv, div_eq_one, inv_eq_iff_mul_eq_one] at e
    replace e : barycentre a = 1 := sq.1 (by simpa [pow_two] using e)
    exact ⟨_, sub_of_barycentre_mem_sq a, fun γ => by simp [hl, e]⟩
  obtain ⟨t, ht : t ^ 2 = _⟩ := sq.2 (barycentre (δ z))⁻¹
  have hb (γ) : t * barycentre (δ γ) = α γ t := by
    have e : δ (z * γ) = δ (γ * z) := by
      rw [← mul_inv_cancel_left (γ * z) (z * γ), hδ (γ * z), hker (_⁻¹ * _), map_one, mul_one]
      rw [map_mul, show ρ.hom (z * γ) = ρ.hom (γ * z) by simp [hz], ← map_mul, inv_mul_cancel, map_one]
    replace e := congrArg barycentre e
    simp only [hδ, barycentre_mul_of_augmentation (haug _) (aug _ _), barycentre_map, inv] at e
    refine sq.1 (?_ : _ ^ 2 = _ ^ 2)
    rw [← map_pow, mul_pow, ht, map_inv, ← inv_mul_eq_iff_eq_mul.2 e]
    simp [pow_two, mul_comm, mul_left_comm]
  have he := augmentation_integralExp hp ha
  obtain ⟨u, hu, rfl, rfl⟩ : ∃ u, augmentation p T u = 1 ∧ barycentre u = t ∧ integralLog u = a :=
    ⟨Iwasawa.of p t * integralExp a, by simp [he],
      by simp [barycentre_mul_of_augmentation (augmentation_of t) he, barycentre_integralExp hp ha],
      by simp [integralLog_mul hp (augmentation_of t) he, integralLog_integralExp hp ha]⟩
  refine ⟨u, hu, fun γ => eq_of_integralLog_eq hp (by simp [hu, haug])
    ((augmentation_map _ _).trans hu) ?_ ?_⟩
  · rw [barycentre_mul_of_augmentation hu (haug _), hb, barycentre_map]
  · rw [integralLog_mul hp hu (haug _), hl, map_integralLog hp _ hu, add_sub_cancel]

theorem augmentation_eq_one {γ : G} {a : Iwasawa p T}
    (h : ∀ (χ : T →* PadicAlgCl p) hχ, χ ≠ 1 → (∀ x, χ (α γ x) = χ x) → eval p χ hχ a = 1)
    {v : Fin g ⊕ Fin g → ℤ_[p]} (hv : v ≠ 0) (hγ : (ρ.hom γ)ᵀ *ᵥ v = v) : augmentation p T a = 1 := by
  let φ : T →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun x => .ofAdd (v ⬝ᵥ (b x).toAdd)) (by simp),
    continuous_ofAdd.comp (continuous_const.dotProduct (continuous_toAdd.comp b.continuous))⟩
  have hφ (x) : φ x = .ofAdd (v ⬝ᵥ (b x).toAdd) := rfl
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  suffices Iwasawa.map p φ a = 1 by rw [← augmentation_map φ, this, map_one]
  refine ext_eval_generic {φ (b.symm (.ofAdd (Pi.single i 1)))} ?_ fun χ hχ hne => ?_
  · rw [Finset.mem_singleton, eq_comm]
    simpa [hφ] using hi
  · rw [Iwasawa.eval_map, map_one]
    refine h _ _ (fun e => hne _ (Finset.mem_singleton_self _) (DFunLike.congr_fun e _))
      fun x => congrArg χ (?_ : φ _ = φ _)
    rw [hφ, hφ, hα, dotProduct_mulVec, ← mulVec_transpose, hγ]

theorem exists_character_mul_coboundary [NeZero g] (hp : p ≠ 2)
    (hδ : ∀ γ γ', δ (γ * γ') = δ γ * Iwasawa.map p (α γ) (δ γ')) (hker : ∀ γ, ρ.hom γ = 1 → δ γ = 1)
    (h : ∀ γ (χ : T →* PadicAlgCl p) hχ, χ ≠ 1 → (∀ x, χ (α γ x) = χ x) → eval p χ hχ (δ γ) = 1) :
    ∃ (ψ : G →ₜ* ℤ_[p]) (u : Iwasawa p T), IsUnit u ∧ ∀ γ, u * δ γ = ψ γ • Iwasawa.map p (α γ) u := by
  have := IsFree.of_equiv_pi b
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  obtain ⟨ψ, hψ⟩ : ∃ ψ : G →* ℤ_[p], ∀ γ, augmentation p T (δ γ) = ψ γ :=
    ⟨⟨⟨fun γ => augmentation p T (δ γ), by simp [hker]⟩, by simp [hδ, augmentation_map]⟩, fun _ => rfl⟩
  have near := eventually_eq_one ρ ψ fun γ v hv hγ => hψ γ ▸ augmentation_eq_one hα (h γ) hv hγ
  have triv {γ} (e : ψ γ = 1) : ψ γ⁻¹ • δ γ = δ γ := by rw [ψ.ker.inv_mem e, one_smul]
  have finite (N) : ∀ᶠ γ in 𝓝 1, proj p N (ψ γ⁻¹ • δ γ) = proj p N 1 := by
    have : ∀ᶠ γ in 𝓝 (1 : G), ∀ x ∈ Set.univ, α γ x / x ∈ N :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        (N.isOpen.preimage ((continuous_act hα).div' continuous_snd)).mem_nhds (by simp [act_eq hα])
    filter_upwards [this, near] with γ hN h1
    rw [triv h1, proj_eq_proj_iff_eval]
    intro χ hχ hle
    obtain rfl | hne := eq_or_ne χ 1
    · rw [eval_trivial, hψ, h1, map_one, map_one]
    · rw [map_one]
      exact h γ χ hχ hne fun x => χ.div_mem_ker_iff.1 (hle (hN x trivial))
  obtain ⟨u, hu, e⟩ := exists_coboundary (δ := fun γ => ψ γ⁻¹ • δ γ) hα hp
    (fun γ γ' => by rw [map_smul, smul_mul_smul_comm, _root_.mul_inv_rev, map_mul, hδ, mul_comm])
    (fun γ => by rw [map_smul, hψ, smul_eq_mul, ← map_mul, inv_mul_cancel, map_one])
    (fun γ e => by rw [triv (by rw [← hψ, hker γ e, map_one]), hker γ e]) finite
  refine ⟨⟨ψ, continuous_of_continuousAt_one ψ (continuousAt_const.congr (EventuallyEq.symm near))⟩, u,
    .of_map (augmentation p T) u (hu ▸ isUnit_one), fun γ => ?_⟩
  change _ = ψ γ • _
  rw [← e, mul_smul_comm, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Cocycle
