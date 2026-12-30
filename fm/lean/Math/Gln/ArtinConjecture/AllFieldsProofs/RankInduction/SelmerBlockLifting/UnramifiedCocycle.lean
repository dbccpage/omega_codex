import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerBlockLifting.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BlockJoinCoordinates
open ArtinSoluble ArtinSoluble.CA Matrix

section Unr
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {A₀ : Type} [CommRing A₀]

theorem cocycle_eq_zero [IsNoetherianRing A₀] {R X : Type} [CommRing R] [AddCommGroup X] [Module R X] [Module A₀ X]
    {π : Representation R G X} {J : Set G} {h : G → X} (a : IsContCocycle A₀ π J h) (I : Set G) (φ : G)
    (hD : ∀ H : Subgroup G, IsClosed (H : Set G) → (∀ g ∈ I, g ∈ H) → φ ∈ H → ∀ g, g ∈ H)
    (hI : ∀ g ∈ I, h g = 0) (hφ : h φ = 0) (g : G) : h g = 0 :=
  hD a.zeros a.cont.isClosed_zero hI hφ g

omit [Group G] in
theorem isCont_of_locConst {X : Type} [AddCommGroup X] [Module A₀ X] {h : G → X} (hl : IsLocallyConstant h)
    (hf : (Set.range h).Finite) : IsCont A₀ h :=
  ⟨Submodule.span A₀ (Set.range h), Submodule.fg_span hf, fun t => Submodule.subset_span ⟨t, rfl⟩, fun _ t => by
    filter_upwards [hl.eventually_eq t] with t' e
    rw [e, sub_self]; exact zero_mem _⟩

theorem isLocallyConstant_toZModPow (m : ℕ) : IsLocallyConstant fun x : ℤ_[p] => PadicInt.toZModPow (p := p) m x := by
  have hopen : IsOpen ((Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-m : ℤ))
      (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    ext x; rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow, mem_closedBall_zero_iff]
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun c => ?_
  obtain ⟨x₀, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) m) c
  have e : (fun x : ℤ_[p] => PadicInt.toZModPow (p := p) m x) ⁻¹' {PadicInt.toZModPow m x₀} =
      (fun x => x - x₀) ⁻¹' ((RingHom.ker (PadicInt.toZModPow (p := p) m) : Ideal ℤ_[p]) : Set ℤ_[p]) := by
    ext x; simp [RingHom.mem_ker, map_sub, sub_eq_zero]
  rw [e, PadicInt.ker_toZModPow]
  exact hopen.preimage (continuous_sub_right x₀)

variable {k ι : Type} [Field k] [Algebra A₀ k] [Fintype ι] [DecidableEq ι]

theorem exists_unr_cocycle [IsNoetherianRing A₀] [Nonempty ι] (hpk : (p : k) = 0) (ρ : MatRep G ι k) (hρ : MatRep.Cont A₀ ρ)
    (I : Set G) (φ : G) (hD : ∀ H : Subgroup G, IsClosed (H : Set G) → (∀ g ∈ I, g ∈ H) → φ ∈ H → ∀ g, g ∈ H)
    (hI : ∀ g ∈ I, ρ g = 1) (ν : G →* Multiplicative ℤ_[p]) (hν : Continuous ν) (hνI : ∀ g ∈ I, ν g = 1)
    (hνφ : ν φ = Multiplicative.ofAdd 1) (a : ι → k) :
    ∃ x : G → ι → k, IsContCocycle A₀ ρ.lin ∅ x ∧ (∀ g ∈ I, x g = 0) ∧ x φ = a := by
  classical
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 hpk
  let U : Matrix ι ι k := ρ φ
  let f : Module.End k (ι → k) := Matrix.toLin' (U - 1)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow f)
  set N := N₀ + 1 with hNdef
  have hc : IsCompl (f ^ N).ker (f ^ N).range := hN₀ N (Nat.le_succ _)
  have hf : ∀ (j : ℕ) (v : ι → k), (f ^ j) v = (U - 1) ^ j *ᵥ v := fun j v => by
    rw [← Matrix.toLin'_pow]; rfl
  obtain ⟨a₀, ha₀, a₁, ⟨y, rfl⟩, rfl⟩ :=
    Submodule.mem_sup.1 (show a ∈ (f ^ N).ker ⊔ (f ^ N).range by rw [hc.sup_eq_top]; trivial)
  rw [LinearMap.mem_ker, hf] at ha₀
  let m : ι → k := (f ^ N₀) y
  have hm : U *ᵥ m - m = (f ^ N) y := by
    rw [hf]; show U *ᵥ (f ^ N₀) y - (f ^ N₀) y = _
    rw [hf, hNdef, pow_succ', ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hcomm : Commute U ((U - 1) ^ N) := ((Commute.refl U).sub_right (Commute.one_right U)).pow_right N
  have hstab : ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → (U - 1) ^ N *ᵥ (U *ᵥ v) = 0 := fun v hv => by
    rw [Matrix.mulVec_mulVec, ← hcomm.eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hstabp : ∀ (j : ℕ) (v : ι → k), (U - 1) ^ N *ᵥ v = 0 → (U - 1) ^ N *ᵥ (U ^ j *ᵥ v) = 0 := fun j => by
    induction j with
    | zero => intro v hv; simpa using hv
    | succ j ih => intro v hv; rw [show U ^ (j + 1) = U * U ^ j from pow_succ' U j, ← Matrix.mulVec_mulVec]; exact hstab _ (ih v hv)
  have hNle : N ≤ p ^ N := (Nat.lt_pow_self hp.out.one_lt).le
  have hq : ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → U ^ (p ^ N) *ᵥ v = v := fun v hv => by
    have e : U ^ (p ^ N) = (U - 1) ^ (p ^ N) + 1 := by
      have := add_pow_char_pow_of_commute (R := Matrix ι ι k) p N (Commute.one_right (U - 1))
      rwa [sub_add_cancel, one_pow] at this
    rw [e, Matrix.add_mulVec, Matrix.one_mulVec, show p ^ N = (p ^ N - N) + N by omega, pow_add, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero, zero_add]
  set Q := p ^ (N + 1) with hQdef
  have hQ : Q = p ^ N * p := pow_succ p N
  have hUQ : ∀ (t : ℕ) (v : ι → k), (U - 1) ^ N *ᵥ v = 0 → U ^ (t * p ^ N) *ᵥ v = v := fun t => by
    induction t with
    | zero => intro v _; simp
    | succ t ih => intro v hv; rw [add_one_mul, pow_add, ← Matrix.mulVec_mulVec, hq v hv, ih v hv]
  have hUper : ∀ (j t : ℕ) (v : ι → k), (U - 1) ^ N *ᵥ v = 0 → U ^ (j + t * Q) *ᵥ v = U ^ j *ᵥ v := fun j t v hv => by
    rw [pow_add, ← Matrix.mulVec_mulVec, hQ, show t * (p ^ N * p) = (t * p) * p ^ N by ring, hUQ _ v hv]
  let s : ℕ → ι → k := fun j => ∑ i ∈ Finset.range j, U ^ i *ᵥ a₀
  have s_mem : ∀ j, (U - 1) ^ N *ᵥ s j = 0 := fun j => by
    simp only [s, Matrix.mulVec_sum]
    exact Finset.sum_eq_zero fun i _ => hstabp i a₀ ha₀
  have s_add : ∀ i j, s (i + j) = s i + U ^ i *ᵥ s j := fun i j => by
    simp only [s, Finset.sum_range_add, Matrix.mulVec_sum, Matrix.mulVec_mulVec, pow_add]
  have s_mul : ∀ t, s (t * p ^ N) = t • s (p ^ N) := fun t => by
    induction t with
    | zero => simp [s]
    | succ t ih => rw [add_one_mul, s_add, ih, hUQ t _ (s_mem _), add_smul, one_smul]
  have s_Q : ∀ t, s (t * Q) = 0 := fun t => by
    rw [hQ, show t * (p ^ N * p) = (t * p) * p ^ N by ring, s_mul, mul_smul]
    rw [show (p • s (p ^ N) : ι → k) = (p : k) • s (p ^ N) from (Nat.cast_smul_eq_nsmul k p _).symm, hpk, zero_smul,
      smul_zero]
  have s_per : ∀ j t, s (j + t * Q) = s j := fun j t => by rw [s_add, s_Q, Matrix.mulVec_zero, add_zero]
  let n : G → ℕ := fun g => (PadicInt.toZModPow (p := p) (N + 1) (Multiplicative.toAdd (ν g))).val
  haveI : NeZero Q := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have n_lt : ∀ g, n g < Q := fun g => ZMod.val_lt _
  have n_mul : ∀ g h, ∃ t, n g + n h = n (g * h) + t * Q := fun g h => by
    refine ⟨(n g + n h) / Q, ?_⟩
    have : n (g * h) = (n g + n h) % Q := by
      simp only [n, map_mul, toAdd_mul, map_add]; exact ZMod.val_add _ _
    rw [this, mul_comm]; exact (Nat.mod_add_div _ _).symm
  have n_I : ∀ g ∈ I, n g = 0 := fun g hg => by simp [n, hνI g hg]
  have hQ1 : 1 < Q := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt
  have n_φ : n φ = 1 := by
    haveI : Fact (1 < Q) := ⟨hQ1⟩
    simp only [n, hνφ, toAdd_ofAdd, map_one]; exact ZMod.val_one Q
  have n_lc : IsLocallyConstant n :=
    ((isLocallyConstant_toZModPow (N + 1)).comp_continuous (continuous_toAdd.comp hν)).comp _
  have n_one : n 1 = 0 := by simp [n]
  have H_one : ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ 1 *ᵥ v = U ^ (n 1) *ᵥ v := fun v _ => by simp [n_one]
  have H_mul : ∀ {g h : G}, (∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ g *ᵥ v = U ^ (n g) *ᵥ v) →
      (∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ h *ᵥ v = U ^ (n h) *ᵥ v) →
      ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ (g * h) *ᵥ v = U ^ (n (g * h)) *ᵥ v := fun {g h} hg hh v hv => by
    obtain ⟨t, ht⟩ := n_mul g h
    rw [map_mul, ← Matrix.mulVec_mulVec, hh v hv, hg _ (hstabp _ v hv), Matrix.mulVec_mulVec, ← pow_add, ht,
      hUper _ _ v hv]
  have H_inv : ∀ {g : G}, (∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ g *ᵥ v = U ^ (n g) *ᵥ v) →
      ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ g⁻¹ *ᵥ v = U ^ (n g⁻¹) *ᵥ v := fun {g} hg v hv => by
    obtain ⟨t, ht⟩ := n_mul g g⁻¹
    have h1 : ρ g *ᵥ (U ^ (n g⁻¹) *ᵥ v) = v := by
      rw [hg _ (hstabp _ v hv), Matrix.mulVec_mulVec, ← pow_add, ht, hUper _ _ v hv, mul_inv_cancel, n_one, pow_zero,
        Matrix.one_mulVec]
    calc ρ g⁻¹ *ᵥ v = ρ g⁻¹ *ᵥ (ρ g *ᵥ (U ^ (n g⁻¹) *ᵥ v)) := by rw [h1]
      _ = U ^ (n g⁻¹) *ᵥ v := by rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  let H : Subgroup G :=
    { carrier := {g | ∀ v : ι → k, (U - 1) ^ N *ᵥ v = 0 → ρ g *ᵥ v = U ^ (n g) *ᵥ v}
      mul_mem' := H_mul
      one_mem' := H_one
      inv_mem' := H_inv }
  have hρc : ∀ v : ι → k, IsCont A₀ fun g => ρ g *ᵥ v := fun v => by
    let Lv : Matrix ι ι k →ₗ[A₀] (ι → k) :=
      { toFun := fun M => M *ᵥ v
        map_add' := fun M M' => Matrix.add_mulVec M M' v
        map_smul' := fun r M => by ext i; simp [Matrix.mulVec, dotProduct, Finset.smul_sum] }
    exact hρ.isCont.map Lv
  have Hclosed : IsClosed (H : Set G) := by
    have e : (H : Set G) = ⋂ v ∈ {v : ι → k | (U - 1) ^ N *ᵥ v = 0},
        ⋃ j ∈ Finset.range Q, ({g | n g = j} ∩ {g | ρ g *ᵥ v = U ^ j *ᵥ v}) := by
      ext g
      simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range, exists_prop]
      constructor
      · intro hg v hv; exact ⟨n g, n_lt g, rfl, hg v hv⟩
      · rintro hg v hv; obtain ⟨j, -, rfl, e⟩ := hg v hv; exact e
    rw [e]
    refine isClosed_biInter fun v _ => ?_
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun j _ => ?_
    exact (n_lc.isClosed_fiber j).inter ((hρc v).isClosed_eq (IsCont.const _))
  have hH : ∀ g (v : ι → k), (U - 1) ^ N *ᵥ v = 0 → ρ g *ᵥ v = U ^ (n g) *ᵥ v :=
    fun g => hD H Hclosed (fun g hg v _ => by simp [hI g hg, n_I g hg]) (fun v _ => by rw [n_φ, pow_one]) g
  refine ⟨fun g => s (n g) + (ρ g *ᵥ m - m), ⟨fun g h => ?_, ?_, fun _ h => h.elim⟩, fun g hg => ?_, ?_⟩
  · obtain ⟨t, ht⟩ := n_mul g h
    simp only [ArtinSoluble.MatRep.lin_apply, Matrix.mulVec_add, Matrix.mulVec_sub, hH g _ (s_mem _)]
    rw [map_mul, ← Matrix.mulVec_mulVec, ← s_per (n (g * h)) t, ← ht, s_add]
    abel
  · refine IsCont.add (isCont_of_locConst (by exact n_lc.comp s) ?_) ((hρc m).sub (IsCont.const m))
    exact (Set.finite_range fun j : Fin Q => s j).subset (by rintro _ ⟨g, rfl⟩; exact ⟨⟨n g, n_lt g⟩, rfl⟩)
  · simp [n_I g hg, hI g hg, s]
  · simp only [n_φ, s, Finset.sum_range_one, pow_zero, Matrix.one_mulVec]
    rw [hm]
theorem isCont_lin (ρ : MatRep G ι k) (hρ : MatRep.Cont A₀ ρ) (v : ι → k) : IsCont A₀ fun g => ρ.lin g v := by
  let Lv : Matrix ι ι k →ₗ[A₀] (ι → k) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M M' => Matrix.add_mulVec M M' v
      map_smul' := fun r M => by ext i; simp [Matrix.mulVec, dotProduct, Finset.smul_sum] }
  exact (hρ.isCont.map Lv).congr fun g => (ArtinSoluble.MatRep.lin_apply ρ g v).symm
end Unr
end ArtinAllFieldsProofs.BlockJoinCoordinates
