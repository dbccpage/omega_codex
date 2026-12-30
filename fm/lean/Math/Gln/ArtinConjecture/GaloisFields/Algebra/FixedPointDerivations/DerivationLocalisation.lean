import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArtinGaloisProofs.F8A_tw
open MvPowerSeries Finsupp

section Series
variable {O : Type} [CommRing O] {σ τ : Type}

lemma pderiv_renameEquiv (e : σ ≃ τ) (x : MvPowerSeries σ O) (i : σ) :
    CompatibilityTheory.MvPowerSeries.pderiv O (e i) (renameEquiv O e x) = renameEquiv O e (CompatibilityTheory.MvPowerSeries.pderiv O i x) := by
  have hc : ∀ (y : MvPowerSeries σ O) (k : σ →₀ ℕ),
      coeff (embDomain e.toEmbedding k) (renameEquiv O e y) = coeff k y :=
    fun y k => coeff_embDomain_rename e.toEmbedding y k
  ext n
  obtain ⟨k, rfl⟩ : ∃ k, n = embDomain e.toEmbedding k := by
    refine ⟨n.mapDomain e.symm, ?_⟩
    rw [embDomain_eq_mapDomain, ← mapDomain_comp]
    have h : ((e.toEmbedding : σ → τ) ∘ e.symm) = id := funext fun a => e.apply_symm_apply a
    rw [h, mapDomain_id]
  have h1 : embDomain e.toEmbedding k + single (e i) 1 = embDomain e.toEmbedding (k + single i 1) := by
    rw [embDomain_eq_mapDomain, embDomain_eq_mapDomain, mapDomain_add, mapDomain_single]; rfl
  have h2 : embDomain e.toEmbedding k (e i) = k i := embDomain_apply_self _ _ _
  rw [coeff_pderiv, h1, h2, hc, hc, coeff_pderiv]

lemma mapDomain_fst_apply {α β : Type} [Fintype β] (d : α × β →₀ ℕ) (a : α) :
    mapDomain Prod.fst d a = ∑ b, d (a, b) := by
  classical
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [mapDomain_add, hu, hv, Finset.sum_add_distrib]
  | single z c =>
    obtain ⟨a', b'⟩ := z
    rw [mapDomain_single]
    by_cases h : a' = a
    · subst h; simp [Finsupp.single_apply]
    · simp [h]

lemma chain {α β : Type} [Fintype α] [Fintype β] (x : MvPowerSeries (α × β) O) (a : α) :
    rename Prod.fst (∑ b, CompatibilityTheory.MvPowerSeries.pderiv O (a, b) x) = CompatibilityTheory.MvPowerSeries.pderiv O a (rename Prod.fst x) := by
  classical
  ext n
  simp only [map_sum, coeff_rename, coeff_pderiv, Finset.sum_mul]
  set T' := (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain (Prod.fst : α × β → α)) (n + single a 1)).toFinset with hT'
  have hw : ∀ d ∈ T', ((n a : O) + 1) = ∑ b, (d (a, b) : O) := by
    intro d hd
    have h : mapDomain Prod.fst d = n + single a 1 := by simpa [hT'] using hd
    have h2 := congrArg (fun z : α →₀ ℕ => (z a : O)) h
    simp [mapDomain_fst_apply] at h2
    exact h2.symm
  rw [show ∑ d ∈ T', coeff d x * ((n a : O) + 1) = ∑ d ∈ T', ∑ b, coeff d x * (d (a, b) : O) from
    Finset.sum_congr rfl fun d hd => by rw [hw d hd, Finset.mul_sum]]
  rw [Finset.sum_comm (s := T')]
  refine Finset.sum_congr rfl fun b _ => ?_
  set T := (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain (Prod.fst : α × β → α)) n).toFinset with hT
  refine (Finset.sum_bij_ne_zero (fun d _ _ => d + single (a, b) 1) ?_ ?_ ?_ ?_)
  · intro d hd _
    have h : mapDomain Prod.fst d = n := by simpa [hT] using hd
    simp [hT', mapDomain_add, mapDomain_single, h]
  · intro d _ _ d' _ _ h
    exact add_right_cancel h
  · intro d' hd' hne
    have h : mapDomain Prod.fst d' = n + single a 1 := by simpa [hT'] using hd'
    have h0 : d' (a, b) ≠ 0 := fun h0 => hne (by simp [h0])
    have hle : single (a, b) 1 ≤ d' := by
      rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr h0
    have hd : d' - single (a, b) 1 + single (a, b) 1 = d' := tsub_add_cancel_of_le hle
    have hm : mapDomain Prod.fst (d' - single (a, b) 1) = n := by
      refine add_right_cancel (b := single a 1) ?_
      rw [← h, ← congrArg (mapDomain Prod.fst) hd, mapDomain_add, mapDomain_single]
    refine ⟨d' - single (a, b) 1, by simpa [hT] using hm, ?_, hd⟩
    have h1 : ((d' - single (a, b) 1 : α × β →₀ ℕ) (a, b) : O) + 1 = (d' (a, b) : O) := by
      conv_rhs => rw [← hd]
      simp
    rw [hd, h1]; exact hne
  · intro d _ _
    simp

end Series

section Ext
variable {R : Type} [CommRing R] (I : Ideal R) (δ : R →+ R)

lemma leibniz_pow {S : Type} [CommRing S] (π : R →+* S) (e : R →+ S)
    (he : ∀ x y, e (x * y) = π x * e y + π y * e x) (M : Ideal S) (hπ : ∀ x ∈ I, π x ∈ M) :
    ∀ n, ∀ x ∈ I ^ (n + 1), e x ∈ M ^ n := by
  intro n
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      rw [he]
      refine add_mem ?_ ?_
      · refine Ideal.mul_mem_right _ _ ?_
        have : π u ∈ (I ^ (n + 1)).map π := Ideal.mem_map_of_mem _ hu
        rw [Ideal.map_pow] at this
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hπ) _ this
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (hπ v hv) (ih u hu)
    | add u _ v _ hu hv => rw [map_add]; exact add_mem hu hv

variable (hδ : ∀ x y, δ (x * y) = x * δ y + y * δ x)
include hδ

lemma delta_cong {n : ℕ} {u v : R}
    (h : (Submodule.Quotient.mk u : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk v) :
    (Submodule.Quotient.mk (δ u) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (δ v) := by
  rw [Submodule.Quotient.eq, smul_eq_mul, Ideal.mul_top] at h ⊢
  rw [← map_sub]
  exact leibniz_pow I (RingHom.id R) δ hδ I (fun x hx => hx) n _ h

lemma exists_extension : ∃ E : AdicCompletion I R →+ AdicCompletion I R,
    (∀ x y, E (x * y) = x * E y + y * E x) ∧
    ∀ r, E (algebraMap R _ r) = algebraMap R _ (δ r) := by
  classical
  have hs : ∀ (x : AdicCompletion I R) (n : ℕ), ∃ u, Submodule.Quotient.mk u = x.val n :=
    fun x n => Submodule.Quotient.mk_surjective _ _
  choose r hr using hs
  let E0 : AdicCompletion I R → AdicCompletion I R := fun x =>
    ⟨fun n => Submodule.Quotient.mk (δ (r x (n + 1))), by
      intro k n hkn
      show Submodule.Quotient.mk (δ (r x (n + 1))) = Submodule.Quotient.mk (δ (r x (k + 1)))
      refine delta_cong I δ hδ ?_
      rw [hr x (k + 1), ← x.prop (Nat.succ_le_succ hkn), ← hr x (n + 1)]
      rfl⟩
  have key : ∀ x (n : ℕ) u, Submodule.Quotient.mk u = x.val (n + 1) →
      (E0 x).val n = Submodule.Quotient.mk (δ u) :=
    fun x n u hu => delta_cong I δ hδ ((hr x (n + 1)).trans hu.symm)
  refine ⟨AddMonoidHom.mk' E0 ?_, ?_, ?_⟩
  · intro x y
    refine AdicCompletion.ext fun n => ?_
    rw [key (x + y) n (r x (n + 1) + r y (n + 1)) (by
      rw [Submodule.Quotient.mk_add, hr, hr]; rfl), map_add, Submodule.Quotient.mk_add]
    rfl
  · intro x y
    show E0 (x * y) = x * E0 y + y * E0 x
    refine AdicCompletion.ext fun n => ?_
    have hx : x.val n = Submodule.Quotient.mk (r x (n + 1)) := by
      rw [← x.prop (Nat.le_succ n), ← hr x (n + 1)]; rfl
    have hy : y.val n = Submodule.Quotient.mk (r y (n + 1)) := by
      rw [← y.prop (Nat.le_succ n), ← hr y (n + 1)]; rfl
    rw [key (x * y) n (r x (n + 1) * r y (n + 1)) (by
      rw [AdicCompletion.val_mul, ← hr x (n + 1), ← hr y (n + 1)]; rfl), hδ]
    show _ = x.val n * (E0 y).val n + y.val n * (E0 x).val n
    rw [hx, hy]
    rfl
  · intro u
    show E0 _ = _
    refine AdicCompletion.ext fun n => ?_
    rw [key _ n u rfl]
    rfl

end Ext

lemma approx_completion {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : AdicCompletion (IsLocalRing.maximalIdeal R) R) (n : ℕ) :
    ∃ l, x - algebraMap R _ l ∈
      IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal R) R) ^ n := by
  obtain ⟨l, hl⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  refine ⟨l, ?_⟩
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval
      (IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact hl.symm

lemma exists_localisation {A L : Type} [CommRing A] [CommRing L] [Algebra A L] (M : Submonoid A)
    [IsLocalization M L] (p : A →+ A) (hp : ∀ x y, p (x * y) = x * p y + y * p x) :
    ∃ δ : L →+ L, (∀ x y, δ (x * y) = x * δ y + y * δ x) ∧
      ∀ a, δ (algebraMap A L a) = algebraMap A L (p a) := by
  have hp1 : p 1 = 0 := by
    have h := hp 1 1
    simp only [one_mul] at h
    simpa using h
  let mkp : L → L → TrivSqZeroExt L L := fun u v => (u, v)
  have fmk : ∀ u v, (mkp u v).fst = u := fun _ _ => rfl
  have smk : ∀ u v, (mkp u v).snd = v := fun _ _ => rfl
  let φ : A →+* TrivSqZeroExt L L :=
    { toFun := fun a => mkp (algebraMap A L a) (algebraMap A L (p a))
      map_one' := TrivSqZeroExt.ext (by rw [fmk, map_one]; rfl) (by rw [smk, hp1, map_zero]; rfl)
      map_zero' := TrivSqZeroExt.ext (by rw [fmk, map_zero]; rfl) (by rw [smk, map_zero, map_zero]; rfl)
      map_add' := fun a b => TrivSqZeroExt.ext (by rw [fmk, map_add]; rfl)
        (by rw [smk, map_add, map_add]; rfl)
      map_mul' := fun a b => TrivSqZeroExt.ext (by rw [fmk, map_mul]; rfl) (by
        rw [smk, hp, map_add, map_mul, map_mul, TrivSqZeroExt.snd_mul, fmk, fmk, smk, smk,
          smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        ring) }
  have hu : ∀ s : M, IsUnit (φ s) := fun s =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units L s)
  let ψ : L →+* TrivSqZeroExt L L := IsLocalization.lift hu
  have hψ : ∀ a, ψ (algebraMap A L a) = φ a := fun a => IsLocalization.lift_eq hu a
  have hfst : ∀ l, (ψ l).fst = l := by
    intro l
    have h : ((TrivSqZeroExt.fstHom L L L).toRingHom.comp ψ) = RingHom.id L := by
      refine IsLocalization.ringHom_ext M (RingHom.ext fun a => ?_)
      show (ψ (algebraMap A L a)).fst = _
      rw [hψ]; rfl
    exact congrArg (fun g : L →+* L => g l) h
  refine ⟨AddMonoidHom.mk' (fun l => (ψ l).snd) (fun a b => by simp), fun a b => ?_, fun a => ?_⟩
  · show (ψ (a * b)).snd = a * (ψ b).snd + b * (ψ a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  · show (ψ (algebraMap A L a)).snd = _
    rw [hψ]; rfl

end ArtinGaloisProofs.F8A_tw
