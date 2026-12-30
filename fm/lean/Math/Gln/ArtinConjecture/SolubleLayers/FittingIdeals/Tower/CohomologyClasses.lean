import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.CocycleTrivialisation
noncomputable section
namespace ArtinSoluble.R.LayerTower
open Setting
open DiscreteCohomology (Z1 B1 TrivialOn)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B : D.Layer} {Z : Set (Place p)}
  {A M M' : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  {ρ : Representation A D.GK M} {ρ' : Representation A D.GK M'}

section
variable [TopologicalSpace M] [DistribMulAction D.GK M] (hs : ∀ g m, ρ g m = g • m)
  {H : Subgroup (𝔾 p)} {b : D.GK → M}
include hs

theorem exists_continuous_cocycle_of_mem_Z1 (h : b ∈ Z1 ρ H) : ∃ b', Continuous b' ∧ (∀ x ∈ H.subgroupOf D.K, b' x = b x) ∧
    ∀ x ∈ H.subgroupOf D.K, ∀ y ∈ H.subgroupOf D.K, d1 b' x y = 0 := by
  obtain ⟨b', hc, e⟩ := exists_continuous h.1
  refine ⟨b', hc, e, fun x hx y hy => ?_⟩
  rw [d1, e x hx, e y hy, e (x * y) (H.mul_mem hx hy), h.2 x y hx hy, hs]; abel

theorem mem_Z1p_of_continuous [DiscreteTopology M] (hc : Continuous b) (h : ∀ x ∈ B.sub, ∀ y ∈ B.sub, d1 b x y = 0)
    (hI : ∀ t ∈ inertiaOff D (pPlaces p), t ∈ B.sub → b (1 * t) = b 1) : b ∈ Z1p ρ B.U := by
  have : b ∈ Z1 ρ B.U := ⟨smoothOn_of_continuous hc, fun x y hx hy => by
    have := h x hx y hy
    rw [d1] at this
    rw [hs]; linear_combination (norm := abel) -this⟩
  exact ⟨this, fun w hw t ht htB => by simpa [DiscreteCohomology.Z1.map_one this] using hI t ⟨w, hw, ht⟩ htB⟩
end

theorem inertia_invariant_of_mem_Z1p {h : D.GK → M} (hh : h ∈ Z1p ρ B.U) : Inv1 (inertiaOff D (pPlaces p)) B.sub h :=
  fun t ⟨w, hw, ht⟩ htB x hx => by simp [hh.1.2 x t hx htB, hh.2 w hw t ht htB]

theorem lift_of_local (hρ : T.IsModule ρ) (hB : T.Bot B) (hZ : IsPrimeSet D.Kc Z) (hp : Z ⊆ pPlaces p)
    (f : M →ₗ[A] M') (hf : ∀ g m, f (ρ g m) = ρ' g (f m)) {h : D.GK → M'} (hh : h ∈ Z1p ρ' B.U)
    (hsurj : ∀ g : D.GK, (g : 𝔾 p) ∈ B.U → ∃ m, f m = h g)
    (hloc : ∀ v ∈ Z, ∃ k ∈ Z1 ρ (v.D ⊓ B.U), ∀ g : D.GK, (g : 𝔾 p) ∈ v.D ⊓ B.U → f (k g) = h g) :
    ∃ B', T.Ext Z B B' ∧ ∃ k ∈ Z1p ρ B'.U, ∀ g : D.GK, (g : 𝔾 p) ∈ B'.U → f (k g) = h g := by
  obtain ⟨_, _, _, _, hs⟩ := exists_inst hρ
  simp only [hs] at hf
  obtain ⟨b₀, hc, e⟩ := exists_continuous (hh.1.1.comp₂ hh.1.1 fun x _ => Function.invFun f x)
  obtain ⟨B₁, h₁, hu⟩ := exists_unram hρ hB (isCompact_range hc).finite_of_discrete
  have l : B₁.sub ≤ B.sub := fun _ h => h₁.le h
  have hfb : ∀ x ∈ B₁.sub, f (b₀ x) = h x := fun x hx => by
    rw [e x (l hx)]; exact Function.invFun_eq (hsurj x (l hx))
  have hI : Inv1 (inertiaOff D (pPlaces p)) B₁.sub b₀ := fun t ht htB x hx => by
    rw [e x (l hx), e (x * t) (l (mul_mem hx htB)), inertia_invariant_of_mem_Z1p hh t ht (l htB) x (l hx)]
  have hM : ActsOn B₁.sub M := ⟨one_smul _, fun x _ y _ => mul_smul x y⟩
  have hsub : ∀ (k : D.GK → M) x y, d1 (b₀ - k) x y = d1 b₀ x y - d1 k x y := fun k x y => by
    simp only [d1, Pi.sub_apply, smul_sub]; abel
  have hU := Set.union_eq_left.2 hp
  obtain ⟨B₂, h₂, b, hbc, hbN, hb, hbI, -⟩ := solve hs hρ h₁.bot hZ (.inl hp) f.toAddMonoidHom.ker
    (fun g a (ha : f a = 0) => by simp [hf, ha]) (d1 b₀) (continuous_d1 hc)
    (fun x hx y hy => by
      show f _ = 0
      rw [d1, map_add, map_sub, hf, hfb x hx, hfb y hy, hfb _ (mul_mem hx hy), hh.1.2 x y (l hx) (l hy)]; abel)
    (factorSet₂_d1 hM _) (by
      rw [hU]
      exact inv2_d1 (fun t ht g _ => inertiaOff_conj (isLevel_pPlaces _).stable ht g) hM hI
        fun t ht htB y _ => hs _ _ ▸ hu t ht htB _ ⟨y, rfl⟩)
    (fun _ => Set.univ) ⟨fun v hv => by
      obtain ⟨k, hk, hfk⟩ := hloc v hv
      rw [← h₁.D_eq (hp hv)] at hk hfk
      obtain ⟨k', hkc, ek, dk⟩ := exists_continuous_cocycle_of_mem_Z1 hs hk
      exact ⟨b₀ - k', trivial, hc.sub hkc, fun x hx => by simp [ek x hx, hfk x hx, hfb x hx.2],
        fun x hx y hy => by rw [hsub, dk x hx y hy, sub_zero]⟩, by intros; trivial⟩
  rw [hU] at hbI
  refine ⟨B₂, (h₁.anti hp).trans h₂, b₀ - b, mem_Z1p_of_continuous hs (hc.sub hbc) (fun x hx y hy => ?_) fun t ht htB => ?_, fun g hg => ?_⟩
  · rw [hsub, hb x hx y hy, sub_self]
  · simp only [Pi.sub_apply, hbI t ht htB 1 (one_mem _), hI t ht (h₂.le htB) 1 (one_mem _)]
  · simp [hfb g (h₂.le hg), show f (b g) = 0 from hbN g]

theorem exists_global (hρ : T.IsModule ρ) (hB : T.Bot B) {ι : Type} (v : ι → Place p)
    (hv : ∀ i, v i ∈ pPlaces p) (x : ι → D.GK → M) (hx : ∀ i, x i ∈ Z1 ρ ((v i).D ⊓ B.U))
    (he : ∀ i j, ∀ g ∈ B.sub, g • v i = v j → (fun a => ρ g (x i (g⁻¹ * a * g))) - x j ∈ B1 ρ ((v j).D ⊓ B.U)) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ h ∈ Z1p ρ B'.U, ∀ i, ∀ g : D.GK, (g : 𝔾 p) ∈ B.U →
      (fun a => ρ g (h (g⁻¹ * a * g))) - x i ∈ B1 ρ ((v i).D ⊓ B.U) := by
  obtain ⟨_, _, _, _, hs⟩ := exists_inst hρ
  have hM : ActsOn B.sub M := ⟨one_smul _, fun x _ y _ => mul_smul x y⟩
  have h0 : IsTwoCocycleOn₂ B.sub fun _ _ => (0 : M) := by intro _ _ _ _ _ _; simp
  have lc : ∀ {g a : D.GK} {w w' : Place p}, g • w = w' → a ∈ loc B w' → g⁻¹ * a * g ∈ loc B w := by
    rintro g a w _ rfl ha; exact loc_conj g ha
  obtain ⟨B', h', b, hbc, -, hb, hbI, hbΛ⟩ := solve hs hρ hB (isLevel_pPlaces _).1 (.inl le_rfl) ⊤
    (fun _ _ _ => trivial) (fun _ _ => 0) continuous_const (fun _ _ _ _ => trivial) h0
    (fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩)
    (fun w => {b | ∀ i, ∀ g ∈ B.sub, g • w = v i → (fun a => ρ g (b (g⁻¹ * a * g))) - x i ∈ B1 ρ ((v i).D ⊓ B.U)})
    ⟨fun w _ => by
      by_cases h : ∃ i, ∃ g ∈ B.sub, g • v i = w
      · obtain ⟨i, g, hg, rfl⟩ := h
        obtain ⟨k, hkc, ek, dk⟩ := exists_continuous_cocycle_of_mem_Z1 hs (hx i)
        refine ⟨transp (fun _ _ => 0) g 0 k, fun j g' hg' e => ?_, continuous_transp continuous_const _ _ hkc,
          fun _ _ => trivial, fun a ha b hb => d1_transp hM h0 hg ha.2 hb.2 0 (dk _ (lc rfl ha) _ (lc rfl hb))⟩
        rw [← mul_smul] at e
        obtain ⟨m, hm⟩ := he i j _ (mul_mem hg' hg) e
        refine ⟨m, fun a ha => Eq.trans ?_ (hm a ha)⟩
        simp only [Pi.sub_apply, ← ek _ (lc e ha)]
        simp only [transp, hs, mul_smul, mul_inv_rev, mul_assoc, smul_zero, add_zero, sub_zero]
      · exact ⟨fun _ => 0, fun i g hg e => (h ⟨i, g⁻¹, inv_mem hg, by rw [← e, inv_smul_smul]⟩).elim,
          continuous_const, fun _ _ => trivial, by simp [d1]⟩,
    fun w _ b hb g hg m _ b' hb' i g' hg' e => by
      obtain ⟨n, hn⟩ := hb i _ (mul_mem hg' hg) (by rw [mul_smul, e])
      refine ⟨n - g' • m, fun a ha => ?_⟩
      have := hn a ha
      simp only [Pi.sub_apply, hb' _ (lc e ha)]
      simp only [Pi.sub_apply, transp, hs, mul_smul, mul_inv_rev, mul_assoc, add_zero, sub_zero, smul_add,
        smul_sub, smul_inv_smul] at this ⊢
      linear_combination (norm := abel) this⟩
  rw [Set.union_self] at hbI
  exact ⟨B', h', b, mem_Z1p_of_continuous hs hbc hb fun t ht htB => hbI t ht htB 1 (one_mem _), fun i g hg =>
    hbΛ (g⁻¹ • v i) (Place.smul_mem_pPlaces.2 (hv i)) i g hg (smul_inv_smul _ _)⟩

theorem exists_nu {w : Place p} (hw : T.New B w) : ∃ (n : D.GK → ZMod (p ^ 1)) (C : D.Layer),
    IsAnticyclotomicSplit (pPlaces p ∪ T.Φ) C ∧ Continuous n ∧ (∀ x y, n (x * y) = n x + n y) ∧ (∀ x ∈ B.sub, x ∈ C.sub ↔ n x = 0) ∧
    ∀ v ∈ w.prime D.Kc, v.I ≤ B.U ∧ (∀ a, ∃ τ : D.GK, (τ : 𝔾 p) ∈ v.I ∧ n τ = a) ∧
      ∀ x ∈ v.I, x ∈ C.U → ∃ y ∈ v.I, y ^ p = x := by
  obtain ⟨ν, C, hC, hU, hν⟩ := exists_char rfl (primeSet_Φ T (isLevel_pPlaces _).1) (.inr hw.good)
    (fun e => e.elim hw.good.1 hw.not_mem) (tameChar w 1 (w.D ⊓ D.K) fun g hg => eps_mod hg.2)
  refine ⟨fun x => (ν x).toAdd, C, hC, continuous_toAdd.comp ν.continuous, by simp,
    fun x hx => (hU x).trans (and_iff_right (B.le_Kω hx)), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hI : (g • w).I ≤ B.U := fun x hx => by
    simpa [mul_assoc] using B.conj_mem g hg _ (hw.unram (Place.mem_I_smul.1 hx))
  have key : ∀ x ∈ w.I, g * x * g⁻¹ ∈ C.U → PadicInt.toZModPow 1 (w.tame x) = 0 := fun x hx e => by
    have e : x ∈ C.U := by simpa [mul_assoc] using C.conj_mem g⁻¹ (inv_mem hg) _ e
    exact (hν ⟨x, C.le_K e⟩ (w.I_le_D hx)).symm.trans ((hU ⟨x, C.le_K e⟩).1 e).2
  have : Fact (p ^ 1).Prime := ⟨by rw [pow_one]; exact Fact.out⟩
  refine ⟨hI, fun a => ?_, fun x hx e => ?_⟩
  · obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn hw.good.1 1
    have h1 : g * τ * g⁻¹ ∈ (g • w).I := Place.conj_mem_I_smul.2 hτ
    obtain ⟨t, ht, h2⟩ : ∃ t : D.GK, (t : 𝔾 p) ∈ (g • w).I ∧ (ν t).toAdd ≠ 0 :=
      ⟨⟨_, B.le_K (hI h1)⟩, h1, fun k => by
        have := key τ hτ ((hU ⟨_, B.le_K (hI h1)⟩).2 ⟨B.le_Kω (hI h1), k⟩)
        rw [e, map_one] at this; exact one_ne_zero this⟩
    refine ⟨t ^ (a / (ν t).toAdd).val, Subgroup.pow_mem _ ht _, ?_⟩
    simp only [map_pow, toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
    exact div_mul_cancel₀ _ h2
  · rw [Place.mem_I_smul] at hx
    obtain ⟨y, hy, k⟩ := exists_root hw.moving hx (key _ hx (by simpa [mul_assoc] using e))
    exact ⟨_, Place.conj_mem_I_smul.2 hy, by rw [conj_pow, k]; group⟩

theorem exists_sub_one (hρ : T.IsModule ρ) (hp : ∀ m : M, p • m = 0) (hB : T.Bot B)
    (hu : ∀ v ∉ pPlaces p, TrivialOn ρ (v.I ⊓ B.U)) {w : Place p} (hw : T.New B w) {h : D.GK → M}
    (hh : h ∈ Z1p ρ B.U) (h0 : ∀ v ∈ w.prime D.Kc, h ∈ B1 ρ (v.D ⊓ B.U)) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ k ∈ Z1p ρ B'.U, ∀ v ∈ w.prime D.Kc,
      (∀ x ∈ v.D ⊓ B.U, ∃ t ∈ v.I ⊓ B.U, x * t ∈ B'.U) ∧ ∃ τ : D.GK, (τ : 𝔾 p) ∈ v.I ⊓ B.U ∧
        (fun a => ρ τ (k (τ⁻¹ * a * τ))) - k - h ∈ B1 ρ B'.U := by
  obtain ⟨_, _, _, _, hs⟩ := exists_inst hρ
  have : Module (ZMod (p ^ 1)) M := AddCommGroup.zmodModule (by simpa using hp)
  have comm : ∀ (g : D.GK) (z : ZMod (p ^ 1)) (m : M), g • z • m = z • g • m := fun g =>
    ZMod.map_smul (DistribSMul.toAddMonoidHom M g)
  have : ContinuousSMul (ZMod (p ^ 1)) M := ⟨continuous_of_discreteTopology⟩
  obtain ⟨n, C, hC, hnc, hn, hker, hv⟩ := exists_nu hw
  have hZ : IsPrimeSet D.Kc (pPlaces p ∪ w.prime D.Kc) := (isLevel_pPlaces _).1.union (w.isPrimeSet_prime _)
  obtain ⟨B₁, h₁, hnI⟩ : ∃ B₁, T.Ext (pPlaces p ∪ w.prime D.Kc) B B₁ ∧
      ∀ t ∈ inertiaOff D (pPlaces p ∪ (pPlaces p ∪ w.prime D.Kc)), t ∈ B₁.sub → n t = 0 := by
    obtain ⟨C₁, hC₁, k⟩ := exists_absorb_abelian (primeSet_Φ T hZ) hC.isAnticyclotomic.abelian
    refine ⟨_, hC₁.ext hB, fun t ⟨v, hv, ht⟩ htB => (hker t htB.1).1 ?_⟩
    by_cases e : v ∈ T.Φ
    · exact hC.unram (.inr e) ⟨ht, t.2⟩
    · exact k v (hv <| .inl ·) (fun k => k.elim (hv <| .inr ·) e) ⟨ht, htB.2⟩
  have l : B₁.sub ≤ B.sub := fun _ h => h₁.le h
  obtain ⟨h', hhc, eh, dh⟩ := exists_continuous_cocycle_of_mem_Z1 hs hh.1
  obtain ⟨B₂, h₂, k, hkc, -, hk, hkI, -⟩ := solve hs hρ h₁.bot hZ
    (.inr fun v hv g hg => hu v hv g ⟨hg.1, h₁.le hg.2⟩) ⊤ (fun _ _ _ => trivial) (fun x y => n y • h' x)
    (by fun_prop) (fun _ _ _ _ => trivial)
    (fun x hx y hy z _ => by
      have := congrArg (n z • ·) (dh x (l hx) y (l hy))
      simp only [d1, smul_add, smul_sub, smul_zero, comm, hn, add_smul] at this ⊢
      linear_combination (norm := abel) this)
    (fun t ht htB x hx y _ => by
      simp only [eh x (l hx), eh _ (l (mul_mem hx htB)), inertia_invariant_of_mem_Z1p hh t (inertiaOff_union ht) (l htB) x (l hx),
        hn, hnI t ht htB, add_zero, and_self])
    (fun _ => Set.univ) ⟨by
      rintro v (hv | hv)
      · refine ⟨fun _ => 0, trivial, continuous_const, fun _ _ => trivial, fun x _ y hy => ?_⟩
        simp [d1, (hker y (l hy.2)).1 (hC.split v (.inl hv) ⟨hy.1, B₁.le_Kω hy.2⟩)]
      · obtain ⟨m, hm⟩ := h0 v hv
        refine ⟨fun x => n x • m, trivial, by fun_prop, fun _ _ => trivial, fun x hx y _ => ?_⟩
        simp only [d1, eh x (l hx.2), hm x ⟨hx.1, h₁.le hx.2⟩, hs, comm, hn, add_smul, smul_sub]; abel,
      by intros; trivial⟩
  replace h₂ := h₁.trans h₂
  have l₂ : B₂.sub ≤ B.sub := fun _ h => h₂.le h
  have hI₂ : ∀ v ∈ w.prime D.Kc, ∀ t : D.GK, (t : 𝔾 p) ∈ v.I → t ∈ B₂.sub := fun v e t ht =>
    h₂.split v (.inr e) ⟨v.I_le_D ht, (hv v e).1 ht⟩
  have hk0 : ∀ x ∈ B₂.sub, ∀ y ∈ (B₂ ⊓ C).sub, d1 k x y = 0 := fun x hx y hy => by
    rw [hk x hx y hy.1, (hker y (l₂ hy.1)).1 hy.2, zero_smul]
  refine ⟨B₂ ⊓ C, (h₂.anti Set.subset_union_left).trans (hC.ext h₂.bot), k,
    mem_Z1p_of_continuous hs hkc (fun x hx => hk0 x hx.1) ?_, fun v e => ⟨fun x hx => ?_, ?_⟩⟩
  · rintro t ⟨v, hvp, ht⟩ htB
    by_cases e : v ∈ w.prime D.Kc
    · obtain ⟨y, hy, ey⟩ := (hv v e).2.2 t ht htB.2
      obtain ⟨y, rfl⟩ : ∃ y' : D.GK, ↑y' = y := ⟨⟨y, B.le_K ((hv v e).1 hy)⟩, rfl⟩
      obtain rfl : y ^ p = t := Subtype.ext ey
      have hyB := hI₂ v e y hy
      have : ∀ j : ℕ, k (y ^ j) = k 1 + j • k y := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          have := hk y hyB _ (pow_mem hyB j)
          rw [eh y (l₂ hyB), hh.2 v hvp y hy (l₂ hyB), smul_zero, d1, ← hs, hu v hvp y ⟨hy, l₂ hyB⟩] at this
          rw [pow_succ', succ_nsmul, ← add_assoc, ← ih]
          linear_combination (norm := abel) -this
      rw [one_mul, this, hp, add_zero]
    · exact hkI t ⟨v, by simp [hvp, e], ht⟩ htB.1 1 (one_mem _)
  · obtain ⟨x, rfl⟩ : ∃ x' : D.GK, ↑x' = x := ⟨⟨x, B.le_K hx.2⟩, rfl⟩
    obtain ⟨t, ht, et⟩ := (hv v e).2.1 (-n x)
    have : x * t ∈ B₂.sub := B₂.sub.mul_mem (h₂.split v (.inr e) hx) (hI₂ v e t ht)
    exact ⟨t, ⟨ht, (hv v e).1 ht⟩, this, (hker _ (l₂ this)).2 (by simp [hn, et])⟩
  · obtain ⟨t, ht, et⟩ := (hv v e).2.1 (-1)
    refine ⟨t, ⟨ht, (hv v e).1 ht⟩, k t, fun a ha => ?_⟩
    have e1 := hk a ha.1 t (hI₂ v e t ht)
    have e2 := hk0 t (hI₂ v e t ht) _ ((inferInstance : (B₂ ⊓ C).sub.Normal).conj_mem' a ha t)
    rw [d1, et, neg_one_smul, eh a (l₂ ha.1)] at e1
    rw [d1, show t * (t⁻¹ * a * t) = a * t by group] at e2
    simp only [Pi.sub_apply, hs]
    linear_combination (norm := abel) e2 - e1

end ArtinSoluble.R.LayerTower
