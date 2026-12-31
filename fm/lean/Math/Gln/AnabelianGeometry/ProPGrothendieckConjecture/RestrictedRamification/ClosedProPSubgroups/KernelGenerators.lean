import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.ClosedProPSubgroups.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.E
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification.G ProPGrothendieck.RestrictedRamification.H ProPGrothendieck.RestrictedRamification.B Module Polynomial
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G]
theorem dense_closure_ofAdd_one_padicInt : Dense (Subgroup.closure {ofAdd (1 : ℤ_[p])} : Set (Multiplicative ℤ_[p])) := by
  refine Dense.mono (s₁ := Set.range fun n : ℕ => ofAdd (n : ℤ_[p])) ?_ (PadicInt.denseRange_natCast (p := p))
  rintro _ ⟨n, rfl⟩
  have : ofAdd (n : ℤ_[p]) = ofAdd (1 : ℤ_[p]) ^ n := by rw [← ofAdd_nsmul]; simp
  have h2 := (Subgroup.closure {ofAdd (1 : ℤ_[p])}).pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) n
  rwa [← this] at h2
theorem exists_continuous_padic_power_hom (x : G) (hx : ∀ V : OpenNormalSubgroup G, ∃ k, x ^ p ^ k ∈ V) : ∃ f : Multiplicative ℤ_[p] →ₜ* G, f (ofAdd 1) = x := by
  have H (V : OpenNormalSubgroup G) : ∃ t : Multiplicative ℤ_[p] →* G ⧸ V.toSubgroup, IsLocallyConstant t ∧ t (ofAdd 1) = QuotientGroup.mk' V.toSubgroup x := by
    have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    obtain ⟨k, hk⟩ := hx V
    obtain ⟨c, hc⟩ := exists_padicHom_apply_one_of_pow_prime_pow_eq_one (p := p) (QuotientGroup.mk' V.toSubgroup x) k ((map_pow _ _ _).symm.trans ((QuotientGroup.eq_one_iff _).2 hk))
    exact ⟨c.toMonoidHom, (IsLocallyConstant.iff_continuous _).2 c.continuous_toFun, hc⟩
  choose t h0 h1 using H
  obtain ⟨f, hf⟩ := CuspidalExtension.exists_lift_of_maps_to_finite_quotients dense_closure_ofAdd_one_padicInt t h0 (by rintro _ rfl; exact ⟨x, h1⟩)
  exact ⟨f, CuspidalExtension.eq_of_forall_openNormal_quotient_eq fun V => by rw [hf, h1]⟩
omit [Pf G] in
theorem padic_power_mem_of_isClosed (f : Multiplicative ℤ_[p] →ₜ* G) {K : Subgroup G} (c : IsClosed (K : Set G)) (h : f (ofAdd 1) ∈ K) (s) : f s ∈ K :=
  closure_minimal (t := (K.comap f.toMonoidHom : Set _)) ((Subgroup.closure_le (Subgroup.comap _ _)).2 (Set.singleton_subset_iff.2 (Subgroup.mem_comap.2 h))) (c.preimage f.continuous_toFun) (dense_closure_ofAdd_one_padicInt s)
theorem continuous_additive_eq_toAdd_mul {f : Multiplicative ℤ_[p] → ℤ_[p]} (cf : Continuous f) (af : ∀ a b, f (a * b) = f a + f b) (t) : f t = t.toAdd * f (ofAdd 1) := by
  have z : f 1 = 0 := by simpa using af 1 1
  refine PadicInt.denseRange_natCast.induction_on (p := fun u : ℤ_[p] => f (ofAdd u) = u * f (ofAdd 1)) t.toAdd (isClosed_eq (cf.comp continuous_ofAdd) (continuous_id.mul continuous_const)) fun n => ?_
  induction n with
  | zero => simpa using z
  | succ n ih => rw [Nat.cast_succ, ofAdd_add, af, ih]; ring
theorem character_eq_one_of_log_eq_one_of_proP {χ : G →* ℤ_[p]ˣ} (cχ : Continuous χ) {l : ℤ_[p]ˣ →* Multiplicative ℤ_[p]} (hl : ¬ p ∣ Nat.card l.ker) {g : G} (hg : ∀ V : OpenNormalSubgroup G, ∃ k, g ^ p ^ k ∈ V) (e : l (χ g) = 1) : χ g = 1 := by
  have pp : p.Prime := Fact.out
  have : Finite l.ker := Nat.finite_of_card_ne_zero fun z => hl (z ▸ dvd_zero p)
  have fE : ((l.ker : Set ℤ_[p]ˣ) \ {1}).Finite := (Set.toFinite (l.ker : Set ℤ_[p]ˣ)).subset Set.sdiff_subset
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := χ ⁻¹' ((l.ker : Set ℤ_[p]ˣ) \ {1})ᶜ) (fE.isClosed.isOpen_compl.preimage cχ) (by simp)
  obtain ⟨k, hk⟩ := hg V
  have e1 : χ g ^ p ^ k = 1 := by
    by_contra n
    exact hV hk ⟨by rw [map_pow]; exact l.ker.pow_mem e _, by rw [map_pow]; exact n⟩
  have e2 : χ g ^ Nat.card l.ker = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨χ g, e⟩ : l.ker)))
  have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one e1) (orderOf_dvd_of_pow_eq_one e2)
  rw [Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd pp).2 hl), Nat.dvd_one] at this
  exact orderOf_eq_one_iff.1 this
theorem mem_of_isClosed_of_forall_openNormalSubgroup {S : Set G} (c : IsClosed S) {g : G} (h : ∀ U : OpenNormalSubgroup G, ∃ s ∈ S, s⁻¹ * g ∈ U.toSubgroup) : g ∈ S := by
  by_contra n
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun u => g * u⁻¹) ⁻¹' Sᶜ) (c.isOpen_compl.preimage (continuous_const.mul continuous_inv)) (by simpa using n)
  obtain ⟨s, hs, hu⟩ := h U
  exact hU hu (by simpa using hs)
theorem zpowers_le_normalizer_of_conj_mem {H : Subgroup G} (Hc : IsClosed (H : Set G)) {h : G} (pr : ∀ V : OpenNormalSubgroup G, ∃ k, h ^ p ^ k ∈ V) (b1 : ∀ a ∈ H, h⁻¹ * a * h ∈ H) : Subgroup.zpowers h ≤ Subgroup.normalizer H := by
  have pp : p.Prime := Fact.out
  have b2 : ∀ n : ℕ, ∀ a ∈ H, (h ^ n)⁻¹ * a * h ^ n ∈ H := by
    intro n
    induction n with
    | zero => intro a ha; simpa using ha
    | succ n ih =>
      intro a ha
      have := b1 _ (ih a ha)
      convert this using 1
      rw [pow_succ]
      group
  have b3 : ∀ a ∈ H, h * a * h⁻¹ ∈ H := by
    intro a ha
    refine mem_of_isClosed_of_forall_openNormalSubgroup Hc fun U => ?_
    obtain ⟨k, hU⟩ := pr U
    obtain ⟨M, hM⟩ : ∃ M, p ^ k = M + 1 := ⟨p ^ k - 1, (Nat.succ_pred_eq_of_pos (pow_pos pp.pos k)).symm⟩
    refine ⟨(h ^ M)⁻¹ * a * h ^ M, b2 M a ha, ?_⟩
    have := U.toSubgroup.mul_mem (U.isNormal'.conj_mem _ hU ((h ^ M)⁻¹ * a⁻¹)) (U.toSubgroup.inv_mem hU)
    convert this using 1
    rw [hM, pow_succ]
    group
  exact (Subgroup.zpowers_le).2 (Subgroup.mem_normalizer_iff.2 fun a => ⟨b3 a, fun e => by simpa [mul_assoc] using b1 _ e⟩)
end
theorem map_pow_apply_of_intertwines₂ {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : End R M) (b : End R N) (h : ∀ v, f (a v) = b (f v)) : ∀ (n : ℕ) v, f ((a ^ n) v) = (b ^ n) (f v) := by
  intro n
  induction n with
  | zero => intro v; simp
  | succ n ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, h]
theorem map_aeval_apply_of_intertwines {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (a : End R M) (b : End R N) (h : ∀ v, f (a v) = b (f v)) (q : R[X]) (v : M) :
    f (aeval a q v) = aeval b q (f v) := by
  have hp := map_pow_apply_of_intertwines₂ f a b h
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp only [map_add, LinearMap.add_apply, hq, hr]
  | monomial n r => simp only [aeval_monomial, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply, map_smul, hp]
theorem sub_one_pow_apply_eq_zero_of_prime_pow_torsion {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (σ : End R M) (a : ℕ) : ∀ (m : ℕ) (v : M), (σ ^ p ^ a) v = v → p ^ m • v = 0 → ((σ - 1) ^ (p ^ a * m)) v = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : R[X], (X + -1) ^ p ^ a = X ^ p ^ a + (-1) ^ p ^ a + (p : R[X]) * r := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq pp (X : R[X]) (-1) a
    exact ⟨X * -1 * r, by rw [hr]; ring⟩
  have od : Odd (p ^ a) := (pp.odd_of_ne_two p2).pow
  have e : (σ - 1) ^ p ^ a = σ ^ p ^ a - 1 + (p : End R M) * aeval σ r := by
    have := congrArg (aeval σ) hr
    simpa [od.neg_one_pow, sub_eq_add_neg] using this
  have cm : Commute (aeval σ r) (σ ^ p ^ a) := by
    have : Commute (aeval σ r) (aeval σ (X ^ p ^ a : R[X])) := (Commute.all r _).map (aeval σ)
    simpa using this
  intro m
  induction m with
  | zero => intro v _ h; simpa using h
  | succ m ih =>
    intro v h1 h2
    have w : ((σ - 1) ^ p ^ a) v = p • aeval σ r v := by
      rw [e]
      simp [h1, Module.End.mul_apply]
    rw [Nat.mul_succ, pow_add, Module.End.mul_apply, w]
    refine ih _ ?_ ?_
    · rw [map_nsmul, ← Module.End.mul_apply, ← cm.eq, Module.End.mul_apply, h1]
    · rw [smul_smul, ← pow_succ, ← map_nsmul, h2, map_zero]
theorem ev_pow_eq_zero_of_ev_sub_one_pow_eq_zero {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] (σ : End R M) (ev : M →+ N) (v : M) (h : ∀ k, ev (((σ - 1) ^ k : End R M) v) = 0) (n : ℕ) : ev ((σ ^ n : End R M) v) = 0 := by
  have : ∀ n k, ev (((σ - 1) ^ k * σ ^ n : End R M) v) = 0 := by
    intro n
    induction n with
    | zero => intro k; simpa using h k
    | succ n ih =>
      intro k
      have e : (σ - 1) ^ k * σ ^ (n + 1) = (σ - 1) ^ (k + 1) * σ ^ n + (σ - 1) ^ k * σ ^ n := by
        rw [pow_succ' σ n, pow_succ (σ - 1) k]
        noncomm_ring
      rw [e, LinearMap.add_apply, map_add, ih, ih, add_zero]
  simpa using this n 0

theorem ker_eq_closure_of_finitely_many_conjugates {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G] (θ : G →ₜ* Multiplicative ℤ_[p]) {F : Subgroup G} (pz : IsClosedProP p F) (s : Finset G) (hs : F = (Subgroup.closure (s : Set G)).topologicalClosure)
    {h : G} (hF : h ∈ F) (hn : (θ h).toAdd ≠ 0) (h0 : ∀ x ∈ F, (θ h).toAdd ∣ (θ x).toAdd) :
    ∃ (n : ℕ) (y : Fin n → G), F ⊓ θ.toMonoidHom.ker = (Subgroup.closure (Set.range fun i : ℕ × Fin n => (h ^ i.1)⁻¹ * y i.2 * h ^ i.1)).topologicalClosure := by
  have pp : p.Prime := Fact.out
  have cτ : Continuous fun g : G => (θ g).toAdd := continuous_toAdd.comp θ.continuous_toFun
  have τm : ∀ a b : G, (θ (a * b)).toAdd = (θ a).toAdd + (θ b).toAdd := fun a b => by rw [map_mul]; rfl
  have τi : ∀ a : G, (θ a⁻¹).toAdd = -(θ a).toAdd := fun a => by rw [map_inv]; rfl
  have τz : ∀ (a : G) (n : ℤ), (θ (a ^ n)).toAdd = n * (θ a).toAdd := fun a n => by rw [map_zpow, toAdd_zpow, zsmul_eq_mul]
  have hk : ∀ g, g ∈ θ.toMonoidHom.ker ↔ (θ g).toAdd = 0 := fun g => MonoidHom.mem_ker.trans toAdd_eq_zero.symm
  have kc : IsClosed (θ.toMonoidHom.ker : Set G) := by
    convert (isClosed_singleton (x := (0 : ℤ_[p]))).preimage cτ using 1
    ext g
    exact hk g
  have fc : IsClosed ((F ⊓ θ.toMonoidHom.ker : Subgroup G) : Set G) := pz.1.inter kc
  have hc : ∀ t : ℤ_[p], ∃ c ∈ closure (Subgroup.zpowers h : Set G), (θ c).toAdd = t * (θ h).toAdd := fun t =>
    PadicInt.denseRange_intCast.induction_on (p := fun u : ℤ_[p] => u * (θ h).toAdd ∈ (fun g : G => (θ g).toAdd) '' closure (Subgroup.zpowers h : Set G)) t
      ((isClosed_closure.isCompact.image cτ).isClosed.preimage (continuous_id.mul continuous_const)) fun n => ⟨h ^ n, subset_closure ⟨n, rfl⟩, τz h n⟩
  have zF : closure (Subgroup.zpowers h : Set G) ⊆ F := closure_minimal (show Subgroup.zpowers h ≤ F from Subgroup.zpowers_le.2 hF) pz.1
  have sF : ∀ x ∈ s, x ∈ F := fun x hx => hs ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  obtain ⟨x, hx⟩ : ∃ x : Fin s.card → G, Set.range x = s := ⟨fun i => (s.equivFin.symm i).1, by
    ext g
    exact ⟨by rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2, fun m => ⟨s.equivFin ⟨g, m⟩, by simp⟩⟩⟩
  have xF : ∀ j, x j ∈ F := fun j => sF _ (by rw [← Finset.mem_coe, ← hx]; exact ⟨j, rfl⟩)
  choose t ht using fun j => h0 (x j) (xF j)
  choose c c1 c2 using fun j => hc (t j)
  obtain ⟨y, hy⟩ : ∃ y : Fin s.card → G, ∀ j, y j = x j * (c j)⁻¹ := ⟨_, fun _ => rfl⟩
  have yk : ∀ j, (θ (y j)).toAdd = 0 := fun j => by rw [hy, τm, τi, c2, ht]; ring
  have yF : ∀ j, y j ∈ F := fun j => hy j ▸ F.mul_mem (xF j) (F.inv_mem (zF (c1 j)))
  obtain ⟨H, hH⟩ : ∃ H, H = (Subgroup.closure (Set.range fun i : ℕ × Fin s.card => (h ^ i.1)⁻¹ * y i.2 * h ^ i.1)).topologicalClosure := ⟨_, rfl⟩
  have Hc : IsClosed (H : Set G) := hH ▸ Subgroup.isClosed_topologicalClosure _
  have Hg : ∀ n j, (h ^ n)⁻¹ * y j * h ^ n ∈ H := fun n j => hH ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(n, j), rfl⟩)
  have Hm : ∀ A : Subgroup G, IsClosed (A : Set G) → (∀ n j, (h ^ n)⁻¹ * y j * h ^ n ∈ A) → H ≤ A := fun A cA e => hH ▸ Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
    rintro _ ⟨i, rfl⟩
    exact e _ _)) cA
  have Hk : H ≤ F ⊓ θ.toMonoidHom.ker := Hm _ fc fun n j => ⟨F.mul_mem (F.mul_mem (F.inv_mem (F.pow_mem hF n)) (yF j)) (F.pow_mem hF n), (hk _).2 (by rw [τm, τm, τi, yk]; ring)⟩
  have b1 : ∀ a ∈ H, h⁻¹ * a * h ∈ H := fun a ha => by
    have ct : Continuous fun a : G => h⁻¹ * a * h⁻¹⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
    have := Hm (H.comap (MulAut.conj h⁻¹).toMonoidHom) (Hc.preimage ct) (fun n j => by
      have := Hg (n + 1) j
      rw [Subgroup.mem_comap]
      convert this using 1
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, pow_succ]
      group) ha
    simpa using this
  have hN := zpowers_le_normalizer_of_conj_mem Hc (pz.2 h hF) b1
  have J : ((H ⊔ Subgroup.zpowers h : Subgroup G) : Set G) = H * Subgroup.zpowers h := Subgroup.coe_mul_of_right_le_normalizer_left H _ hN
  have Jt : F ≤ (H ⊔ Subgroup.zpowers h).topologicalClosure := by
    rw [hs]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_topologicalClosure _)
    have hz : closure (Subgroup.zpowers h : Set G) ⊆ (H ⊔ Subgroup.zpowers h).topologicalClosure := closure_mono (show Subgroup.zpowers h ≤ H ⊔ Subgroup.zpowers h from le_sup_right)
    rw [← hx]
    rintro _ ⟨j, rfl⟩
    have : x j = y j * c j := by rw [hy]; group
    rw [this]
    exact mul_mem (Subgroup.le_topologicalClosure _ ((le_sup_left : H ≤ H ⊔ Subgroup.zpowers h) (by simpa using Hg 0 j))) (hz (c1 j))
  obtain ⟨u, v, e⟩ : ∃ (u : ℤ_[p]ˣ) (v : ℕ), (θ h).toAdd = u * (p : ℤ_[p]) ^ v := ⟨_, _, PadicInt.unitCoeff_spec hn⟩
  refine ⟨_, y, ?_⟩
  rw [← hH]
  refine le_antisymm (fun g hg => mem_of_isClosed_of_forall_openNormalSubgroup Hc fun U => ?_) Hk
  obtain ⟨k, hU⟩ := pz.2 h hF U
  have cj : Continuous fun j : G => j⁻¹ * g := continuous_inv.mul continuous_const
  have o : IsOpen {j : G | j⁻¹ * g ∈ U.toSubgroup ∧ ‖(θ (j⁻¹ * g)).toAdd‖ < (p : ℝ) ^ (-((v + k : ℕ) : ℤ) + 1)} :=
    (U.isOpen'.preimage cj).inter (isOpen_lt (cτ.comp cj).norm continuous_const)
  obtain ⟨j, ⟨j1, j2⟩, jJ⟩ := mem_closure_iff.1 (show g ∈ closure ((H ⊔ Subgroup.zpowers h : Subgroup G) : Set G) from (Jt hg.1 :)) _ o
    ⟨by simp, by simpa using zpow_pos (Nat.cast_pos.2 pp.pos) _⟩
  rw [J] at jJ
  obtain ⟨a, ha, z, hz, rfl⟩ := jJ
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  have dv : (p : ℤ_[p]) ^ (v + k) ∣ (θ ((a * h ^ n)⁻¹ * g)).toAdd := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    exact j2
  rw [τm, τi, τm, τz, (hk _).1 (Hk ha).2, (hk _).1 hg.2, zero_add, add_zero, dvd_neg, e, pow_add, mul_comm (u : ℤ_[p]), ← mul_assoc, mul_comm (n : ℤ_[p]), mul_assoc,
    mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 pp.ne_zero)), Units.dvd_mul_right, PadicInt.pow_p_dvd_int_iff] at dv
  obtain ⟨n', rfl⟩ := dv
  refine ⟨a, ha, ?_⟩
  have hn' : h ^ ((p : ℤ) ^ k * n') ∈ U.toSubgroup := by
    rw [zpow_mul, show ((p : ℤ) ^ k) = ((p ^ k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    exact Subgroup.zpow_mem _ hU _
  convert U.toSubgroup.mul_mem hn' j1 using 1
  group
end ProPGrothendieck.RestrictedRamification.E
