import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open Subgroup
section
variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [Group G] {p : ℕ} [hp : Fact p.Prime] {P : Set ℕ}

theorem map_mem_primeSetResidualKernel_iff [IsTopologicalGroup Γ] [CompactSpace Γ] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (h : Γ →* G) (hc : Continuous h) (hs : Function.Surjective h) (t : Γ) : h t ∈ primeSetResidualKernel P {1} ↔ t ∈ primeSetResidualKernel P h.ker := by
  refine ⟨fun m => mem_sInf.2 fun U ⟨a, b, c, d⟩ => ?_, fun m => ?_⟩
  swap
  · have j : (h.ker : Set Γ) ⊆ h ⁻¹' {1} := fun _ u => u
    exact klA h hc j m
  have := mem_sInf.1 m (U.map h) ⟨a.map h hs, res_open h hc hs b, fun q u v => c q u (v.trans (U.index_map_dvd hs)),
    Set.singleton_subset_iff.2 (one_mem _)⟩
  rwa [← mem_comap, comap_map_eq_self d] at this

omit hp in
theorem primeSetResidualKernel_singleton_of_mem (m : p ∈ P) (J : Set Γ) : primeSetResidualKernel {p} (primeSetResidualKernel P J : Set Γ) = primeSetResidualKernel {p} J :=
  congrArg sInf (Set.ext fun U => and_congr_right fun a => and_congr_right fun b => and_congr_right fun c =>
    ⟨fun d _ u => d (mem_sInf.2 fun _ v => v.2.2.2 u), fun d _ u => mem_sInf.1 u U ⟨a, b, fun q v w => (c q v w : q = p) ▸ m, d⟩⟩)

theorem primeSetResidualKernel_le_ker_of_card_eq_pow {n : ℕ} (e : Nat.card G = p ^ n) (t : Γ →* G) (o : IsOpen (t.ker : Set Γ)) : primeSetResidualKernel {p} {1} ≤ t.ker :=
  sInf_le ⟨inferInstance, o, fun q u v => (Nat.prime_dvd_prime_iff_eq u hp.1).1 (u.dvd_of_dvd_pow (n := n) (v.trans (by
    rw [index_ker, ← e]; exact card_subgroup_dvd_card _))), Set.singleton_subset_iff.2 (one_mem _)⟩

theorem primeSetResidualKernel_le_ker_padic (l : Γ →* Multiplicative ℤ_[p]) (c : Continuous l) : primeSetResidualKernel {p} {1} ≤ l.ker := fun x m => by
  refine (PadicInt.ext_of_toZModPow.1 fun n => ?_ : (l x).toAdd = 0)
  rw [map_zero]
  refine primeSetResidualKernel_le_ker_of_card_eq_pow (n := n) (G := Multiplicative (ZMod (p ^ n))) (Nat.card_zmod _)
    ((PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative.comp l) ?_ m
  convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ))
    (zpow_ne_zero _ (by exact_mod_cast hp.1.ne_zero))).preimage (continuous_toAdd.comp c) using 1
  ext y
  rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
  rfl

omit [TopologicalSpace Γ] in
theorem exists_comp_eq_of_ker_le {F : Type} [Group F] (q : Γ →* F) (s : Function.Surjective q) (t : Γ →* G) (k : q.ker ≤ t.ker) :
    ∃ u : F →* G, u.comp q = t := ⟨q.liftOfSurjective s ⟨t, k⟩, MonoidHom.liftOfRightInverse_comp _ _ _ _⟩
end

theorem exists_conj_action_on_quotient {K Ω G : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group G] (h : Ge L →* G)
    (hs : Function.Surjective h) (n : (h.ker.map (Ge L).subtype).Normal) (s : Ω ≃ₐ[L] Ω) :
    (∀ x : Ge L, ∃ y : Ge L, y.1 = s * x.1 * s⁻¹) ∧ ∃ c : G → G, ∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x) := by
  have := Ge_normal₃ L
  obtain ⟨c, e⟩ := exists_comp_eq_of_ker_le h hs (h.comp (MulAut.conjNormal (H := Ge L) s).toMonoidHom) fun x m =>
    (mem_map_iff_mem (K := h.ker) (x := MulAut.conjNormal (H := Ge L) s x) (Ge L).subtype_injective).1 (n.conj_mem _ ⟨x, m, rfl⟩ s)
  exact ⟨fun x => ⟨MulAut.conjNormal s x, rfl⟩, c, fun x y o => (congrArg h (Subtype.ext o)).trans (DFunLike.congr_fun e x).symm⟩

theorem surfaceProPQuotientExists_holds : SurfaceProPQuotientExists := by
  intro p hp P K Ω Q _ _ _ _ _ L C _ _ _ _ g a b h _ m hC sf hc hs hk hn
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have := Ge_normal₃ L
  have := hs.compactSpace hc
  obtain ⟨F, _, _, _, _, q, q1, q2, q3⟩ := mvQ (N := primeSetResidualKernel {p} ({1} : Set Q)) ⟨fun x u g => mem_sInf.2 fun U v => v.1.1 _ (mem_sInf.1 u U v) g⟩
    (by rw [primeSetResidualKernel, coe_sInf]; exact isClosed_biInter fun U u => U.isClosed_of_isOpen u.2.1)
  have qq := q1.isClosedMap.isQuotientMap q1 q2
  have k : (q.comp h).ker = primeSetResidualKernel {p} h.ker := SetLike.ext fun t => (SetLike.ext_iff.1 q3 (h t)).trans (map_mem_primeSetResidualKernel_iff h hc hs t)
  have n : ((q.comp h).ker.map (Ge L).subtype).Normal := ⟨by
    rw [k]
    rintro _ ⟨x, u, rfl⟩ s
    exact ⟨_, klA (MulAut.conjNormal (H := Ge L) s).toMonoidHom (.subtype_mk (by fun_prop : Continuous fun t : Ge L => s * t * s⁻¹) _) (fun x v =>
      (mem_map_iff_mem (K := h.ker) (x := MulAut.conjNormal (H := Ge L) s x) (Ge L).subtype_injective).1 (hn.conj_mem _ ⟨x, v, rfl⟩ s)) u, rfl⟩⟩
  refine ⟨F, _, _, ‹_›, ‹_›, q, C, hC, ⟨sf.1, ?_, fun G _ _ pg α β r => ?_⟩, ⟨q1.comp hc, q2.comp hs, ?_, n⟩, fun s u => ?_, fun M i c s e hM => ?_⟩
  · have := congrArg q sf.2.1
    rw [map_one] at this
    rw [← this]
    simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
  · obtain ⟨e, he⟩ := IsPGroup.iff_card.1 pg
    obtain ⟨t, ⟨t1, t2, t3⟩, un⟩ := sf.2.2 G (fun r u v => (Nat.prime_dvd_prime_iff_eq u hp.1).1 (u.dvd_of_dvd_pow (he ▸ v)) ▸ m) α β r
    obtain ⟨w, rfl⟩ := exists_comp_eq_of_ker_le q q2 t (q3 ▸ primeSetResidualKernel_le_ker_of_card_eq_pow he t (t1.isOpen_fiber 1))
    exact ⟨w, ⟨fun S => qq.isOpen_preimage.1 (t1 S), t2, t3⟩, fun v ⟨v1, v2, v3⟩ =>
      (MonoidHom.cancel_right q2).1 (un (v.comp q) ⟨v1.comp_continuous q1, v2, v3⟩)⟩
  · rw [k, klP, ← primeSetResidualKernel_singleton_of_mem m, ← klE]
    exact fun t => klA (MonoidHom.id _) continuous_id hk
  · obtain ⟨y, c0, e0⟩ := exists_conj_action_on_quotient h hs hn s
    obtain ⟨-, c1, e1⟩ := exists_conj_action_on_quotient (q.comp h) (q2.comp hs) n s
    have z : ∀ (c : Q → Q) (d : F → F), (∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → h y = c (h x)) →
        (∀ x y : Ge L, y.1 = s * x.1 * s⁻¹ → q.comp h y = d (q.comp h x)) → ∀ l r : F →* Multiplicative ℤ_[p],
        om p (d ∘ q ∘ a) (d ∘ q ∘ b) l r = om p (c ∘ a) (c ∘ b) (l.comp q) (r.comp q) := fun c d u v l r => by
      have : ∀ x, d (q x) = q (c x) := fun x => by
        obtain ⟨x, rfl⟩ := hs x
        obtain ⟨w, o⟩ := y x
        rw [← u x w o]
        exact (v x w o).symm
      simp only [om, Function.comp_apply, this, MonoidHom.comp_apply]
    refine ⟨fun H d v l r cl cr => (z c0 d e0 v l r).trans (H c0 e0 _ _ (cl.comp q1) (cr.comp q1)), fun H c v l r cl cr => ?_⟩
    obtain ⟨l, rfl⟩ := exists_comp_eq_of_ker_le q q2 l (q3 ▸ primeSetResidualKernel_le_ker_padic l cl)
    obtain ⟨r, rfl⟩ := exists_comp_eq_of_ker_le q q2 r (q3 ▸ primeSetResidualKernel_le_ker_padic r cr)
    exact (z c c1 v e1 l r).symm.trans (H c1 e1 l r (qq.continuous_iff.2 cl) (qq.continuous_iff.2 cr))
  · have := hM.2.2.2.1
    have := compactSpace_Ge M
    rw [klP, ← primeSetResidualKernel_singleton_of_mem m, ← klE, ← e]
    exact SetLike.ext fun t => (SetLike.ext_iff.1 q3 (i t)).trans (map_mem_primeSetResidualKernel_iff i c s t)
end ProPGrothendieck.ProSigmaSurfaceGroups
