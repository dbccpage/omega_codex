import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.C AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers.T.B
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_tame_map_holds : ProPGrothendieck.CurveTowers.X.TM := by
  rintro p hp Y T v D x - na vc xL dx ζ a₀ b₀ W z sf auxiliaryFullCondition - - N n ⟨⟨B₀, hN⟩, hL, nm⟩ ⟨nu, xN, kd⟩ pn - ⟨E, en, ti⟩ k c hc
  classical
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have rk : ∀ σ : T.KK ≃ₐ[N] T.KK, (∀ a ∈ fx (Qb p) T.af ⊤, σ a = a) → σ ∈ i.range := fun σ h => by
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv h
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a).symm⟩
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm ?_ fun σ h => rk σ fun a m => ?_]
    · infer_instance
    · rintro _ ⟨q, rfl⟩
      exact AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
    rw [← hL] at m
    induction m using adjoin_induction with
    | mem a m => exact σ.commutes ⟨a, m⟩
    | algebraMap c => rw [← hb, show b σ = 1 from h]; rfl
    | add _ _ _ _ s t => rw [map_add, s, t]
    | inv _ _ s => rw [map_inv₀, s]
    | mul _ _ _ _ s t => rw [map_mul, s, t]
  have n0 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have lf : ∀ g : Qb p ≃ₐ[maxUnramified p] Qb p, ∃ τ : T.KK ≃ₐ[N] T.KK, ∀ c, τ (algebraMap _ T.KK c) = algebraMap _ T.KK (g c) := by
    have m1 := V.abv_eq_prime_zpow_of_mem_adjoin na vc nu fun τ a m => (kd τ).2 a (hL.le m)
    generalize hM : adjoin N (algebraMap _ T.KK '' {c : Qb p | PadicElementCondition c}) = M at m1
    have : IsGalois M.toSubfield T.KK := inferInstanceAs (IsGalois M T.KK)
    have m0 : ∀ c : maxUnramified p, algebraMap (Qb p) T.KK c ∈ M.toSubfield := fun c => (adjoin_le_iff (T := (M.toSubfield.comap (algebraMap (Qb p) T.KK)).toIntermediateField fun c => M.algebraMap_mem ⟨_, n0 c⟩)).2
      (by rintro c ⟨n, -, b, o⟩; exact hM.le (subset_adjoin _ _ ⟨c, Te_of_pow_eq_one b o, rfl⟩)) c.2
    exact fun g => (V.exists_algEquiv_extending_constants_aut vc (c4_k0 Y.odd) m0 m1 g).elim fun τ o => ⟨.ofRingEquiv (f := τ.toRingEquiv) fun a => τ.commutes ⟨a, M.algebraMap_mem a⟩, o⟩
  have ba := c4_k0 Y.odd
  have q1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have m0 : 0 < (p - 1) * n := Nat.mul_pos q1 (Nat.pos_of_ne_zero fun o => pn (o ▸ dvd_zero p))
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) m0
  obtain ⟨χ, h1, -, g, -, h2⟩ := r2_char ba (Z := ⊤) ⟨inferInstance, fun U => ⟨0, by simp⟩⟩ (_root_.natCast_mem _ p) (n := 1) (d := (p - 1) * n) (by simpa using ba.2.2.2.2.1) (by simp)
    (hp.out.dvd_mul.not.2 (not_or.2 ⟨Nat.not_dvd_of_pos_of_lt q1 (Nat.sub_one_lt hp.out.ne_zero), pn⟩)) hδ
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have gz : (g ^ (p - 1)) (ζ 1) = ζ 1 := by
    have := z1.autToPow_spec (maxUnramified p) (g ^ (p - 1))
    rwa [map_pow, ZMod.units_pow_card_sub_one_eq_one, Units.val_one, ZMod.val_one, pow_one, eq_comm] at this
  replace h2 := h2.pow m0 rfl
  rw [← map_pow] at h2
  generalize g ^ (p - 1) = g at gz h2
  obtain ⟨τ, e₀⟩ := lf g
  have bt : b τ = MeasureValuedCocycles.rs _ g := AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb τ c).trans (e₀ c))
  have sm : ∀ (j : ℕ) y, τ (ζ 1 ^ j • y) = ζ 1 ^ j • τ y := fun j y => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hb, bt, map_pow, show MeasureValuedCocycles.rs _ g (ζ 1) = ζ 1 from gz]
  have ij : Function.Injective i := fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])
  have smp : ∀ (m j : ℕ) y, (τ ^ m) (ζ 1 ^ j • y) = ζ 1 ^ j • (τ ^ m) y := fun m j y => by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, sm]
  have nz : NeZero p := ⟨hp.out.ne_zero⟩
  have fτ : ∀ c : Qb p, PadicElementCondition c ∨ c ^ p = 1 → τ (algebraMap _ _ c) = algebraMap _ _ c := fun c o => (e₀ c).trans (congrArg _ (o.elim (fun o => g.commutes ⟨c, ba.2.2.1 c o⟩) fun o => by
    obtain ⟨j, -, rfl⟩ := z1.eq_pow_of_pow_eq_one o
    rw [map_pow, gz]))
  have zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q q', i q' = τ ^ E * i q * (τ ^ E)⁻¹ → φ q' = φ q := fun φ o q q' eq => by
    have pi : ∀ a b : Multiplicative (ZMod p), ζ 1 ^ a.toAdd.val = ζ 1 ^ b.toAdd.val → a = b := fun a b e => Multiplicative.toAdd.injective (ZMod.val_injective p (z1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e))
    obtain ⟨y, y0, hy⟩ := exists_ne_zero_resolvent_act_eq_smul T ⊤ (((AddChar.zmodChar p z1.pow_eq_one).toMonoidHom.comp φ).comp (Subgroup.subtype _)) (Subgroup.isOpen_mono (H₁ := φ.ker.comap (Subgroup.subtype _))
      (fun d m => (congrArg (AddChar.zmodChar p z1.pow_eq_one).toMonoidHom m).trans (map_one _)) (IsOpen.preimage continuous_subtype_val o))
    replace hy : ∀ d, T.af d y = ζ 1 ^ (φ d).toAdd.val • y := fun d => hy ⟨d, trivial⟩
    have yL : y ^ p ∈ fx (Qb p) T.af ⊤ := (tower_mem_fixedField_top_iff T _).2 fun d => by rw [map_pow, hy, smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]
    have wL := ti τ fτ y yL
    have s0 : (τ ^ E) y ≠ 0 := (map_ne_zero _).2 y0
    have k1 : T.af q' ((τ ^ E) y) = ζ 1 ^ (φ q).toAdd.val • (τ ^ E) y := by
      have c1 : (τ ^ E)⁻¹ ((τ ^ E) y) = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
      rw [← hi q', eq, AlgEquiv.mul_apply, AlgEquiv.mul_apply, c1, hi, hy, smp]
    have k2 : T.af q' ((τ ^ E) y) = ζ 1 ^ (φ q').toAdd.val • (τ ^ E) y := by
      conv_lhs => rw [← div_mul_cancel₀ ((τ ^ E) y) y0]
      rw [map_mul, (tower_mem_fixedField_top_iff T _).1 wL q', hy, mul_smul_comm, div_mul_cancel₀ _ y0]
    have k3 := k1.symm.trans k2
    rw [Algebra.smul_def, Algebra.smul_def] at k3
    exact (pi _ _ ((algebraMap _ T.KK).injective (mul_right_cancel₀ s0 k3))).symm
  obtain ⟨γ, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => (τ ^ E) ^ p ^ k) atTop)
  have cH := (InfiniteGalois.fixingSubgroup_isClosed (maxUnramified p)).preimage bc
  let f := MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK
  let C := (maxUnramified p).fixingSubgroup.comap b ⊓ Subgroup.centralizer (i.range : Set _)
  have m : γ ∈ C := ⟨cH.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem (pow_mem (show τ ∈ (maxUnramified p).fixingSubgroup.comap b from fun c => bt ▸ g.commutes c) _) _),
    V.mem_centralizer_range_of_mapClusterPt_pow Y i (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t) ij this zc d⟩
  have zb : ∀ δ ∈ C, ∀ B' : Set T.KK, (∀ a ∈ B', δ a = a) → f δ ∈ InertialCentralizer T N B' := fun δ m B' h => by
    refine ⟨?_, (_root_.mem_fixingSubgroup_iff _).2 ?_⟩
    · rintro _ ⟨q, rfl⟩
      refine RingEquiv.ext fun a => ?_
      show T.af q (δ a) = δ (T.af q a)
      rw [← hi, ← hi]
      exact DFunLike.congr_fun (m.2 _ ⟨q, rfl⟩) a
    · rintro a ((o | o) | ⟨c, o, rfl⟩)
      · exact δ.commutes ⟨a, o⟩
      · exact h a o
      · exact (hb δ c).symm.trans (congrArg _ (m.1 ⟨c, ba.2.2.1 c o⟩))
  obtain ⟨ε, e1, e2⟩ := c4_lim p (C := C) (cH.inter (Set.isClosed_centralizer _)) m
  replace e2 := fun V u j => by simpa only [one_mul, inv_one, mul_one] using e2 1 V u j
  have pr : ∀ (σ σ' : T.KK ≃ₐ[N] T.KK) (j : ℕ) (ω : Qb p), j.Coprime n → σ ∈ (maxUnramified p).fixingSubgroup.comap b → IsPrimitiveRoot ω n → b σ δ = ω * δ → (σ'⁻¹ * σ ^ j) (algebraMap _ _ δ) = algebraMap _ _ δ → IsPrimitiveRoot (ω ^ j) n ∧ b σ' δ = ω ^ j * δ := fun σ σ' j ω cj s r u w => by
    refine ⟨r.pow_of_coprime _ cj, ((algebraMap _ T.KK).injective ((hb _ _).trans ((σ'.symm_apply_eq.1 w).symm.trans (hb _ _).symm))).trans ?_⟩
    rw [map_pow]
    generalize j = j
    induction j with
    | zero => simp
    | succ l ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, show b σ ω = ω from s ⟨ω, ba.2.2.1 ω (Te_of_pow_eq_one pn r.pow_eq_one)⟩, u, pow_succ, mul_assoc]
  have nb : {σ : T.KK ≃ₐ[N] T.KK | σ (algebraMap _ _ δ) = algebraMap _ _ δ} ∈ 𝓝 1 := (mem_nhds_one_galois_iff_exists_finset _).2 ⟨{_}, fun _ h => h _ (Finset.mem_singleton_self _)⟩
  obtain ⟨j, w⟩ := (MapClusterPt.frequently d (p := fun g => γ⁻¹ * g ∈ {σ : T.KK ≃ₐ[N] T.KK | σ (algebraMap _ _ δ) = algebraMap _ _ δ}) ((continuous_const_mul γ⁻¹).continuousAt.preimage_mem_nhds (by simpa using nb))).exists
  rw [← pow_mul] at w
  obtain ⟨r1, r2⟩ := pr τ γ _ _ (Nat.Coprime.mul_left en ((hp.out.coprime_iff_not_dvd.2 pn).pow_left j)) (fun c => bt ▸ g.commutes c) (IsPrimitiveRoot.coe_units_iff.2 h2) (bt ▸ h1 g) w
  obtain ⟨j', -, w⟩ := e2 _ nb 0
  obtain ⟨r1, r2⟩ := pr γ ε _ _ ((hp.out.coprime_iff_not_dvd.2 pn).pow_left j') m.1 r1 r2 w
  have c1 : ‖c ^ p ^ k‖ = ‖δ‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) m0.ne').1 (by
    rw [← norm_pow δ, hδ, norm_pow, ← pow_mul, show p ^ k * ((p - 1) * n) = n * (p ^ k * (p - 1)) by ring, pow_mul, hc, V.norm_primitiveRoot_sub_one_pow_eq_norm_prime (z _).1])
  have δ0 : δ ≠ 0 := ne_zero_pow m0.ne' (hδ ▸ Nat.cast_ne_zero.2 hp.out.ne_zero)
  refine ⟨f (ε ^ p ^ k), map_pow f _ _ ▸ pow_mem (Subgroup.mem_sInf.2 ?_) _, _, _, (hb _ c).symm, r1, ?_⟩
  · rintro G ⟨-, nH, ⟨j, hj⟩, B', hB⟩
    obtain ⟨l, kj, hk⟩ := e2 {σ | ∀ a ∈ B', σ a = a} ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨B', fun _ h => h⟩) j
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le kj
    have m3 := hB (zb _ (mul_mem (inv_mem e1) (pow_mem m (p ^ (j + l)))) _ fun a o => o.elim False.elim (hk a))
    have m4 : f γ ^ p ^ j ∈ G := hj ▸ Subgroup.pow_index_mem (G.subgroupOf (InertialCentralizer T N ∅)) ⟨_, zb _ m _ fun _ => False.elim⟩
    rwa [map_mul, map_pow, pow_add, pow_mul, G.mul_mem_cancel_right (pow_mem m4 _), map_inv, inv_mem_iff] at m3
  have := V.norm_iterate_div_sub_inv_zpow_lt_one ba.2.2.1 ((maxUnramified p).fixingSubgroupEquiv ⟨_, e1.1⟩) (x := -1) (ne_zero_pow (pow_ne_zero _ hp.out.ne_zero) (norm_ne_zero_iff.1 (c1 ▸ norm_ne_zero_iff.2 δ0)))
    (r2_n1 (right_ne_zero_of_mul m0.ne') r1.pow_eq_one) r2 (by rw [norm_mul, c1, zpow_neg_one, norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 δ0)])
  rwa [zpow_neg_one, inv_inv, ← map_pow, show ∀ u, (maxUnramified p).fixingSubgroupEquiv u c = u.1 c from fun _ => rfl, Subgroup.coe_pow, ← map_pow] at this
end ProPGrothendieck.CurveTowers.X
