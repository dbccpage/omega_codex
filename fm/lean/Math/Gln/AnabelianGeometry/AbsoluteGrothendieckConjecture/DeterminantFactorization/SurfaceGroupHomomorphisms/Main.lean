import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.NonProcyclicQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupHomomorphisms.SplitLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.TransferModP
namespace AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights
variable {p : ℕ} [Fact p.Prime]

theorem exists_centralZModHom_of_isPGroup (P : Type) [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    ∃ (Z : centralZModHom p P) (K : Subgroup P), K.Normal ∧ Nat.card K = p ∧ ∀ x, x ∈ K ↔ ∃ a, Z.z a = x := by
  have := hP.center_nontrivial
  obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup (Subgroup.center P)).nontrivial_iff_card.1 this
  obtain ⟨c, hc⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center P) p (hn ▸ dvd_pow_self p hn0.ne')
  have hc' : orderOf (c : P) = p := by rw [Subgroup.orderOf_coe, hc]
  have hle : Subgroup.zpowers (c : P) ≤ Subgroup.center P := Subgroup.zpowers_le.2 c.2
  refine ⟨⟨fun a => (c : P) ^ a.val, fun a b => ?_, fun a x =>
    (Subgroup.mem_center_iff.1 ((Subgroup.center P).pow_mem c.2 _) x).symm⟩, Subgroup.zpowers (c : P),
    ⟨fun x hx g => ?_⟩, by rw [Nat.card_zpowers, hc'], fun x => ⟨?_, ?_⟩⟩
  · rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ (hc' ▸ pow_orderOf_eq_one (c : P))).symm
  · rwa [Subgroup.mem_center_iff.1 (hle hx) g, mul_inv_cancel_right]
  · intro hx
    obtain ⟨k, rfl⟩ := (mem_powers_iff_mem_zpowers.2 hx : x ∈ Submonoid.powers (c : P))
    refine ⟨(k : ZMod p), ?_⟩
    show (c : P) ^ (k : ZMod p).val = (c : P) ^ k
    rw [ZMod.val_natCast]
    conv_lhs => rw [← hc']
    exact pow_mod_orderOf _ _
  · rintro ⟨a, rfl⟩
    exact Subgroup.npow_mem_zpowers _ _

theorem exists_open_isLocallyConstantHomOn_values {D : Type} [Group D] [TopologicalSpace D] (hS : ∀ U : Subgroup D, IsOpen (U : Set D) → Surf p U)
    {U0 : Subgroup D} (hU0 : IsOpen (U0 : Set D)) {y y' : D} (hy : y ∈ U0) (hy' : y' ∈ U0) {M M' : D → ℤ_[p]}
    (hM : IsHom p U0 M) (hM' : IsHom p U0 M') (hd : PadicInt.toZMod (M y * M' y' - M y' * M' y) ≠ 0) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P], Nat.card P = p ^ n → ∀ α β : P,
      ∃ (U : Subgroup D) (θ : D → P), IsOpen (U : Set D) ∧ U ≤ U0 ∧ y ∈ U ∧ y' ∈ U ∧ isLocallyConstantHomOn₂ U θ ∧ θ y = α ∧ θ y' = β
  | 0, P, _, _, hP, α, β => by
    have := (Nat.card_eq_one_iff_unique.1 hP).1
    exact ⟨U0, fun _ => 1, hU0, le_rfl, hy, hy', ⟨IsLocallyConstant.const _, fun _ _ _ _ => (mul_one _).symm⟩,
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | n + 1, P, _, _, hP, α, β => by
    have hp := (Fact.out : p.Prime)
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.1 (hP ▸ Nat.one_lt_pow (by omega) hp.one_lt)
    obtain ⟨Z, K, hK, hKc, hKz⟩ := exists_centralZModHom_of_isPGroup P (IsPGroup.of_card hP)
    have hQ : Nat.card (P ⧸ K) = p ^ n := by
      have := Subgroup.card_eq_card_quotient_mul_card_subgroup K
      rw [hP, hKc, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
    obtain ⟨U, θ, hU, hle, h1, h2, hθ, e1, e2⟩ := exists_open_isLocallyConstantHomOn_values hS hU0 hy hy' hM hM' hd n (P ⧸ K) hQ α β
    obtain ⟨U', θ', hU', hle', k1, k2, hθ', e⟩ := exists_open_isLocallyConstantHomOn_lift hU (hS U hU) h1 h2 (IsPGroup.of_card hP)
      (IsPGroup.of_card hQ) Z (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (fun x => (QuotientGroup.eq_one_iff x).trans (hKz x)) θ hθ
    obtain ⟨a, ha⟩ := (hKz _).1 (QuotientGroup.eq.1 ((e y k1).trans e1))
    obtain ⟨b, hb⟩ := (hKz _).1 (QuotientGroup.eq.1 ((e y' k2).trans e2))
    have sub : U' ≤ U0 := hle'.trans hle
    have lc : ∀ {L : D → ℤ_[p]}, IsHom p U0 L → IsLocallyConstant fun u : U' => PadicInt.toZMod (L u) :=
      fun hL => (AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.isLocallyConstant_toZMod₂ p).comp_continuous (hL.1.comp_continuous continuous_subtype_val fun u => sub u.2)
    simp only [map_sub, map_mul] at hd
    let d := PadicInt.toZMod (M y) * PadicInt.toZMod (M' y') - PadicInt.toZMod (M y') * PadicInt.toZMod (M' y)
    let k := (a * PadicInt.toZMod (M' y') - b * PadicInt.toZMod (M' y)) / d
    let k' := (b * PadicInt.toZMod (M y) - a * PadicInt.toZMod (M y')) / d
    refine ⟨U', fun u => θ' u * Z.z (k * PadicInt.toZMod (M u) + k' * PadicInt.toZMod (M' u)), hU', sub, k1, k2,
      ⟨hθ'.1.mul (IsLocallyConstant.comp₂ (lc hM) (lc hM') fun s t => Z.z (k * s + k' * t)), fun u hu v hv => ?_⟩,
      ?_, ?_⟩
    · beta_reduce
      rw [hθ'.2 u hu v hv, hM.2 u (sub hu) v (sub hv), hM'.2 u (sub hu) v (sub hv), ← mul_assoc, centralZModHom_mul_right_comm Z _ (θ' v),
        centralZModHom_mul_mul_eq_add, map_add, map_add]
      congr 2
      ring
    · have : k * PadicInt.toZMod (M y) + k' * PadicInt.toZMod (M' y) = a := by
        simp only [k, k']
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
        ring
      simp only [this, ha, mul_inv_cancel_left]
    · have : k * PadicInt.toZMod (M y') + k' * PadicInt.toZMod (M' y') = b := by
        simp only [k, k']
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
        ring
      simp only [this, hb, mul_inv_cancel_left]

theorem freeRankTwoQuotient_holds₂ : SurfaceGroupFreeRankTwoCase p := by
  intro F _ _ _ _ _ _ hSG N hN hnc
  obtain ⟨D, _, _, _, _, _, _, G, A, B, i, r, hP, hS, hi, hr, hri⟩ := ProPSurfaceGroups.exists_retract_closed_surfaceGroup p F hSG
  have hN'c : IsClosed ((N.map i : Subgroup D) : Set D) := by
    rw [Subgroup.coe_map]
    exact (hN.isCompact.image hi).isClosed
  have hN'nc : ¬ ∃ c : D, N.map i ≤ Cyc c := by
    rintro ⟨c, hc⟩
    refine hnc ⟨r c, fun n hn => ?_⟩
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem r hr (hc (Subgroup.mem_map_of_mem i hn))
    rwa [hri] at this
  obtain ⟨U0, M, M', _, _, hUo, hNU, hM, hM', ⟨x, hx, rfl⟩, ⟨w, hw, rfl⟩, hdet⟩ := ProPSurfaceGroups.exists_independent_homs_of_subgroup_not_procyclic p hP hS _ hN'c hN'nc
  have mx : x ∈ (Subgroup.closure {x, w}).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have mw : w ∈ (Subgroup.closure {x, w}).topologicalClosure :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
  have mini : ∀ S : Subgroup F, IsClosed (S : Set F) → x ∈ S → w ∈ S →
      (Subgroup.closure {x, w}).topologicalClosure ≤ S := fun S hS h1 h2 =>
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.pair_subset h1 h2)) hS
  have hcl : IsClosed ((Subgroup.closure {x, w}).topologicalClosure : Set F) := Subgroup.isClosed_topologicalClosure _
  refine ⟨_, ![⟨x, mx⟩, ⟨w, mw⟩], mini N hN hx hw, hcl, fun P _ _ hPp α => ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hPp
  obtain ⟨U, θ, hU, -, h1, h2, hθ, e1, e2⟩ := exists_open_isLocallyConstantHomOn_values (AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p D hP ⟨G, A, B, hS⟩) hUo
    (hNU ⟨x, hx, rfl⟩) (hNU ⟨w, hw, rfl⟩) hM hM' hdet n P hn (α 0) (α 1)
  have hle := mini (U.comap i) ((U.isClosed_of_isOpen hU).preimage hi) h1 h2
  have uniq : ∀ t t' : (Subgroup.closure {x, w}).topologicalClosure →* P, IsLocallyConstant t →
      IsLocallyConstant t' → t ⟨x, mx⟩ = t' ⟨x, mx⟩ → t ⟨w, mw⟩ = t' ⟨w, mw⟩ → t = t' := fun t t' a b c d => by
    have hE : IsClosed {u | t u = t' u} := by
      simpa using ((a.comp₂ b fun u v => u = v).isClopen_fiber True).isClosed
    have := mini ((t.eqLocus t').map (Subgroup.subtype _)) (hcl.isClosedEmbedding_subtypeVal.isClosedMap _ hE)
      ⟨_, c, rfl⟩ ⟨_, d, rfl⟩
    ext u
    obtain ⟨v, hv, e⟩ := this u.2
    rw [← show v = u from Subtype.ext e]
    exact hv
  refine ⟨MonoidHom.mk' (fun u => θ (i u)) fun u v => by
    rw [Subgroup.coe_mul, map_mul]; exact hθ.2 _ (hle u.2) _ (hle v.2), ⟨?_, fun j => ?_⟩, fun t ht => ?_⟩
  · exact hθ.1.comp_continuous ((hi.comp continuous_subtype_val).subtype_mk fun u => hle u.2)
  · fin_cases j
    · exact e1
    · exact e2
  · exact uniq _ _ ht.1 (hθ.1.comp_continuous ((hi.comp continuous_subtype_val).subtype_mk fun u => hle u.2))
      ((ht.2 0).trans e1.symm) ((ht.2 1).trans e2.symm)
end AbsoluteGrothendieck.DeterminantFactorization.SurfaceGroupHomomorphisms
