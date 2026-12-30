import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerCovering.KummerCharacters

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Multiplicative IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {k F Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [IsAlgClosed F]
variable [Group Q] [TopologicalSpace Q] [Pf Q] {S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q} {u : F} {x : k} {h : Ge k⟮u⟯ →* Q}
omit [IsAlgClosed k] in
theorem additive_eq_zero_on_maxProPUnramifiedKernel {M : IntermediateField k F} [Algebra.IsAlgebraic M F] {l : Ge M → ℚ_[p]} (c : Continuous l) (a : ∀ s t, l (s * t) = l s + l t) (j : ∀ s ∈ klJ M ∅, l s = 0) :
    ∀ s ∈ MaxProPUnramifiedKernel M ∅ p, l s = 0 := fun s m => norm_le_zero_iff.1 (le_of_forall_gt fun ε e => by
  let φ : Ge M →* Multiplicative ℚ_[p] := .mk' (fun s => ofAdd (l s)) fun s t => congrArg ofAdd (a s t)
  let B := IsUltrametricDist.ball_openAddSubgroup ℚ_[p] e
  have b : ∀ s, s ∈ B.toAddSubgroup.toSubgroup.comap φ ↔ ‖l s‖ < ε := fun s => mem_ball_zero_iff
  refine (b s).1 (maxProPUnramifiedKernel_le _ (B.isOpen.preimage c) (fun g => ?_) (fun s m => (b s).2 (by rwa [j s m, norm_zero])) m)
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const (l g)).norm
  rw [zero_mul, norm_zero] at this
  refine (this.eventually_lt_const e).exists.imp fun n o => (b _).2 ?_
  rwa [show l (g ^ p ^ n) = (p ^ n : ℕ) • l g from congrArg toAdd (map_pow φ g _), nsmul_eq_mul, Nat.cast_pow])
omit [CharZero k] [IsAlgClosed F] in
theorem exists_geometric_conj₂ {M : IntermediateField k F} (a : RingAut F) (m : ∀ z, a z ∈ M → z ∈ M) (s : Ge M) : ∃ v : Ge M, ∀ z, v.1 (a z) = a (s.1 z) := by
  obtain ⟨v, e⟩ := AbsoluteGenusZero.N.ge_fix (C := M) (a.symm.trans (s.1.toRingEquiv.trans a)) (a.surjective.forall.2 fun z o => by
    show a (s.1 (a.symm (a z))) = _
    rw [a.symm_apply_apply, ge_fixes_of_mem s (m z o)])
  exact ⟨v, fun z => (e _).symm.trans (congrArg (fun w => a (s.1 w)) (a.symm_apply_apply z))⟩
theorem kgH.om (H : kgH S x h) {y : F} (N : Subgroup Q) (hy : ∀ s, s.1 y = y ↔ h s ∈ N) : Cv k⟮u, y⟯ ∅ ∧
    ∃ ω : AbsoluteGenusZero.N.PadicH1OfSubfield p k⟮u, y⟯ ≃ₗ[ℚ_[p]] AbsoluteGenusZero.H1 p {z : N | ∃ i s q, z.1 = q * S.c i s * q⁻¹}, ∀ (a : RingAut F) (f : Q → Q), (∀ z, a z ∈ k⟮u, y⟯ → z ∈ k⟮u, y⟯) → AbsoluteGenusZero.N.CarriesFunctionTo a (f ∘ h) h →
      ∀ l l', AbsoluteGenusZero.N.CarriesFunctionTo a l.1 l'.1 ↔ ∀ y z : N, z.1 = f y → (ω l').1 z = (ω l).1 y := by
  have cv : Cv k⟮u, y⟯ ∅ := by
    have := AbsoluteGenusZero.N.cv_sup_adjoin_finset H.cv {y}
    rwa [Finset.coe_singleton, ← adjoin_union, Set.singleton_union] at this
  refine ⟨cv, ?_⟩
  have := H.cv.2.2.2.1
  have := cv.2.2.2.1
  have := compactSpace_Ge k⟮u⟯
  have := compactSpace_Ge k⟮u, y⟯
  have := isGalois_of_isAlgClosed_of_charZero k⟮u⟯
  have le : k⟮u⟯ ≤ k⟮u, y⟯ := adjoin_simple_le_iff.2 (subset_adjoin _ _ (.inl rfl))
  obtain ⟨ρ, c, i, e, j, r⟩ := klR (L := k⟮u⟯) (C := cuspPlaces x u) (M := k⟮u, y⟯) (fun _ => .rfl) (inclusion le) fun _ => rfl
  replace r : ∀ s, s ∈ ρ.range ↔ s.1 y = y := fun s => ⟨fun ⟨t, o⟩ => by rw [← o, e, ge_fixes_of_mem t (subset_adjoin _ _ (.inr rfl))], fun o => r s (AbsoluteGenusZero.ringAut_eq_of_mem_adjoin s.1.toRingEquiv 1 _ (by
    rintro _ (rfl | rfl)
    exacts [ge_fixes_of_mem s (mem_adjoin_simple_self k _), o]) (geometric_apply_algebraMap s))⟩
  let g : Ge k⟮u, y⟯ →* N := (h.comp ρ).codRestrict N fun t => (hy _).1 ((r _).1 ⟨t, rfl⟩)
  have ge : ∀ t, (g t).1 = h (ρ t) := fun _ => rfl
  have gc : Continuous g := (H.hc.comp c).subtype_mk _
  have gs : Function.Surjective g := fun ⟨q, m⟩ => by
    obtain ⟨s, rfl⟩ := H.hs q
    obtain ⟨t, rfl⟩ := (r s).2 ((hy s).2 m)
    exact ⟨t, rfl⟩
  have gk : ∀ t, g t = 1 → t ∈ MaxProPUnramifiedKernel k⟮u, y⟯ ∅ p := fun t o => by
    have hk := H.hk
    rw [klP] at hk ⊢
    refine klB (J := klJ _ (cuspPlaces x u)) ρ c i ?_ (fun s m => (r s).2 ((hy s).2 ((hk.ge m).symm ▸ one_mem N))) (fun δ m s => klS s.1 rfl m) (fun s m => (j.le m).imp fun V a => And.intro a.1 (And.intro id a.2.2)) le_rfl (hk.le (congrArg Subtype.val o))
    convert (isOpen_stabilizer_algEquiv k⟮u⟯ y).preimage continuous_subtype_val using 1
    exact Set.ext r
  let E : AbsoluteGenusZero.H1 p {z : N | ∃ i s q, z.1 = q * S.c i s * q⁻¹} →ₗ[ℚ_[p]] AbsoluteGenusZero.N.PadicH1OfSubfield p k⟮u, y⟯ := (LinearMap.funLeft ℚ_[p] ℚ_[p] g).restrict fun l o => by
    obtain ⟨a, b, d⟩ := AbsoluteGenusZero.N.ge_h1.1 o
    have b' : ∀ s t, l (g (s * t)) = l (g s) + l (g t) := fun s t => by rw [map_mul, b]
    exact AbsoluteGenusZero.N.ge_h1.2 ⟨a.comp gc, b', additive_eq_zero_on_maxProPUnramifiedKernel (a.comp gc) b' fun s ⟨V, v, _, n⟩ => d _ (H.dn v fun z m => (e s z).symm ▸ n z m)⟩
  have Ee : ∀ l s, (E l).1 s = l.1 (g s) := fun _ _ => rfl
  have bj : Function.Bijective E := ⟨fun l l' o => Subtype.ext (funext (gs.forall.2 fun s => by rw [← Ee, ← Ee, o])), fun ⟨l, o⟩ => by
    obtain ⟨a, b, d⟩ := AbsoluteGenusZero.N.ge_h1.1 o
    have z : ∀ s, l (Function.surjInv gs (g s)) = l s := fun s => by
      rw [← mul_inv_cancel_left s (Function.surjInv gs _), b, d (s⁻¹ * _) (gk _ (by rw [map_mul, map_inv, Function.surjInv_eq gs, inv_mul_cancel])), add_zero]
    refine ⟨⟨l ∘ Function.surjInv gs, AbsoluteGenusZero.N.ge_h1.2 ⟨(gc.isClosedMap.isQuotientMap gc gs).continuous_iff.2 (a.congr fun s => (z s).symm),
      gs.forall₂.2 fun s t => by simp only [Function.comp, ← map_mul, z, b], ?_⟩⟩, Subtype.ext (funext z)⟩
    rintro q ⟨i, a, q', o⟩
    obtain ⟨W, s, w, -, n, t⟩ := H.up i a q'
    obtain ⟨s, rfl⟩ := (r s).2 ((hy s).2 (by rw [t, ← o]; exact q.2))
    obtain rfl : g s = q := Subtype.ext (t.trans o.symm)
    exact (z s).trans (d s (Subgroup.mem_sInf.2 fun U a => a.2.2.2 W w id s fun z m => e s z ▸ n z m))⟩
  refine ⟨(LinearEquiv.ofBijective E bj).symm, fun a f m o => (LinearEquiv.ofBijective E bj).surjective.forall₂.2 fun l l' => ?_⟩
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have t : ∀ s v : Ge k⟮u, y⟯, (∀ z, v.1 (a z) = a (s.1 z)) → (g v).1 = f (g s) := fun s v b => o (ρ s) (ρ v) fun z => by rw [e, e, b]
  refine ⟨fun b => gs.forall.2 fun s z d => ?_, fun b s v d => b _ _ (t s v d)⟩
  obtain ⟨v, n⟩ := exists_geometric_conj₂ a m s
  obtain rfl : g v = z := Subtype.ext ((t s v n).trans d.symm)
  exact b s v n
end ProPGrothendieck.FourPuncturedLine.K
