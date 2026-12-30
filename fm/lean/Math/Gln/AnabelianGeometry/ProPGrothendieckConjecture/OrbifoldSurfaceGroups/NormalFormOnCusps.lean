import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
omit [Pf P] in
theorem sh_nat (c : Multiplicative ℤ_[p] →ₜ* P) (a : ℕ) : c (ofAdd (a : ℤ_[p])) = c (ofAdd 1) ^ a := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
theorem sh_exp (c : Multiplicative ℤ_[p] →ₜ* P) (V : Subgroup P) (hV : IsOpen (V : Set P)) (q : P) :
    ∃ e : ℕ, ∀ t : ℤ_[p], q * c (ofAdd t) * q⁻¹ ∈ V ↔ (p : ℤ_[p]) ^ e ∣ t := by
  have hc : Continuous fun t : ℤ_[p] => q * c (ofAdd t) * q⁻¹ :=
    (continuous_const.mul (c.continuous.comp continuous_ofAdd)).mul continuous_const
  let I : Ideal ℤ_[p] :=
    { carrier := {t | q * c (ofAdd t) * q⁻¹ ∈ V}
      zero_mem' := by simp
      add_mem' := fun {s t} hs ht => by
        have := V.mul_mem hs ht
        simpa [ofAdd_add, mul_assoc] using this
      smul_mem' := fun r t ht => by
        refine PadicInt.denseRange_natCast.induction_on (p := fun r => q * c (ofAdd (r • t)) * q⁻¹ ∈ V) r
          ((V.isClosed_of_isOpen hV).preimage (hc.comp (continuous_id.smul continuous_const))) fun a => ?_
        have := V.pow_mem ht a
        rwa [conj_pow, ← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p]] at this }
  have hI : I ≠ ⊥ := by
    have h1 : ‖(p : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).eventually ((hV.preimage hc).mem_nhds (I.zero_mem))
    obtain ⟨N, hN⟩ := h2.exists
    intro h
    have : (p : ℤ_[p]) ^ N ∈ I := hN
    rw [h, Ideal.mem_bot] at this
    exact pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  obtain ⟨e, he⟩ := PadicInt.ideal_eq_span_pow_p hI
  exact ⟨e, fun t => by rw [← Ideal.mem_span_singleton, ← he]; rfl⟩
theorem sh_orb (c : Multiplicative ℤ_[p] →ₜ* P) (V : Subgroup P) (hV : IsOpen (V : Set P)) (q x : P) :
    (∃ v ∈ V, ∃ t, x = v * q * c t) ↔ ∃ v ∈ V, ∃ a : ℕ, x = v * q * c (ofAdd 1) ^ a := by
  refine ⟨fun ⟨v, hv, t, h⟩ => ?_, fun ⟨v, hv, a, h⟩ => ⟨v, hv, _, by rw [h, ← sh_nat]⟩⟩
  obtain ⟨e, he⟩ := sh_exp c V hV q
  refine ⟨_, V.mul_mem hv ((he _).2 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec e (toAdd t)))), (toAdd t).appr e, ?_⟩
  rw [h, ← sh_nat, ofAdd_sub, ofAdd_toAdd, map_div, div_eq_mul_inv]
  group
omit [Fact p.Prime] in
theorem sh_conj {g n : ℕ} {α β : Fin g → P} {x : Fin n → P} (h : MarkSys p α β x) (q : P) :
    MarkSys p (fun i => MulAut.conj q (α i)) (fun i => MulAut.conj q (β i)) fun i => MulAut.conj q (x i) := by
  obtain ⟨a, b, h1, h2⟩ := h
  refine ⟨a, b, (map_rel (t := (MulAut.conj q).toMonoidHom) ..).symm.trans ((congrArg _ h1).trans (map_one _)), fun D _ _ hD u v w h => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, t5⟩ := h2 D hD u v w h
  refine ⟨t.comp (MulAut.conj q).symm.toMonoidHom, ⟨t1.comp_continuous (show Continuous fun z => q⁻¹ * z * q by fun_prop), fun i => ?_, fun i => ?_, fun i => ?_⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
  · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t2 i)
  · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t3 i)
  · exact (congrArg t ((MulAut.conj q).symm_apply_apply _)).trans (t4 i)
  · rw [← t5 (s.comp (MulAut.conj q).toMonoidHom) ⟨s1.comp_continuous (show Continuous fun z => q * z * q⁻¹ by fun_prop), s2, s3, s4⟩]
    ext z
    exact congrArg s ((MulAut.conj q).apply_symm_apply z).symm
theorem sh_core {g n m : ℕ} {α β : Fin g → P} {x : Fin (n + 1) → P} (hP : ProP p P) (hM : MarkSys p α β x) (V : Subgroup P) (hV : IsOpen (V : Set P))
    {cu τ μ} {y : Fin (m + 1) → V} (hC : CuspData x V cu τ μ y) : ∃ (g' : ℕ) (α' β' : Fin g' → V) (s : Fin (m + 1) → V),
      MarkSys p α' β' (fun e => s e * y e * (s e)⁻¹) ∧ 2 * g' + m + V.index = 1 + V.index * (2 * g + n) := by
  obtain ⟨-, -, hsum⟩ := (CuspWreathProduct.cuspLogarithm_holds₂ p P g _ α β x hP hM V hV).2 m cu τ μ y hC
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
  have hPV : ProP p V := OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV
  obtain ⟨a, ha⟩ := CuspClassBasis.alpha_free p α β x hM
  obtain ⟨R, a', ha', hR⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p hP a ha V hV
  have hfin : Finite (P ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hidx : 1 ≤ V.index := Nat.one_le_iff_ne_zero.2 Subgroup.finiteIndex_of_finite_quotient.index_ne_zero
  have h2R : 2 ≤ R := by
    have h2 : 2 ≤ 2 * g + n := by have := hM.2.1; omega
    have h4 : V.index * 2 ≤ V.index * (2 * g + n) := Nat.mul_le_mul_left _ h2
    omega
  have hv : FreeSys p (⊤ : Subgroup V) R fun j => Subgroup.topEquiv.symm (a' j) :=
    CuspClassBasis.basis_free_map p (Subgroup.topEquiv (G := V)).symm (continuous_id.subtype_mk _) continuous_subtype_val a' ha'
  have hind : ∀ ξ : Fin m → ZMod p, ∃ l ∈ locallyConstantHomsZMod p V, ∀ e : Fin m, l (y e.castSucc) = ξ e := by
    intro ξ
    obtain ⟨l, hl, hle⟩ := CuspClassBasis.alpha_main p P g (n + 1) α β x hP hM V hV m cu τ μ y hC
      (Fin.snoc (α := fun _ => ZMod p) ξ (-∑ e, ξ e))
      (by rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring)
    refine ⟨l, hl, fun e => ?_⟩
    rw [hle, Fin.snoc_castSucc]
  obtain ⟨h, u, hhm, hsep⟩ := (CuspClassBasis.basis_main p V hPV R _ hv).2 m (fun e => y e.castSucc) hind
  have hsum' : ∀ l, IsHom p (⊤ : Subgroup V) l → ∑ e, l (y e) = 0 := by
    intro l hl
    obtain ⟨l', hl', he⟩ := OpenSubgroupMarkedType.exists_isHom_extend_of_isHom_top p V l hl
    simpa only [he] using hsum l' hl'
  have hbeta := BetaCaseModular.cuspidalFormNondegenerate_holds p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) (CuspWreathProduct.wreathExtensionOfMaps_holds p) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.riemann_hurwitz_free p)
    (CuspWreathProduct.cuspLogarithm_holds₂ p) P g (n + 1) α β x hP hM V hV m cu τ μ y hC
  obtain ⟨g', α', β', s, -, hCuspClassesInvariant⟩ := RelatorNormalForm.a3_main p (CuspClassBasis.basis_main p) V hPV R h m _ u y hv hhm h2R hsep hsum' hbeta
  obtain ⟨b, hb⟩ := CuspClassBasis.alpha_free p α' β' _ hCuspClassesInvariant
  have := (CuspClassBasis.basis_free_finrank p hb).symm.trans (CuspClassBasis.basis_free_finrank p hv)
  exact ⟨g', α', β', s, hCuspClassesInvariant, this ▸ hR⟩
theorem wt_SH : ProPSurfaceSubgroupLemma := by
  intro p _ g n P _ _ _ S V h2 h0 hV
  have hP : ProP p P := fun N h _ => S.pro ⟨N, h⟩
  have hM : MarkSys p S.a S.b fun c => S.c c (ofAdd 1) := ⟨h0, h2, S.one, S.univ⟩
  refine ⟨?_, fun k i q e ⟨c1, c2⟩ => ⟨?_, fun a ha x hx => ?_⟩⟩
  · obtain ⟨m, cu, τ, μ, y, ⟨-, -, hC⟩, -⟩ := (CuspWreathProduct.cuspLogarithm_holds₂ p P g _ _ _ _ hP hM V hV).1 ⟨0, h0⟩
    choose e he using fun b => sh_exp (S.c (cu b)) V hV (τ b)
    exact ⟨_, cu, τ, e, he, fun c x => by simpa only [sh_orb _ V hV] using hC c x⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 h0
    obtain ⟨b0, -⟩ := (c2 0 1).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 b0.pos
    let r := q (Fin.last m)
    have k1 (b) (a : ℕ) : q b * r⁻¹ * MulAut.conj r (S.c (i b) (ofAdd 1)) ^ a * (q b * r⁻¹)⁻¹ = q b * S.c (i b) (ofAdd (a : ℤ_[p])) * (q b)⁻¹ := by
      rw [← map_pow, sh_nat, MulAut.conj_apply]; group
    have hC : CuspData (fun c => MulAut.conj r (S.c c (ofAdd 1))) V i (fun b => q b * r⁻¹) (fun b => p ^ e b)
        fun b => ⟨_, (c1 b _).2 dvd_rfl⟩ := by
      refine ⟨fun b => ⟨by rw [k1, Nat.cast_pow], pow_pos (Fact.out : p.Prime).pos _, fun a => ?_⟩, mul_inv_cancel _, fun c t => ?_⟩
      · rw [k1, c1, ← Int.cast_natCast (R := ℤ_[p]) a, PadicInt.pow_p_dvd_int_iff]
        exact_mod_cast Iff.rfl
      · refine (existsUnique_congr fun b => and_congr_right fun _ => ?_).1 (c2 c (t * r))
        rw [sh_orb _ V hV]
        refine exists_congr fun v => and_congr_right fun _ => exists_congr fun a => ?_
        rw [← eq_mul_inv_iff_mul_eq]
        simp only [MulAut.conj_apply, conj_pow]
        simp only [mul_assoc, inv_mul_cancel_left]
    obtain ⟨g', α', β', s, ⟨-, -, m1, m2⟩, hn⟩ := sh_core hP (sh_conj hM r) V hV hC
    have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hV).isCompact
    have : Pf V := {}
    have hPV := Pp_of_proP (OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV)
    choose c hc using fun b => ((padicPowersInProPGroups_holds p).2.2 V hPV (s b * ⟨_, (c1 b _).2 dvd_rfl⟩ * (s b)⁻¹)).exists
    refine ⟨g', ⟨α', β', c, hPV, by simp only [hc]; exact m1, by simp only [hc]; exact m2⟩, ?_, fun b => ⟨1, (s b)⁻¹, ?_⟩⟩
    · obtain ⟨d, hd⟩ : ∃ d, 2 * g + n = d + 1 := ⟨2 * g + n - 1, by omega⟩
      rw [show 2 * g + (n + 1) - 2 = d by omega]
      rw [hd, mul_add] at hn
      omega
    · simp only [Units.val_one, hc]
      simp [mul_assoc]
  · refine (Subgroup.closure_le _).2 (fun z hz => ?_) hx
    obtain ⟨_, ⟨c, rfl⟩, hz⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨w, rfl⟩ := isConj_iff.1 hz
    obtain ⟨b, rfl, v, hv, t, rfl⟩ := (c2 c w).exists
    refine ⟨_, Subgroup.Normal.conj_mem inferInstance (⟨_, (c1 b _).2 (ha b)⟩ : V) (Subgroup.subset_normalClosure (by exact ⟨b, rfl⟩)) ⟨v, hv⟩, ?_⟩
    have : S.c (i b) t * S.c (i b) (ofAdd (a (i b))) = S.c (i b) (ofAdd (a (i b))) * S.c (i b) t := by
      rw [← map_mul, mul_comm, map_mul]
    simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]
    rw [mul_assoc (v * q b), this]
    group
end ProPGrothendieck.OrbifoldSurfaceGroup
