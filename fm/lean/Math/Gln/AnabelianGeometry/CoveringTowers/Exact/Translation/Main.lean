import Gln.AnabelianGeometry.CoveringTowers.Exact.Span.Main
import Gln.AnabelianGeometry.CoveringTowers.Exact.Translation.Algebra

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters DualModule IsLocalRing Filter

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {W : Subgroup Φ.group} {c : Φ.group}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

namespace Translation

theorem exists_johnson_pow_smul (hc : c ∈ magnusKernel Φ (derived Φ.kernel 1)) (s : DualModule Φ) :
    ∃ n, ∀ (a : Λ) t, johnson c s (a ^ p ^ n • t) = a ^ p ^ n • johnson c s t := by
  obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) (eventually_translation_eq Φ s)).exists
  have hl (t : DualModule Φ) : IsLocallyConstant fun a : Λ => a ^ p ^ n • t :=
    (isLocallyConstant_smul t).comp_continuous (continuous_pow _)
  have ha (t : DualModule Φ) (a b : Λ) : (a + b) ^ p ^ n • t = a ^ p ^ n • t + b ^ p ^ n • t := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) a b n
    simp [hr, add_smul, mul_smul]
  refine ⟨n, fun a t => integral_ext ((hl t).comp (johnson c s)) (hl _) (by simp [ha]) (ha _) (fun x => ?_) a⟩
  simp only [Function.comp_apply, ← map_pow, of_smul, ← inv_pow]
  exact LinearMap.congr_fun (johnson_commute_translation hc (hn x⁻¹)) t

theorem eventually_not_commute (h : Setting ρ Φ) [W.Normal] (hW : IsOpenIn W (derived Φ.kernel 1)) :
    ∀ᶠ s : DualModule Φ in cofinite, ∃ c ∈ magnusKernel Φ W, ¬∀ x, Commute (johnson c s) (translation Φ x) := by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  have hC := magnusKernel_mono hW.le
  obtain ⟨R, hR⟩ : ∃ R : Submodule (ZMod p) (DualModule Φ),
      ∀ s, s ∈ R ↔ ∀ c ∈ magnusKernel Φ W, johnson c s = 0 :=
    ⟨⨅ c ∈ magnusKernel Φ W, LinearMap.ker (johnson c), by simp⟩
  have hne : R ≠ ⊤ := fun e =>
    let ⟨c, hc, s, hs⟩ := (spanStep h W hW).1
    hs ((hR s).1 (e.ge trivial) c hc)
  have hf := finite_of_stable h ⊤ hne fun e _ s hs => (hR _).2 fun c hc => by
    have hc' := (magnusKernel_normal Φ).conj_mem' c hc e
    have := johnson_conj_eq (hC hc') e s
    rw [(hR s).1 hs _ hc'] at this
    simpa [mul_assoc] using this
  obtain ⟨n, hn⟩ := exists_subset_filtration hf
  refine (M.finite_filtration (n + 1)).eventually_cofinite_notMem.mono fun s hs => ?_
  contrapose! hs
  refine mem_filtration_succ.2 fun x => hn ((hR _).2 fun c hc => ?_)
  rw [map_sub, johnson_translation_left (hC hc), ← (hs c hc x).eq, mul_assoc, ← translation_mul]
  simp

theorem exists_conj_sub_mem (hW : W ≤ derived Φ.kernel 1) (s : DualModule Φ) (O : OpenSubgroup Φ.group)
    (hc : c ∈ magnusKernel Φ W) :
    let A := Algebra.adjoin (ZMod p) (johnsonOperators Φ (magnusKernel Φ W ⊓ O.toSubgroup) s)
    ∃ N : OpenSubgroup Φ.group, ∀ e ∈ N, ∀ Z ∈ insert (johnson c s) (A : Set _),
      act e * Z * act e⁻¹ - Z ∈ A := by
  intro A
  have hC := magnusKernel_mono hW
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (O.isOpen.inter s.isOpen_stabilizer) ⟨O.one_mem, s.stabilizer.one_mem⟩
  refine ⟨N.toOpenSubgroup, fun e he => ?_⟩
  have key (c) (hc : c ∈ magnusKernel Φ W) : act e * johnson c s * act e⁻¹ - johnson c s ∈ A := by
    have hc' := (magnusKernel_normal Φ).conj_mem c hc e
    rw [← johnson_conj_eq (hC hc), show act e s = s from (hN he).2, sub_eq_add_neg, ← johnson_inv (hC hc),
      ← johnson_mul (hC hc') (hC (inv_mem hc))]
    refine Algebra.subset_adjoin ⟨_, Subgroup.mem_inf.2 ⟨mul_mem hc' (inv_mem hc), ?_⟩, rfl⟩
    simpa [mul_assoc] using (hN (N.mul_mem he (N.isNormal'.conj_mem _ (N.inv_mem he) c))).1
  rintro Z (rfl | hZ)
  · exact key c hc
  refine A.sub_mem (Algebra.adjoin_le
    (S := A.comap (MulSemiringAction.toAlgHom (ZMod p) _ (ConjAct.toConjAct
      ((act (p := p) (U := derived Φ.kernel 1)).toHomUnits e)))) ?_ hZ) hZ
  rintro _ ⟨c, hc, rfl⟩
  have := A.add_mem (key c hc.1) (Algebra.subset_adjoin ⟨c, hc, rfl⟩)
  rwa [sub_add_cancel] at this

variable (Φ) in
theorem exists_subset_filtration_of_rank_le (k b : ℕ) : ∃ n, ∀ A : Submodule (ZMod p) (DualModule Φ),
    Module.rank (ZMod p) A ≤ b → (∀ a ∈ maximalIdeal Λ ^ k, ∀ t ∈ A, a • t ∈ A) →
      ∀ t ∈ A, t ∈ filtration Φ n := by
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal Λ)
    (J := .span ((· ^ ((k + 1) * b)) '' (maximalIdeal Λ : Set Λ)))
    (fun a ha => ⟨_, Ideal.subset_span ⟨a, ha, rfl⟩⟩) (IsNoetherian.noetherian _)
  refine ⟨n, fun A hb hA t ht => mem_filtration.2 fun a ha =>
    (Ideal.span_le (I := Ideal.torsionOf Λ _ t)).2 ?_ (hn ha)⟩
  rintro _ ⟨a, ha, rfl⟩
  have : Module.Finite (ZMod p) A := Module.rank_lt_aleph0_iff.1 (hb.trans_lt Cardinal.natCast_lt_aleph0)
  let f : Module.End (ZMod p) A := (scalar Φ (a ^ (k + 1))).restrict
    (hA _ (Ideal.pow_le_pow_right k.le_succ (Ideal.pow_mem_pow ha _)))
  have hf (m) : (f ^ m) ⟨t, ht⟩ = 0 ↔ a ^ ((k + 1) * m) • t = 0 := by
    rw [Module.End.pow_restrict, Subtype.ext_iff, LinearMap.coe_restrict_apply, ← map_pow, pow_mul]
    rfl
  obtain ⟨m, hm⟩ := exists_mem_filtration t
  refine (hf b).1 (Module.End.pow_map_zero_of_le (Module.finrank_le_of_rank_le hb)
    (f.ker_pow_le_ker_pow_finrank m ((hf m).2 (mem_filtration.1 hm _ ?_))))
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left _ k.succ_pos) (Ideal.pow_mem_pow ha _)

end Translation

open Translation in
theorem translationStep (h : Setting ρ Φ) : TranslationStep Φ := by
  intro W _ hW
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  filter_upwards [eventually_not_commute h hW] with s ⟨c, hc, hD⟩ O
  obtain ⟨n, hn⟩ := exists_johnson_pow_smul (magnusKernel_mono hW.le hc) s
  obtain ⟨N, hN⟩ := exists_conj_sub_mem hW.le s O hc
  obtain ⟨k, hk⟩ := exists_pow_transpose_mem M _ h N hn (mt commute_translation_iff.2 hD) hN
  refine ⟨?_, fun b => ?_⟩
  · obtain ⟨S₀, hS₀⟩ := M.exists_finset_transpose_eq k
    refine ⟨S₀, fun F hF h₀ _ => ⟨F, ?_, fun _ _ => rfl⟩⟩
    obtain ⟨f, hf, rfl⟩ := hS₀ F hF h₀
    exact Submodule.smul_induction_on hf (fun a ha f _ => hk a ha f) fun _ _ h h' =>
      map_add M.transpose _ _ ▸ add_mem h h'
  obtain ⟨m, hm⟩ := exists_subset_filtration_of_rank_le Φ k b
  refine ⟨(M.finite_filtration m).toFinset, fun A hb hA t ht =>
    (Set.Finite.mem_toFinset _).2 (hm A hb (fun a ha => ?_) t ht)⟩
  simpa [M.transpose_smul_apply] using Algebra.adjoin_induction (p := fun f _ => ∀ t ∈ A, f t ∈ A) hA
    (fun r _ => A.smul_mem r) (fun _ _ _ _ h h' t ht => A.add_mem (h t ht) (h' t ht))
    (fun _ _ _ _ h h' t ht => h _ (h' t ht)) (hk a ha 1)

end MainClauses.AnabelianReciprocity.Tower.Exact
