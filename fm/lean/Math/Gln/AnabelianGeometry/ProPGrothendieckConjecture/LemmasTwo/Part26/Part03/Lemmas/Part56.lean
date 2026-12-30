import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
section
variable {P : Type} [Group P] [TopologicalSpace P] [MeasureValuedCocycles.Pf P]
theorem normal_of_aux_subgroup_condition {N : Subgroup P} (h : IsOpenCharacteristicSubgroup N) : N.Normal := ⟨fun u m f => h.2 (MulAut.conj f) (IsTopologicalGroup.continuous_conj f) u m⟩
omit [MeasureValuedCocycles.Pf P] in
theorem exists_le_ker_index_dvd_card_pow {S : Finset P} (d : Dense (Subgroup.closure (S : Set P) : Set P)) {D : Type} [Group D] [Finite D] (f : P →* D) (c : IsLocallyConstant f) :
    ∃ N, IsOpenCharacteristicSubgroup N ∧ N ≤ f.ker ∧ ∃ n, N.index ∣ Nat.card D ^ n := by
  let _ : TopologicalSpace D := ⊥
  have : DiscreteTopology D := ⟨rfl⟩
  let H := {t : P →* D // IsLocallyConstant t}
  have : Finite H := .of_injective (fun (t : H) (s : S) => t.1 s) fun t t' e => Subtype.ext (DFunLike.coe_injective
    (t.2.continuous.ext_on d t'.2.continuous (MonoidHom.eqOn_closure fun s m => congrFun e ⟨s, m⟩)))
  let F : P →* (H → D) := MonoidHom.pi fun t => t.1
  have k : ∀ u, u ∈ F.ker ↔ ∀ t : H, t.1 u = 1 := fun u => funext_iff
  refine ⟨F.ker, ⟨?_, fun a ac u m => (k _).2 fun t => (k _).1 m ⟨t.1.comp a.toMonoidHom, t.2.comp_continuous ac⟩⟩, fun u m => (k _).1 m ⟨f, c⟩, Nat.card H, ?_⟩
  · have : (F.ker : Set P) = ⋂ t : H, t.1 ⁻¹' {1} := Set.ext fun u => (k u).trans (by simp)
    rw [this]
    exact isOpen_iInter_of_finite fun t => t.2 {1}
  · rw [Subgroup.index_ker, ← Nat.card_fun]
    exact Subgroup.card_subgroup_dvd_card _
theorem lm_cof {S : Finset P} (d : Dense (Subgroup.closure (S : Set P) : Set P)) {W : Set P} (o : W ∈ 𝓝 1) : ∃ N : Subgroup P, IsOpenCharacteristicSubgroup N ∧ (N : Set P) ⊆ W := by
  obtain ⟨V, v, o, m⟩ := mem_nhds_iff.1 o
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := M.toSubgroup.quotient_finite_of_isOpen M.isOpen
  have := QuotientGroup.discreteTopology M.isOpen
  obtain ⟨N, a, b, -⟩ := exists_le_ker_index_dvd_card_pow d (QuotientGroup.mk' M.toSubgroup) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
  exact ⟨N, a, fun u n => v (hM ((QuotientGroup.eq_one_iff u).1 (b n)))⟩
theorem lm_one {S : Finset P} (d : Dense (Subgroup.closure (S : Set P) : Set P)) {u : P} (h : ∀ N : Subgroup P, IsOpenCharacteristicSubgroup N → u ∈ N) : u = 1 := by_contra fun n => by
  obtain ⟨N, a, b⟩ := lm_cof d (isOpen_compl_singleton.mem_nhds (Ne.symm n))
  exact b (h N a) rfl
omit [TopologicalSpace P] [MeasureValuedCocycles.Pf P] in
theorem exists_ultrafilter_eventually_le_subgroup (C : Subgroup P → Prop) (t : C ⊤) (i : ∀ M N, C M → C N → C (M ⊓ N)) : ∃ U : Ultrafilter {O // C O}, ∀ N, C N → ∀ᶠ O in (U : Filter {O // C O}), O.1 ≤ N := by
  have : Nonempty {O // C O} := ⟨⟨_, t⟩⟩
  have : IsDirected {O // C O} (· ≥ ·) := ⟨fun a b => ⟨⟨_, i _ _ a.2 b.2⟩, inf_le_left (a := a.1), inf_le_right (a := a.1)⟩⟩
  exact ⟨.of atBot, fun N c => (Ultrafilter.of_le _) (eventually_le_atBot (⟨N, c⟩ : {O // C O}))⟩
theorem lm_lim {I : Type} (U : Ultrafilter I) (f : I → P) : ∃ x, Tendsto f U (𝓝 x) := ⟨_, (U.map f).le_nhds_lim⟩
theorem lm_hom {S : Finset P} (d : Dense (Subgroup.closure (S : Set P) : Set P)) {I : Type} (U : Ultrafilter I) (a : I → P ≃ₜ* P) :
    ∃ f : P →* P, Continuous f ∧ ∀ y, Tendsto (a · y) U (𝓝 (f y)) := by
  choose f hf using fun y => lm_lim U (a · y)
  let F : P →* P := .mk' f fun x y => tendsto_nhds_unique (hf _) (by simpa using (hf x).mul (hf y))
  refine ⟨F, continuous_of_continuousAt_one F fun W w => ?_, hf⟩
  rw [map_one] at w
  obtain ⟨N, c, n⟩ := lm_cof d w
  rw [mem_map]
  exact mem_of_superset (c.1.mem_nhds N.one_mem) fun u m => show f u ∈ W from n ((N.isClosed_of_isOpen c.1).mem_of_tendsto (hf u) (.of_forall fun i => c.2 (a i).toMulEquiv (a i).continuous u m))
theorem lm_inv {S : Finset P} (d : Dense (Subgroup.closure (S : Set P) : Set P)) {I : Type} (U : Ultrafilter I) (a : I → P ≃ₜ* P) {f g : P → P}
    (hf : ∀ y, Tendsto (a · y) U (𝓝 (f y))) (hg : ∀ y, Tendsto (fun i => (a i).symm y) U (𝓝 (g y))) (y : P) : f (g y) = y := by
  refine (inv_mul_eq_one.1 (lm_one d fun N c => (N.isClosed_of_isOpen c.1).mem_of_tendsto ((hf (g y)).const_mul y⁻¹) ?_)).symm
  have := ((hg y).inv.mul_const (g y)).eventually (c.1.mem_nhds (by simp))
  exact this.mono fun i m => by
    have : a i _ ∈ N := c.2 (a i).toMulEquiv (a i).continuous _ m
    simpa using this
variable {K κ E E' : Type} [Field K] [Field κ] [Algebra K κ] [Group E] [Group E'] [TopologicalSpace E'] [MeasureValuedCocycles.Pf E'] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)} {j' : P →* E'} {π' : E' →* (κ ≃ₐ[K] κ)}
theorem carriesOuterActionModulo_of_ultrafilter (x : IsGaloisExtensionByGroup j' π') {I : Type} (U : Ultrafilter I) {O : I → Subgroup P} {a : I → P → P} {f : P → P} (hf : ∀ y, Tendsto (a · y) U (𝓝 (f y)))
    (h : ∀ i, CarriesOuterActionModulo j π j' π' (a i) (O i)) {M : Subgroup P} (hM : ∀ u, (∀ N : Subgroup P, IsOpenCharacteristicSubgroup N → (∀ᶠ i in (U : Filter I), O i ≤ N) → u ∈ N) → u ∈ M) : CarriesOuterActionModulo j π j' π' f M := by
  intro e e' ee
  choose q hq using fun i => h i e e' ee
  obtain ⟨r, hr⟩ := lm_lim U q
  refine ⟨r, fun y z z' hz hz' => hM _ fun N c n => ?_⟩
  have : ∀ i, ∃ w, j' w = e' * j' (a i y) * e'⁻¹ := fun i => by
    have : j' (a i y) ∈ π'.ker := x.2.2.2.2 ▸ ⟨_, rfl⟩
    have := π'.normal_ker.conj_mem _ this e'
    rwa [x.2.2.2.2] at this
  choose w hw using this
  have tw : Tendsto w U (𝓝 z') := by
    rw [(x.1.isClosedEmbedding x.2.1).isInducing.tendsto_nhds_iff, hz', show j' ∘ w = _ from funext hw]
    exact (((x.1.tendsto _).comp (hf y)).const_mul _).mul_const _
  exact (N.isClosed_of_isOpen c.1).mem_of_tendsto (((hr.mul (hf z)).mul hr.inv).inv.mul tw) (n.mono fun i l => l (hq i y z _ hz (hw i)))
end
theorem lm_holds : ProLGroupLimitStatement := by
  rintro K κ P E _ _ _ _ _ _ _ _ _ _ j π - E' _ _ _ j' π' x ⟨S, d⟩
  have ct : IsOpenCharacteristicSubgroup (⊤ : Subgroup P) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have ci : ∀ M N : Subgroup P, IsOpenCharacteristicSubgroup M → IsOpenCharacteristicSubgroup N → IsOpenCharacteristicSubgroup (M ⊓ N) := fun M N h k => ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩
  refine ⟨fun l lp h => ?_, fun h => ?_⟩
  · obtain ⟨U, hU⟩ := exists_ultrafilter_eventually_le_subgroup (fun O : Subgroup P => IsOpenCharacteristicSubgroup O ∧ ∃ n, O.index = l ^ n) ⟨ct, 0, by simp⟩ fun M N ⟨a, m, b⟩ ⟨c, n, e⟩ => ⟨ci _ _ a c, by
      have := normal_of_aux_subgroup_condition a
      obtain ⟨k, -, s⟩ := (Nat.dvd_prime_pow lp.out).1 (b ▸ Subgroup.relIndex_dvd_index_of_normal M N)
      exact ⟨k + n, by rw [← Subgroup.relIndex_mul_index (inf_le_right : M ⊓ N ≤ N), Subgroup.inf_relIndex_right, s, e, pow_add]⟩⟩
    refine carriesOuterActionModulo_of_ultrafilter x U (a := fun _ => id) (fun _ => tendsto_const_nhds) (fun i => h i.1 i.2.1 i.2.2) fun u m => ⟨⟨u, trivial⟩, Subgroup.mem_sInf.2 fun O ⟨o, _, n, e⟩ => ?_, rfl⟩
    have : Finite (_ ⧸ O) := Nat.finite_of_card_ne_zero (e.trans_ne (pow_ne_zero _ lp.out.ne_zero))
    have := QuotientGroup.discreteTopology o
    obtain ⟨N, a, b, k, c⟩ := exists_le_ker_index_dvd_card_pow d ((QuotientGroup.mk' O).comp Subgroup.topEquiv.symm.toMonoidHom)
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)))
    rw [show Nat.card (_ ⧸ O) = _ from e, ← pow_mul] at c
    obtain ⟨r, -, s⟩ := (Nat.dvd_prime_pow lp.out).1 c
    exact (QuotientGroup.eq_one_iff _).1 (b (m N a (hU N ⟨a, r, s⟩)))
  · obtain ⟨U, hU⟩ := exists_ultrafilter_eventually_le_subgroup IsOpenCharacteristicSubgroup ct ci
    choose a ha using fun O : {O : Subgroup P // IsOpenCharacteristicSubgroup O} => h O.1 O.2
    obtain ⟨f, fc, hf⟩ := lm_hom d U a
    obtain ⟨g, gc, hg⟩ := lm_hom d U fun i => (a i).symm
    exact ⟨⟨⟨⟨f, g, lm_inv d U (fun i => (a i).symm) hg hf, lm_inv d U a hf hg⟩, f.map_mul⟩, fc, gc⟩,
      carriesOuterActionModulo_of_ultrafilter x U hf ha fun u m => lm_one d fun N c => m N c (hU N c)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
