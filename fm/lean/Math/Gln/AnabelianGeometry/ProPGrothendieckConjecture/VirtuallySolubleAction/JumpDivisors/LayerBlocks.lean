import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.CommonKernel

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem cocycle_apply_conj₂ {V : Type} [Group V] [TopologicalSpace V] {θ : Pt p V} {c} (m : c ∈ ContinuousTwistedCocycles θ) (u y) : θ u * c (u⁻¹ * y * u) = c y + c u * (θ y - 1) := by
  have a := (mem_cocycles_iff.1 m).2 u (u⁻¹ * y * u)
  rw [← mul_assoc, mul_inv_cancel_left, (mem_cocycles_iff.1 m).2] at a
  linear_combination -a
theorem finrank_coboundaries_eq_one {V : Type} [Group V] {θ : Pt p V} (n : θ ≠ 1) : finrank ℂ_[p] (TwistedCoboundaries θ) = 1 := finrank_span_singleton fun e => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun e y))
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O U : Subgroup Q} (h : IsOpenAbelianQuotient O U)
abbrev jj : O →* U := Subgroup.inclusion h.2.1
abbrev restrictionToLayer : (U → ℂ_[p]) →ₗ[ℂ_[p]] O → ℂ_[p] := LinearMap.funLeft _ _ (jj h)
def jk (u : U) : O →* O := .mk' (fun o => ⟨u⁻¹ * o * u, by
  simpa [commutatorElement_def] using mul_mem (h.2.2 (Subgroup.commutator_mem_commutator (inv_mem u.2) (h.2.1 o.2))) o.2⟩) fun a b => Subtype.ext (by simp [mul_assoc])
theorem incl_conj_eq (u o) : jj h (jk h u o) = u⁻¹ * jj h o * u := rfl
theorem character_comp_conj_eq (θ : Pt p U) (u o) : θ.comp (jj h) (jk h u o) = θ.comp (jj h) o := by
  rw [MonoidHom.comp_apply, incl_conj_eq, map_mul, mul_comm, ← map_mul, mul_inv_cancel_left]; rfl
theorem conj_mem_restrictions (u : U) : ⇑(jk h u) ∈ rs (U.map MulAut.conj) O := ⟨_, ⟨_, inv_mem u.2, rfl⟩, fun y => by simp [jk]⟩
def jR (θ : Pt p U) (u : U) : End ℂ_[p] (O → ℂ_[p]) := θ u • LinearMap.funLeft _ _ (jk h u)
theorem conjRep_mul₂ (θ : Pt p U) (u t v) : jR h θ (u * t) v = jR h θ u (jR h θ t v) := funext fun o => by
  change θ _ * v _ = θ u * (θ t * v _)
  rw [map_mul, mul_assoc]
  congr 3
  exact Subtype.ext (by simp [jk, mul_assoc])
theorem continuous_jj₃ : Continuous (jj h) := continuous_subtype_val.subtype_mk _
theorem restrict_mem_cocycles {θ : Pt p U} {c} (m : c ∈ ContinuousTwistedCocycles θ) : restrictionToLayer h c ∈ ContinuousTwistedCocycles (θ.comp (jj h)) := mem_cocycles_iff.2 ⟨(mem_cocycles_iff.1 m).1.comp (continuous_jj₃ h), fun u v => (mem_cocycles_iff.1 m).2 (jj h u) (jj h v)⟩
variable {ψ : Pt p U} (c : Continuous ψ) (n : ψ.comp (jj h) ≠ 1)
include c n
theorem mem_coboundaries_of_restriction_mem {v} (m : v ∈ ContinuousTwistedCocycles ψ) (b : restrictionToLayer h v ∈ TwistedCoboundaries (ψ.comp (jj h))) : v ∈ TwistedCoboundaries ψ := by
  obtain ⟨t, e⟩ := mem_bc_iff_smul.1 b
  obtain ⟨o, i⟩ := DFunLike.ne_iff.1 n
  refine mem_bc_iff_smul.2 ⟨t, funext fun u => (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 i)))⟩
  have a := cocycle_apply_conj₂ (sub_mem (coboundaries_le_cocycles_of_continuous c (Submodule.smul_mem _ t (sub_one_mem_coboundaries₂ ψ))) m) u (jj h o)
  have z (o) : (t • (⇑ψ - 1) - v) (jj h o) = 0 := sub_eq_zero.2 (congrFun e o)
  rw [← incl_conj_eq, z, z, mul_zero, zero_add] at a
  exact a.symm
variable [IsTopologicalGroup Q]
theorem exists_cocycle_restriction_eq_of_invariant {w} (m : w ∈ ContinuousTwistedCocycles (ψ.comp (jj h))) (b : ∀ u, jR h ψ u w - w ∈ TwistedCoboundaries (ψ.comp (jj h))) : ∃ v ∈ ContinuousTwistedCocycles ψ, restrictionToLayer h v = w := by
  choose t e using fun u => mem_bc_iff_smul.1 (b u)
  replace e (u o) : t u * (ψ.comp (jj h) o - 1) = ψ u * w (jk h u o) - w o := congrFun (e u) o
  obtain ⟨o, i⟩ := DFunLike.ne_iff.1 n
  replace i : ψ.comp (jj h) o - 1 ≠ 0 := sub_ne_zero.2 i
  refine ⟨t, mem_cocycles_iff.2 ⟨(((c.mul ((mem_cocycles_iff.1 m).1.comp (Continuous.subtype_mk (f := fun u : U => (u⁻¹ * o * u : Q)) (by fun_prop) _))).sub continuous_const).div_const _).congr fun u => (eq_div_of_mul_eq i (e u o)).symm,
    fun u v => mul_right_cancel₀ i ?_⟩, funext fun y => mul_right_cancel₀ i ((e _ o).trans (sub_eq_of_eq_add' (cocycle_apply_conj₂ m y o)))⟩
  have a : ψ _ * w _ = ψ u * (ψ v * w _) := congrFun (conjRep_mul₂ h ψ u v w) o
  have d := e v (jk h u o)
  rw [character_comp_conj_eq] at d
  rw [e, a]
  linear_combination -e u o - ψ u * d
variable [CompactSpace Q]
theorem finrank_induced_eq_mul_relIndex_add_one : (∀ W, IsStableCocycleSubmodule (rs (U.map MulAut.conj) O) (ψ.comp (jj h)) W → W ≤ up h.2.1 (fun θ => ContinuousTwistedCocycles θ ⊓ W.comap (restrictionToLayer h)) ψ) ∧ ∀ (A : Fa p U) r, (∀ ζ : Pt p U, ζ.comp (jj h) = 1 →
    TwistedCoboundaries (ψ * ζ) ≤ A (ψ * ζ) ∧ A (ψ * ζ) ≤ ContinuousTwistedCocycles (ψ * ζ) ∧ finrank ℂ_[p] (A (ψ * ζ)) = r + 1) → finrank ℂ_[p] (up h.2.1 A ψ) = r * O.relIndex U + 1 := by
  let H := O.subgroupOf U
  have : H.Normal := ⟨fun o m u => by simpa [jk, H, Subgroup.mem_subgroupOf] using (jk h u⁻¹ ⟨o, m⟩).2⟩
  have := O.quotient_finite_of_isOpen h.1
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ H)
  let : CommGroup (U ⧸ H) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (by simpa [commutatorElement_def, H, Subgroup.mem_subgroupOf, mul_assoc] using h.2.2 (Subgroup.commutator_mem_commutator (inv_mem b.2) (inv_mem a.2)))⟩
  have cd := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (U ⧸ H) ℂ_[p]
  have := Nat.finite_of_card_ne_zero (cd.trans_ne Nat.card_pos.ne')
  have := Fintype.ofFinite (U ⧸ H →* ℂ_[p]ˣ)
  let z (l : U ⧸ H →* ℂ_[p]ˣ) : Pt p U := (Units.coeHom _).comp (l.comp (QuotientGroup.mk' H))
  have z1 (l) : (z l).comp (jj h) = 1 := MonoidHom.ext fun o => by simp [z, (QuotientGroup.eq_one_iff (N := H) (jj h o)).2 o.2]
  have z2 (l) : (ψ * z l).comp (jj h) = ψ.comp (jj h) := by rw [MonoidHom.mul_comp, z1, mul_one]
  have : DiscreteTopology (U ⧸ H) := QuotientGroup.discreteTopology (h.1.preimage continuous_subtype_val)
  have z3 (l) : Continuous (ψ * z l) := c.mul ((continuous_of_discreteTopology (f := fun g => (l g : ℂ_[p]))).comp QuotientGroup.continuous_mk)
  have eu (A : Fa p U) : up h.2.1 A ψ = ⨆ l, (A (ψ * z l)).map (restrictionToLayer h) := le_antisymm (iSup₂_le fun ζ o => le_iSup_of_le (QuotientGroup.lift H ζ.toHomUnits fun y m => Units.ext (DFunLike.congr_fun o (⟨y, m⟩ : O) :)) le_rfl)
    (iSup_le fun l => le_iSup₂_of_le (z l) (z1 l) le_rfl)
  have b1 := finrank_coboundaries_eq_one n
  have rb (θ u v) (m : v ∈ TwistedCoboundaries (ψ.comp (jj h))) : jR h θ u v ∈ TwistedCoboundaries (ψ.comp (jj h)) := Submodule.smul_mem _ _ (show v ∘ jk h u ∈ _ by rwa [comp_eq_self_of_mem_bc (character_comp_conj_eq h ψ u) m])
  have bz (l) : restrictionToLayer h (fun u => (ψ * z l) u - 1) ∈ TwistedCoboundaries (ψ.comp (jj h)) := by rw [← z2 l]; exact sub_one_mem_coboundaries₂ _
  have n' (l) : (ψ * z l).comp (jj h) ≠ 1 := by rwa [z2]
  have bl {A : Fa p U} (a : TwistedCoboundaries (ψ * z 1) ≤ A (ψ * z 1)) : TwistedCoboundaries (ψ.comp (jj h)) ≤ ⨆ l, (A (ψ * z l)).map (restrictionToLayer h) :=
    le_iSup_of_le 1 (by rw [← z2 1]; exact (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, a (sub_one_mem_coboundaries₂ _), rfl⟩)
  generalize hq : (TwistedCoboundaries (ψ.comp (jj h))).mkQ = q
  have q0 (v) : q v = 0 ↔ v ∈ TwistedCoboundaries (ψ.comp (jj h)) := hq ▸ Submodule.Quotient.mk_eq_zero _
  have q1 (v w) : q v = q w ↔ v - w ∈ TwistedCoboundaries (ψ.comp (jj h)) := by rw [← q0, map_sub, sub_eq_zero]
  have ro (l v) (m : v ∈ ContinuousTwistedCocycles (ψ.comp (jj h))) (u : U) : q (jR h (ψ * z l) (u : U ⧸ H).out v) = q (jR h (ψ * z l) u v) := by
    obtain ⟨o, e⟩ := QuotientGroup.mk_out_eq_mul H u
    rw [e, conjRep_mul₂, q1, ← map_sub]
    refine rb _ _ _ ?_
    rw [← z2 l] at m ⊢
    exact mem_bc_iff_smul.2 ⟨v ⟨o.1, o.2⟩, funext fun y => (sub_eq_of_eq_add' (cocycle_apply_conj₂ m ⟨o.1, o.2⟩ y)).symm⟩
  have rz (l l' g v) : jR h (ψ * z (l * l')) (Quotient.out g) v = (l g : ℂ_[p]) • jR h (ψ * z l') (Quotient.out g) v := by simp [jR, z, smul_smul, mul_left_comm]
  refine ⟨fun W s v m => ?_, fun A r a => ?_⟩ <;> rw [eu]
  · have e : q (∑ l, ∑ g : U ⧸ H, jR h (ψ * z (l * 1)) g.out v) = q ((Fintype.card (U ⧸ H →* ℂ_[p]ˣ) : ℂ_[p]) • v) := by
      rw [Finset.sum_comm, Finset.sum_eq_single ((1 : U) : U ⧸ H) (fun g _ o => ?_) (by simp), map_sum]
      · simp only [ro _ v (s.2.1 m), show ∀ θ, jR h θ 1 v = v from fun θ => funext fun o => by simp [jR, jk, LinearMap.funLeft_apply]]
        rw [map_smul, Nat.cast_smul_eq_nsmul, Finset.sum_const, Finset.card_univ]
      obtain ⟨l, i⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ_[p] o
      simp only [rz, ← Finset.sum_smul]
      rw [show ∑ l : U ⧸ H →* ℂ_[p]ˣ, (l g : ℂ_[p]) = 0 from sum_hom_units_eq_zero ((Units.coeHom ℂ_[p]).comp (MonoidHom.eval g)) fun e => i (Units.ext (DFunLike.congr_fun e l :)), zero_smul]
    rw [← Submodule.smul_mem_iff _ (show (Fintype.card (U ⧸ H →* ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    refine (Submodule.sub_mem_iff_right _ (sum_mem fun l _ => Submodule.mem_iSup_of_mem l ?_)).1 (bl (A := fun θ => ContinuousTwistedCocycles θ ⊓ W.comap (restrictionToLayer h)) (le_inf (coboundaries_le_cocycles_of_continuous (z3 1)) ((Submodule.span_singleton_le_iff_mem _ _).2 (s.1 (bz 1)))) ((q1 _ _).1 e))
    rw [mul_one]
    have i : ∑ g : U ⧸ H, jR h (ψ * z l) g.out v ∈ W := sum_mem fun g _ => W.smul_mem _ (s.2.2 _ (conj_mem_restrictions h _) v m)
    obtain ⟨w, j, k⟩ := exists_cocycle_restriction_eq_of_invariant h (z3 l) (n' l) (by rw [z2]; exact s.2.1 i) (fun u => by
      rw [z2, ← q1, map_sum, map_sum, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (u : U ⧸ H)) _ _ fun g => by rw [← conjRep_mul₂, ← ro _ v (s.2.1 m), QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl)
    exact ⟨w, ⟨j, show restrictionToLayer h w ∈ W from k ▸ i⟩, k⟩
  replace a := fun l => a _ (z1 l)
  have fa (l) : Module.Finite ℂ_[p] (A (ψ * z l)) := Module.finite_of_finrank_eq_succ (a l).2.2
  have r1 (l) : finrank ℂ_[p] ((A (ψ * z l)).map (q ∘ₗ restrictionToLayer h)) = r := by
    have := finrank_map_add_finrank_inf_ker₂ (A (ψ * z l)) (q ∘ₗ restrictionToLayer h)
    rw [show A (ψ * z l) ⊓ _ = TwistedCoboundaries (ψ * z l) from le_antisymm (fun v m => mem_coboundaries_of_restriction_mem h (z3 l) (n' l) ((a l).2.1 m.1) (by rw [z2]; exact (q0 _).1 m.2))
      (le_inf (a l).1 ((Submodule.span_singleton_le_iff_mem _ _).2 ((q0 _).2 (bz l)))), finrank_coboundaries_eq_one (fun e => n (by rw [← z2 l, e]; rfl)), (a l).2.2] at this
    omega
  have i : iSupIndep fun l => (A (ψ * z l)).map (q ∘ₗ restrictionToLayer h) := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).2 fun s v m o l j => by
    choose! w w1 w2 using m
    replace w2 : ∀ l ∈ s, q (restrictionToLayer h (w l)) = v l := w2
    rw [← Finset.sum_congr rfl w2, ← map_sum, q0] at o
    have := (q0 _).2 (sum_mem fun (g : U ⧸ H) (_ : g ∈ Finset.univ) => rb (ψ * z l) g.out _ o)
    simp only [map_sum] at this
    have e (l') (k : l' ∈ s) : ∑ g : U ⧸ H, q (jR h (ψ * z l) g.out (restrictionToLayer h (w l'))) = (∑ g, (Units.coeHom _).comp (l / l') g) • v l' := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← w2 l' k, ← (q1 (jR h (ψ * z l') g.out (restrictionToLayer h (w l'))) (restrictionToLayer h (w l'))).2 (by rw [← z2 l']; exact mem_bc_iff_smul.2 ⟨w l' g.out, funext fun y => (sub_eq_of_eq_add' (cocycle_apply_conj₂ ((a l').2.1 (w1 l' k)) g.out (jj h y))).symm⟩), ← map_smul]
      have := rz (l / l') l' g (restrictionToLayer h (w l'))
      rw [div_mul_cancel] at this
      exact congrArg q this
    rw [Finset.sum_comm, Finset.sum_congr rfl e, Finset.sum_eq_single_of_mem l j fun l' _ k => by
      rw [sum_hom_units_eq_zero _ fun e => k (div_eq_one.1 (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g :))).symm, zero_smul]] at this
    simpa using this
  have e := finrank_map_add_finrank_inf_ker₂ (⨆ l, (A (ψ * z l)).map (restrictionToLayer h)) q
  rw [Submodule.map_iSup, show LinearMap.ker q = _ from Submodule.ext q0, inf_of_le_right (bl (a 1).1), b1] at e
  rw [iSup_congr fun l => (Submodule.map_comp (restrictionToLayer h) q (A (ψ * z l))).symm] at e
  have fr (l) : Free ℂ_[p] ((A (ψ * z l)).map (q ∘ₗ restrictionToLayer h)) := Free.of_divisionRing _ _
  have ff (l) : Module.Finite ℂ_[p] ((A (ψ * z l)).map (q ∘ₗ restrictionToLayer h)) := Module.Finite.map _ _
  rw [← e, Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj i.dfinsupp_lsum_injective, DFinsupp.linearEquivFunOnFintype.finrank_eq, finrank_pi_fintype]
  simp only [r1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, cd, smul_eq_mul, mul_comm r]
  rfl
end ProPGrothendieck.VirtuallySolubleAction
