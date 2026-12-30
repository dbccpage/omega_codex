import Gln.ArtinConjecture.AllFields.IwahoriLevel.HeckeAlgebra
import Gln.ArtinConjecture.AllFields.IwahoriLevel.SchwartzFramedFlags
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ChartModuleAtZeroLattices
open _root_.ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

omit [ProperSpace F] in
theorem le_units (hU : IsTame U) : U ≤ units F := fun u hu => hU.norm_eq u hu

omit [ProperSpace F] in
theorem isDeep_units (hU : IsDeep Λ U) : IsDeep Λ (units F) where
  nontrivial := hU.nontrivial
  norm_eq _ h := h
  mem _ h := IwahoriCompletions.norm_eq_one h
  root := hU.root.imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ k => ⟨le_units hU.toIsTame k.1, k.2⟩⟩

theorem hecke_one_comp_torus_comm (hU : IsTame U) (hU' : IsTame (units F)) (t : ι → Fˣ) :
    hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι (units F)) 1 ∘ₗ tor Λ U t = tor Λ (units F) t ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι (units F)) 1 := by
  have le := le_units hU
  unfold tor
  trans hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι (units F)) (diag t)
  · rw [IwahoriSchwartzHecke.hecke_comp_hecke (IwahoriSchwartzHecke.fin hU hU _) (IwahoriSchwartzHecke.fin hU hU' _) (IwahoriSchwartzHecke.fin hU hU' _), mul_one]
    · exact fun b hb => ⟨1, one_mem _, b, IwahoriSchwartzHecke.iwahori_mono le hb, by simp⟩
    · intro a ha b hb c hc e
      have k : (diag t)⁻¹ * a * diag t = c⁻¹ * b⁻¹ :=
        calc _ = (diag t)⁻¹ * (a * diag t * b * 1 * c) * c⁻¹ * b⁻¹ := by group
          _ = _ := by rw [← e]; group
      have m := (mem_iwahori_iff₇ hU').1 (k ▸ mul_mem (inv_mem hc) (inv_mem (IwahoriSchwartzHecke.iwahori_mono le hb)))
      refine (mem_iwahori_iff₇ hU).2 ⟨m.1, m.2.1, fun i => ?_⟩
      have := IwahoriSchwartzHecke.conj_apply t⁻¹ a i i
      rw [map_inv, inv_inv, div_self (Units.ne_zero _), one_mul] at this
      rw [this]
      exact ((mem_iwahori_iff₇ hU).1 ha).2.2 i
  · rw [IwahoriSchwartzHecke.hecke_comp_hecke (IwahoriSchwartzHecke.fin hU hU' _) (IwahoriSchwartzHecke.fin hU' hU' _) (IwahoriSchwartzHecke.fin hU hU' _), one_mul]
    · intro b hb
      obtain ⟨c, hc, s, hs, -, rfl⟩ := IwahoriSchwartzHecke.exists_mul_diag hU' U hb
      refine ⟨c, hc, diag s, IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU' hs, ?_⟩
      rw [one_mul, one_mul, mul_assoc, mul_assoc, ← map_mul, mul_comm, map_mul]
    · exact fun a ha _ _ _ _ _ => by simpa using IwahoriSchwartzHecke.iwahori_mono le ha

theorem tor_single (hU : IsTame U) {t : ι → Fˣ} (ht : ∀ i, t i ∈ units F) (g : GL ι F) :
    tor Λ U t (Finsupp.single (g : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1) = Finsupp.single ((g * diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1 := by
  have : MulAction.orbit (iwahoriSubgroupWithDiagonal ι U) (diag t : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = {((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    change ((a * diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) = ((diag t : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U)
    refine (QuotientGroup.eq.2 ?_).symm
    obtain ⟨h1, h2, h3⟩ := (mem_iwahori_iff₇ hU).1 ha
    have n (i : ι) : ‖(t i : F)‖ = 1 := ht i
    have e (i j : ι) : ((diag t)⁻¹ * (a * diag t)).val i j = ((t⁻¹) i : F) / (t⁻¹) j * a.val i j := by
      rw [← IwahoriSchwartzHecke.conj_apply, map_inv, inv_inv, mul_assoc]
    refine (mem_iwahori_iff₇ hU).2 ⟨fun i j => ?_, fun i j l => ?_, fun i => ?_⟩
    · rw [e, norm_mul]; simpa [n] using h1 i j
    · rw [e, norm_mul]; simpa [n] using h2 i j l
    · rw [e, div_self (Units.ne_zero _), one_mul]; exact h3 i
  rw [tor, hecke_single₂, this, finsum_mem_singleton, MulAction.Quotient.smul_mk, smul_eq_mul]

theorem mem_of_swaps {N : ℕ} (H : Subgroup (GL (Fin N) F))
    (h : ∀ i j : Fin N, i ⋖ j → perm (Equiv.swap i j) ∈ H) (w : Equiv.Perm (Fin N)) : perm w ∈ H := by
  cases N with
  | zero => rw [Subsingleton.elim w 1, map_one]; exact one_mem H
  | succ n =>
    have : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ (H.comap perm).toSubmonoid :=
      Submonoid.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact h _ _ (Fin.covBy_iff.2 (by simp)))
    rw [Equiv.Perm.mclosure_swap_castSucc_succ] at this
    exact this (Submonoid.mem_top w)

theorem maxCompact_le {N : ℕ} (hU : IsTame (units F)) (H : Subgroup (GL (Fin N) F)) (h1 : iwahoriSubgroupWithDiagonal (Fin N) (units F) ≤ H)
    (h : ∀ i j : Fin N, i ⋖ j → perm (Equiv.swap i j) ∈ H) : maxCompact (Fin N) F ≤ H := by
  intro k hk
  obtain ⟨a, ha, _, ⟨t, w, rfl⟩, b, hb, rfl⟩ := bruhat hU k
  have m := (mul_mem_cancel_left (iwahori_le_maxCompact hU ha)).1 ((mul_mem_cancel_right (iwahori_le_maxCompact hU hb)).1 hk)
  have p (w : Equiv.Perm (Fin N)) : perm w ∈ maxCompact (Fin N) F := Subgroup.subset_closure fun i j => by
    rw [← map_inv, IwahoriSchwartzHecke.perm_val, IwahoriSchwartzHecke.perm_val]; split_ifs <;> simp
  have d := (mul_mem_cancel_right (p w)).1 m
  refine mul_mem (mul_mem (h1 ha) (mul_mem (h1 (IwahoriSchwartzHecke.diag_mem_iwahori_of_isTame hU fun i => ?_)) (mem_of_swaps H h w))) (h1 hb)
  obtain ⟨x, y⟩ := mem_maxCompact.1 d i i
  rw [IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_eq] at x
  rw [← map_inv, IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply_eq, Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv] at y
  exact x.antisymm ((inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 y)

theorem vertex {N : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (hU : IsDeep Λ U) (two : IsUnit (2 : Λ))
    (ψ : (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ) →ₗ[Λ] M) (ht : ∀ t, (∀ i, t i ∈ units F) → ψ ∘ₗ tor Λ U t = ψ)
    (hw : ∀ w, ψ ∘ₗ weyl Λ U w = ψ) {k : GL (Fin N) F} (hk' : k ∈ maxCompact (Fin N) F) :
    ψ (Finsupp.single (k : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1) = ψ (Finsupp.single ((1 : GL (Fin N) F) : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1) := by
  have tame := hU.toIsTame
  have hD := isDeep_units hU
  let v (g : GL (Fin N) F) : M := ψ (Finsupp.single (g : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1)
  have v1 (g a : GL (Fin N) F) (ha : a ∈ iwahoriSubgroupWithDiagonal (Fin N) (units F)) : v (g * a) = v g := by
    obtain ⟨c, hc, t, u, -, rfl⟩ := IwahoriSchwartzHecke.exists_mul_diag hD.toIsTame U ha
    have := LinearMap.congr_fun (ht t u) (Finsupp.single ((g * c : GL (Fin N) F) : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1)
    rw [LinearMap.comp_apply, tor_single tame u, QuotientGroup.mk_mul_of_mem g hc, mul_assoc] at this
    exact this
  let ψ' : (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) (units F) →₀ Λ) →ₗ[Λ] M := Finsupp.linearCombination Λ fun y => v y.out
  let π : (GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U →₀ Λ) →ₗ[Λ] GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) (units F) →₀ Λ := hk Λ _ _ 1
  have π1 (g : GL (Fin N) F) : π (Finsupp.single (g : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) U) 1) = Finsupp.single (g : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) (units F)) 1 :=
    hecke_single_of_le_of_mem (IwahoriSchwartzHecke.iwahori_mono (le_units tame)) (one_mem _) g 1
  have e1 (g : GL (Fin N) F) : ψ' (Finsupp.single (g : GL (Fin N) F ⧸ iwahoriSubgroupWithDiagonal (Fin N) (units F)) 1) = v g := by
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroupWithDiagonal (Fin N) (units F)) g
    simp only [ψ', Finsupp.linearCombination_single, one_smul]
    rw [e, v1 g a a.2]
  have eψ : ψ' ∘ₗ π = ψ := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    induction x using QuotientGroup.induction_on with | H x =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, π1, e1]
    rfl
  have w' (w : Equiv.Perm (Fin N)) : ψ' ∘ₗ weyl Λ (units F) w = ψ' := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    induction x using QuotientGroup.induction_on with | H x =>
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [← π1, ← LinearMap.comp_apply (weyl Λ (units F) w), weyl_comp_hecke_one hU hD (.inr (le_units tame)) w,
      LinearMap.comp_apply, ← LinearMap.comp_apply ψ', eψ, ← LinearMap.comp_apply ψ, hw, ← eψ, LinearMap.comp_apply]
  let H : Subgroup (GL (Fin N) F) :=
    { carrier := {k | ∀ g, v (g * k) = v g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun a b g => by rw [← mul_assoc, b, a]
      inv_mem' := fun {k} h g => by rw [← h (g * k⁻¹), inv_mul_cancel_right] }
  have := maxCompact_le hD.toIsTame H (fun a ha g => v1 g a ha) (fun i j l g => by
    have := congrArg ψ' (ApartmentLocalization.panel_sum_eq_of_chamber (Λ := Λ) hD.toIsTame l g)
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at this
    simp only [← LinearMap.comp_apply ψ', w', e1, ← two_smul Λ] at this
    exact two.smul_left_cancel.1 this) hk' 1
  rwa [one_mul] at this

theorem down_eq (hU : IsDeep Λ U) : down (ι := ι) Λ U = down Λ (units F) ∘ₗ hk Λ (iwahoriSubgroupWithDiagonal ι U) (iwahoriSubgroupWithDiagonal ι (units F)) 1 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using QuotientGroup.induction_on with | H x =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [down_single hU.toIsTame, hecke_single_of_le_of_mem (IwahoriSchwartzHecke.iwahori_mono (le_units hU.toIsTame)) (one_mem _) x 1,
    down_single (isDeep_units hU).toIsTame]

theorem down_weyl_lev (hU : IsDeep Λ U) (w : Equiv.Perm ι) : down Λ U ∘ₗ weyl Λ U w = down Λ U := by
  rw [down_eq hU, LinearMap.comp_assoc, ← weyl_comp_hecke_one hU (isDeep_units hU) (.inr (le_units hU.toIsTame)),
    ← LinearMap.comp_assoc, down_weyl (isDeep_units hU)]

set_option maxHeartbeats 800000 in
theorem down_sym (hU : IsDeep Λ U) {ϖ : Fˣ} (hϖ : IsUniformizer ϖ) (I : Finset ι) :
    down Λ U ((∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card, tor Λ U (onSet ϖ I'))
        (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U) 1)) =
      hk Λ (maxCompact ι F) (maxCompact ι F) (diag (onSet ϖ I)) (Finsupp.single ((1 : GL ι F) : GL ι F ⧸ maxCompact ι F) 1) := by
  have hD := isDeep_units hU
  have tame := hU.toIsTame
  let π : (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) →ₗ[Λ] GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F) →₀ Λ := hk Λ _ _ 1
  let T : Module.End Λ (GL ι F ⧸ iwahoriSubgroupWithDiagonal ι (units F) →₀ Λ) :=
    ∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card, tor Λ (units F) (onSet ϖ I')
  let H := hk Λ (maxCompact ι F) (maxCompact ι F) (diag (onSet ϖ I))
  have dd (f : GL ι F ⧸ iwahoriSubgroupWithDiagonal ι U →₀ Λ) : down Λ U f = down Λ (units F) (π f) := by
    exact LinearMap.congr_fun (down_eq hU) f
  have comm (w : Equiv.Perm ι) : T * weyl Λ (units F) w = weyl Λ (units F) w * T := by
    simp only [T, Finset.sum_mul, Finset.mul_sum, tor_mul_weyl hD]
    refine Finset.sum_equiv w.symm.finsetCongr (by simp) fun J _ => ?_
    congr 2
    funext k
    simp [onSet, Finset.mem_map_equiv]
  have key : down Λ (units F) ∘ₗ T = H ∘ₗ down Λ (units F) := by
    have c : T * (up Λ (units F) ∘ₗ down Λ (units F)) = (up Λ (units F) ∘ₗ down Λ (units F)) * T := by
      rw [up_down hD, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w _ => comm w
    have e : up Λ (units F) ∘ₗ H = T ∘ₗ up Λ (units F) := satake_hecke_eq_esymm hD hϖ I
    refine LinearMap.ext fun f => Finsupp.ext fun x => QuotientGroup.induction_on x fun x => ?_
    rw [← up_apply hD.toIsTame, ← up_apply hD.toIsTame]
    refine DFunLike.congr_fun (?_ : up Λ (units F) _ = up Λ (units F) _) _
    exact (LinearMap.congr_fun c f).symm.trans (LinearMap.congr_fun e (down Λ (units F) f)).symm
  have cT : π ∘ₗ (∑ I' ∈ (Finset.univ : Finset ι).powersetCard I.card, tor Λ U (onSet ϖ I')) = T ∘ₗ π := by
    refine LinearMap.ext fun f => ?_
    simp only [T, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have := LinearMap.congr_fun (hecke_one_comp_torus_comm (Λ := Λ) tame hD.toIsTame (onSet ϖ J)) f
    rwa [LinearMap.comp_apply, LinearMap.comp_apply] at this
  rw [dd, ← LinearMap.comp_apply π, cT, LinearMap.comp_apply, ← LinearMap.comp_apply (down Λ (units F)), key,
    LinearMap.comp_apply, ← dd, down_single tame]

end ArtinAllFieldsProofs.ChartModuleAtZeroLattices
