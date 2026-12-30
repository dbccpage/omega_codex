import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.EdgeGroups

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem annulusVanishing_of_harmonicCochains_of_edgeGroups (g : G0) (hL : LocalDegreeStatement) (hH : HarmonicModulo) (hG : EdgeLaw) : InertiaEigenfunctionBound := by
  intro K _ _ _ k _ _ _ O π hπ T B M Φ hT hE σ ν θ d o l x i
  obtain ⟨nrm, -, g1, -, reg, chr, cnt, -⟩ := g
  have ρ0 : ∀ j, T.ρ j ≠ 0 := fun j => (hT.ne j).1
  have c1 := (cnt K k O π hπ T B M Φ hT hE).1
  let E := {ε : Φ.GaussFamilyDirection // CoordinatisedFunctionField.xp ε.2 = none ∧ Φ.i ε.1 ≠ T.o}
  have : Finite E := ((finite_setOf_xp_mem Φ nrm (Set.finite_singleton none)).subset fun ε (h : _ ∧ Φ.i ε.1 ≠ T.o) => h.1).to_subtype
  let : Fintype E := Fintype.ofFinite E
  choose pr p1 p2 using fun ε : E => exists_partner_ne_of_annulus Φ nrm reg chr hπ hT hE (δ := ε.1) ⟨_, ε.2.2, by unfold Fa.dw; rw [ε.2.1]⟩
  have p3 : ∀ ε, CoordinatisedFunctionField.xp (pr ε).2 ≠ none ∧ Φ.i (pr ε).1 = T.pa (Φ.i ε.1.1) := fun ε => by
    rcases ends_of_region_of_rd_eq hT.sb (p2 ε).1 with a | ⟨-, a | a⟩
    · exact absurd (c1 _ _ a (p2 ε)).symm (p1 ε)
    · exact a.2
    · exact absurd ε.2.1 a.2.1
  have p4 : Function.Injective pr := fun ε ε' h => Subtype.ext (direction_partner_unique Φ cnt hπ hT hE (p1 ε).symm (p2 ε).symm (h ▸ (p1 ε').symm) (h ▸ (p2 ε').symm))
  have p5 : ∀ δ, IsAnnulusDirection π T (Φ.dw δ) → ∃ ε : E, ε.1 = δ ∨ pr ε = δ := fun δ h => by
    obtain ⟨ε, a, b⟩ := exists_partner_ne_of_annulus Φ nrm reg chr hπ hT hE h
    have no : ∀ ζ : Φ.GaussFamilyDirection, Φ.dw ζ = Φ.dw δ → CoordinatisedFunctionField.xp ζ.2 = none → Φ.i ζ.1 ≠ T.o := fun ζ e n c => by
      obtain ⟨j, hj, e'⟩ := h
      rw [← e, Fa.dw, n, c] at e'
      exact hj (hT.sb _ _ e').symm
    rcases ends_of_region_of_rd_eq hT.sb b.1 with c | ⟨-, c | c⟩
    · exact absurd (c1 _ _ c b).symm a
    · exact ⟨⟨δ, c.1, no δ rfl c.1⟩, .inl rfl⟩
    · exact ⟨⟨ε, c.1, no ε b.1.symm c.1⟩, .inr (direction_partner_unique Φ cnt hπ hT hE (p1 _) (p2 _) a.symm b.symm)⟩
  obtain ⟨c, c0, hc⟩ := hH Φ.V E (fun ε => (pr ε).1) (fun ε => ε.1.1) (fun ε => (ν (T.ρ (Φ.i ε.1.1)) - ν (T.ρ (Φ.i (pr ε).1))) / CoordinatisedFunctionField.e ε.1.2) fun ε => by
    refine div_pos ?_ (by exact_mod_cast one_le_ramificationIndex ε.1.2)
    rw [(p3 ε).2, ← d.div (ρ0 _) (ρ0 _)]
    exact (d.pos _ (div_ne_zero (ρ0 _) (ρ0 _))).1 (hT.up _ ε.2.2).1
  refine ⟨c, c0, fun q f t δ q0 hf hq ht => ?_⟩
  have f0 : f ≠ 0 := fun e => by simp [e] at ht
  obtain ⟨s, rfl, hs⟩ : ∃ s : Φ.V → K, s δ.1 = t ∧ ∀ v, (Φ.R v).valuation (M.κ (s v) * f) = 1 := by
    choose s hs using fun v => (g1 K k O π hπ M T.I T.c T.ρ Φ ρ0).2.1 v f f0
    refine ⟨Function.update s δ.1 t, by simp, fun v => ?_⟩
    by_cases e : v = δ.1
    · subst e; simpa using ht
    · rw [Function.update_of_ne e]; exact hs v
  let A : Φ.GaussFamilyDirection → ℤ := fun ε => ord ε.2 (Φ.r ε.1 (M.κ (s ε.1) * f))
  have L : ∀ δ, (q : ℤ) ∣ ∑ᶠ ε ∈ {ε | Φ.AreEdgeDirections ε δ}, A ε := fun δ => by
    have := hL K k O π hπ T B M Φ hT hE f s δ hs
    refine this ▸ finsum_induction (fun z => (q : ℤ) ∣ z) (dvd_zero _) (fun _ _ => dvd_add) fun P => ?_
    rw [finsum_eq_if]; split_ifs
    exacts [hq P, dvd_zero _]
  have L1 : ∀ δ, ¬ IsAnnulusDirection π T (Φ.dw δ) → (q : ℤ) ∣ A δ := fun δ h => by
    have := L δ
    rwa [show {ε | Φ.AreEdgeDirections ε δ} = {δ} from Set.ext fun ε => ⟨fun a => partner_eq_self_of_not_annulus Φ cnt hπ hT hE h a.symm, fun a => a ▸ ed_refl Φ δ⟩, finsum_mem_singleton] at this
  have L2 : ∀ ε : E, (q : ℤ) ∣ A (pr ε) + A ε.1 := fun ε => by
    have := L ε.1
    rwa [show {ζ | Φ.AreEdgeDirections ζ ε.1} = {pr ε, ε.1} from Set.ext fun ζ => ⟨fun a => or_iff_not_imp_right.2 fun n => direction_partner_unique Φ cnt hπ hT hE n a.symm (p1 ε) (p2 ε),
      fun a => a.elim (fun a => a ▸ (p2 ε).symm) fun a => a ▸ ed_refl Φ _⟩, finsum_mem_pair (p1 ε)] at this
  have H := hc q (fun ε => A ε.1) (fun v => ν (s v)) (fun v => ?_) fun ε => by
    exact_mod_cast hG K k O π hπ T B M Φ hT hE σ ν θ d o (pr ε) ε.1 q f _ _ l x (i _) (p2 ε).symm ε.2.1 q0 hf hq (hs _) (hs _)
  · by_cases h : IsAnnulusDirection π T (Φ.dw δ)
    · obtain ⟨ε, rfl | rfl⟩ := p5 δ h
      · exact H ε
      · exact (dvd_add_left (H ε)).1 (mul_add c _ _ ▸ (L2 ε).mul_left c)
    · exact (L1 δ h).mul_left c
  · have e1 : ∑ᶠ P, ((A ⟨v, P⟩ : ℤ) : ZMod q) = 0 := by
      have := (Int.castAddHom (ZMod q)).map_finsum (f := fun P : (Φ.F v).FunctionFieldPlace => A ⟨v, P⟩) (finite_support_ord₂ (k := k) (Φ.r v (M.κ (s v) * f)))
      rw [show ∑ᶠ P : (Φ.F v).FunctionFieldPlace, A ⟨v, P⟩ = 0 from sum_ord (k := k) (Φ.r v (M.κ (s v) * f)), map_zero] at this
      exact this.symm
    rw [← finsum_mem_range (f := fun ζ : Φ.GaussFamilyDirection => ((A ζ : ℤ) : ZMod q)) (g := Sigma.mk v) sigma_mk_injective, finsum_mem_eq_sum_of_inter_support_eq _
      (t := (Finset.univ.filter fun ε : E => ε.1.1 = v).image Subtype.val ∪ (Finset.univ.filter fun ε : E => (pr ε).1 = v).image pr), Finset.sum_union,
      Finset.sum_image Subtype.val_injective.injOn, Finset.sum_image p4.injOn] at e1
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← e1]
      push_cast
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => (eq_neg_of_add_eq_zero_left ?_).symm
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (L2 ε)
    · rw [Finset.disjoint_left]
      intro ζ h1 h2
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 h2
      exact (p3 b).1 (e ▸ a.2.1)
    · refine Set.ext fun ζ => and_congr_left fun hz => ?_
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨P, rfl⟩
        obtain ⟨ε, e | e⟩ := p5 ⟨v, P⟩ (by_contra fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (L1 _ h)))
        exacts [.inl ⟨ε, congrArg Sigma.fst e, e⟩, .inr ⟨ε, congrArg Sigma.fst e, e⟩]
      · rintro (⟨ε, rfl, rfl⟩ | ⟨ε, rfl, rfl⟩) <;> exact ⟨_, rfl⟩
end ProPGrothendieck.CurveFamilyReduction
