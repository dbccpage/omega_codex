import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.ElementaryAbelian

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem graphShape_all (hF : FlowExistence) : ForAllGraphQuotients fun p _ _ _ A G Z q r => ∀ m : ℕ, IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A G Z q r p → Nat.card G = p ^ m → Z.eu = m - 2 →
    ((∀ η, ¬ Z.Br (r η) → ∃ γ ∈ G, γ ≠ 1 ∧ A.H γ η = η) ∧ ∀ v, p ^ (2 * Z.g (q v)) ≤ {γ ∈ G | A.V γ v = v}.ncard) ∧ GenusWeightedGraph.S2 A G Z r := by
  intro p Y Γ _ _ A G Z q r hp hp2 _ hY hC m hE ⟨x, hx1, hx2, hx3⟩ hm he
  have := Fact.mk hp
  obtain ⟨W, _, _, ⟨e⟩⟩ := exists_zmod_module_of_elementaryAbelian p G hE
  have : Finite W := Finite.of_equiv G (e.toEquiv.symm.trans Multiplicative.toAdd)
  have : FiniteDimensional (ZMod p) W := Module.Finite.of_finite
  have hZ : Z.IsConnectedGraph := by
    refine ⟨hY.1.map q, fun φ h v w => ?_⟩
    obtain ⟨v, rfl⟩ := hC.sq.1 v
    obtain ⟨w, rfl⟩ := hC.sq.1 w
    refine hY.2 (fun v => φ (q v)) (fun η h0 => ?_) v w
    have := h (r η)
    rw [(hC.s η).2, (hC.s η).1, (hC.s _).1] at this
    exact this h0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  have hcard : ∀ S : Submodule (ZMod p) W, Nat.card S = p ^ Module.finrank (ZMod p) S := by
    intro S; rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hW : Module.finrank (ZMod p) W = m := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := W)
    rw [Nat.card_zmod, Nat.card_congr (Multiplicative.ofAdd.trans e.toEquiv), hm] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  let ρ : W → Γ := fun a => e (Multiplicative.ofAdd a)
  let l : G → W := fun γ => (e.symm γ).toAdd
  have hρl : ∀ γ, ρ (l γ) = γ := fun γ => by simp [ρ, l]
  have hρG : ∀ a, ρ a ∈ G := fun a => (e _).2
  have hρi : ρ.Injective := fun a b h => Multiplicative.ofAdd.injective (e.injective (Subtype.ext h))
  have hρa : ∀ a b, ρ (a + b) = ρ a * ρ b := fun a b => by simp [ρ]
  let t : W → Y.V → Y.V := fun a v => A.V (ρ a) v
  have hta : ∀ a b v, t (a + b) v = t a (t b v) := fun a b v => by simp [t, hρa]
  have ht0 : ∀ v, t 0 v = v := fun v => by simp [t, ρ]
  have hq : ∀ v w, q v = q w ↔ ∃ a, t a v = w := by
    intro v w
    rw [hC.sq.2]
    exact ⟨fun ⟨γ, h1, h⟩ => ⟨l ⟨γ, h1⟩, by simp only [t, hρl]; exact h⟩, fun ⟨a, h⟩ => ⟨_, hρG a, h⟩⟩
  let St : Y.V → Submodule (ZMod p) W := fun v => AddSubgroup.toZModSubmodule p
    { carrier := {a | t a v = v}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [hta, hb, ha]
      zero_mem' := ht0 v
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        conv_lhs => rw [← ha, ← hta, neg_add_cancel, ht0] }
  have hSt : ∀ v a, a ∈ St v ↔ t a v = v := fun _ _ => Iff.rfl
  have hStq : ∀ v w, q v = q w → St v ≤ St w := by
    intro v w h a ha
    obtain ⟨b, rfl⟩ := (hq v w).1 h
    rw [hSt] at ha ⊢
    rw [← hta, add_comm, hta, ha]
  have hStc : ∀ v, {γ ∈ G | A.V γ v = v}.ncard = p ^ Module.finrank (ZMod p) (St v) := by
    intro v
    rw [← hcard, ← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hρi]
    congr 1
    ext γ
    exact ⟨fun ⟨h1, h⟩ => ⟨l ⟨γ, h1⟩, by simp only [SetLike.mem_coe, hSt, t, hρl]; exact h, hρl _⟩, by rintro ⟨a, h, rfl⟩; exact ⟨hρG a, h⟩⟩
  let σ := Function.surjInv hC.sq.1
  have hσ : ∀ w, q (σ w) = w := Function.surjInv_eq _
  choose g hg using fun v => (hq _ _).1 (hσ (q v))
  let I := Submodule.span (ZMod p) (Set.range fun θ => l (x θ))
  have hxH : ∀ η, A.H (x (r η)) η = η := fun η => (hx1 η _).1 (Subgroup.mem_zpowers _)
  have k1 := graphShape_core (K := ZMod p) hF Z hZ (fun θ => l (x θ)) (fun θ => by
    obtain ⟨η, rfl⟩ := hC.sr.1 θ
    have h1 := hxH (Y.ι η)
    rw [← A.ι] at h1
    have h2 := congrArg Y.ι h1
    rw [(Y.inv _).1, (Y.inv _).1] at h2
    obtain ⟨k, hk⟩ := (hx1 η _).2 h2
    refine ⟨k, ?_⟩
    rw [(hC.s η).2, ← hk, Int.cast_smul_eq_zsmul]
    simp [l]) (fun w => by
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun χ => ?_
    have := congrArg Multiplicative.toAdd (hx2 ((AddMonoidHom.toMultiplicative χ.toAddMonoidHom).comp e.symm.toMonoidHom) w)
    rw [toAdd_prod] at this
    rw [map_sum]
    exact this)
  have k2 := finrank_le_finrank_add_finrank_flowSpace hF h2 Y Z hY q r hC.sr.1 hC.s t (fun a v => ((hq _ _).2 ⟨a, rfl⟩).symm) (fun η η' h => by
    obtain ⟨γ, h1, rfl⟩ := (hC.sr.2 _ _).1 h
    refine ⟨l ⟨γ, h1⟩, ?_, ?_⟩ <;> simp only [t, hρl, A.ι, A.s])
    (I ⊔ Finset.univ.sup fun w => St (σ w)) g (fun a v => by
    refine Submodule.mem_sup_right (Finset.le_sup (f := fun w => St (σ w)) (Finset.mem_univ (q v)) ?_)
    have h1 := hg (t a v)
    rw [← (hq _ _).2 ⟨a, rfl⟩] at h1
    rw [hSt, show g (t a v) - a - g v = -(g v) + (-a + g (t a v)) by abel, hta, hta, h1, ← hta (-a), neg_add_cancel, ht0]
    conv_lhs => congr; rfl; rw [← hg v]
    rw [← hta, neg_add_cancel, ht0])
  have k3 := finrank_sup_le_add_sum I (fun w => St (σ w)) (fun w => min (2 * Z.g w) (Module.finrank (ZMod p) (St (σ w)))) (fun w => by
    have h1 := hx3 (σ w)
    rw [hStc, hσ] at h1
    have h2 : Nat.card (Subgroup.closure (x '' {θ | Z.s θ = w})) ≤ Nat.card (St (σ w) ⊓ I : Submodule (ZMod p) W) := by
      have h3 : ∀ γ ∈ Subgroup.closure (x '' {θ | Z.s θ = w}), l γ ∈ St (σ w) ⊓ I := by
        intro γ h
        induction h using Subgroup.closure_induction with
        | mem γ h =>
          obtain ⟨θ, h, rfl⟩ := h
          obtain ⟨η, rfl⟩ := hC.sr.1 θ
          refine ⟨hStq (Y.s η) _ (by rw [hσ, ← (hC.s η).1]; exact h) ?_, Submodule.subset_span ⟨_, rfl⟩⟩
          simp only [hSt, t, hρl]
          rw [← A.s, hxH]
        | one => simpa [l] using Submodule.zero_mem _
        | mul a b _ _ ha hb => simpa only [l, map_mul, toAdd_mul] using Submodule.add_mem _ ha hb
        | inv a _ ha => simpa only [l, map_inv, toAdd_inv] using Submodule.neg_mem _ ha
      refine Nat.card_le_card_of_injective (fun γ => ⟨l γ, h3 γ γ.2⟩) fun a b h => ?_
      have := congrArg (fun z => ρ z.1) h
      simp only [hρl] at this
      exact Subtype.ext (Subtype.ext this)
    rw [hcard] at h2
    have h4 := h1.trans (Nat.mul_le_mul_left _ h2)
    rw [← pow_add, Nat.pow_le_pow_iff_right hp.one_lt] at h4
    omega) Finset.univ
  have k4 := (hF Z (ZMod p)).2.2 hZ
  rw [eu_eq_two_mul_sum_genus_sub_card] at he
  have k5 : ∀ w ∈ Finset.univ, min (2 * Z.g w) (Module.finrank (ZMod p) (St (σ w))) ≤ 2 * Z.g w := fun _ _ => min_le_left _ _
  have k6 := Finset.sum_le_sum k5
  have k7 : ((∑ w, 2 * Z.g w : ℕ) : ℤ) = 2 * ∑ v, (Z.g v : ℤ) := by push_cast; rw [Finset.mul_sum]
  have k8 := k1.1
  change Module.finrank (ZMod p) I ≤ _ at k8
  have k9 := k1.2 (by change _ ≤ Module.finrank (ZMod p) I; omega)
  have k10 := (Finset.sum_eq_sum_iff_of_le k5).1 (by omega)
  have hl0 : ∀ γ, l γ = 0 ↔ γ = 1 := fun γ => by simp [l]
  refine ⟨⟨fun η h => ⟨x (r η), (x _).2, fun h0 => h ((k9 _).2 ((hl0 _).2 (Subtype.ext h0))), hxH η⟩, fun v => ?_⟩, fun η h γ h1 h3 => ?_⟩
  · rw [hStc]
    refine Nat.pow_le_pow_right hp.pos ?_
    have := k10 (q v) (Finset.mem_univ _)
    have := Submodule.finrank_mono (hStq (σ (q v)) v (hσ _))
    omega
  · have := (hx1 η ⟨γ, h1⟩).2 h3
    rw [(hl0 _).1 ((k9 _).1 h), Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at this
    exact congrArg Subtype.val this

theorem nonBridge_stabilized_and_pow_le_card_stabilizer : FlowExistence → ForAllGraphQuotients fun p _ _ _ A G Z q r => ∀ m : ℕ, IsElementaryAbelianQuotient p ⊥ G → GenusWeightedGraph.Km A G Z q r p → Nat.card G = p ^ m → Z.eu = m - 2 → (∀ η, ¬ Z.Br (r η) → ∃ γ ∈ G, γ ≠ 1 ∧ A.H γ η = η) ∧ ∀ v, p ^ (2 * Z.g (q v)) ≤ {γ ∈ G | A.V γ v = v}.ncard :=
  fun hF p Y Γ _ _ A G Z q r hp hp2 hΓ hY hC m hE hK hm he => (graphShape_all hF p Y Γ A G Z q r hp hp2 hΓ hY hC m hE hK hm he).1

theorem sharpCount_of_flowExistence_cov : FlowExistence → CoveringStatement₂ → SharpCount := by
  intro hF _ p Y Γ _ _ A G Z q r hp hp2 hΓ hY hC m hE hK hm he
  obtain ⟨⟨h1, h2⟩, h3⟩ := graphShape_all hF p Y Γ A G Z q r hp hp2 hΓ hY hC m hE hK hm he
  refine ⟨fun v h => ?_, h3⟩
  rcases h with h | ⟨θ, h, hb⟩
  · have h4 := (Nat.one_lt_pow (by omega) hp.one_lt).trans_le (h2 v)
    obtain ⟨γ, h5, h6⟩ := Set.exists_ne_of_one_lt_ncard h4 1
    exact ⟨γ, h5.1, h6, h5.2⟩
  · obtain ⟨η, rfl⟩ := hC.sr.1 θ
    rw [(hC.s η).1] at h
    obtain ⟨δ, hδ, rfl⟩ := (hC.sq.2 _ _).1 h
    rw [(hC.sr.2 η _).2 ⟨δ, hδ, rfl⟩] at hb
    obtain ⟨γ, h4, h5, h6⟩ := h1 _ hb
    exact ⟨γ, h4, h5, by rw [← A.s, ← A.s, h6]⟩

end ProPGrothendieck.NodalCurveReduction
