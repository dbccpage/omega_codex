import Gln.AnabelianGeometry.SectionConjecture.MovingPointSpecialisation.ReducedCurve

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical Cardinal
namespace MovingPointSpecialisation

theorem exists_aut {F L T : Type} [Field F] [Field L] [Field T] [Algebra F L] [Normal F L] (u v : L →+* T)
    (h : ∀ a, v (algebraMap F L a) = u (algebraMap F L a)) : ∃ τ : L ≃ₐ[F] L, ∀ y, u (τ y) = v y := by
  let : Algebra L T := u.toAlgebra
  let : Algebra F T := (u.comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : L →ₐ[F] T := ⟨v, h⟩
  exact ⟨φ.restrictNormal' L, fun y => φ.restrictNormal_commutes L y⟩

theorem ext_of_top {Λ T : Type} [Field Λ] [Field T] [Algebra Λ T] {s : Set T} (hs : IntermediateField.adjoin Λ s = ⊤) (f g : T →+* T)
    (h1 : ∀ b, f (algebraMap Λ T b) = g (algebraMap Λ T b)) (h2 : ∀ y ∈ s, f y = g y) (y : T) : f y = g y := by
  have hy : y ∈ IntermediateField.adjoin Λ s := hs ▸ IntermediateField.mem_top
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy => exact h2 y hy
  | algebraMap b => exact h1 b
  | add _ _ _ _ a b => rw [map_add, map_add, a, b]
  | inv _ _ a => rw [map_inv₀, map_inv₀, a]
  | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]

end MovingPointSpecialisation
open MovingPointSpecialisation

theorem sp (hRR : RiemannRochStatement) (hR3 : R3) (hG : G) (hB : B) (hRE : RiemannExistenceStatement) (hQ : Q) (hU : U) (hC : ConstExt) (hI : I1) : GrothendieckSpecialisation := by
  intro k F Ω F₁ L Λ F₂ T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i₁ i₂ z η x hΩ hΛ hF h₁ h₂ hA hk hx hL hT
  obtain ⟨κ, _, ρ, j, hρ, hW, hj⟩ := resid z
  have : IsAlgClosed κ := isAlgClosed_of_onto hρ
  obtain ⟨c, hc⟩ := hom_of_top (R := pull ρ (algebraMap k Ω) (RingHom.id κ)) (top_le_iff.1 fun a _ => by
    change algebraMap k Ω a ∈ ρ.W
    rw [hW]; exact (hk a).1)
  let : Algebra k κ := c.toAlgebra
  let : Algebra κ Λ := j.toAlgebra
  have hc' (a : k) : ρ.Sends (algebraMap k Ω a) (algebraMap k κ a) := by
    obtain ⟨_, h1, h2⟩ := pull_sends.1 (hc a); exact (show _ = c a from h2) ▸ h1
  have : IsScalarTower k κ Λ := IsScalarTower.of_algebraMap_eq fun a => uniq (hk a) (hj _ _ (hc' a))
  have hz (a b) (h : z.Sends a b) : ∃ b', ρ.Sends a b' ∧ algebraMap κ Λ b' = b := by
    obtain ⟨b', hb⟩ := ex (R := ρ) (hW ▸ h.1)
    exact ⟨b', hb, uniq (hj _ _ hb) h⟩
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharZero Λ := charZero_of_injective_algebraMap (algebraMap k Λ).injective
  obtain ⟨F', _, _, R, i', t, h', hR, hg, hval⟩ := model hRR hG hF h₁ ρ hρ hc' η
  have hF' := (hC.curve k F κ F' i' hF h').1
  obtain ⟨x', hsp, -⟩ := hI.sp Ω κ F₁ F' ρ R _ _ η hg hval
  have htη : i₁ t ∈ η.1 := by
    obtain ⟨a, -, ha⟩ := hval
    simpa using add_mem (η.1.nonunits_subset ha) (η.2.mem a)
  obtain ⟨u, hu, hu'⟩ := middle hC hF h' h₂
  have hab := above hRR hC hF h₁ h' h₂ hu hu' hR hg.transcendental η x' x htη hsp fun a b b' h1 h2 => hx a b _ h1 (hj _ _ h2)
  have := hU.galois Ω F₁ L _ hL
  have := hU.galois Λ F₂ T _ hT
  obtain ⟨L', _, _, S, e₁, hS, hoff, hcusp⟩ := hR3 Ω κ F₁ F' L ρ R _ _ η x' trivial (hW ▸ hA) hg htη hsp
    (fun M _ => Nat.cast_ne_zero.2 Module.finrank_pos.ne') ((hU.off Ω F₁ L _ hg.curve).2 ⟨hL.some.toAlgHom⟩)
  have := hS.galois
  have hL' := isUnr hRR hRE hQ hU η x' hΩ ((Cardinal.mk_le_of_injective j.injective).trans hΛ) hg.curve hF' hg.genus hL hoff e₁ hS.cont.2
  obtain ⟨v, hv⟩ := hU.map κ F' L' Λ F₂ T _ _ u hL' hT fun w hw hn => by
    rw [or_iff_not_imp_left]
    refine fun h => ⟨⟨h, fun a => ?_⟩, fun h => hn (hab ▸ ⟨hw, h⟩)⟩
    rw [ValuationSubring.mem_comap, hu'.comm]
    exact hw.mem _
  have hv' (a : F') : v (algebraMap F' L' a) = algebraMap F₂ T (u a) := RingHom.congr_fun hv a
  let : Algebra κ L' := ((algebraMap F' L').comp (algebraMap κ F')).toAlgebra
  have : IsScalarTower κ F' L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hTc, e₂, he₂, hcomm, hcusp₂⟩ := hB κ F' L' Λ F₂ T {x'.1} u v hΛ hF' (Set.finite_singleton _) (by rintro _ rfl; exact x'.2) hu' hL'
    (hab ▸ hT) hv
  rw [hab] at hcusp₂
  let Z := pull S (RingHom.id L) v
  have hZ {y y'} : Z.Sends y y' ↔ ∃ s, S.Sends y s ∧ v s = y' := pull_sends
  have hZR (a b) (h : R.Sends a b) : Z.Sends (algebraMap F₁ L a) (algebraMap F₂ T (u b)) := hZ.2 ⟨_, hS.above.2 _ _ h, hv' b⟩
  have hZz (a b) (h : z.Sends a b) : Z.Sends (algebraMap Ω L a) (algebraMap Λ T b) := by
    obtain ⟨b', hb, rfl⟩ := hz a b h
    have := hZR _ _ (hg.above.2 _ _ hb)
    rwa [hu'.comm, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply Λ F₂ T] at this
  have hZF (a) : Z.Sends (algebraMap F₁ L (i₁ a)) (algebraMap F₂ T (i₂ a)) := hu a ▸ hZR _ _ (hR a)
  have hact (σ y y') (h : Z.Sends y y') : Z.Sends (σ y) ((e₁.trans e₂.symm) σ y') := by
    obtain ⟨s, hs, rfl⟩ := hZ.1 h
    exact hZ.2 ⟨_, hS.act σ _ _ hs, by rw [← hcomm]; simp⟩
  refine ⟨Z, e₁.trans e₂.symm, over_of hZz, hZF, ?_, hact, ?_, ?_⟩
  · exact (Continuous.homeoOfEquivCompactToT2 (f := e₂.toEquiv) he₂).symm.continuous.comp hS.cont.1
  · have h1 : Subgroup.map (e₁.trans e₂.symm).toMonoidHom = Subgroup.map e₂.symm.toMonoidHom ∘ Subgroup.map e₁.toMonoidHom := by
      funext I; exact (Subgroup.map_map I e₂.symm.toMonoidHom e₁.toMonoidHom).symm
    have h2 : Subgroup.map e₂.symm.toMonoidHom ∘ Subgroup.map e₂.toMonoidHom = id := by
      funext I; ext σ; simp
    rw [h1, Set.image_comp, hcusp, ← hcusp₂, ← Set.image_comp, h2, Set.image_id]
  intro a₀ g₀ g h₀ h hg₀ hh₀ hga hha hzz _
  let Z' := pull Z g.symm.toRingHom h.toRingHom
  have hZ' (y y') (hy : Z.Sends y y') : Z'.Sends (g y) (h y') := pull_sends.2 ⟨y', by simpa using hy, rfl⟩
  have hag := const_unique h₁ z ((algebraMap F₂ T).comp i₂) (fun n b hb =>
      ((hC.disjoint k F Λ F₂ i₂ (trdeg_one hF) hF.const h₂).1 n b hb).map' (IsScalarTower.toAlgHom Λ F₂ T).toLinearMap
        (LinearMap.ker_eq_bot.2 (algebraMap F₂ T).injective))
    (pull Z (algebraMap F₁ L) (RingHom.id T)) (pull Z' (algebraMap F₁ L) (RingHom.id T))
    (fun a b hab => pull_sends.2 ⟨_, by rw [← IsScalarTower.algebraMap_apply]; exact hZz a b hab, rfl⟩)
    (fun a b hab => pull_sends.2 ⟨algebraMap Λ T b, by
      obtain ⟨a, rfl⟩ := g₀.surjective a
      obtain ⟨b, rfl⟩ := h₀.surjective b
      rw [← IsScalarTower.algebraMap_apply, ← hg₀, ← hh₀]
      exact hZ' _ _ (hZz a b ((hzz a b).2 hab)), rfl⟩)
    (fun a => pull_sends.2 ⟨_, hZF a, rfl⟩)
    (fun a => pull_sends.2 ⟨_, by
      obtain ⟨a, rfl⟩ := a₀.surjective a
      rw [← hga, ← hha]
      exact hZ' _ _ (hZF a), rfl⟩)
  have hW' : Z'.W = S.W := hS.unique _ ((W_eq hag).trans hS.above.1)
  obtain ⟨v', hvv⟩ := factor hS.onto Z' hW'
  obtain ⟨τ, hτ⟩ := exists_aut (F := F') v v' fun b => by
    obtain ⟨a, ha⟩ := hg.onto b
    have h1 : R.Sends a.1 b := ⟨a.2, ha⟩
    obtain ⟨_, h2, h3⟩ := pull_sends.1 (hag _ _ (pull_sends.2 ⟨_, hZR _ _ h1, rfl⟩))
    exact (uniq (hvv _ _ (hS.above.2 _ _ h1)) h2).trans (h3.trans (hv' b).symm)
  have hδ (y y') (hy : Z.Sends y y') : Z.Sends (e₁.symm τ (g y)) (h y') := by
    have h1 := hZ' _ _ hy
    obtain ⟨s, hs⟩ := ex (R := S) (hW' ▸ h1.1)
    refine hZ.2 ⟨_, hS.act _ _ _ hs, ?_⟩
    rw [MulEquiv.apply_symm_apply, hτ]
    exact uniq (hvv _ _ hs) h1
  refine ⟨e₁.symm τ, hδ, fun σ σ' hσ => ext_of_top hTc.top (((e₁.trans e₂.symm) σ').toRingEquiv.toRingHom.comp h.toRingHom)
    (h.toRingHom.comp ((e₁.trans e₂.symm) σ).toRingEquiv.toRingHom) (fun b => ?_) ?_⟩
  · have h1 (γ : T ≃ₐ[F₂] T) (b : Λ) : γ (algebraMap Λ T b) = algebraMap Λ T b := by
      rw [IsScalarTower.algebraMap_apply Λ F₂ T, γ.commutes]
    change (e₁.trans e₂.symm) σ' (h _) = h ((e₁.trans e₂.symm) σ _)
    rw [h1, hh₀, h1]
  · rintro _ ⟨s, rfl⟩
    obtain ⟨y, hy⟩ := hS.onto s
    have h1 : Z.Sends y.1 (v s) := hZ.2 ⟨s, ⟨y.2, hy⟩, rfl⟩
    have h2 := hact σ' _ _ (hδ _ _ h1)
    rw [hσ] at h2
    exact uniq h2 (hδ _ _ (hact σ _ _ h1))

end SectionsAndComplements.FunctionField₂
