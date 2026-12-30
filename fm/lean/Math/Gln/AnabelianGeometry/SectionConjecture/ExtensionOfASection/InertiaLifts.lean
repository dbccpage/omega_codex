import Gln.AnabelianGeometry.SectionConjecture.ExtensionOfASection.DiagonalPoint

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.SectionExtension₂
open scoped IntermediateField Classical Cardinal

variable {K F F₀ Φ L F₁ : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field F₀] [Algebra F F₀] [Algebra (AlgebraicClosure K) F₀]
  [Algebra F₀ (unr K F ∅)] [IsScalarTower F F₀ (unr K F ∅)] [Algebra (AlgebraicClosure K) (AlgebraicClosure F)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure F)] [Field Φ] [Algebra F Φ]
  [Field L] [Algebra Φ L] [Algebra F L] [IsScalarTower F Φ L] [Field F₁] [Algebra (AlgebraicClosure F) F₁] [Algebra Φ F₁] [Algebra F₁ L] [Algebra (AlgebraicClosure F) L]
  [IsScalarTower Φ F₁ L] [IsScalarTower (AlgebraicClosure F) F₁ L] [IsScalarTower F (AlgebraicClosure F) L]

theorem exists_liftΩ (τ : FundamentalGroupOutside K F ∅) : ∃ σ : Gal F, ∀ a : unr K F ∅, σ a = τ a :=
  exists_lift (F := F) (algebraMap (unr K F ∅) (AlgebraicClosure F)) ((algebraMap (unr K F ∅) (AlgebraicClosure F)).comp (τ : unr K F ∅ →+* unr K F ∅)) fun b =>
    ⟨algebraMap F _ b, rfl, congrArg Subtype.val (τ.commutes b)⟩

theorem exists_restr₀ (h₀ : IsConstExt K F (AlgebraicClosure K) F₀ (algebraMap F F₀)) (τ : FundamentalGroupOutside K F ∅) :
    ∃ a₀ : F₀ ≃ₐ[F] F₀, ∀ y, algebraMap F₀ (unr K F ∅) (a₀ y) = τ (algebraMap _ _ y) :=
  have := normal_of_constExt h₀
  exists_restr (F := F) _ ((τ : unr K F ∅ →+* unr K F ∅).comp (algebraMap F₀ _)) fun a => by
    change _ = τ _
    rw [← IsScalarTower.algebraMap_apply, τ.commutes]

theorem point_iff {ι : (AlgebraicClosure K) →ₐ[K] unr K F ∅} {s : Gal K →ₜ* FundamentalGroupOutside K F ∅} {k : Type} [Field k] [Algebra K k] {j : (AlgebraicClosure K) →ₐ[K] (AlgebraicClosure k)}
    {res : Gal k →ₜ* Gal K} {z : Red (unr K F ∅) (AlgebraicClosure k)} (h : IsPoint ι s j res z) (σ y y') :
    z.Sends y y' ↔ z.Sends (s (res σ) y) (σ y') := ⟨h.2 σ y y', fun h' => by
  have := h.2 σ⁻¹ _ _ h'
  rwa [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one] at this⟩

namespace Gen
variable {ι : (AlgebraicClosure K) →ₐ[K] unr K F ∅} {i : F →+* Φ} {z₀ : Red F₀ (AlgebraicClosure F)} {η : ValuationSubring Φ} {i₁ : F₀ →+* F₁} {ηb : Place (AlgebraicClosure F) F₁}
  (G : Gen ι i z₀ η L i₁ ηb)
  {ν : (L ≃ₐ[F₁] L) →ₜ* (L ≃ₐ[Φ] L)} (hν : ∀ δ y, ν δ y = δ y)
include G hν

theorem exists_conj (γ : L ≃ₐ[Φ] L) (σ : L ≃ₐ[F₁] L) : ∃ σ', ν σ' * γ = γ * ν σ := by
  obtain ⟨σ', h⟩ := (G.m.mem_range hν (γ * ν σ * γ⁻¹)).2 (by
    rw [map_mul, map_mul, (G.m.mem_range hν _).1 ⟨σ, rfl⟩, mul_one, map_inv, mul_inv_cancel])
  exact ⟨σ', by rw [h, inv_mul_cancel_right]⟩

theorem sp (hS : GrothendieckSpecialisation) {Λ F₂ T : Type} [Field Λ] [IsAlgClosed Λ] [Algebra (AlgebraicClosure K) Λ] [Field F₂] [Algebra Λ F₂] [Field T] [Algebra F₂ T]
    [Algebra Λ T] [IsScalarTower Λ F₂ T] (i₂ : F₀ →+* F₂) (z : Red (AlgebraicClosure F) Λ) (x : Place Λ F₂) (hΛ : #Λ ≤ 𝔠) (ce : IsConstExt (AlgebraicClosure K) F₀ Λ F₂ i₂)
    (hz : ∀ a : (AlgebraicClosure K), z.Sends (ι a) (algebraMap _ _ a))
    (hx : ∀ (a : F₀) b, z.Sends (algebraMap F₀ (unr K F ∅) a) b → i₂ a - algebraMap Λ F₂ b ∈ x.1.nonunits) (hT : IsUnr Λ F₂ {x.1} T) :
    ∃ (Z : Red L T) (e : (L ≃ₐ[F₁] L) ≃* (T ≃ₐ[F₂] T)), (∀ a, algebraMap F₁ L (i₁ a) ∈ Z.W) ∧ Continuous e ∧
      Subgroup.map e.toMonoidHom '' cusps {ηb.1} = cusps {x.1} ∧
      ∀ (a₀ : F₀ ≃ₐ[F] F₀) (ρ : Gal K) (τ : Gal F) (h₀ : Λ ≃+* Λ) (h : T ≃+* T),
        (∀ a : (AlgebraicClosure K), a₀ (algebraMap _ _ a) = algebraMap _ _ (ρ a)) → (∀ a, τ (ι a) = ι (ρ a)) →
        (∀ b, h (algebraMap Λ T b) = algebraMap Λ T (h₀ b)) → (∀ a, h (algebraMap F₂ T (i₂ a)) = algebraMap F₂ T (i₂ (a₀ a))) →
        (∀ b b', z.Sends b b' ↔ z.Sends (τ b) (h₀ b')) → (∀ a a', h (algebraMap F₂ T a) = algebraMap F₂ T a' → (a ∈ x.1 ↔ a' ∈ x.1)) →
        ∃ γ : L ≃ₐ[Φ] L, (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)) γ = τ ∧ (∀ y y', Z.Sends y y' → Z.Sends (γ y) (h y')) ∧
          ∀ σ, ∃ σ', ν σ' * γ = γ * ν σ ∧ ∀ y', e σ' (h y') = h (e σ y') := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := G.m.galois
  obtain ⟨Z, e, -, h1, h2, -, h3, h4⟩ := hS (AlgebraicClosure K) F₀ (AlgebraicClosure F) F₁ L Λ F₂ T i₁ i₂ z ηb x G.cardΩ hΛ G.curve₀ G.m.ce ce
    (arch G.curve _ fun a => by rw [IsScalarTower.algebraMap_apply K (AlgebraicClosure K) (AlgebraicClosure F), G.hΩ]; exact (hz _).1)
    (fun a => by rw [G.hΩ]; exact hz a) (fun a b b' hb hb' => hx a b' (G.eq_of_eta hb ▸ hb')) G.m.isUnramified_geometric hT
  refine ⟨Z, e, fun a => (h1 a).1, h2, h3, fun a₀ ρ τ h₀ h H1 H2 H3 H4 H5 H6 => ?_⟩
  obtain ⟨g, hg⟩ := constantProjection_surjective G.m.curve (IsScalarTower.toAlgHom F (AlgebraicClosure F) L) τ
  have hg' : ∀ b, g (algebraMap (AlgebraicClosure F) L b) = algebraMap (AlgebraicClosure F) L (τ b) := (constantProjection_eq_iff _ _ _).1 hg
  obtain ⟨δ, h5, h6⟩ := h4 a₀ τ g h₀ h hg' H3 (G.m.act G.h₀ g a₀ ρ H1 fun a => by rw [hg', G.hΩ, G.hΩ, H2]) H4 H5 H6
  refine ⟨ν δ * g, by rw [map_mul, (G.m.mem_range hν _).1 ⟨δ, rfl⟩, one_mul, hg], fun y y' hy => ?_, fun σ => ?_⟩
  · rw [AlgEquiv.mul_apply, hν]; exact h5 y y' hy
  · obtain ⟨σ', hσ⟩ := G.exists_conj hν (ν δ * g) σ
    refine ⟨σ', hσ, h6 σ σ' fun y => ?_⟩
    have h7 := congr($hσ y)
    simp only [AlgEquiv.mul_apply, hν] at h7
    exact h7

section
variable {e₂ : unr K F ∅ →+* L} (he : ∀ a : F₀, e₂ (algebraMap _ _ a) = algebraMap F₁ L (i₁ a))
  {r₂ : (L ≃ₐ[Φ] L) →ₜ* FundamentalGroupOutside K F ∅} (hr : ∀ γ a, e₂ (r₂ γ a) = γ (e₂ a))
include he hr

theorem lift_inertial (hS : GrothendieckSpecialisation) {w : ValuationSubring (AlgebraicClosure F)} (hw : IsPlace K w) {τ : Gal F} (hτ : Inertial w τ) :
    ∃ γ : L ≃ₐ[Φ] L, (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)) γ = τ ∧ r₂ γ = 1 ∧ ∀ σ, Commute (ν σ) γ := by
  have : Algebra.IsAlgebraic F₀ (unr K F ∅) := .tower_top (K := F) F₀
  obtain ⟨z, -, hz⟩ := exists_ofPlace G.curve ((unr K F ∅).val.restrictScalars K |>.comp ι) hw
  replace hz (y a) : z.Sends y a ↔ y - (ι a : (AlgebraicClosure F)) ∈ w.nonunits := hz y a
  let j : F₀ →+* (AlgebraicClosure F) := (algebraMap (unr K F ∅) (AlgebraicClosure F)).comp (algebraMap F₀ _)
  have hj (a : (AlgebraicClosure K)) : j (algebraMap _ _ a) = ι a := congrArg Subtype.val (G.hι a)
  let x : Place (AlgebraicClosure K) F₀ := ⟨w.comap j, fun h => hw.ne (eq_top_iff.2 fun y _ => mem_of_alg (F := F) w (RingHom.id _) (fun a => by
      have : algebraMap F F₀ a ∈ w.comap j := h ▸ ValuationSubring.mem_top _
      rwa [ValuationSubring.mem_comap, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply F F₀] at this) y),
    fun a => by rw [ValuationSubring.mem_comap, hj]; exact hw.ι_mem ((unr K F ∅).val.restrictScalars K |>.comp ι) a⟩
  have h0 (a : unr K F ∅) : τ a = a := (mem_unr_iff K F ∅ _).1 a.2 w τ hw (fun h => h) hτ
  obtain ⟨t, ht, -⟩ := G.curve₀.finite
  obtain ⟨Z, e, h1, -, -, h2⟩ := G.sp hν hS (T := unr (AlgebraicClosure K) F₀ {x.1}) (RingHom.id F₀) z x (card_alg G.card)
    ⟨fun _ => rfl, ⟨t, ht⟩, by simp⟩ (fun a => (hz _ _).2 (by simp)) (fun a b hb => by
      rw [comap_nonunits, map_sub, hj]; exact (hz _ _).1 hb) ⟨.refl⟩
  obtain ⟨γ, h3, h4, h5⟩ := h2 1 1 τ (.refl _) (.refl _) (fun _ => rfl) (fun a => h0 _) (fun _ => rfl) (fun _ => rfl)
    (fun b b' => by
      rw [hz, hz, ← Carries.nonunits (g := τ) hτ.1, map_sub, h0]; rfl)
    (fun a a' h => by rw [(algebraMap F₀ _).injective h])
  refine ⟨γ, h3, AlgEquiv.ext fun a => ?_, fun σ => ?_⟩
  · have h6 := mem_of_alg (F := F₀) Z.W e₂ fun a => he a ▸ h1 a
    refine eq_of_sub Z.W e₂ h6 ?_
    rw [hr]
    exact sends_sub (h4 _ _ ⟨h6 a, rfl⟩) ⟨h6 a, rfl⟩
  · obtain ⟨σ', h6, h7⟩ := h5 σ
    obtain rfl : σ' = σ := e.injective (AlgEquiv.ext h7)
    exact h6

theorem ker (hS : GrothendieckSpecialisation) (γ : L ≃ₐ[Φ] L) (hγ : ∀ a, γ (e₁ K F L a) = e₁ K F L a) :
    ∃ δ, r₂ (ν δ * γ) = 1 ∧ ∀ σ, Commute (ν σ) (ν δ * γ) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := G.m.galois
  let N : Subgroup (L ≃ₐ[Φ] L) := r₂.toMonoidHom.ker ⊓ Subgroup.centralizer (Set.range ν)
  have hN : IsClosed (N : Set (L ≃ₐ[Φ] L)) :=
    (isClosed_eq r₂.continuous continuous_const).inter (Set.isClosed_centralizer _)
  let H : ClosedSubgroup (Gal F) := ⟨N.map (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)).toMonoidHom, (hN.isCompact.image (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)).continuous).isClosed⟩
  have h1 : IntermediateField.fixedField H.1 ≤ unr K F ∅ := fun y hy => (mem_unr_iff K F ∅ y).2 fun w τ hw _ hτ => by
    obtain ⟨n, h1, h2, h3⟩ := G.lift_inertial hν he hr hS hw hτ
    exact hy ⟨τ, n, ⟨h2, by rintro _ ⟨σ, rfl⟩; exact h3 σ⟩, h1⟩
  have h2 : (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)) γ ∈ H.1 := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField H]
    exact fun y => (algebraMap (AlgebraicClosure F) L).injective ((ι_pr (IsScalarTower.toAlgHom F (AlgebraicClosure F) L) γ y).trans (hγ ⟨y, h1 y.2⟩))
  obtain ⟨n, hn, h3⟩ := h2
  replace h3 : (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)) n = (pr Φ (IsScalarTower.toAlgHom F (AlgebraicClosure F) L)) γ := h3
  obtain ⟨δ, hδ⟩ := (G.m.mem_range hν (n * γ⁻¹)).2 (by rw [map_mul, h3, map_inv, mul_inv_cancel])
  refine ⟨δ, ?_⟩
  rw [hδ, inv_mul_cancel_right]
  exact ⟨hn.1, fun σ => hn.2 _ ⟨σ, rfl⟩⟩
end

theorem loc (hS : GrothendieckSpecialisation) {s : Gal K →ₜ* FundamentalGroupOutside K F ∅} (hs : ∀ σ a, s σ (ι a) = ι (σ a))
    {k F' T F₂ : Type} [Field k] [Algebra K k] [Field F'] [Algebra k F'] [Algebra (AlgebraicClosure K) (AlgebraicClosure k)] [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k)]
    [Field T] [Algebra F' T] [Algebra k T] [IsScalarTower k F' T] [Field F₂] [Algebra (AlgebraicClosure k) F₂] [Algebra F' F₂] [Algebra F₂ T] [Algebra (AlgebraicClosure k) T]
    [IsScalarTower F' F₂ T] [IsScalarTower (AlgebraicClosure k) F₂ T] [IsScalarTower k (AlgebraicClosure k) T] {i' : F →+* F'} {z' : Red F₀ (AlgebraicClosure k)} {x : ValuationSubring F'}
    {i₂ : F₀ →+* F₂} {xb : Place (AlgebraicClosure k) F₂} (m : MarkedCurve₂ K i' z' x T i₂ xb) (hk : #k ≤ 𝔠) {res : Gal k →ₜ* Gal K}
    (hres : IsRes (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure k)) res) {z₁ : Red (unr K F ∅) (AlgebraicClosure k)} (hz : IsPoint ι s (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure k)) res z₁)
    (hz' : ∀ y y', z'.Sends y y' ↔ z₁.Sends (algebraMap _ _ y) y') :
    ∃ e : (L ≃ₐ[F₁] L) ≃* (T ≃ₐ[F₂] T), Continuous e ∧ Subgroup.map e.toMonoidHom '' cusps {ηb.1} = cusps {xb.1} ∧
      ∀ h : T ≃ₐ[F'] T, ∃ γ : L ≃ₐ[Φ] L, (∀ a, γ (e₁ K F L a) = e₁ K F L (s (res (pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) h)) a)) ∧
        ∀ σ, ∃ σ', ν σ' * γ = γ * ν σ ∧ ∀ y', e σ' (h y') = h (e σ y') := by
  obtain ⟨z, hz₁⟩ := exists_extend (E := (AlgebraicClosure F)) z₁
  replace hz₁ (a : unr K F ∅) (b) : z.Sends a b ↔ z₁.Sends a b := hz₁ a b
  obtain ⟨Z, e, -, h1, h2, h3⟩ := G.sp hν hS i₂ z xb (card_alg hk) m.ce (fun a => (hz₁ _ _).2 (hz.1 a))
    (fun a b hb => m.sends a b ((hz' _ _).2 ((hz₁ _ _).1 hb))) m.isUnramified_geometric
  refine ⟨e, h1, h2, fun h => ?_⟩
  have hh : ∀ b, algebraMap (AlgebraicClosure k) T (pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) h b) = h (algebraMap (AlgebraicClosure k) T b) :=
    ι_pr (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) h
  generalize pr F' (IsScalarTower.toAlgHom k (AlgebraicClosure k) T) h = σ at hh ⊢
  obtain ⟨τ, hτ⟩ := exists_liftΩ (s (res σ))
  obtain ⟨a₀, ha⟩ := exists_restr₀ G.h₀ (s (res σ))
  obtain ⟨z₂, hz₂⟩ := exists_map z σ.toRingEquiv
  obtain ⟨z₃, -, hz₃⟩ := exists_comap z₂ (τ : (AlgebraicClosure F) →+* (AlgebraicClosure F))
  replace hz₃ (y y') : z₃.Sends y y' ↔ z.Sends (τ y) (σ y') := (hz₃ _ _).trans (hz₂ _ _)
  obtain ⟨g, hg⟩ := exists_conj_red (F := unr K F ∅) z z₃ fun a b => by
    change z.Sends a b ↔ z₃.Sends a b
    rw [hz₃, hτ, hz₁, hz₁, ← point_iff hz]
  have h4 (a : unr K F ∅) : (τ * g.restrictScalars F) a = s (res σ) a := (congrArg τ (g.commutes a)).trans (hτ a)
  have h5 (a : (AlgebraicClosure K)) : a₀ (algebraMap _ _ a) = algebraMap _ _ (res σ a) :=
    (algebraMap F₀ (unr K F ∅)).injective (by rw [ha, G.hι, G.hι, hs])
  obtain ⟨γ, h6, -, h7⟩ := h3 a₀ (res σ) (τ * g.restrictScalars F) σ h h5 (fun a => by rw [h4, hs]) (fun b => (hh b).symm)
    (m.act G.h₀ h a₀ (res σ) h5 fun a => (hh _).symm.trans (congrArg _ (hres.comm σ a).symm))
    (fun b b' => (hg b b').trans (hz₃ _ _)) (m.pres h)
  exact ⟨γ, fun a => ((constantProjection_eq_iff _ _ _).1 h6 a).trans (congrArg (algebraMap (AlgebraicClosure F) L) (h4 a)), h7⟩
end Gen

end SectionsAndComplements.FunctionField₂.SectionExtension₂
