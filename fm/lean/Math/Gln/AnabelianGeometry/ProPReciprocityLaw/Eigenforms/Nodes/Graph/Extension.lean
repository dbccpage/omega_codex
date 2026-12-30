import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.DualGraph
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Gluing
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Graph.Residues

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
open AbsoluteGrothendieck.MarkedGraphOfGroups Finset

variable {F B : Type} [Group F] [AddCommGroup B] {k : ℕ} {G : CuspidalGraphOfGroups F k 0}

theorem sum_flags₂ (v : Fin (G.r + 1)) (f : GraphFlag k 0 → B) (h : ∀ b, G.vx b ≠ v → f b = 0) :
    ∑ j, f (G.ev v j) = ∑ b, f b :=
  Fintype.sum_of_injective (fun j => (G.ev v j).1) (Subtype.val_injective.comp (G.ev v).injective) _ _
    (fun b hb => h b fun eq => hb ⟨(G.ev v).symm ⟨b, eq⟩, by simp⟩) fun _ => rfl

variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace B] {p genus : ℕ} [Fact p.Prime]
  {legs : Fin 0 → F} (good : G.Good p legs genus) {V : Subgroup F}

variable (G) in
def HasResidues (w : Fin (G.r + 1)) (u : F → F ⧸ V → B) (f : GraphFlag k 0 × (F ⧸ V) → B) : Prop :=
  ∀ b, G.vx b = w → ∃ κ : F ⧸ V → B, ∀ x, u (G.y b) x = f (b, x) + κ x - κ ((G.y b)⁻¹ • x)

include good

theorem agree_of_hasResidues {u u' : F → F ⧸ V → B} {f : GraphFlag k 0 × (F ⧸ V) → B}
    (opposite : ∀ d, f (reverse G V d) = -f d) {e : Fin k} (hu : IsCocycleOn₂ (G.D (G.vt e)) u)
    (hu' : IsCocycleOn₂ (G.D (G.vo e)) u') (h : HasResidues G (G.vt e) u f) (h' : HasResidues G (G.vo e) u' f) :
    ∀ z ∈ Subgroup.zpowers (G.c e), ∀ x, z • x = x → u z x = u' ((G.t e)⁻¹ * z * G.t e) ((G.t e)⁻¹ • x) := by
  obtain ⟨κ, hκ⟩ := h (.inl (e, true)) rfl
  obtain ⟨κ', hκ'⟩ := h' (.inl (e, false)) rfl
  obtain ⟨half, mem⟩ := ProPGrothendieck.SO.FiniteOrbits₃.edge_generator_eq_and_zpowers_mem good.1 e
  obtain ⟨β, hβ⟩ : ∃ β : F ⧸ V → B, ∀ x,
      u (G.c e) x = u' ((G.t e)⁻¹ * G.c e * G.t e) ((G.t e)⁻¹ • x) + β x - β ((G.c e)⁻¹ • x) := by
    refine ⟨fun x => f (.inl (e, true), x) + κ x - κ' ((G.t e)⁻¹ • x), fun x => ?_⟩
    have flow : f (.inl (e, false), (G.t e)⁻¹ • (G.c e)⁻¹ • x) = _ := opposite (.inl (e, true), (G.c e)⁻¹ • x)
    rw [show (G.t e)⁻¹ * G.c e * G.t e = (G.y (.inl (e, false)))⁻¹ by rw [half]; group, hu'.inv (G.hy _), hκ',
      inv_smul_smul, half, mul_smul, mul_smul, smul_inv_smul, flow, CuspidalGraphOfGroups.c, hκ]
    beta_reduce
    abel
  suffices ∀ z ∈ Subgroup.zpowers (G.c e), ∀ x,
      u z x = u' ((G.t e)⁻¹ * z * G.t e) ((G.t e)⁻¹ • x) + β x - β (z⁻¹ • x) from fun z hz x fixed => by
    rw [this z hz, inv_smul_eq_iff.2 fixed.symm, add_sub_cancel_right]
  rw [Subgroup.zpowers_eq_closure] at mem ⊢
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem z hz => exact hz ▸ hβ
  | one => simp [hu.one, hu'.one]
  | mul a b ha hb h₁ h₂ =>
    intro x
    rw [show (G.t e)⁻¹ * (a * b) * G.t e = (G.t e)⁻¹ * a * G.t e * ((G.t e)⁻¹ * b * G.t e) by group,
      hu.mul _ (mem a ha).1 _ (mem b hb).1, hu'.mul _ (mem a ha).2 _ (mem b hb).2, h₁, h₂]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    abel
  | inv a ha h₁ =>
    intro x
    rw [show (G.t e)⁻¹ * a⁻¹ * G.t e = ((G.t e)⁻¹ * a * G.t e)⁻¹ by group, hu.inv (mem a ha).1, hu'.inv (mem a ha).2, h₁]
    simp only [inv_inv, mul_smul, smul_inv_smul, inv_smul_smul]
    abel

section finite
variable [Fintype (F ⧸ V)] [Finite B] (hB : IsPGroup p (Multiplicative B))
include hB

theorem sum_residues [DecidableEq (Quotient (vertexSetoid G V))] {v : Fin (G.r + 1)} {u : F → F ⧸ V → B}
    (hu : IsCocycleOn₂ (G.D v) u) (x₀ : F ⧸ V) :
    ∑ d, (if origin G V d = vertex G V v x₀ then u (G.y d.1) d.2 else 0) = 0 := by
  obtain ⟨y, boundary, hy⟩ := isBoundary_flags good v
  let χ (z : G.D v) : B := ∑ x, if vertex G V v x = vertex G V v x₀ then u z x else 0
  have mul (a b) : χ (a * b) = χ a + χ b := by
    refine .trans ?_ (congrArg (χ a + ·) ((MulAction.bijective a.1⁻¹).sum_comp _))
    simp only [χ, ← sum_add_distrib, vertex_smul₂ (inv_mem a.2), Subgroup.coe_mul, hu.mul _ a.2 _ b.2, ite_add_zero]
  have zero : ∑ j, χ (y j) = 0 := boundary.prod_eq_one hB (.mk' (fun z => .ofAdd (χ z)) mul)
  rw [Fintype.sum_prod_type, ← sum_flags₂ (G := G) v _ fun b ne => sum_eq_zero fun x _ =>
    if_neg fun eq => ne (vertex_eq_iff.1 eq).1]
  exact (sum_congr rfl fun j _ => by simp only [χ, origin, hy, (G.ev v j).2]).trans zero

theorem exists_hasResidues (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) [V.Normal] (hV : IsOpen (V : Set F)) {f : GraphFlag k 0 × (F ⧸ V) → B}
    (balanced : ∀ (T : Type) [AddCommGroup T] (Φ : Quotient (vertexSetoid G V) → B →+ T),
      ∑ d, Φ (origin G V d) (f d) = 0) (w : Fin (G.r + 1)) : ∃ u, IsCocycleOn₂ (G.D w) u ∧ HasResidues G w u f := by
  classical
  have := QuotientGroup.discreteTopology hV
  obtain ⟨y, boundary, hy⟩ := isBoundary_flags good w
  let π := (QuotientGroup.mk' V).subgroupMap (G.D w)
  let _ : DistribMulAction ((G.D w).map (QuotientGroup.mk' V)) (F ⧸ V → B) :=
    { smul := fun γ μ x => μ (γ.1⁻¹ * x)
      one_smul := fun μ => funext fun x => congrArg μ (by simp)
      mul_smul := fun _ _ μ => funext fun x => congrArg μ (by simp [mul_assoc])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  have action (d : G.D w) (μ : F ⧸ V → B) (x) : (π d • μ) x = μ (d.1⁻¹ • x) := congrArg μ (ProPGrothendieck.SO.FiniteOrbits₃.smul_quotient_eq_mul d.1⁻¹ x).symm
  obtain ⟨n, card⟩ := hB.exists_card_eq
  obtain ⟨u, continuous, mul, residues⟩ := boundary.exists_cocycle (M := F ⧸ V → B)
    ((IsPGroup.iff_card.2 (hF V hV ‹_›)).to_subgroup _)
    (.of_card ((Nat.card_fun (α := F ⧸ V) (β := Multiplicative B)).trans (by rw [card, ← pow_mul]))) π
    ((IsLocallyConstant.iff_continuous _).2 ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _))
    (MonoidHom.subgroupMap_surjective _ _) (fun j x => f (G.ev w j, x)) fun T _ ε invariant => by
      let Φ : Quotient (vertexSetoid G V) → B →+ T :=
        Quotient.lift (fun a => if a.1 = w then ε.comp (.single (fun _ => B) a.2) else 0) <| by
          rintro ⟨v, x⟩ ⟨v', x'⟩ ⟨rfl : v = v', d, hd, rfl : d • x = x'⟩
          refine ite_congr rfl (fun eq => AddMonoidHom.ext fun b => ?_) fun _ => rfl
          refine (invariant ⟨d, eq ▸ hd⟩ _).symm.trans (congrArg ε (funext fun x' => ?_))
          simp [action, Pi.single_apply, inv_smul_eq_iff]
      rw [← balanced T Φ, Fintype.sum_prod_type, ← sum_flags₂ (G := G) w _ fun b ne => by simp [Φ, origin, vertex, ne]]
      exact sum_congr rfl fun j _ => by simp [Φ, origin, vertex, (G.ev w j).2, ← map_sum, univ_sum_single]
  obtain ⟨u', hu'⟩ : ∃ u' : F → F ⧸ V → B, ∀ z : G.D w, u' z = u z :=
    ⟨Function.extend Subtype.val u 0, Subtype.val_injective.extend_apply _ _⟩
  refine ⟨u', ⟨continuousOn_iff_continuous_domRestrict.2 (continuous.continuous.congr fun z => (hu' z).symm),
    fun a ha b hb x => ?_⟩, fun b hb => ?_⟩
  · rw [hu' ⟨a, ha⟩, hu' ⟨b, hb⟩, show u' (a * b) = _ from hu' (⟨a, ha⟩ * ⟨b, hb⟩), mul, Pi.add_apply, action]
  · obtain ⟨κ, hκ⟩ := residues ((G.ev w).symm ⟨b, hb⟩)
    exact ⟨κ, fun x => by simpa [← hu', action, hy] using congrFun hκ x⟩

end finite

theorem exists_extension [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hF : AbsoluteGrothendieck.SecondMomentDistributions.ProP p F) [V.Normal]
    (hV : IsOpen (V : Set F)) (flexible : GraphDef1 (origin G V) (reverse G V)) {C : Type} [CommGroup C] [Finite C]
    (hC : IsPGroup p C) {v : Fin (G.r + 1)} {g : F} (φ : piece V (G.D v) g →* C) (hφ : IsLocallyConstant φ) :
    ∃ ψ : V →* C, IsLocallyConstant ψ ∧ ∀ y, ψ (Subgroup.inclusion inf_le_left y) = φ y := by
  classical
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have : ProPGrothendieck.MeasureValuedCocycles.Pf C := {}
  have := V.quotient_finite_of_isOpen hV
  have := Fintype.ofFinite (F ⧸ V)
  obtain ⟨u₀, hu₀, value, -⟩ := exists_induced hV φ hφ.continuous
  obtain ⟨f, opposite, given, balanced⟩ := flexible.exists_flow _ (sum_residues (B := Additive C) good hC hu₀ ↑g⁻¹)
  choose u₁ hu₁ residues₁ using exists_hasResidues (B := Additive C) good hC hF hV balanced
  let u (w z x) : Additive C := if vertex G V w x = vertex G V v ↑g⁻¹ then u₀ z x else u₁ w z x
  have hu (w) : IsCocycleOn₂ (G.D w) (u w) := by
    refine ⟨continuousOn_pi.2 fun x => ?_, fun a ha b hb x => ?_⟩
    · simp only [u]
      split_ifs with eq
      exacts [(vertex_eq_iff.1 eq).1 ▸ continuousOn_pi.1 hu₀.continuousOn x, continuousOn_pi.1 (hu₁ w).continuousOn x]
    · simp only [u, vertex_smul₂ (inv_mem ha)]
      split_ifs with eq
      · obtain rfl := (vertex_eq_iff.1 eq).1
        exact hu₀.mul a ha b hb x
      · exact (hu₁ w).mul a ha b hb x
  have residues (w) : HasResidues G w (u w) f := by
    rintro b rfl
    obtain ⟨κ, hκ⟩ := residues₁ _ b rfl
    refine ⟨fun x => if vertex G V (G.vx b) x = vertex G V v ↑g⁻¹ then 0 else κ x, fun x => ?_⟩
    simp only [u, vertex_smul₂ (inv_mem (G.hy b))]
    split_ifs with eq
    exacts [by rw [given (b, x) eq, add_sub_cancel_right], hκ x]
  obtain ⟨ψ, hψ, restrict⟩ := exists_glued hF good hV (fun N _ _ => hC.index N) u hu fun e =>
    agree_of_hasResidues good opposite (hu _) (hu _) (residues _) (residues _)
  exact ⟨ψ, (IsLocallyConstant.iff_continuous _).2 hψ, fun y =>
    (restrict v g _ (mem_piece.1 y.2).2).trans (congrArg Additive.toMul ((if_pos rfl).trans (value y)))⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Graph
