import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Profinite
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP
open Function
open AnabelianReciprocityLaw (surfaceWord)
open AnabelianReciprocityLaw.Layers.Cusps (map_surfaceWord prod_ofFn_zpow)
open Forms.Rigidity (dense_of_forall_mk eq_of_eqOn_generators isLocallyConstant_mk)

variable {p g n : ℕ}

namespace Cusps.Wreath
variable [Fact p.Prime]

theorem isPGroup {D Q : Type} [Group D] [Group Q] [Finite D] [Finite Q] (hD : IsPGroup p D) (hQ : IsPGroup p Q) :
    IsPGroup p (D ≀ᵣ Q) := by
  obtain ⟨k, hk⟩ := hD.exists_card_eq
  obtain ⟨l, hl⟩ := hQ.exists_card_eq
  exact .of_card (by rw [RegularWreathProduct.card, hk, hl, ← pow_mul, ← pow_add])

variable (p) in
theorem exists_commutator_pow_ne_one {m : ℕ} (hm : 0 < m) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (x y : Q), IsPGroup p Q ∧ (x * y * x⁻¹ * y⁻¹) ^ m ≠ 1 := by
  let D := Multiplicative (ZMod (p ^ m))
  let C := Multiplicative (ZMod p)
  let base : (C → D) →* D ≀ᵣ C := .mk' (⟨·, 1⟩) fun _ _ => by ext : 1 <;> simp
  obtain ⟨t, ht⟩ := exists_ne (1 : C)
  have comm (f : C → D) : base f * .inl t * (base f)⁻¹ * (.inl t)⁻¹ = base fun s => f s * (f (t⁻¹ * s))⁻¹ :=
    RegularWreathProduct.ext (funext fun s => by simp [base]) (by simp [base])
  refine ⟨D ≀ᵣ C, inferInstance, inferInstance, base (Pi.mulSingle 1 (.ofAdd 1)), .inl t,
    isPGroup (.of_card (n := m) (by simp [D])) (.of_card (n := 1) (by simp [C])), fun h => ?_⟩
  rw [comm, ← map_pow] at h
  have : (m : ZMod (p ^ m)) = 0 := by
    simpa [base, Pi.mulSingle_eq_of_ne (inv_ne_one.2 ht), D] using congrArg (fun w : D ≀ᵣ C => (w.left 1).toAdd) h
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).1 this))

end Cusps.Wreath

namespace IsProSurfacePresentation
variable {G Q : Type} [Group G] [TopologicalSpace G] [Group Q] {a b : Fin g → G} {c : Fin n → G}
  (h : IsProSurfacePresentation p a b c)
include h

theorem surfaceWord_comp (f : G →* Q) : surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) = 1 := by
  rw [← map_surfaceWord, h.2.1, map_one]

theorem exists_lift_along {W : Type} [Group W] [Finite W] [Finite Q] (hW : IsPGroup p W) (hQ : IsPGroup p Q)
    (ρ : W →* Q) {π : G →* Q} (hπ : IsLocallyConstant π) {a' b' : Fin g → W} {c' : Fin n → W}
    (hw : surfaceWord a' b' c' = 1) (ha : ρ ∘ a' = π ∘ a) (hb : ρ ∘ b' = π ∘ b) (hc : ρ ∘ c' = π ∘ c) :
    ∃ f : G →* W, IsLocallyConstant f ∧ (∀ x, ρ (f x) = π x) ∧ f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c' := by
  obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, -⟩ := h.2.2 W a' b' c' hW hw
  have : ρ.comp f = π := (h.2.2 Q _ _ _ hQ (h.surfaceWord_comp π)).unique ⟨hf.comp ρ, ha, hb, hc⟩ ⟨hπ, rfl, rfl, rfl⟩
  exact ⟨f, hf, DFunLike.congr_fun this, rfl, rfl, rfl⟩

theorem not_isOfFinOrder [Fact p.Prime] (hgn : 2 < 2 * g + n) (i : Fin n) : ¬ IsOfFinOrder (c i) := fun fin => by
  obtain ⟨Q, _, _, x, y, hQ, ne⟩ := Cusps.Wreath.exists_commutator_pow_ne_one p fin.orderOf_pos
  obtain ⟨a', b', k, hw, hi⟩ : ∃ (a' b' : Fin g → Q) (k : Fin n → ℤ),
      surfaceWord a' b' (fun l => (x * y * x⁻¹ * y⁻¹) ^ k l) = 1 ∧ k i = 1 := by
    simp only [surfaceWord, prod_ofFn_zpow]
    obtain _ | g := g
    · obtain ⟨l, hi, -⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
      exact ⟨1, 1, Pi.single i 1 - Pi.single l 1, by simp, by simp [hi]⟩
    · exact ⟨Fin.cons y 1, Fin.cons x 1, Pi.single i 1, by simp [mul_assoc], by simp⟩
  obtain ⟨f, ⟨-, -, -, hc⟩, -⟩ := h.2.2 _ _ _ _ hQ hw
  have hc : f (c i) = x * y * x⁻¹ * y⁻¹ := by simpa [hi] using congrFun hc i
  exact ne (by rw [← hc, ← map_pow, pow_orderOf_eq_one, map_one])

theorem exists_not_isOfFinOrder [Fact p.Prime] (hgn : 2 < 2 * g + n) : ∃ x : G, ¬ IsOfFinOrder x := by
  obtain rfl | hn := n.eq_zero_or_pos
  · refine ⟨a ⟨0, by omega⟩, fun fin => ?_⟩
    obtain ⟨Q, _, _, x, y, hQ, ne⟩ := Cusps.Wreath.exists_commutator_pow_ne_one p fin.orderOf_pos
    generalize x * y * x⁻¹ * y⁻¹ = z at ne
    obtain ⟨f, ⟨-, ha, -⟩, -⟩ := h.2.2 Q (fun _ => z) 1 1 hQ (by simp [surfaceWord])
    exact ne (by rw [← congrFun ha ⟨0, by omega⟩, comp_apply, ← map_pow, pow_orderOf_eq_one, map_one])
  · exact ⟨_, h.not_isOfFinOrder hgn ⟨0, hn⟩⟩

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem dense_of_mem {H : Subgroup G} (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) (hc : ∀ i, c i ∈ H) :
    Dense (H : Set G) := by
  refine dense_of_forall_mk fun N x => ?_
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨f, -, hf, -⟩ := h.exists_lift_along ((h.1 N).to_subgroup _) (h.1 N) (H.map q).subtype (isLocallyConstant_mk N)
    (a' := fun i => ⟨q (a i), _, ha i, rfl⟩) (b' := fun i => ⟨q (b i), _, hb i, rfl⟩)
    (c' := fun i => ⟨q (c i), _, hc i, rfl⟩)
    (Subtype.ext ((map_surfaceWord (H.map q).subtype).trans (h.surfaceWord_comp q))) rfl rfl rfl
  obtain ⟨y, hy, e⟩ := (f x).2
  exact ⟨y, hy, e.trans (hf x)⟩

variable (Q) in
theorem finite_hom [Finite Q] : {f : G →* Q | IsLocallyConstant f}.Finite := by
  have dense : Dense (Subgroup.closure (Set.range a ∪ (Set.range b ∪ Set.range c)) : Set G) := by
    apply h.dense_of_mem <;> exact fun i => Subgroup.subset_closure (by simp)
  exact .of_finite_image (f := fun f : G →* Q => (f ∘ a, f ∘ b, f ∘ c)) (Set.toFinite _)
    fun f hf f' hf' e => eq_of_eqOn_generators dense hf hf' (by simpa [Set.eqOn_range] using e)

theorem countable_openNormalSubgroup : Countable (OpenNormalSubgroup G) := by
  refine Set.countable_univ_iff.1 <| ((Set.countable_iUnion fun n =>
    ((h.finite_hom (Equiv.Perm (Fin n))).image MonoidHom.ker).countable).preimage
    OpenNormalSubgroup.toSubgroup_injective).mono fun N _ => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (G ⧸ N.toSubgroup)
  let i := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (G ⧸ N.toSubgroup) _)
  refine Set.mem_iUnion.2 ⟨n, i.comp (QuotientGroup.mk' _), (isLocallyConstant_mk N).comp i, ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ i (e.permCongrHom.injective.comp MulAction.toPerm_injective),
    QuotientGroup.ker_mk']

end IsProSurfacePresentation
end MainClauses.AnabelianReciprocity.ProP
