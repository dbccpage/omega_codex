import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TowerDisjointness
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {D D' D'' : Setting p} {T T' : Finset ℕ} {F F' : LimitField p}

theorem isStable_above (K : Subgroup (𝔾 p)) (T : Finset ℕ) : IsStable K (above p T) := by
  rintro g - w ⟨l, hl, e⟩
  exact ⟨l, hl, (Place.char_smul g w).trans e⟩

theorem notMem_pPlaces {w : Place p} (hp : p ∈ T') (hw : w ∉ above p T') : w ∉ pPlaces p :=
  fun h => hw ⟨p, hp, h⟩

theorem steps_le (h : Steps T T' F F') : F' ≤ F := by
  induction h with
  | refl => exact le_rfl
  | tail _ s ih => exact fun x hx => ih (s.galois.le hx)

theorem step_disjoint {F₁ F₂ : LimitField p} (s : Step T T' F₁ F₂) :
    ∀ g ∈ F₁, ∃ x ∈ F₂, x⁻¹ * g ∈ ramKer F₁.toSubgroup (above p T') := by
  intro g hg
  set R := ramKer F₁.toSubgroup (above p T') with hR
  have hn : ¬ R ≤ F₂.toSubgroup := by
    obtain ⟨w, hw, -, hu⟩ := s.ram
    exact fun h => hu ((I_le_ramKer _ hw).trans h)
  set A := F₂.toSubgroup.subgroupOf F₁.toSubgroup
  set N := R.subgroupOf F₁.toSubgroup
  have hA : A.index.Prime := s.prime
  have : N.Normal := ⟨fun x hx a => conj_mem_ramKer a.2 hx⟩
  have hd : (A ⊔ N).index ∣ A.index := Subgroup.index_dvd_of_le le_sup_left
  have htop : A ⊔ N = ⊤ := by
    rcases (Nat.dvd_prime hA).1 hd with h | h
    · exact Subgroup.index_eq_one.1 h
    · refine absurd (fun x hx => ?_) hn
      have hle : A ⊔ N ≤ A := by
        have h2 := Subgroup.relIndex_mul_index (le_sup_left : A ≤ A ⊔ N)
        rw [h] at h2
        exact Subgroup.relIndex_eq_one.1 ((Nat.mul_eq_right hA.ne_zero).1 h2)
      exact hle (Subgroup.mem_sup_right (x := (⟨x, ramKer_le F₁ _ hx⟩ : F₁.toSubgroup)) hx)
  obtain ⟨a, ha, n, hn', e⟩ := Subgroup.mem_sup_of_normal_right.1 (htop ▸ Subgroup.mem_top (⟨g, hg⟩ : F₁.toSubgroup))
  refine ⟨a, ha, ?_⟩
  have e' : (a : 𝔾 p) * n = g := congrArg Subtype.val e
  rw [← e', inv_mul_cancel_left]
  exact hn'

theorem steps_disjoint (h : Steps T T' F F') :
    ∀ g ∈ F, ∃ x ∈ F', x⁻¹ * g ∈ ramKer F.toSubgroup (above p T') := by
  induction h with
  | refl => exact fun g hg => ⟨g, hg, by simp⟩
  | @tail F₁ F₂ h s ih =>
    intro g hg
    obtain ⟨x, hx, e⟩ := ih g hg
    obtain ⟨y, hy, e'⟩ := step_disjoint s x hx
    refine ⟨y, hy, ?_⟩
    rw [show y⁻¹ * g = y⁻¹ * x * (x⁻¹ * g) by group]
    exact mul_mem (ramKer_mono (fun a ha => steps_le h ha) le_rfl e') e

theorem setting_eq (C : Const p) {F₁ F₂ L₁ L₂ : LimitField p} {K₁ K₂ : Fld C.E} (eF : F₁ = F₂) (eL : L₁ = L₂) (eK : K₁ = K₂)
    {a a' b b' c c' d d' e e' f f' g g' h h' i i' j j' k k' l l' m m' n n'} :
    (⟨C, F₁, L₁, K₁, a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ : Setting p) =
      ⟨C, F₂, L₂, K₂, a', b', c', d', e', f', g', h', i', j', k', l', m', n'⟩ := by
  subst eF eL eK; rfl

theorem isExt_self (D : Setting p) : D.IsExt D.F where
  le := le_rfl
  fixed g e := D.galois.le (D.fixed g e)
  real := D.real
  split _ _ h := h
  disjoint g hg := ⟨g, hg, by simp⟩

theorem extend_self (D : Setting p) (h : D.IsExt D.F) : D.extend h = D :=
  setting_eq D.toConst rfl (inf_eq_left.2 D.galois.le) (Fld.ext (inf_eq_left.2 D.K_le_F))

theorem further_refl (D : Setting p) : Further D T T' D :=
  ⟨D.F, isExt_self D, .refl, (extend_self D _).symm⟩

theorem isExt_trans {F'' : LimitField p} (h : D.IsExt F') (h' : (D.extend h).IsExt F'') : D.IsExt F'' where
  le x hx := h.le (h'.le hx)
  fixed := h'.fixed
  real := h'.real
  split g s m := h'.split g s (h.split g s m)
  disjoint g hg := by
    obtain ⟨x, hx, e⟩ := h.disjoint g hg
    obtain ⟨y, hy, e'⟩ := h'.disjoint x hx
    refine ⟨y, hy, ?_⟩
    rw [show y⁻¹ * g = y⁻¹ * x * (x⁻¹ * g) by group]
    exact mul_mem (a := y⁻¹ * x) ⟨e'.1.1, e'.2⟩ e

theorem extend_extend {F'' : LimitField p} (h : D.IsExt F') (h' : (D.extend h).IsExt F'') :
    (D.extend h).extend h' = D.extend (isExt_trans h h') :=
  setting_eq D.toConst rfl (by show (D.L₀ ⊓ F') ⊓ F'' = D.L₀ ⊓ F''; rw [inf_assoc, inf_eq_right.2 h'.le])
    (Fld.ext (by show (D.K.K ⊓ F') ⊓ F'' = D.K.K ⊓ F''; rw [inf_assoc, inf_eq_right.2 h'.le]))

theorem further_trans (a : Further D T T' D') (b : Further D' T T' D'') : Further D T T' D'' := by
  obtain ⟨F', h, s, rfl⟩ := a
  obtain ⟨F'', h', s', rfl⟩ := b
  exact ⟨F'', isExt_trans h h', s.trans s', extend_extend h h'⟩

theorem further_guards (a : Further D T T' D') (G : Guards D T T') : Guards D' T T' := by
  obtain ⟨F', h, -, rfl⟩ := a
  exact ⟨G.notMem, G.mem, fun w hw x hx => ⟨G.unr w hw ⟨hx.1, h.le hx.2⟩, hx.2⟩⟩

theorem image (a : Further D T T' D') (G : Guards D T T') {M : Type} [Monoid M] {r : 𝔾 p → M}
    (mul : ∀ g ∈ D.K.G, ∀ h ∈ D.K.G, r (g * h) = r g * r h) (cl : IsClosed {g : D.K.G | r g = 1})
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) : r '' D'.Γ = r '' D.Γ := by
  obtain ⟨F', h, s, rfl⟩ := a
  obtain ⟨w₀, -, hw₀, -⟩ := chebotarevQ (1 : 𝔾 p) (Set.countable_singleton (⊤ : LimitField p)) (Set.finite_empty.countable)
  have one : r 1 = 1 := unr w₀ hw₀.not_mem_pPlaces 1 (one_mem _)
  let H : Subgroup (𝔾 p) :=
    { carrier := {g | g ∈ D.Γ ∧ r g = 1}
      one_mem' := ⟨one_mem _, one⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [mul x (D.Γ_le_K hx.1) y (D.Γ_le_K hy.1), hx.2, hy.2, one_mul]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
        have e := mul x (D.Γ_le_K hx.1) x⁻¹ (inv_mem (D.Γ_le_K hx.1))
        rw [mul_inv_cancel, one, hx.2, one_mul] at e
        exact e.symm⟩ }
  have hc : IsClosed (H : Set (𝔾 p)) := by
    have e : (H : Set (𝔾 p)) = (D.Γ : Set (𝔾 p)) ∩ Subtype.val '' {g : D.K.G | r g = 1} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, ⟨x, D.Γ_le_K hx.1⟩, hx.2, rfl⟩, fun ⟨hx, y, hy, e⟩ => ⟨hx, e ▸ hy⟩⟩
    rw [e]
    exact D.isClosed_Γ.inter (D.K.K.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ cl)
  have hu : UnramOutside D.F.toSubgroup H (above p T') := fun w hw x hx => by
    have np := notMem_pPlaces G.mem hw
    have m : x ∈ D.Γ := D.mem_Γ.2 ⟨G.unr w hw hx, Place.eps_eq_one_of_mem_I np hx.1⟩
    exact ⟨m, unr w np x ⟨hx.1, D.Γ_le_K m⟩⟩
  refine Set.Subset.antisymm (Set.image_mono fun g hg => ⟨hg.1.1, hg.2⟩) ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, e⟩ := steps_disjoint s g (D.galois.le hg.1)
  have hH : x⁻¹ * g ∈ D.Γ ∧ r (x⁻¹ * g) = 1 := (ramKer_le_iff (isStable_above _ T') hc).2 hu e
  have xΓ : x ∈ D.Γ := by
    have := mul_mem hg (inv_mem hH.1)
    simpa using this
  refine ⟨x, ⟨⟨xΓ.1, hx⟩, xΓ.2⟩, ?_⟩
  have e2 := mul x (D.Γ_le_K xΓ) _ (D.Γ_le_K hH.1)
  rw [mul_inv_cancel_left, hH.2, mul_one] at e2
  exact e2.symm

end ArtinAllFieldsProofs.TowerDisjointness
