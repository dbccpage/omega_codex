import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def oneRelatorUniversal (F : Type) [Group F] [TopologicalSpace F] {ι : Type} (y : ι → F) (r : FreeGroup ι) :
    Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ z : ι → P, FreeGroup.lift z r = 1 →
    ∃! t : F →* P, IsLocallyConstant t ∧ ∀ k, t (y k) = z k

theorem dbl_lift_comp {ι P Q : Type} [Group P] [Group Q] (f : P →* Q) (z : ι → P)
    (w : FreeGroup ι) : FreeGroup.lift (f ∘ z) w = f (FreeGroup.lift z w) := by
  have h : FreeGroup.lift (f ∘ z) = f.comp (FreeGroup.lift z) :=
    FreeGroup.ext_hom _ _ fun a => by simp
  rw [h]
  rfl

theorem exists_continuous_hom_of_relator {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {κ : Type} (y : κ → F) (r : FreeGroup κ)
    (hU : oneRelatorUniversal p F y r)
    {ι : Type} [Nonempty ι] (N : ι → Subgroup G) [∀ i, (N i).Normal] [∀ i, Finite (G ⧸ N i)]
    (hp : ∀ i, IsPGroup p (G ⧸ N i)) (ho : ∀ i, IsOpen (N i : Set G))
    (hd : ∀ i j, ∃ k, N k ≤ N i ⊓ N j) (hsep : ∀ w : G, (∀ i, w ∈ N i) → w = 1)
    (hb : ∀ U ∈ 𝓝 (1 : G), ∃ i, (N i : Set G) ⊆ U) (z : κ → G) (hz : FreeGroup.lift z r = 1) :
    ∃ ψ : F →* G, Continuous ψ ∧ ∀ k, ψ (y k) = z k := by
  have hrel : ∀ i, FreeGroup.lift (fun k => (z k : G ⧸ N i)) r = 1 := by
    intro i
    have h := dbl_lift_comp (QuotientGroup.mk' (N i)) z r
    rw [hz, map_one] at h
    exact h
  choose t ht using fun i => (hU (G ⧸ N i) (hp i) (fun k => (z k : G ⧸ N i)) (hrel i)).exists
  have compat : ∀ i j (hij : N j ≤ N i) (g : F) (w : G),
      (w : G ⧸ N j) = t j g → (w : G ⧸ N i) = t i g := by
    intro i j hij g w hw
    have hij' : N j ≤ (N i).comap (MonoidHom.id G) := le_of_le_of_eq hij (Subgroup.comap_id (N i)).symm
    have hu := (hU (G ⧸ N i) (hp i) (fun k => (z k : G ⧸ N i)) (hrel i)).unique
      (y₁ := (QuotientGroup.map (N j) (N i) (MonoidHom.id G) hij').comp (t j))
      ⟨(ht j).1.comp _, fun k => by simp [(ht j).2 k]⟩ (ht i)
    rw [← DFunLike.congr_fun hu g, MonoidHom.comp_apply, ← hw]
    rfl
  have key : ∀ g : F, ∃ w : G, ∀ i, (w : G ⧸ N i) = t i g := by
    intro g
    have hne := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun i => {w : G | (w : G ⧸ N i) = t i g}) ?_ ?_ ?_ ?_
    · obtain ⟨w, hw⟩ := hne
      exact ⟨w, fun i => Set.mem_iInter.1 hw i⟩
    · intro i j
      obtain ⟨k, hk⟩ := hd i j
      refine ⟨k, fun w hw => ?_, fun w hw => ?_⟩
      · exact compat i k (le_trans hk inf_le_left) _ w hw
      · exact compat j k (le_trans hk inf_le_right) _ w hw
    · intro i
      obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (t i g)
      exact ⟨w, hw⟩
    · intro i
      exact ((isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _).isCompact
    · intro i
      exact (isLocallyConstant_quotientGroup_mk (N i) (ho i)).isClosed_fiber _
  have uniq : ∀ w w' : G, (∀ i, (w : G ⧸ N i) = (w' : G ⧸ N i)) → w = w' := by
    intro w w' hww
    have := hsep (w⁻¹ * w') fun i => QuotientGroup.eq.1 (hww i)
    rwa [inv_mul_eq_one] at this
  choose f hf using key
  let ψ : F →* G :=
    { toFun := f
      map_one' := uniq _ _ fun i => (hf 1 i).trans ((map_one (t i)).trans (map_one (QuotientGroup.mk' (N i))).symm)
      map_mul' := fun a b => uniq _ _ fun i => by
        rw [hf, QuotientGroup.mk_mul, hf, hf]
        exact map_mul (t i) a b }
  refine ⟨ψ, ?_, fun k => uniq _ _ fun i => (hf _ i).trans ((ht i).2 k)⟩
  rw [continuous_iff_continuousAt]
  intro g U hU'
  have hV : {w : G | f g * w ∈ U} ∈ 𝓝 (1 : G) :=
    (continuous_const_mul (f g)).continuousAt.preimage_mem_nhds (by rw [mul_one]; exact hU')
  obtain ⟨i, hi⟩ := hb _ hV
  have hWo : IsOpen {g' : F | t i g' = t i g} := (ht i).1.isOpen_fiber _
  refine Filter.mem_map.2 (Filter.mem_of_superset (hWo.mem_nhds rfl) fun g' hg' => ?_)
  show f g' ∈ U
  have h1 : (f g' : G ⧸ N i) = (f g : G ⧸ N i) := by rw [hf, hf]; exact hg'
  have h2 := hi (QuotientGroup.eq.1 h1.symm)
  simp only [Set.mem_ofPred_eq, mul_inv_cancel_left] at h2
  exact h2

theorem continuous_hom_ext_generators₂ {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {κ : Type} (y : κ → F) (r : FreeGroup κ)
    (hU : oneRelatorUniversal p F y r) (hr : FreeGroup.lift y r = 1)
    {ι : Type} (N : ι → Subgroup G) [∀ i, (N i).Normal] [∀ i, Finite (G ⧸ N i)]
    (hp : ∀ i, IsPGroup p (G ⧸ N i)) (ho : ∀ i, IsOpen (N i : Set G))
    (hsep : ∀ w : G, (∀ i, w ∈ N i) → w = 1) (f₁ f₂ : F →* G) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) (he : ∀ k, f₁ (y k) = f₂ (y k)) : f₁ = f₂ := by
  ext g
  have hi : ∀ i, (f₁ g : G ⧸ N i) = (f₂ g : G ⧸ N i) := by
    intro i
    have hrel : FreeGroup.lift (fun k => (f₂ (y k) : G ⧸ N i)) r = 1 := by
      have h := dbl_lift_comp ((QuotientGroup.mk' (N i)).comp f₂) y r
      rw [hr, map_one] at h
      exact h
    have hu := (hU (G ⧸ N i) (hp i) (fun k => (f₂ (y k) : G ⧸ N i)) hrel).unique
      (y₁ := (QuotientGroup.mk' (N i)).comp f₁) (y₂ := (QuotientGroup.mk' (N i)).comp f₂)
      ⟨(isLocallyConstant_quotientGroup_mk (N i) (ho i)).comp_continuous h₁, fun k => by simp [he k]⟩
      ⟨(isLocallyConstant_quotientGroup_mk (N i) (ho i)).comp_continuous h₂, fun k => by simp⟩
    exact DFunLike.congr_fun hu g
  have := hsep ((f₁ g)⁻¹ * f₂ g) fun i => QuotientGroup.eq.1 (hi i)
  rwa [inv_mul_eq_one] at this

theorem dbl_lim {F : Type} [Group F] [TopologicalSpace F] {ι : Type} (y : ι → F)
    (r : FreeGroup ι) (hU : oneRelatorUniversal p F y r)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (z : ι → P) (hz : FreeGroup.lift z r = 1) :
    ∃ t : F →* P, Continuous t ∧ ∀ k, t (y k) = z k := by
  let J := {N : Subgroup P // IsOpen (N : Set P) ∧ N.Normal}
  have hn : ∀ i : J, (i.1).Normal := fun i => i.2.2
  have : ∀ i : J, Finite (P ⧸ i.1) := fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).1
  have : Nonempty J := ⟨⟨⊤, by simp, inferInstance⟩⟩
  exact exists_continuous_hom_of_relator p y r hU (fun i : J => i.1) (fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).2) (fun i => i.2.1)
    (fun i j => ⟨⟨i.1 ⊓ j.1, by rw [Subgroup.coe_inf]; exact i.2.1.inter j.2.1,
      Subgroup.normal_inf_normal _ _⟩, le_rfl⟩)
    (fun w hw => eq_one_of_mem_all_open_normal₂ w fun N hN hNn => hw ⟨N, hN, hNn⟩)
    (fun U hU' => by
      obtain ⟨N, hN, hNn, hNU⟩ := exists_open_normal_subset_of_mem_nhds U hU'
      exact ⟨⟨N, hN, hNn⟩, hNU⟩) z hz

theorem dbl_uniq {F : Type} [Group F] [TopologicalSpace F] {ι : Type} (y : ι → F)
    (r : FreeGroup ι) (hU : oneRelatorUniversal p F y r) (hr : FreeGroup.lift y r = 1)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (t₁ t₂ : F →* P) (h₁ : Continuous t₁)
    (h₂ : Continuous t₂) (he : ∀ k, t₁ (y k) = t₂ (y k)) : t₁ = t₂ := by
  let J := {N : Subgroup P // IsOpen (N : Set P) ∧ N.Normal}
  have hn : ∀ i : J, (i.1).Normal := fun i => i.2.2
  have : ∀ i : J, Finite (P ⧸ i.1) := fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).1
  exact continuous_hom_ext_generators₂ p y r hU hr (fun i : J => i.1) (fun i => (proP_quotient_finite_and_isPGroup p hP i.1 i.2.1).2)
    (fun i => i.2.1) (fun w hw => eq_one_of_mem_all_open_normal₂ w fun N hN hNn => hw ⟨N, hN, hNn⟩) t₁ t₂ h₁ h₂ he

theorem dbl_rel_map {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ} (a b : Fin g → G)
    (ξ : Fin n → G) : f (rel a b ξ) = rel (f ∘ a) (f ∘ b) (f ∘ ξ) := by
  unfold rel
  rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  simp [Function.comp_def]

section Mark
variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ}

def markedRelator (g n : ℕ) : FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) :=
  rel (fun i => FreeGroup.of (Sum.inl (Sum.inl i))) (fun i => FreeGroup.of (Sum.inl (Sum.inr i)))
    (fun c => FreeGroup.of (Sum.inr c))

theorem lift_markedRelator {P : Type} [Group P] (z : (Fin g ⊕ Fin g) ⊕ Fin n → P) :
    FreeGroup.lift z (markedRelator g n) =
      rel (fun i => z (Sum.inl (Sum.inl i))) (fun i => z (Sum.inl (Sum.inr i))) (fun c => z (Sum.inr c)) := by
  unfold markedRelator
  rw [dbl_rel_map]
  simp [Function.comp_def]

theorem oneRelatorUniversal_of_markSys (α β : Fin g → F) (x : Fin n → F) (hM : MarkSys p α β x) :
    oneRelatorUniversal p F (Sum.elim (Sum.elim α β) x) (markedRelator g n) := by
  intro Q _ _ hQ z hz
  rw [lift_markedRelator] at hz
  obtain ⟨t, ht, hu⟩ := hM.2.2.2 Q hQ _ _ _ hz
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (Sum.inl (Sum.inl i)),
    fun i => ht'.2 (Sum.inl (Sum.inr i)), fun c => ht'.2 (Sum.inr c)⟩⟩
  rintro ((i | i) | c)
  · exact ht.2.1 i
  · exact ht.2.2.1 i
  · exact ht.2.2.2 c

theorem dbl_markLim (α β : Fin g → F) (x : Fin n → F) (hM : MarkSys p α β x)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (a b : Fin g → P) (ξ : Fin n → P)
    (h : rel a b ξ = 1) : ∃ t : F →* P, Continuous t ∧ (∀ i, t (α i) = a i) ∧
      (∀ i, t (β i) = b i) ∧ ∀ c, t (x c) = ξ c := by
  obtain ⟨t, ht, hk⟩ := dbl_lim p _ _ (oneRelatorUniversal_of_markSys p α β x hM) P hP (Sum.elim (Sum.elim a b) ξ)
    (by rw [lift_markedRelator]; exact h)
  exact ⟨t, ht, fun i => hk (Sum.inl (Sum.inl i)), fun i => hk (Sum.inl (Sum.inr i)),
    fun c => hk (Sum.inr c)⟩

theorem dbl_markUniq (α β : Fin g → F) (x : Fin n → F) (hM : MarkSys p α β x)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (t₁ t₂ : F →* P) (h₁ : Continuous t₁)
    (h₂ : Continuous t₂) (ha : ∀ i, t₁ (α i) = t₂ (α i)) (hb : ∀ i, t₁ (β i) = t₂ (β i))
    (hx : ∀ c, t₁ (x c) = t₂ (x c)) : t₁ = t₂ := by
  refine dbl_uniq p _ _ (oneRelatorUniversal_of_markSys p α β x hM) (by rw [lift_markedRelator]; exact hM.2.2.1) P hP
    t₁ t₂ h₁ h₂ ?_
  rintro ((i | i) | c)
  · exact ha i
  · exact hb i
  · exact hx c
end Mark

section Surf
variable {D : Type} [Group D] [TopologicalSpace D] {G : ℕ}

def surfaceRelator₃ (G : ℕ) : FreeGroup (Fin G ⊕ Fin G) :=
  (List.ofFn fun i => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
    (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod

theorem lift_surfaceRelator₂ {P : Type} [Group P] (z : Fin G ⊕ Fin G → P) :
    FreeGroup.lift z (surfaceRelator₃ G) =
      (List.ofFn fun i => z (Sum.inl i) * z (Sum.inr i) * (z (Sum.inl i))⁻¹ * (z (Sum.inr i))⁻¹).prod := by
  unfold surfaceRelator₃
  rw [map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

theorem oneRelatorUniversal_of_surfSys (A B : Fin G → (⊤ : Subgroup D)) (hS : SurfSys p ⊤ G A B) :
    oneRelatorUniversal p (⊤ : Subgroup D) (Sum.elim A B) (surfaceRelator₃ G) := by
  intro Q _ _ hQ z hz
  rw [lift_surfaceRelator₂] at hz
  obtain ⟨t, ht, hu⟩ := hS.2.2 Q hQ _ _ hz
  refine ⟨t, ⟨ht.1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, fun i => ht'.2 (Sum.inl i),
    fun i => ht'.2 (Sum.inr i)⟩⟩
  rintro (i | i)
  · exact ht.2.1 i
  · exact ht.2.2 i

def dbl_ofTop {P : Type} [Group P] (t : (⊤ : Subgroup D) →* P) : D →* P :=
  t.comp (Subgroup.topEquiv (G := D)).symm.toMonoidHom

theorem dbl_ofTop_apply {P : Type} [Group P] (t : (⊤ : Subgroup D) →* P) (d : D) :
    dbl_ofTop t d = t ⟨d, Subgroup.mem_top d⟩ := rfl

theorem dbl_surfLim (A B : Fin G → (⊤ : Subgroup D)) (hS : SurfSys p ⊤ G A B)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (a b : Fin G → P)
    (h : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1) :
    ∃ t : D →* P, Continuous t ∧ (∀ i, t (A i) = a i) ∧ ∀ i, t (B i) = b i := by
  obtain ⟨t, ht, hk⟩ := dbl_lim p _ _ (oneRelatorUniversal_of_surfSys p A B hS) P hP (Sum.elim a b)
    (by rw [lift_surfaceRelator₂]; exact h)
  refine ⟨dbl_ofTop t, ht.comp (continuous_id.subtype_mk _), fun i => ?_, fun i => ?_⟩
  · rw [dbl_ofTop_apply]; exact hk (Sum.inl i)
  · rw [dbl_ofTop_apply]; exact hk (Sum.inr i)

theorem dbl_surfUniq (A B : Fin G → (⊤ : Subgroup D)) (hS : SurfSys p ⊤ G A B)
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (hP : ProP p P) (t₁ t₂ : D →* P) (h₁ : Continuous t₁)
    (h₂ : Continuous t₂) (ha : ∀ i, t₁ (A i) = t₂ (A i)) (hb : ∀ i, t₁ (B i) = t₂ (B i)) :
    t₁ = t₂ := by
  have hr : FreeGroup.lift (Sum.elim A B) (surfaceRelator₃ G) = 1 := by
    rw [lift_surfaceRelator₂]; exact hS.2.1
  have h := dbl_uniq p _ _ (oneRelatorUniversal_of_surfSys p A B hS) hr P hP (t₁.comp (⊤ : Subgroup D).subtype)
    (t₂.comp (⊤ : Subgroup D).subtype) (h₁.comp continuous_subtype_val)
    (h₂.comp continuous_subtype_val) (by rintro (i | i) <;> simp [ha, hb])
  ext d
  exact DFunLike.congr_fun h ⟨d, Subgroup.mem_top d⟩
end Surf

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
