import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

theorem as_last {G : Type} [Group G] {g m : ℕ} {α β : Fin g → G} {x : Fin (m + 1) → G} (h : rel α β x = 1) :
    x (Fin.last m) = ((List.ofFn fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹).prod *
      (List.ofFn fun c : Fin m => x c.castSucc).prod)⁻¹ := by
  unfold rel at h
  rw [List.ofFn_succ', List.prod_concat] at h
  exact eq_inv_of_mul_eq_one_right (by rw [mul_assoc]; exact h)

theorem as_bas : Bas_Cut := by
  intro F _ _ _ _ _ _ g m α β x
  refine ⟨fun h => ⟨h.1, fun P _ _ a => ?_⟩, fun h => ⟨h.1, fun P _ _ a b ξ hξ => ?_⟩⟩
  · simpa only [Finset.mem_univ, true_imp_iff, bs] using ProLQuotients.gr_fr_aux g m α β x h P a
  · obtain ⟨t, ⟨t1, t2⟩, hu⟩ := h.2 P (bs a b ξ)
    have ha : ∀ i, t (α i) = a i := fun i => t2 (Sum.inl i) (Finset.mem_univ _)
    have hb : ∀ i, t (β i) = b i := fun i => t2 (Sum.inr (Sum.inl i)) (Finset.mem_univ _)
    have hc : ∀ j : Fin m, t (x j.castSucc) = ξ j.castSucc := fun j => t2 (Sum.inr (Sum.inr j)) (Finset.mem_univ _)
    have hl : t (x (Fin.last m)) = ξ (Fin.last m) := by
      have hr := congrArg t h.1
      rw [ProLQuotients.gr_map_rel, map_one] at hr
      have := as_last hr
      simp only [ha, hb, hc] at this
      rw [this, as_last hξ]
    refine ⟨t, ⟨t1, ha, hb, fun c => Fin.lastCases hl hc c⟩, ?_⟩
    rintro t' ⟨h1, h2, h3, h4⟩
    refine hu t' ⟨h1, ?_⟩
    rintro (i | i | j) -
    · exact h2 i
    · exact h3 i
    · exact h4 _

theorem as_cnt : Cnt_Cut := by
  intro F _ _ _ _ _ _ α A e κ _ e' hF hc hle P _ _ a
  classical
  let T := {t : F →* P // IsLocallyConstant t}
  have inj : ∀ t t' : T, (∀ i ∈ A, t.1 (e i) = t'.1 (e i)) → t = t' := fun t t' h =>
    Subtype.ext ((hF P fun i => t'.1 (e i)).unique ⟨t.2, h⟩ ⟨t'.2, fun _ _ => rfl⟩)
  let φ : T → (A → P) := fun t i => t.1 (e i)
  let ψ : T → (κ → P) := fun t i => t.1 (e' i)
  have hφ : Function.Bijective φ := ⟨fun t t' h => inj t t' fun i hi => congrFun h ⟨i, hi⟩, fun v => by
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := hF P fun i => if h : i ∈ A then v ⟨i, h⟩ else 1
    exact ⟨⟨t, t1⟩, funext fun i => by simpa [φ] using t2 i i.2⟩⟩
  have hψ : Function.Injective ψ := fun t t' h => inj t t' fun i hi => by
    have : Subgroup.closure (Set.range e') ≤ t.1.eqLocus t'.1 :=
      (Subgroup.closure_le _).2 (by rintro _ ⟨j, rfl⟩; exact congrFun h j)
    exact this (hle (Subgroup.subset_closure ⟨i, hi, rfl⟩))
  have : Finite T := Finite.of_injective ψ hψ
  have hb : Function.Bijective ψ := hψ.bijective_of_nat_card_le (by
    rw [Nat.card_eq_of_bijective φ hφ, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := κ), hc]
    simp)
  obtain ⟨t, ht⟩ := hb.2 a
  refine ⟨t.1, ⟨t.2, fun i _ => congrFun ht i⟩, fun t' h' => ?_⟩
  exact congrArg Subtype.val (hψ (a₁ := ⟨t', h'.1⟩) (a₂ := t)
    (funext fun i => (h'.2 i (Finset.mem_univ _)).trans (congrFun ht i).symm))

theorem as_desc {F F' P : Type} [Group F] [TopologicalSpace F] [CompactSpace F] [Group F'] [TopologicalSpace F']
    [T2Space F'] [Group P] {q : F →* F'} (hc : Continuous q) (hs : Function.Surjective q) (t : F →* P)
    (ht : IsLocallyConstant t) (hk : ∀ f : F, q f = 1 → t f = 1) :
    ∃ t' : F' →* P, IsLocallyConstant t' ∧ ∀ f : F, t' (q f) = t f := by
  have hk' : q.ker ≤ t.ker := fun f hf => hk f hf
  let t' : F' →* P := q.liftOfSurjective hs ⟨t, hk'⟩
  have e : ∀ f, t' (q f) = t f := fun f => q.liftOfRightInverse_comp_apply _ _ ⟨t, hk'⟩ f
  refine ⟨t', fun s => ?_, e⟩
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
  have : q ⁻¹' (t' ⁻¹' s) = t ⁻¹' s := by ext f; simp [e]
  rw [this]
  exact ht s

theorem as_rel_cap {G : Type} [Group G] {g n n' : ℕ} (a b : Fin g → G) (x : Fin (n + n') → G)
    (h : ∀ c : Fin n', x (Fin.natAdd n c) = 1) : rel a b x = rel a b fun c : Fin n => x (Fin.castAdd n' c) := by
  unfold rel
  have : (List.ofFn fun c : Fin n' => x (Fin.natAdd n c)).prod = 1 :=
    List.prod_eq_one (by simp only [List.mem_ofFn]; rintro _ ⟨c, rfl⟩; exact h c)
  rw [List.ofFn_add, List.prod_append, this, mul_one]
  rfl

theorem as_cap : QuotientByCuspInertia := by
  intro F _ _ _ _ _ _ F' _ _ _ _ _ _ g n n' α β x q hP ⟨k1, k2, k3, k4⟩
  have k3' : ∀ c : Fin n', q (x (Fin.natAdd n c)) = 1 := fun c => k3 _ ⟨c, rfl⟩
  refine ⟨?_, fun P _ _ a b ξ hξ => ?_⟩
  · rw [← as_rel_cap _ _ (fun c => q (x c)) k3', ← ProLQuotients.gr_map_rel, hP.1, map_one]
  · let η : Fin (n + n') → P := Fin.append ξ fun _ => 1
    have hη : rel a b η = 1 := by
      rw [as_rel_cap a b η fun c => by simp [η]]
      simpa [η] using hξ
    obtain ⟨t, ⟨t1, t2, t3, t4⟩, hu⟩ := hP.2 P a b η hη
    obtain ⟨t', s1, s2⟩ := as_desc k1 k2 t t1 (k4 P t t1 (by rintro _ ⟨c, rfl⟩; simpa [η] using t4 (Fin.natAdd n c)))
    refine ⟨t', ⟨s1, fun i => by rw [s2, t2], fun i => by rw [s2, t3], fun c => by rw [s2, t4]; simp [η]⟩, ?_⟩
    rintro t'' ⟨h1, h2, h3, h4⟩
    have := hu (t''.comp q) ⟨h1.comp_continuous k1, h2, h3, fun c => Fin.addCases (fun c => by
      simpa [η] using h4 c) (fun c => by simp [η, k3']) c⟩
    ext y
    obtain ⟨f, rfl⟩ := k2 y
    rw [s2, ← this]
    rfl

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
