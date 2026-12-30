import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part11

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X X' U U' V V' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace U]
  [TopologicalSpace U'] [TopologicalSpace V] [TopologicalSpace V']

theorem joined_of_mem_P {x y : X} {g : G X} (h : g ∈ P x y) : Joined x y := by
  obtain ⟨_, q, _⟩ : (PathClassesBetween x y).Nonempty := closure_nonempty_iff.1 ⟨g, h⟩
  exact ⟨q⟩

theorem Mv_map_of_comp_eq {p : C(U, X)} {q : C(V, X)} (k : C(U, V)) (hk : ∀ w, q (k w) = p w)
    {g : G X} {r s : U} (h : MovesInCover p g r s) : MovesInCover q g (k r) (k s) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨profinitePathMap k a, P.map k ha, ?_⟩
  rw [← profinitePathMap_comp, show q.comp k = p from ContinuousMap.ext hk]

theorem Mv_conjugate_map_of_comp_eq (r3 : R3) {τ : ℂ ≃+* ℂ} {t : X ≃ X'} {O : Subalgebra ℂ C(X, ℂ)}
    {O' : Subalgebra ℂ C(X', ℂ)} (hc : ConjugateVarietyPair τ t O O') {p : C(U, X)} {p' : C(U', X')} {ψ : U ≃ U'}
    {q : C(V, X)} {q' : C(V', X')} {φ : V ≃ V'} (h1 : CjC τ t O O' p p' ψ)
    (h2 : CjC τ t O O' q q' φ) (k : C(U, V)) (hk : ∀ w, q (k w) = p w) {g : G X'} {r s : U}
    (h : MovesInCover p' g (ψ r) (ψ s)) : MovesInCover q' g (φ (k r)) (φ (k s)) := by
  have hcont := r3 X X X' X' U V U' V' τ t t O O' O O' p p' ψ q q' φ (ContinuousMap.id X) k
    hc.r h1 h2 (fun f hf => hf) hk
  have := Mv_map_of_comp_eq (q := q') (⟨_, hcont⟩ : C(U', V')) (fun w => by
    change q' (φ (k (ψ.symm w))) = p' w
    rw [h2.projComm, hk, ← h1.projComm, Equiv.apply_symm_apply]) h
  simpa only [ContinuousMap.coe_mk, Equiv.symm_apply_apply] using this

theorem FCov_id : IsFiniteCovering (ContinuousMap.id X) :=
  ⟨fun _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit)
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun x => Set.finite_singleton x⟩
end

theorem galoisExistenceImplication_holds : galoisExistenceImplication := by
  intro c1 c2 r2 r3 r4 X X' _ _ τ t O O' hc x y g hg
  let S : Set (Set (G X')) := {C | ∃ (Y Y' : Type) (_ : TopologicalSpace Y)
    (_ : TopologicalSpace Y') (p : C(Y, X)) (p' : C(Y', X')) (ψ : Y ≃ Y') (r s : Y),
    CjC τ t O O' p p' ψ ∧ p r = x ∧ p s = y ∧ MovesInCover p g r s ∧ C = profinitePathMap p' '' P (ψ r) (ψ s)}
  obtain ⟨Z, _, p0, ψ0, h0⟩ := r2 X X X' τ t O O' (ContinuousMap.id X) hc FCov_id
  have m0 : profinitePathMap p0 '' P (ψ0 x) (ψ0 y) ∈ S :=
    ⟨X, Z, _, _, _, p0, ψ0, x, y, h0, rfl, rfl, ⟨g, hg, gmap_id_apply g⟩, rfl⟩
  have hK : ∀ C ∈ S, IsCompact C := by
    rintro _ ⟨Y, Y', _, _, p, p', ψ, r, s, -, -, -, -, rfl⟩
    exact (P.compact _ _).image (profinitePathMap p').continuous
  have hN : ∀ C ∈ S, C.Nonempty := by
    rintro _ ⟨Y, Y', _, _, p, p', ψ, r, s, h, -, -, ⟨a, ha, -⟩, rfl⟩
    obtain ⟨γ⟩ := r4 X Y X' Y' τ t O O' p p' ψ hc h r s (joined_of_mem_P ha)
    exact ⟨_, cls γ, cls_mem γ, rfl⟩
  have hD : DirectedOn (· ⊇ ·) S := by
    rintro _ ⟨Y, Y', _, _, p, p', ψ, r, s, h, hr, hs, hm, rfl⟩
      _ ⟨V, V', _, _, q, q', φ, a, b, k, ha, hb, km, rfl⟩
    let W := {w : Y × V // p w.1 = q w.2}
    let k1 : C(W, Y) := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
    let k2 : C(W, V) := ⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩
    have hf : IsFiniteCovering (p.comp k1) := (c2 X V Y q p k.l k1 fun _ => rfl).2 h.l
    have e1 : ∀ w, p (k1 w) = (p.comp k1) w := fun _ => rfl
    have e2 : ∀ w, q (k2 w) = (p.comp k1) w := fun w => w.2.symm
    let w0 : W := ⟨(r, a), hr.trans ha.symm⟩
    have hw0 : (p.comp k1) w0 = x := hr
    obtain ⟨w1, ⟨hw1, mw⟩, -⟩ := c1 X W (p.comp k1) hf w0 y g (by rw [hw0]; exact hg)
    have s1 : k1 w1 = s := (c1 X Y p h.l r y g (by rw [hr]; exact hg)).unique
      ⟨hw1, Mv_map_of_comp_eq k1 e1 mw⟩ ⟨hs, hm⟩
    have s2 : k2 w1 = b := (c1 X V q k.l a y g (by rw [ha]; exact hg)).unique
      ⟨(e2 w1).trans hw1, Mv_map_of_comp_eq k2 e2 mw⟩ ⟨hb, km⟩
    obtain ⟨W', _, o, χ, hW⟩ := r2 X W X' τ t O O' (p.comp k1) hc hf
    refine ⟨_, ⟨W, W', _, _, _, o, χ, w0, w1, hW, hw0, hw1, mw, rfl⟩, fun u hu => ?_,
      fun u hu => ?_⟩
    · have := Mv_conjugate_map_of_comp_eq r3 hc hW h k1 e1 hu
      rw [s1] at this
      exact this
    · have := Mv_conjugate_map_of_comp_eq r3 hc hW k k2 e2 hu
      rw [s2] at this
      exact this
  have : Nonempty S := ⟨⟨_, m0⟩⟩
  obtain ⟨g', hg'⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hD hN hK
    fun C hC => (hK C hC).isClosed
  refine ⟨g', ?_, fun Y Y' _ _ p p' ψ h r s hr hs hm =>
    hg' _ ⟨Y, Y', _, _, p, p', ψ, r, s, h, hr, hs, hm, rfl⟩⟩
  obtain ⟨a, ha, rfl⟩ := hg' _ m0
  have := P.map p0 ha
  rwa [h0.projComm, h0.projComm] at this

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
