import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.ProPResidual
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.ActionOnPlaces

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison AbsoluteGrothendieck.LevelTreeComparison.Ba

theorem fd_Mv_mul {k : Type} [Field k] {G : Type} [Group G] {KK : Type} [Field KK] [Algebra k KK]
    {af : G →* RingAut KK} {f g : G} {P P' P'' : Place k KK} (h : MapsPlaceTo af f P P') (h' : MapsPlaceTo af g P' P'') :
    MapsPlaceTo af (g * f) P P'' := fun z => by rw [cm_mul]; exact (h z).trans (h' _)
theorem fd_Mv_inv {k : Type} [Field k] {G : Type} [Group G] {KK : Type} [Field KK] [Algebra k KK]
    {af : G →* RingAut KK} {f : G} {P P' : Place k KK} (h : MapsPlaceTo af f P P') : MapsPlaceTo af f⁻¹ P' P := fun z => by
  rw [h (af f⁻¹ z), cm_app_inv]

theorem fd_C {k : Type} [Field k] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {KK : Type} [Field KK] [Algebra k KK] {St V O' : Subgroup F} (ac : St →* RingAut KK)
    (hVS : V ≤ St) (hSV : St ≤ nz V) (hSO : St ≤ nz O')
    (Fl : Set (Subgroup F)) (hF : ∀ Y ∈ Fl, Y ≤ V ∧ V ⊓ nz Y ≤ Y ∧ ¬ Y ≤ O')
    {n1 : ℕ} (X' : Fin n1 → Subgroup F) (O1 : Fin n1 → Place k KK) (hX : ∀ b : Fin n1, X' b ∈ Fl)
    (hL : ∀ Y ∈ Fl, ∃! b : Fin n1, ∃ a ∈ V, Y = cj a (X' b))
    (hP1 : ∀ (b : Fin n1) (v : St), (v : F) ∈ V → (MapsPlaceTo ac v (O1 b) (O1 b) ↔ (v : F) ∈ X' b))
    (hP2 : ∀ P : Place k KK, (∃ (b : Fin n1) (v : St), (v : F) ∈ V ∧ MapsPlaceTo ac v (O1 b) P) ∨
      ∀ v : St, (v : F) ∈ V → MapsPlaceTo ac v P P → (v : F) ∈ O') :
    ∃ (m : ℕ) (X : Fin m → Subgroup F) (O : Fin m → Place k KK), (∀ c : Fin m, X c ∈ Fl) ∧
      (∀ Y ∈ Fl, ∃! c : Fin m, ∃ a ∈ St, Y = cj a (X c)) ∧
      (∀ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c) → (f : F) ∈ nz (X c)) ∧
      (∀ (c : Fin m) (f : St) (P : Place k KK), (f : F) ∈ nz (X c) → MapsPlaceTo ac f (O c) P → P = O c) ∧
      (∀ (c c' : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c') → c = c') ∧
      (∀ (c : Fin m) (f : St) (P : Place k KK), MapsPlaceTo ac f (O c) P →
        ∃ (b : Fin n1) (v : St), (v : F) ∈ V ∧ MapsPlaceTo ac v (O1 b) P) ∧
      ((∀ (f : St) (P : Place k KK), ∃ P' : Place k KK, MapsPlaceTo ac f P P') → ∀ P : Place k KK,
        (∃ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) P) ∨ ∀ v : St, (v : F) ∈ V → MapsPlaceTo ac v P P → (v : F) ∈ O') := by
  classical
  let Hf : Place k KK → Subgroup F → Prop := fun P Y => Y ≤ V ∧ ∀ v : St, (v : F) ∈ V → (MapsPlaceTo ac v P P ↔ (v : F) ∈ Y)
  have H1 : ∀ b, Hf (O1 b) (X' b) := fun b => ⟨(hF _ (hX b)).1, hP1 b⟩
  have H2 : ∀ (s : St) P P' Y, MapsPlaceTo ac s P P' → Hf P Y → Hf P' (cj s Y) := fun s P P' Y h hY =>
    ⟨by rw [← mem_normaliser_iff_conj_eq.1 (hSV s.2)]; exact cj_le_cj_iff.2 hY.1, fun v hv => by
      have hw : ((s⁻¹ * v * s : St) : F) ∈ V := by simpa using conj_mem_of_mem_normaliser₂ (hSV (s⁻¹).2) hv
      rw [mem_cj_iff]
      refine Iff.trans ⟨fun h2 => ?_, fun h2 => ?_⟩ (hY.2 _ hw)
      · rw [mul_assoc]; exact fd_Mv_mul (fd_Mv_mul h h2) (fd_Mv_inv h)
      · have := fd_Mv_mul (fd_Mv_mul (fd_Mv_inv h) h2) h
        rwa [show s * (s⁻¹ * v * s * s⁻¹) = v by group] at this⟩
  have H3 : ∀ P Y Y', Hf P Y → Hf P Y' → Y = Y' := fun P Y Y' h h' => Subgroup.ext fun a =>
    ⟨fun ha => (h'.2 ⟨a, hVS (h.1 ha)⟩ (h.1 ha)).1 ((h.2 _ (h.1 ha)).2 ha),
      fun ha => (h.2 ⟨a, hVS (h'.1 ha)⟩ (h'.1 ha)).1 ((h'.2 _ (h'.1 ha)).2 ha)⟩
  have H4 : ∀ P (s : St) b, Hf P (cj s (X' b)) → ∃ (b : Fin n1) (v : St), (v : F) ∈ V ∧ MapsPlaceTo ac v (O1 b) P :=
    fun P s b h => (hP2 P).resolve_right fun h2 => (hF _ (hX b)).2.2 (by
      rw [← cj_le_cj_iff (f := (s : F)), mem_normaliser_iff_conj_eq.1 (hSO s.2)]
      exact fun a ha => h2 ⟨a, hVS (h.1 ha)⟩ (h.1 ha) ((h.2 _ (h.1 ha)).2 ha))
  have H5 : ∀ P b, Hf P (X' b) → P = O1 b := fun P b h => by
    obtain ⟨b', v, hv, h2⟩ := H4 P 1 b (by rwa [Subgroup.coe_one, cj_one_left])
    have e := H3 P _ _ h (H2 v _ _ _ h2 (H1 b'))
    obtain rfl : b' = b := (hL _ (hX b)).unique ⟨v, hv, e⟩ ⟨1, one_mem _, (cj_one_left _).symm⟩
    have h3 := (hP1 b' v hv).2 ((hF _ (hX b')).2.1 ⟨hv, mem_normaliser_iff_conj_eq.2 e.symm⟩)
    have h4 := fd_Mv_mul (fd_Mv_inv h2) h3
    rw [mul_inv_cancel] at h4
    exact place_ext_of_mem_iff fun z => by rw [h4 z, cm_one]
  let r : Setoid (Fin n1) := ⟨fun b b' => ∃ s ∈ St, X' b' = cj s (X' b), ⟨fun b => ⟨1, one_mem _, (cj_one_left _).symm⟩,
    fun ⟨s, hs, h⟩ => ⟨s⁻¹, inv_mem hs, by rw [h, cj_inv_cj₂]⟩,
    fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ => ⟨t * s, mul_mem ht hs, by rw [h', h, cj_mul_left]⟩⟩⟩
  let e := Finite.equivFin (Quotient r)
  let β : Fin (Nat.card (Quotient r)) → Fin n1 := fun c => (e.symm c).out
  have hβ : ∀ c c', (∃ s ∈ St, X' (β c') = cj s (X' (β c))) → c = c' := fun c c' h =>
    e.symm.injective (Quotient.out_equiv_out.1 h)
  have hβ2 : ∀ b, ∃ c, ∃ s ∈ St, X' b = cj s (X' (β c)) := fun b => ⟨e ⟦b⟧, by
    show r.r (e.symm (e ⟦b⟧)).out b
    rw [e.symm_apply_apply]; exact Quotient.mk_out b⟩
  refine ⟨_, X' ∘ β, O1 ∘ β, fun c => hX _, fun Y hY => ?_, fun c f h => ?_, fun c f P hf h => ?_,
    fun c c' f h => ?_, fun c f P h => H4 P f _ (H2 f _ _ _ h (H1 _)), fun hex P => ?_⟩
  · obtain ⟨b, ⟨a, ha, rfl⟩, -⟩ := hL Y hY
    obtain ⟨c, s, hs, h⟩ := hβ2 b
    refine ⟨c, ⟨a * s, mul_mem (hVS ha) hs, by rw [h, cj_mul_left]; rfl⟩, fun c' ⟨t, ht, h'⟩ => hβ _ _ ?_⟩
    refine ⟨(a * s)⁻¹ * t, mul_mem (inv_mem (mul_mem (hVS ha) hs)) ht, ?_⟩
    rw [cj_mul_left]; erw [← h']; rw [h, ← cj_mul_left a s, cj_inv_cj₂]
  · exact mem_normaliser_iff_conj_eq.2 (H3 _ _ _ (H2 f _ _ _ h (H1 _)) (H1 _))
  · have := H2 f _ _ _ h (H1 _)
    erw [mem_normaliser_iff_conj_eq.1 hf] at this
    exact H5 P _ this
  · exact hβ _ _ ⟨f, f.2, H3 _ _ _ (H1 _) (H2 f _ _ _ h (H1 _))⟩
  · refine (hP2 P).imp_left fun ⟨b, v, _, h⟩ => ?_
    obtain ⟨c, s, hs, h2⟩ := hβ2 b
    obtain ⟨P', hP'⟩ := hex ⟨s, hs⟩ (O1 (β c))
    have h3 := H2 _ _ _ _ hP' (H1 _)
    rw [← h2] at h3
    rw [H5 P' b h3] at hP'
    exact ⟨c, _, fd_Mv_mul hP' h⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
