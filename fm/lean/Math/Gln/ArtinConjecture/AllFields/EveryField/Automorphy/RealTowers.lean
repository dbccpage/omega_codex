import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TowerCompletions.LimitGroup
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TowerDisjointness.Basic
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D D' D'' : Setting p} {T T' : Finset ℕ}

theorem exists_steps {F : LimitField p} (fx : IsFixedField F.toSubgroup) (real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F) (T T' : Finset ℕ)
    {ι : Type} [Finite ι] (w : ι → Place p) (U : ι → LimitField p) (hw : ∀ i, (w i).IsFixed ∧ w i ∉ above p T)
    (inj : ∀ i k, ∀ g ∈ F, g • w i = w k → i = k) (hU : ∀ i, IsFixedField (U i).toSubgroup)
    (tow : ∀ i, Relation.ReflTransGen IsGaloisExt ((w i).D ⊓ F) ((w i).D ⊓ U i)) :
    ∃ F' : LimitField p, Relation.TransGen (Step T T') F F' ∧ IsFixedField F'.toSubgroup ∧ (∀ g, g * complexConjugation p * g⁻¹ ∈ F') ∧
      ∀ i, ∀ g ∈ F, ∃ d ∈ (w i).D ⊓ F, ∀ x ∈ (w i).D, g * d * x * (g * d)⁻¹ ∈ F' ↔ x ∈ U i := by
  obtain ⟨F', h, fx', real', d⟩ := ArtinAllFieldsProofs.TowerStepsGivenCompletions.exists_limitFieldSteps fx real T T' w U hw inj hU tow
  exact ⟨F', Relation.TransGen.mono (fun _ _ h => ⟨h.1, h.2.1, fun v hv => h.2.2.1 v hv, h.2.2.2⟩) _ _ h, fx', real', d⟩

theorem Steps.disjoint {F F' : LimitField p} (h : Steps T T' F F') : ∀ g ∈ F, ∃ x ∈ F', x⁻¹ * g ∈ ramKer F.toSubgroup (above p T') :=
  ArtinAllFieldsProofs.TowerDisjointness.steps_disjoint h

theorem Further.refl (D : Setting p) : Further D T T' D := ArtinAllFieldsProofs.TowerDisjointness.further_refl D
theorem Further.trans (a : Further D T T' D') (b : Further D' T T' D'') : Further D T T' D'' := ArtinAllFieldsProofs.TowerDisjointness.further_trans a b
theorem Further.guards (a : Further D T T' D') (G : Guards D T T') : Guards D' T T' := ArtinAllFieldsProofs.TowerDisjointness.further_guards a G

theorem Further.image (a : Further D T T' D') (G : Guards D T T') {M : Type} [Monoid M] {r : 𝔾 p → M}
    (mul : ∀ g ∈ D.K.G, ∀ h ∈ D.K.G, r (g * h) = r g * r h) (cl : IsClosed {g : D.K.G | r g = 1})
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) : r '' D'.Γ = r '' D.Γ :=
  ArtinAllFieldsProofs.TowerDisjointness.image a G mul cl unr

theorem exists_further (G : Guards D T T') {M : LimitField p} (fx : IsFixedField M.toSubgroup) :
    ∃ D', Further D T T' D' ∧ (∀ w ∉ pPlaces p ∪ above p T, w.I ⊓ D'.F ≤ M) ∧ ∀ g ∈ D.Γ, ∃ x ∈ D'.Γ, x⁻¹ * g ∈ M := by
  classical
  have hF : IsFixedField D.F.toSubgroup := fun g h => D.galois.le (D.fixed g h)
  obtain ⟨S, hS, hI⟩ := M.exists_level
  have fin : {l : ℕ | (Filter.Germ.const l : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ) ∈ Place.char '' S}.Finite :=
    hS.finite.preimage (fun a _ b _ h => Filter.Germ.const_inj.1 h)
  obtain ⟨T'', hT''⟩ : ∃ T'' : Finset ℕ, T'' = T' ∪ fin.toFinset := ⟨_, rfl⟩
  have ab : ∀ {X Y : Finset ℕ}, X ⊆ Y → above p X ⊆ above p Y := fun hXY _ ⟨l, hl, e⟩ => ⟨l, hXY hl, e⟩
  have st : ∀ (X : Finset ℕ) (K : Subgroup (𝔾 p)), IsStable K (above p X) := fun X K g _ w ⟨l, hl, e⟩ =>
    ⟨l, hl, by rw [Place.char_smul, e]⟩
  have pAb : ∀ {X : Finset ℕ}, p ∈ X → pPlaces p ⊆ above p X := fun hX w hw => ⟨p, hX, hw⟩
  have unrM : ∀ w : Place p, (w ∈ S → ¬ w.IsFixed) → w.I ≤ M := fun w h x hx =>
    if hw : w ∈ S then fx x (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia (h hw) hx) else hI w hw hx
  obtain ⟨N, hNM, hN⟩ := M.exists_normal_le
  obtain ⟨N', hN'M, hN', hN'fx⟩ : ∃ N' : LimitField p, N' ≤ M ∧ N'.toSubgroup.Normal ∧ IsFixedField N'.toSubgroup :=
    ⟨⟨N.toSubgroup ⊔ (toAbsoluteGalois p).toMonoidHom.ker, Subgroup.isOpen_mono le_sup_left N.isOpen⟩,
      (sup_le (fun _ h => hNM h) (fun x h => fx x (MonoidHom.mem_ker.1 h)) :
        N.toSubgroup ⊔ (toAbsoluteGalois p).toMonoidHom.ker ≤ M.toSubgroup),
      Subgroup.sup_normal N.toSubgroup (toAbsoluteGalois p).toMonoidHom.ker,
      fun g h => Subgroup.mem_sup_right (MonoidHom.mem_ker.2 h)⟩
  have hZ : IsPrimeSet D.F.toSubgroup {w | w ∈ S ∧ w.IsFixed ∧ w ∉ above p (insert p T)} := by
    refine ⟨fun g hg w hw => ⟨hS.stable g trivial w hw.1, ?_, fun h => hw.2.2 ?_⟩,
      hS.finite.subset (Set.image_mono fun w hw => hw.1)⟩
    · obtain ⟨l, hl⟩ := hw.2.1; exact ⟨l, by rw [Place.char_smul, hl]⟩
    · simpa using st _ D.F.toSubgroup g⁻¹ (inv_mem hg) _ h
  obtain ⟨n, v, hv⟩ := hZ.exists_reps
  obtain ⟨F', tr, hF', real', loc⟩ := exists_steps hF D.real (insert p T) T'' v (fun _ => D.F ⊓ N')
    (fun i => (hv.mem i).2) (fun i k g hg e => hv.inj i k g hg e) (fun _ g h => ⟨hF g h, hN'fx g h⟩)
    (fun i => .single ⟨fun _ h => ⟨h.1, h.2.1⟩, fun g hg x hx =>
      ⟨(v i).D.mul_mem ((v i).D.mul_mem hg.1 hx.1) ((v i).D.inv_mem hg.1),
        D.F.mul_mem (D.F.mul_mem hg.2 hx.2.1) (D.F.inv_mem hg.2), hN'.conj_mem x hx.2.2 g⟩⟩)
  have tw : Steps (insert p T) T'' D.F F' := tr.to_reflTransGen
  obtain ⟨le', spl⟩ : F' ≤ D.F ∧ ∀ w ∈ above p (insert p T), w.D ⊓ D.F.toSubgroup ≤ F'.toSubgroup := by
    clear tr hF' real' loc
    induction tw with
    | refl => exact ⟨le_rfl, fun w _ => inf_le_right⟩
    | tail _ s ih => exact ⟨le_trans (fun _ h => s.galois.le h) ih.1, fun w hw x hx => s.split w hw ⟨hx.1, ih.2 w hw hx⟩⟩
  have ker : ramKer D.F.toSubgroup (above p T'') ≤ D.Γ ⊓ M.toSubgroup := by
    refine (ramKer_le_iff (st _ _) (D.isClosed_Γ.inter M.isClosed)).2 fun w hw x hx => ⟨D.mem_Γ.2 ⟨?_, ?_⟩, ?_⟩
    · exact G.unr w (fun h => hw (ab (hT'' ▸ Finset.subset_union_left) h)) hx
    · exact Place.eps_eq_one_of_mem_I (fun h => hw (pAb (hT'' ▸ Finset.mem_union_left _ G.mem) h)) hx.1
    · exact unrM w (fun hS' ⟨l, hl⟩ => hw ⟨l, hT'' ▸ Finset.mem_union_right _ (fin.mem_toFinset.2 ⟨w, hS', hl⟩), hl⟩) hx.1
  have dis : ∀ g ∈ D.F, ∃ x ∈ F', x⁻¹ * g ∈ D.Γ ⊓ M.toSubgroup := fun g hg =>
    (Steps.disjoint tw g hg).imp fun x hx => ⟨hx.1, ker hx.2⟩
  have ext : D.IsExt F' :=
    ⟨le', hF', real', fun g s hs => spl (D.B.place g) (pAb (Finset.mem_insert_self p T) (D.B.place_mem g))
      ⟨D.B.mem_D.2 ⟨s, rfl⟩, hs⟩, fun g hg => (dis g hg).imp fun x hx => ⟨hx.1, hx.2.1⟩⟩
  refine ⟨D.extend ext, ⟨F', ext, ?_, rfl⟩, fun w hw x hx => ?_, fun g hg => ?_⟩
  · refine Relation.ReflTransGen.mono (fun F₁ F₂ s => ⟨s.galois, s.prime, fun w hw => s.split w (ab (Finset.subset_insert _ _) hw), ?_⟩) _ _ tw
    obtain ⟨w, hw, h⟩ := s.ram
    exact ⟨w, fun k => hw (ab (hT'' ▸ Finset.subset_union_left) k), h⟩
  · by_cases h : w ∈ S ∧ w.IsFixed
    · obtain ⟨i, g, hg, rfl⟩ := hv.surj w ⟨h.1, h.2, by
        rintro ⟨l, hl, e⟩
        obtain rfl | hl := Finset.mem_insert.1 hl
        · exact hw (.inl e)
        · exact hw (.inr ⟨l, hl, e⟩)⟩
      obtain ⟨d, hd, key⟩ := loc i g hg
      have hx1 : g⁻¹ * x * g ∈ (v i).I := Place.mem_I_smul.1 hx.1
      have hy : (g * d)⁻¹ * x * (g * d) ∈ (v i).I := by
        simpa [mul_assoc] using Place.conj_mem_I (inv_mem hd.1) hx1
      have hU := (key _ ((v i).I_le_D hy)).1 (by simpa [mul_assoc] using hx.2)
      exact hN'M (by simpa [mul_assoc] using hN'.conj_mem _ hU.2 (g * d))
    · exact unrM w (fun a b => h ⟨a, b⟩) hx.1
  · obtain ⟨x, hx, hk⟩ := dis g (D.galois_Γ.le hg)
    have hxΓ : x ∈ D.Γ := by simpa [mul_assoc] using mul_mem hg (inv_mem hk.1)
    exact ⟨x, ⟨⟨hxΓ.1, hx⟩, hxΓ.2⟩, hk.2⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
