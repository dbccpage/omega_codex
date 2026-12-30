import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisorClasses.Uni

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
open AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.CurvePicardCorrespondences
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k}

theorem wd_ev_iso {τ : k ≃+* k} {σ : X.F ≃+* X.F} (h : Semi (X := X) (Y := X) τ σ)
    (h' : MapsConstantsToConstants (X := X) (Z := X) σ.symm.toRingHom) {f : X.F} {E : Dv k X.F} (hu : IsUnitOnSupport f E) :
    ev (σ f) (Finsupp.mapDomain (ps_cm σ.symm h') E) = τ (ev f E) := by
  have hm : ∀ (V : Place k X.F) (y : X.F), σ y ∈ (ps_cm σ.symm h' V).1 ↔ y ∈ V.1 := fun V y => by
    change σ.symm (σ y) ∈ V.1 ↔ _
    rw [RingEquiv.symm_apply_apply]
  have hi : Function.Injective (ps_cm σ.symm h') := fun V V' e =>
    Subtype.ext (SetLike.ext fun y => (hm V y).symm.trans (by rw [e]; exact hm V' y))
  unfold ev
  rw [Finsupp.prod_mapDomain_index_inj hi]
  unfold Finsupp.prod
  rw [map_prod]
  refine Finset.prod_congr rfl fun V hV => ?_
  rw [map_zpow₀]
  refine congrArg (fun c : k => c ^ E V) ?_
  have hc : (ps_cm σ.symm h' V).1.comap σ.toRingHom = V.1 := SetLike.ext fun y => hm V y
  have hs := val_spec V (hu.2 V (Finsupp.mem_support_iff.1 hV)).ge
  refine val_eq _ ?_
  rw [← h, ← map_sub, val_lt_one_iff, ps_ord_iso hc, EmbeddingLike.map_eq_zero_iff]
  exact (val_lt_one_iff V _).1 hs

theorem wd_iso {τ : k ≃+* k} {σ : RingAut X.F} (h : Semi (X := X) (Y := X) τ σ) {n : ℕ} {x y : J X} {ζ : k}
    (hw : IsWeilPairingValue n x y ζ) : IsWeilPairingValue n (aJ σ x) (aJ σ y) (τ ζ) := by
  obtain ⟨D, E, f, g, hD, hE, hf, hg, hd, rfl⟩ := hw
  have c1 : MapsConstantsToConstants (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom := fun c => ⟨τ c, h c⟩
  have c2 := ps_cst_symm (σ := (σ : X.F ≃+* X.F)) τ.surjective h
  have hdiv : ∀ {u : X.F} {C : Dv k X.F}, IsDiv X u (n • C) →
      IsDiv X (σ u) (n • Finsupp.mapDomain (ps_cm (σ : X.F ≃+* X.F).symm c2) C) := fun {u C} hu =>
    ⟨(EmbeddingLike.map_ne_zero_iff).2 hu.1, fun W => by
      rw [Finsupp.smul_apply, ps_map_iso c1 c2, ← Finsupp.smul_apply, hu.2]
      exact (ps_ord_iso (σ := (σ : X.F ≃+* X.F)) rfl u).symm⟩
  refine ⟨_, _, σ f, σ g, ps_rep_iso c1 c2 hD, ps_rep_iso c1 c2 hE, hdiv hf, hdiv hg, fun W => ?_, ?_⟩
  · rw [ps_map_iso c1 c2, ps_map_iso c1 c2]
    exact hd _
  · rw [map_div₀, ← wd_ev_iso (σ := (σ : X.F ≃+* X.F)) h c2 (un_of_isDiv_of_disjointSupports hf hd),
      ← wd_ev_iso (σ := (σ : X.F ≃+* X.F)) h c2 (un_of_isDiv_of_disjointSupports hg (disjointSupports_symm hd))]

theorem divisorClasses_lemma1 : Wd_Cut := by
  intro hW k _ _ X
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → J X → J X → k, ∀ (n : ℕ) (x y : J X) (ζ : k), IsWeilPairingValue n x y ζ → e n x y = ζ :=
    ⟨fun n x y => if h : ∃ ζ : k, IsWeilPairingValue n x y ζ then h.choose else 1, fun n x y ζ h => by
      have h' : ∃ ζ : k, IsWeilPairingValue n x y ζ := ⟨ζ, h⟩
      simp only [dif_pos h']
      exact wd_uniq hW h'.choose_spec h⟩
  refine ⟨e, ⟨fun n x x' y _ hx hx' hy => ?_, fun n x y _ hx hy => ?_, fun m n x y _ _ hx hy => ?_⟩,
    fun n x y ζ _ h => he n x y ζ h, fun τ σ hs n x y _ hx hy => ?_⟩
  · obtain ⟨ζ, ζ', h1, h2, h3⟩ := wd_add hx hx' hy
    rw [he _ _ _ _ h1, he _ _ _ _ h2, he _ _ _ _ h3]
  · obtain ⟨ζ, ζ', h1, h2, h3⟩ := wd_skew hx hy
    rw [he _ _ _ _ h1, he _ _ _ _ h2, h3]
  · obtain ⟨ζ, h1, h2⟩ := wd_lev hx hy
    rw [he _ _ _ _ h1, he _ _ _ _ h2]
  · obtain ⟨ζ, -, h1, -⟩ := wd_skew hx hy
    rw [he _ _ _ _ h1, he _ _ _ _ (wd_iso hs h1)]

end
end AbsoluteGrothendieck.PicTorsionPairing
