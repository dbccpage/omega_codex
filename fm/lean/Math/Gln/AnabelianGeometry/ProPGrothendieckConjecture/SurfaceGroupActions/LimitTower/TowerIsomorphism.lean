import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.OneLevelMaps

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck IntermediateField Classical

theorem iso_of (hU : allEquivariantEmbeddingUnique) (hO : allTowerFirstProperty) : limitTowerIsomorphism₂ := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b hS hι T G _ r σ κ hT hr hκ hθ
  have hk : ∀ l q, κ q ∈ (r l).ker ↔ q ∈ (r l).ker := fun l q => hκ l q
  let θ : ∀ l, fx k T.af (r l).ker ≃+* fx k T.af (r l).ker := fun l =>
    if h : ∃ θ, IsSemilinearLevelMap T (r l).ker σ κ θ then h.choose else RingEquiv.refl _
  have h1 : ∀ᶠ l in atTop, IsSemilinearLevelMap T (r l).ker σ κ (θ l) := hθ.mono fun l h => by
    simp only [θ, dif_pos h]
    exact h.choose_spec
  let W : ℕ → OpenSubgroup Q := fun l => ⟨(r l).ker, (hr.1 l).2⟩
  have h2 : ∀ N : OpenSubgroup Q, ∀ᶠ l in atTop, ∀ᶠ m in atTop, ∀ (z : fx k T.af (r l).ker) (y : fx k T.af (r m).ker),
      z.1 ∈ fx k T.af N → y.1 = z.1 → (θ m y).1 = (θ l z).1 := fun N => by
    obtain ⟨N', hN⟩ := hO p k Q a b hS hι T hT N
    filter_upwards [h1, hr.2 N'] with l e1 e2
    filter_upwards [h1, hr.2 (W l)] with m e3 e4 z y hz hy
    obtain ⟨η, hη, hη'⟩ := one_res e3 inferInstance κ.surjective (hk l) e4
    have := hN ⟨W l, (inferInstance : (r l).ker.Normal)⟩ e2 (η.trans (θ l).symm)
      ⟨fun c => (θ l).injective (((θ l).apply_symm_apply _).trans ((hη.1 c).trans (e1.1 c).symm)), fun q u v e => ?_⟩ z hz
    · have e5 : η z = θ l z := ((θ l).symm_apply_eq).1 this
      rw [← e5, hη']
      exact congrArg (fun w => (θ m w).1) (Subtype.ext hy)
    · have e6 := e1.2 q ((θ l).symm (η u)) ⟨_, af_apply_mem_fx_of_normal T inferInstance q ((θ l).symm (η u)).2⟩ rfl
      rw [RingEquiv.apply_symm_apply, ← hη.2 q u v e] at e6
      exact (congrArg Subtype.val (((θ l).symm_apply_eq).2 (Subtype.ext e6).symm) :)
  have h3 : ∀ z, ∀ᶠ m in atTop, z ∈ fx k T.af (r m).ker := fun z => by
    obtain ⟨N, hN⟩ := one_lev T z
    exact (hr.2 N).mono fun m h => one_le T h hN
  have h4 : ∀ z, ∃ w, ∀ᶠ m in atTop, ∀ h, (θ m ⟨z, h⟩).1 = w := fun z => by
    obtain ⟨N, hN⟩ := one_lev T z
    obtain ⟨l, e1, e2⟩ := ((h2 N).and (h3 z)).exists
    exact ⟨_, e1.mono fun m e h => e ⟨z, e2⟩ ⟨z, h⟩ hN rfl⟩
  choose t ht using h4
  have h5 : ∀ x y z, ∃ m, IsSemilinearLevelMap T (r m).ker σ κ (θ m) ∧ ∃ hx hy, (θ m ⟨x, hx⟩).1 = t x ∧ (θ m ⟨y, hy⟩).1 = t y ∧ ∀ h, (θ m ⟨z, h⟩).1 = t z :=
    fun x y z => by
      obtain ⟨m, e1, e2, e3, e4, e5, e6⟩ := (h1.and ((h3 x).and ((h3 y).and ((ht x).and ((ht y).and (ht z)))))).exists
      exact ⟨m, e1, e2, e3, e4 _, e5 _, e6⟩
  have hc : ∀ c, t (algebraMap k _ c) = algebraMap k _ (σ c) := fun c => by
    obtain ⟨m, e, hx, -, e1, -⟩ := h5 (algebraMap k _ c) 0 0
    exact e1.symm.trans (congrArg Subtype.val (e.1 c))
  let τ : T.KK →+* T.KK :=
    { toFun := t
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_mul' := fun x y => by
        obtain ⟨m, -, hx, hy, e1, e2, e3⟩ := h5 x y (x * y)
        rw [← e1, ← e2, ← e3 (mul_mem hx hy)]
        exact congrArg Subtype.val (map_mul (θ m) ⟨x, hx⟩ ⟨y, hy⟩)
      map_add' := fun x y => by
        obtain ⟨m, -, hx, hy, e1, e2, e3⟩ := h5 x y (x + y)
        rw [← e1, ← e2, ← e3 (add_mem hx hy)]
        exact congrArg Subtype.val (map_add (θ m) ⟨x, hx⟩ ⟨y, hy⟩) }
  have hs : Function.Surjective τ := fun y => by
    obtain ⟨l0, h0⟩ := (h3 y).exists
    obtain ⟨l, e1, e2, e3⟩ := (h1.and ((h2 (W l0)).and (h3 y))).exists
    obtain ⟨z, hz⟩ := (θ l).surjective ⟨y, e3⟩
    have hz' : z.1 ∈ fx k T.af (r l0).ker := (one_iff e1 inferInstance κ.surjective (hk l0) z).1 (by rw [hz]; exact h0)
    obtain ⟨m, e4, e5, e6⟩ := (e2.and ((h3 z.1).and (ht z.1))).exists
    exact ⟨z.1, (e6 e5).symm.trans ((e4 z ⟨_, e5⟩ hz' rfl).trans (congrArg Subtype.val hz))⟩
  refine existsUnique_of_exists_of_unique ⟨RingEquiv.ofBijective τ ⟨τ.injective, hs⟩, hc, fun d z => ?_, by simp⟩ fun τ1 τ2 e1 e2 => ?_
  · obtain ⟨m, e, hx, hy, e1, e2, -⟩ := h5 z (T.af d z) 0
    show t _ = T.af _ (t z)
    rw [← e1, ← e2]
    exact e.2 d _ _ rfl
  · let φ : T.KK →ₐ[k] T.KK := { (τ1.trans τ2.symm).toRingHom with
      commutes' := fun c => τ2.injective ((τ2.apply_symm_apply _).trans ((e1.1 c).trans (e2.1 c).symm)) }
    have hφ : ∀ z, τ2 (φ z) = τ1 z := fun z => τ2.apply_symm_apply _
    have := equivariant_algHom_apply_eq_self hU hS hι hT φ fun d z => τ2.injective (by rw [hφ, e2.2.1, hφ, e1.2.1])
    exact RingEquiv.ext fun z => by rw [← hφ, this]
end ProPGrothendieck.SurfaceActionLimitTower.C
