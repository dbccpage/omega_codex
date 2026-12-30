import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.CofinalSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter AbsoluteGrothendieck IntermediateField
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q)

theorem one_le {M V : Subgroup Q} (h : M ≤ V) : fx k T.af V ≤ fx k T.af M :=
  fun z hz => (tower_mem_fixedField_iff T M z).2 fun d hd => (tower_mem_fixedField_iff T V z).1 hz d (h hd)

theorem af_apply_mem_fx_of_normal {M : Subgroup Q} (hM : M.Normal) (q : Q) {z : T.KK} (hz : z ∈ fx k T.af M) : T.af q z ∈ fx k T.af M :=
  (tower_mem_fixedField_iff T M _).2 fun d hd => by
    have h := (tower_mem_fixedField_iff T M z).1 hz _ (hM.conj_mem' d hd q)
    have e : d * q = q * (q⁻¹ * d * q) := by group
    calc T.af d (T.af q z) = T.af (d * q) z := by rw [map_mul]; rfl
      _ = T.af q (T.af (q⁻¹ * d * q) z) := by rw [e, map_mul]; rfl
      _ = T.af q z := by rw [h]

variable {T}
theorem one_iff {M V : Subgroup Q} {σ : k → k} {κ : Q → Q} {θ} (h : IsSemilinearLevelMap T M σ κ θ) (hM : M.Normal) (hκ : Function.Surjective κ)
    (hV : ∀ q, κ q ∈ V ↔ q ∈ V) (w : fx k T.af M) : (θ w).1 ∈ fx k T.af V ↔ w.1 ∈ fx k T.af V := by
  rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff]
  refine ⟨fun H d hd => ?_, fun H d hd => ?_⟩
  · have e := h.2 d w ⟨_, af_apply_mem_fx_of_normal T hM d w.2⟩ rfl
    rw [H _ ((hV d).2 hd)] at e
    exact congrArg Subtype.val (θ.injective (Subtype.ext e))
  · obtain ⟨q, rfl⟩ := hκ d
    exact (h.2 q w w (H q ((hV q).1 hd)).symm).symm

theorem one_res {M V : Subgroup Q} {σ : k → k} {κ : Q → Q} {θ} (h : IsSemilinearLevelMap T M σ κ θ) (hM : M.Normal) (hκ : Function.Surjective κ)
    (hV : ∀ q, κ q ∈ V ↔ q ∈ V) (hl : M ≤ V) :
    ∃ θ', IsSemilinearLevelMap T V σ κ θ' ∧ ∀ z : fx k T.af V, (θ' z).1 = (θ ⟨z.1, one_le T hl z.2⟩).1 := by
  have hi := one_le T hl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : fx k T.af V →+* fx k T.af V, ∀ z, (ψ z).1 = (θ ⟨z.1, hi z.2⟩).1 :=
    ⟨{ toFun := fun z => ⟨(θ ⟨z.1, hi z.2⟩).1, (one_iff h hM hκ hV _).2 z.2⟩
       map_one' := Subtype.ext (congrArg Subtype.val (map_one θ) :)
       map_zero' := Subtype.ext (congrArg Subtype.val (map_zero θ) :)
       map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (map_mul θ ⟨x.1, hi x.2⟩ ⟨y.1, hi y.2⟩) :)
       map_add' := fun x y => Subtype.ext (congrArg Subtype.val (map_add θ ⟨x.1, hi x.2⟩ ⟨y.1, hi y.2⟩) :) }, fun _ => rfl⟩
  have hs : Function.Surjective ψ := fun y => by
    obtain ⟨w, hw⟩ := θ.surjective ⟨y.1, hi y.2⟩
    have hw' : w.1 ∈ fx k T.af V := (one_iff h hM hκ hV w).1 (by rw [hw]; exact y.2)
    exact ⟨⟨w.1, hw'⟩, Subtype.ext ((hψ _).trans (congrArg Subtype.val hw :))⟩
  refine ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, hs⟩, ⟨fun c => Subtype.ext ?_, fun q y z e => ?_⟩, hψ⟩
  · exact (hψ _).trans (congrArg Subtype.val (h.1 c) :)
  · show (ψ z).1 = T.af (κ q) (ψ y).1
    rw [hψ, hψ]
    exact h.2 q _ _ e

omit [CharZero k] [IsAlgClosed k] in
theorem one_map {L L' : Type} [Field L] [Algebra k L] [Field L'] [Algebra k L'] (ψ : L →ₐ[k] L') (y : L) (E : IntermediateField k L) :
    relfinrank k⟮ψ y⟯ (E.map ψ) = relfinrank k⟮y⟯ E := by
  rw [← relfinrank_map_map k⟮y⟯ E ψ, adjoin_map, Set.image_singleton]

theorem one_deg {V : Subgroup Q} {κ : Q → Q} {θ} (h : IsSemilinearLevelMap T V id κ θ) (y : fx k T.af V) :
    relfinrank k⟮(θ y).1⟯ (fx k T.af V) = relfinrank k⟮y.1⟯ (fx k T.af V) := by
  let e : fx k T.af V →ₐ[k] fx k T.af V := { θ.toRingHom with commutes' := h.1 }
  have e1 : ∀ w : fx k T.af V, relfinrank k⟮w.1⟯ (fx k T.af V) = relfinrank k⟮w⟯ ⊤ := fun w => by
    have := one_map (fx k T.af V).val w ⊤
    rwa [← AlgHom.fieldRange_eq_map, fieldRange_val] at this
  have e2 := one_map e y ⊤
  have e3 : (⊤ : IntermediateField k (fx k T.af V)).map e = ⊤ := by
    rw [← AlgHom.fieldRange_eq_map, AlgHom.fieldRange_eq_top]
    exact θ.surjective
  rw [e3] at e2
  rw [e1, e1]
  exact e2

variable (T) in
theorem one_conj [IsTopologicalGroup Q] (N : OpenSubgroup Q) (q : Q) : ∃ N' : OpenSubgroup Q, ∀ z ∈ fx k T.af N, T.af q z ∈ fx k T.af N' ∧
    relfinrank k⟮T.af q z⟯ (fx k T.af N') = relfinrank k⟮z⟯ (fx k T.af N) := by
  let e : T.KK →ₐ[k] T.KK := { (T.af q).toRingHom with commutes' := T.lin.1 q }
  let N' : OpenSubgroup Q := N.comap (MulAut.conj q⁻¹).toMonoidHom (by
    show Continuous fun x => q⁻¹ * x * q⁻¹⁻¹
    fun_prop)
  have hN : ∀ d, d ∈ N'.toSubgroup ↔ q⁻¹ * d * q⁻¹⁻¹ ∈ N.toSubgroup := fun _ => Iff.rfl
  have hm : ∀ x y w, T.af (x * y) w = T.af x (T.af y w) := fun x y w => by rw [map_mul]; rfl
  have key : ∀ z, T.af q z ∈ fx k T.af N' ↔ z ∈ fx k T.af N := fun z => by
    rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun H d hd => (T.af q).injective ?_, fun H d hd => ?_⟩
    · rw [← H (q * d * q⁻¹) ((hN _).2 (by simpa [mul_assoc] using hd)), ← hm, ← hm]
      congr 2
      group
    · conv_rhs => rw [← H _ ((hN d).1 hd)]
      rw [← hm, ← hm]
      congr 2
      group
  have he : (fx k T.af N).map e = fx k T.af N' := by
    ext w
    obtain ⟨z, rfl⟩ := (T.af q).surjective w
    rw [key]
    exact ⟨fun ⟨z', h1, h2⟩ => (T.af q).injective h2 ▸ h1, fun h => ⟨z, h, rfl⟩⟩
  refine ⟨N', fun z hz => ⟨(key z).2 hz, ?_⟩⟩
  rw [← he]
  exact one_map e z _

variable (T) in
theorem one_lev (z : T.KK) : ∃ N : OpenSubgroup Q, z ∈ fx k T.af N := by
  let S : Subgroup Q := (MulAction.stabilizer (RingAut T.KK) z).comap T.af
  exact ⟨⟨S, T.lin.2 z⟩, (tower_mem_fixedField_iff T _ z).2 fun d hd => hd⟩

variable [IsTopologicalGroup Q] [CompactSpace Q] {p : ℕ} [Fact p.Prime] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}

theorem one_chain (h : IsOddProPSurfaceGroup p a b) : ∃ W : ℕ → OpenSubgroup Q, ∀ N : OpenSubgroup Q, ∀ᶠ l in atTop, W l ≤ N := by
  obtain ⟨C, hc, ho, hC⟩ := exists_countable_cofinal_open_subgroups p a b h
  obtain ⟨N0, h0, -⟩ := hC ⊤ isOpen_univ
  obtain ⟨f, rfl⟩ := hc.exists_eq_range ⟨N0, h0⟩
  let F : ℕ → OpenSubgroup Q := fun n => ⟨f n, ho _ ⟨n, rfl⟩⟩
  refine ⟨fun l => (Finset.range l).inf F, fun N => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hC N N.isOpen
  filter_upwards [eventually_gt_atTop n] with l hl
  exact (Finset.inf_le (Finset.mem_range.2 hl)).trans (show F n ≤ N from hn)

variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem equivariant_algHom_apply_eq_self (hU : allEquivariantEmbeddingUnique) (hS : IsOddProPSurfaceGroup p a b) (hι : Nonempty (k →+* PadicAlgCl p)) (hT : T.IsFreeOnPlacesWithGenus g) (φ : T.KK →ₐ[k] T.KK)
    (hφ : ∀ d z, φ (T.af d z) = T.af d (φ z)) (z : T.KK) : φ z = z := by
  have := hU p k Q a b Q hS hι T T ⊤ (Subgroup.subtype ⊤) φ (AlgHom.id k _) hT isOpen_univ
    (by rw [Subgroup.range_subtype]; exact isOpen_univ) fun v z => ⟨hφ v z, rfl⟩
  rw [this]
  rfl
end ProPGrothendieck.SurfaceActionLimitTower.C
