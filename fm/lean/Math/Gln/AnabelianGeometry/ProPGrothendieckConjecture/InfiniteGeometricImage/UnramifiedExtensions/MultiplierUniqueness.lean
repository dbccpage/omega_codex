import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.Frames
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GluingToPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.M Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group E] {Γ : Subgroup E} {u : E →* ℤ_[p]ˣ}
theorem relIndex_ker_inf_eq_zero (hp : p ≠ 2) (fo : ∀ e ∈ Γ, IsOfFinOrder (u e)) {H : Subgroup E} (h : H.relIndex Γ = 0) : H.relIndex (u.ker ⊓ Γ) = 0 := by_contra fun z => Subgroup.relIndex_ne_zero_trans z (by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have : Finite (Γ.map u) := .of_injective _ (Subgroup.inclusion_injective (K := rootsOfUnity (p - 1) ℤ_[p]) (by
    rintro _ ⟨e, m, rfl⟩
    obtain ⟨n, a, b⟩ := isOfFinOrder_iff_pow_eq_one.1 (fo e m)
    exact by_contra fun o => (FinitelyGeneratedFields.ab p ℂ _ hp o).1 n a.ne' b))
  rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]; exact Nat.card_pos.ne') h
variable [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
theorem exists_not_isOfFinOrder_of_eventually (h : ∃ e, ¬ IsOfFinOrder (u e)) {P : E → Prop} (k : ∀ᶠ e in 𝓝 1, P e) : ∃ e, P e ∧ ¬ IsOfFinOrder (u e) :=
  let ⟨e, a⟩ := h; let ⟨m, w, m0⟩ := (((mapClusterPt_one_atTop_pow e).frequently k).and_eventually (eventually_ne_atTop 0)).exists; ⟨_, w, fun o => a (.of_pow (map_pow u e m ▸ o) m0)⟩
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {j : Q →* E} {κ : E →* MulAut Q} {J : Set Q} {l : ProPLevel p J} {α : E →* MulAut l.Y.Q} (cκ : Continuous fun z : E × Q => κ z.1 z.2) (ko : IsStableUnderAction κ l.O) (a : ∀ e c, l.In (κ e) c ↔ c = α e)
include cκ ko a
theorem continuous_action_on_level [T2Space E] : Continuous fun z : E × l.Y.Q => α z.1 z.2 :=
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  ((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
    ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk fun z => ko z.1 _ z.2.2)).congr fun z => (a z.1 _).2 rfl z.2 _ rfl)
variable (ij : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
include ij hκ
omit cκ [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [IsTopologicalGroup Q] [CompactSpace Q] in
theorem action_inclusion_eq_conj₂ (q : l.O.toSubgroup) : α (j q) = MulAut.conj (l.q q) := MulEquiv.ext (l.sur.forall.2 fun s => by
  rw [← (a _ _).2 rfl s ⟨_, ko _ _ s.2⟩ rfl, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (ij (by simp [hκ]))))
theorem exists_invariant_orthogonal_family₂ [T2Space E] (nf : M.FamilyOfFiniteOrbit) [Γ.Normal] (cΓ : IsClosed (Γ : Set E)) (cu : Continuous u) (jΓ : ∀ q ∈ l.O, j q ∈ u.ker ⊓ Γ) (fo : ∀ e ∈ Γ, IsOfFinOrder (u e)) (hu : ∀ e, HasMultiplier₂ (α e) (u e)) (i : HasInfiniteOuterImage α Γ) (z : ¬ NoFiniteCyclicOrbitOnLevel j l) :
    ∃ S : Set l.Y.Q, S.Nonempty ∧ 1 ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, U.Og a b) ∧ ∀ e, ∀ a ∈ S, α e a ∈ S := by
  simp only [NoFiniteCyclicOrbitOnLevel, fun e d => (inducesOnLevel_iff ij hκ e d).trans (a e d), exists_eq_left, not_forall, not_exists, not_and, not_not] at z
  obtain ⟨y, y1, V, v⟩ := z
  refine nf p l.Y E α (u.ker ⊓ Γ) V (continuous_action_on_level cκ ko a) inferInstance ((isClosed_eq cu continuous_const).inter cΓ) ?_ (by rw [In, ← Subgroup.relIndex_comap]; exact relIndex_ker_inf_eq_zero l.Y.odd fo (by rwa [Subgroup.relIndex_comap])) (fun e m => (show u e = 1 from m.1) ▸ hu e) y y1 v
  rintro _ ⟨q, rfl⟩
  obtain ⟨q, rfl⟩ := l.sur q
  exact ⟨_, jΓ q q.2, action_inclusion_eq_conj₂ ko a ij hκ q⟩
end
theorem multiplier_unique {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {u v} (a : HasMultiplier₂ k u) (b : HasMultiplier₂ k v) : u = v := by
  obtain ⟨l, m, c, d, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  exact Units.ext (by simpa [o] using (a.2 l m c d).symm.trans (b.2 l m c d))
end ProPGrothendieck.SO.W
