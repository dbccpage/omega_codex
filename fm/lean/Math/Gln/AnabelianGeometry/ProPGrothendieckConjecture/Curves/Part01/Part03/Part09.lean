import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
theorem powerCommutatorSubgroup_le_map {G H : Type} [Group G] [Group H] (f : G →* H) (m : ℕ) {T : Set H} {U : Set G} (s : T ⊆ f '' U) : PowerCommutatorSubgroup m T ≤ (PowerCommutatorSubgroup m U).map f := by
  have : Subgroup.closure ((· ^ m) '' T) ≤ (Subgroup.closure ((· ^ m) '' U)).map f := (Subgroup.closure_le _).2 (by
    rintro _ ⟨t, o, rfl⟩
    obtain ⟨u, a, rfl⟩ := s o
    exact ⟨_, Subgroup.subset_closure ⟨u, a, rfl⟩, map_pow f u m⟩)
  rw [PowerCommutatorSubgroup, PowerCommutatorSubgroup, Subgroup.map_commutator]
  exact Subgroup.commutator_mono this this
variable {p : ℕ} [Fact p.Prime]
theorem multiplicative_padicInt_eq_of_pow_eq {a b : Multiplicative ℤ_[p]} {n : ℕ} (n0 : n ≠ 0) (e : a ^ n = b ^ n) : a = b := by
  have := congrArg Multiplicative.toAdd e
  rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at this
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 n0) this)
variable {Q : Type} [Group Q] [TopologicalSpace Q]
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
theorem in_N (ρ : Γ →* MulAut Q) (c : Continuous fun z : Γ × Q => ρ z.1 z.2) (O : Subgroup Q) (k : ∀ a, ∀ y ∈ O, ρ a y ∈ O) : ∃ N : Subgroup Γ, IsClosed (N : Set Γ) ∧ ∀ a, a ∈ N ↔ Tr p O (ρ a) := by
  refine ⟨⟨⟨⟨{a | ∀ (y : O) (l : HomSpace p O), l ⟨ρ a y, k a y y.2⟩ = l y}, fun {a b} u v y l => ((congrArg l (Subtype.ext (by simp))).trans (u ⟨_, k b y y.2⟩ l)).trans (v y l)⟩,
    fun y l => congrArg l (Subtype.ext (by simp))⟩, fun {a} u y l => (u ⟨_, k a⁻¹ y y.2⟩ l).symm.trans (congrArg l (Subtype.ext (by simp)))⟩, ?_,
    fun a => ⟨fun u y => ⟨_, rfl, u y⟩, fun u y l => (u y).elim fun z o => (congrArg l (Subtype.ext o.1.symm)).trans (o.2 l)⟩⟩
  show IsClosed {a | ∀ (y : O) (l : HomSpace p O), l ⟨ρ a y, k a y y.2⟩ = l y}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun l => isClosed_eq (l.continuous.comp ((c.comp (Continuous.prodMk_left y.1)).subtype_mk _)) continuous_const
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem cocycles_agree_on_commutator_of_ball (fo : GroupTupleLemma) (sm : BallToAllCharacters) [TotallyDisconnectedSpace Q] [IsTopologicalGroup Γ] [CompactSpace Γ] {r} {x : Fin (r + 2) → Q} (hp : p ≠ 2) (fe : IsFreeProPOn₂ p x) (ρ ρ' : Γ →* MulAut Q)
    (c : Continuous fun z : Γ × Q => ρ z.1 z.2) (c' : Continuous fun z : Γ × Q => ρ' z.1 z.2) (S O : OpenSubgroup Q) (le : O ≤ S) (k : ∀ a y, y⁻¹ * ρ a y ∈ O) (k' : ∀ a y, y⁻¹ * ρ' a y ∈ O)
    (bl : ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ')) : ∃ m ≠ 0, ∀ u ∈ PowerCommutatorSubgroup m {a | Tr p O.toSubgroup (ρ a) ∧ Tr p O.toSubgroup (ρ' a)}, ∀ ψ : S.toSubgroup →* ℂ_[p], Continuous ψ → ∀ f ∈ ContinuousTwistedCocycles ψ,
      ∀ y ∈ commutator S.toSubgroup, ∀ z z' : S.toSubgroup, z = ρ u y → z' = ρ' u y → f z = f z' := by
  obtain ⟨N, n1, n2⟩ := in_N (p := p) ρ c O.toSubgroup fun a y m => (mul_mem_cancel_left (inv_mem m)).1 (k a y)
  obtain ⟨N', n3, n4⟩ := in_N (p := p) ρ' c' O.toSubgroup fun a y m => (mul_mem_cancel_left (inv_mem m)).1 (k' a y)
  obtain ⟨σ, s⟩ := l1_res ρ S.toSubgroup (N ⊓ N') fun a _ y m => (mul_mem_cancel_left (inv_mem m)).1 (le (k a y))
  obtain ⟨σ', s'⟩ := l1_res ρ' S.toSubgroup (N ⊓ N') fun a _ y m => (mul_mem_cancel_left (inv_mem m)).1 (le (k' a y))
  have : CompactSpace S.toSubgroup := isCompact_iff_compactSpace.1 S.isClosed.isCompact
  have : CompactSpace (N ⊓ N' :) := isCompact_iff_compactSpace.1 (n1.inter n3).isCompact
  obtain ⟨t, y, fe'⟩ := fo p Q r x hp fe S
  let ε := Subgroup.subgroupOfEquivOfLe (show O.toSubgroup ≤ S.toSubgroup from le)
  have h1 : Continuous ε := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have h2 : Continuous ε.symm := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have cv : Continuous fun z : (N ⊓ N' :) × S.toSubgroup => (z.1.1, z.2.1) := by fun_prop
  have tr : ∀ (a : Q → Q) (b : S.toSubgroup → S.toSubgroup), (∀ y, (b y).1 = a y) → Tr p O.toSubgroup a → Tr p (O.toSubgroup.subgroupOf S.toSubgroup) b := fun a b e o y =>
    (o (ε y)).elim fun z w => ⟨ε.symm z, Subtype.ext (w.1.trans (e _).symm), fun l => w.2 (l.comp ⟨ε.symm.toMonoidHom, h2⟩)⟩
  obtain ⟨m, m0, H⟩ := sm p S.toSubgroup t y hp fe' (N ⊓ N' :) σ σ' (O.comap S.toSubgroup.subtype continuous_subtype_val) (continuous_induced_rng.2 ((c.comp cv).congr fun z => (s _ _).symm))
    (continuous_induced_rng.2 ((c'.comp cv).congr fun z => (s' _ _).symm)) (fun n => ⟨tr _ _ (s n) ((n2 _).1 n.2.1), tr _ _ (s' n) ((n4 _).1 n.2.2)⟩)
    (containsCharacterBall_of_comp ε h1 h2 (fun ψ m => (continuous_subtype_val.tendsto' (1 : (N ⊓ N' :)) 1 rfl).eventually m |>.mono fun a x f n y z z' u v w =>
      x _ (cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 (fun _ => rfl) n) (ε y) (ε z) (ε z') ((congrArg Subtype.val u).trans (s _ _)) ((congrArg Subtype.val v).trans (s' _ _)) w) bl)
  refine ⟨m, m0, fun u o ψ a f b y d z z' e e' => ?_⟩
  obtain ⟨u, o', rfl⟩ := powerCommutatorSubgroup_le_map (N ⊓ N').subtype m (U := Set.univ) (fun a o => ⟨⟨a, (n2 a).2 o.1, (n4 a).2 o.2⟩, trivial, rfl⟩) o
  rw [show z = σ u y from Subtype.ext (e.trans (s _ _).symm), show z' = σ' u y from Subtype.ext (e'.trans (s' _ _).symm)]
  exact H u o' ψ a f b y d
end
variable [IsTopologicalGroup Q] [CompactSpace Q] {J : Set Q}
theorem in_dn (l l' : TowerLevels₃.ProPLevel p J) (φ : Q →* Q) (c : Continuous φ) (j : ∀ y ∈ J, φ y ∈ J) (m : ∀ y ∈ l.O, φ y ∈ l'.O) :
    ∃ f : l.Y.Q →ₜ* l'.Y.Q, ∀ (y : l.O.toSubgroup) (z : l'.O.toSubgroup), z = φ y → f (l.q y) = l'.q z := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let r : l.O.toSubgroup →* l'.O.toSubgroup := (φ.comp l.O.toSubgroup.subtype).codRestrict _ fun y => m y y.2
  have h1 : Continuous r := (c.comp continuous_subtype_val).subtype_mk _
  obtain ⟨f, f1, f2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q (l'.q.comp r) l.con l.sur (l'.con.comp h1) fun u o => l'.ker.ge (klA r h1 (fun y => j y.1) (l.ker.le o))
  exact ⟨⟨f, f1⟩, fun y z e => (f2 y).trans (congrArg l'.q (Subtype.ext e.symm))⟩
variable {X : ClosedCurveField p} {M L : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {C} (G : IsProPCurveGroup p C h)
def inF (h : ProPGrothendieck.Ge M →* Q) (l : TowerLevels₃.ProPLevel p J) (k : ProPGrothendieck.Ge L →* l.Y.Q) : Prop := (∀ z, z ∈ L ↔ ∀ u, h u ∈ l.O → u.1 z = z) ∧ IsProPCurveGroup p ∅ k ∧ ∀ (u : ProPGrothendieck.Ge M) (v : ProPGrothendieck.Ge L) m, (∀ z, u.1 z = v.1 z) → l.q ⟨h u, m⟩ = k v
variable {l : TowerLevels₃.ProPLevel p J} {k : ProPGrothendieck.Ge L →* l.Y.Q} (F : inF h l k)
include F
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem inF.up (u : ProPGrothendieck.Ge M) (m : h u ∈ l.O) : ∃ v : ProPGrothendieck.Ge L, (∀ z, v.1 z = u.1 z) ∧ l.q ⟨h u, m⟩ = k v :=
  (exists_geometric_element_eq_ringEquiv (M := L) u.1.toRingEquiv fun z o => (F.1 z).1 o u m).imp fun v e => ⟨e, F.2.2 u v m fun z => (e z).symm⟩
include G
omit [CompactSpace Q] in
theorem inF.on (η : X.Ω ≃+* X.Ω) (o : ∀ z ∈ L, η z = z) : ∃ u : ProPGrothendieck.Ge M, h u ∈ l.O ∧ ∀ z, u.1 z = η z := by
  have := G.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv (M := M) η fun z m => o z ((F.1 z).2 fun u _ => u.1.commutes ⟨z, m⟩)
  exact ⟨u, (InfiniteGalois.fixingSubgroup_fixedField ⟨l.O.toSubgroup.comap (h.comp ((MonoidHom.id _).codRestrict _ (AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M))), l.O.isClosed.preimage (G.2.1.comp (continuous_id.subtype_mk _))⟩).le
    fun z => (e z).trans (o z ((F.1 z).2 fun w o => z.2 ⟨w.1, o⟩)), e⟩
omit [CompactSpace Q] in
theorem inF.ri (ri : HomologyModPRigidity) (η : X.Ω ≃ₐ[Qb p] X.Ω) (o : ∀ u (m : h u ∈ l.O), ∃ (v : _) (m' : h v ∈ l.O), (∀ z, v.1 (η z) = η (u.1 z)) ∧
    ∀ r : HomSpace p l.Y.Q, (p : ℤ_[p]) ∣ (r (l.q ⟨h v, m'⟩)).toAdd - (r (l.q ⟨h u, m⟩)).toAdd) : ∃ d : ProPGrothendieck.Ge M, h d ∈ l.O ∧ ∀ z, d.1 z = η z := by
  refine F.on G η.toRingEquiv (ri p X.Ω l.Y L k F.2.1 η fun u => ?_)
  obtain ⟨u₀, m, e⟩ := F.on G u.1.toRingEquiv fun z o => u.1.commutes ⟨z, o⟩
  obtain ⟨v₀, m', a, b⟩ := o u₀ m
  obtain ⟨v, c, d⟩ := F.up v₀ m'
  exact ⟨v, fun z => (c _).trans ((a z).trans (congrArg η (e z))), by rwa [← d, ← F.2.2 u₀ u m e]⟩
omit [IsTopologicalGroup Q] [CompactSpace Q] in
theorem inF.xr {s : RingAut X.Ω} {σ : Q → Q} {t : l.Y.Q → l.Y.Q} (a : ActsByRelation h s (σ · = ·)) (b : ActsByRelation k s (t · = ·)) (y z : l.O.toSubgroup) (e : z = σ y) : t (l.q y) = l.q z := by
  obtain ⟨y, m⟩ := y
  obtain ⟨z, m'⟩ := z
  obtain ⟨u, rfl⟩ := G.2.2.1 y
  obtain ⟨v, c, d⟩ := a u
  obtain rfl : z = h v := e.trans d
  obtain ⟨u', c1, d1⟩ := F.up u m
  obtain ⟨v', c2, d2⟩ := F.up v m'
  rw [d1, d2]
  exact q2_u b fun z => by rw [c1, c2, c]
omit [CompactSpace Q] in
theorem inF.tr : ∃ D, Cv L D ∧ ∀ (s : RingAut X.Ω) (σ : Q → Q), ActsByRelation h s (σ · = ·) → (ActsByRelation (.id (ProPGrothendieck.Ge L)) s fun y z => ∀ r : HomSpace p (ProPGrothendieck.Ge L), MaxProPUnramifiedKernel L D p ≤ r.ker → r z = r y) → Tr p l.O.toSubgroup σ := by
  have := G.1.2.2.2.1
  have := F.2.1.1.2.2.2.1
  have le : M ≤ L := fun z m => (F.1 z).2 fun u _ => u.1.commutes ⟨z, m⟩
  obtain ⟨ρ, r1, -, r2, r3, -⟩ := klR (L := M) (C := C) (M := L) (fun _ => .rfl) (inclusion le : M →+* L) fun _ => rfl
  have mm : ∀ v, h (ρ v) ∈ l.O := fun v => (F.on G v.1.toRingEquiv fun z o => v.1.commutes ⟨z, o⟩).elim fun u o => (geometric_group_ext fun z => (o.2 z).trans (r2 v z).symm : u = ρ v) ▸ o.1
  refine ⟨_, ⟨F.2.1.1.1, F.2.1.1.2.1, F.2.1.1.2.2.1, this, klF le F.2.1.1.1 G.1.2.2.2.2⟩, fun s σ a b ⟨y, m⟩ => ?_⟩
  obtain ⟨u, rfl⟩ := G.2.2.1 y
  obtain ⟨u', c, -⟩ := F.up u m
  obtain rfl : u = ρ u' := geometric_group_ext fun z => (c z).symm.trans (r2 _ z).symm
  obtain ⟨v, d, e⟩ := b u'
  refine ⟨⟨_, mm v⟩, (q2_u a fun z => by rw [r2, r2, d]).symm, fun r => e (r.comp ⟨(h.comp ρ).codRestrict _ mm, (G.2.1.comp r1).subtype_mk _⟩) fun t o => ?_⟩
  rw [klP] at o
  exact (congrArg r (Subtype.ext (show h (ρ t) = 1 from G.2.2.2.ge ((klP p).ge (klA ρ r1 r3.ge o))))).trans (map_one r)
theorem in_end (ri : HomologyModPRigidity) {L' : IntermediateField (Qb p) X.Ω} {l' : TowerLevels₃.ProPLevel p J} {k' : ProPGrothendieck.Ge L' →* l'.Y.Q} (F' : inF h l' k') (tp : ∀ y, y ∈ l'.O) (S : OpenNormalSubgroup Q) (φ : Q →* Q) (cJ : ∀ q, ∀ y ∈ J, q * y * q⁻¹ ∈ J)
    (θ : X.Ω ≃ₐ[Qb p] X.Ω) (mφ : ∀ y ∈ S, φ y ∈ l.O) (U1 : ∀ u v : ProPGrothendieck.Ge M, h u ∈ S → (∀ z, v.1 (θ z) = θ (u.1 z)) → ∀ (r : HomSpace p l.Y.Q) (y y' : l.O.toSubgroup), y = h v → y' = φ (h u) → r (l.q y) = r (l.q y'))
    (U2 : ∀ u, h u ∈ S → ∃ v, h v ∈ l.O ∧ ∀ z, v.1 (θ z) = θ (u.1 z)) (U3 : ∀ v, h v ∈ l.O → ∃ u, h u ∈ S ∧ ∀ z, v.1 (θ z) = θ (u.1 z))
    (P : ∀ (r : HomSpace p Q) y, (p : ℤ_[p]) ∣ (r (φ y)).toAdd - (r y).toAdd) : ∃ d, ∀ y, (φ y)⁻¹ * (d * y * d⁻¹) ∈ l.O := by
  have A : ∀ g, ∃ w : ProPGrothendieck.Ge M, (∀ z, w.1 (θ z) = θ (g.1 z)) ∧ (φ (h g))⁻¹ * h w ∈ l.O := fun g => by
    obtain ⟨g', e⟩ := G.2.2.1 (φ (h g))
    obtain ⟨f, hf⟩ := in_dn l l (MulAut.conj (h g')⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj _) (cJ _) fun y m => l.O.isNormal'.1 y m _
    obtain ⟨d, m, c⟩ := F.ri G ri (((θ.symm.trans (g.1.restrictScalars _)).trans θ).trans (g'.1.restrictScalars _).symm) fun v m => by
      obtain ⟨u, m1, c1⟩ := U3 v m
      have m2 : h (g * u * g⁻¹) ∈ S := by rw [map_mul, map_mul, map_inv]; exact S.isNormal'.1 _ m1 _
      obtain ⟨w, m3, c2⟩ := U2 _ m2
      have m4 : h (g'⁻¹ * w * g') ∈ l.O := by rw [map_mul, map_mul, map_inv]; exact l.O.isNormal'.conj_mem' _ m3 _
      refine ⟨_, m4, θ.surjective.forall.2 fun z => ?_, fun r => ?_⟩
      · have := c2 (g.1 z)
        simp at this
        simp [c1, this]
      · rw [← hf ⟨_, m3⟩ _ (by simp), U1 _ _ m1 c1 r _ ⟨_, mφ _ m1⟩ rfl rfl, ← hf ⟨_, mφ _ m2⟩ ⟨_, mφ _ m1⟩ (by simp [e, mul_assoc]), show r (f _) = r (f _) from U1 _ _ m2 c2 (r.comp f) ⟨_, m3⟩ ⟨_, mφ _ m2⟩ rfl rfl, sub_self]
        exact dvd_zero _
    exact ⟨g' * d, fun z => by rw [geometric_group_mul_apply, c]; simp, by rwa [map_mul, e, inv_mul_cancel_left]⟩
  obtain ⟨f, hf⟩ := in_dn l l' (.id Q) continuous_id (fun _ o => o) fun y _ => tp y
  obtain ⟨d, -, c⟩ := F'.ri G ri θ fun u _ => by
    obtain ⟨w, a, -⟩ := A u
    refine ⟨w, tp _, a, fun r => ?_⟩
    let r' : HomSpace p Q := r.comp ⟨l'.q.comp ((MonoidHom.id Q).codRestrict _ tp), l'.con.comp (continuous_id.subtype_mk _)⟩
    have := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
    have m : h (u ^ S.toSubgroup.index) ∈ S := by rw [map_pow]; exact S.toSubgroup.pow_index_mem _
    obtain ⟨v, m', b⟩ := U2 _ m
    have pw : ∀ (n : ℕ) z, (w ^ n).1 (θ z) = θ ((u ^ n).1 z) := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n o => exact fun z => by rw [pow_succ, pow_succ, geometric_group_mul_apply, geometric_group_mul_apply, a, o]
    have e : r' (h w) = r' (φ (h u)) := multiplicative_padicInt_eq_of_pow_eq (Subgroup.index_ne_zero_of_finite (H := S.toSubgroup)) (by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, ← show v = w ^ _ from geometric_group_ext (θ.surjective.forall.2 fun z => (b z).trans (pw _ z).symm)]
      exact (congrArg r (hf ⟨_, m'⟩ _ rfl).symm).trans ((U1 _ _ m b (r.comp f) _ ⟨_, mφ _ m⟩ rfl rfl).trans (congrArg r (hf _ _ rfl))))
    exact (e ▸ P r' (h u) :)
  refine ⟨h d, G.2.2.1.forall.2 fun g => ?_⟩
  obtain ⟨w, a, b⟩ := A g
  rwa [← map_mul, ← show w * d = d * g from geometric_group_ext fun z => by rw [geometric_group_mul_apply, geometric_group_mul_apply, c, c, a], map_mul, mul_inv_cancel_right]
end ProPGrothendieck.CurveTowers.A
