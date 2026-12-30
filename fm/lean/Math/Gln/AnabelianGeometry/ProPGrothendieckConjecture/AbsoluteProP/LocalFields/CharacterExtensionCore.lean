import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityCharacters

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Filter Topology
theorem o3_tor {E A : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group A] {p : ℕ} {H : Subgroup E} (c : IsCompact (H : Set E)) (h : ProPResidual₃ p H = ⊥) (f : H →* A) (l : IsLocallyConstant f) :
    ∃ n, ∀ x, f x ^ p ^ n = 1 := by
  classical
  have := isCompact_iff_compactSpace.1 c
  have : CompactSpace H := this
  have h := (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).1 h
  let I := {U : Subgroup H | U.Normal ∧ IsOpen (U : Set H) ∧ ∃ e, U.index = p ^ e}
  obtain ⟨t, ht⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((l.isOpen_fiber 1).isClosed_compl.isCompact) (fun U : I => (U.1 : Set H)) (fun U => U.1.isClosed_of_isOpen U.2.2.1) (by
    refine Set.eq_empty_of_forall_notMem fun x ⟨a, b⟩ => a ?_
    have : x ∈ sInf I := Subgroup.mem_sInf.2 fun U m => Set.mem_iInter.1 b ⟨U, m⟩
    rw [h, Subgroup.mem_bot] at this
    simp [this])
  choose e he using fun U : I => U.2.2.2
  refine ⟨t.sup e, fun x => by_contra fun n => (Set.eq_empty_iff_forall_notMem.1 ht) (x ^ p ^ t.sup e) ⟨by simpa using n, Set.mem_iInter₂.2 fun U m => ?_⟩⟩
  have := U.2.1
  obtain ⟨k, hk⟩ := pow_dvd_pow p (Finset.le_sup (f := e) m)
  rw [hk, pow_mul, ← he]
  exact pow_mem (U.1.pow_index_mem x) k
theorem isLocallyConstant_of_uncurry_of_compactSpace {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] {F : X → Y → Z} (h : IsLocallyConstant F.uncurry) : IsLocallyConstant F := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (isCompact_univ.eventually_forall_of_forall_eventually (P := fun a y => F a y = F x y) fun y _ => ?_).mono fun a m => funext fun y => m y trivial
  filter_upwards [h.eventually_eq (x, y), (h.comp_continuous (f := fun z : X × Y => (x, z.2)) (by fun_prop)).eventually_eq (x, y)] with z a b
  exact a.trans b.symm
variable {p : ℕ} [hp : Fact p.Prime]
theorem isLocallyConstant_smul₂ {X : Type} [TopologicalSpace X] {a : X → G0 p} {b : X → (Qb p)ˣ} (ca : Continuous a) (cb : IsLocallyConstant b) : IsLocallyConstant fun x => a x • b x := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [cb.eventually_eq x, ((f3_lc (b x)).comp_continuous ca).eventually_eq x] with z u v
  rw [u]; exact v
theorem map_subgroup_mem_characterKernelMod {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] {H : Subgroup E} {H' : Subgroup E'} {n : ℕ} (r : H →* E') (c : Continuous r) (m : ∀ x, r x ∈ H') (u : H) (h : u.1 ∈ CharacterKernelMod n H) :
    r u ∈ CharacterKernelMod n H' := by
  obtain ⟨v, a, b⟩ := h
  obtain rfl : v = u := Subtype.ext b
  exact ⟨⟨_, m v⟩, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a ⟨f.1.comp (r.codRestrict _ m), f.2.comp_continuous (c.subtype_mk _)⟩, rfl⟩
omit hp in
theorem pow_and_commutator_mem_characterKernelMod {E : Type} [Group E] [TopologicalSpace E] {H : Subgroup E} {x : E} (h : x ∈ H) : x ^ p ∈ CharacterKernelMod p H ∧ ∀ y ∈ H, x * y * x⁻¹ * y⁻¹ ∈ CharacterKernelMod p H :=
  ⟨⟨⟨x, h⟩ ^ p, Subgroup.mem_iInf.2 fun f => by
    rw [MonoidHom.mem_ker, map_pow]; apply Multiplicative.toAdd.injective; simp, rfl⟩,
  fun y k => ⟨⟨x, h⟩ * ⟨y, k⟩ * ⟨x, h⟩⁻¹ * ⟨y, k⟩⁻¹, Subgroup.mem_iInf.2 fun f => by rw [MonoidHom.mem_ker]; simp only [map_mul, map_inv]; simp, rfl⟩⟩
section
variable {G E A : Type} [Group G] [TopologicalSpace G] [Group E] [CommGroup A] [MulDistribMulAction G A] {T : Subgroup G} {f : G → A}
def o3_hom (h : IsEquivariantCharacterOn T f) : T →* A := MonoidHom.mk' (fun t => f t) fun a b => (h.2 a a.2).1 b b.2
theorem o3_one (h : IsEquivariantCharacterOn T f) : f 1 = 1 := map_one (o3_hom h)
theorem o3_lc {X : Type} [TopologicalSpace X] (h : IsEquivariantCharacterOn T f) {a : X → G} (c : Continuous a) (m : ∀ x, a x ∈ T) : IsLocallyConstant fun x => f (a x) :=
  h.1.comp_continuous (c.subtype_mk m)
variable {N : Subgroup G} [N.Normal] (π : G →* E)
def conjOnImage (g : G) : N.map π →* N.map π := MonoidHom.mk' (fun u => ⟨π g * u * (π g)⁻¹, by
  obtain ⟨_, n, h, rfl⟩ := u
  exact ⟨_, Subgroup.Normal.conj_mem inferInstance n h g, by simp⟩⟩) fun u v => Subtype.ext (by simp [mul_assoc])
variable (σ : N.map π →* G)
def o3_D (g : G) (u : N.map π) : G := g * σ u * g⁻¹ * (σ (conjOnImage π g u))⁻¹
omit [TopologicalSpace G] in
theorem o3_D1 (g : G) (u v) : o3_D π σ g (u * v) = o3_D π σ g u * (σ (conjOnImage π g u) * o3_D π σ g v * (σ (conjOnImage π g u))⁻¹) := by
  simp only [o3_D, map_mul]; group
omit [TopologicalSpace G] in
theorem o3_D2 (g h : G) (u) : o3_D π σ (g * h) u = g * o3_D π σ h u * g⁻¹ * o3_D π σ g (conjOnImage π h u) := by
  have : conjOnImage π (g * h) u = conjOnImage π g (conjOnImage π h u) := Subtype.ext (by simp [conjOnImage, mul_assoc])
  simp only [o3_D, this]; group
omit [TopologicalSpace G] in
theorem o3_D0 (hσ : ∀ u, σ u ∈ N ∧ π (σ u) = u) (g u) : o3_D π σ g u ∈ N ⊓ π.ker :=
  ⟨Subgroup.mul_mem _ (Subgroup.Normal.conj_mem inferInstance _ (hσ u).1 g) (Subgroup.inv_mem _ (hσ _).1), by simp [o3_D, (hσ _).2, conjOnImage]⟩
theorem o3_mul [T.Normal] (h : IsEquivariantCharacterOn T f) (fix : ∀ u, ∀ t ∈ T, σ u • f t = f t) {g u v} (a : o3_D π σ g u ∈ T) (b : o3_D π σ g v ∈ T) :
    f (o3_D π σ g (u * v)) = f (o3_D π σ g u) * f (o3_D π σ g v) := by
  rw [o3_D1, (h.2 _ a).1 _ (Subgroup.Normal.conj_mem inferInstance _ b _), (h.2 _ b).2, fix _ _ b]
theorem o3_in (hσ : ∀ u, σ u ∈ N ∧ π (σ u) = u) (h : IsEquivariantCharacterOn (N ⊓ π.ker) f) (fix : ∀ u, ∀ t ∈ N ⊓ π.ker, σ u • f t = f t) {n} (hn : n ∈ N) (u) : f (o3_D π σ n u) = 1 := by
  let γ : N.map π := ⟨π n, n, hn, rfl⟩
  have m : n * (σ γ)⁻¹ ∈ N ⊓ π.ker := ⟨Subgroup.mul_mem _ hn (Subgroup.inv_mem _ (hσ _).1), by simp [(hσ _).2, γ]⟩
  have : o3_D π σ n u = n * (σ γ)⁻¹ * (σ (γ * u * γ⁻¹) * (n * (σ γ)⁻¹)⁻¹ * (σ (γ * u * γ⁻¹))⁻¹) := by
    rw [o3_D, show conjOnImage π n u = γ * u * γ⁻¹ from rfl]; simp only [map_mul, map_inv]; group
  rw [this, (h.2 _ m).1 _ (Subgroup.Normal.conj_mem inferInstance _ (Subgroup.inv_mem _ m) _), (h.2 _ (Subgroup.inv_mem _ m)).2, fix _ _ (Subgroup.inv_mem _ m), ← (h.2 _ m).1 _ (Subgroup.inv_mem _ m), mul_inv_cancel, o3_one h]
theorem continuous_sectionDefect_uncurry [TopologicalSpace E] [IsTopologicalGroup E] [IsTopologicalGroup G] (c : Continuous π) (c' : Continuous σ) : Continuous (o3_D π σ).uncurry := by
  have : Continuous fun z : G × N.map π => conjOnImage π z.1 z.2 := Continuous.subtype_mk (by fun_prop) _
  unfold o3_D Function.uncurry
  fun_prop
end
theorem o3_core (l1 : L1) (l4 : L4) (bu : BU) (o1 : O1) {G : Subgroup (G0 p)} (hG : IsOpen (G : Set (G0 p))) {E : Type} [Group E] [TopologicalSpace E] [Pf E] {N : Subgroup G} [N.Normal] (cN : IsClosed (N : Set G))
    (hN : ∀ n ∈ N, n.1 ∈ WildInertia₂ p ∧ n.1 ∈ CyclotomicCharacterKernel p) (π : G →* E) (c : Continuous π) (σ : N.map π →* G) (c' : Continuous σ) (hσ : ∀ u, σ u ∈ N ∧ π (σ u) = u) (T : Subgroup G)
    (hT : T = N ⊓ π.ker ⊓ (CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G) : T.Normal ∧ ((CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G).Normal ∧ IsClosed (CharacterKernelMod p (G ⊓ WildInertia₂ p) : Set (G0 p)) ∧ (∀ u : N.map π, u.1 ∈ CharacterKernelMod p (N.map π) → (σ u).1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) ∧ ∀ g, o3_D π σ g u ∈ T) ∧
      ∀ f : G → (Qb p)ˣ, IsEquivariantCharacterOn T f → ∃ n, (∀ t ∈ T, f t ^ p ^ n = 1 ∧ f (t ^ p) ^ p = f t ^ p ^ 2) ∧ (∀ r ∈ N ⊓ π.ker, (f (r ^ p) ^ p) ^ p ^ n = 1) ∧ IsEquivariantCharacterOn (N ⊓ π.ker) fun r => f (r ^ p) ^ p := by
  obtain ⟨nW, cW⟩ := (l1 p).2.2.2.2 (WildInertia₂ p) (by simp)
  have cG := G.isClosed_of_isOpen hG
  have cK := ((bu p (G0 p) (G ⊓ WildInertia₂ p) (cG.inter cW)).1 p).1
  have nK : ((CharacterKernelMod p (G ⊓ WildInertia₂ p)).subgroupOf G).Normal := ⟨fun x h g => map_subgroup_mem_characterKernelMod (H' := G ⊓ WildInertia₂ p) ((MulAut.conj g.1).toMonoidHom.comp (G ⊓ WildInertia₂ p).subtype) (by
    change Continuous fun y : ↥(G ⊓ WildInertia₂ p) => g.1 * y.1 * g.1⁻¹; fun_prop) (fun y => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ g.2 y.2.1) (Subgroup.inv_mem _ g.2), nW.conj_mem _ y.2.2 _⟩) ⟨x.1, f3_le _ _ h⟩ h⟩
  have nT : T.Normal := hT ▸ inferInstance
  have s1 : ∀ u : N.map π, u.1 ∈ CharacterKernelMod p (N.map π) → (σ u).1 ∈ CharacterKernelMod p (G ⊓ WildInertia₂ p) := map_subgroup_mem_characterKernelMod (G.subtype.comp σ) (continuous_subtype_val.comp c') fun x => ⟨(σ x).2, (hN _ (hσ x).1).1⟩
  have mR : ∀ r ∈ N ⊓ π.ker, r ^ p ∈ T ∧ ∀ s ∈ N ⊓ π.ker, r * s * r⁻¹ * s⁻¹ ∈ T := fun r h => hT ▸ ⟨⟨pow_mem h p, (pow_and_commutator_mem_characterKernelMod (H := G ⊓ WildInertia₂ p) ⟨r.2, (hN r h.1).1⟩).1⟩, fun s k =>
    ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ h k) (Subgroup.inv_mem _ h)) (Subgroup.inv_mem _ k), (pow_and_commutator_mem_characterKernelMod (H := G ⊓ WildInertia₂ p) ⟨r.2, (hN r h.1).1⟩).2 _ ⟨s.2, (hN s k.1).1⟩⟩⟩
  refine ⟨nT, nK, cK, fun u h => ⟨s1 u h, fun g => hT ▸ ⟨o3_D0 π σ hσ g u, Subgroup.mul_mem _ (nK.conj_mem _ (s1 u h) g) (Subgroup.inv_mem _ (s1 _ ?_))⟩⟩, fun f hf => ?_⟩
  · exact map_subgroup_mem_characterKernelMod ((N.map π).subtype.comp (conjOnImage π g)) (by change Continuous fun y : N.map π => π g * y.1 * (π g)⁻¹; fun_prop) (fun x => (conjOnImage π g x).2) u h
  have : CompactSpace G := isCompact_iff_compactSpace.1 cG.isCompact
  have cT : IsClosed (T : Set G) := hT ▸ (cN.inter (isClosed_singleton.preimage c)).inter (cK.preimage continuous_subtype_val)
  have oT : ProPResidual₃ p T = ⊥ := by
    have := ((bu p G T cT).2.2.2.2.2.2 _ G.subtype continuous_subtype_val).1
    refine (Subgroup.map_eq_bot_iff_of_injective _ G.subtype_injective).1 (eq_bot_iff.2 (this ▸ l4 p ▸ ((bu p _ _ cW).2.2.2.2.1 _ ?_).1))
    rintro _ ⟨t, h, rfl⟩
    exact (hN t (hT ▸ h :).1.1).1
  obtain ⟨n, hn⟩ := o3_tor cT.isCompact oT (o3_hom hf) hf.1
  have TR : T ≤ N ⊓ π.ker := hT ▸ inf_le_left
  obtain ⟨τ, hτ⟩ := o1 p N _ ((N ⊓ π.ker).subgroupOf N) (T.subgroupOf N) ((o3_hom hf).comp ((N.subtype.comp (T.subgroupOf N).subtype).codRestrict T fun x => x.2)) (Subgroup.comap_mono TR)
    (fun x t => ⟨⟨x * t * x⁻¹, nT.conj_mem _ t.2 _⟩, rfl, ((hf.2 _ t.2).2 x).trans (smul_eq_of_mem_cyclotomicCharacterKernel (hN _ x.2).2 (hn ⟨_, t.2⟩))⟩) fun r h => ⟨(mR _ h).1, fun s k => (mR _ h).2 _ k⟩
  have e : ∀ r (h : r ∈ N ⊓ π.ker), τ ⟨⟨r, h.1⟩, h⟩ = f (r ^ p) ^ p := fun r h => hτ _ ⟨⟨r, h.1⟩ ^ p, (mR r h).1⟩ rfl
  refine ⟨n, fun t h => ⟨hn ⟨t, h⟩, by rw [sq, pow_mul]; exact congrArg (· ^ p) (map_pow (o3_hom hf) ⟨t, h⟩ p)⟩, fun r h => ?_,
    (o3_lc hf (by fun_prop) fun x : ↥(N ⊓ π.ker) => (mR _ x.2).1).comp (· ^ p), fun x h => ⟨fun y k => ?_, fun g => ?_⟩⟩
  · rw [← pow_mul, mul_comm, pow_mul]; exact (congrArg (· ^ p) (hn ⟨_, (mR r h).1⟩)).trans (one_pow _)
  · simp only [← e _ h, ← e _ k, ← e _ (Subgroup.mul_mem _ h k), ← map_mul]; rfl
  · simp only [conj_pow, (hf.2 _ (mR x h).1).2, smul_pow']
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
