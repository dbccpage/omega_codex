import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicMayerVietoris
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology
open Forms.Rigidity (genus RiemannExistence)
open scoped Pointwise

section groups
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {Γ : Cut G}

theorem infinite_quotient [Nonempty Γ.Edge] (R : Γ.IsRigid) (v : Γ.Vertex) :
    Infinite (G ⧸ Γ.group v) := by
  refine ⟨fun _ => ?_⟩
  have := (Γ.group v).finiteIndex_of_finite_quotient
  let N := (Γ.group v).normalCore
  have n0 : N.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨ν, hν, hd⟩ := exists_vertexFunction (p := 2) Γ 1 (fun _ => .const 1) (by simp)
  have const (g) : ν v g = ν v 1 := by
    have pow (n : ℕ) : ν v (g ^ n) = ν v 1 + n * (ν Γ.root g - ν Γ.root 1) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', hν.shift (by simp [hd]), ih]; push_cast; ring
    have : ν Γ.root g - ν Γ.root 1 = 0 := by
      simpa [pow, n0] using hν.2 v 1 _ (Subgroup.normalCore_le _ (N.pow_index_mem g))
    simpa [this] using pow 1
  have noLoop (e) (h : v = Γ.vertex (.inl (e, false))) (h' : v = Γ.vertex (.inl (e, true))) : False := by
    simpa [difference, ← h, ← h', const (Γ.path e)] using congrFun₂ hd e 1
  obtain ⟨e⟩ := ‹Nonempty Γ.Edge›
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N.index + 1)
  obtain ⟨y, hy, y1, pro⟩ := R.exists_proP (.inl (e, true)) p prime
  obtain ⟨m, hm⟩ := pro.exists_pow_mem
    (N.isOpen_of_isClosed_of_finiteIndex (Subgroup.normalCore_isClosed _ (Γ.isClosed v)))
  have mem : y ∈ N := (QuotientGroup.eq_one_iff y).1 <|
    (pow_eq_one_iff_of_coprime ((Nat.coprime_of_lt_prime n0 hp prime).pow_left m)).1
      ⟨(QuotientGroup.eq_one_iff _).2 hm, pow_card_eq_one'⟩
  have all (g) : g ∈ Γ.group v := by
    obtain h | ⟨e, _ | _, _, h, h', -⟩ := adjacent R (b := 1) (g := 1) (g' := g) (v := v) (w := v) y1
      (f := .inl (e, true)) (by simpa) (by simpa using mem 1) (by simpa using mem g⁻¹)
    exacts [by simpa using h, (noLoop e h h').elim, (noLoop e h' h).elim]
  exact noLoop e (R.vertex _ v 1 fun _ _ => all _).1.symm (R.vertex _ v 1 fun _ _ => all _).1.symm

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem exists_relIndex_le {D : Subgroup G} (hD : IsClosed (D : Set G)) [Infinite (G ⧸ D)] (n : ℕ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ O : Subgroup G, O.Normal → O.FiniteIndex → (O : Set G) ⊆ U →
      O.relIndex D * n ≤ O.index := by
  let f := Infinite.natEmbedding (G ⧸ D)
  have (i j : Fin n) : ∀ᶠ x in 𝓝 1, (f i).out⁻¹ * (f j).out * x⁻¹ ∈ D → i = j := by
    by_cases e : i = j
    · simp [e]
    filter_upwards [(hD.preimage (f := fun x => (f i).out⁻¹ * (f j).out * x⁻¹)
      (by fun_prop)).compl_mem_nhds (x := 1) (by simpa [← QuotientGroup.eq, Fin.val_inj])]
      with x h h' using (h h').elim
  refine ⟨_, eventually_all.2 fun i => eventually_all.2 (this i), fun O _ _ hO => ?_⟩
  have : (D ⊔ O).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  rw [← Subgroup.relIndex_mul_index (le_sup_right : O ≤ D ⊔ O), Subgroup.relIndex_sup_right]
  refine Nat.mul_le_mul_left _ <| (Nat.card_fin n).ge.trans <|
    Nat.card_le_card_of_injective (fun i => ((f i).out : G ⧸ D ⊔ O)) fun i j e => ?_
  obtain ⟨d, hd, x, hx, e⟩ := Subgroup.mem_sup_of_normal_right.1 (QuotientGroup.eq.1 e)
  exact hO hx i j (by simpa [← e])

variable (Γ) in
theorem exists_generators [T2Space G] (v : Γ.Vertex) : ∃ r, ∀ O : Subgroup G, IsOpen (O : Set G) →
    ∃ T : Finset G, T.card ≤ O.relIndex (Γ.group v) * r ∧ (T : Set G) ⊆ O ∧
      ∀ H : Subgroup G, IsClosed (H : Set G) → (T : Set G) ⊆ H → O ⊓ Γ.group v ≤ H := by
  classical
  have : CompactSpace (Γ.group v) := isCompact_iff_compactSpace.1 (Γ.isClosed v).isCompact
  obtain ⟨g, n, a, b, c, -, -, h, -⟩ := Γ.piece v
  let ψ := FreeGroup.lift (Sum.elim (Sum.elim a b) c)
  have dense := Layers.Cusps.topologicalClosure_eq_top h (H := ψ.range)
    (fun i => ⟨.of (.inl (.inl i)), by simp [ψ]⟩) (fun i => ⟨.of (.inl (.inr i)), by simp [ψ]⟩)
    fun i => ⟨.of (.inr i), by simp [ψ]⟩
  let φ := (Γ.group v).subtype.comp ψ
  obtain ⟨S, -, hS⟩ := Group.rank_spec (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))
  refine ⟨S.card, fun O hO => ?_⟩
  have := O.quotient_finite_of_isOpen hO
  have := O.finiteIndex_of_finite_quotient
  have ne (D : Subgroup G) : O.relIndex D ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have : (O.comap φ).FiniteIndex := ⟨Subgroup.index_comap O φ ▸ ne _⟩
  obtain ⟨T, card, hT⟩ := (O.comap φ).exists_finset_card_le_mul hS
  refine ⟨T.image (φ ·.1), Finset.card_image_le.trans (card.trans (Nat.mul_le_mul_right _ ?_)),
    Finset.forall_mem_image.2 fun x _ => x.2, fun H hH le x hx => ?_⟩
  · rw [Subgroup.index_comap]
    exact Subgroup.relIndex_le_of_le_right (fun _ ⟨x, e⟩ => e ▸ (ψ x).2) (ne _)
  refine hH.closure_subset_iff.2 ?_
    (hO.inter_closure ⟨hx.1, closure_subtype.1 (dense.ge (Subgroup.mem_top ⟨x, hx.2⟩))⟩)
  rintro _ ⟨hy, _, ⟨y, rfl⟩, rfl⟩
  exact (Subgroup.closure_le (H.comap (φ.comp (O.comap φ).subtype))).2
    (fun t ht => le (Finset.mem_image_of_mem _ ht)) (hT.ge (Subgroup.mem_top ⟨y, hy⟩))

end groups

namespace GeometricCover
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {X : Extension K} {Γ : Cut X.Δ}
  (N : GeometricCover p X) (hΓ : X.Keeps Γ) (R : Γ.IsRigid)

theorem conj_mem_inertia (γ δ : Gal(N.Ω/N.F)) (h : δ ∈ inertia p N.F N.Ω) :
    γ⁻¹ * δ * γ ∈ inertia p N.F N.Ω := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', h⟩ := w.exists_over (γ⁻¹.toAlgHom.restrictScalars (PadicAlgCl p))
  have : γ⁻¹ • w.ring = w'.ring := Forms.Rigidity.smul_valuationSubring_eq_iff.2 fun x => (h x).symm
  exact ⟨w', by rw [← this, mul_smul, mul_smul, smul_inv_smul, hw]⟩

include hΓ R

theorem isInvariantCharacter {M : Subgroup Gal(N.Ω/N.F)} {ν : Γ.Vertex → X.Δ → ℤ_[p]}
    (hM : IsOpen (M : Set Gal(N.Ω/N.F))) (hI : inertia p N.F N.Ω ⊆ M) (hν : IsVertexFunction Γ ν)
    (lc : ∀ e, IsLocallyConstant (difference Γ ν e))
    (h : ∀ γ ∈ M, ∀ e g, difference Γ ν e (N.ρ γ * g) = difference Γ ν e g) :
    IsInvariantCharacter p M fun γ => ν Γ.root (N.ρ γ) - ν Γ.root 1 := by
  refine ⟨hM, ((hν.1 _).comp N.continuous).sub continuous_const, fun γ hγ δ _ => ?_,
    fun γ hγ => ⟨hI hγ, ?_⟩, fun s => ?_⟩
  · rw [map_mul, hν.shift (h γ hγ)]
    ring
  · obtain e | ⟨I, hI', m⟩ := N.cuspidal γ hγ
    · simp [e]
    obtain ⟨j, d, rfl⟩ := Eq.le hΓ.isCut hI'
    simpa [mul_assoc, hν.shift (h γ (hI hγ))] using
      hν.2 _ d _ (Tree.procyclicClosure_le_group Γ _ (mem_procyclicClosure_conj.1 (coe_mem_procyclicClosure.1 m)))
  · exact (N.lifts s _ (hν.eventually_shift_eq hΓ R lc)).mono fun _ ⟨ε, a, b, e, he, conj⟩ =>
      ⟨ε, a, b, fun γ hγ γ' hγ' c => he _ _ _ (hν.shift (h γ hγ) _) fun g => by
        rw [← conj γ γ' c, hν.shift (h γ' hγ')]⟩

theorem false_of_generators (cocycles : EssentialCocyclesExist) (normal : N.ρ.range.Normal)
    (hg : 2 ≤ genus (PadicAlgCl p) N.F) (T : Γ.Vertex → Finset X.Δ)
    (card : ∀ v, (T v).card < genus (PadicAlgCl p) N.F) (le : ∀ v, (T v : Set X.Δ) ⊆ N.ρ.range)
    (hT : ∀ v (H : Subgroup X.Δ), IsClosed (H : Set X.Δ) → (T v : Set X.Δ) ⊆ H →
      N.ρ.range ⊓ Γ.group v ≤ H) : False := by
  classical
  have := N.ρ.range.quotient_finite_of_isOpen N.isOpen
  have : Nonempty Γ.Vertex := ⟨Γ.root⟩
  obtain ⟨A, ax, tate, z, hc, hz, coboundary, ε, hε, far⟩ := cocycles p N.F N.Ω
    (Γ.Vertex × X.Δ ⧸ N.ρ.range)
    (fun i => (T i.1).image fun t => Function.invFun N.ρ (i.2.out * t * i.2.out⁻¹)) hg
    fun i => Finset.card_image_le.trans_lt (card _)
  have z1 : z 1 = 0 := by simpa using hz 1 1
  have mul (γ δ) (x : A) : (γ * δ) • x + z (γ * δ) = γ • (δ • x + z δ) + z γ := by
    rw [hz, mul_smul, smul_add, add_assoc]
  refine (exists_almost_fixed (isOpenMap_of_isOpen_range N.continuous N.isOpen)
    (fun M ν a b c d e => tate M _ (N.isInvariantCharacter hΓ R a b c d e)) N.conj_mem_inertia ax hc hz
    (fun v g => ?_) hε).elim fun x hx => (far x).elim fun γ => (hx γ).not_gt
  obtain ⟨x, hx⟩ := coboundary (v, g)
  obtain ⟨δ, hδ⟩ := QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (g : X.Δ ⧸ N.ρ.range)).symm
  dsimp only at hx
  generalize (g : X.Δ ⧸ N.ρ.range).out = q at hx hδ
  let H : Subgroup Gal(N.Ω/N.F) :=
    { carrier := {γ | γ • x + z γ = x}
      one_mem' := by simp [z1]
      mul_mem' {a b} (ha : _ = _) (hb : _ = _) := (mul a b x).trans (by rw [hb, ha])
      inv_mem' {a} (ha : _ = _) := by simpa [ha, z1] using (mul a⁻¹ a x).symm }
  have hH : IsClosed (H : Set Gal(N.Ω/N.F)) := isClosed_eq
    ((continuous_orbit fun ε hε => (ax x ε hε).imp fun _ h => ⟨h.1, h.2.1⟩).add hc) continuous_const
  have fixed {γ} (h : δ⁻¹ * γ * δ ∈ H) : γ • (δ • x + z δ) + z γ = δ • x + z δ := by
    rw [← mul, show γ * δ = δ * (δ⁻¹ * γ * δ) by group, mul, show _ = x from h]
  refine ⟨_, fun γ hγ => fixed (hx _ (.inr (N.conj_mem_inertia δ γ hγ))), fun γ hγ => fixed ?_⟩
  rw [← Subgroup.comap_map_eq_self (N.ker_le H hH fun γ h _ => hx γ (.inr h))]
  have := hT v ((H.map N.ρ).comap (MulAut.conj q).toMonoidHom)
    ((hH.isCompact.image N.continuous).isClosed.preimage (IsTopologicalGroup.continuous_conj q))
    (fun t ht => ⟨_, hx _ (.inl (Finset.mem_image_of_mem _ ht)),
      Function.invFun_eq (normal.conj_mem t (le v ht) q)⟩) ⟨normal.conj_mem' _ ⟨γ, rfl⟩ g, hγ⟩
  simpa [hδ, div_eq_mul_inv, mul_assoc] using this

end GeometricCover

theorem not_keeps [RiemannExistence] (cocycles : EssentialCocyclesExist)
    (fillings : Weights.FillingsExist) {K : Type} [Field K] [NumberField K] {X : Extension K}
    {u : Place K} (hX : X.IsHyperbolic) (h : X.HasModelNear u) {Γ : Cut X.Δ} (R : Γ.IsRigid) :
    ¬ X.Keeps Γ := by
  intro hΓ
  have := hΓ.edge
  have := infinite_quotient R
  obtain ⟨p, _, N₀, top⟩ := GeometricCover.exists_of_hasModelNear h
  obtain ⟨Y, X', -, ⟨fill⟩, closed⟩ := fillings K X hX ⊤
  obtain ⟨N₁, range, -⟩ := N₀.exists_restriction (O := Y.R.toSubgroup.subgroupOf X.Δ)
    (Y.R.isOpen.preimage continuous_subtype_val) (top ▸ le_top)
  have hg := N₁.two_le_genus fill closed range
  choose r hr using exists_generators Γ
  choose U hU small using fun v => exists_relIndex_le (Γ.isClosed v) (r v * N₁.ρ.range.index)
  obtain ⟨O, hO⟩ := exists_openNormal (G := X.Δ) (P := fun x => x ∈ N₁.ρ.range ∧ ∀ v, x ∈ U v)
    (.and (N₁.isOpen.mem_nhds (one_mem _)) (eventually_all.2 hU))
  have le : O.toSubgroup ≤ N₁.ρ.range := fun x hx => (hO x hx).1
  have finite : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have index := Subgroup.relIndex_mul_index le
  obtain ⟨pos, pos'⟩ := Nat.mul_ne_zero_iff.1 (index ▸ finite.1)
  obtain ⟨N, e, large⟩ := N₁.exists_restriction (O := O.toSubgroup) O.isOpen le
  replace large : O.toSubgroup.relIndex N₁.ρ.range < genus (PadicAlgCl p) N.F :=
    Int.ofNat_lt.1 ((le_mul_of_one_le_right (Int.natCast_nonneg _) (by omega)).trans_lt large)
  choose T card sub hT using fun v => hr v _ N.isOpen
  refine N.false_of_generators hΓ R cocycles (e ▸ O.isNormal') (by omega) T
    (fun v => ((card v).trans (Nat.le_of_mul_le_mul_right ?_ pos'.bot_lt)).trans_lt large) sub hT
  rw [e, index, mul_assoc]
  exact small v _ O.isNormal' finite fun x hx => (hO x hx).2 v

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
