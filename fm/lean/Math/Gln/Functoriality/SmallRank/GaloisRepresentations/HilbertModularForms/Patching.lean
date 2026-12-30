import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Pseudocharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.LatticesAndTraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace HilbertGaloisRepresentation
def PatchG : Prop := ∀ (l N : ℕ) [Fact l.Prime] (F : Fld) (I : Type) (K : I → Fld) (r : I → Rep N (Ol l)) (D : Set G),
  (∀ i, FiniteDimensional ℚ (K i) ∧ GalOver F (K i) ∧ IsRep (Gal (K i)) (r i) ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal (K i)) (gen (r i))) →
  D ⊆ Gal F → (Gal F : Set G) ⊆ closure (Subgroup.closure D : Set G) →
  (∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (K i)) →
  (∀ i j, ∀ g ∈ Gal (K i) ⊓ Gal (K j), (r i g).val.trace = (r j g).val.trace) →
  ∃ R : Rep N (Ol l), IsRep (Gal F) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen R) ∧ ∀ i, Iso (Gal (K i)) (gen R) (gen (r i))
end HilbertGaloisRepresentation
end
section
open Topology CharactersWithLocalConditions AutomorphyLiftingStatement Matrix MvPolynomial
open scoped Classical
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {P M : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Monoid M] [TopologicalSpace M]
  [T2Space M] [ContinuousMul M]
theorem ext_dense (Γ H : Subgroup P) (nm : ∀ g, ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hH : IsOpen (H : Set P))
    (hΓ : Dense (Γ : Set P)) (ρ ρ' : P → M) (r1 : ρ 1 = 1) (hρ : ∀ a ∈ Γ, ∀ b ∈ Γ, ρ (a * b) = ρ a * ρ b)
    (c : ContinuousOn ρ' H) (e : ∀ x ∈ Γ, x ∈ H → ρ x = ρ' x) :
    ∃ R : P →* M, Continuous R ∧ ∀ x ∈ Γ, R x = ρ x := by
  have c' : Continuous fun h : H => ρ' h := c.domRestrict
  have dH : Dense {h : H | (h : P) ∈ Γ} := hΓ.preimage hH.isOpenMap_subtype_val
  have hm : ∀ a ∈ H, ∀ b ∈ H, ρ' (a * b) = ρ' a * ρ' b := fun a ha b hb => by
    have := Continuous.ext_on (dH.prod dH) (f := fun p : H × H => ρ' (p.1 * p.2))
      (g := fun p => ρ' p.1 * ρ' p.2) (c'.comp continuous_mul)
      ((c'.comp continuous_fst).mul (c'.comp continuous_snd)) fun p ⟨h1, h2⟩ => by
        show ρ' (p.1 * p.2) = ρ' p.1 * ρ' p.2
        rw [← e _ (mul_mem h1 h2) (mul_mem p.1.2 p.2.2), ← e _ h1 p.1.2, ← e _ h2 p.2.2, hρ _ h1 _ h2]
    exact congrFun this (⟨a, ha⟩, ⟨b, hb⟩)
  have hc : ∀ γ ∈ Γ, ∀ h ∈ H, ρ' h * ρ γ = ρ γ * ρ' (γ⁻¹ * h * γ) := fun γ hγ h hh => by
    have cj : ∀ h ∈ H, γ⁻¹ * h * γ ∈ H := fun h hh => by simpa using nm γ⁻¹ h hh
    have := Continuous.ext_on dH (f := fun h : H => ρ' h * ρ γ) (g := fun h => ρ γ * ρ' (γ⁻¹ * h * γ))
      (c'.mul continuous_const) (continuous_const.mul ((c.comp_continuous (by fun_prop) fun h => cj h h.2)))
      fun h h1 => by
        have h2 : γ⁻¹ * h * γ ∈ Γ := mul_mem (mul_mem (inv_mem hγ) h1) hγ
        simp only
        rw [← e _ h1 h.2, ← e _ h2 (cj h h.2), ← hρ _ h1 _ hγ, ← hρ _ hγ _ h2]
        group
    exact congrFun this ⟨h, hh⟩
  have dec : ∀ g : P, ∃ γ ∈ Γ, γ⁻¹ * g ∈ H := fun g => by
    obtain ⟨γ, h1, h2⟩ := hΓ.inter_open_nonempty _ (hH.preimage (by fun_prop : Continuous fun x : P => x⁻¹ * g))
      ⟨g, by simp [one_mem]⟩
    exact ⟨γ, h2, h1⟩
  choose γ hγ hh using dec
  let R0 : P → M := fun g => ρ (γ g) * ρ' ((γ g)⁻¹ * g)
  have wd : ∀ a ∈ Γ, ∀ b ∈ H, R0 (a * b) = ρ a * ρ' b := fun a ha b hb => by
    have d1 : a⁻¹ * γ (a * b) ∈ Γ := mul_mem (inv_mem ha) (hγ _)
    have d2 : a⁻¹ * γ (a * b) ∈ H := by
      have := mul_mem hb (inv_mem (hh (a * b)))
      convert this using 1; group
    have e1 : ρ (γ (a * b)) = ρ a * ρ' (a⁻¹ * γ (a * b)) := by
      rw [← e _ d1 d2, ← hρ _ ha _ d1]; group
    have e2 : ρ' b = ρ' (a⁻¹ * γ (a * b)) * ρ' ((γ (a * b))⁻¹ * (a * b)) := by
      rw [← hm _ d2 _ (hh _)]; group
    simp only [R0]; rw [e1, e2, mul_assoc]
  have one : R0 1 = 1 := by
    have := wd 1 (one_mem _) 1 (one_mem _)
    rwa [mul_one, ← e _ (one_mem _) (one_mem _), r1, mul_one] at this
  have mul : ∀ x y, R0 (x * y) = R0 x * R0 y := fun x y => by
    have m1 : (γ y)⁻¹ * ((γ x)⁻¹ * x) * γ y ∈ H := by simpa using nm (γ y)⁻¹ _ (hh x)
    have k1 : x * y = (γ x * γ y) * ((γ y)⁻¹ * ((γ x)⁻¹ * x) * γ y * ((γ y)⁻¹ * y)) := by group
    rw [k1, wd _ (mul_mem (hγ x) (hγ y)) _ (mul_mem m1 (hh y)), hm _ m1 _ (hh y), hρ _ (hγ x) _ (hγ y)]
    simp only [R0, mul_assoc]
    rw [← mul_assoc (ρ' _) (ρ _), hc _ (hγ y) _ (hh x)]
    simp only [mul_assoc]
  refine ⟨⟨⟨R0, one⟩, mul⟩, continuous_iff_continuousAt.2 fun g => ?_, fun x hx => ?_⟩
  · let f : H → P := fun h => γ g * h
    have oe : IsOpenEmbedding f := (Homeomorph.mulLeft (γ g)).isOpenEmbedding.comp hH.isOpenEmbedding_subtypeVal
    have e3 : R0 ∘ f = fun h : H => ρ (γ g) * ρ' h := funext fun h => wd _ (hγ g) _ h.2
    have h0 : ContinuousAt (R0 ∘ f) ⟨_, hh g⟩ := by rw [e3]; exact (continuous_const.mul c').continuousAt
    have := (oe.continuousAt_iff (g := R0)).1 h0
    simpa [f] using this
  · show R0 x = ρ x
    rw [← mul_one x, wd _ hx _ (one_mem _), ← e _ (one_mem _) (one_mem _), r1, mul_one, mul_one]
end
lemma fin_closure {D : Set G} {x : G} (hx : x ∈ Subgroup.closure D) :
    ∃ t : Finset G, (t : Set G) ⊆ D ∧ x ∈ Subgroup.closure (t : Set G) := by
  induction hx using Subgroup.closure_induction with
  | mem x h => exact ⟨{x}, by simpa using h, Subgroup.subset_closure (by simp)⟩
  | one => exact ⟨∅, by simp, one_mem _⟩
  | mul x y _ _ a b =>
    obtain ⟨t, t1, t2⟩ := a
    obtain ⟨u, u1, u2⟩ := b
    exact ⟨t ∪ u, by simp [t1, u1], mul_mem (Subgroup.closure_mono (by simp) t2)
      (Subgroup.closure_mono (by simp) u2)⟩
  | inv x _ a => obtain ⟨t, t1, t2⟩ := a; exact ⟨t, t1, inv_mem t2⟩
lemma fin_sub {D : Set G} {I : Type} {K : I → Fld}
    (h : ∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (K i))
    (s : Finset G) (hs : (s : Set G) ⊆ Subgroup.closure D) : ∃ i, (s : Set G) ⊆ Gal (K i) := by
  choose t t1 t2 using fun x : s => fin_closure (hs x.2)
  obtain ⟨i, hi⟩ := h (Finset.univ.biUnion t) fun y hy => by
    obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 hy
    exact t1 x hx
  exact ⟨i, fun x hx => (Subgroup.closure_le _).2 (fun y hy => hi (Finset.mem_biUnion.2 ⟨⟨x, hx⟩, by simp, hy⟩))
    (t2 ⟨x, hx⟩)⟩
lemma word {H Γ : Subgroup G} {M : Type} [Monoid M] {r : G → M} (hr : IsHom H r) (r1 : r 1 = 1)
    (π : FreeMonoid Γ →* G) (hπ : ∀ x, π (FreeMonoid.of x) = x) (w : FreeMonoid Γ)
    (h : ∀ x ∈ w.toList, (x : G) ∈ H) : π w ∈ H ∧ FreeMonoid.lift (fun x : Γ => r x) w = r (π w) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [one_mem, r1]
  | of_mul x w ih =>
    obtain ⟨a, b⟩ := ih fun y hy => h y (by simp [hy])
    have hx : (x : G) ∈ H := h x (by simp)
    rw [map_mul, map_mul, hπ, FreeMonoid.lift_eval_of, b, ← hr _ hx _ a]
    exact ⟨mul_mem hx a, rfl⟩
theorem patchG : PatchG := by
  intro l N _ F I K r D hK hD hc hfin htr
  set Γ := Subgroup.closure D with eΓ
  have fin : ∀ s : Finset G, (s : Set G) ⊆ Γ → ∃ i, (s : Set G) ⊆ Gal (K i) := fin_sub hfin
  have : Nonempty I := (fin ∅ (by simp)).elim fun i _ => ⟨i⟩
  have hF : ∀ i, Gal (K i) ≤ Gal F := fun i => Gal_anti (hK i).2.1.1
  have hΓ : Γ ≤ Gal F := (Subgroup.closure_le _).2 hD
  have hm : ∀ i, IsHom (Gal (K i)) fun g => (gen (r i) g).val := fun i a ha b hb => by
    simp only [(hK i).2.2.1.1.gen a ha b hb, Units.val_mul]
  have ct : ∀ i, ContinuousOn (fun g => (gen (r i) g).val.trace) (Gal (K i)) := fun i =>
    continuous_id.matrix_trace.comp_continuousOn (hK i).2.2.1.2
  let T : G → Ql l := fun g => (gen (r (Classical.epsilon fun i => g ∈ Gal (K i))) g).val.trace
  have hT : ∀ i, ∀ g ∈ Gal (K i), T g = (gen (r i) g).val.trace := fun i g hg => by
    have := Classical.epsilon_spec (p := fun i => g ∈ Gal (K i)) ⟨i, hg⟩
    simp only [T, UnitarySimilitudeShimura.IdempotentLifting₂.tr_gen, htr _ _ g ⟨this, hg⟩]
  let π : FreeMonoid Γ →* G := Γ.subtype.comp (FreeMonoid.lift id)
  have hπ : ∀ x, π (FreeMonoid.of x) = x := fun x => rfl
  have hπΓ : ∀ w, π w ∈ Γ := fun w => (FreeMonoid.lift id w).2
  obtain ⟨ρ, h1, h2, s, _, g, C, h3⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.taylor (N := N) (fun w => T (π w)) fun Q hQ => by
    obtain ⟨t, Q', rfl⟩ := exists_finset_rename Q
    obtain ⟨i, hi⟩ := fin ((t.biUnion fun w => w.toList.toFinset).image Subtype.val) fun x hx => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx; exact y.2
    have := hQ (FreeMonoid.lift fun x : Γ => (gen (r i) x).val)
    rw [eval_rename] at this ⊢
    refine Eq.trans ?_ this
    congr 2
    funext w
    obtain ⟨a, b⟩ := word (hm i) (by simp [(hK i).2.2.1.1.gen.one]) π hπ w fun x hx =>
      hi (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨w, w.2, List.mem_toFinset.2 hx⟩))
    simp only [Function.comp, b, hT i _ a]
  obtain ⟨i₀, hi₀⟩ := fin (Finset.univ.image fun j => π (g j)) fun x hx => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx; exact hπΓ _
  have hg : ∀ j, π (g j) ∈ Gal (K i₀) := fun j => hi₀ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have := (hK i₀).1
  let FT : G → Matrix (Fin N) (Fin N) (Ql l) := fun x => ∑ j, T (x * π (g j)) • C j
  have hρ : ∀ w, ρ w = FT (π w) := fun w => by rw [h3]; simp [FT, map_mul]
  have hρΓ : ∀ x : Γ, ρ (FreeMonoid.of x) = FT x := fun x => hρ _
  let ρ' : G → Matrix (Fin N) (Fin N) (Ql l) := fun x => ∑ j, (gen (r i₀) (x * π (g j))).val.trace • C j
  have cρ' : ContinuousOn ρ' (Gal (K i₀)) := continuousOn_finsetSum _ fun j _ =>
    ((ct i₀).comp (continuous_mul_const _).continuousOn fun x hx => mul_mem hx (hg j)).smul continuousOn_const
  have eρ : ∀ x ∈ Γ, x ∈ Gal (K i₀) → FT x = ρ' x := fun x _ hx =>
    Finset.sum_congr rfl fun j _ => by rw [hT i₀ _ (mul_mem hx (hg j))]
  have dS : Dense (Γ.subgroupOf (Gal F) : Set (Gal F)) := Subtype.dense_iff.2
    (hc.trans (closure_mono fun x hx => ⟨⟨x, hΓ hx⟩, hx, rfl⟩))
  obtain ⟨R, cR, hR⟩ := ext_dense (Γ.subgroupOf (Gal F)) ((Gal (K i₀)).subgroupOf (Gal F))
    (fun x h hh => (hK i₀).2.1.2 x x.2 h hh) ((isOpen_Gal (K i₀)).preimage continuous_subtype_val) dS
    (fun x => FT x) (fun x => ρ' x) (by show FT 1 = 1; rw [← map_one π, ← hρ, map_one])
    (fun a ha b hb => by
      have := map_mul ρ (FreeMonoid.of ⟨a, ha⟩) (FreeMonoid.of ⟨b, hb⟩)
      rw [hρ, map_mul, hπ, hπ, hρΓ, hρΓ] at this
      exact this)
    (cρ'.comp continuous_subtype_val.continuousOn fun x hx => hx) fun x hx hx' => eρ x hx hx'
  let R0 : AutomorphyLiftingStatement.Rep N (Ql l) := fun g => if h : g ∈ Gal F then R.toHomUnits ⟨g, h⟩ else 1
  have r0 : ∀ g (h : g ∈ Gal F), (R0 g).val = R ⟨g, h⟩ := fun g h => by simp [R0, h]
  have hR0 : AutomorphicRepresentationsGL.IsRepQ (Gal F) R0 := ⟨fun x hx y hy => Units.ext (by
      rw [Units.val_mul, r0 _ hx, r0 _ hy, r0 _ (mul_mem hx hy), ← map_mul]; rfl),
    continuousOn_iff_continuous_domRestrict.2 (by convert cR using 1; funext x; exact r0 _ x.2)⟩
  have ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) R0 := fun V hV => by
    obtain ⟨W, w, cW⟩ := h2 V fun w v hv => by
      rw [hρ, ← hR ⟨π w, hΓ (hπΓ w)⟩ (hπΓ w), ← r0]; exact hV _ (hΓ (hπΓ w)) v hv
    refine ⟨W, fun x hx v hv => ?_, cW⟩
    have cl : IsClosed (W : Set (Fin N → Ql l)) := by
      have := (isClosed_singleton (x := (0 : V))).preimage (LinearMap.continuous_on_pi (V.projectionOnto W cW))
      convert this
      ext v; simp [← LinearMap.mem_ker, Submodule.ker_projectionOnto]
    have c2 : IsClosed {y : Gal F | R y *ᵥ v ∈ W} := cl.preimage (cR.matrix_mulVec continuous_const)
    have : closure (Γ.subgroupOf (Gal F) : Set (Gal F)) ⊆ {y : Gal F | R y *ᵥ v ∈ W} :=
      c2.closure_subset_iff.2 fun y hy => by
        rw [Set.mem_ofPred_eq, hR y hy, ← hρΓ ⟨y, hy⟩]; exact w _ v hv
    rw [r0 _ hx]; exact this (dS.closure_eq ▸ trivial)
  obtain ⟨ρ1, hρ1, iso⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.lat (k := F) hR0
  refine ⟨ρ1, hρ1, UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso iso ss, fun i => ?_⟩
  have := (hK i).1
  have ssi : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal (K i)) (gen ρ1) :=
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.completelyReducible_of_normal hρ1.1.gen (hF i) (hK i).2.1.2 (UnitarySimilitudeShimura.IdempotentLifting₂.semisimple_of_iso iso ss)
  have tr : ∀ g ∈ Gal (K i), (gen ρ1 g).val.trace = (gen (r i) g).val.trace := by
    have c1 : ContinuousOn (fun g => (gen ρ1 g).val.trace) (Gal (K i)) :=
      (continuous_id.matrix_trace.comp_continuousOn hρ1.2).mono (hF i)
    refine Set.EqOn.of_subset_closure (s := (Gal (K i) : Set G) ∩ Γ) (fun g ⟨b, a⟩ => ?_) c1 (ct i)
      Set.inter_subset_left fun x hx => (isOpen_Gal (K i)).inter_closure ⟨hx, hc (hF i hx)⟩
    obtain ⟨X, hX⟩ := iso
    rw [hX g (hF i b), Units.val_mul, Units.val_mul, trace_units_conj, r0 _ (hF i b), hR ⟨g, hF i b⟩ a,
      ← hρΓ ⟨g, a⟩]
    exact (h1 _).trans (hT i g b)
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauer_nesbitt_semisimple₂ (ρ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hρ1.1.mono (hF i)).gen) (ρ' := AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hK i).2.2.1.1.gen)
    (fun U hU => (ssi U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun U hU => ((hK i).2.2.2 U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (funext fun g => tr g g.2)
  exact ⟨X, fun g hg => by rw [eq_mul_inv_iff_mul_eq]; exact Units.ext (hX ⟨g, hg⟩).symm⟩
end HilbertGaloisRepresentation
end
end
