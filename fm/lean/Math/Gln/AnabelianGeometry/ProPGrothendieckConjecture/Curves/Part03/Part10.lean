import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries IsActionOnCohomology HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations CommutatorTracesDetectTranslation cs)
section
variable {V W R : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] [CommRing R] [TopologicalSpace R] {ψ : V →* R} {ψ' : W →* R}
theorem cocycle_comp_monoidHom_mem (σ : W →* V) (hσ : Continuous σ) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ ContinuousTwistedCocycles ψ) : c ∘ σ ∈ ContinuousTwistedCocycles ψ' :=
  (Submodule.span_le (p := (ContinuousTwistedCocycles ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span ⟨m.1.comp hσ, fun u v => by
    simp only [LinearMap.funLeft_apply, map_mul, e, m.2]⟩) h
omit [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace R] in
theorem coboundary_comp_monoidHom_mem (σ : W →* V) (e : ∀ y, ψ' y = ψ (σ y)) {c} (h : c ∈ TwistedCoboundaries ψ) : c ∘ σ ∈ TwistedCoboundaries ψ' :=
  (Submodule.span_le (p := (TwistedCoboundaries ψ').comap (LinearMap.funLeft R R σ))).2 (fun c m => Submodule.subset_span (by
    obtain rfl : c = _ := m
    exact funext fun u => by simp only [LinearMap.funLeft_apply, e])) h
theorem l1_hc (σ : W →* V) (hσ : Continuous σ) (e : ∀ y, ψ' y = ψ (σ y)) :
    ∃ f : IR.TwistedFirstCohomology ψ →ₗ[R] IR.TwistedFirstCohomology ψ', ∀ (c : ContinuousTwistedCocycles ψ) (c' : ContinuousTwistedCocycles ψ'), c'.1 = c.1 ∘ σ → f (Submodule.Quotient.mk c) = Submodule.Quotient.mk c' :=
  ⟨Submodule.mapQ _ _ ((LinearMap.funLeft R R σ).restrict fun _ => cocycle_comp_monoidHom_mem σ hσ e) fun _ m => coboundary_comp_monoidHom_mem σ e m, fun c c' h =>
    congrArg Submodule.Quotient.mk (Subtype.ext h.symm)⟩
theorem l1_on (ε : W ≃* V) (h1 : Continuous ε) (h2 : Continuous ε.symm) (e : ∀ y, ψ' y = ψ (ε y)) {k A} (h : IsActionOnCohomology ψ k A) :
    ∃ B, IsActionOnCohomology ψ' (ε.symm ∘ k ∘ ε) B ∧ LinearMap.trace _ _ B = LinearMap.trace _ _ A := by
  have e' : ∀ y, ψ y = ψ' (ε.symm y) := fun y => by rw [e, ε.apply_symm_apply]
  obtain ⟨f, hf⟩ := l1_hc ε.toMonoidHom h1 e
  obtain ⟨g, hg⟩ := l1_hc ε.symm.toMonoidHom h2 e'
  let F : IR.TwistedFirstCohomology ψ ≃ₗ[R] IR.TwistedFirstCohomology ψ' := LinearEquiv.ofLinearMap f g (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, hg c ⟨_, cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 e' c.2⟩ rfl]
      exact hf _ _ (funext fun y => by simp)) (LinearMap.ext fun x => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, hf c ⟨_, cocycle_comp_monoidHom_mem ε.toMonoidHom h1 e c.2⟩ rfl]
      exact hg _ _ (funext fun y => by simp))
  refine ⟨F.conj A, fun c => ?_, LinearMap.trace_conj' A F⟩
  obtain ⟨c', a, b⟩ := h ⟨_, cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 e' c.2⟩
  refine ⟨⟨_, cocycle_comp_monoidHom_mem ε.toMonoidHom h1 e c'.2⟩, congrArg (· ∘ ε) a, ?_⟩
  show f (A (g _)) = _
  rw [hg c ⟨_, cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 e' c.2⟩ rfl, b]
  exact hf _ _ rfl
theorem trivial_cocycle_apply_pow_succ {c} (h : c ∈ ContinuousTwistedCocycles (1 : V →* R)) (y : V) (n : ℕ) : c (y ^ (n + 1)) = (n + 1 : ℕ) * c y := by
  have k : ∀ u v, c (u * v) = c u + c v := by
    refine Submodule.span_induction (p := fun c _ => ∀ u v, c (u * v) = c u + c v) (fun c m u v => by simpa using m.2 u v) (by simp) ?_ ?_ h
    · intro a b _ _ ha hb u v
      simp only [Pi.add_apply, ha, hb]; ring
    · intro r a _ ha u v
      simp only [Pi.smul_apply, ha, smul_add]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, k, ih]; push_cast; ring
variable {p : ℕ} [Fact p.Prime]
theorem containsCharacterBall_of_comp (ε : W ≃* V) (h1 : Continuous ε) (h2 : Continuous ε.symm) {P : (V →* ℂ_[p]) → Prop} {P' : (W →* ℂ_[p]) → Prop}
    (h : ∀ ψ, P ψ → P' (ψ.comp ε.toMonoidHom)) : ContainsCharacterBall p P → ContainsCharacterBall p P' := by
  rintro ⟨l₀, k, c, H⟩
  refine ⟨l₀.comp ε.toMonoidHom, k, c.comp h1, fun l cl d => ?_⟩
  refine (H (l.comp ε.symm.toMonoidHom) (cl.comp h2) fun y => by simpa using d (ε.symm y)).mono ?_
  rintro m ⟨θ, ψ, a, b, s⟩
  exact ⟨θ, _, a, fun y => by simpa using b (ε y), h ψ s⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] {G : Set (Q → Q)} {G' : Set (Q' → Q')} {O : Subgroup Q} {O' : Subgroup Q'}
  (ε : O' ≃* O) (h1 : Continuous ε) (h2 : Continuous ε.symm) (T : ∀ k ∈ HomologyTrivialStabilizer₂ p G O, ε.symm ∘ k ∘ ε ∈ HomologyTrivialStabilizer₂ p G' O')
include h1 h2 T
theorem transfer_first_group_condition : ActsIrreduciblyOnLayer p G O → ActsIrreduciblyOnLayer p G' O' := by
  rintro ⟨ψ, c, n, H⟩
  have e' : ∀ y, ψ y = ψ.comp ε.toMonoidHom (ε.symm.toMonoidHom y) := fun y => by simp
  have s : ∀ c : O' → ℂ_[p], (c ∘ ε.symm.toMonoidHom) ∘ ε.toMonoidHom = c := fun c => funext fun y => by simp
  refine ⟨ψ.comp ε.toMonoidHom, c.comp h1, fun h => n (MonoidHom.ext fun y => by rw [e', h]; rfl), fun W a b d => ?_⟩
  refine (H (W.comap (LinearMap.funLeft _ _ ε.toMonoidHom)) (fun c m => a (coboundary_comp_monoidHom_mem ε.toMonoidHom (fun _ => rfl) m)) (fun c m => ?_) fun k m c x => ?_).imp
    (fun h => le_antisymm (fun c m => ?_) a) fun h => le_antisymm b fun c m => ?_
  · convert cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 e' (b m)
    exact funext fun y => by simp
  · have j : (c ∘ k) ∘ ε = (c ∘ ε) ∘ ε.symm ∘ k ∘ ε := funext fun y => by simp
    exact (j ▸ d _ (T k m) _ x : (c ∘ k) ∘ ε ∈ W)
  · rw [← s c]
    refine coboundary_comp_monoidHom_mem ε.toMonoidHom (fun _ => rfl) (h.le ?_)
    rwa [← s c] at m
  · rw [← s c]
    exact h.ge (cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 e' m)
theorem transfer_second_group_condition : DetectsOrderPTranslations p G O → DetectsOrderPTranslations p G' O' := by
  intro H ζ c n r
  obtain ⟨ψ, N, A, B, a, b, d, f, k, m, x, y, z⟩ := H (ζ.comp ε.symm.toMonoidHom) (c.comp h2)
    (fun h => n (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun h (ε y))) (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun r (ε.symm y))
  obtain ⟨A', x1, x2⟩ := l1_on (ψ' := ψ.comp ε.toMonoidHom) ε h1 h2 (fun _ => rfl) x
  obtain ⟨B', y1, y2⟩ := l1_on (ψ' := ψ.comp ε.toMonoidHom * ζ) ε h1 h2 (fun _ => by simp) y
  refine ⟨ψ.comp ε.toMonoidHom, N.map ε.symm.toEquiv.permCongrHom.toMonoidHom, A', B', a.comp h1,
    fun h => b (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun h (ε.symm y)), fun h => d (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun h (ε.symm y)), ?_,
    ε.symm.toEquiv.permCongrHom k, ?_, x1, y1, by rwa [x2, y2]⟩
  · rintro _ ⟨k, m, rfl⟩
    exact T _ (f k m)
  · rw [← Subgroup.map_commutator]
    exact Subgroup.mem_map_of_mem _ m
end
section
variable {A Q : Type} [Group A] [Group Q] (ρ : A →* MulAut Q) (O : Subgroup Q)
theorem l1_res (B : Subgroup A) (h : ∀ a ∈ B, ∀ y ∈ O, ρ a y ∈ O) : ∃ σ : B →* MulAut O, ∀ a y, (σ a y : Q) = ρ a y :=
  ⟨MonoidHom.mk' (fun a => ⟨⟨fun y => ⟨ρ a y, h _ a.2 _ y.2⟩, fun y => ⟨ρ a.1⁻¹ y, h _ (inv_mem a.2) _ y.2⟩, fun y => Subtype.ext (by simp), fun y => Subtype.ext (by simp)⟩,
    fun u v => Subtype.ext (map_mul (ρ a) u.1 v.1)⟩) fun a b => MulEquiv.ext fun y => Subtype.ext (by
      show ρ (a.1 * b.1) y = ρ a (ρ b y)
      rw [map_mul]; rfl), fun _ _ => rfl⟩
def finiteIndexSubgroupStabilizer [O.FiniteIndex] : Subgroup A where
  carrier := {a | ∀ y ∈ O, ρ a y ∈ O}
  one_mem' := fun y m => by simpa using m
  mul_mem' := fun ha hb y m => by rw [map_mul]; exact ha _ (hb _ m)
  inv_mem' := fun {a} ha y m => by
    have l : O ≤ O.comap (ρ a).toMonoidHom := ha
    have i := O.index_comap_of_surjective (f := (ρ a).toMonoidHom) (ρ a).surjective
    have j := Subgroup.relIndex_mul_index l
    rw [i, mul_eq_right₀ Subgroup.FiniteIndex.index_ne_zero, Subgroup.relIndex_eq_one] at j
    exact j (by simpa using m)
theorem finiteIndexStabilizer_mem_nhds_one [O.FiniteIndex] [TopologicalSpace A] [TopologicalSpace Q] (c : Continuous fun z : A × Q => ρ z.1 z.2) (o : IsOpen (O : Set Q)) (k : IsCompact (O : Set Q)) :
    (finiteIndexSubgroupStabilizer ρ O : Set A) ∈ 𝓝 1 :=
  k.eventually_forall_of_forall_eventually (P := fun a y => ρ a y ∈ O) fun y m => (o.preimage c).mem_nhds (by simpa using m)
end

theorem l1_of : L0 → L1 := by
  intro H p _ Y A D _ _ _ _ _ _ _ ρ ρ' i c c' ci e cj O ir nt bl S le
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : O.toSubgroup.FiniteIndex := ⟨by
    obtain ⟨n, h⟩ := Y.pro O
    rw [h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h, -, -, z, -, sf⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  let Z : ClosedProPSurfaceGroup p := { Q := O.toSubgroup, g := h, a := _, b := _, odd := Y.odd, pro := exists_index_eq_prime_pow_of_isOpen Y _ O.isOpen, sf := sf }
  let B : Subgroup A := finiteIndexSubgroupStabilizer ρ O.toSubgroup ⊓ finiteIndexSubgroupStabilizer ρ' O.toSubgroup
  have nb : (B : Set A) ∈ 𝓝 1 := inter_mem (finiteIndexStabilizer_mem_nhds_one ρ _ c O.isOpen O.isClosed.isCompact) (finiteIndexStabilizer_mem_nhds_one ρ' _ c' O.isOpen O.isClosed.isCompact)
  have ob : IsOpen (B : Set A) := B.isOpen_of_mem_nhds nb
  have : CompactSpace (B.comap i) := isCompact_iff_compactSpace.1 ((B.isClosed_of_isOpen ob).preimage ci).isCompact
  obtain ⟨σ, s⟩ := l1_res ρ O.toSubgroup B fun a m => m.1
  obtain ⟨σ', s'⟩ := l1_res ρ' O.toSubgroup B fun a m => m.2
  have ee : ∀ d, ρ (i d) = ρ' (i d) := fun d => DFunLike.congr_fun e d
  have lift : ∀ g ∈ (ρ.comp i).range, (∀ y ∈ O.toSubgroup, g y ∈ O.toSubgroup) → ∃ k ∈ (σ.comp (i.subgroupComap B)).range, ∀ y, (k y : Y.Q) = g y := by
    rintro _ ⟨d, rfl⟩ m
    exact ⟨_, ⟨⟨d, m, fun y n => by rw [← ee]; exact m y n⟩, rfl⟩, fun y => s _ y⟩
  let ε : (⊤ : Subgroup O.toSubgroup) ≃* O.toSubgroup := Subgroup.topEquiv
  have h1 : Continuous ε := continuous_subtype_val
  have h2 : Continuous ε.symm := continuous_id.subtype_mk _
  have T : ∀ k ∈ HomologyTrivialStabilizer₂ p (cs (ρ.comp i).range) O.toSubgroup, ε.symm ∘ k ∘ ε ∈ HomologyTrivialStabilizer₂ p (cs (σ.comp (i.subgroupComap B)).range) ⊤ := by
    rintro k ⟨⟨_, ⟨g, m, rfl⟩, a⟩, b⟩
    obtain ⟨j, x, y⟩ := lift g m fun y n => by rw [← a ⟨y, n⟩]; exact (k _).2
    exact ⟨⟨_, ⟨j, x, rfl⟩, fun u => Subtype.ext ((a _).trans (y _).symm)⟩, fun l cl u => b (l.comp ε.symm.toMonoidHom) (cl.comp h2) (ε u)⟩
  have cv : Continuous fun z : B × O.toSubgroup => (z.1.1, z.2.1) := by fun_prop
  have K := H p Z B (B.comap i) σ σ' (i.subgroupComap B) (continuous_induced_rng.2 ((c.comp cv).congr fun z => (s _ _).symm))
    (continuous_induced_rng.2 ((c'.comp cv).congr fun z => (s' _ _).symm)) ((ci.comp continuous_subtype_val).subtype_mk _)
    (MonoidHom.ext fun d => MulEquiv.ext fun y => Subtype.ext ((s _ _).trans ((DFunLike.congr_fun (ee d) y.1).trans (s' (i.subgroupComap B d) y).symm))) (by
      rintro _ ⟨q, rfl⟩
      obtain ⟨j, x, y⟩ := lift _ (cj ⟨q.1, rfl⟩) fun y n => mul_mem (mul_mem q.2 n) (inv_mem q.2)
      convert x
      exact MulEquiv.ext fun u => Subtype.ext (y u).symm)
    (transfer_first_group_condition ε h1 h2 T ir) (transfer_second_group_condition ε h1 h2 T nt) (containsCharacterBall_of_comp ε h1 h2 (fun ψ m => (continuous_subtype_val.tendsto' (1 : B) 1 rfl).eventually m |>.mono fun a x f n y z z' u v w =>
      x _ (cocycle_comp_monoidHom_mem ε.symm.toMonoidHom h2 (fun _ => rfl) n) y.1 z.1 z'.1 ((congrArg Subtype.val u).trans (s _ _)) ((congrArg Subtype.val v).trans (s' _ _)) w) bl)
  have M := ob.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds K
  refine mem_of_superset M ?_
  rintro _ ⟨a, x, rfl⟩ f n y z z' u v -
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := O.toSubgroup)) y.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have t := x _ (cocycle_comp_monoidHom_mem ((Subgroup.inclusion le).comp ε.toMonoidHom) ((continuous_subtype_val.comp h1).subtype_mk _) (fun _ => rfl) n)
    ⟨⟨_, hm⟩, trivial⟩ ⟨σ a ⟨_, hm⟩, trivial⟩ ⟨σ' a ⟨_, hm⟩, trivial⟩ rfl rfl rfl
  have t' : f (z ^ (m + 1)) = f (z' ^ (m + 1)) := by
    convert t using 1 <;> refine congrArg f (Subtype.ext ?_)
    · exact ((s _ _).trans (by rw [map_pow, ← u]; rfl)).symm
    · exact ((s' _ _).trans (by rw [map_pow, ← v]; rfl)).symm
  rw [trivial_cocycle_apply_pow_succ n, trivial_cocycle_apply_pow_succ n] at t'
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero) t'
end ProPGrothendieck.CurveTowers
