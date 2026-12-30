import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Blk.BlockBoundary
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]
  {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] [Fintype n] [DecidableEq n]
  {ρ ρ' : ContinuousWeilRep K R n} {τ τ' : ContinuousWeilRep K S n} {Φ : weil K} {s s' M N : ℝ} {f : R →+* S} {J J' : Ivl}

theorem map_inertiaTwist (h : Over f ρ τ) {F : Ann p R J →+* Ann p S J'} (k : Continuous F ∧ ∀ x, F (Per.res J x) = Per.res J' (Per.map h.hom x))
    (g x i) : F (twI J ρ g x i) = twI J' τ g (fun i => F (x i)) i := by
  simp only [twI, annulusTwist_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := k.1
  refine Ann.dense_res.induction_on (x j) ?_ fun y => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [k.2, Ann.mor_res, Ann.mor_res, ← map_smul, k.2, Per.map_smul, Per.map_act, h.eq, map_smul]

theorem Same.map {x : Coh ρ} {x' : Coh ρ'} (e : Same Φ s x x') (h : Over f ρ τ) (h' : Over f ρ' τ') (b : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ (s' - s)) :
    Same Φ s' (h.map x) (h'.map x') := by
  obtain ⟨c, m, c', m', rfl, rfl, e⟩ := e
  refine ⟨_, h.mem m, _, h'.mem m', (h.map_cls m).symm, (h'.map_cls m').symm, fun j hj => ?_⟩
  obtain ⟨x, e⟩ := e j hj
  obtain ⟨F, k⟩ := Ann.exists_map (J := about (s + j)) (J' := about (s' + j)) h.hom b (by
    simp only [about, NonemptyInterval.mem_mk]; intro _ ⟨_, _⟩; constructor <;> linarith)
  refine ⟨fun i => F (x i), funext₂ fun g i => ?_⟩
  simpa [inertiaCoboundary_apply, map_inertiaTwist h k, inertiaRestrict₂, k.2] using congrArg F (congrFun₂ e g i)

theorem cut_of_retract {g} (c : Cut τ s') (h : Over f ρ τ) (h' : Over g τ ρ) (e : ∀ x, g (f x) = x) (a : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ (s' - s))
    (b : ∀ x, ‖g x‖ ≤ N * ‖x‖ ^ (p : ℝ) ^ (s - s')) : Cut ρ s := fun j => by
  obtain ⟨F, k⟩ := Ann.exists_map (J := .pure (s + j + 1 / 2)) (J' := .pure (s' + j + 1 / 2)) h.hom a (by simp; ring)
  obtain ⟨G, l⟩ := Ann.exists_map (J' := .pure (s + j + 1 / 2)) (J := .pure (s' + j + 1 / 2)) h'.hom b (by simp; ring)
  have inv : ∀ x, G (F x) = x := isClosed_property Ann.dense_res (isClosed_eq (l.1.comp k.1) continuous_id) fun x => by
    simp only [k.2, l.2, Per.map_map, show g.comp f = .id R from RingHom.ext e, Per.map_id]
  refine ⟨fun x y e => funext fun i => Function.LeftInverse.injective inv (congrFun (@(c j).1 (fun i => F (x i)) (fun i => F (y i))
    (funext₂ fun g i => by simpa [inertiaCoboundary_apply, map_inertiaTwist h k] using congrArg F (congrFun₂ e g i))) i), fun z hz => ?_⟩
  obtain ⟨x, e⟩ := @(c j).2 (fun g i => F (z g i)) ⟨continuous_pi fun i => k.1.comp (continuous_pi_iff.1 hz.1 i),
    fun v w => funext fun i => by simp [hz.2, map_inertiaTwist h k]⟩
  exact ⟨fun i => G (x i), funext₂ fun g i => by simpa [inertiaCoboundary_apply, map_inertiaTwist h' l, inv] using congrArg G (congrFun₂ e g i)⟩

theorem equiv_of_range {R X Y Z : Type} [CommRing R] [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z] [Module R X] [Module R Y] [Module R Z]
    {a : X →ₗ[R] Z} {b : Y →ₗ[R] Z} (i : Function.Injective a) (j : Function.Injective b) (e : a.range = b.range) : ∃ E : X ≃ₗ[R] Y, ∀ x, b (E x) = a x :=
  ⟨.ofInjective a i ≪≫ₗ .ofEq _ _ e ≪≫ₗ (LinearEquiv.ofInjective b j).symm, by simp⟩

variable [HasQuad K]

theorem exists_pieces (h : Cut ρ s) (hΦ : IsFrob Φ) (e : ∀ J, twI J ρ' = twI J ρ) :
    ∃ L : Coh ρ →ₗ[R] ∀ j : Set.Ico 0 (deg Φ.1), _ ⧸ LinearMap.range (inertiaCoboundary₃ (about (s + j.1)) ρ'), Function.Injective L ∧
      LinearMap.range L = .pi .univ (fun j : Set.Ico 0 (deg Φ.1) => (InertiaCocycles (about (s + j.1)) ρ').map (Submodule.mkQ _)) ∧
      (∀ c ∈ Z1 ρ, ∀ j, L (cls ρ c) j = Submodule.Quotient.mk (inertiaRestrict₂ _ c)) ∧ ∀ x t, x ∈ pos ρ s t ↔ ∀ j, j.1.bodd = t → L x j = 0 := by
  have eB : ∀ J, inertiaCoboundary₃ J ρ' = inertiaCoboundary₃ J ρ := by simp [inertiaCoboundary₃, e]
  have eZ : ∀ J, InertiaCocycles J ρ' = InertiaCocycles J ρ := by simp [InertiaCocycles, e]
  obtain ⟨L, hL⟩ : ∃ L : Coh ρ →ₗ[R] ∀ j : Set.Ico 0 (deg Φ.1), _ ⧸ LinearMap.range (inertiaCoboundary₃ (about (s + j.1)) ρ'),
      ∀ c ∈ Z1 ρ, ∀ j, L (cls ρ c) j = Submodule.Quotient.mk (inertiaRestrict₂ _ c) := by
    refine ⟨.pi fun j => Submodule.mapQ _ _ (inertiaRestrict₂ _ ∘ₗ (Z1 ρ).subtype) ?_, fun c m j => by rw [cls_eq m]; rfl⟩
    rintro ⟨_, _⟩ ⟨x, rfl : cob ρ x = _⟩
    exact ⟨fun i => Per.res _ (x i), by ext; simp [eB, inertiaCoboundary_apply, cob_apply, inertiaRestrict₂, twI, annulusTwist_apply, tw_apply]⟩
  have dies : ∀ x j, L x j = 0 ↔ x ∈ inertiaTrivialClasses (about (s + j.1)) ρ := fun x j => ⟨fun z => by
    obtain ⟨c, m, rfl⟩ := x.exists_cls
    rw [hL c m, Submodule.Quotient.mk_eq_zero, eB] at z
    exact ⟨⟨c, m⟩, z, (cls_eq m).symm⟩, by rintro ⟨⟨c, m⟩, z, rfl⟩; rwa [← cls_eq, hL c m, Submodule.Quotient.mk_eq_zero, eB]⟩
  have inj := (injective_iff_map_eq_zero L).2 fun x z => h.eq_zero hΦ fun j hj => (dies x ⟨j, hj⟩).1 (congrFun z _)
  have ps : ∀ {x t}, x ∈ pos ρ s t → ∀ j, j.1.bodd = t → L x j = 0 := fun m j e => by
    simp only [pos, Submodule.mem_iInf] at m; exact (dies _ j).2 (m j e)
  refine ⟨L, inj, le_antisymm ?_ fun y m => ?_, hL, fun x t => ⟨ps, fun z => ?_⟩⟩
  · rintro _ ⟨x, rfl⟩ j -
    obtain ⟨c, m, rfl⟩ := x.exists_cls
    refine ⟨inertiaRestrict₂ _ c, ⟨continuous_pi fun i => (Per.continuous_res _).comp ((continuous_pi_iff.1 m.1 i).comp (map_continuous ofI)), fun v w => ?_⟩, (hL c m j).symm⟩
    rw [e]; ext; simp [m.2, inertiaRestrict₂, twI, annulusTwist_apply, tw_apply]
  · choose c m ec using fun j => m j trivial
    classical
    obtain ⟨z, hz, k⟩ := h.exists_pieces hΦ fun j => if hj : j ∈ Set.Ico 0 (deg Φ.1) then ⟨c ⟨j, hj⟩, (eZ _).le (m ⟨j, hj⟩)⟩ else 0
    refine ⟨_, funext fun j => (hL z hz j).trans (((Submodule.Quotient.eq _).2 ?_).trans (ec j))⟩
    have := k j j.2; rwa [dif_pos j.2, ← eB] at this
  obtain ⟨a, b, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl (show IsCompl (pos ρ s t) (pos ρ s !t) by cases t; exacts [h.isCompl.symm, h.isCompl]) x
  rw [@inj (a + b) a (funext fun j => ?_)]; exact a.2
  obtain k | k := j.1.bodd.eq_or_eq_not t
  · rw [z j k, ps a.2 j k]
  · rw [map_add, Pi.add_apply, ps b.2 j k, add_zero]

theorem exists_same (h : Cut ρ s) (hΦ : IsFrob Φ) (e : ∀ g, ρ (ofI g) = ρ' (ofI g)) :
    ∃ E : Coh ρ ≃ₗ[R] Coh ρ', (∀ x y, Same Φ s x y ↔ E x = y) ∧ ∀ t, (pos ρ s t).map E.toLinearMap = pos ρ' s t := by
  have e : ∀ J, twI J ρ = twI J ρ' := fun J => by ext; simp only [twI, annulusTwist_apply, e]
  obtain ⟨L, i, r, c, ps⟩ := exists_pieces h hΦ fun _ => rfl
  obtain ⟨L', i', r', c', ps'⟩ := exists_pieces (s := s) (by simpa only [Cut, Acyclic, inertiaCoboundary₃, InertiaCocycles, e] using h) hΦ e
  obtain ⟨E, hE⟩ := equiv_of_range i i' (r.trans r'.symm)
  refine ⟨E, fun x y => ?_, fun t => Submodule.ext (E.surjective.forall.2 fun x => by rw [Submodule.mem_map_equiv, E.symm_apply_apply, ps, ps', hE])⟩
  rw [← i'.eq_iff, hE, funext_iff]
  constructor
  · rintro ⟨z, m, z', m', rfl, rfl, k⟩ j
    rw [c z m, c' z' m', Submodule.Quotient.eq, ← map_sub]; exact k j j.2
  obtain ⟨z, m, rfl⟩ := x.exists_cls; obtain ⟨z', m', rfl⟩ := y.exists_cls
  exact fun k => ⟨z, m, z', m', rfl, rfl, fun j hj => by have := k ⟨j, hj⟩; rwa [c z m, c' z' m', Submodule.Quotient.eq, ← map_sub] at this⟩

end ArtinSoluble.L.Blk.BlockBoundary
