import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cohomology.Exactness
noncomputable section
namespace ArtinSoluble.DiscreteCohomology
open Function
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K K' H H' N N' : Subgroup G} {R : Type} [Ring R] {M₁ M M' : Type} [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {k n : ℕ}
  {ρ₁ : Representation R K M₁} {ρ : Representation R K M} {ρ' : Representation R K M'}
  {σ : Representation R K' M'} {i : M₁ →ₗ[R] M} {q π : M →ₗ[R] M'}
  {P : Type} [MulAction G P] [HasInertia G P] {S S' Z Z' T : Set P} {ι : Type} [Finite ι] {v : ι → P}

structure IsModOf (e : ℕ) (ρ : Representation R K M) (H N : Subgroup G) : Prop where
  smooth : Smooth ρ
  tors : ∀ m : M, e • m = 0
  triv : TrivialOn ρ (H ⊓ N)

theorem exists_effacement {e : ℕ} (nor : ∀ g ∈ K, ∀ ν ∈ K ⊓ H ⊓ N, g⁻¹ * ν * g ∈ K ⊓ H ⊓ N) (hρ : IsModOf e ρ H N)
    (c : (cx ρ H N).H (n + 1)) : ∃ (A : Type) (_ : AddCommGroup A) (_ : Module R A) (α : Representation R K A)
      (j : M →ₗ[R] A) (ej : ∀ H, EquivOn ρ α H j), Injective j ∧ IsModOf e α H N ∧ (cxMap (ej H) N).H _ c = 0 := by
  obtain ⟨⟨f, hf : IsCochain ρ H N f⟩, d, rfl⟩ := Cx.cls_surj _ c
  obtain ⟨U, hU⟩ := hf.smooth
  let A : Submodule R (Fn G M 1) :=
    { carrier := {F | Through U.toSubgroup F ∧ Through (K ⊓ H ⊓ N) F}
      zero_mem' := ⟨.zero, .zero⟩
      add_mem' := fun a b => ⟨a.1.add b.1, a.2.add b.2⟩
      smul_mem' := fun r _ a => ⟨a.1.smul r, a.2.smul r⟩ }
  obtain ⟨α, hα⟩ : ∃ α : Representation R K A, ∀ g F x, (α g F).1 x = ρ g (F.1 fun i => (g : G)⁻¹ * x i) :=
    ⟨{ toFun := fun g =>
        { toFun := fun F => ⟨fun x => ρ g (F.1 fun i => (g : G)⁻¹ * x i),
            F.2.1.conj (ρ g) g fun ν hν => U.isNormal'.conj_mem' ν hν g, F.2.2.conj (ρ g) g (nor g g.2)⟩
          map_add' := by intros; ext; exact map_add (ρ g) _ _
          map_smul' := by intros; ext; exact map_smul (ρ g) _ _ }
       map_one' := by ext; simp
       map_mul' := by intros; ext; simp [mul_assoc] }, fun _ _ _ => rfl⟩
  let j : M →ₗ[R] A := ⟨⟨fun m => ⟨fun _ => m, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have cons : ∀ {L : Subgroup G}, Through L f → ∀ {a b : G} {x y : Fin (n + 1) → G}, b * a⁻¹ ∈ L →
      (∀ i, y i * (x i)⁻¹ ∈ L) → f (Matrix.vecCons b y) = f (Matrix.vecCons a x) :=
    fun t _ _ _ _ h h' => t _ _ (Fin.cases h h')
  refine ⟨A, _, _, α, j, fun _ g _ m => by ext x; exact (hα g (j m) x).symm, fun a b h => congr(($h).1 1),
    ⟨fun F => ?_, fun F => by ext; exact hρ.tors _, fun g hg F => ?_⟩, ?_⟩
  · obtain ⟨V, hV⟩ := hρ.smooth.finite F.2.1.finite_range
    refine ⟨U ⊓ V, fun g hg => ?_⟩
    ext x
    rw [hα, hV g hg.2 _ ⟨_, rfl⟩]
    exact F.2.1 _ _ fun i => by simpa using hg.1
  · ext x
    rw [hα, hρ.triv g hg]
    exact F.2.2 _ _ fun i => by simpa using hg
  rw [Cx.Hom.H_cls, Cx.cls_eq_zero]
  let b : Fn G A (n + 1) := fun x => ⟨fun y => f (Matrix.vecCons (y 0) x), fun _ _ h => cons hU (h 0) (by simp),
    fun _ _ h => cons hf.through (h 0) (by simp)⟩
  refine ⟨⟨b, ⟨U, fun x y h => by ext; exact cons hU (by simp) h⟩, fun g hg x => ?_,
    fun x y h => by ext; exact cons hf.through (by simp) h, by simp⟩, ?_⟩
  · ext y
    rw [hα]
    exact (congrArg f (funext fun i => by refine Fin.cases ?_ (fun _ => ?_) i <;> simp)).trans (hf.equiv g hg _)
  · ext x y
    have d : dF f = 0 := congr(($d).1)
    have := dF_cons f (y 0) x
    rw [d, Pi.zero_apply, eq_comm, sub_eq_zero] at this
    exact (congrFun (dF_map (LinearMap.proj y ∘ₗ A.subtype) b) x).symm.trans this.symm

theorem cohomology_eq_zero_of_rightExact {e : ℕ} (nor : ∀ g ∈ K, ∀ ν ∈ K ⊓ H ⊓ N, g⁻¹ * ν * g ∈ K ⊓ H ⊓ N)
    (h : ∀ (A B : Type) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (α : Representation R K A)
      (β : Representation R K B) (q : A →ₗ[R] B) (eq : EquivOn α β H q), IsModOf e α H N → IsModOf e β H N →
      Surjective q → Surjective ((cxMap eq N).H n))
    (hρ : IsModOf e ρ H N) (hk : n < k) (c : (cx ρ H N).H k) : c = 0 := by
  induction k generalizing M with
  | zero => omega
  | succ k ih =>
    obtain ⟨A, _, _, α, j, ej, inj, hα, z⟩ := exists_effacement nor hρ c
    let B := LinearMap.range j
    let β := α.quotient B (by rintro g _ ⟨m, rfl⟩; exact ⟨_, ej ⊤ g trivial m⟩)
    have s : ModSES ρ α β H j B.mkQ :=
      ⟨ej H, fun _ _ _ => rfl, inj, LinearMap.exact_map_mkQ_range j, B.mkQ_surjective, hα.smooth⟩
    have hβ : IsModOf e β H N :=
      ⟨s.surj.forall.2 fun a => (hα.smooth a).imp fun _ hU g hg => congrArg B.mkQ (hU g hg),
        s.surj.forall.2 fun a => by rw [← map_nsmul, hα.tors, map_zero],
        fun g hg => s.surj.forall.2 fun a => congrArg B.mkQ (hα.triv g hg a)⟩
    have ses := cochainComplex_shortExact s hα.triv
    obtain ⟨b, rfl⟩ := (ses.exact₃ k c).1 z
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with l | rfl
    · rw [ih hβ l b, map_zero]
    · exact (ses.exact₂ n b).2 (h _ _ α β _ s.eq hα hβ s.surj b)

theorem isCochain_comp (l : K' ≤ K) (l' : K ⊓ H ≤ K') {f : Fn G M k} :
    IsCochain (ρ.comp (Subgroup.inclusion l)) H N f ↔ IsCochain ρ H N f :=
  ⟨fun h => ⟨h.smooth, fun g hg => h.equiv ⟨g, l' ⟨g.2, hg⟩⟩ hg, h.through.anti fun _ e => ⟨⟨l' e.1, e.1.2⟩, e.2⟩, h.nil⟩,
    fun h => ⟨h.smooth, fun g hg => h.equiv (Subgroup.inclusion l g) hg, h.through.anti (by gcongr), h.nil⟩⟩

end ArtinSoluble.DiscreteCohomology
