import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.DemushkinFiniteRing
noncomputable section
namespace ArtinSoluble.L.Blk.IwAux
open Function Demushkin Filter Topology
variable {G Λ k X R : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [Fintype k] [AddCommGroup X] [CommRing R] [TopologicalSpace R]
  {χ ε : G → Λ} {p : Λ}

variable (X) in
class Good [TopologicalSpace X] : Prop where
  [na : NonarchimedeanAddGroup X]
  [t2 : T2Space X]
  cpt : ∀ C : Set X, IsCompact C → IsCompact (closure (AddSubgroup.closure C : Set X))
attribute [local instance] Good.na Good.t2

theorem good [UniformSpace X] [IsUniformAddGroup X] [CompleteSpace X] [T2Space X] [NonarchimedeanAddGroup X] {p : ℕ} (hp : 0 < p)
    (h : ∀ x : X, Tendsto (fun n : ℕ => p ^ n • x) atTop (𝓝 0)) : Good X := ⟨fun C c => by
  refine (TotallyBounded.closure (totallyBounded_iff_subset_finite_iUnion_nhds_zero.2 fun W hW => ?_)).isCompact_of_isClosed isClosed_closure
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  let q := QuotientAddGroup.mk' V.toAddSubgroup
  have := QuotientAddGroup.discreteTopology (N := V.toAddSubgroup) V.isOpen
  have cq : Continuous q := continuous_quot_mk
  have := ((c.image cq).finite_of_discrete).to_subtype
  have f : Finite (AddSubgroup.closure (q '' C)) := AddCommGroup.finite_of_fg_torsion _ fun ⟨y, _⟩ => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, hn⟩ := ((h x).eventually_mem V.mem_nhds_zero).exists
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, pow_pos hp n, Subtype.ext ((QuotientAddGroup.eq_zero_iff _).2 hn)⟩
  exact ⟨_, Set.finite_range fun y : AddSubgroup.closure (q '' C) => y.1.out, fun x m => Set.mem_biUnion (x := (q x).out)
    ⟨⟨q x, (q.map_closure C).le ⟨x, m, rfl⟩⟩, rfl⟩ (Set.mem_vadd_set_iff_neg_vadd_mem.2 (hV (QuotientAddGroup.eq.1 (q x).out_eq)))⟩⟩

def ulim {ι : Type} [TopologicalSpace X] (U : Ultrafilter ι) (f : ι → X) : X := limUnder U f
lemma tendsto_ultrafilterLim {ι : Type} [TopologicalSpace X] {C : Set X} (c : IsCompact (closure C)) (U : Ultrafilter ι) {f : ι → X} (h : ∀ i, f i ∈ C) :
    Tendsto f U (𝓝 (ulim U f)) :=
  tendsto_nhds_limUnder ((c.ultrafilter_le_nhds' (U.map f) (univ_mem' (f := (U : Filter ι)) fun i => subset_closure (h i))).imp fun _ h => h.2)

variable (S : Sys k χ ε p)
section
variable [Module Λ X] (sm : ∀ x : X, Level χ p (LinearMap.toSpanSingleton Λ X x).ker)
include sm
lemma Sys.exists_sub {σ : Type} (a : σ → X) (f : (Set.range a).Finite) :
    ∃ N : Submodule Λ X, (∀ i, a i ∈ N) ∧ ∀ᶠ I in S.U, Par N χ (S.x I) (S.r I) (S.u I) := by
  refine ⟨.span Λ (.range a), fun i => Submodule.subset_span ⟨i, rfl⟩, ?_⟩
  have fg := Submodule.fg_span (R := Λ) f
  generalize Submodule.span Λ (.range a) = N at fg
  have l : Level χ p N.annihilator := by
    induction N, fg using Submodule.fg_induction with
    | singleton x => rw [Submodule.annihilator_span_singleton]; exact sm x
    | sup A B _ _ a b =>
      have := a.fin; have := b.fin
      rw [Submodule.annihilator_sup]
      exact ⟨inferInstanceAs (A.annihilator.toAddSubgroup ⊓ B.annihilator.toAddSubgroup).FiniteIndex, a.nil.and b.nil, a.smooth.and b.smooth⟩
  have : Finite (Λ ⧸ Module.annihilator Λ N) := AddSubgroup.finiteIndex_iff_finite_quotient.1 l.fin
  have := Module.Finite.iff_fg.2 fg
  let _ := (Module.isTorsionBySet_annihilator Λ N).module
  have := Module.Finite.of_restrictScalars_finite Λ (Λ ⧸ Module.annihilator Λ N) N
  have : Finite N := Module.finite_of_finite (Λ ⧸ Module.annihilator Λ N)
  exact S.par N l

lemma Sys.sol₀ [CompactSpace G] {h : G → X} (c : Coc χ h) : ∀ᶠ I in S.U, dot (S.r I) (fun i => Finsupp.linearCombination Λ h (S.x I i)) = 0 ∧
    ∀ g, dot (S.u I g) (fun i => Finsupp.linearCombination Λ h (S.x I i)) = h g := by
  obtain ⟨N, m, P⟩ := S.exists_sub sm h c.2.range_finite
  obtain ⟨h, rfl⟩ : ∃ h', h = N.subtype ∘ h' := ⟨fun g => ⟨_, m g⟩, rfl⟩
  refine P.mono fun I P => ?_
  obtain ⟨a, z, rfl⟩ := P.sol h (c.comap N.injective_subtype)
  simp only [← Finsupp.apply_linearCombination, (P.cocycleParametrisation a z).2, ← map_dot, z, map_zero, comp_apply, implies_true, and_self]

lemma Sys.cocycle_of_eventually_dot {a : k → X} (z : ∀ᶠ I in S.U, dot (S.r I) a = 0) {h : G → X} (e : ∀ g, ∀ᶠ I in S.U, dot (S.u I g) a = h g) :
    Coc χ h ∧ ∀ i, ∀ᶠ I in S.U, Finsupp.linearCombination Λ h (S.x I i) = a i := by
  obtain ⟨N, m, P⟩ := S.exists_sub sm a (Set.finite_range a)
  obtain ⟨a, rfl⟩ : ∃ b : k → N, a = fun i => N.subtype (b i) := ⟨fun g => ⟨_, m g⟩, rfl⟩
  simp only [← map_dot] at z e
  have := P.exists.choose_spec.fin
  obtain ⟨c, k⟩ : ∃ c : {h : G → N // Coc χ h}, ∀ᶠ I in S.U, (∀ g, dot (S.u I g) a = c.1 g) ∧ ∀ i, Finsupp.linearCombination Λ c.1 (S.x I i) = a i :=
    Ultrafilter.eventually_exists_iff.1 ((P.and z).mono fun I ⟨P, z⟩ => let ⟨c, k⟩ := P.cocycleParametrisation a (Subtype.ext z); ⟨⟨_, c⟩, fun _ => rfl, k⟩)
  obtain rfl : h = N.subtype ∘ c.1 := funext fun g => (k.and (e g)).exists.elim fun I k => by rw [← k.2, k.1.1]; rfl
  exact ⟨c.2.map _, fun i => k.mono fun I k => by rw [← Finsupp.apply_linearCombination, k.2]⟩
end

variable (χ p) in
structure IsPt (ψ : Λ →+* R) : Prop where
  cpt : IsCompact (closure (.range ψ))
  nil : IsTopologicallyNilpotent (ψ p)
  cont : Tendsto (fun g => ψ (χ g - 1)) (𝓝 1) (𝓝 0)

variable [TopologicalSpace X] [Module R X] [ContinuousSMul R X] [Good X] (ψ : Λ →+* R)
def Sys.lim (v : Ideal Λ → k → Λ) (i : k) : R := ulim S.U fun I => ψ (v I i)
def Sys.co (h : G → X) (i : k) : X := ulim S.U fun I => (S.x I i).sum fun g c => ψ c • h g
def IsContinuousTwistedCocycle (χ : G → R) (h : G → X) : Prop := Continuous h ∧ ∀ a b, h (a * b) = h a + χ a • h b

namespace IsPt
variable {ψ} (P : IsPt χ p ψ)
include P
lemma lim (v i) : Tendsto (fun I => ψ (v I i)) S.U (𝓝 (S.lim ψ v i)) := tendsto_ultrafilterLim P.cpt _ fun _ => ⟨_, rfl⟩
lemma co [CompactSpace G] {h : G → X} (c : Continuous h) (i) : Tendsto (fun I => (S.x I i).sum fun g c => ψ c • h g) S.U (𝓝 (S.co ψ h i)) :=
  tendsto_ultrafilterLim (Good.cpt _ ((P.cpt.prod (isCompact_range c)).image continuous_smul)) _ fun _ => sum_mem fun g _ =>
    AddSubgroup.subset_closure ⟨(_, _), ⟨subset_closure ⟨_, rfl⟩, g, rfl⟩, rfl⟩

section
variable [Module Λ X] (hψ : ∀ (l : Λ) (x : X), l • x = ψ l • x)
include hψ
lemma tend {ι : Type} {F : Filter ι} {f : ι → X} {y} :
    Tendsto f F (𝓝 y) ↔ ∀ V : Submodule Λ X, (V : Set X) ∈ 𝓝 0 → ∀ᶠ i in F, V.mkQ (f i) = V.mkQ y := by
  rw [← tendsto_sub_nhds_zero_iff]; simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine ⟨fun t V m => t m, fun h W m => ?_⟩
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean W m
  refine mem_map.2 ((h ⟨⟨⟨{x | ∀ l : Λ, l • x ∈ V}, fun a b l => by rw [smul_add]; exact add_mem (a l) (b l)⟩, by simp⟩,
    fun a x h l => by rw [smul_smul]; exact h _⟩ ?_).mono fun i h => hV (by simpa only [one_smul] using h 1 : f i - y ∈ V))
  exact (P.cpt.eventually_forall_of_forall_eventually (x₀ := (0 : X)) (P := fun x r => r • x ∈ V) fun r _ =>
    (continuous_snd.smul continuous_fst).tendsto' ((0 : X), r) 0 (smul_zero r) V.mem_nhds_zero).mono fun x h l => hψ l x ▸ h _ (subset_closure ⟨l, rfl⟩)

lemma smooth {V : Submodule Λ X} (m : (V : Set X) ∈ 𝓝 0) (x : X ⧸ V) : Level χ p (LinearMap.toSpanSingleton Λ _ x).ker := by
  obtain ⟨x, rfl⟩ := V.mkQ_surjective x
  have ev {ι : Type} {F : Filter ι} {f : ι → Λ} (t : Tendsto (fun i => ψ (f i)) F (𝓝 0)) : ∀ᶠ i in F, V.mkQ (f i • x) = 0 := by
    simpa [hψ] using (t.smul_const x).eventually_mem (s := V) (by simpa)
  refine ⟨AddSubgroup.finiteIndex_iff_finite_quotient.2 ((LinearMap.toSpanSingleton Λ _ (V.mkQ x)).quotKerEquivRange.toEquiv.finite_iff.2 ?_),
    ev (f := fun n : ℕ => p ^ n) (by simp only [map_pow]; exact P.nil), ev P.cont⟩
  have : DiscreteTopology (X ⧸ V) := QuotientAddGroup.discreteTopology (V.toAddSubgroup.isOpen_of_mem_nhds m)
  have cq : Continuous fun r : R => V.mkQ (r • x) := continuous_quot_mk.comp (by fun_prop)
  refine ((P.cpt.image cq).finite_of_discrete.subset ?_).to_subtype
  rintro _ ⟨l, rfl⟩; exact ⟨_, subset_closure ⟨l, rfl⟩, by simp [← hψ]⟩
end

theorem sol [CompactSpace G] {h : G → X} (c : IsContinuousTwistedCocycle (fun g => ψ (χ g)) h) :
    dot (S.lim ψ S.r) (S.co ψ h) = 0 ∧ ∀ g, dot (S.lim ψ (S.u · g)) (S.co ψ h) = h g := by
  obtain ⟨_, hψ⟩ : ∃ _ : Module Λ X, ∀ (l : Λ) (x : X), l • x = ψ l • x := ⟨.compHom X ψ, fun _ _ => rfl⟩
  have s (V : Submodule Λ X) (m) := S.sol₀ (P.smooth hψ m) (h := V.mkQ ∘ h)
    ⟨fun a b => by simp [c.2, ← hψ], (IsLocallyConstant.iff_eventually_eq _).2 fun g => (P.tend hψ).1 (c.1.tendsto g) V m⟩
  have e (v : Ideal Λ → k → Λ) (y) (H : ∀ V : Submodule Λ X, (V : Set X) ∈ 𝓝 0 →
      ∀ᶠ I in S.U, dot (v I) (fun i => Finsupp.linearCombination Λ (V.mkQ ∘ h) (S.x I i)) = V.mkQ y) : dot (S.lim ψ v) (S.co ψ h) = y := by
    refine tendsto_nhds_unique (tendsto_finset_sum _ fun i _ => (P.lim S v i).smul (P.co S c.1 i)) ((P.tend hψ).2 ?_)
    simp only [← Finsupp.apply_linearCombination, ← map_dot (Submodule.mkQ _), ← hψ] at H ⊢; exact H
  exact ⟨e _ _ fun V m => (s V m).mono fun _ h => h.1, fun g => e _ _ fun V m => (s V m).mono fun _ h => h.2 g⟩

theorem isCocycle_limit_and_coord_eq {a : k → X} (z : dot (S.lim ψ S.r) a = 0) :
    IsContinuousTwistedCocycle (fun g => ψ (χ g)) (fun g => dot (S.lim ψ (S.u · g)) a) ∧ S.co ψ (fun g => dot (S.lim ψ (S.u · g)) a) = a := by
  obtain ⟨_, hψ⟩ : ∃ _ : Module Λ X, ∀ (l : Λ) (x : X), l • x = ψ l • x := ⟨.compHom X ψ, fun _ _ => rfl⟩
  have t (v : Ideal Λ → k → Λ) : Tendsto (fun I => dot (v I) a) S.U (𝓝 (dot (S.lim ψ v) a)) := by
    simp only [dot, hψ]; exact tendsto_finset_sum _ fun i _ => (P.lim S v i).smul_const _
  simp only [P.tend hψ, map_dot] at t
  have s (V : Submodule Λ X) (m) := S.cocycle_of_eventually_dot (P.smooth hψ m) (a := fun i => V.mkQ (a i)) (by simpa only [z, map_zero] using t S.r V m) fun g => t (S.u · g) V m
  refine ⟨⟨continuous_iff_continuousAt.2 fun g => (P.tend hψ).2 fun V m => (s V m).1.2.eventually_eq g, fun x y => ?_⟩,
    funext fun i => Tendsto.limUnder_eq ((P.tend hψ).2 fun V m => ?_)⟩
  · rw [← hψ]; exact (tendsto_const_nhds_iff (l := (S.U : Filter (Ideal Λ)))).1 ((P.tend hψ).2 fun V m => .of_forall fun _ => (s V m).1.1 x y)
  simp only [← hψ, map_finsuppSum, map_smul]; exact (s V m).2 i

theorem mem [IsTopologicalRing R] [Good R] (g) : S.lim ψ S.r ⬝ᵥ S.lim ψ (S.t · g) = ψ (χ g - ε g) := by
  obtain ⟨_, hψ⟩ : ∃ _ : Module Λ R, ∀ (l : Λ) (x : R), l • x = ψ l • x := ⟨.compHom R ψ, fun _ _ => rfl⟩
  refine tendsto_nhds_unique (tendsto_finset_sum _ fun i _ => (P.lim S _ i).mul (P.lim S _ i)) ((P.tend hψ).2 fun V m =>
    (S.mem _ (P.smooth hψ m (V.mkQ 1)) g).mono fun I h => (Submodule.Quotient.eq V).2 ?_)
  simpa [hψ, dotProduct] using (Submodule.Quotient.mk_eq_zero V (x := (S.r I ⬝ᵥ S.t I g - (χ g - ε g)) • 1)).1 h
end IsPt
end ArtinSoluble.L.Blk.IwAux
