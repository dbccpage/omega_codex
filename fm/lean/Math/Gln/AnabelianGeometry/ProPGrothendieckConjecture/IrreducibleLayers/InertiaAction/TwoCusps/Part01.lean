import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.TwoCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension CategoryTheory
theorem auxiliary_claim_holds : CuspRetraction := by
  intro p _ F _ _ _ c h i
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  have : SecondCountableTopology (Multiplicative ℤ_[p]) := inferInstanceAs (SecondCountableTopology ℤ_[p])
  let S := LightProfinite.of (Multiplicative ℤ_[p])
  have : Nonempty S := ⟨(1 : Multiplicative ℤ_[p])⟩
  let f : lightToProfinite.obj S ⟶ Profinite.of F := CompHausLike.ofHom _ ⟨c, h⟩
  have : Mono f := (CompHausLike.mono_iff_injective f).2 i
  obtain ⟨r, e⟩ := Injective.factors (𝟙 _) f
  exact ⟨r, r.hom.hom.continuous, ConcreteCategory.congr_hom e⟩
theorem exists_pow_mem_of_index_ne_zero₂ {G : Type} [Group G] (H : Subgroup G) (h : H.index ≠ 0) (e : G) : ∃ r ≠ 0, e ^ r ∈ H := (H.exists_pow_mem_of_index_ne_zero h e).imp fun _ a => ⟨a.1.ne', a.2.2⟩
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F)
include A in
theorem measure_eq_zero_of_conj_invariant {G : Type} [Group G] (ac : G →* MulAut F) (ct : ∀ e, Continuous (ac e)) {j k : ℕ} (c : Multiplicative ℤ_[p] →ₜ* F) (kp : ∀ e s, ∃ t, ac e (c s) = c t) {m : TestFunctionFunctional p (Fin j → F)} (hm : IsPadicMeasure₂ m) (W : Set (Fin j → F))
    (inf : ∀ t ∉ W, ∀ H : Subgroup G, (∀ e ∈ H, ∃ s, MulAut.conj (c s) ∘ ac e ∘ t = t) → H.index = 0)
    (inv : ∀ φ ψ e, (∀ s t, φ (MulAut.conj (c s) ∘ t) = φ t) → IsScaledPullback 1 (ac e ∘ ·) φ ψ → m k φ = m k ψ) (φ) (a : ∀ s t, φ (MulAut.conj (c s) ∘ t) = φ t) (b : ∀ t ∈ W, φ t = 0) : m k φ = 0 := by
  have := (surfaceGroupBasicProperties_holds.2.2.1 p).1
  obtain ⟨S, -⟩ := quotientRelation_QS_holds p g n P F A
  let _ := MulAction.compHom F ac
  have u : ∀ s s' (t : Fin j → F), MulAut.conj (c s) ∘ MulAut.conj (c s') ∘ t = MulAut.conj (c (s * s')) ∘ t := fun s s' t => by rw [map_mul, map_mul]; rfl
  have o : ∀ t : Fin j → F, MulAut.conj (c 1) ∘ t = t := fun t => by rw [map_one, map_one]; rfl
  let R : Setoid (Fin j → F) := ⟨fun s t => ∃ z, MulAut.conj (c z) ∘ s = t, fun s => ⟨1, o s⟩, by rintro s _ ⟨z, rfl⟩; exact ⟨z⁻¹, by rw [u, inv_mul_cancel, o]⟩, by rintro s _ _ ⟨z, rfl⟩ ⟨w, rfl⟩; exact ⟨_, (u ..).symm⟩⟩
  refine markedExtensionLemma_holds p G _ R {t | φ t ≠ 0} k ⟨⟨⟨{φ | ∀ z t, φ (MulAut.conj (c z) ∘ t) = φ t}, fun a b z t => congrArg₂ (· + ·) (a z t) (b z t)⟩, fun _ _ => rfl⟩, fun a z t => congrArg (-·) (a z t)⟩ (m k)
    ⟨hallSubgroup_holds p g n F S G j fun e => ⟨1, ac e, ct e, fun w => (one_mul _).symm⟩, fun e => continuous_comp_left_tuple _ (ct e), ?_, fun s t r => ?_, ⟨(φ.2.isClopen_fiber _).compl, by rintro s _ ⟨z, rfl⟩ h; exact (a z s).trans_ne h⟩,
      fun t h => inf t (mt (b t) h)⟩ (fun φ _ ψ _ => hm.1 k φ ψ) (fun φ a D d z t => ?_) (fun φ a ψ _ e b => inv φ ψ e a fun t => (b t).trans (by rw [map_one, one_mul]; rfl)) φ a fun t => not_not.1
  · rintro e t _ ⟨z, rfl⟩
    exact (kp e z).elim fun w h => ⟨w, h ▸ (aut_comp_conj_comp (ac e) _ t).symm⟩
  · obtain ⟨D, a, b, d⟩ := SE_holds _ _ R (fun z : Multiplicative ℤ_[p] × _ => MulAut.conj (c z.1) ∘ z.2) {s} {t} (continuous_pi fun i => show Continuous fun z : _ × (Fin j → F) => c z.1 * z.2 i * (c z.1)⁻¹ by fun_prop) (fun _ _ => Iff.rfl)
      isClosed_singleton isClosed_singleton (by rintro _ rfl _ rfl; exact r)
    exact ⟨D, a, b rfl, Set.disjoint_singleton_left.1 d⟩
  by_cases v : t ∈ D
  · rw [φ.indicator_of_mem _ v]; exact (φ.indicator_of_mem _ (d.2 _ _ ⟨z, rfl⟩ v)).trans (a z t)
  · rw [φ.indicator_of_notMem _ v]; exact φ.indicator_of_notMem _ fun w => v (d.2 _ _ (R.symm ⟨z, rfl⟩) w)
include A in
theorem measure_eq_zero_of_infinite_orbits (a : MulAut F) (c : Continuous a ∧ Continuous a.symm) {j k : ℕ} {m : TestFunctionFunctional p (Fin j → F)} (hm : IsPadicMeasure₂ m) (W : Set (Fin j → F)) (inf : ∀ t, ∀ r ≠ 0, (a ^ r :) ∘ t = t → t ∈ W)
    (inv : ∀ φ ψ, IsScaledPullback 1 (a ∘ ·) φ ψ → m k φ = m k ψ) (φ) (b : ∀ t ∈ W, φ t = 0) : m k φ = 0 := by
  let K : Subgroup (MulAut F) := ⟨⟨⟨{a | (Continuous a ∧ Continuous a.symm) ∧ ∀ φ ψ, IsScaledPullback 1 (a ∘ ·) φ ψ → m k φ = m k ψ}, fun {a b} u v => ⟨⟨u.1.1.comp v.1.1, v.1.2.comp u.1.2⟩, fun φ ψ e => (exists_Tv_of_continuous 1 _ (continuous_comp_left_tuple _ u.1.1) φ).elim fun ξ w =>
    (u.2 φ ξ w).trans (v.2 ξ ψ fun t => by rw [e, w]; simp [Function.comp_def])⟩⟩, ⟨continuous_id, continuous_id⟩, fun φ ψ e => congrArg _ (LocallyConstant.ext fun t => by rw [e]; simp)⟩,
    fun {a} u => ⟨u.1.symm, fun φ ψ e => (u.2 ψ φ fun t => by rw [e]; simp [Function.comp_def]).symm⟩⟩
  exact measure_eq_zero_of_conj_invariant A K.subtype (·.2.1.1) 1 (fun _ _ => ⟨1, map_one _⟩) hm W (fun t w H o => by_contra fun i => (exists_pow_mem_of_index_ne_zero₂ H i ⟨a, c, inv⟩).elim fun r e => (o _ e.2).elim fun _ d => w (inf t r e.1 (by simpa using d)))
    (fun φ ψ e _ => e.2.2 φ ψ) φ (fun _ t => by simp) b
theorem twoCuspsPower_x (x : Multiplicative ℤ_[p] →ₜ* P) (s) : x s ∈ TwoCuspSubgroup A x ∧ A.c s.toAdd ∈ TwoCuspSubgroup A x :=
  have h (c : Multiplicative ℤ_[p] →ₜ* P) (m : c (ofAdd 1) ∈ TwoCuspSubgroup A x) : c s ∈ TwoCuspSubgroup A x := k2_Z (fun t => c (ofAdd t) ∈ TwoCuspSubgroup A x) ((Subgroup.isClosed_topologicalClosure _).preimage c.continuous) (fun a => k2_nat c a ▸ pow_mem m a) s.toAdd
  ⟨h x (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inl rfl))), h _ (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (.inr rfl)))⟩
end
theorem invariantMeasuresOnCusp_holds : InvariantMeasuresOnCusp := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x _ _ _ ml j m k s s1 hm h φ a
  refine measure_eq_zero_of_infinite_orbits A _ ⟨continuous_mulAut_conj₂ _, (cs_in _).continuous_invFun⟩ hm (Set.range (A.φ ∘ x ∘ ·)) (fun t r r0 e => ?_) h φ (Set.forall_mem_range.2 a)
  rw [← map_pow, ← map_pow, ← map_pow] at e
  choose z hz using fun i => ml (t i) (s ^ r) (mt (pow_eq_one_iff_left r0).1 s1) (Commute.symm (mul_inv_eq_iff_eq_mul.1 (congrFun e i)))
  exact ⟨z, funext fun i => (hz i).symm⟩
theorem co_of (rt : CuspRetraction) (si : InvariantMeasuresOnCusp) : CuspBoundaries := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x j1 j2 ij ml j f h hk
  obtain ⟨r, r1, r2⟩ := rt p F _ (A.φ.comp x).continuous ij
  obtain ⟨m, m1, m2⟩ := cuspidal_extension_lemma_two p (Fin (j + 1) → F) Unit (fun _ _ => False) (fun _ => cj A x (ofAdd 1)) (fun _ => Λ.pr (j + 1) f) (fun _ => continuous_comp_left_tuple _ (continuous_mulAut_conj₂ _)) (fun _ => Λ.ms _ _ h) fun k ψ _ b => by
    simp only [Finset.univ_unique, Finset.sum_singleton] at b ⊢
    exact hk k _ fun t => by rw [map_one, one_mul, sub_eq_zero.1 (b t)]
  have m3 := fun k φ ψ => m2 () k φ ψ (fun _ _ h => h.elim)
  let D {k} (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) := φ - φ.comap ⟨_, continuous_comp_left_tuple _ ((A.φ.comp x).continuous.comp r1)⟩
  have d : ∀ {k} (φ : LocallyConstant _ (ZMod (p ^ k))) t, D φ t = φ t - φ (A.φ ∘ x ∘ r ∘ t) := fun _ _ => rfl
  obtain ⟨u, hu, e⟩ := (j1 j (fun k φ => m k (D φ)) ⟨fun k φ ψ => (congrArg (m k) (LocallyConstant.ext fun t => by simp only [d, LocallyConstant.add_apply]; ring)).trans (m1.1 k _ _),
    fun k k' θ φ ψ h => m1.2 k k' θ _ _ fun t => by simp only [d, h, map_sub]⟩).1 fun a a1 a2 k φ ψ hψ => by
      refine (congrArg (m k) (LocallyConstant.ext fun t => ?_)).trans (si p g n P F A Λ x j1 j2 ij ml _ (fun k φ => m k (shuffleSumTestFn a φ)) k (ofAdd 1) (by simp) ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => m1.2 k k' θ _ _ fun t => ?_⟩
        (fun φ ψ hT => ?_) (D φ) fun s => sub_eq_zero.2 (congrArg φ (funext fun i => congrArg (A.φ ∘ x) (r2 _).symm)))
      · simp only [d, hψ, shuffleSumTestFn_apply, Finset.sum_sub_distrib]; rfl
      · exact (congrArg (m k) (by ext t; simp [shuffleSumTestFn_apply, Finset.sum_add_distrib])).trans (m1.1 k _ _)
      · simp only [shuffleSumTestFn_apply, map_sum, h]
      have e := m3 k (shuffleSumTestFn a φ) (shuffleSumTestFn a ψ) fun t => by simp only [shuffleSumTestFn_apply, hT _, map_one, one_mul]; rfl
      rw [(j1 j _ (Λ.ms _ _ h)).2 ⟨_, h, rfl⟩ a a1 a2 k φ _ (shuffleSumTestFn_apply a φ)] at e
      exact (sub_eq_zero.1 e.symm).symm
  refine ⟨u, hu, fun k φ ψ b => ?_⟩
  rw [e, m3 k φ ψ fun t => by rw [b, map_one, one_mul], ← Mz_map_sub m1, ← Mz_map_sub m1]
  refine congrArg _ (LocallyConstant.ext fun t => ?_)
  change ψ t - φ t = D ψ t - D φ t
  rw [d, d, b (A.φ ∘ _), show cj A x (ofAdd 1) (A.φ ∘ x ∘ r ∘ t) = A.φ ∘ x ∘ r ∘ t from funext fun i => (((Commute.all _ _).map x).map A.φ).mul_inv_cancel]; simp
theorem twoCuspsFree_of (rt : CuspRetraction) : TwoCuspsFree := by
  intro p _ g n P F _ _ _ _ _ _ A Λ x _ _ ij _ T _ _ _ B t h
  obtain ⟨r, r1, r2⟩ := rt p F _ (A.φ.comp x).continuous ij
  have e : ∀ f, A.φ (t f) = A.φ (x (B.ex f)) := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators B.gen (A.φ.comp t).toMonoidHom (A.φ.comp (x.comp B.ex)).toMonoidHom (A.φ.comp t).continuous (A.φ.comp (x.comp B.ex)).continuous (by
    rintro _ (rfl | rfl)
    exacts [congrArg A.φ ((h _).1.trans (congrArg x (B.xx _).symm)), ((congrArg A.φ (h _).2).trans (map_lastCusp_eq_one A _)).trans (((congrArg (A.φ.comp x) (B.xy _)).trans (map_one _)).symm)]))
  have N : ∀ f ∈ B.N, t f ∈ A.N := fun f o => (e f).trans ((congrArg (A.φ.comp x) o).trans (map_one _))
  have dl : ∀ (Φ : P → ZMod (p ^ 1)) (Ψ : T → _) l y, IteratedDifference₃ l (Ψ - Φ ∘ t) y = IteratedDifference₃ l Ψ y - IteratedDifference₃ (l.map t) Φ (t y) := fun Φ Ψ l => l.rec (fun _ => rfl) fun a l o y =>
    (congrArg₂ (· - ·) (o _) (o _)).trans (by rw [map_mul]; exact sub_sub_sub_comm ..)
  refine (injective_iff_map_eq_one t).2 fun f o => by_contra fun f1 => ?_
  have fN : f ∈ B.N := ij (((e f).symm.trans (by rw [o, map_one])).trans (map_one (A.φ.comp x)).symm)
  obtain ⟨j, Ψ, a, b⟩ := measure_product_lemma_two p T B.free.1 f f1
  replace a : IsDegreeBelow B.N j Ψ := ⟨a.1, fun l u _ y _ => a.2 l u (fun _ _ => trivial) y trivial⟩
  induction j generalizing Ψ with
  | zero => exact b ((a.2 [] rfl nofun f fN).trans (a.2 [] rfl nofun 1 (one_mem _)).symm)
  | succ j ih =>
    obtain ⟨Φ, c, d⟩ := SC_holds p g n P F A j 1 ⟨_, (measure_product_lemma_eight p T B _ j Ψ a.1).comp_continuous (continuous_pi fun i => r1.comp (continuous_apply i))⟩
    refine ih (Ψ - Φ ∘ t) (by simpa [o] using b) (measure_product_lemma_three_of_lemmas measure_product_lemma_seven free_pair_kernel_generation p T B _ j _ ⟨a.1.sub (c.1.comp_continuous t.continuous), fun l u v y w => by
      rw [dl, a.2 l u v y w, c.2 _ (by simpa using u) (by simpa using fun z m => N z (v z m)) _ (N y w), sub_zero]⟩ fun s => ?_)
    rw [FreePair₂.sy, dl, map_one, List.map_ofFn, show t ∘ _ = fun i => x (ofAdd (s i)) * A.c 1 * (x (ofAdd (s i)))⁻¹ from funext fun i => by simp [FreePair₂.Y, h], d, sub_eq_zero]
    exact congrArg (B.sy j Ψ) (funext fun i => (r2 (s i)).symm)
end ProPGrothendieck.MarkedExtensions₂.T
