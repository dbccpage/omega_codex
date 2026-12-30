import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.ContinuousExtension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
def dm {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) : Fin g ⊕ Fin g → A := Sum.elim (-x ∘ .inr) (x ∘ .inl)
theorem relationRow_eq_dotProduct {A : Type} [CommRing A] {g : ℕ} (x v : Fin g ⊕ Fin g → A) : mu x v = dm x ⬝ᵥ v := by simp [mu, dm, dotProduct, Finset.sum_sub_distrib, neg_add_eq_sub]
theorem relationRowVector_map {A K : Type} [CommRing A] [CommRing K] (a : A →+* K) {g : ℕ} (x : Fin g ⊕ Fin g → A) (i) : dm (a ∘ x) i = a (dm x i) := by cases i <;> simp [dm]
section
variable {O R K M V : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] {θ : O →* R}
theorem cocycle_of_mem_cocycleSpan [CommRing K] {a : R →+* K} {w} (h : w ∈ CocycleSpan θ a) : ∀ x y, w (x * y) = w x + a (θ x) * w y := span_induction (by rintro _ ⟨z, u, rfl⟩ x y; simp [u.2]) (by simp)
  (fun _ _ _ _ u v x y => by simp only [Pi.add_apply, u, v]; ring) (fun _ _ _ u x y => by simp only [Pi.smul_apply, u, smul_eq_mul]; ring) h
theorem comp_mem_cocycleSpan [CommRing K] (a : R →+* K) {z} (h : IsContinuousCocycle₃ θ z) : a ∘ z ∈ CocycleSpan θ a := subset_span ⟨z, h, rfl⟩
variable [IsTopologicalRing R]
theorem mem_cocycleSpan_id_iff {w} : w ∈ CocycleSpan θ (.id R) ↔ IsContinuousCocycle₃ θ w := ⟨fun h => ⟨span_induction (by rintro _ ⟨z, u, rfl⟩; exact u.1) continuous_const (fun _ _ _ _ => .add) (fun c _ _ u => u.const_smul c) h, cocycle_of_mem_cocycleSpan h⟩, comp_mem_cocycleSpan _⟩
theorem isContinuousCocycle_sub_one (c : Continuous θ) : IsContinuousCocycle₃ θ (θ - 1) := ⟨c.sub continuous_const, fun x y => by simp; ring⟩
theorem coboundarySpan_le_cocycleSpan [CommRing K] (a : R →+* K) (c : Continuous θ) : CoboundarySpan θ a ≤ CocycleSpan θ a := (span_singleton_le_iff_mem _ _).2 (by convert comp_mem_cocycleSpan a (isContinuousCocycle_sub_one c); simp)
omit [IsTopologicalRing R]
variable [Field K] {a : R →+* K} [AddCommGroup V] [Module K V] (π : CocycleSpan θ a →ₗ[K] V) (s : Function.Surjective π) (k : ∀ z, π z = 0 ↔ z.1 ∈ CoboundarySpan θ a)
include s k
theorem sa_ex (f : End K (O → K)) (h : ∀ z ∈ CocycleSpan θ a, f z ∈ CocycleSpan θ a) (h' : ∀ z ∈ CoboundarySpan θ a, f z ∈ CoboundarySpan θ a) : ∃ g : End K V, ∀ z, g (π z) = π ⟨_, h _ z.2⟩ := by
  obtain ⟨r, e⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  exact ⟨π ∘ₗ f.restrict h ∘ₗ r, fun z => sub_eq_zero.1 ((map_sub (π ∘ₗ f.restrict h) _ _).symm.trans ((k _).2 (h' _ ((k (r (π z) - z)).1 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun e _)))))⟩
theorem sa_iff (κ : M → O → O) (h : ∀ u, ∀ z ∈ CocycleSpan θ a, z ∘ κ u ∈ CocycleSpan θ a) (b : CoboundarySpan θ a ≤ CocycleSpan θ a) (ρ : M → End K V) (e : ∀ u z, ρ u (π z) = π ⟨_, h u _ z.2⟩) : SpansCohomologyEndomorphisms θ a κ ↔ span K (Set.range ρ) = ⊤ := by
  have q : ∀ (c : M →₀ K) (z y : CocycleSpan θ a), y.1 - c.sum (fun u t => t • z.1 ∘ κ u) ∈ CoboundarySpan θ a ↔ c.sum (fun u t => t • ρ u) (π z) = π y := fun c z y => by
    rw [eq_comm, ← sub_eq_zero, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, e, ← map_smul, ← map_sum, ← map_sub, k]; simp
  simp only [eq_top_iff', Finsupp.mem_span_range_iff_exists_finsupp]
  refine ⟨fun H g => ?_, fun H f u v => (sa_ex π s k f u v).elim fun g l => (H g).imp fun c m z n => (q c ⟨z, n⟩ ⟨_, u z n⟩).2 ((LinearMap.congr_fun m _).trans (l _))⟩
  obtain ⟨r, e⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  obtain ⟨t, f⟩ := (CocycleSpan θ a).subtype.exists_leftInverse_of_injective (ker_subtype _)
  have f : ∀ z : CocycleSpan θ a, t z = z := LinearMap.congr_fun f
  exact (H ((CocycleSpan θ a).subtype ∘ₗ r ∘ₗ g ∘ₗ π ∘ₗ t) (fun z _ => Subtype.prop _) fun z m => by simp [f ⟨z, b m⟩, (k ⟨z, b m⟩).2 m]).imp fun c m => LinearMap.ext (s.forall.2 fun z =>
    ((q c z _).1 (m z z.2)).trans ((LinearMap.congr_fun e _).trans (by simp [f])))
end
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
theorem mu_z {A : Type} [CommRing A] (θ : L.O →* A) {z : L.O → A} (h : ∀ x y, z (x * y) = z x + θ x * z y) : mu (θ ∘ L.z - 1) (z ∘ L.z) = 0 :=
  (sd_mu L.z θ _).symm.trans (sd_z (lm θ) L.S h)
theorem finrank_of_relationRow_ker {K : Type} [Field K] {Z : Submodule K (L.O → K)} {x} (h1 : ∀ z ∈ Z, z ∘ L.z = 0 → z = 0) (h2 : ∀ v, mu x v = 0 ↔ ∃ z ∈ Z, z ∘ L.z = v) :
    Module.Finite K Z ∧ (dm x ≠ 0 → finrank K Z = 2 * L.h + 3) ∧ (dm x = 0 → finrank K Z = 2 * L.h + 4) := by
  classical
  have i : Function.Injective (LinearMap.funLeft K K L.z ∘ₗ Z.subtype) := (injective_iff_map_eq_zero _).2 fun z e => Subtype.ext (h1 z z.2 e)
  rw [← LinearMap.finrank_range_of_inj i, show LinearMap.range _ = LinearMap.ker (dotProductEquiv K _ (dm x)) from Submodule.ext fun v => Subtype.exists.trans (by
    rw [LinearMap.mem_ker, dotProductEquiv_apply_apply, ← relationRow_eq_dotProduct, h2]; exact exists_congr fun _ => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩)]
  refine ⟨.of_injective _ i, fun n => ?_, fun e => by rw [e, map_zero, LinearMap.ker_zero]; simp; omega⟩
  have := Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.2 n)
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this; omega
variable [Pf E] (h2 : p ≠ 2) (ax : W.Ax) {o : Subring (PadicAlgCl p)} (h : IsIntegersOfFiniteExtension o) {σ K : Type} [Finite σ] [Field K] {θ : L.O →* MvPowerSeries σ o} (c : Continuous θ) (a : MvPowerSeries σ o →+* K)
include h2 ax h c
theorem cocycleSpan_eq_zero_of_generators : ∀ z ∈ CocycleSpan θ a, z ∘ L.z = 0 → z = 0 := fun z m e => by
  obtain ⟨J, hJ, -⟩ := (splitCocycle_holds p E W h2 ax L o σ θ θ h c c).2.1
  have : ∀ x, z x = ∑ i, a (J x i) * z (L.z i) := fun x => span_induction (p := fun z _ => z x = ∑ i, a (J x i) * z (L.z i)) (by rintro _ ⟨z, u, rfl⟩; simp [hJ z u x]) (by simp)
    (fun _ _ _ _ u v => by simp [u, v, mul_add, Finset.sum_add_distrib]) (fun _ _ _ u => by simp [u, Finset.mul_sum, mul_left_comm, -Fintype.sum_sum_type]) m
  exact funext fun x => by simp [this x, show ∀ i, z (L.z i) = 0 from congrFun e]
theorem exists_relationRowVector_ne_zero (n : ∃ x, a (θ x) ≠ 1) : ∃ k, a (dm (θ ∘ L.z - 1) k) ≠ 0 := by
  by_contra! u
  exact n.elim fun x n => n (by simpa [sub_eq_zero] using congrFun (cocycleSpan_eq_zero_of_generators L h2 ax h c a _ (comp_mem_cocycleSpan a (isContinuousCocycle_sub_one c)) (funext (Sum.forall.2 ⟨fun i => u (.inr i), fun i =>
    neg_eq_zero.1 ((map_neg a _).symm.trans (u (.inl i)))⟩))) x)
open Classical in
theorem exists_cocycle_koszul_values : ∃ z : _ × _ → _, ∀ i, IsContinuousCocycle₃ θ (z i) ∧ z i ∘ L.z = Pi.single i.1 (dm (θ ∘ L.z - 1) i.2) - Pi.single i.2 (dm (θ ∘ L.z - 1) i.1) :=
  Classical.skolem.1 fun i => ((splitCocycle_holds p E W h2 ax L o σ θ θ h c c).1 _).1 (by simp [relationRow_eq_dotProduct, mul_comm])
open Classical in
omit h2 ax h c [Finite σ] [Pf E] in
theorem sum_smul_koszul_cocycle_comp_eq {z : _ × _ → _} (hz : ∀ i, z i ∘ L.z = Pi.single i.1 (dm (θ ∘ L.z - 1) i.2) - Pi.single i.2 (dm (θ ∘ L.z - 1) i.1)) {k} (n : a (dm (θ ∘ L.z - 1) k) ≠ 0)
    {v} (e : mu (a ∘ (θ ∘ L.z - 1)) v = 0) : (∑ i, (v i / a (dm (θ ∘ L.z - 1) k)) • a ∘ z (i, k)) ∘ L.z = v := funext fun l => by
  simp only [relationRow_eq_dotProduct, dotProduct, relationRowVector_map] at e
  simp only [Function.comp, Finset.sum_apply, Pi.smul_apply, show ∀ i l, z i (L.z l) = _ from fun i => congrFun (hz i), Pi.sub_apply, Pi.single_apply, smul_eq_mul, map_sub, mul_sub,
    Finset.sum_sub_distrib, apply_ite a, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, div_mul_eq_mul_div, ← Finset.sum_div,
    mul_comm (v _), e]
  simp [n]
theorem relationRow_eq_zero_iff_exists_cocycleSpan (n : (∃ x, a (θ x) ≠ 1) ∨ θ = 1) (v) : mu (a ∘ (θ ∘ L.z - 1)) v = 0 ↔ ∃ z ∈ CocycleSpan θ a, z ∘ L.z = v := by
  classical
  refine ⟨fun e => ?_, by rintro ⟨z, m, rfl⟩; convert mu_z L (a.toMonoidHom.comp θ) (cocycle_of_mem_cocycleSpan m); funext; simp⟩
  rcases n with n | rfl
  · obtain ⟨k, n⟩ := exists_relationRowVector_ne_zero L h2 ax h c a n
    obtain ⟨z, hz⟩ := exists_cocycle_koszul_values L h2 ax h c
    exact ⟨_, sum_smul_mem _ _ fun i _ => comp_mem_cocycleSpan a (hz _).1, sum_smul_koszul_cocycle_comp_eq L a (fun i => (hz i).2) n e⟩
  · choose z u t using fun i => ((splitCocycle_holds p E W h2 ax L o σ 1 1 h c c).1 (Pi.single i 1)).1 (by simp [mu])
    exact ⟨∑ i, v i • a ∘ z i, sum_smul_mem _ _ fun i _ => comp_mem_cocycleSpan a (u i), funext fun l => by simp [show ∀ i l, z i (L.z l) = _ from fun i => congrFun (t i), Pi.single_apply, -Fintype.sum_sum_type]⟩
theorem cocycleSpan_eq_cocycleSpan_comp [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] (ca : Continuous a) (n : (∃ x, a (θ x) ≠ 1) ∨ θ = 1) : CocycleSpan θ a = CocycleSpan (a.toMonoidHom.comp θ) (.id K) := by
  have l : CocycleSpan θ a ≤ CocycleSpan (a.toMonoidHom.comp θ) (.id K) := span_le.2 (by rintro _ ⟨z, u, rfl⟩; exact mem_cocycleSpan_id_iff.2 ⟨ca.comp u.1, cocycle_of_mem_cocycleSpan (comp_mem_cocycleSpan a u)⟩)
  refine l.antisymm fun w m => ((relationRow_eq_zero_iff_exists_cocycleSpan L h2 ax h c a n (w ∘ L.z)).1 (by convert mu_z L _ (mem_cocycleSpan_id_iff.1 m).2; funext; simp)).elim fun z u => continuousCocycle_ext_generators L (mem_cocycleSpan_id_iff.1 (l u.1)) (mem_cocycleSpan_id_iff.1 m) u.2 ▸ u.1
theorem Zs_comp_eq_Zs_baseChange {o' : Subring (PadicAlgCl p)} {τ : Type} [Finite τ] (b : MvPowerSeries σ o →+* MvPowerSeries τ o') (a : _ →+* K) (h' : IsIntegersOfFiniteExtension o') (cb : Continuous b) (n : ∃ x, a (b (θ x)) ≠ 1) :
    CocycleSpan θ (a.comp b) = CocycleSpan (b.toMonoidHom.comp θ) a := by
  have l : CocycleSpan θ (a.comp b) ≤ CocycleSpan (b.toMonoidHom.comp θ) a := span_le.2 (by rintro _ ⟨z, u, rfl⟩; exact comp_mem_cocycleSpan a ⟨cb.comp u.1, cocycle_of_mem_cocycleSpan (comp_mem_cocycleSpan b u)⟩)
  refine l.antisymm fun w m => ((relationRow_eq_zero_iff_exists_cocycleSpan L h2 ax h c _ (.inl n) (w ∘ L.z)).1 (by convert mu_z L ((a.comp b).toMonoidHom.comp θ) (cocycle_of_mem_cocycleSpan m); funext; simp)).elim fun z u =>
    sub_eq_zero.1 (cocycleSpan_eq_zero_of_generators L h2 ax h' (cb.comp c) a _ (sub_mem (l u.1) m) (sub_eq_zero.2 u.2)) ▸ u.1
theorem finrank_cocycleSpan (n : ∃ x, a (θ x) ≠ 1) : Module.Finite K (CocycleSpan θ a) ∧ finrank K (CocycleSpan θ a) = 2 * L.h + 3 :=
  (finrank_of_relationRow_ker L (cocycleSpan_eq_zero_of_generators L h2 ax h c a) (relationRow_eq_zero_iff_exists_cocycleSpan L h2 ax h c a (.inl n))).imp_right fun u => u.1 ((exists_relationRowVector_ne_zero L h2 ax h c a n).elim fun k n e => n ((relationRowVector_map ..).symm.trans (congrFun e k)))
omit h2 ax h c
theorem universalCharacterBaseChange_holds : UniversalCharacterBaseChange := by
  refine fun p _ E _ _ _ W h2 ax L o Φ θ χ c c' => ⟨fun o' σ K _ _ b a h cb n => ⟨Zs_comp_eq_Zs_baseChange L h2 ax Φ.oi c b a h cb n, (finrank_cocycleSpan L h2 ax Φ.oi c _ n).2, cocycleSpan_eq_zero_of_generators L h2 ax Φ.oi c _⟩,
    fun a t n => ⟨cocycleSpan_eq_cocycleSpan_comp L h2 ax Φ.oi c a t.1 (.inl n), fun m hm n' => le_antisymm (span_mono ?_) (span_le.2 ?_)⟩⟩
  · rintro _ ⟨u, b, b1, u1, u2, rfl⟩
    exact ⟨_, _, ⟨t.1.comp b1.1, cocycle_of_mem_cocycleSpan (comp_mem_cocycleSpan a b1)⟩, t.1.comp u1, fun x y => by simp [u2], rfl⟩
  classical
  rintro _ ⟨u, b, b1, u1, u2, rfl⟩
  obtain ⟨k, n2⟩ := exists_relationRowVector_ne_zero L h2 ax Φ.oi (θ := χ * θ) (c'.mul c) a n'
  obtain ⟨r, hr⟩ := (splitCocycle_holds p E W h2 ax L o _ θ χ Φ.oi c c').2.2 m hm
  obtain ⟨⟨w, _⟩, y, rfl⟩ : b ∈ (ExtensionCocycleSpan θ a χ m).map (LinearMap.snd _ _ _) := (cocycleSpan_eq_cocycleSpan_comp L h2 ax Φ.oi c a t.1 (.inl n)).ge.trans (span_le.2 (by
    rintro _ ⟨z, v, rfl⟩
    have v' : IsContinuousCocycle₃ θ (dm ((χ * θ) ∘ L.z - 1) k • z) := mem_cocycleSpan_id_iff.1 (smul_mem _ _ (mem_cocycleSpan_id_iff.2 v))
    obtain ⟨w, w1, w2, -⟩ := (hr _ v' (Pi.single k (∑ i, r i * z (L.z i)))).1 (by simp [relationRow_eq_dotProduct, Finset.mul_sum, mul_left_comm, -Fintype.sum_sum_type])
    exact (smul_mem_iff _ n2).1 ⟨_, subset_span ⟨w, _, v', w1, w2, rfl⟩, funext fun x => map_mul a _ _⟩)) (mem_cocycleSpan_id_iff.2 b1)
  obtain ⟨y1, y2⟩ := span_induction (p := fun w _ => Continuous w.1 ∧ ∀ x y, w.1 (x * y) = w.1 x + a (χ x) * a (θ x) * w.1 y + a (m x) * a (θ x) * w.2 y)
    (by rintro _ ⟨u, b, -, u1, u2, rfl⟩; exact ⟨t.1.comp u1, fun x y => by simp [u2]⟩) ⟨continuous_const, by simp⟩
    (fun _ _ _ _ u v => ⟨u.1.add v.1, fun x y => by simp [u.2, v.2]; ring⟩) (fun s _ _ u => ⟨u.1.const_smul s, fun x y => by simp [u.2]; ring⟩) y
  have : u - w ∈ (ExtensionCocycleSpan θ a χ m).comap (LinearMap.inl _ _ _) := (cocycleSpan_eq_cocycleSpan_comp L h2 ax Φ.oi (θ := χ * θ) (c'.mul c) a t.1 (.inl n')).ge.trans (span_le.2 (by
    rintro _ ⟨z, v, rfl⟩
    exact subset_span ⟨z, 0, ⟨continuous_const, by simp⟩, v.1, by simpa using v.2, Prod.ext rfl (funext fun _ => (map_zero a).symm)⟩))
      (mem_cocycleSpan_id_iff.2 ⟨u1.sub y1, fun x y => by have := y2 x y; simp [u2] at this ⊢; linear_combination -this⟩)
  simpa using (ExtensionCocycleSpan θ a χ m).add_mem this y
end ProPGrothendieck.MarkedExtensions₂.B
