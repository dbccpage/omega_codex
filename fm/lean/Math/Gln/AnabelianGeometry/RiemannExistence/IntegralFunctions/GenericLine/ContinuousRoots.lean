import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.RootsCovering
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.LiftOverConvexBase

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

theorem isCoveringMap_pullback {Y U E : Type*} [TopologicalSpace Y] [TopologicalSpace U] [TopologicalSpace E]
    {p : Y → U} (hp : IsCoveringMap p) {g : E → U} (hg : Continuous g) :
    IsCoveringMap (fun q : {q : E × Y // g q.1 = p q.2} => q.1.1) := by
  intro e0
  obtain ⟨hdisc, V, hxV, hVo, hpV, H, hH⟩ := hp (g e0)
  set π : {q : E × Y // g q.1 = p q.2} → E := fun q => q.1.1 with hπ
  have hπc : Continuous π := continuous_fst.comp continuous_subtype_val
  let ι : ↑(p ⁻¹' {g e0}) → ↑(π ⁻¹' {e0}) := fun y =>
    ⟨⟨(e0, y.1), (Set.mem_singleton_iff.1 y.2).symm⟩, rfl⟩
  let κ : ↑(π ⁻¹' {e0}) → ↑(p ⁻¹' {g e0}) := fun q =>
    ⟨q.1.1.2, by
      show p q.1.1.2 ∈ ({g e0} : Set U)
      have h1 : q.1.1.1 = e0 := q.2
      rw [← q.1.2, h1]; rfl⟩
  have hικ : ∀ q, ι (κ q) = q := by
    intro q
    apply Subtype.ext; apply Subtype.ext
    have h1 : q.1.1.1 = e0 := q.2
    show (e0, q.1.1.2) = q.1.1
    exact Prod.ext h1.symm rfl
  have hκι : ∀ y, κ (ι y) = y := fun y => rfl
  have hιc : Continuous ι :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk continuous_subtype_val) _) _
  have hκc : Continuous κ :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  have hdisc' : DiscreteTopology ↑(π ⁻¹' {e0}) :=
    DiscreteTopology.of_continuous_injective hκc (fun a b hab => by rw [← hικ a, ← hικ b, hab])
  refine ⟨hdisc', g ⁻¹' V, hxV, hVo.preimage hg, (hVo.preimage hg).preimage hπc, ?_⟩
  have memV : ∀ q : ↑(π ⁻¹' (g ⁻¹' V)), p q.1.1.2 ∈ V := by
    intro q; have := q.2; simp only [Set.mem_preimage] at this; rw [← q.1.2]; exact this
  have memH : ∀ (u : ↑(g ⁻¹' V)) (j : ↑(π ⁻¹' {e0})),
      g u.1 = p (H.symm (⟨g u.1, u.2⟩, κ j)).1 := by
    intro u j
    have := hH (H.symm (⟨g u.1, u.2⟩, κ j))
    rw [Homeomorph.apply_symm_apply] at this
    exact this
  let toF : ↑(π ⁻¹' (g ⁻¹' V)) → ↑(g ⁻¹' V) × ↑(π ⁻¹' {e0}) := fun q =>
    (⟨q.1.1.1, q.2⟩, ι (H ⟨q.1.1.2, memV q⟩).2)
  let invF : ↑(g ⁻¹' V) × ↑(π ⁻¹' {e0}) → ↑(π ⁻¹' (g ⁻¹' V)) := fun uj =>
    ⟨⟨(uj.1.1, (H.symm (⟨g uj.1.1, uj.1.2⟩, κ uj.2)).1), memH uj.1 uj.2⟩, uj.1.2⟩
  have hHq : ∀ q : ↑(π ⁻¹' (g ⁻¹' V)),
      H ⟨q.1.1.2, memV q⟩ = (⟨g q.1.1.1, q.2⟩, (H ⟨q.1.1.2, memV q⟩).2) := by
    intro q
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    rw [hH]; exact q.1.2.symm
  have left : ∀ q, invF (toF q) = q := by
    intro q
    apply Subtype.ext; apply Subtype.ext
    show (q.1.1.1, (H.symm (⟨g q.1.1.1, q.2⟩, κ (ι (H ⟨q.1.1.2, memV q⟩).2))).1) = q.1.1
    rw [hκι, ← hHq, Homeomorph.symm_apply_apply]
  have right : ∀ uj, toF (invF uj) = uj := by
    intro uj
    refine Prod.ext rfl ?_
    show ι (H ⟨(H.symm (⟨g uj.1.1, uj.1.2⟩, κ uj.2)).1, _⟩).2 = uj.2
    have : (⟨(H.symm (⟨g uj.1.1, uj.1.2⟩, κ uj.2)).1, memV (invF uj)⟩ : ↑(p ⁻¹' V)) =
        H.symm (⟨g uj.1.1, uj.1.2⟩, κ uj.2) := Subtype.ext rfl
    rw [this, Homeomorph.apply_symm_apply, hικ]
  have htoFc : Continuous toF := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _) (hιc.comp (continuous_snd.comp
      (H.continuous.comp (Continuous.subtype_mk (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)) _))))
  have hinvFc : Continuous invF := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp (H.symm.continuous.comp
        (Continuous.prodMk (Continuous.subtype_mk (hg.comp (continuous_subtype_val.comp continuous_fst)) _)
          (hκc.comp continuous_snd))))) _) _
  exact ⟨⟨⟨toF, invF, left, right⟩, htoFc, hinvFc⟩, fun q => rfl⟩

theorem isCoveringMap_id {X : Type*} [TopologicalSpace X] : IsCoveringMap (id : X → X) := by
  intro x
  haveI : Subsingleton ↑((id : X → X) ⁻¹' {x}) := ⟨fun a b => Subtype.ext (by
    have ha : a.1 = x := a.2; have hb : b.1 = x := b.2; rw [ha, hb])⟩
  refine ⟨inferInstance, Set.univ, Set.mem_univ _, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨⟨⟨fun y => (⟨y.1, Set.mem_univ _⟩, ⟨x, rfl⟩), fun u => ⟨u.1.1, Set.mem_univ _⟩,
    fun y => rfl, fun u => Prod.ext rfl (Subsingleton.elim _ _)⟩, ?_, ?_⟩, fun y => rfl⟩
  · exact (Continuous.subtype_mk continuous_subtype_val _).prodMk continuous_const
  · exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _

def MonicOfCoeffs₂ {R : Type*} [CommRing R] {a : ℕ} (c : Fin a → R) : R[X] := X ^ a + ∑ i : Fin a, C (c i) * X ^ (i : ℕ)

theorem monicOfCoeffs_monic {R : Type*} [CommRing R] {a : ℕ} (c : Fin a → R) : (MonicOfCoeffs₂ c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem monicOfCoeffs_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a : ℕ} (c : Fin a → R) :
    (MonicOfCoeffs₂ c).map f = MonicOfCoeffs₂ (fun i => f (c i)) := by
  simp [MonicOfCoeffs₂, Polynomial.map_sum]

theorem monicOfCoeffs_natDegree {R : Type*} [CommRing R] [Nontrivial R] {a : ℕ} (c : Fin a → R) :
    (MonicOfCoeffs₂ c).natDegree = a := by
  have h1 : (∑ i : Fin a, C (c i) * X ^ (i : ℕ)).degree < (X ^ a : R[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt _
  rw [MonicOfCoeffs₂, natDegree_add_eq_left_of_degree_lt h1, natDegree_X_pow]

theorem monicOfCoeffs_eval {R : Type*} [CommRing R] {a : ℕ} (c : Fin a → R) (z : R) :
    (MonicOfCoeffs₂ c).eval z = z ^ a + ∑ i : Fin a, c i * z ^ (i : ℕ) := by
  rw [MonicOfCoeffs₂, eval_add, eval_pow, eval_X, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]

theorem root_mem_range_of_injective_roots {a : ℕ} (P : ℂ[X]) (hm : P.Monic) (hd : P.natDegree = a) (b : Fin a → ℂ)
    (hb : Function.Injective b) (hr : ∀ i, P.eval (b i) = 0) : ∀ w, P.eval w = 0 → ∃ i, w = b i := by
  intro w hw
  have hne : P ≠ 0 := hm.ne_zero
  have hsub : Finset.univ.image b ⊆ P.roots.toFinset := by
    intro v hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv
    obtain ⟨i, rfl⟩ := hv
    exact Multiset.mem_toFinset.2 ((mem_roots hne).2 (hr i))
  have hcard : P.roots.toFinset.card ≤ (Finset.univ.image b).card := by
    rw [Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin, ← hd]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ P.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hne).2 hw)
  rw [← heq] at hw'
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hw'
  obtain ⟨i, hi⟩ := hw'
  exact ⟨i, hi.symm⟩

theorem exists_injective_roots_of_separable {a : ℕ} (P : ℂ[X]) (hm : P.Monic) (hd : P.natDegree = a) (hD : P.discr ≠ 0) :
    ∃ b : Fin a → ℂ, Function.Injective b ∧ ∀ i, P.eval (b i) = 0 := by
  have hnd := A1roots_nodup_of_discr P hm hD
  have hs : P.roots.toFinset.card = a := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hd]
  refine ⟨fun i => (P.roots.toFinset.equivFin.symm (Fin.cast hs.symm i) : ℂ), ?_, ?_⟩
  · intro i j hij
    have := Subtype.ext hij
    have := P.roots.toFinset.equivFin.symm.injective this
    exact Fin.cast_injective _ this
  · intro i
    have := (P.roots.toFinset.equivFin.symm (Fin.cast hs.symm i)).2
    exact (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 this)

theorem exists_continuous_local_roots {m a : ℕ} (c : Fin a → (Fin m → ℂ) → ℂ) (O : Set (Fin m → ℂ)) (hO : IsOpen O)
    (hc : ∀ i, ContinuousOn (c i) O) (hD : ∀ σ ∈ O, (MonicOfCoeffs₂ (fun i => c i σ)).discr ≠ 0)
    (σ0 : Fin m → ℂ) (h0 : σ0 ∈ O) :
    ∃ ρ > 0, Metric.ball σ0 ρ ⊆ O ∧ ∃ r : Fin a → (Fin m → ℂ) → ℂ, (∀ i, Continuous (r i)) ∧
      ∀ σ ∈ Metric.ball σ0 ρ, (∀ i, (MonicOfCoeffs₂ (fun i => c i σ)).eval (r i σ) = 0) ∧
        Function.Injective (fun i => r i σ) ∧
        ∀ w, (MonicOfCoeffs₂ (fun i => c i σ)).eval w = 0 → ∃ i, w = r i σ := by
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.isOpen_iff.1 hO σ0 h0
  set N := Metric.ball σ0 ρ0 with hN
  obtain ⟨b0, hb0i, hb0r⟩ :=
    exists_injective_roots_of_separable _ (monicOfCoeffs_monic (fun i => c i σ0)) (monicOfCoeffs_natDegree _) (hD σ0 h0)
  have hcN : ∀ i, Continuous (fun t : N => c i t.1) := fun i =>
    (hc i).comp_continuous continuous_subtype_val (fun t => hball t.2)
  obtain ⟨hcov, -⟩ := roots_covering a (fun i (t : N) => c i t.1) hcN
    (fun t => MonicOfCoeffs₂ (fun i => c i t.1)) (fun t => rfl) (fun t => hD _ (hball t.2))
  let W := {q : N × ℂ // (MonicOfCoeffs₂ (fun i => c i q.1.1)).eval q.2 = 0}
  let π : W → N × Unit := fun w => (w.1.1, ())
  have hπ : IsCoveringMap π := hcov.homeomorph_comp (Homeomorph.prodPUnit N).symm
  have hconv : Convex ℝ N := convex_ball σ0 ρ0
  have hσ0N : σ0 ∈ N := Metric.mem_ball_self hρ0
  have lift : ∀ i, ∃ Φ : N × Unit → W, Continuous Φ ∧ (∀ y, π (Φ y) = y) ∧
      Φ (⟨σ0, hσ0N⟩, ()) = ⟨(⟨σ0, hσ0N⟩, b0 i), hb0r i⟩ := by
    intro i
    have hφ : ∀ y : {y : N × Unit // (id y).1 = ⟨σ0, hσ0N⟩},
        π ((fun _ => (⟨(⟨σ0, hσ0N⟩, b0 i), hb0r i⟩ : W)) y) = id y.1 := fun y => Prod.ext y.2.symm rfl
    obtain ⟨Φ, hΦc, hΦπ, hΦ1⟩ := lift_extends_over_convex_base N (id : N × Unit → N × Unit) π isCoveringMap_id hπ hconv
      ⟨σ0, hσ0N⟩ (fun _ => (⟨(⟨σ0, hσ0N⟩, b0 i), hb0r i⟩ : W)) continuous_const hφ
    exact ⟨Φ, hΦc, hΦπ, hΦ1 ⟨(⟨σ0, hσ0N⟩, ()), rfl⟩⟩
  choose Φ hΦc hΦπ hΦ0 using lift
  have hfst : ∀ i (σ : N), (Φ i (σ, ())).1.1 = σ := fun i σ => congrArg Prod.fst (hΦπ i (σ, ()))
  let rN : Fin a → N → ℂ := fun i σ => (Φ i (σ, ())).1.2
  have hrNc : ∀ i, Continuous (rN i) := fun i =>
    continuous_snd.comp (continuous_subtype_val.comp ((hΦc i).comp (continuous_id.prodMk continuous_const)))
  have hrNr : ∀ i (σ : N), (MonicOfCoeffs₂ (fun i => c i σ.1)).eval (rN i σ) = 0 := by
    intro i σ
    have h1 := (Φ i (σ, ())).2
    rw [hfst i σ] at h1
    exact h1
  haveI : PreconnectedSpace N := Subtype.preconnectedSpace hconv.isPreconnected
  have hrNi : ∀ σ : N, Function.Injective (fun i => rN i σ) := by
    intro σ i j hij
    have heq : Φ i (σ, ()) = Φ j (σ, ()) :=
      Subtype.ext (Prod.ext ((hfst i σ).trans (hfst j σ).symm) hij)
    have hcomp : π ∘ Φ i = π ∘ Φ j := funext fun y => (hΦπ i y).trans (hΦπ j y).symm
    have hall := hπ.eq_of_comp_eq (hΦc i) (hΦc j) hcomp (σ, ()) heq
    have h2 := congrFun hall (⟨σ0, hσ0N⟩, ())
    rw [hΦ0 i, hΦ0 j] at h2
    have h3 : b0 i = b0 j := congrArg (fun w : W => w.1.2) h2
    exact hb0i h3
  have hsub : Metric.closedBall σ0 (ρ0 / 2) ⊆ N := Metric.closedBall_subset_ball (half_lt_self hρ0)
  let f : Fin a → C(Metric.closedBall σ0 (ρ0 / 2), ℂ) := fun i =>
    ⟨fun σ => rN i ⟨σ.1, hsub σ.2⟩, (hrNc i).comp (Continuous.subtype_mk continuous_subtype_val _)⟩
  choose g hg using fun i => ContinuousMap.exists_restrict_eq Metric.isClosed_closedBall (f i)
  have hgv : ∀ i σ (hσ : σ ∈ Metric.ball σ0 (ρ0 / 2)), g i σ = rN i ⟨σ, hsub (Metric.ball_subset_closedBall hσ)⟩ :=
    fun i σ hσ => congrArg (fun F : C(Metric.closedBall σ0 (ρ0 / 2), ℂ) => F ⟨σ, Metric.ball_subset_closedBall hσ⟩) (hg i)
  refine ⟨ρ0 / 2, half_pos hρ0, (Metric.ball_subset_ball (half_le_self hρ0.le)).trans hball,
    fun i => g i, fun i => (g i).continuous, fun σ hσ => ?_⟩
  have hr : ∀ i, (MonicOfCoeffs₂ (fun i => c i σ)).eval (g i σ) = 0 := fun i => by
    rw [hgv i σ hσ]; exact hrNr i ⟨σ, _⟩
  have hi : Function.Injective (fun i => g i σ) := fun i j hij => by
    simp only at hij; rw [hgv i σ hσ, hgv j σ hσ] at hij; exact hrNi _ hij
  exact ⟨hr, hi, root_mem_range_of_injective_roots _ (monicOfCoeffs_monic _) (monicOfCoeffs_natDegree _) _ hi hr⟩
