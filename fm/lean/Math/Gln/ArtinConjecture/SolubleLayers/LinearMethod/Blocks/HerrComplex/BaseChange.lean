import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.ResolutionMatrices
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.WeilComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.DenseImage
open scoped Matrix
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}
  [FiniteDimensional ℚ_[p] K] (h : Fund Φ I J) {a b c : ℕ} {f : R →+* S} {ρ' : ContinuousWeilRep K S n} (u : Fin b → D J ρ × D I ρ)
  {T : Type} [NormedCommRing T] [Algebra (Unr p) T] [Coef p T] {g : S →+* T} {f' : R →+* T} {ρ'' : ContinuousWeilRep K T n}

variable (γ) in
def Rep₀ (o : Over f ρ ρ') (x : Fin b → S) (z : Coh ρ') : Prop := (∀ r, ‖f r‖ ≤ ‖r‖) ∧
  ∃ (F : Ann p R J →+* Ann p S J) (F' : Ann p R I →+* Ann p S I) (m : IsMap o.hom F) (m' : IsMap o.hom F'),
    (∑ i, x i • semilinearProdMap (m.onD o) (m'.onD o) (u i), z) ∈ rel ρ' γ h

variable (γ) in
def Rep (o : Over f ρ ρ') (x : Fin b → S) (z : Coh ρ') : Prop := ∃ (T : Type) (_ : NormedCommRing T) (_ : Algebra (Unr p) T) (_ : Coef p T)
  (e : S →+* T) (e' : T →+* S) (τ : ContinuousWeilRep K T n) (k : Over e ρ' τ), Over e' τ ρ' ∧ (∀ s, e' (e s) = s) ∧ Rep₀ γ h u (k.comp o) (e ∘ x) (k.map z)

variable {h u} {o : Over f ρ ρ'} {o' : Over f' ρ ρ''}

theorem invariantsMap_comp (k : Over g ρ' ρ'') (e : ∀ r, g (f r) = f' r) {F : Ann p R J →+* Ann p S J} {G : Ann p S J →+* Ann p T J} {H : Ann p R J →+* Ann p T J}
    (m : IsMap o.hom F) (l : IsMap k.hom G) (m' : IsMap o'.hom H) (x) : l.onD k (m.onD o x) = m'.onD o' x := by
  obtain rfl : g.comp f = f' := RingHom.ext e
  ext i
  simp only [IsMap.coe_invariantsMap, IsMap.vec_apply]
  exact congrFun (dense_res.equalizer (l.1.comp m.1) m'.1 (funext fun y => by simp [m.res, l.res, m'.res, Per.map_map])) (x.1 i)

theorem Rep₀.map (G : Gen γ) (k : Over g ρ' ρ'') (e : ∀ r, g (f r) = f' r) {x y z z'} (xy : ∀ i, g (x i) = y i)
    (r : Rep₀ γ h u o x z) (r' : Rep₀ γ h u o' y z') : k.map z = z' := by
  obtain ⟨b, _, _, m1, m2, r⟩ := r
  obtain ⟨b', _, _, m1', m2', r'⟩ := r'
  obtain ⟨M, -, bd⟩ : ∃ M > 0, ∀ s, ‖g s‖ ≤ M * ‖s‖ := by
    have := isTate p R
    let _ := Module.compHom S f
    have : IsBoundedSMul R S := .of_norm_smul_le fun a x => norm_mul_le_of_le (b a) le_rfl
    exact boundS b' ⟨⟨⟨g, g.map_add⟩, fun r s => (g.map_mul (f r) s).trans (by rw [e]; rfl)⟩, k.hom.1⟩
  obtain ⟨_, l1⟩ := exists_isMap J k.hom bd
  obtain ⟨_, l2⟩ := exists_isMap I k.hom bd
  have q := sub_mem (rel_map h k l1 l2 r) r'
  rw [Prod.mk_sub_mk] at q
  refine sub_eq_zero.1 ((rel_zero h G q).2 ⟨0, ?_⟩)
  rw [map_zero, eq_comm, sub_eq_zero, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ, xy]
  exact congrArg _ (Prod.ext (invariantsMap_comp k e m1 l1 m1' _) (invariantsMap_comp k e m2 l2 m2' _))

theorem Rep.map (G : Gen γ) (k : Over g ρ' ρ'') (e : ∀ r, g (f r) = f' r) {x y z z'} (xy : ∀ i, g (x i) = y i)
    (r : Rep γ h u o x z) (r' : Rep γ h u o' y z') : k.map z = z' := by
  obtain ⟨A, _, _, _, _, _, _, a, a', ea, r⟩ := r
  obtain ⟨B, _, _, _, _, _, _, b, b', eb, r'⟩ := r'
  have := congrArg b'.map (r.map G ((b.comp k).comp a') (by simp [ea, e]) (by simp [ea, xy]) r')
  rwa [Over.map_map _ a (b.comp k) (by simp [ea]), b'.map_map (b.comp k) k (by simp [eb]), b'.map_map b (.refl _) eb, Over.map_id] at this

variable (G : Gen γ) (P : Res (sq ρ γ h).d₀ (sq ρ γ h).d₁ a b c) (o)
include G

theorem fib₀ (bd : ∀ r, ‖f r‖ ≤ ‖r‖) :
    IsSubquotientIsoWithin S (P.m₁.map f *ᵥ · = 0) (∃ y, P.m₀.map f *ᵥ y = ·) (fun _ => True) (Rep₀ γ h P.gen o) ∧
    IsSubquotientIsoWithin S (fun x => P.m₀.map f *ᵥ x = 0 ∧ P.e.map f *ᵥ x = x) (· = 0) (cob ρ' · = 0) (fun _ _ => True) ∧
    (DenseRange (sq ρ' γ h).d₁ → Function.Surjective (P.m₁.map f).mulVec) ∧
    ∀ (r : S) (X : Matrix (Fin b) (Fin c) S), P.m₁.map f * X = r • 1 → ∀ y, ∃ x, (sq ρ' γ h).d₁ x = r • y := by
  have := hS.ultra; have := hS.complete
  obtain ⟨F, m⟩ := exists_isMap J o.hom (M := 1) (by simpa)
  obtain ⟨F', m'⟩ := exists_isMap I o.hom (M := 1) (by simpa)
  obtain ⟨P', e0, e1, e2, e3⟩ := P.baseChange' (f' := (sq ρ' γ h).d₀) o.hom.1 (m.isBaseChange_invariantsMap o bd) ((m.isBaseChange_invariantsMap o bd).prod (m'.isBaseChange_invariantsMap o bd)) (m'.isBaseChange_invariantsMap o bd)
    (fun x => Prod.ext (m.del o x) (m.φ m' o h h x)) (m.d₁ m' o h h)
  rw [e0, e1, e2]
  exact ⟨P'.corr_cohomology_one (Sq.d_d _) (rel ρ' γ h) (rel_dom h G) (rel_surj γ h) (rel_zero h G) fun x z r => ⟨bd, F, F', m, m', by simpa only [e3] using r⟩,
    P'.corr_cohomology_zero ((Per.res J).toLinearMap.compLeft n) (D J ρ').subtype (periodRestrict_injective J) Subtype.val_injective (h0_dom h G) (h0_surj γ h), P'.surjective, fun _ _ => P'.kills⟩

theorem fib : IsSubquotientIsoWithin S (P.m₁.map f *ᵥ · = 0) (∃ y, P.m₀.map f *ᵥ y = ·) (fun _ => True) (Rep γ h P.gen o) ∧
    IsSubquotientIsoWithin S (fun x => P.m₀.map f *ᵥ x = 0 ∧ P.e.map f *ᵥ x = x) (· = 0) (cob ρ' · = 0) (fun _ _ => True) ∧
    ((∃ w : weil K, deg w.1 < 0 ∧ ∀ i j, ‖ρ' w i j‖ < 1) ∨ (∃ s, Acyclic (.pure s) ρ') → Function.Surjective (P.m₁.map f).mulVec) := by
  obtain ⟨A, _, _, _, e, he, he', bd⟩ := o.hom.exists_renorm
  obtain ⟨e, e', he, he', bd, l, r⟩ : ∃ (e : S →+* A) (e' : A →+* S), IsHom p e ∧ IsHom p e' ∧ (∀ x, ‖e (f x)‖ ≤ ‖x‖) ∧ (∀ x, e' (e x) = x) ∧ ∀ x, e (e' x) = x :=
    ⟨_, _, he, he', bd, e.left_inv, e.right_inv⟩
  obtain ⟨τ, k⟩ : ∃ τ, Over e ρ' τ := ⟨⟨e.mapMatrix.toMonoidHom.comp ρ'.1, ρ'.continuous.matrix_map he.1⟩, he, fun _ _ _ => rfl⟩
  have k' : Over e' τ ρ' := ⟨he', by simp [← k.eq, l]⟩
  obtain ⟨c1, c0, top, -⟩ := fib₀ (k.comp o) G P bd
  let V (m : ℕ) : (Fin m → S) →ₛₗ[e] Fin m → A := ⟨⟨(e ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have bV (m : ℕ) : Function.Bijective (V m) := (Function.bijective_iff_has_inverse.2 ⟨e', l, r⟩).comp_left
  have mV {m m' : ℕ} (M : Matrix (Fin m') (Fin m) R) (x) : M.map (e.comp f) *ᵥ V m x = V m' (M.map f *ᵥ x) := funext fun i => (e.map_mulVec (M.map f) x i).symm
  have bP : Function.Bijective (Per.map he) := Function.bijective_iff_has_inverse.2 ⟨Per.map he',
    fun x => by simp [Per.map_map, show e'.comp e = .id _ from RingHom.ext l], fun x => by simp [Per.map_map, show e.comp e' = .id _ from RingHom.ext r]⟩
  have bF : Function.Bijective k.mor.F := bP.comp_left
  have z (m : ℕ) (x) := map_eq_zero_iff (V m) (bV m).1 (x := x)
  refine ⟨c1.comap (V b) k.map (bV b) (Function.bijective_iff_has_inverse.2 ⟨k'.map, fun x => by rw [k'.map_map k (.refl _) l, Over.map_id],
      fun x => by rw [k.map_map k' (.refl _) r, Over.map_id]⟩) (fun x => by rw [mV, z]) (fun x => by simp only [(bV a).2.exists, mV, (bV b).1.eq_iff])
      (fun _ => Iff.rfl) fun x z q => ⟨A, _, _, ‹_›, e, e', τ, k, k', l, q⟩,
    c0.comap (V a) k.mor.F.1 (bV a) bF (fun x => by simp only [mV, z, (bV a).1.eq_iff]) (z a) (fun x => ?_) fun _ _ => id, fun H y => ?_⟩
  · rw [funext_iff, funext_iff]
    refine forall_congr' fun w => ?_
    simp only [cob_apply, Pi.zero_apply, sub_eq_zero, ContinuousLinearMap.coe_coe, ← k.mor.comm]
    exact bF.1.eq_iff
  suffices DenseRange (sq τ γ h).d₁ by simpa only [(bV b).2.exists, mV, (bV c).1.eq_iff] using top this (V c y)
  obtain ⟨w, d, H⟩ | ⟨s, H⟩ := H
  · have := hS.ultra
    refine dense_of_slope G h d.le fun i j => ((he.1.tendsto' 0 0 e.map_zero).comp (tendsto_matrix_pow H i j)).congr fun m => ?_
    rw [← k.eq, map_pow]; rfl
  · exact dense_of_acyclic G h H k bP.2

end ArtinSoluble.L.Blk.HerrComplex
