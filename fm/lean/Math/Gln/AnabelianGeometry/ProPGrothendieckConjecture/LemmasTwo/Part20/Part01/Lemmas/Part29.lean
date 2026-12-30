import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function LinearMap ProPGrothendieck.AbsoluteGenusZero.N
section
open IntermediateField Polynomial
theorem exists_lift_constant_automorphism_near_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed F] {C : IntermediateField K F} (h : Cv C ∅) (J : Finset F) : ∃ Z : Finset K, ∀ σ : RingAut K, (∀ c ∈ Z, σ c = c) → ∃ a : ConstantPreservingAutomorphisms K F, a.1.2 = σ ∧ ∀ z ∈ J, a.1.1 z = z := by
  classical
  have := h.2.2.2.1
  obtain ⟨I, x, hx⟩ := exists_isTranscendenceBasis' K F
  obtain ⟨_, ⟨i⟩⟩ := Cardinal.eq_one_iff_unique.1 (hx.cardinalMk_eq_trdeg.trans ((trdeg_eq_of_isAlgebraic_intermediate C).symm.trans h.2.1))
  have tr := hx.1.transcendental i
  have al := hx.isAlgebraic_field
  rw [show Set.range x = {x i} from Set.eq_singleton_iff_unique_mem.2 ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact congrArg x (Subsingleton.elim _ _)⟩] at al
  generalize x i = u at tr al
  have : IsAlgClosure K⟮u⟯ F := ⟨inferInstance, al⟩
  have : CharZero K⟮u⟯ := charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨J', o⟩ := exists_finset_algEquiv_inverting (C := K⟮u⟯) J
  choose P Q f using fun z : K⟮u⟯ => (mem_adjoin_simple_iff _ _).1 z.2
  refine ⟨J'.biUnion fun z => (P z).coeffs ∪ (Q z).coeffs, fun σ s => ?_⟩
  let e := (RatFunc.algEquivOfTranscendental u tr).toRingEquiv
  let A : RingAut F := IsAlgClosure.equivOfEquiv F F (e.symm.trans ((IsFractionRing.ringEquivOfRingEquiv (mapEquiv σ)).trans e))
  have q : ∀ P : K[X], algebraMap _ F (e (algebraMap _ _ P)) = aeval u P := fun P => by
    rw [show e _ = _ from RatFunc.algEquivOfTranscendental_algebraMap u tr P, ← aeval_algebraMap_apply]; rfl
  have a : ∀ P : K[X], A (aeval u P) = aeval u (P.map σ.toRingHom) := fun P => by
    rw [← q, ← q, IsAlgClosure.equivOfEquiv_algebraMap, RingEquiv.trans_apply, e.symm_apply_apply, RingEquiv.trans_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl
  have b (P : K[X]) (m : ∀ c ∈ P.coeffs, σ c = c) : P.map σ.toRingHom = P := Polynomial.ext fun n => (coeff_map _ n).trans ((em (P.coeff n = 0)).elim (fun o => by simp [o]) fun o => m _ (coeff_mem_coeffs o))
  obtain ⟨v, w⟩ := o A fun z m => show A z.1 = z.1 by
    rw [f, map_div₀, a, a, b _ fun c n => s c (Finset.mem_biUnion.2 ⟨z, m, Finset.mem_union_left _ n⟩), b _ fun c n => s c (Finset.mem_biUnion.2 ⟨z, m, Finset.mem_union_right _ n⟩)]
  exact ⟨⟨(A.trans v.toRingEquiv, σ), fun c => (congrArg v (by simpa using a (.C c))).trans (v.commutes (algebraMap K _ (σ c)))⟩, rfl, w⟩
end
variable {p : ℕ} [Fact p.Prime] {G E U W : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W] [Module ℚ_[p] W] {r : ℕ} (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (ι : W →ₗ[ℚ_[p]] Fin r → U)
def IsLatticePreservingMatrix (u : End ℚ_[p] W) (t : End ℚ_[p] E) : Prop := ∃ B : Fin r → Fin r → End ℚ_[p] U, (∀ i k, ∀ j ∈ L, t ∘ₗ j ∘ₗ B i k ∈ L) ∧ (∀ v i, ι (u v) i = ∑ k, B i k (ι v k)) ∧ ∀ y k, (fun i => B i k y) ∈ range ι
variable {L ι}
theorem mem_span_comp_iff_exists_sum (ι : Fin r → W →ₗ[ℚ_[p]] U) {x} : x ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ i, x = j ∘ₗ ι i} ↔ ∃ j : Fin r → L, x = ∑ i, (j i).1 ∘ₗ ι i := ⟨fun o => Submodule.span_induction
    (by rintro _ ⟨j, a, i, rfl⟩; exact ⟨Pi.single i ⟨j, a⟩, ((Finset.sum_eq_single i (fun y _ u => by simp [u]) (by simp)).trans (by simp)).symm⟩) ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by simp [add_comp, Finset.sum_add_distrib]⟩) (by rintro c _ _ ⟨a, rfl⟩; exact ⟨fun i => ⟨_, L.smul_mem c (a i).2⟩, Finset.smul_sum⟩) o,
  fun ⟨j, e⟩ => e ▸ sum_mem fun i _ => Submodule.subset_span ⟨_, (j i).2, i, rfl⟩⟩
theorem exists_embedding_relations_mod_range [FiniteDimensional ℚ_[p] W] (s5 : S5) (C : Cy p G E) {g : G → End ℚ_[p] W} (id : IndependenceExtendsToPadics L) (ii : Injective ι) (h : IsLatticePreservingMatrix L ι 1 1) (gb : ∀ σ ∈ C.H, Bijective (g σ)) (eq : ∀ j ∈ L, ∀ i, j ∘ₗ proj i ∘ₗ ι ∈ C.EquivariantMaps₂ g) {n : ℕ} (fr : finrank ℚ_[p] W = 2 * n) :
    (∀ j : Fin (4 * n + 1) → Fin r → L, ¬ LinearIndependent ℤ fun q => ∑ i, (j q i).1 ∘ₗ proj i ∘ₗ ι) ∧ ∀ z, ∃ w, ∀ j ∈ L, ∀ i, ∃ y : Fin r → L, (∀ v, ∑ k, (y k).1 (ι v k) = 0) ∧ j ((z - ι w) i) = ∑ k, (y k).1 ((z - ι w) k) := by
  obtain ⟨B, b1, b2, b3⟩ := h
  obtain ⟨f, hf⟩ := ι.exists_leftInverse_of_injective (ker_eq_bot.2 ii)
  have e (k y) : ι (f fun i => B i k y) = fun i => B i k y := (b3 y k).elim fun v o => o ▸ congrArg ι (LinearMap.congr_fun hf v)
  have e' (z : Fin r → U) (i) : ι (∑ k, f fun i => B i k (z k)) i = ∑ k, B i k (z k) := by simp [e]
  have := isFractionRing_int_rationals (p := p)
  refine ⟨fun j o => ?_, fun z => ⟨∑ k, f fun i => B i k (z k), fun j o i => ⟨Pi.single i ⟨j, o⟩ - fun k => ⟨_, b1 i k j o⟩, fun v => ?_, ?_⟩⟩⟩
  · have I := s5 p r E U W L (fun i => proj i ∘ₗ ι) (fun k => f ∘ₗ pi fun i => B i k) id (eq_top_iff.2 fun w _ => by
        rw [show w = ∑ k, f fun i => B i k (ι w k) from ii (funext fun i => (b2 w i).trans (e' _ i).symm)]
        exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨ι w k, rfl⟩) fun j a i k => by
      rw [show (proj i ∘ₗ ι) ∘ₗ f ∘ₗ pi (fun i => B i k) = B i k from LinearMap.ext fun y => congrFun (e k y) i]
      exact b1 i k j a
    have := C.rb W g _ _ (fun σ u => ⟨gb σ u, fun q => LinearMap.ext fun v => ?_⟩) (I _ _ (fun q => (mem_span_comp_iff_exists_sum _).2 ⟨j q, rfl⟩) ((LinearIndependent.iff_fractionRing ℤ (RationalSubfieldOfPadics p)).1 o))
    · omega
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (eq _ (j q i).2 i σ u) v
  all_goals
    have s (z : Fin r → U) : ∑ k, ((Pi.single i ⟨j, o⟩ - fun k => ⟨_, b1 i k j o⟩ : Fin r → L) k).1 (z k) = j (z i - ∑ k, B i k (z k)) := by
      simp only [Pi.sub_apply, Submodule.coe_sub, LinearMap.sub_apply, Finset.sum_sub_distrib, map_sub, map_sum]
      exact congrArg (· - _) ((Finset.sum_eq_single i (fun y _ u => by simp [u]) (by simp)).trans (by simp))
    rw [s]
  · rw [← b2, End.one_apply, sub_self, map_zero]
  simp only [Pi.sub_apply, map_sub (B i _), Finset.sum_sub_distrib]
  rw [← b2, End.one_apply, e', sub_self, sub_zero]
theorem exists_sum_comp_proj_eq_sum {d s : End ℚ_[p] W} {t : End ℚ_[p] E} (hd : IsLatticePreservingMatrix L ι d 1) (hs : IsLatticePreservingMatrix L ι s t) {N : ℕ} (c : Fin N → RationalSubfieldOfPadics p) (k l : Fin N → ℕ) {j} (o : j ∈ L) (i) :
    ∃ y : Fin r → L, ∑ x, c x • (t ^ k x) ∘ₗ (j ∘ₗ proj i ∘ₗ ι) ∘ₗ (s ^ k x * d ^ l x) = ∑ i, (y i).1 ∘ₗ proj i ∘ₗ ι := by
  have a {u t} (h : IsLatticePreservingMatrix L ι u t) (n : ℕ) : ∀ y ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ i, x = j ∘ₗ proj i ∘ₗ ι}, (t ^ n) ∘ₗ y ∘ₗ u ^ n ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ i, x = j ∘ₗ proj i ∘ₗ ι} := n.rec (fun _ => _root_.id) fun n q y m => by
    rw [pow_succ', pow_succ]
    refine (Submodule.span_le (p := .comap ((llcomp ℚ_[p] _ _ _ t ∘ₗ lcomp ℚ_[p] E u).restrictScalars _) (Submodule.span _ _))).2 ?_ (q y m)
    rintro _ ⟨j, o, i, rfl⟩
    exact h.elim fun B b => (mem_span_comp_iff_exists_sum (fun i => proj i ∘ₗ ι) (x := t ∘ₗ (j ∘ₗ (proj i : (Fin r → U) →ₗ[ℚ_[p]] U) ∘ₗ ι) ∘ₗ u)).2 ⟨fun k => ⟨_, b.1 i k j o⟩, LinearMap.ext fun v => by simp [b.2.1]⟩
  exact (mem_span_comp_iff_exists_sum fun i => proj i ∘ₗ ι).1 (sum_mem fun x _ => Submodule.smul_mem _ _ (by have := a hd (l x) _ (a hs (k x) _ (Submodule.subset_span ⟨j, o, i, rfl⟩)); rwa [one_pow] at this))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
