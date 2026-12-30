import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.OrbitSums
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Restriction
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Function R.Setting

variable {p d : ℕ} [Fact p.Prime] {D : Setting p} {X : R.SliceRing p d} (T : Tower D X.Λ)

theorem uncountable_of_padic {K : Type} [Field K] [CharZero K] (f : ℤ_[p] →+* K) : Uncountable K := by
  have inj : Injective f := (injective_iff_map_eq_zero f).2 fun a e => by_contra fun n => by
    rw [PadicInt.unitCoeff_spec n, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ (NeZero.ne _)) e
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  exact (IsFractionRing.lift (K := ℚ_[p]) inj).injective.uncountable

theorem exists_algClosure (A : Type) [CommRing A] [IsDomain A] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra A K), IsAlgClosed K ∧ FaithfulSMul A K ∧ Algebra.IsAlgebraic A K :=
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, inferInstance, .trans A (FractionRing A) _, .trans A (FractionRing A) _⟩

instance Lev.charZero (S : Lev D) : CharZero (S.edge.𝔸 X.Λ) :=
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective X.Λ (Iwasawa X.Λ (D.T S.S)))
  charZero_of_injective_algebraMap S.edge.algebraMap_injective

open Classical in
def below {D : R.Setting p} (𝓒 : Finset (D.Layer × Finset D.Probe)) := insert ⊤ (𝓒.image Prod.fst) ×ˢ (𝓒.biUnion Prod.snd).powerset

theorem Forms.solved {D : R.Setting p} {A 𝔸 : Type} [CommRing 𝔸] [IsDomain 𝔸] [IsIntegrallyClosed 𝔸] [CharZero 𝔸] (F : Forms D 𝔸)
    (z : ℤ_[p] →+* 𝔸) (ι : A → 𝔸) (N N' : D.Layer → ℕ) (𝓒 : Finset (D.Layer × Finset D.Probe))
    (hl : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] [Uncountable K] (j : 𝔸 →+* K), Injective j → (F.map j).Liftable N (below 𝓒))
    (an : ∀ x ∈ 𝓒, x.1.Safe ∧ x.1.Splits x.2 ∧ N' x.1 ≤ x.2.card → (∀ M, M = x.1 ∨ M = ⊤ → ∀ t, F.lay M x.2 t ≠ 0) → F.Analytic (Set.range ι) x.1 x.2) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : 𝔸 →+* K), Injective j ∧ ∃ (lam : ℤ_[p]ˣ) (w : Lifts D K), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧
      ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q → Solves L Q (F.map j) lam w ∧
        (N L + N ⊤ + N' L ≤ Q.card → Rational (Set.range (j ∘ ι)) (Set.range j) (w L Q)) := by
  classical
  have firm {K : Type} [Field K] {F : Forms D K} (h : F.Liftable N (below 𝓒)) : ∃ (lam : ℤ_[p]ˣ) (w : _), ¬ (p : ℤ_[p]) ∣ lam + 1 ∧
      ∀ L Q, (L, Q) ∈ 𝓒 → L.Safe → L.Splits Q → Solves L Q F lam w ∧ (N L + N ⊤ + N' L ≤ Q.card → IsRigidSolution L Q lam F w) := by
    obtain ⟨lam, w, n, h⟩ := h
    refine ⟨lam, w, n, fun L Q m s k => ?_⟩
    have q {Q'} (x : Q' ⊆ Q) := Finset.mem_powerset.2 (x.trans (Finset.subset_biUnion_of_mem Prod.snd m))
    have a (Q') (x : Q' ⊆ Q) := h L Q' (Finset.mk_mem_product (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(L, Q), m, rfl⟩)) (q x)) s (k.subset x)
    have b (Q') (x : Q' ⊆ Q) := h ⊤ Q' (Finset.mk_mem_product (Finset.mem_insert_self _ _) (q x)) Layer.safe_top ((k.mono le_top).subset x)
    refine ⟨(a Q subset_rfl).1, fun n => ?_⟩
    have ra := (a Q subset_rfl).2 (by omega)
    have rb := (b Q subset_rfl).2 (by omega)
    exact ⟨⟨(a Q subset_rfl).1, ra.1, fun _ x => (a _ x).1.pluck⟩, ⟨(b Q subset_rfl).1, rb.1, fun _ x => (b _ x).1.pluck⟩, ra, rb⟩
  have ex (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (j : 𝔸 →+* K) (hj : Injective j) :=
    haveI := uncountable_of_padic (j.comp z); firm (hl K j hj)
  obtain ⟨K, _, _, _, _, _⟩ := exists_algClosure 𝔸
  have inj := FaithfulSMul.algebraMap_injective 𝔸 K
  have := charZero_of_injective_algebraMap inj
  obtain ⟨lam, w, n, h⟩ := ex K _ inj
  refine ⟨K, inferInstance, inferInstance, algebraMap 𝔸 K, inj, lam, w, n, fun L Q m s k => ⟨(h L Q m s k).1, fun n => ?_⟩⟩
  have f := (h L Q m s k).2 n
  rw [Set.range_comp]
  refine f.rational (an (L, Q) m ⟨s, k, (Nat.le_add_left _ _).trans n⟩ fun M hM t z => ?_) fun K _ _ _ j hj => ?_
  · have g : Good M Q (F.map (algebraMap _ K)) lam w := by rcases hM with rfl | rfl; exacts [f.good, f.top]
    obtain ⟨J, n⟩ := g.exists_ne t
    dsimp only at z
    simp [g.form, z] at n
  · obtain ⟨lam, w, -, h⟩ := ex K j hj
    exact ⟨lam, w, (h L Q m s k).2 n⟩

theorem Tower.solved (hl : T.Liftable) (ha : T.Analytic) : ∃ N, ∀ {K : Type} [Field K] [IsAlgClosed K] {j : _ →+* K}, Injective j →
    T.Solved ⊥ j N Set.univ := by
  classical
  obtain ⟨N, hl⟩ := hl
  choose! N' ha using ha
  refine ⟨fun L => N L + N ⊤ + N' L, T.restrict fun 𝓒 => ?_⟩
  have an := 𝓒.eventually_all.2 fun x _ => eventually_imp_distrib_left.2 fun h : x.1.Safe ∧ x.1.Splits x.2 ∧ N' x.1 ≤ x.2.card => ha _ h.1 _ h.2.1 h.2.2
  filter_upwards [hl (below 𝓒), an] with S hl an
  exact (T.F S).solved ((algebraMap X.Λ _).comp (algebraMap ℤ_[p] X.Λ)) (algebraMap (Iwasawa X.Λ (D.T S.S)) _) N N' 𝓒 hl an

end ArtinSoluble.L.LagrangianBundles
