import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part02

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurveTowers.L ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
theorem l7_t4 (t4 : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.T4) {p : ℕ} [Fact p.Prime] (p2 : p ≠ 2) {E M : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] {Y : Cy p (Au p) E} {n m b : ℕ} {V U : Fin (n + 1) → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module ℚ_[p] (V a)]
    [∀ a, FiniteDimensional ℚ_[p] (V a)] [∀ a, AddCommGroup (U a)] [∀ a, Module ℚ_[p] (U a)] {L : ∀ a, Submodule (RationalSubfieldOfPadics p) (U a →ₗ[ℚ_[p]] E)} {ι : ∀ a, V a →ₗ[ℚ_[p]] U a} {ρ : ∀ a, Au p → End ℚ_[p] (V a)} {D Z : ∀ a, End ℚ_[p] (V a)} {A : ∀ a, M →ₗ[ℚ_[p]] V a}
    {u : Au p → End ℚ_[p] M} {d s ϖ : End ℚ_[p] M} {t : (End ℚ_[p] E)ˣ} {S : Fin (n + 1) → Set ℕ} (ai : ∀ v, (∀ a, A a v = 0) → v = 0) (sb : ∀ a ≠ 0, ∀ x ∈ S 0, ∀ y ∈ S a, ¬ b * x ≡ b * y [MOD p ^ (m + 1)])
    (h : ∀ a, ∀ σ ∈ Y.H, Bijective (ρ a σ) ∧ A a ∘ₗ u σ = ρ a σ ∘ₗ A a) (e : ∀ a v, A a (d v) = D a (A a v) ∧ A a (s v) = Z a (A a v) ∧ A a (ϖ v) = if a = 0 then A a v else 0) (pq : ∀ a, Pq Y (L a) (ι a) (ρ a) (D a) (Z a) t m (S a)) :
    Y.AttainsHomBound u ∧ (∃ (N : ℕ) (c : Fin N → RationalSubfieldOfPadics p) (k l : Fin N → ℕ), ∀ j ∈ Y.EquivariantMaps₂ u, j ∘ₗ ϖ = ∑ i, c i • (t⁻¹ ^ (b * k i)).1 ∘ₗ j ∘ₗ (s ^ (b * k i) * d ^ l i)) ∧ ∀ f, (∀ σ ∈ Y.H, Commute f (u σ)) → Commute f d → Commute f (s ^ b) → Commute f ϖ := by
  obtain ⟨-, fu, sp, N, c, x, y, w⟩ := t4 p _ _ M Y n m b V ρ D Z A u d s ϖ t S p2 ai sb fun a => ⟨h a, LinearMap.ext fun v => (e a v).1, LinearMap.ext fun v => (e a v).2.1, LinearMap.ext fun v => (e a v).2.2.trans (by split_ifs <;> rfl),
    (pq a).1, (pq a).2.imp fun _ o => o.imp fun _ => And.right⟩
  refine ⟨fu, ⟨N, c, x, y, w⟩, fun f f1 f2 f3 => LinearMap.ext fun v => sub_eq_zero.1 (sp _ fun j o => (map_sub j _ _).trans (sub_eq_zero.2 ((LinearMap.congr_fun (w (j ∘ₗ f) fun σ q => ?_) v).trans (.trans ?_ (LinearMap.congr_fun (w j o) (f v)).symm))))⟩
  · exact (congrArg (j ∘ₗ ·) (f1 σ q).eq).trans (congrArg (· ∘ₗ f) (o σ q))
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg (fun v => c l • (t⁻¹ ^ (b * x l)).1 (j v)) (LinearMap.congr_fun (Commute.mul_right (pow_mul s b _ ▸ f3.pow_right _) (f2.pow_right _)).eq v)
set_option maxHeartbeats 1600000 in
theorem l7_of (t4 : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.T4) : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.L7 := by
  intro p _ Γ M _ _ _ _ π g n m b F _ _ _ C δ ς R d s σ S ϖ p2 _ pd ps h ri _ sb nr f f1 f2 f3
  obtain ⟨κ, _, β, i, bj, i1, i2⟩ := (constantsAndNormalCovering_holds p (F 0) _ (h 0).1.1).1
  have := β.ok.1.2.1
  obtain ⟨a, ε, ss⟩ := Pf.hE4 p κ Fact.out p2 ((Pf.hM0 p (Qb p) (F 0)).2 κ β).1
  choose T Θ τ k₁ Mo z ρ D Z ti nv ac gh dk nt hρ hD io H using fun x => sectionNine_lemma1 bj i1 i2 t4 p2 ss (h x).1 ((h x).2.1.trans ps)
  by_cases sI : PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (i σ)
  swap
  · exact LinearMap.ext fun v => by rw [ri v fun x => ((io x).resolve_right sI).le ((h x).2.2.1 ⟨v, rfl⟩), map_zero, map_zero]
  have this (x) : ∃ A : M →ₗ[ℚ_[p]] (ms (T x) (z x) - 1).range, ∀ v, Θ x (A v) = R x v := ⟨(Submodule.equivMapOfInjective _ (ti x) _).symm.toLinearMap ∘ₗ (R x).codRestrict _ fun v => (nv x).ge ((h x).2.2.1 ⟨v, rfl⟩),
    fun v => congrArg Subtype.val ((Submodule.equivMapOfInjective _ (ti x) _).apply_symm_apply _)⟩
  choose A hA using this
  obtain ⟨J, hJ⟩ := nr _ f1
  choose k₂ h2 using fun x => (q1_holds p _ κ _ β a ε _ _ (T x) p2 ss (ac x)).2 _ (gh x)
  obtain ⟨k₃, h3⟩ := ev_all Finset.univ fun x => eventually_exists_lift_action bj i1 (h x).1.1 (ac x) (J x)
  obtain ⟨k₄, -, h4⟩ := exists_common_extension_field k₃ k₁
  obtain ⟨k₅, -, h5⟩ := exists_common_extension_field k₃ k₂
  obtain ⟨k₆, -, h6⟩ := exists_common_extension_field k₃ ![k₃, k₄, k₅]
  obtain ⟨k, nl, le, ⟨Λ⟩⟩ := (q1_holds p _ κ _ β a ε _ _ (T 0) p2 ss (ac 0)).1 (fl ⊥) k₆
  obtain ⟨Y, is⟩ := q2_holds p _ κ _ β a ε _ _ (T 0) p2 ss (ac 0) _ k Λ nl
  obtain ⟨t, et⟩ := exists_unit_eq_boundedHomSpace_action Y ((is.2.2 _).2.1.2 sI)
  have k1 (x) : (k₁ x).1 ≤ k.1 := ((h4 x).trans (h6 1)).trans le
  have : ∀ σ ∈ Y.H, ∃ u : End ℚ_[p] M, Commute f u ∧ ∀ x, Bijective (ρ x σ) ∧ A x ∘ₗ u = ρ x σ ∘ₗ A x := fun σ o => by
    replace o := (is.2.2 σ).1.1 o
    obtain ⟨σ, rfl⟩ := (i2 σ).1 o.1
    choose γ g1 g2 g3 using fun x => h3 _ ⟨o.1, fun c n => o.2 c (le (h6 0 n))⟩ x (Finset.mem_univ _) σ rfl
    obtain ⟨e, e1, -, e2⟩ := hJ σ γ fun x => ⟨g1 x, g2 x⟩
    refine ⟨cq σ.toRingEquiv • g e, Commute.smul_right e1 _, fun x => ?_⟩
    have q := hρ x _ ⟨o.1, fun c n => o.2 c (k1 x n)⟩
    have : Injective (ρ x (i σ)) := (injective_iff_map_eq_zero _).2 fun v w => Subtype.ext (eq_zero_of_matrix_push_eq_zero (T x) _ _ ((q v).symm.trans (congrArg _ w)))
    exact ⟨⟨this, LinearMap.injective_iff_surjective.1 this⟩, LinearMap.ext fun v => Subtype.ext (ti x (by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, q, nt x _ _ (g3 x), hA, hA, g1, LinearMap.smul_apply, map_smul]; exact congrArg _ (LinearMap.congr_fun (e2 x) v)))⟩
  choose! u u1 u2 using this
  have c (x) := (h2 x k (((h5 x).trans (h6 2)).trans le) Λ).some
  choose le' pq using fun x => H x k Λ (c x) Y t (k1 x) is ((is.2.2 _).2.1.2 sI) et
  refine (l7_t4 t4 p2 (A := A) (u := u) (d := g d) (s := cq (π s) • g s) (fun v o => ri v fun x => by rw [← hA, o x]; exact map_zero _) sb (fun x σ o => u2 σ o x) (fun x v => ?_) pq).2.2 f u1 f2 (by rw [smul_pow, ← map_pow g]; exact f3.smul_right _)
  obtain ⟨-, b0, -, b1, b2, b3⟩ := h x
  refine ⟨Subtype.ext (ti x ((hA x _).trans ((LinearMap.congr_fun b1 v).trans (((hD x _).1.trans (congrArg _ (hA x v))).symm)))), Subtype.ext (ti x ((hA x _).trans ?_)),
    Subtype.ext (ti x ((hA x _).trans ((LinearMap.congr_fun b3 v).trans (by split_ifs; exacts [(hA x v).symm, (map_zero (Θ x)).symm]))))⟩
  rw [(hD x _).2, hA, b0, LinearMap.smul_apply, map_smul]; exact congrArg _ (LinearMap.congr_fun b2 v)
end ProPGrothendieck.ProPGrothendieckLemmas.L
