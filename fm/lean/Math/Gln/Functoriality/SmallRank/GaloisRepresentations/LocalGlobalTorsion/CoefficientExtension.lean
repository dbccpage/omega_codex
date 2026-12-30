import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial Filter Topology

noncomputable section
namespace LocalGlobalTorsion.CoefficientExtensionFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def integersInclusionAlgClosure (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
@[reducible] def integersAlgebraOfLe {E E' : Cf l} (h : E ≤ E') : Algebra (OE E) (OE E') :=
  (Subring.inclusion (S := OE E) (T := OE E') fun _ ho => ⟨h ho.1, ho.2⟩).toAlgebra

theorem finite_integers_of_le {E E' : Cf l} (h : E ≤ E') (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E') :
    letI := integersAlgebraOfLe h; Module.Finite (OE E) (OE E') := by
  let := integersAlgebraOfLe h
  have := complO fd (a := l) (by simpa using l_ne) norm_natCast_coefficientRing_lt_one
  have := complO fd' (a := algebraMap (OE E) (OE E') l) (by simpa using l_ne) (by simpa using norm_l)
  obtain ⟨s, hs⟩ := net fd' (norm_pos_iff.2 (l_ne (l := l)))
  exact fin_of (l : OE E) (Submodule.span _ s) ⟨s, rfl⟩ fun b =>
    (hs b).imp fun t h => ⟨Submodule.subset_span h.1, Ideal.mem_span_singleton.2
      (dvd_of_norm (by simpa using l_ne) (by simpa using h.2.le))⟩

theorem denseTr {k : Fld} {J I : Type} [Finite J] {n : ℕ} {r : J → Rep n (Ol l)}
    (hr : ∀ j, IsRep (Gal k) (r j)) {fr : I → G} {s : Set I} (hd : Dns (Gal k) fr s) {g : G}
    (hg : g ∈ Gal k) {ε : ℝ} (e : 0 < ε) :
    ∃ i ∈ s, ∀ j, ‖(((r j g).val.trace - (r j (fr i)).val.trace : Ol l) : Ql l)‖ < ε := by
  have hc : ∀ j, ContinuousOn (fun g => (((r j g).val.trace : Ol l) : Ql l)) (Gal k) := fun j => by
    simp only [← TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]
    exact (continuous_id.matrix_trace).comp_continuousOn (hr j).2
  have nb : (𝓝[fr '' s] g).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hd.2 hg)
  have hsub : fr '' s ⊆ Gal k := by
    rintro _ ⟨i, hi, rfl⟩
    exact hd.1 i hi
  have ev : ∀ᶠ h in 𝓝[fr '' s] g, ∀ j,
      ‖(((r j g).val.trace - (r j h).val.trace : Ol l) : Ql l)‖ < ε := eventually_all.2 fun j => by
    have := Metric.tendsto_nhds.1 ((hc j g hg).mono hsub).tendsto ε e
    filter_upwards [this] with h hh
    rw [dist_eq_norm, norm_sub_rev] at hh
    exact hh
  obtain ⟨h, hh, hs⟩ := (ev.and self_mem_nhdsWithin).exists
  obtain ⟨i, hi, rfl⟩ := hs
  exact ⟨i, hi, hh⟩

theorem exists_norm_trace_mul_sub_trace_le_pow {k : Fld} {J : Type} [Finite J] {n : ℕ} {r : J → Rep n (Ol l)}
    (hr : ∀ j, IsRep (Gal k) (r j)) (N : ℕ) : ∃ K : Fld, FiniteDimensional ℚ K ∧
      ∀ g ∈ Gal k, ∀ u ∈ Gal k, u ∈ Gal K → ∀ j,
        ‖(((r j (g * u)).val.trace - (r j g).val.trace : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ N := by
  have ev : ∀ᶠ u in 𝓝 (1 : G), ∀ j, u ∈ Gal k → ∀ a b,
      ((r j u).val - 1) a b ∈ Ideal.span {(l : Ol l)} ^ N := eventually_all.2 fun j => by
    obtain ⟨U, hU, h⟩ := cont_of_rep (hr j) N
    filter_upwards [hU] with u hu hk using h u hu hk
  obtain ⟨K, fd, hK⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 ev
  refine ⟨K, fd, fun g hg u hu huK j => mem_span_prime_pow_iff_norm_le.1 ?_⟩
  have h := hK huK j hu
  rw [(hr j).1 g hg u hu, Units.val_mul]
  have e : ((r j g).val * (r j u).val).trace - (r j g).val.trace =
      ((r j g).val * ((r j u).val - 1)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [e]
  exact sum_mem fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact sum_mem fun b _ => Ideal.mul_mem_left _ _ (h b i)

theorem eval_bind_eq_eval_eval₃ {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval g (bind₁ h p) = eval (fun i => eval g (h i)) p := eval₂Hom_bind₁ _ _ _ _
theorem eval₂B {σ τ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : τ → S)
    (h : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    eval₂ f g (bind₁ h p) = eval₂ f (fun i => eval₂ f g (h i)) p := eval₂Hom_bind₁ _ _ _ _

end LocalGlobalTorsion.CoefficientExtensionFamily
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPolynomial

noncomputable section
namespace LocalGlobalTorsion.CoefficientExtensionFamily
variable {l : ℕ} [Fact l.Prime]

theorem main {E E' : Cf l} (hE : E ≤ E') (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E')
    {k : Fld} (T : CompleteNoetherianLocalAlgebra E) (hf : Finite T.R) {n : ℕ} {X I J : Type} [Finite J]
    (x : X → T.R) (fr : I → G) (s : Set I) (c : I → T.R) (r : J → Rep n (Ol l)) (val : J → X → Ol l)
    (hd : Dns (Gal k) fr s) (hr : ∀ j, IsRep (Gal k) (r j))
    (hc : SatisfiesPointRelations T (Sum.elim x fun i : s => c i)
      (fun j => Sum.elim (val j) fun i : s => (r j (fr i)).val.trace))
    (hE' : ∀ j, ∀ g ∈ Gal k, ∀ a b, (gen (r j) g).val a b ∈ E') :
    ∃ (t : G → T.R) (J' : Set J), (∀ i ∈ s, t (fr i) = c i) ∧
      Fam (Gal k) T n x t (fun j : J' => r j) fun j => val j := by
  letI := integersAlgebraOfLe hE
  have := finite_integers_of_le hE fd fd'
  have := noethO fd
  have ex : ∀ g, ∃ v : J → OE E', g ∈ Gal k → ∀ j, integersInclusionAlgClosure E' (v j) = (r j g).val.trace := fun g => by
    by_cases hg : g ∈ Gal k
    · exact ⟨fun j => ⟨(((r j g).val.trace : Ol l) : Ql l), by
        simp only [← TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.gen_tr]; exact sum_mem fun i _ => hE' j g hg i i, Subtype.prop _⟩,
        fun _ j => rfl⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose τ hτ using ex
  let a : s → J → OE E' := fun i => τ (fr i)
  have dv : ∀ (g h : G) (m : ℕ), g ∈ Gal k → h ∈ Gal k →
      (∀ j, ‖(((r j g).val.trace - (r j h).val.trace : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m) →
      ∃ y : J → OE E', τ g - τ h = ((l : OE E) ^ m) • y := fun g h m hg hh hn => by
    have : ∀ j, ∃ y : OE E', (τ g - τ h) j = (l : OE E') ^ m * y := fun j =>
      dvd_of_norm (a := (l : OE E') ^ m) (b := (τ g - τ h) j) (by push_cast; exact pow_ne_zero _ (l_ne (l := l))) (by
        have e : (((τ g - τ h) j : OE E') : Ql l) =
            (((r j g).val.trace - (r j h).val.trace : Ol l) : Ql l) := by
          rw [← hτ g hg j, ← hτ h hh j, ← map_sub]; rfl
        rw [e]
        simpa using hn j)
    choose y hy using this
    refine ⟨y, funext fun j => ?_⟩
    rw [hy j, Pi.smul_apply, Algebra.smul_def, map_pow, map_natCast]
  have hP : ∀ g, ∃ Z : MvPolynomial s (OE E), g ∈ Gal k → aeval a Z = τ g := fun g => by
    by_cases hg : g ∈ Gal k
    · obtain ⟨Z, hZ⟩ := krull (l : OE E) (by rw [unit_iff, not_not]; exact norm_natCast_coefficientRing_lt_one) a (τ g) fun m => by
        obtain ⟨i, hi, h⟩ := denseTr hr hd hg (pow_pos (norm_pos_iff.2 (l_ne (l := l))) m)
        obtain ⟨y, hy⟩ := dv g (fr i) m hg (hd.1 i hi) fun j => (h j).le
        exact ⟨⟨i, hi⟩, y, hy⟩
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose P hP using hP
  have L1 : ∀ (Z : MvPolynomial s (OE E)) j, eval (fun i : s => (r j (fr i)).val.trace) (map (integersInclusionAlgClosure E) Z) =
      integersInclusionAlgClosure E' (aeval a Z j) := fun Z j => by
    have e : (fun i : s => (r j (fr i)).val.trace) = fun i => integersInclusionAlgClosure E' (a i j) :=
      funext fun i => (hτ _ (hd.1 i i.2) j).symm
    have hk : ((integersInclusionAlgClosure E').comp (Pi.evalRingHom (fun _ => OE E') j)).comp (algebraMap (OE E) (J → OE E')) = integersInclusionAlgClosure E :=
      RingHom.ext fun _ => rfl
    have := eval₂_comp_left ((integersInclusionAlgClosure E').comp (Pi.evalRingHom (fun _ => OE E') j)) (algebraMap (OE E) (J → OE E')) a Z
    rw [hk] at this
    rw [e, eval_map, aeval_def]
    exact this.symm
  have L2 : ∀ (B : Type) [CommRing B] (u : Ol l →+* B) (v : T.R →+* B), Cmp T u v →
      ∀ Z : MvPolynomial s (OE E), eval₂ u (fun i : s => v (c i)) (map (integersInclusionAlgClosure E) Z) =
        v (aeval (fun i : s => c i) Z) := fun B _ u v h Z => by
    have hk : u.comp (integersInclusionAlgClosure E) = v.comp (algebraMap _ T.R) := RingHom.ext h
    rw [eval₂_map, hk, aeval_def, eval₂_comp_left]
    rfl
  obtain ⟨B₀, _, u₀, v₀, huv₀, vinj⟩ := exRing T
  have ker : ∀ Z : MvPolynomial s (OE E), aeval a Z = 0 → aeval (fun i : s => c i) Z = 0 := fun Z hZ =>
    vinj (by
      rw [map_zero, ← L2 B₀ u₀ v₀ huv₀ Z]
      have := hc B₀ u₀ v₀ huv₀ (rename Sum.inr (map (integersInclusionAlgClosure E) Z)) fun j => by
        rw [eval_rename]
        exact (L1 Z j).trans (by rw [hZ]; simp)
      rw [eval₂_rename] at this
      exact this)
  let t : G → T.R := fun g => aeval (fun i : s => c i) (P g)
  have T1 : ∀ i ∈ s, t (fr i) = c i := fun i hi => by
    have := ker (P (fr i) - MvPolynomial.X ⟨i, hi⟩) (by rw [map_sub, hP _ (hd.1 i hi), aeval_X]; exact sub_self _)
    rw [map_sub, aeval_X, sub_eq_zero] at this
    exact this
  let f : X ⊕ (Gal k) → MvPolynomial (X ⊕ s) (Ol l) :=
    Sum.elim (fun a => MvPolynomial.X (Sum.inl a)) fun g => rename Sum.inr (map (integersInclusionAlgClosure E) (P g))
  have C1 : SatisfiesPointRelations T (Sum.elim x fun g : Gal k => t g)
      (fun j => Sum.elim (val j) fun g : Gal k => (r j g).val.trace) := fun B _ u v huv Q hQ => by
    have h1 := hc B u v huv (bind₁ f Q) fun j => by
      have e1 : (fun b => eval (Sum.elim (val j) fun i : s => (r j (fr i)).val.trace) (f b)) =
          Sum.elim (val j) fun g : Gal k => (r j g).val.trace := by
        funext b
        rcases b with a | g
        · simp [f]
        · simp only [f, Sum.elim_inr, eval_rename]
          exact (L1 (P g) j).trans (by rw [hP g g.2]; exact hτ g g.2 j)
      rw [eval_bind_eq_eval_eval₃]
      exact (congrArg (fun w => eval w Q) e1).trans (hQ j)
    have e2 : (fun b => eval₂ u (fun a => v (Sum.elim x (fun i : s => c i) a)) (f b)) =
        fun b => v (Sum.elim x (fun g : Gal k => t g) b) := by
      funext b
      rcases b with a | g
      · simp [f]
      · simp only [f, Sum.elim_inr, eval₂_rename]
        exact L2 B u v huv (P g)
    rw [eval₂B, e2] at h1
    exact h1
  have hl : (algebraMap _ T.R (l : OE E)) ∈ maximalIdeal T.R := T.lam _ norm_natCast_coefficientRing_lt_one
  obtain ⟨m, hm⟩ := nil_of T hf hl
  obtain ⟨M, hM⟩ := artin (l : OE E) a m
  obtain ⟨K, fK, hK⟩ := exists_norm_trace_mul_sub_trace_le_pow hr M
  refine ⟨t, {j | ∀ b, Rsd T (Sum.elim x (fun g : Gal k => t g) b)
    (residue _ (Sum.elim (val j) (fun g : Gal k => (r j g).val.trace) b))}, T1,
    ⟨inferInstance, fun j => hr j, satisfiesPointRelations_residual T hf _ _ C1, fun j a => j.2 (Sum.inl a),
      fun j g hg => j.2 (Sum.inr ⟨g, hg⟩), K, fK, fun g hg u hu huK => ?_⟩⟩
  have hgu := (Gal k).mul_mem hg hu
  obtain ⟨y, hy⟩ := dv (g * u) g M hgu hg (hK g hg u hu huK)
  obtain ⟨Q, hQ⟩ := hM (P (g * u) - P g) y (by rw [map_sub, hP _ hgu, hP _ hg, hy])
  have h0 := ker (P (g * u) - P g - (l : OE E) ^ m • Q) (by rw [map_sub, hQ, map_smul, sub_self])
  rw [map_sub, map_smul, Algebra.smul_def, map_pow, hm, zero_mul, sub_zero, map_sub, sub_eq_zero] at h0
  exact h0

end LocalGlobalTorsion.CoefficientExtensionFamily

namespace LocalGlobalTorsion.T
theorem coefficient_extension_holds : Ext := by
  intro l _ E k T n X I J _ x fr s c r val hS hd hr hc
  obtain ⟨-, fd, hf, -⟩ := hS
  choose E₀ fd₀ h₀ using fun j => AutomorphicRepresentationsGL.LB.def_fld (ρ := gen (r j))
    ⟨fun a ha b hb => by simp only [gen, (hr j).1 a ha b hb, map_mul], (hr j).2⟩
  have : ∀ j, FiniteDimensional ℚ_[l] (E₀ j) := fd₀
  have fd₁ : FiniteDimensional ℚ_[l] (⨆ j, E₀ j : Cf l) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  have fd' : FiniteDimensional ℚ_[l] (E ⊔ ⨆ j, E₀ j : Cf l) := inferInstance
  exact LocalGlobalTorsion.CoefficientExtensionFamily.main le_sup_left fd fd' T hf x fr s c r val hd hr hc fun j g hg a b =>
    (le_sup_right : _ ≤ E ⊔ ⨆ j, E₀ j) (le_iSup E₀ j (h₀ j g hg a b))
end LocalGlobalTorsion.T
end
end
