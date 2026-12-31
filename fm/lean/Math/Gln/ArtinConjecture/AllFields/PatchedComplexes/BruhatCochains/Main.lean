import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.Induction
noncomputable section
namespace ArtinAllFields.Cx
open Ch

open BruhatCochains in
theorem exists_bruhat_cochains (p f : ℕ) [hp : Fact p.Prime] : ∃ k : ℕ, ∀ {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
    (X : Side p K) {S : Set (Pl K)} {N : ℕ} {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {v : Pl K} {i j : Fin N} {A : Set (Pos K)}, v ∈ wild p K → locDeg p v = f →
    i.1 + 1 = j → IsChar p S δ → IsReflect S δ δ' v i j → X.IsSupp (S \ {v}) A →
    ∃ (a : Fin (f + 1) → R) (c : R) (φ : _), c - p ^ k ∈ collision δ v i j ∧ (∀ k, a k ∈ collision δ v i j) ∧
      (∀ x ∈ collision δ v i j, c * x ∈ Ideal.span (Set.range a)) ∧ IsKosG X S δ δ' A (collision δ v i j) a c φ := by
  obtain ⟨n, hn⟩ := BruhatCochains.exists_period p f
  refine ⟨n, ?_⟩
  intro K R _ _ _ _ X S N δ δ' v i j A wi dg ij ch rf hA
  have := X.totallyComplex
  have hv := ch.lev.wild wi
  obtain ⟨χ₀, tr, U, t, hχ, trace, per⟩ := hn wi dg
  obtain ⟨θ, hβ, hθ⟩ : ∃ θ : (v.adicCompletion K)ˣ →* R, (∀ x, (Units.coeHom R).comp (epsAt p R v)⁻¹ x * θ x = beta i j X v δ x) ∧
      ∀ (I : Ideal R) x, θ x - 1 ∈ I ↔ (δ i (localIdele v x) : R) - δ j (localIdele v x) ∈ I := by
    refine ⟨(Units.coeHom R).comp (mu X v δ i / mu X v δ j * epsAt p R v), fun x => ?_, fun I x => ?_⟩ <;>
      simp only [beta, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.div_apply]
    · rw [← map_mul, inv_mul_cancel_comm_assoc]
    have e : ∀ a b : Rˣ, Units.coeHom R (a / b) - 1 ∈ I ↔ (a : R) - b ∈ I := fun a b => by
      rw [← I.mul_unit_mem_iff_mem b.isUnit, sub_mul, one_mul, Units.coeHom_apply, ← Units.val_mul, div_mul_cancel]
    rw [mu_div X ij]
    split_ifs
    exacts [e _ _, (e _ _).trans sub_mem_comm_iff]
  have inj := (algebraMap K (v.adicCompletion K)).injective
  have := charZero_of_injective_algebraMap inj
  obtain ⟨a, c, m, hc, h⟩ := exists_local (beta_lc (i := i) (j := j) X hv ch) ch.nil trace (fun x => by
      have : χ₀ (Lc.evU v (localIdele v x)) = _ := hχ (localIdele v x)
      rw [evU_localIdele] at this
      simp [this, epsAt, eps]) hβ per (Nat.cast_ne_zero.2 hp.out.ne_zero)
    (by simpa only [map_natCast] using (NumberField.FinitePlace.norm_lt_one_iff_mem K v _).2 wi) (fun x => by
      obtain ⟨ζ, hζ⟩ := X.mu
      simpa [epsAt] using X.dvd_eps (R := R) {v} (m := 1)
        (fun w _ => ⟨_, (pow_one p).symm ▸ hζ.map_of_injective (algebraMap K (w.adicCompletion K)).injective⟩) (localIdele v x)⁻¹)
    (I := collision δ v i j) fun x => (hθ _ x).2 (Ideal.subset_span ⟨localIdele v x, by simp [part_localIdele]⟩)
  obtain ⟨φ, hφ⟩ := induce X hv ij ch rf hA h
  refine ⟨a, c, φ, hc, h.mem, (Ideal.span_le (I := Submodule.comap (LinearMap.mulLeft R c) (Ideal.span (Set.range a)))).2 ?_, hφ⟩
  rintro _ ⟨x, rfl⟩
  simp only [← localIdele_evU]
  exact (hθ _ _).1 (h.span _)

theorem exists_bruhat (p f : ℕ) [Fact p.Prime] : ∃ k : ℕ, ∀ {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K)
    {S : Set (Pl K)} {N : ℕ} {δ δ' : Fin N → (Af K)ˣ →* Rˣ} {v : Pl K} {i j : Fin N} {A : Set (Pos K)}, v ∈ wild p K → locDeg p v = f →
    i.1 + 1 = j → IsChar p S δ → IsReflect S δ δ' v i j → X.IsSupp (S \ {v}) A →
    ∃ (a : Fin (f + 1) → R) (c : R) (M : _ → (X.ord S δ A R).Ch →ₗ[R] (X.ord S δ' A R).Ch),
      c - p ^ k ∈ collision δ v i j ∧ X.IsBruhat S A (collision δ v i j) a c M := by
  refine (exists_bruhat_cochains p f).imp fun k h => ?_
  intro K R _ _ _ _ X S N δ δ' v i j A wi dg ij ch rf hA
  have := i.neZero
  obtain ⟨a, c, φ, hc, mem, span, h⟩ := h X wi dg ij ch rf hA
  obtain ⟨M, -, hM⟩ := h.chains ch (BruhatCochains.supp_mono X hA) mem span
  exact ⟨a, c, M, hc, hM⟩

end ArtinAllFields.Cx
