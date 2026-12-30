import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace Pl

theorem finrank_inv (G X : Type) [Group G] [MulAction G X] [Finite X] [Nonempty X]
    (ht : ∀ x y : X, ∃ g : G, g • x = y) : Module.finrank ℂ (perm G X).invariants = 1 := by
  have hc : (perm G X).invariants = Submodule.span ℂ {(fun _ => 1 : X → ℂ)} := by
    apply le_antisymm
    · intro h hh
      obtain ⟨x₀⟩ := ‹Nonempty X›
      rw [Submodule.mem_span_singleton]
      refine ⟨h x₀, ?_⟩
      funext y
      obtain ⟨g, hg⟩ := ht y x₀
      have h1 := congrFun (hh g) y
      have h2 : (perm G X) g h y = h (g⁻¹ • y) := rfl
      obtain ⟨g', hg'⟩ := ht x₀ y
      have h3 := congrFun (hh g') y
      have h4 : (perm G X) g' h y = h (g'⁻¹ • y) := rfl
      rw [h4] at h3
      have h5 : g'⁻¹ • y = x₀ := by rw [← hg']; simp
      rw [h5] at h3
      simp [h3]
    · rw [Submodule.span_singleton_le_iff_mem]
      intro g
      rfl
  rw [hc]
  apply finrank_span_singleton
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  simpa using congrFun h x₀

theorem trans_emb (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [IsGalois F L] (j j' : K →ₐ[F] L) : ∃ g : Gal(L/F), g • j = j' := by
  let ϕ : j.fieldRange →ₐ[F] j'.fieldRange :=
    (AlgEquiv.ofInjectiveField j').toAlgHom.comp (AlgEquiv.ofInjectiveField j).symm.toAlgHom
  let g : L →ₐ[F] L := ϕ.liftNormal L
  refine ⟨AlgEquiv.ofBijective g (Algebra.IsAlgebraic.algHom_bijective g), ?_⟩
  ext x
  have h := ϕ.liftNormal_commutes L ((AlgEquiv.ofInjectiveField j) x)
  have h2 : ϕ ((AlgEquiv.ofInjectiveField j) x) = (AlgEquiv.ofInjectiveField j') x := by
    change (AlgEquiv.ofInjectiveField j') ((AlgEquiv.ofInjectiveField j).symm
      ((AlgEquiv.ofInjectiveField j) x)) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [h2] at h
  exact h

theorem pow_cpow (a f : ℕ) (s : ℂ) : ((a : ℂ) ^ (-s)) ^ f = ((a ^ f : ℕ) : ℂ) ^ (-s) := by
  induction f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def dn (w : ArtinSatoTate.Pl K) : ArtinSatoTate.Pl F :=
  ⟨w.asIdeal.under (𝓞 F), Ideal.IsPrime.under _ _, Ideal.under_ne_bot _ w.ne_bot⟩

omit [NumberField F] [NumberField K] in
theorem dn_eq (w : ArtinSatoTate.Pl K) (v : ArtinSatoTate.Pl F) : dn w = v ↔ w.asIdeal.under (𝓞 F) = v.asIdeal := by
  rw [HeightOneSpectrum.ext_iff]; rfl

theorem norm_pow (w : ArtinSatoTate.Pl K) (v : ArtinSatoTate.Pl F) (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    ∃ f : ℕ, Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  exact ⟨_, Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver w.asIdeal v.asIdeal v.isPrime v.ne_bot⟩

end Pl
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace Pl

variable {F K L : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L]

omit [NumberField L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L] in
theorem fin_emb : Finite (K →ₐ[F] L) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  infer_instance

theorem euler_eq (hd : PermDet) (ha : PermutationFrobeniusArithmetic) (v : ArtinSatoTate.Pl F) (Φ : FrobAt L v) :
    ∃ (_ : Fintype {w : ArtinSatoTate.Pl K // dn w = v}) (f : {w : ArtinSatoTate.Pl K // dn w = v} → ℕ),
      (∀ w, Ideal.absNorm w.1.asIdeal = Ideal.absNorm v.asIdeal ^ f w) ∧
      ∀ z : ℂ, Φ.eulerR (perm Gal(L/F) (K →ₐ[F] L)) z = ∏ w, (1 - z ^ f w) := by
  classical
  obtain ⟨a1, a2, a3, a4⟩ := ha F K L v Φ
  have hfin : Finite (K →ₐ[F] L) := fin_emb
  choose w₀ hw₀ using a2
  have hmem : ∀ j, dn (F := F) (w₀ j) = v := fun j => (dn_eq _ _).2 ((a1 _).2 ⟨j, hw₀ j⟩)
  let π : (K →ₐ[F] L) → {w : ArtinSatoTate.Pl K // dn w = v} := fun j => ⟨w₀ j, hmem j⟩
  have hsurj : Function.Surjective π := by
    rintro ⟨w, hw⟩
    obtain ⟨j, hj⟩ := (a1 w).1 ((dn_eq _ _).1 hw)
    exact ⟨j, Subtype.ext (HeightOneSpectrum.ext ((hw₀ j).symm.trans hj))⟩
  have hW : Finite {w : ArtinSatoTate.Pl K // dn w = v} := Finite.of_surjective π hsurj
  let _ : Fintype {w : ArtinSatoTate.Pl K // dn w = v} := Fintype.ofFinite _
  choose f hf using fun w : {w : ArtinSatoTate.Pl K // dn w = v} => norm_pow w.1 v ((dn_eq _ _).1 w.2)
  refine ⟨inferInstance, f, hf, fun z => ?_⟩
  have hπ : ∀ x y, π x = π y ↔ pb x Φ.P = pb y Φ.P := by
    intro x y
    rw [hw₀ x, hw₀ y]
    exact ⟨fun h => congrArg (fun u => u.1.asIdeal) h,
      fun h => Subtype.ext (HeightOneSpectrum.ext h)⟩
  have key := hd (MulAction.stabilizer Gal(L/F) Φ.P) (K →ₐ[F] L) {w : ArtinSatoTate.Pl K // dn w = v}
    (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ π f hsurj ?_ ?_ z
  · have hc : (perm Gal(L/F) (K →ₐ[F] L)).comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype =
        perm (MulAction.stabilizer Gal(L/F) Φ.P) (K →ₐ[F] L) := by
      ext g h x
      rfl
    have hg : ∀ ρ : Representation ℂ (MulAction.stabilizer Gal(L/F) Φ.P) ((K →ₐ[F] L) → ℂ),
        ρ = perm (MulAction.stabilizer Gal(L/F) Φ.P) (K →ₐ[F] L) →
        LinearMap.det (1 - z • Representation.toInvariants ρ
          (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ) = ∏ w, (1 - z ^ f w) := by
      rintro _ rfl
      exact key
    exact hg _ hc
  · intro x y
    rw [hπ, a3]
    constructor
    · rintro ⟨m, i, hi, h⟩
      exact ⟨m, ⟨⟨i, Ideal.inertia_le_stabilizer _ hi⟩, Ideal.coe_mem_inertia.1 hi⟩, h⟩
    · rintro ⟨m, ⟨i, hi⟩, h⟩
      exact ⟨m, i, Ideal.coe_mem_inertia.2 hi, h⟩
  · intro x m
    have hN : Ideal.absNorm (pb x Φ.P) = Ideal.absNorm v.asIdeal ^ f (π x) := by
      rw [hw₀ x]; exact hf (π x)
    rw [← a4 x _ hN m]
    constructor
    · rintro ⟨⟨i, hi⟩, h⟩
      exact ⟨i, Ideal.coe_mem_inertia.2 hi, h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨⟨i, Ideal.inertia_le_stabilizer _ hi⟩, Ideal.coe_mem_inertia.1 hi⟩, h⟩

end Pl

theorem dedekindZetaEqInducedL_of_permDet (h1 : PermDet) (h2 : PermutationFrobeniusArithmetic) (h3 : EulerZ) : DedekindZetaEqInducedL := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · intro Φ s hs
    have hE := h3 K s hs
    choose ft f hf he using fun v => Pl.euler_eq (K := K) h1 h2 v (Φ v)
    have hE' : HasProd (fun p : (Σ v : ArtinSatoTate.Pl F, {w : ArtinSatoTate.Pl K // Pl.dn w = v}) =>
        (1 - (Ideal.absNorm p.2.1.asIdeal : ℂ) ^ (-s))⁻¹) (dedekindZeta K s) :=
      ((Equiv.sigmaFiberEquiv (Pl.dn (F := F) (K := K))).hasProd_iff).2 hE
    refine hE'.sigma (fun v => ?_)
    let _ := ft v
    rw [he v, ← Finset.prod_inv_distrib]
    have h : (fun c : {w : ArtinSatoTate.Pl K // Pl.dn w = v} =>
        (1 - (Ideal.absNorm c.1.asIdeal : ℂ) ^ (-s))⁻¹) =
        fun c => (1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ f v c)⁻¹ :=
      funext fun c => by rw [hf v c, Pl.pow_cpow]
    simp only [h]
    exact hasProd_fintype _
  · have : Finite (K →ₐ[F] L) := Pl.fin_emb
    have : Nonempty (K →ₐ[F] L) := ⟨IsScalarTower.toAlgHom F K L⟩
    exact Pl.finrank_inv _ _ (Pl.trans_emb F K L)

end ArtinSatoTate
end
end
