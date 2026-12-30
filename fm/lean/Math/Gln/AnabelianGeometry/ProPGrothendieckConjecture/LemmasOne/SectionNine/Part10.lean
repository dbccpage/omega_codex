import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part12

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S (IsLatticePreservingMatrix IsCutOutOfCurves₂ exists_embedding_relations_mod_range exists_sum_comp_proj_eq_sum det_pi_comp_proj)
def LM : Prop := ∀ {p : ℕ} [Fact p.Prime] {κ Γ M : Type} [Field κ] [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] {b : ConstantFieldWithResidueMap p (Qb p) κ} {i : padicAbsGaloisGroup p →* Au p}, b.j = algebraMap _ _ → (∀ σ c, i σ c = σ • c) →
  ∀ {π : Γ →* RingAut (Qb p)} {g : Γ →* End ℚ_[p] M}, IsCutOutOfCurves₂ π g → (∀ z, ∀ᶠ γ in 𝓝 1, π γ z = z) → ∃ (X : Type) (_ : Field X) (_ : Algebra (Qb p) X) (T : PicardTorsionBasis p (Qb p) X) (t : X) (τ : Au p → ConstantPreservingAut₃ (Qb p) X) (k : FinitePadicSubfield p) (r d : ℕ) (ι : (Fin (d + 1) → M) →ₗ[ℚ_[p]] Fin r → Fin T.w → ℚ_[p]),
    Ac b.j k τ ∧ Transcendental (Qb p) t ∧ Injective ι ∧ (∃ U ∈ 𝓝 1, ∀ σ, IsIsometryFixingField k (i σ) → ∀ γ ∈ U, π γ = σ.toRingEquiv → ∀ v j, ι ((cq (π γ) • g γ) ∘ v) j = ms T (τ (i σ)) (ι v j)) ∧
      (∀ J : Finset X, ∀ᶠ γ in 𝓝 1, ∃ s, OnK s (π γ) ∧ (∀ z ∈ J, s.σ z = z) ∧ ∀ v j, ι ((cq (π γ) • g γ) ∘ v) j = ms T s (ι v j)) ∧ ∀ γ (σ : padicAbsGaloisGroup p), π γ = σ.toRingEquiv → ∃ (s : _) (A : Fin r → Fin r → End ℚ_[p] (Fin T.w → ℚ_[p])),
        AutLiesOver b s (i σ) ∧ s.σ t = t ∧ (∀ i j, IsRationalCorrespondence₂ T (A i j)) ∧ (∀ v i, ι ((cq (π γ) • g γ) ∘ v) i = ∑ j, ms T s (A i j (ι v j))) ∧ ∀ y j, (fun i => ms T s (A i j y)) ∈ ι.range 
def LP : Prop := ∀ {l : ℕ} [Fact l.Prime] {Ω κ F W : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M)
  {r : ℕ} {ι : W →ₗ[ℚ_[l]] Fin r → c.U} {g : Au l → End ℚ_[l] W}, (∀ v i, c.S.V.π (c.ι (ι v i)) = ((ε : ℤ) * l) ^ Λ.f • c.ι (ι v i) ∧ ∀ σ, IsIsometryFixingField k σ → c.ι (ι (g σ v) i) = c.S.V.g σ (c.ι (ι v i))) →
    (∀ z, ∃ w, ∀ j ∈ c.lat, ∀ i, ∃ y : Fin r → c.lat, (∀ v, ∑ k, (y k).1 (ι v k) = 0) ∧ j ((z - ι w) i) = ∑ k, (y k).1 ((z - ι w) k)) → ∀ z : Fin r → c.S.Z, (∀ i γ, Λ.P.θ (c.S.V.lg γ (z i)) = 0) →
    (HoldsOnOpenSubgroup₂ fun σ => c.S.V.g σ ∘ z - z ∈ (c.ι.compLeft _ ∘ₗ ι).range) → z ∈ (c.ι.compLeft _ ∘ₗ ι).range
variable {l : ℕ} [Fact l.Prime] {Ω κ F W : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] [AddCommGroup W] [Module ℚ_[l] W]
theorem sectionNine_lemma6 {E : Type} [AddCommGroup E] [Module ℚ_[l] E] {Y : Cy l (Au l) E} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])} {L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)} {r : ℕ} {ι : W →ₗ[ℚ_[l]] Fin r → U} {G : Au l → End ℚ_[l] W}
    (a : ∀ σ ∈ Y.H, ∃ g : End ℚ_[l] U, (∀ v, (g v).1 = ms T (τ σ) v) ∧ ∀ j ∈ L, j ∘ₗ g = Y.t σ ∘ₗ j) (eq : ∀ σ ∈ Y.H, ∀ v i, (ι (G σ v) i).1 = ms T (τ σ) (ι v i)) : ∀ z ∈ L, ∀ i, z ∘ₗ .proj i ∘ₗ ι ∈ Y.EquivariantMaps₂ G :=
  fun z o i σ v => (a σ v).elim fun _ u => LinearMap.ext fun x => (congrArg z (Subtype.ext ((eq σ v x i).trans (u.1 _).symm))).trans (LinearMap.congr_fun (u.2 z o) _)
variable {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {a : κ} {ε : ℤˣ} {k k₀ : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F} {Λ : AbsoluteGenusZero.N.Lw b a ε k} (c : AbsoluteGenusZero.N.Lc τ T Λ M) {Y : Cy l (Au l) Λ.E.toSv.Z} (is : Λ.IsCompatibleCyclotomicDatum k₀ Y) {j r : ℕ} {u : Au l → End ℚ_[l] W} [FiniteDimensional ℚ_[l] W]
include is
set_option maxHeartbeats 800000 in
theorem l8_co (lp : LP) (fl : TargetLatticeFillsBound) (q8 : Q8) (fu : Y.AttainsHomBound u) {ι : (Fin j → W) →ₗ[ℚ_[l]] Fin r → c.U} (eq : ∀ σ, IsIsometryFixingField k σ → ∀ v i, (ι (u σ ∘ v) i).1 = ms T (τ σ) (ι v i))
    {A : Type} [Fintype A] {C V : A → Type} [∀ x, Field (C x)] [∀ x, Algebra Ω (C x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ_[l] (V x)] [∀ x, FiniteDimensional ℚ_[l] (V x)] {M' : ∀ x, GaussModel b (C x)} {τ' : ∀ x, Au l → ConstantPreservingAut₃ Ω (C x)} {T' : ∀ x, PicardTorsionBasis l Ω (C x)}
    {ρ : ∀ x, Au l → End ℚ_[l] (V x)} {ν : A → ℕ} (f : ∀ x, ∃ (c : AbsoluteGenusZero.N.Lc (τ' x) (T' x) Λ (M' x)) (ι : _), HasRationalLatticeLogarithms Λ.E c.X ι (ρ x) (ν x)) (P : (∀ x, V x) ≃ₗ[ℚ_[l]] Fin j → W) (hP : ∀ σ v, P (fun x => ρ x σ (v x)) = (u σ).compLeft _ (P v)) (i' : Injective ι)
    {d s ϖ : End ℚ_[l] W} {t : (End ℚ_[l] Λ.E.toSv.Z)ˣ} {n : ℕ} (cw : ∀ σ v, ϖ (u σ v) = u σ (ϖ v)) (b0 : IsLatticePreservingMatrix c.lat ι 1 1) (b1 : IsLatticePreservingMatrix c.lat ι (d.compLeft _) 1) (b2 : IsLatticePreservingMatrix c.lat ι (s.compLeft _) t⁻¹.1)
    (w : ∃ (N : ℕ) (c : Fin N → RationalSubfieldOfPadics l) (x y : Fin N → ℕ), ∀ j ∈ Y.EquivariantMaps₂ u, j ∘ₗ ϖ = ∑ i, c i • (t⁻¹ ^ (n * x i)).1 ∘ₗ j ∘ₗ (s ^ (n * x i) * d ^ y i)) (i) :
    ∃ (φ : Fin r → _) (N : ℤ), N ≠ 0 ∧ (∀ i, IsCorrespondence₂ (φ i)) ∧ ∀ v, ∑ i, φ i (T.b (ι v i)) = T.b (N • (ι (ϖ ∘ v) i).1) := by
  have fr := (sectionNine_lemma3 P).1 fun x => (f x).elim fun _ o => o.elim fun _ o => o.2.1
  have dt (σ) (o : IsIsometryFixingField k σ) := (sectionNine_lemma3 P).2 (ρ · σ) _ _ (hP σ) fun x => (f x).elim fun _ q => q.elim fun _ q => (q.2.2.1 σ o).1
  obtain ⟨a1, -, a3, -⟩ := q3_holds l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k₀ k Λ Y M c is
  have eL := sectionNine_lemma6 (ι := ι) (G := fun σ => (u σ).compLeft _) a3 fun σ o => eq σ ((is.2.2 σ).1.1 o)
  obtain ⟨r1, r2⟩ := exists_embedding_relations_mod_range s5_holds Y a1 i' b0 (fun σ o => bijective_of_det_eq_chi_pow _ _ σ (dt σ ((is.2.2 σ).1.1 o))) eL fr
  exact q8 l Ω κ F b a ε k τ T Λ.E.ok.1 Λ.E.ok.2.1 c.X.pl.1.1 k Λ M c _ r _ (fun i => .proj i ∘ₗ ι) (fun σ => (u σ).compLeft _) (.proj i ∘ₗ ι ∘ₗ ϖ.compLeft _) fr
    (fun σ o => ⟨dt σ o, fun v => ⟨(congrArg (fun v => (ι v i).1) (funext fun l => cw σ (v l))).trans (eq σ o (ϖ ∘ v) i), eq σ o v⟩⟩)
    (sectionNine_lemma7 c is fu eq fl f P hP i' (lp c (g := fun σ => (u σ).compLeft _) (sectionNine_lemma4 c is fu eq) r2)) r1 (l8_st b1 b2 eL w i)
end ProPGrothendieck.ProPGrothendieckLemmas.L
