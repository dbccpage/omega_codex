import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open NumberField Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem archimedeanParameter_conj (π : Cusp K (Fin n)) (σ : K ≃+* K) (τ) : (π.cj σ).parameterAtEmbedding (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ := by
  have ex := ((LocalCoefficients.conj K K σ n).2 π).exists
  obtain ⟨e, h1, h2⟩ : IsConj _ (π.cj σ) π := by rw [Cusp.cj, dif_pos ex]; exact ex.choose_spec
  obtain rfl := h1.eq
  let Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ (π.cj σ).1 := fun φ h => h2.ge ⟨φ, h, rfl⟩
  have m : ∀ {𝕜 : Type} [RCLike 𝕜] {j j' : GL (Fin n) 𝕜 →* GA K (Fin n)} {P}, (∀ g, Θ (j' g) = j g) →
      Maps j P π.1 → Maps j' P (π.cj σ).1 := fun h => Loc.maps_aut (MonoidHom.id _) (fun _ => rfl) (fun _ h => h)
    (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective h hV (fun _ h => h) fun _ h => h
  have jc : ∀ w g, Θ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := fun w g => by
    refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
    show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
    by_cases e : w' = w
    · subst e; simp
    · simp [e]
  have C : ∀ w, (π.cj σ).parameterAtEmbedding ((coE w).comp σ.toRingHom) = π.parameterAtEmbedding (coE w) := fun w => by
    have p := (((LocalCoefficients.locInf K n π).2 w).1 _).2 rfl
    have q := ((LocalCoefficients.locInf K n (π.cj σ)).2 (cpE σ w)).1
    have t := complexEmbedding_transport σ w
    have j := jc w
    rcases tau_or σ w with h | h <;> rw [h] at t j
    · rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, embeddingParam_complex, embeddingParam_complex]
      obtain ⟨a, a1, a2, a3⟩ := p
      exact ((q _).1 ⟨a, a1, a2, m j a3⟩).symm
    · rw [show (coE w).comp σ.toRingHom = conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, embeddingParam_conj_complex, embeddingParam_complex,
        ← (q _).1 (Loc.complexParameter_conj Θ (cjE σ).surjective j hV p)]
      simp
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real π h, embeddingParam_real (τ := τ.comp σ.toRingHom) _ (rpE σ ⟨_, h⟩).2]
    obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (((LocalCoefficients.locInf K n π).1 ⟨_, h⟩).1 _).2 rfl
    refine congrArg _ ((((LocalCoefficients.locInf K n (π.cj σ)).1 (rpE σ ⟨_, h⟩)).1 _).1 ⟨β, a, ε, a1, a2, a3, m (fun g => ?_) a4⟩).symm
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
      (map_one (GeneralLinearGroup.map (afH σ)))
    show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ ⟨_, h⟩) g (rpE σ w') =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) ⟨_, h⟩ g w'
    simp [Pi.mulSingle_apply]
  · exact C w
  · rw [embeddingParam_conj, ← C w, ← embeddingParam_conj]; rfl

theorem archimedeanParameter_dual (π : Cusp K (Fin n)) (τ) : π.dual.parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (-a.1, -a.2) := by
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h, embeddingParam_real _ h, ((LocalCoefficients.locInf K n π).1 _).2.1, res_dual]
  · simp [embeddingParam_complex, ((LocalCoefficients.locInf K n π).2 w).2.1]
  · simp [embeddingParam_conj_complex, ((LocalCoefficients.locInf K n π).2 w).2.1]

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField Matrix Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics SymmetricPowerDeduction.Loc
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

theorem inf_neg {π : Cusp K (Fin n)} (h : π.cj (IsCMField.complexConj K).toRingEquiv = π.dual) (τ : K →+* ℂ) :
    π.inf τ = (π.inf (ComplexEmbedding.conjugate τ)).map (- ·) := by
  have e : ComplexEmbedding.conjugate τ = τ.comp (IsCMField.complexConj K).toRingEquiv.toRingHom :=
    RingHom.ext fun x => (IsCMField.complexEmbedding_complexConj K τ x).symm
  have c := archimedeanParameter_conj π (IsCMField.complexConj K).toRingEquiv τ
  rw [h, ← e, archimedeanParameter_dual] at c
  rw [inf_eq, inf_eq, ← c]
  simp only [pz, Multiset.map_map, Function.comp]
  refine Multiset.map_congr rfl fun a _ => ?_
  push_cast; ring

theorem wt_uniq {a b : Fin n → ℤ} (ha : Antitone a) (hb : Antitone b)
    (h : (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)) = Finset.univ.val.map fun i => -((b i : ℂ) + rhoB n i)) :
    a = b := by
  have wt : ∀ a : Fin n → ℤ, (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)) =
      (Finset.univ.val.map fun i : Fin n => (i : ℤ) - a i - (n - 1)).map fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 :=
    fun a => by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp only [rhoB, Function.comp]; push_cast; ring
  have inj : Function.Injective fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 := fun i j h => by simpa using h
  have sm : ∀ {a : Fin n → ℤ}, Antitone a → StrictMono fun i : Fin n => (i : ℤ) - a i - (n - 1) :=
    fun h i j ij => by have := h ij.le; have : (i : ℕ) < j := ij; simp only; omega
  have e := Multiset.map_injective inj (((wt _).symm.trans h).trans (wt _))
  have := ((sm ha).range_inj (sm hb)).1 (Set.ext fun x => by
    simpa using iff_of_eq (congrArg (x ∈ ·) e))
  exact funext fun i => by have := congrFun this i; beta_reduce at this; omega

theorem weight_conjugate_eq_neg_rev {π : Cusp K (Fin n)} (h : π.cj (IsCMField.complexConj K).toRingEquiv = π.dual)
    {a : (K →+* ℂ) → Fin n → ℤ} (hW : π.Wt a) (τ : K →+* ℂ) (i : Fin n) :
    a (ComplexEmbedding.conjugate τ) i = -a τ i.rev := by
  have m := (hW τ).2
  rw [inf_neg h, (hW _).2, Loc.map_rev] at m
  have e : a τ = fun i => -a (ComplexEmbedding.conjugate τ) i.rev := by
    refine wt_uniq (hW τ).1 (fun x y hxy => neg_le_neg ((hW _).1 (Fin.rev_le_rev.2 hxy))) (m.symm.trans ?_)
    refine Multiset.map_congr rfl fun i _ => ?_
    have := i.2
    simp only [rhoB, Fin.val_rev]
    push_cast [show n - (i + 1) = n - 1 - i by omega, Nat.cast_sub (show (i : ℕ) ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  rw [congrFun e i.rev]
  simp

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
