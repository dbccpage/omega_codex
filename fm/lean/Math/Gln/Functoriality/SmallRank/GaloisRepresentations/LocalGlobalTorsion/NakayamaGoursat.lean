import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
section

open Matrix IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra

namespace LocalGlobalTorsion.T.QuotientInclusionSum
variable {a : ℕ}

noncomputable def residuePair (A : Type) [CommRing A] [IsLocalRing A] (a : ℕ) (p : SquareMatrix A a × SquareMatrix A a) :
    SquareMatrix (ResidueField A) a × SquareMatrix (ResidueField A) a :=
  (p.1.map (residue A), p.2.map (residue A))

theorem ker_mem {A : Type} [CommRing A] [IsLocalRing A] (p : SquareMatrix A a × SquareMatrix A a) (h : residuePair A a p = 0) :
    p ∈ maximalIdeal A • (⊤ : Submodule A (SquareMatrix A a × SquareMatrix A a)) := by
  set N := maximalIdeal A • (⊤ : Submodule A (SquareMatrix A a × SquareMatrix A a))
  have h1 : ∀ x : SquareMatrix A a, (∀ i j, residue A (x i j) = 0) → (x, (0 : SquareMatrix A a)) ∈ N := fun x hx => by
    let U : Submodule A (SquareMatrix A a) := N.comap (LinearMap.inl A _ _)
    have hU : x ∈ U := by
      rw [Matrix.matrix_eq_sum_single x]
      refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
      have e : single i j (x i j) = x i j • single i j (1 : A) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e]
      show LinearMap.inl A _ _ (x i j • single i j (1 : A)) ∈ N
      rw [map_smul]
      exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (hx i j)) trivial
    exact hU
  have h2 : ∀ x : SquareMatrix A a, (∀ i j, residue A (x i j) = 0) → ((0 : SquareMatrix A a), x) ∈ N := fun x hx => by
    let U : Submodule A (SquareMatrix A a) := N.comap (LinearMap.inr A _ _)
    have hU : x ∈ U := by
      rw [Matrix.matrix_eq_sum_single x]
      refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
      have e : single i j (x i j) = x i j • single i j (1 : A) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [e]
      show LinearMap.inr A _ _ (x i j • single i j (1 : A)) ∈ N
      rw [map_smul]
      exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (hx i j)) trivial
    exact hU
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  have := N.add_mem (h1 p.1 fun i j => congrFun (congrFun e1 i) j)
    (h2 p.2 fun i j => congrFun (congrFun e2 i) j)
  simpa using this

theorem nakayama_span_eq_top_of_residue_span {A : Type} [CommRing A] [IsLocalRing A] (P : Set (SquareMatrix A a × SquareMatrix A a))
    (h : Submodule.span (ResidueField A) (residuePair A a '' P) = ⊤) : Submodule.span A P = ⊤ := by
  set S := Submodule.span A P with hS
  have hadd : ∀ s t, residuePair A a (s + t) = residuePair A a s + residuePair A a t := fun s t => by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [residuePair]
  have hsmul : ∀ (c : A) s, residuePair A a (c • s) = residue A c • residuePair A a s := fun c s => by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [residuePair]
  have hz : residuePair A a 0 = 0 := by
    refine Prod.ext ?_ ?_ <;> ext i j <;> simp [residuePair]
  have lift : ∀ w ∈ Submodule.span (ResidueField A) (residuePair A a '' P), ∃ s ∈ S, residuePair A a s = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, Submodule.subset_span hp, rfl⟩
    | zero => exact ⟨0, S.zero_mem, hz⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hy
      exact ⟨s + t, S.add_mem hs ht, hadd s t⟩
    | smul c x _ hx =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨c', rfl⟩ := residue_surjective c
      exact ⟨c' • s, S.smul_mem _ hs, hsmul c' s⟩
  have hle : (⊤ : Submodule A (SquareMatrix A a × SquareMatrix A a)) ≤ S ⊔ maximalIdeal A • ⊤ := fun z _ => by
    obtain ⟨s, hs, e⟩ := lift (residuePair A a z) (h ▸ trivial)
    have h0 : residuePair A a (z - s) = 0 := by
      have e' := hadd (z - s) s
      rw [sub_add_cancel, e] at e'
      exact right_eq_add.1 e'
    have := ker_mem _ h0
    simpa using Submodule.add_mem_sup hs this
  exact top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hle)

variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem span_res (C : CompleteNoetherianLocalAlgebra E) {H : Subgroup G} {ρb : Rep a (kl l)} (ha : 0 < a) (hH : IsHom H ρb)
    (hI : Irr H ρb) (ρ : H →* GL (Fin a) (ResidueField C.R))
    (hρ : ∀ g, Matrix.GeneralLinearGroup.map (kap C) (ρ g) = ρb g) :
    Submodule.span (ResidueField C.R) (Set.range fun g => (ρ g).val) = ⊤ := by
  obtain ⟨g, hg, hu⟩ := PolarisedDeformation.df1.bas_b ha hH hI
  let M : Matrix (Fin a × Fin a) (Fin a × Fin a) (ResidueField C.R) :=
    Matrix.of fun p q => (ρ ⟨g q, hg q⟩).val p.1 p.2
  have hM : (kap C).mapMatrix M = Matrix.of fun (p q : Fin a × Fin a) => (ρb (g q)).val p.1 p.2 := by
    ext p q
    exact congrArg (fun u : GL (Fin a) (kl l) => u.val p.1 p.2) (hρ ⟨g q, hg q⟩)
  have hdet : IsUnit M.det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [← hM, ← RingHom.map_det, e, map_zero] at this
    exact not_isUnit_zero this
  refine eq_top_iff.2 fun X _ => ?_
  have h1 : M *ᵥ (M⁻¹ *ᵥ (fun p => X p.1 p.2)) = fun p => X p.1 p.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h2 : X = ∑ q, (M⁻¹ *ᵥ (fun p => X p.1 p.2)) q • (ρ ⟨g q, hg q⟩).val := by
    ext j k
    have := congrFun h1 (j, k)
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at this
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [h2]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem span_lift (T : CompleteNoetherianLocalAlgebra E) {H₀ : Subgroup G} {ρ : Rep a T.R} {ρb : Rep a (kl l)} (ha : 0 < a)
    (hl : IsLift E H₀ ρb (maximalIdeal T.R) ρ) (hI : Irr H₀ ρb) :
    Submodule.span (ResidueField T.R) ((fun g => (ρ g).val.map (residue T.R)) '' (H₀ : Set G)) = ⊤ := by
  let τ : H₀ →* GL (Fin a) (ResidueField T.R) :=
    MonoidHom.mk' (fun g => Matrix.GeneralLinearGroup.map (residue T.R) (ρ g)) fun x y => by
      show Matrix.GeneralLinearGroup.map _ (ρ (x * y : G)) = _
      rw [hl.hom _ x.2 _ y.2, map_mul]
  have hρ : ∀ g : H₀, Matrix.GeneralLinearGroup.map (kap T) (τ g) = ρb g := fun g => by
    refine Units.ext (Matrix.ext fun i j => ?_)
    obtain ⟨o, h1, h2⟩ := hl.red g g.2 i j
    have h3 : rr T ((ρ g).val i j - algebraMap _ _ o) = 0 := by
      have : (ρ g).val i j - algebraMap _ _ o ∈ RingHom.ker (rr T) := by rw [ker_residueMap]; exact h1
      exact this
    rw [map_sub, residueMap_algebraMap₃, h2, sub_eq_zero] at h3
    show kap T (residue T.R ((ρ g).val i j)) = _
    rw [kap_res, h3]
  have hH : IsHom H₀ ρb := fun x hx y hy => by
    rw [← hρ ⟨x, hx⟩, ← hρ ⟨y, hy⟩, ← map_mul, ← map_mul, ← hρ ⟨x * y, H₀.mul_mem hx hy⟩]
    rfl
  have := span_res T ha hH hI τ hρ
  rw [eq_top_iff, ← this]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨g, g.2, rfl⟩

end LocalGlobalTorsion.T.QuotientInclusionSum
end
section

open Matrix IsLocalRing
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A

namespace LocalGlobalTorsion.T
namespace QuotientInclusionSum

theorem jointly_surjective_of_span_eq_top (H : Subgroup G) {A : Type} [CommRing A] {a : ℕ} (ρ₁ ρ₂ : Rep a A)
    (h : Submodule.span A ((fun g => (((ρ₁ g).val : SquareMatrix A a), ((ρ₂ g).val : SquareMatrix A a))) '' (H : Set G)) = ⊤) :
    Srj H ρ₁ ρ₂ := by
  intro M₁ M₂
  have hm : ((M₁, M₂) : SquareMatrix A a × SquareMatrix A a) ∈
      Submodule.span A ((fun g => (((ρ₁ g).val : SquareMatrix A a), ((ρ₂ g).val : SquareMatrix A a))) '' (H : Set G)) :=
    h ▸ Submodule.mem_top
  obtain ⟨y, hy, e⟩ := (Finsupp.mem_span_image_iff_linearCombination A).1 hm
  refine ⟨y, fun g hg => (Finsupp.mem_supported A y).1 hy hg, ?_, ?_⟩
  · have := congrArg Prod.fst e
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.fst_sum] using this
  · have := congrArg Prod.snd e
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Prod.snd_sum] using this

end QuotientInclusionSum

open QuotientInclusionSum in
theorem QuotientInclusionSum.surjectiveOfResidualTraceNe_holds : SurjectiveOfResidualTraceNe := by
  intro l _ E T a H H₀ ρ₁ ρ₂ ρb₁ ρb₂ fd hH h₁ h₂ l₁ l₂ i₁ i₂ ⟨g₀, hg₀, hu⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · intro M₁ M₂
    exact ⟨0, by simp, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine jointly_surjective_of_span_eq_top H ρ₁ ρ₂ (nakayama_span_eq_top_of_residue_span _ ?_)
  obtain ⟨P, hP⟩ : ∃ P, P = (fun g => (((ρ₁ g).val : SquareMatrix T.R a), ((ρ₂ g).val : SquareMatrix T.R a))) '' (H : Set G) :=
    ⟨_, rfl⟩
  rw [← hP]
  obtain ⟨W, hW⟩ : ∃ W, W = Submodule.span (ResidueField T.R) (residuePair T.R a '' P) := ⟨_, rfl⟩
  rw [← hW]
  have hmem : ∀ g ∈ H, (((ρ₁ g).val.map (residue T.R) : SquareMatrix _ a), ((ρ₂ g).val.map (residue T.R) : SquareMatrix _ a)) ∈ W :=
    fun g hg => by
      rw [hW]
      exact Submodule.subset_span ⟨((ρ₁ g).val, (ρ₂ g).val), by rw [hP]; exact ⟨g, hg, rfl⟩, rfl⟩
  have hPm : ∀ p ∈ residuePair T.R a '' P, ∀ q ∈ residuePair T.R a '' P, p * q ∈ residuePair T.R a '' P := by
    subst hP
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨g', hg', rfl⟩, rfl⟩
    refine ⟨_, ⟨g * g', H.mul_mem hg hg', rfl⟩, ?_⟩
    simp only [residuePair, h₁ g hg g' hg', h₂ g hg g' hg', Units.val_mul, Prod.mk_mul_mk, Matrix.map_mul]
  have hWW : W * W ≤ W := by
    rw [hW, Submodule.span_mul_span]
    exact Submodule.span_mono (Set.mul_subset_iff.2 hPm)
  have hm : ∀ p ∈ W, ∀ q ∈ W, p * q ∈ W := fun p hp q hq => hWW (Submodule.mul_mem_mul hp hq)
  have hf : W.map (LinearMap.fst (ResidueField T.R) (SquareMatrix _ a) (SquareMatrix _ a)) = ⊤ := by
    rw [hW, Submodule.map_span, eq_top_iff, ← span_lift T ha l₁ i₁]
    refine Submodule.span_mono ?_
    subst hP
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, ⟨g, hH hg, rfl⟩, rfl⟩, rfl⟩
  have hs : W.map (LinearMap.snd (ResidueField T.R) (SquareMatrix _ a) (SquareMatrix _ a)) = ⊤ := by
    rw [hW, Submodule.map_span, eq_top_iff, ← span_lift T ha l₂ i₂]
    refine Submodule.span_mono ?_
    subst hP
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, ⟨g, hH hg, rfl⟩, rfl⟩, rfl⟩
  have s₁ : ∀ x, ∃ y, (x, y) ∈ W := fun x => by
    obtain ⟨p, hp, e⟩ := Submodule.mem_map.1 (hf ▸ Submodule.mem_top :
      x ∈ W.map (LinearMap.fst (ResidueField T.R) (SquareMatrix _ a) (SquareMatrix _ a)))
    exact ⟨p.2, by rw [← e]; exact hp⟩
  have s₂ : ∀ y, ∃ x, (x, y) ∈ W := fun y => by
    obtain ⟨p, hp, e⟩ := Submodule.mem_map.1 (hs ▸ Submodule.mem_top :
      y ∈ W.map (LinearMap.snd (ResidueField T.R) (SquareMatrix _ a) (SquareMatrix _ a)))
    exact ⟨p.1, by rw [← e]; exact hp⟩
  have htr : ∀ M : Matrix (Fin a) (Fin a) T.R, (M.map (residue T.R)).trace = residue T.R M.trace := fun M =>
    (AddMonoidHom.map_trace (residue T.R).toAddMonoidHom M).symm
  refine goursat W hm s₁ s₂ (hmem g₀ hg₀) fun e => ?_
  rw [htr, htr] at e
  refine (hu.map (residue T.R)).ne_zero ?_
  rw [map_sub, e, sub_self]

end LocalGlobalTorsion.T
end
