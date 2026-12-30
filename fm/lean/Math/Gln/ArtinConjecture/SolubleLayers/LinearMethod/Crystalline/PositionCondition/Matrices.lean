import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.PluckerVectors
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.Separation

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Module

variable {Λ R k V Y σ ι κ m N n 𝒥 : Type} [CommRing Λ] [CommRing R] [Field k] [AddCommGroup V] [Module k V] [AddCommGroup Y] [Module k Y]
  [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype m] [Fintype N] [DecidableEq N]
  [Fintype n] [DecidableEq n] [Fintype 𝒥]

variable (σ) in
structure Enough (loc : V →ₗ[k] Y) (co : 𝒥 → V →ₗ[k] n → k) : Prop where
  rank : finrank k V + Fintype.card σ = finrank k Y + Fintype.card n
  onto : Surjective loc
  form : ∀ φ : Dual k Y [⋀^σ]→ₗ[k] k, (∀ J, (∀ h, co J h = 0 → loc h = 0 → h = 0) →
    ∀ α : σ → Dual k Y, (∀ i h, co J h = 0 → α i (loc h) = 0) → φ α = 0) → φ = 0

theorem exists_coords {Ω : Type} (U : Submodule k (Ω → k)) [FiniteDimensional k U] :
    ∃ e : Fin (finrank k U) → Ω, (∀ y ∈ U, y ∘ e = 0 → y = 0) ∧ ∀ c, ∃ y ∈ U, y ∘ e = c := by
  obtain ⟨e, he⟩ := indep_iff.1 ((finBasis k U).linearIndependent.map' _ U.ker_subtype)
  have i := LinearMap.injective_of_linearIndependent (f := LinearMap.funLeft k k e ∘ₗ U.subtype) (finBasis k U).span_eq (indep_iff.2 ⟨id, he⟩)
  exact ⟨e, fun y m z => congrArg Subtype.val (@i ⟨y, m⟩ 0 z), fun c =>
    let ⟨y, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 i c; ⟨y, y.2, h⟩⟩

variable (κ) in
def blk (c : σ → ι → R) : Matrix (κ ⊕ ι) (κ ⊕ σ) R := fromBlocks 1 0 0 (of c)ᵀ

theorem det_blk (T : Matrix (κ ⊕ σ) (κ ⊕ ι) R) (c : σ → ι → R) :
    ∑ I, (T * blk κ fun k => Pi.single (I k) (1 : R)).det * pl c I = (Fintype.card σ).factorial * (T * blk κ c).det := by
  let F : (ι → R) [⋀^σ]→ₗ[R] R := .compLinearMap ⟨(detRowAlternating (R := R)).toMultilinearMap.currySum fun a i => T i (.inl a),
    fun v i j e n => detRowAlternating.map_eq_zero_of_eq (Sum.elim _ v) (i := .inr i) (j := .inr j) e (by simpa)⟩ T.toCols₂.mulVecLin
  have : ∀ c, (T * blk κ c).det = F c := fun c => by
    rw [← det_transpose]; refine congrArg det ?_
    ext (a | a) i <;> simp [blk, Matrix.mul_apply, one_apply, mulVec, dotProduct]
  simp only [this, alt_expand]

def form (δ : 𝒥 → (σ → ι) → Λ) (ψ : Λ →+* R) (c : σ → ι → R) (J : 𝒥) : R := ∑ I, ψ (δ J I) * pl c I

variable (D : Matrix m N Λ) (L : Matrix ι N Λ) (S : 𝒥 → Matrix n N Λ)

def IsMatrixSelmerVector (ψ : Λ →+* R) (c : σ → ι → R) (x : N → R) : Prop := D.map ψ *ᵥ x = 0 ∧ L.map ψ *ᵥ x ∈ Submodule.span R (.range c)

structure IsForm (δ : 𝒥 → (σ → ι) → Λ) (f : Λ) (ψ : Λ →+* R) : Prop where
  minors : ∀ c (x : n → _), (∀ i, IsMatrixSelmerVector D L ψ c (x i)) → ∃ u, ∀ J, (of fun i j => ((S J).map ψ *ᵥ x j) i).det = u * form δ ψ c J
  acyclic : ∀ c J x, IsUnit (form δ ψ c J) → IsMatrixSelmerVector D L ψ c x → (S J).map ψ *ᵥ x = 0 → x = 0
  full : Injective ψ → Fintype.card ι = 2 * Fintype.card σ → ∀ F : (N → R) →ₗ[R] σ ⊕ n → R, (∀ t, ∃ x, D.map ψ *ᵥ x = 0 ∧ F x = t) →
    ∀ {R' : Type} [CommRing R'] (ψ : Λ →+* R'), IsUnit (ψ f) → (∀ c, ∃ x, D.map ψ *ᵥ x = 0 ∧ L.map ψ *ᵥ x = c) ∧
      ∀ c, ∃ (u : _) (x : n → _), (∀ i, IsMatrixSelmerVector D L ψ c (x i)) ∧ ∀ J, form δ ψ c J = u * (of fun i j => ((S J).map ψ *ᵥ x j) i).det

theorem exists_form [CharZero k] (φ : Λ →+* k) (h : Enough σ ((L.map φ).mulVecLin ∘ₗ (LinearMap.ker (D.map φ).mulVecLin).subtype)
    fun J => ((S J).map φ).mulVecLin ∘ₗ Submodule.subtype _) : ∃ (δ : 𝒥 → (σ → ι) → Λ) (f f' : Λ) (Ψ : Matrix (σ → ι) 𝒥 Λ), φ f ≠ 0 ∧ φ f' ≠ 0 ∧
      ∀ {R : Type} [CommRing R] (ψ : Λ →+* R), (∀ c, Ψ.map ψ *ᵥ form δ ψ c = ψ f' • pl c) ∧ (IsUnit (ψ f) → IsForm D L S δ f ψ) := by
  obtain ⟨κ, _, _, e, P, inj, sur⟩ : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (_ : κ ⊕ σ ≃ n) (P : Matrix κ N Λ),
      (∀ x, D.map φ *ᵥ x = 0 ∧ L.map φ *ᵥ x = 0 → P.map φ *ᵥ x = 0 → x = 0) ∧ ∀ c, ∃ x, (D.map φ *ᵥ x = 0 ∧ L.map φ *ᵥ x = 0) ∧ P.map φ *ᵥ x = c := by
    obtain ⟨e, he⟩ := exists_coords (LinearMap.ker (D.map φ).mulVecLin ⊓ LinearMap.ker (L.map φ).mulVecLin)
    have r := finrank_cut (LinearMap.ker (D.map φ).mulVecLin) (L.map φ).mulVecLin
    have o := LinearMap.range_eq_top.2 h.onto
    rw [LinearMap.range_comp, Submodule.range_subtype] at o
    rw [o, finrank_top] at r
    refine ⟨Fin _, inferInstance, inferInstance, Fintype.equivOfCardEq ?_, (1 : Matrix N N Λ).submatrix e id, ?_⟩
    · have := h.rank; rw [Fintype.card_sum, Fintype.card_fin]; omega
    have : ∀ x, ((1 : Matrix N N Λ).submatrix e id).map φ *ᵥ x = x ∘ e := fun x => by ext; simp [mulVec, dotProduct, one_apply]
    simp only [this]; exact he
  obtain ⟨f, M, f0, hM⟩ := exists_solve φ D (fromRows P L) fun x d z => inj x ⟨d, congr($z ∘ .inr)⟩ congr($z ∘ .inl)
  obtain ⟨T, hT⟩ : ∃ T : 𝒥 → Matrix (κ ⊕ σ) (κ ⊕ ι) Λ, ∀ {R : Type} [CommRing R] (ψ : Λ →+* R) J v,
      (T J).map ψ *ᵥ v = ((S J).map ψ *ᵥ M.map ψ *ᵥ v) ∘ e := ⟨fun J => (S J * M).submatrix e id, fun ψ J v => by rw [mulVec_mulVec, ← Matrix.map_mul]; rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝒥 → (σ → ι) → Λ, ∀ {R : Type} [CommRing R] (ψ : Λ →+* R) J I,
      ψ (δ J I) = ((T J).map ψ * blk κ fun k => Pi.single (I k) (1 : R)).det :=
    ⟨fun J I => (T J * blk κ fun k => Pi.single (I k) (1 : Λ)).det, fun ψ J I => by
      rw [ψ.map_det, ψ.mapMatrix_apply, Matrix.map_mul]; congr 2; ext (_ | _) (_ | _) <;> simp [blk, one_apply, Pi.single_apply]⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (σ → ι) (σ → ι) Λ, ∀ {R : Type} [CommRing R] (ψ : Λ →+* R) Z, B.map ψ *ᵥ Z = 0 ↔
      ∀ J, ∑ I, pl (fun k => Pi.single (I k) 1) J * Z I = (Fintype.card σ).factorial * Z J :=
    ⟨of fun J I => pl (fun k => Pi.single (I k) 1) J - if I = J then (Fintype.card σ).factorial else 0, fun ψ Z => funext_iff.trans
      (forall_congr' fun J => by simp [mulVec, dotProduct, sub_mul, sub_eq_zero, map_plucker₂, apply_ite ψ, Pi.apply_single fun _ => ψ])⟩
  obtain ⟨f', Ψ, f1, hΨ⟩ := exists_solve φ B (of δ) fun Z b z => by
    let co : Dual k (ι → k) →ₗ[k] ι → k := .pi fun i => .applyₗ (Pi.single i 1)
    have := h.form ((dotProductBilin k k Z).compAlternatingMap (plA.compLinearMap co)) fun J i α a => by
      have ex : ∀ v, (T J).map φ *ᵥ v = 0 → ∃ x, D.map φ *ᵥ x = 0 ∧ (S J).map φ *ᵥ x = 0 ∧ (fromRows P L).map φ *ᵥ x = v := fun v t => by
        obtain ⟨⟨x, d : _ *ᵥ _ = 0⟩, l : _ *ᵥ x = _⟩ := h.onto (v ∘ .inr)
        obtain ⟨y, hy⟩ := sur (v ∘ .inl - P.map φ *ᵥ x)
        obtain ⟨x, d, rfl⟩ : ∃ x, D.map φ *ᵥ x = 0 ∧ (fromRows P L).map φ *ᵥ x = v :=
          ⟨x + y, by rw [fromRows_map, fromRows_mulVec]; simp [mulVec_add, d, l, hy]⟩
        rw [hT, hM φ x d] at t
        exact ⟨x, d, funext fun i => by simpa [mulVec_smul, f0] using congrFun t (e.symm i), rfl⟩
      obtain ⟨g, X, g0, hX⟩ := exists_leftInv (.id k) ((T J).map φ).toCols₁ fun v t => by
        obtain ⟨x, d, s, q⟩ := ex (Sum.elim v 0) (by rw [← fromCols_toCols (Matrix.map _ _), fromCols_mulVec_sumElim]; simpa using t)
        obtain rfl : x = 0 := congrArg Subtype.val (i ⟨x, d⟩ s congr($q ∘ .inr))
        simpa using congr($q.symm ∘ .inl)
      have : ∀ l, α l ∘ₗ LinearMap.funLeft k k Sum.inr ∈ LinearMap.range ((T J).map φ).mulVecLin.dualMap := fun l => by
        rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
        intro v t; obtain ⟨x, d, s, rfl⟩ := ex v t; exact a l ⟨x, d⟩ s
      choose β hβ using this
      obtain ⟨X', hX'⟩ : ∃ X' : Matrix σ _ k, X' * (T J).map φ = fromCols 0 (of fun l => co (α l)) := ⟨LinearMap.toMatrix' (.pi β), by
        rw [← LinearMap.toMatrix'_toLin' (Matrix.map _ _), ← LinearMap.toMatrix'_comp, LinearMap.pi_comp, show (fun l => β l ∘ₗ toLin' _) = _ from funext hβ]
        ext l (i | i)
        · exact (congrArg (α l) (by ext; simp)).trans (α l).map_zero
        · exact congrArg (α l) (by ext; simp [Pi.single_apply])⟩
      have key : ∀ I, g ^ Fintype.card κ * pl (fun l => co (α l)) I = (fromRows X X').det * φ (δ J I) := fun I => by
        rw [hδ, ← det_mul, ← Matrix.mul_assoc, fromRows_mul, hX', ← fromCols_toCols (Matrix.map _ _), mul_fromCols, hX,
          fromRows_fromCols_eq_fromBlocks, blk, fromBlocks_multiply]
        simp [pl]; left; rw [← det_transpose]; congr 1; ext; simp [Matrix.mul_apply, Pi.single_apply]
      refine mul_left_cancel₀ (pow_ne_zero (a := g) (Fintype.card κ) g0) (.trans (b := (fromRows X X').det * ((of δ).map φ *ᵥ Z) J) ?_ (by simp [z]))
      simp [mulVec, dotProduct, Finset.mul_sum, mul_comm (Z _), ← mul_assoc, key]
    ext J
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Fintype.card σ).factorial_ne_zero) ?_
    rw [← (hB φ Z).1 b, Pi.zero_apply, mul_zero]
    refine .trans (Finset.sum_congr rfl fun I _ => (mul_comm _ _).trans (congrArg (Z I * det ·) ?_)) congr($this fun l => .proj (J l))
    rfl
  refine ⟨δ, f * (Fintype.card σ).factorial, f', Ψ, by simp [f0, Nat.factorial_ne_zero], f1, fun {R} _ ψ =>
    ⟨fun c => hΨ ψ _ ((hB ψ _).2 fun J => by simpa using alt_expand (y := c) ((LinearMap.proj J).compAlternatingMap plA)), fun u => ?_⟩⟩
  rw [map_mul, IsUnit.mul_iff, map_natCast] at u
  have fm : ∀ {R : Type} [CommRing R] (ψ : Λ →+* R) c J, form δ ψ c J = (Fintype.card σ).factorial * ((T J).map ψ * blk κ c).det :=
    fun ψ c J => by simp only [form, hδ, det_blk]
  have sel : ∀ (c : σ → _) x, IsMatrixSelmerVector D L ψ c x → ∃ t, M.map ψ *ᵥ blk κ c *ᵥ t = ψ f • x := fun c x s => by
    obtain ⟨t, e⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 s.2
    refine ⟨Sum.elim (P.map ψ *ᵥ x) t, .trans (congrArg _ ?_) (hM ψ x s.1)⟩
    simp [blk, fromBlocks_mulVec, fromRows_map, ← e, mulVec_transpose, vecMul_eq_sum]; rfl
  refine ⟨fun c x s => ?_, fun c J x un s z => ?_, fun inj card F sur R' _ ψ' u' => ?_⟩
  · choose t ht using fun i => sel c _ (s i)
    obtain ⟨v, hv⟩ := ((u.1.pow (Fintype.card (κ ⊕ σ))).mul u.2).exists_left_inv
    refine ⟨v * (of fun i j => t (e j) i).det, fun J => ?_⟩
    have : (T J).map ψ * blk κ c * (of fun i j => t (e j) i) = ψ f • (of fun i j => ((S J).map ψ *ᵥ x j) i).submatrix e e := by
      ext i j; change (((T J).map ψ * blk κ c) *ᵥ t (e j)) i = _
      rw [← mulVec_mulVec, hT, ht, mulVec_smul]; rfl
    have := congrArg det this
    rw [det_mul, det_smul, det_submatrix_equiv_self] at this
    rw [fm]; linear_combination -v * (Fintype.card σ).factorial * this - (of fun i j => ((S J).map ψ *ᵥ x j) i).det * hv
  · obtain ⟨t, ht⟩ := sel c x s
    rw [fm] at un
    obtain rfl : t = 0 := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right un))
      (by rw [← mulVec_mulVec, hT, ht, mulVec_smul, z]; simp)
    simpa [u.1.smul_eq_zero] using ht.symm
  have all : ∀ v, ∃ x, D.map ψ *ᵥ x = 0 ∧ (fromRows P L).map ψ *ᵥ x = v := by
    have s : ∀ t, ∃ x, D.map ψ *ᵥ x = 0 ∧ F (M.map ψ *ᵥ (fromRows P L).map ψ *ᵥ x) = t := fun t =>
      (sur (u.1.unit⁻¹.1 • t)).imp fun x h => ⟨h.1, by rw [hM ψ x h.1]; simp [h.2, smul_smul]⟩
    let i := LinearEquiv.funCongrLeft R R (Fintype.equivOfCardEq (α := σ ⊕ n) (β := κ ⊕ ι) (by simp [← Fintype.card_congr e]; omega))
    have := OrzechProperty.injective_of_surjective_of_injective i.toLinearMap (F ∘ₗ (M.map ψ).mulVecLin) i.injective fun t => ⟨_, (s t).choose_spec.2⟩
    exact fun v => (s (F (M.map ψ *ᵥ v))).imp fun x h => ⟨h.1, this h.2⟩
  have : D * M = 0 ∧ fromRows P L * M = diagonal fun _ => f := by
    constructor <;> refine map_injective inj (mulVec_injective (funext fun v => ?_)) <;> obtain ⟨x, d, rfl⟩ := all v <;>
      simp only [Matrix.map_mul, ← mulVec_mulVec, hM ψ x d, mulVec_smul, d] <;> simp [-mulVec_mulVec]
  have d : ∀ v, D.map ψ' *ᵥ M.map ψ' *ᵥ v = 0 := fun v => by rw [mulVec_mulVec, ← Matrix.map_mul, this.1]; simp
  have l : ∀ v, L.map ψ' *ᵥ M.map ψ' *ᵥ v = ψ' f • v ∘ .inr := fun v =>
    congrArg (· ∘ Sum.inr) (show (fromRows P L).map ψ' *ᵥ M.map ψ' *ᵥ v = ψ' f • v by rw [mulVec_mulVec, ← Matrix.map_mul, this.2]; simp)
  rw [map_mul, IsUnit.mul_iff] at u'
  refine ⟨fun c => ⟨_, d (Sum.elim 0 (u'.1.unit⁻¹.1 • c)), by rw [l]; simp [smul_smul]⟩, fun c =>
    ⟨(Fintype.card σ).factorial, fun i => M.map ψ' *ᵥ (blk κ c · (e.symm i)), fun i => ⟨d _, ?_⟩, fun J => ?_⟩⟩
  · rw [l]; refine Submodule.smul_mem _ _ ?_
    obtain a | a := e.symm i; exacts [zero_mem _, Submodule.subset_span ⟨a, rfl⟩]
  · rw [fm, ← det_submatrix_equiv_self e]; congr 2; ext i j
    exact (congrFun (hT ψ' J (blk κ c · j)) i).trans (by simp)

end ArtinSoluble.L.Crys.PositionCondition
