import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangeAtPoint
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blowup
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.B.T
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing
open LocusNewCoordinate
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k : ℕ}

def turnFac (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k e : ℕ) : 𝒰 O D.K (k + k + 1) :=
  (p : 𝒰 O D.K (k + k + 1)) ^ (e + 1) * tHat O k

theorem turnFac_notMem {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} (U : IsUnobstructed₃ 𝔶 S) {b : ℕ} (hb : b + 2 * D.b ≤ k) (e : ℕ) :
    turnFac O D k e ∉ (tied D b).locus 𝔶 S := by
  have h := U.at_of_std (tied_std (D := D) (k := k) (Or.inl hb : b + 2 * D.b ≤ k ∨ k < b))
  have ht := tied_prime U (Or.inl hb : b + 2 * D.b ≤ k ∨ k < b)
  refine ht.mul_notMem (fun m => ?_) (fun m => ?_)
  · exact (U.p_mem h).1 (ht.mem_of_pow_mem _ m)
  · obtain ⟨j, -, hj⟩ := ht.prod_mem_iff.1 m
    exact Set.notMem_empty _ ((U.t_mem h j).1 hj)

section Point
variable {S : D.K.Lev} {b₀ b₁ : ℕ} {σ : ℤ} {e : ℕ}
variable {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (ψ : Ser O (Option (WCo D k)) →ₐ[O] B) [IsLocalHom ψ]
  (hψJ : J₃ O k S b₀ σ e ≤ RingHom.ker ψ)

theorem flag_t (j : Fin (k + k + 1)) :
    ψ (flagHom O k ((uS O D.K (k + k + 1)).t j)) = ((blowupTautSolution O k).map ψ).t j :=
  congrArg (fun P : Sol D.K (k + k + 1) B => P.t j) (map_flagHom_uS_eq_frameSol (O := O) ψ)

theorem flag_turnFac :
    ψ (flagHom O k (turnFac O D k e)) = (p : B) ^ (e + 1) * ∏ j, ((blowupTautSolution O k).map ψ).t j := by
  simp only [turnFac, tHat, map_mul, map_pow, map_natCast, map_prod, flag_t]

include hψJ

theorem pt_tau : ψ (Ser.X O (some (.inr .tau))) = xU 0 k ((σ : B) * (p : B) ^ (e + 1)) ((blowupTautSolution O k).map ψ).t *
    (ψ (Ser.X O (some (.inr .beta))) - ψ (-Ser.X O none) * ψ (Ser.X O (some (.inr .tau)))) := by
  have h := hψJ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have ht (j : Fin (k + k + 1)) : ψ (incl O (WCo D k) (solutionInclusion O k ((uS O D.K (k + k + 1)).t j))) = ((blowupTautSolution O k).map ψ).t j := by
    simp [uS, blowupTautSolution, Sol.of, Loc.of, solutionInclusion_X_eq, incl_X]
  rw [RingHom.mem_ker] at h
  unfold aE mE zeta tHat βW τW at h
  simp only [map_sub, map_mul, map_pow, map_natCast, map_intCast, map_prod, incl_X, ht] at h
  rw [xU_zero_eq_mul_prod, map_neg]
  linear_combination h

theorem pt_turn (hsh : ∀ i : Fin (k + k + 1 + 1), b₁ ≤ i.1 → i.1 < b₁ + D.N →
      b₀ ≤ (exchangeIntervalsFin 0 k i).1 ∧ (exchangeIntervalsFin 0 k i).1 < b₀ + D.N ∧ (b₀ : ℤ) - (exchangeIntervalsFin 0 k i).1 = (b₁ : ℤ) - i.1)
    (f : 𝒰 O D.K (k + k + 1) →ₐ[O] B) (hs : sols O _ S ≤ RingHom.ker f)
    (hf : (uS O D.K (k + k + 1)).toLoc.map f =
      turnLoc ((σ : B) * (p : B) ^ (e + 1)) ((uS O D.K (k + k + 1)).toLoc.map (ψ.comp (flagHom O k))))
    {x : 𝒰 O D.K (k + k + 1)} (hx : x ∈ (blk D b₁).all O _ S) :
    (σ : B) * (ψ (flagHom O k (turnFac O D k e)) * f x) = 0 := by
  have hψ : (wAll O k S b₀).map (incl O (WCo D k)) ≤ RingHom.ker ψ := le_sup_left.trans hψJ
  have hb := pt_blk ψ hψ
  set ζ : B := (σ : B) * (p : B) ^ (e + 1) with hζ
  have hQ : (uS O D.K (k + k + 1)).toLoc.map (ψ.comp (flagHom O k)) =
      (frameSol (frameMat k (ψ (-Ser.X O none))) ((blowupTautSolution O k).map ψ)).toLoc :=
    congrArg Sol.toLoc (map_flagHom_uS_eq_frameSol (O := O) ψ)
  rw [hQ] at hf
  have key : (blk D b₁).all O _ S ≤ Ideal.comap f (LinearMap.ker (LinearMap.mulLeft B (xU 0 k ζ ((blowupTautSolution O k).map ψ).t))) := by
    refine sup_le (fun y hy => ?_) ?_
    · show xU 0 k ζ ((blowupTautSolution O k).map ψ).t * f y = 0
      rw [show f y = 0 from hs hy, mul_zero]
    · rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal, hf]
      refine Ideal.span_le.2 fun r hr => ?_
      show xU 0 k ζ ((blowupTautSolution O k).map ψ).t * r = 0
      refine eqn_turn (pt_isSol ψ hψ) hb _ ζ (fun v hv g i l hi hl => ?_) hsh r hr
      exact rel_frame hv (tri_of_blk hb v g) (pt_X ψ hψ ⟨v, hv⟩ g) (pt_V ψ hψ ⟨v, hv⟩ g) (pt_tau ψ hψJ) hi hl
  have := key hx
  change xU 0 k ζ ((blowupTautSolution O k).map ψ).t * f x = 0 at this
  rw [xU_zero_eq_mul_prod, hζ] at this
  rw [flag_turnFac]
  linear_combination this

end Point

theorem wTurn_holds
    (hM : ∀ e, (uS O D.K (k + k + 1)).map (turn O D _ e) =
      (uS O D.K (k + k + 1)).turn D ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)))
    (hB : ∀ e, Function.Bijective (turn O D (k + k + 1) e))
    (hS : ∀ (S : D.K.Lev) e, (sols O (k + k + 1) S).comap (turn O D _ e) = sols O _ S)
    (hT : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b, b + 2 * D.b ≤ k → ∀ e,
      ((tied D b).locus 𝔶 S).comap (turn O D _ e) = (tied D b).locus 𝔶 S)
    (hC : WClosedHead O D k) : WTurnHead O D k := by
  intro 𝔶 S U b hb e
  have hb' : k + 1 + b + 2 * D.b ≤ k ∨ k < k + 1 + b := Or.inr (by omega)
  have ht := tied_prime U (Or.inl hb : b + 2 * D.b ≤ k ∨ k < b)
  have ht' := tied_prime U hb'
  have te := tied_eq_k (O := O) (𝔶 := 𝔶) (S := S) hb
  obtain ⟨-, -, c⟩ := hC S b hb
  have hk : 0 + 2 * k + 1 ≤ k + k + 1 := by omega
  have hN : D.N = 2 * D.b + 1 := rfl
  have hloc : (uS O D.K (k + k + 1)).toLoc.map (turn O D _ e) =
      turnLoc ((p : 𝒰 O D.K (k + k + 1)) ^ (e + 1)) (uS O D.K (k + k + 1)).toLoc := congrArg Sol.toLoc (hM e)
  constructor
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [← sat_blk_tied U hb', mem_sat ht'] at hr
    obtain ⟨w, hw, hwr⟩ := hr
    rw [Ideal.mem_comap, Ideal.mem_comap, mem_sat (centre'_prime ht)]
    refine ⟨flagHom O k (turnFac O D k e * turn O D _ e w), fun h => ?_, ?_⟩
    · have : turnFac O D k e * turn O D _ e w ∈ (tied D b).locus 𝔶 S := by rw [← comap_centre'_flag b]; exact h
      refine (ht.mem_or_mem this).elim (turnFac_notMem U hb e) fun h' => hw ?_
      rw [te, ← hT 𝔶 S U b hb e]; exact h'
    · rw [← map_mul, mul_assoc, ← map_mul (turn O D _ e)]
      refine (c e).1 _ fun B _ _ _ ψ _ hψ => ?_
      have hsols : sols O _ S ≤ RingHom.ker ((ψ.comp (flagHom O k)).comp (turn O D _ e)) := fun y hy => by
        rw [← hS S e] at hy
        exact blk_all_le_ker_flag (O := O) ψ hψ (Ideal.mem_sup_left hy)
      have := pt_turn (b₁ := k + 1 + b) ψ hψ (fun i h₁ h₂ => by have := exchange_val_cases hk i; omega)
        ((ψ.comp (flagHom O k)).comp (turn O D _ e)) hsols (by
          have := congrArg (fun P : Loc D.K (k + k + 1) _ => P.map (ψ.comp (flagHom O k) : _ →+* B)) hloc
          rw [turnLoc_map, map_pow, map_natCast] at this
          rw [Int.cast_one, one_mul]
          exact this) hwr
      rw [Int.cast_one, one_mul] at this
      rw [map_mul, map_mul]
      exact this
  · intro r hr
    rw [Ideal.mem_comap, ← sat_blk_tied U (Or.inl hb : b + 2 * D.b ≤ k ∨ k < b), mem_sat ht] at hr
    obtain ⟨w, hw, hwr⟩ := hr
    obtain ⟨w, rfl⟩ := (hB e).2 w
    rw [← map_mul] at hwr
    rw [Ideal.mem_comap, mem_sat (centre'_prime ht')]
    refine ⟨flagHom O k (turnFac O D k e * w), fun h => ?_, ?_⟩
    · have : turnFac O D k e * w ∈ (tied D b).locus 𝔶 S := by rw [← te, ← comap_centre'_flag (k + 1 + b)]; exact h
      refine (ht.mem_or_mem this).elim (turnFac_notMem U hb e) fun h' => hw ?_
      rw [← hT 𝔶 S U b hb e] at h'; exact h'
    · rw [← map_mul, mul_assoc]
      refine (c e).2 _ fun B _ _ _ ψ _ hψ => ?_
      let τ := AlgEquiv.ofBijective (turn O D (k + k + 1) e) (hB e)
      let f : 𝒰 O D.K (k + k + 1) →ₐ[O] B := (ψ.comp (flagHom O k)).comp τ.symm.toAlgHom
      have hf (y) : f (turn O D _ e y) = ψ (flagHom O k y) :=
        congrArg (ψ.comp (flagHom O k)) (τ.symm_apply_apply y)
      have hsols : sols O _ S ≤ RingHom.ker f := fun y hy => by
        obtain ⟨y, rfl⟩ := (hB e).2 y
        have hy' : y ∈ sols O _ S := by rw [← hS S e]; exact hy
        rw [RingHom.mem_ker, hf]
        exact blk_all_le_ker_flag (O := O) ψ hψ (Ideal.mem_sup_left hy')
      have := pt_turn (b₁ := b) ψ hψ (fun i h₁ h₂ => by have := exchange_val_cases hk i; omega) f hsols (by
          have := congrArg (fun P : Loc D.K (k + k + 1) _ => P.map (f : _ →+* B)) hloc
          rw [turnLoc_map, map_pow, map_natCast] at this
          rw [Int.cast_neg, Int.cast_one, neg_one_mul]
          have e1 : ((uS O D.K (k + k + 1)).toLoc.map (turn O D _ e)).map (f : _ →+* B) =
              (uS O D.K (k + k + 1)).toLoc.map (ψ.comp (flagHom O k)) :=
            show (uS O D.K (k + k + 1)).toLoc.map (fun y => f (turn O D _ e y)) = _ by rw [funext hf]; rfl
          rw [← e1, this, turnLoc_neg]
          rfl) hwr
      rw [hf] at this
      rw [map_mul, map_mul]
      simpa using this

end ArtinAllFieldsProofs.TwoFlagLocus.B.T
