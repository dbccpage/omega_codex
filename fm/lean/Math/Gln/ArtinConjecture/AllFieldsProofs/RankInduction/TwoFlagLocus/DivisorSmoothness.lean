import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.TangentLifting
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.DominanceHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient
open scoped Classical

namespace DivisorGermSmooth
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {k b : ℕ} {S : D.K.Lev}
  {𝔶 : Ideal (𝒰 O D.K (k + k + 1))}

theorem std_blk {n : ℕ} (b : ℕ) : (RankInduction₂.blk D b).Std n b := ⟨fun _ _ _ => rfl, fun _ hv => absurd hv (Set.notMem_empty _)⟩
theorem std_tied (h : b + 2 * D.b ≤ k) : (tied D b).Std (k + k + 1) b :=
  ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by ring⟩, id, Or.inl (by omega)⟩⟩
theorem std_tied' : (tied D (k + 1 + b)).Std (k + k + 1) (k + 1 + b) :=
  ⟨fun _ _ _ => rfl, fun _ hv => ⟨hv, ⟨k, by ring⟩, id, Or.inr (by omega)⟩⟩

theorem blk_le_tied {n : ℕ} {R : Type} [CommRing R] [Algebra O R] (b : ℕ) (P : Loc D.K n R) :
    (RankInduction₂.blk D b).ideal O P ≤ (tied D b).ideal O P := by
  apply Ideal.span_mono
  intro r hr
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h hw hI => exact .wt v g i h hw hI
  | zero j hj => exact .zero j hj
  | cut v g i k h => exact .cut v g i k h
  | half v g i k hv _ => exact absurd hv (Set.notMem_empty _)
  | tie v g i k hv => exact absurd hv (Set.notMem_empty _)
  | modp a h hu => exact .modp a h hu

section
variable (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ k) {b₀ : ℕ} (h₀ : b₀ = b ∨ b₀ = k + 1 + b)
include U h h₀

omit U in
theorem tied_eq' : (tied D b₀).locus 𝔶 S = (tied D b).locus 𝔶 S := by
  rcases h₀ with rfl | rfl
  · rfl
  · have := (tied_eq (𝔶 := 𝔶) (S := S) (b := b) (j := 0) ⟨k, by ring⟩ (by omega)).1
    rwa [show (k + k + 1) / 2 = k by omega] at this

theorem locus_le {𝔮 : Ideal (𝒰 O D.K (k + k + 1))} (q : 𝔮.IsPrime) (l : (RankInduction₂.blk D b₀).all O _ S ≤ 𝔮) (l' : 𝔮 ≤ (tied D b).locus 𝔶 S) :
    (RankInduction₂.blk D b₀).locus 𝔶 S ≤ 𝔮 := by
  have Nt := U.nice (U.at_of_std (std_tied h))
  have At : (tied D b₀).At 𝔶 := by
    rcases h₀ with rfl | rfl
    exacts [U.at_of_std (std_tied h), U.at_of_std std_tied']
  have le : (RankInduction₂.blk D b₀).locus 𝔶 S ≤ (tied D b).locus 𝔶 S :=
    (locus_mono (blk_le_tied b₀ _) le_rfl U U (std_blk b₀).valid At).trans (tied_eq' h h₀).le
  rw [← U.sat_eq (U.at_of_std (std_blk b₀)) ⟨Nt.prime, le, Nt.le, Nt.avoids⟩]
  exact sat_le q l l'

theorem frame (HR : WRepHead O D k) {a : Ser O (WCo D k)} (r : RegAt (wAll O k S b₀ ⊔ Ideal.span {a}) (centre O k 𝔶 S b₀))
    {𝔠 : Ideal (𝒰 O D.K (k + k + 1))} (s : sols O _ S ≤ 𝔠)
    (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] [IsDomain B] (ψ₀ : Ser O (WCo D k) →ₐ[O] B) [IsLocalHom ψ₀],
      RingHom.ker ψ₀ = sat (wAll O k S b₀ ⊔ Ideal.span {a}) (centre O k 𝔶 S b₀) →
      WPt k S ((uS O D.K (k + k + 1)).map (ψ₀.comp (solutionInclusion O k))) (ψ₀ (βW O k)) (ψ₀ (τW O k))
        (fun v g => .of fun i l => ψ₀ (Ser.X O (.inr (.b v g i l)))) → ψ₀ a = 0 →
      (RankInduction₂.blk D b₀).all O _ S ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)) → RingHom.ker (ψ₀.comp (solutionInclusion O k)) ≤ (tied D b).locus 𝔶 S →
      𝔠 ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)) ∧ ∀ d ∈ Tan (ψ₀.comp (solutionInclusion O k)) 𝔠,
        ∃ ψ : Ser O (WCo D k) →ₐ[O] DualNumber B, ∃ u ≠ 0, (∀ x, (ψ x).fst = ψ₀ x) ∧ wAll O k S b₀ ⊔ Ideal.span {a} ≤ RingHom.ker ψ ∧
          ∀ x, (ψ (solutionInclusion O k x)).snd = u * d x) :
    DomSmooth O D k (wAll O k S b₀ ⊔ Ideal.span {a}) (centre O k 𝔶 S b₀) 𝔠 := by
  obtain ⟨no, rep⟩ := HR 𝔶 S U b b₀ h h₀
  have q := r.isPrime_sat
  have pc : (centre O k 𝔶 S b₀).IsPrime := r.1
  have l1 := le_sat (J := wAll O k S b₀ ⊔ Ideal.span {a}) pc
  have l2 := sat_le pc (le_of_regAt r) le_rfl
  have n1 : IsNoetherianRing (Ser O (WCo D k) ⧸ (wAll O k S b₀ ⊔ Ideal.span {a})) := FlaggedLoci.noeth le_sup_left no
  have n2 : IsNoetherianRing (𝒰 O D.K (k + k + 1) ⧸ 𝔠) := FlaggedLoci.noeth s inferInstance
  have hp : (p : Ser O (WCo D k)) ∉ centre O k 𝔶 S b₀ := by
    rw [centre, Ideal.mem_comap, map_natCast, tied_eq' h h₀]
    exact fun m => (U.p_mem (U.at_of_std (std_tied h))).1 m
  unfold DomSmooth
  generalize hQ : sat (wAll O k S b₀ ⊔ Ideal.span {a}) (centre O k 𝔶 S b₀) = Q at H q l1 l2
  have n3 := FlaggedLoci.noeth l1 n1
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have := FlaggedLoci.local_mk (O := O) Q
  have := Rep.local_comp (mkₐ O Q) (solutionInclusion O k)
  have kq : RingHom.ker (mkₐ O Q) = Q := Ideal.mk_ker
  have W := rep (Ser O (WCo D k) ⧸ Q) (mkₐ O Q) (by rw [kq]; exact le_sup_left.trans (le_sup_left.trans l1))
  rw [← sol_comp] at W
  obtain ⟨c, t⟩ := H (Ser O (WCo D k) ⧸ Q) (mkₐ O Q) kq W
    (eq_zero_iff_mem.2 (l1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))))
    (sup_le ((sols_le_ker _).2 W.sol) fun x m => eq_zero_iff_mem.2 (l1 (Ideal.mem_sup_left (Ideal.mem_sup_right (by
      rw [← map_solutionInclusion_universal, Sol.map_toLoc, ← Cond.map_ideal]; exact Ideal.mem_map_of_mem _ m)))))
    (fun x m => by
      have : solutionInclusion O k x ∈ centre O k 𝔶 S b₀ := l2 (eq_zero_iff_mem.1 m)
      rwa [centre, Ideal.mem_comap, restr_incl, tied_eq' h h₀] at this)
  subst hQ
  exact smoothAt_saturation_of_dualNumber_lift r hp (fun x m => Ideal.mem_comap.2 (eq_zero_iff_mem.1 (show mkₐ O _ (solutionInclusion O k x) = 0 from c m))) t
end

section
variable {B : Type} [CommRing B] [Algebra O B] [IsDomain B]
theorem parameters_ne_zero_of_ne_zero {ψ₀ : Ser O (WCo D k) →ₐ[O] B} {σ : ℤ} {e : ℕ} (h : ψ₀ (mE O k σ e) ≠ 0) :
    ψ₀ (τW O k) ≠ 0 ∧ (p : B) ≠ 0 ∧ ∀ j, ψ₀ (solutionInclusion O k ((uS O D.K (k + k + 1)).t j)) ≠ 0 := by
  simp only [mE, zeta, tHat, map_mul, map_intCast, map_pow, map_natCast, map_prod, ne_eq, mul_eq_zero, not_or, Finset.prod_eq_zero_iff] at h
  exact ⟨h.2, fun z => h.1.1.2 (by rw [z]; simp), fun j z => h.1.2 ⟨j, Finset.mem_univ _, z⟩⟩

theorem dual_reg {φ₀ : 𝒰 O D.K (k + k + 1) →ₐ[O] B} {φ : 𝒰 O D.K (k + k + 1) →ₐ[O] DualNumber B} (f : ∀ r, (φ r).fst = φ₀ r)
    (hp : (p : B) ≠ 0) (ht : ∀ j, φ₀ ((uS O D.K (k + k + 1)).t j) ≠ 0) (e : ℕ) :
    (p : DualNumber B) ^ (e + 1) ∈ nonZeroDivisors _ ∧ ∀ j, ((uS O D.K (k + k + 1)).map φ).t j ∈ nonZeroDivisors _ :=
  ⟨reg_dual (by simp [hp]), fun j => reg_dual ((f _).trans_ne (ht j))⟩
end
end DivisorGermSmooth

open DivisorGermSmooth
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (k : ℕ)

theorem wDomSmooth_holds (HR : WRepHead O D k) (HW : WRegHead O D k)
    (hb : ∀ e, Function.Bijective (turn O D (k + k + 1) e))
    (hs : ∀ (S : D.K.Lev) e, (sols O (k + k + 1) S).comap (turn O D (k + k + 1) e) = sols O (k + k + 1) S)
    (ht : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b : ℕ, b + 2 * D.b ≤ k → ∀ e,
      ((tied D b).locus 𝔶 S).comap (turn O D _ e) = (tied D b).locus 𝔶 S) : WDomSmoothHead O D k := by
  intro 𝔶 S U b h
  have all (b₀) : (RankInduction₂.blk D b₀).all O _ S ≤ (RankInduction₂.blk D b₀).locus 𝔶 S := (U.nice (U.at_of_std (std_blk b₀))).ge
  refine ⟨fun b₀ h₀ => ?_, fun e => ⟨?_, ?_⟩⟩
  · obtain ⟨-, r, hτ, -⟩ := HW 𝔶 S U b b₀ h h₀
    refine frame U h h₀ HR r le_sup_left fun B _ _ _ _ ψ₀ _ kq W hβ al _ => ?_
    have l := split_le ψ₀ W hβ ((holds_iff _ _).1 (le_sup_right.trans al))
    exact ⟨l, fun d hd => lift_split ψ₀ W (fun z => hτ (kq ▸ z)) hβ l hd⟩
  · obtain ⟨r, hm⟩ := (HW 𝔶 S U b b h (.inl rfl)).2.2.2 e 1 (.inl rfl)
    refine frame U h (.inl rfl) HR r (le_sup_left.trans ((all b).trans le_sup_left)) fun B _ _ _ _ ψ₀ _ kq W ha al tl => ?_
    obtain ⟨hτ, hp, tn⟩ := parameters_ne_zero_of_ne_zero (ψ₀ := ψ₀) fun z => hm (kq ▸ z)
    have bV := fun v hv g => base_V ψ₀ W ha (v := v) hv g
    have := Rep.local_comp ψ₀ (solutionInclusion O k)
    have l : (RankInduction₂.blk D b).locus 𝔶 S ⊔ ((RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S).map (turn O D _ e) ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)) := by
      change ∀ j, (ψ₀.comp (solutionInclusion O k)) _ ≠ 0 at tn
      generalize ψ₀.comp (solutionInclusion O k) = φ at *
      have := Rep.local_comp φ (turn O D _ e)
      refine sup_le (locus_le U h (.inl rfl) (RingHom.ker_isPrime _) al tl) (Ideal.map_le_iff_le_comap.2 ?_)
      have s : sols O _ S ≤ RingHom.ker (φ.comp (turn O D _ e)) := fun x m => al (Ideal.mem_sup_left ((hs S e).ge m))
      refine locus_le (𝔮 := RingHom.ker (φ.comp (turn O D _ e))) U h (.inr rfl) (RingHom.ker_isPrime _) (sup_le s ((holds_iff _ _).2 ?_))
        fun x m => (ht 𝔶 S U b h e).le (tl m)
      have L := ((sols_le_ker _).1 s).toIsLoc
      have H := (holds_iff _ _).1 (le_sup_right.trans al)
      rw [map_turn_loc] at L ⊢
      refine holds_flip (fun v hv i => block_weight_swapHalves h hv i) H L tn rfl (fun _ _ _ => rfl) (fun v hv g => ?_) fun v hv g => ?_
      · simp only [turnLoc, turn_off _ _ hv, one_unipotentConj]
      · refine turn_eq_flip _ _ hv (fun j => mem_nonZeroDivisors_of_ne_zero (tn j)) _ (H.tri v g) ?_
        have := bV v hv g
        rw [Int.cast_one, one_mul] at this
        exact this
    refine ⟨l, fun d hd => lift_flag ψ₀ W hτ ha ((all b).trans le_sup_left) l (fun φ f m v hv g => ?_) hd⟩
    obtain ⟨r1, r2⟩ := dual_reg (φ₀ := ψ₀.comp (solutionInclusion O k)) f hp tn e
    have H₁ := (holds_iff _ _).1 (le_sup_right.trans ((all b).trans (le_sup_left.trans m)))
    have H₂ := (holds_iff _ (φ.comp (turn O D _ e))).1 (le_sup_right.trans ((all (k + 1 + b)).trans
      fun x hx => m (x := turn O D _ e x) (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hx))))
    rw [map_turn_loc] at H₂
    simpa only [Int.cast_one, one_mul] using (turn_blocks _ _ hv r2 _ r1 (H₁.tri v g) (H₂.tri v g)).1
  · obtain ⟨r, hm⟩ := (HW 𝔶 S U b (k + 1 + b) h (.inr rfl)).2.2.2 e (-1) (.inr rfl)
    refine frame U h (.inr rfl) HR r (le_sup_left.trans ((all _).trans le_sup_right)) fun B _ _ _ _ ψ₀ _ kq W ha al tl => ?_
    obtain ⟨hτ, hp, tn⟩ := parameters_ne_zero_of_ne_zero (ψ₀ := ψ₀) fun z => hm (kq ▸ z)
    have bV := fun v hv g => base_V ψ₀ W ha (v := v) hv g
    have := Rep.local_comp ψ₀ (solutionInclusion O k)
    obtain ⟨inv, i1, i2⟩ : ∃ inv : 𝒰 O D.K (k + k + 1) →ₐ[O] 𝒰 O D.K (k + k + 1), (∀ x, inv (turn O D _ e x) = x) ∧ ∀ x, turn O D _ e (inv x) = x :=
      ⟨(AlgEquiv.ofBijective _ (hb e)).symm, (AlgEquiv.ofBijective _ (hb e)).symm_apply_apply, (AlgEquiv.ofBijective _ (hb e)).apply_symm_apply⟩
    have tw {C : Type} [CommRing C] [Algebra O C] (φ : 𝒰 O D.K (k + k + 1) →ₐ[O] C) :
        ((uS O D.K (k + k + 1)).map φ).toLoc = turnLoc ((p : C) ^ (e + 1)) ((uS O D.K (k + k + 1)).map (φ.comp inv)).toLoc := by
      rw [← map_turn_loc]; congr 3; ext x; simp [i1]
    have l : ((RankInduction₂.blk D b).locus 𝔶 S).comap (turn O D _ e) ⊔ (RankInduction₂.blk D (k + 1 + b)).locus 𝔶 S ≤ RingHom.ker (ψ₀.comp (solutionInclusion O k)) := by
      change ∀ j, (ψ₀.comp (solutionInclusion O k)) _ ≠ 0 at tn
      generalize ψ₀.comp (solutionInclusion O k) = φ at *
      have := Rep.local_comp φ inv
      refine sup_le ?_ (locus_le U h (.inr rfl) (RingHom.ker_isPrime _) al tl)
      have s : sols O _ S ≤ RingHom.ker (φ.comp inv) := fun x m => al (x := inv x) (Ideal.mem_sup_left ((hs S e).le (by rw [Ideal.mem_comap, i2]; exact m)))
      have key := locus_le (𝔮 := RingHom.ker (φ.comp inv)) U h (.inl rfl) (RingHom.ker_isPrime _) (sup_le s ((holds_iff _ _).2 ?_))
        fun x m => by have := (ht 𝔶 S U b h e).ge (tl (x := inv x) m); rwa [Ideal.mem_comap, i2] at this
      · intro x m
        have := key m
        rwa [RingHom.mem_ker, AlgHom.comp_apply, i1] at this
      have L := ((sols_le_ker _).1 s).toIsLoc
      have H := (holds_iff _ _).1 (le_sup_right.trans al)
      replace tn (j) : ((uS O D.K (k + k + 1)).map φ).toLoc.t j ≠ 0 := tn j
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at bV
      rw [tw] at H tn bV
      generalize ((uS O D.K (k + k + 1)).map (φ.comp inv)).toLoc = P at *
      refine holds_flip (fun v hv i => by rw [block_weight_swapHalves h hv, swapHalves_swapHalves]) H L tn rfl (fun v g i => ?_) (fun v hv g => ?_) fun v hv g => ?_
      · simp only [turnLoc, Par.swap]
        split_ifs
        · exact congrArg _ (swapHalves_swapHalves i).symm
        · rfl
      · simp only [turnLoc, turn_off _ _ hv, one_unipotentConj]
      · exact eq_flip_turn _ _ hv (fun j => mem_nonZeroDivisors_of_ne_zero (tn j)) _ (H.tri v g) (bV v hv g)
    refine ⟨l, fun d hd => lift_flag ψ₀ W hτ ha ((all _).trans le_sup_right) l (fun φ f m v hv g => ?_) hd⟩
    obtain ⟨r1, r2⟩ := dual_reg (φ₀ := ψ₀.comp (solutionInclusion O k)) f hp tn e
    have H₂ := (holds_iff _ _).1 (le_sup_right.trans ((all (k + 1 + b)).trans (le_sup_right.trans m)))
    have H₁ := (holds_iff _ (φ.comp inv)).1 (le_sup_right.trans ((all b).trans fun x hx =>
      m (x := inv x) (Ideal.mem_sup_left (by rw [Ideal.mem_comap, i2]; exact hx))))
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [tw] at H₂ r2 ⊢
    exact (turn_blocks _ _ hv r2 _ r1 (H₁.tri v g) (H₂.tri v g)).2

end ArtinAllFieldsProofs.TwoFlagLocus
