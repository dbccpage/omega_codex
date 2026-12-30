import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.PresentationPart02

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)

abbrev PresentationAuxiliaryIndex (V T : Type) (d : ℕ) := Option V ⊕ T ⊕ ((V → Fin d) × T)
abbrev PresentationVariableIndex (V T : Type) (d : ℕ) := V ⊕ PresentationAuxiliaryIndex V T d

def PresentationPolynomialN {V T : Type} (d : ℕ) (nv : V) : MvPolynomial (PresentationVariableIndex V T d) ℤ :=
  X (Sum.inl nv) * ∑ k ∈ Finset.range d, (1 - X (Sum.inr (Sum.inl none)) * X (Sum.inl nv)) ^ k

def PresentationPolynomialD {V T : Type} (d : ℕ) (nv u : V) : MvPolynomial (PresentationVariableIndex V T d) ℤ :=
  X (Sum.inl u) - PresentationPolynomialN d nv * X (Sum.inr (Sum.inl (some u)))

open Classical in
def PresentationExponentSet {V : Type} [Fintype V] [DecidableEq V] (d : ℕ) (R : Set V) : Finset (V → Fin d) :=
  Finset.univ.filter (fun α => ∑ u, (α u : ℕ) < d ∧ ∀ u ∈ R, (α u : ℕ) = 0)

def PresentationPolynomialG {V T : Type} [Fintype V] [DecidableEq V] (d : ℕ) (R : Set V) (nv : V) (i : T) :
    MvPolynomial (PresentationVariableIndex V T d) ℤ :=
  ∑ α ∈ PresentationExponentSet d R, PresentationPolynomialN d nv * X (Sum.inr (Sum.inr (Sum.inr (α, i)))) *
    ∏ u, PresentationPolynomialD d nv u ^ (α u : ℕ)

def PresentationPolynomialR {V T : Type} [Fintype V] [DecidableEq V] (d : ℕ) (R : Set V) (Q : MvPolynomial Bool ℤ)
    (o nv : V) (i : T) : MvPolynomial (PresentationVariableIndex V T d) ℤ :=
  (X (Sum.inr (Sum.inr (Sum.inl i))) ^ (2 * d) - X (Sum.inl o) ^ d *
    aeval (fun b => cond b (X (Sum.inr (Sum.inr (Sum.inl i)))) (X (Sum.inl o))) Q) * PresentationPolynomialG d R nv i

theorem presentationPolynomialR_eq {V T : Type} [Fintype V] [DecidableEq V] (d : ℕ) (R : Set V) (Q Q' : MvPolynomial Bool ℤ)
    (hQ : X true ^ (2 * d) - X false ^ d * Q = (X false - X true) ^ d * Q') (o nv : V) (i : T) :
    PresentationPolynomialR d R Q o nv i = (X (Sum.inl o) - X (Sum.inr (Sum.inr (Sum.inl i)))) ^ d *
      aeval (fun b => cond b (X (Sum.inr (Sum.inr (Sum.inl i)))) (X (Sum.inl o))) Q' * PresentationPolynomialG d R nv i := by
  rw [PresentationPolynomialR, pow_sub_mul_aeval_eq_sub_pow_mul_aeval d Q Q' hQ]

theorem sub_hasseDeriv_taylor_sum_mem_pow_of_algebra {V A : Type} [Fintype V] [DecidableEq V] [CommRing A] [iA : Algebra ℤ A] (𝔪 : Ideal A)
    (x y : V → A) (i : ℕ) (g : MvPolynomial V ℤ) (h : ∀ u, x u - y u ∈ 𝔪) :
    aeval x g - ∑ α : V → Fin i, (if ∑ u, (α u : ℕ) < i then aeval y (hd (Finsupp.equivFunOnFinite.symm
      fun u => (α u : ℕ)) g) * ∏ u, (x u - y u) ^ (α u : ℕ) else 0) ∈ 𝔪 ^ i := by
  obtain rfl : iA = Ring.toIntAlgebra A := Subsingleton.elim _ _
  exact jetProperty_holds.2 V A 𝔪 x y i g h

theorem hasseJet_presentation_second_part (V P T : Type) [Fintype V] [DecidableEq V] [Fintype P] [Fintype T] (d B : ℕ)
    (f : Polynomial ℤ) (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V) : ∀ᶠ κ : ℕ in Filter.atTop,
    ∀ (K : Type) [Field K] (θ N : K) (a : V → MvPolynomial P K) (ε : T → MvPolynomial P K), N ≠ 0 →
      f.aeval θ = 0 → f.derivative.aeval θ ≠ 0 → Szd (P := P) θ (κ ^ B) (C N) →
      (∀ i, Szd θ (κ ^ B) (ε i)) → (∀ u ∉ Set.range W, Szd θ (κ ^ B) (N • a u)) →
      ∀ g : MvPolynomial V ℤ, (∀ i, g.degreeOf (W i) = 0) →
        (∀ α : V →₀ ℕ, α.degree < d → ∃ x : T → MvPolynomial P K, (∀ i, Szd θ (κ ^ B) (x i)) ∧
          N • aeval a (hd α g) = ∑ i, ε i ^ (2 * d) * x i) →
        ∃ r : T → MvPolynomial V ℤ, (∀ i, Low (κ ^ 4) (r i) ∧
          Van (Function.update (PresentationValue W θ N (f.derivative.aeval θ) κ a) (PresentationVariable W none) (ε i)) d (r i)) ∧
          Van (PresentationValue W θ N (f.derivative.aeval θ) κ a) d (g - ∑ i, r i) := by
  classical
  obtain ⟨Q, Q', hQ⟩ := exists_X_pow_sub_mul_eq_sub_pow_mul d
  obtain ⟨Fn, hFn⟩ := MumfordTateTateForms.LG.eulerProductNewtonIdentity_holds d Empty (f.map (C : ℤ →+* MvPolynomial Empty ℤ))
  obtain ⟨Cx, hCx⟩ := (lowProperty_holds V (Option P ⊕ Option (Option P) × Fin B)).2 (PresentationSubstitution W Fn)
  have hCR := fun i : T => (lowProperty_holds V (PresentationVariableIndex V T d)).1
    (PresentationPolynomialR d (Set.range W) Q (PresentationVariable W none) (PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inr true))))) i)
  choose CR hCR using hCR
  filter_upwards [MumfordTateTateForms.LG.towerStmt d B (Option P), Filter.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop ((∑ i, CR i) * (Cx + 1))] with κ hTw hκ1 hκC
  intro K _ θ N a ε hN hf hf1 hNs hεs has g hg hx
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    exact ⟨0, fun i => ⟨low_zero₂ _, fun α hα => absurd hα (Nat.not_lt_zero _)⟩,
      fun α hα => absurd hα (Nat.not_lt_zero _)⟩
  have hd1 : 1 ≤ d := hdpos
  set f1 := f.derivative.aeval θ with hyp402
  set o := PresentationVariable W none with ho_def
  set nv := PresentationVariable W (some (Sum.inr (Sum.inr (Sum.inr true)))) with hnv_def
  obtain ⟨FN, hFN, hFNe⟩ := hNs
  have hεs' : ∀ i, ∃ F : MvPolynomial (Option P) ℤ, Low (κ ^ B) F ∧
      ε i = aeval (fun v : Option P => v.elim (C θ) X) F := hεs
  choose Fe hFe hFee using hεs'
  have ha' : ∀ u, ∃ F : MvPolynomial (Option P) ℤ, Low (κ ^ B) F ∧
      (u ∉ Set.range W → N • a u = aeval (fun v : Option P => v.elim (C θ) X) F) := by
    intro u
    by_cases hu : u ∈ Set.range W
    · exact ⟨0, low_zero₂ _, fun h => absurd hu h⟩
    · obtain ⟨F, h1, h2⟩ := has u hu
      exact ⟨F, h1, fun _ => h2⟩
  choose Fa hFa hFae using ha'
  have hx' : ∀ α : V → Fin d, ∃ (xs : T → MvPolynomial P K) (F : T → MvPolynomial (Option P) ℤ),
      (∀ i, Low (κ ^ B) (F i) ∧ xs i = aeval (fun v : Option P => v.elim (C θ) X) (F i)) ∧
      (∑ u, (α u : ℕ) < d → N • aeval a (hd (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) g) =
        ∑ i, ε i ^ (2 * d) * xs i) := by
    intro α
    by_cases hα : ∑ u, (α u : ℕ) < d
    · obtain ⟨xs, hxs1, hxs2⟩ := hx (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ))
        (by rw [Finsupp.degree_eq_sum]; simpa using hα)
      have hxs1' : ∀ i, ∃ F : MvPolynomial (Option P) ℤ, Low (κ ^ B) F ∧
          xs i = aeval (fun v : Option P => v.elim (C θ) X) F := hxs1
      choose F hF1 hF2 using hxs1'
      exact ⟨xs, F, fun i => ⟨hF1 i, hF2 i⟩, fun _ => hxs2⟩
    · exact ⟨0, 0, fun i => ⟨low_zero₂ _, by simp⟩, fun h => absurd h hα⟩
  choose xs Fx hFx hxs using hx'
  let Fl : PresentationAuxiliaryIndex V T d → MvPolynomial (Option P) ℤ :=
    Sum.elim (fun v => v.elim FN Fa) (Sum.elim Fe (fun p => Fx p.1 p.2))
  have hFl : ∀ l, Low (κ ^ B) (Fl l) := by
    rintro ((_ | u) | i | ⟨α, i⟩)
    exacts [hFN, hFa u, hFe i, (hFx α i).1]
  choose F' hF'1 hF'2 using hTw
  let hat : PresentationAuxiliaryIndex V T d → MvPolynomial V ℤ := fun l => aeval (PresentationSubstitution W Fn) (F' (Fl l) (hFl l))
  let b : PresentationVariableIndex V T d → MvPolynomial V ℤ := Sum.elim X hat
  have hcong : ∀ w', IsPresentationAssignment W θ N f1 κ w' → ∀ l, map (Int.castRingHom K) (hat l) -
      PresentationVariableInclusion W K (aeval (fun v : Option P => v.elim (C θ) X) (Fl l)) ∈
        RingHom.ker (aeval (R := K) w').toRingHom ^ d :=
    fun w' hw' l => presentation_of_rootPolynomial_sub_mem W hd1 hw' Fn (newton_sub_C_mem_ker_aeval W f d hw' hf rfl hf1 Fn hFn) _ _ (hF'2 _ (hFl l))
  refine ⟨fun i => aeval b (PresentationPolynomialR d (Set.range W) Q o nv i), fun i => ⟨?_, ?_⟩, ?_⟩
  · have hs : 0 < (Cx + 1) * κ ^ 3 := Nat.mul_pos (Nat.succ_pos _) (pow_pos hκ1 _)
    have hb : ∀ j, Low ((Cx + 1) * κ ^ 3) (b j) := by
      rintro (v | l)
      · exact low_X₂ v hs
      · exact low_of_low_of_le (hCx (κ ^ 3) _ (pow_pos hκ1 _) (hF'1 _ (hFl l)))
          (Nat.mul_le_mul_right _ (Nat.le_succ _))
    refine low_of_low_of_le (hCR i _ b hs hb) ?_
    have hCi : CR i ≤ ∑ i, CR i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    calc CR i * ((Cx + 1) * κ ^ 3) ≤ (∑ i, CR i) * (Cx + 1) * κ ^ 3 := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCi)
      _ ≤ κ * κ ^ 3 := Nat.mul_le_mul_right _ hκC
      _ = κ ^ 4 := by ring
  · have hw' := isPresentationAssignment_update W θ N f1 κ a (ε i)
    apply jetProperty_holds.1 V K (MvPolynomial P K) _ d
    beta_reduce
    rw [presentationPolynomialR_eq d _ Q Q' hQ]
    simp only [map_mul, map_pow, map_sub, aeval_X]
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ d))
    have h1 := Ideal.pow_le_self (by omega : d ≠ 0) (hcong _ hw' (Sum.inr (Sum.inl i)))
    rw [RingHom.mem_ker] at h1 ⊢
    rw [map_sub, sub_eq_zero] at h1 ⊢
    rw [show b (Sum.inr (Sum.inr (Sum.inl i))) = hat (Sum.inr (Sum.inl i)) from rfl, h1,
      show b (Sum.inl o) = X o from rfl, show Fl (Sum.inr (Sum.inl i)) = Fe i from rfl, ← hFee i]
    rw [map_X]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, aeval_presentationVariableInclusion W hw', Function.update_self]
  · have hw0 := isPresentationAssignment_presentationValue W θ N f1 κ a
    apply jetProperty_holds.1 V K (MvPolynomial P K) _ d
    beta_reduce
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    set 𝔪 := RingHom.ker (aeval (R := K) (PresentationValue W θ N f1 κ a)).toRingHom with h𝔪
    set π := Ideal.Quotient.mk (𝔪 ^ d) with hπ
    let ψ : MvPolynomial (PresentationVariableIndex V T d) ℤ →+* MvPolynomial V K ⧸ 𝔪 ^ d :=
      π.comp ((map (Int.castRingHom K)).comp (aeval b).toRingHom)
    have hψ : ∀ R, ψ R = π (map (Int.castRingHom K) (aeval b R)) := fun R => rfl
    have hψX : ∀ v, ψ (X (Sum.inl v)) = π (X v) := by
      intro v; rw [hψ, aeval_X]; exact congrArg π (map_X _ v)
    have hψH : ∀ l, ψ (X (Sum.inr l)) = π (PresentationVariableInclusion W K (aeval (fun v : Option P => v.elim (C θ) X) (Fl l))) := by
      intro l; rw [hψ, aeval_X]; exact Ideal.Quotient.eq.mpr (hcong _ hw0 l)
    have hwn : PresentationValue W θ N f1 κ a nv = C N⁻¹ := hw0 (Sum.inr (Sum.inr (Sum.inr true)))
    have hwo : PresentationValue W θ N f1 κ a o = 0 := presentationValue_presentationVariable W θ N f1 κ a none
    have hCN : π (C N⁻¹) * π (C N) = 1 := by
      rw [← map_mul, ← C_mul, inv_mul_cancel₀ hN, C_1, map_one]
    have hnh : ψ (PresentationPolynomialN d nv) = π (C N⁻¹) := by
      have hker : 1 - C N * X nv ∈ 𝔪 := by
        rw [RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_one, map_mul, aeval_X, aeval_C,
          hwn, algebraMap_eq]
        rw [← C_mul, mul_inv_cancel₀ hN, C_1, sub_self]
      have hq : (1 - π (C N) * π (X nv)) ^ d = 0 := by
        have := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hker d)
        rwa [map_pow, map_sub, map_one, map_mul] at this
      have hN0 : ψ (X (Sum.inr (Sum.inl none))) = π (C N) := by
        rw [hψH, show Fl (Sum.inl none) = FN from rfl, ← hFNe, presentationVariableInclusion_C]
      rw [PresentationPolynomialN, map_mul, map_sum]
      simp only [map_pow, map_sub, map_one, map_mul, hψX, hN0]
      exact mul_geom_sum_eq_of_pow_eq_zero _ _ _ d hCN hq
    have hD : ∀ u ∉ Set.range W, ψ (PresentationPolynomialD d nv u) = π (X u - PresentationVariableInclusion W K (a u)) := by
      intro u hu
      rw [PresentationPolynomialD, map_sub, map_mul, hnh, hψX, hψH, show Fl (Sum.inl (some u)) = Fa u from rfl,
        ← hFae u hu, map_smul, smul_eq_C_mul, map_sub, ← map_mul, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hN, C_1, one_mul]
    have hψe : ∀ i, ψ (X (Sum.inr (Sum.inr (Sum.inl i)))) = π (PresentationVariableInclusion W K (ε i)) := by
      intro i; rw [hψH, show Fl (Sum.inr (Sum.inl i)) = Fe i from rfl, ← hFee i]
    have hψx : ∀ α i, ψ (X (Sum.inr (Sum.inr (Sum.inr (α, i))))) = π (PresentationVariableInclusion W K (xs α i)) := by
      intro α i; rw [hψH, show Fl (Sum.inr (Sum.inr (α, i))) = Fx α i from rfl, ← (hFx α i).2]
    have ho : ψ (X (Sum.inl o)) ^ d = 0 := by
      rw [hψX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.pow_mem_pow ?_ d
      rw [RingHom.mem_ker]; simp [hwo]
    have hxy : ∀ u, (if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u) - PresentationVariableInclusion W K (a u) ∈ 𝔪 := by
      intro u
      by_cases hu : u ∈ Set.range W
      · simp [hu]
      · rw [if_neg hu, RingHom.mem_ker]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, aeval_X, aeval_presentationVariableInclusion W hw0,
          presentationValue_of_notMem_range W θ N f1 κ a hu, sub_self]
    have hT := sub_hasseDeriv_taylor_sum_mem_pow_of_algebra 𝔪 (fun u => if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u)
      (fun u => PresentationVariableInclusion W K (a u)) d g hxy
    have hg1 : map (Int.castRingHom K) g = aeval (fun u => if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u) g :=
      (map_intCast_eq_aeval_X g).trans (aeval_congr_of_degreeOf_eq_zero W g hg _ _ (fun u hu => by simp [hu]))
    have hmain : π (map (Int.castRingHom K) g) = ψ (∑ i, X (Sum.inr (Sum.inr (Sum.inl i))) ^ (2 * d) *
        PresentationPolynomialG d (Set.range W) nv i) := by
      rw [hg1, Ideal.Quotient.eq.mpr hT, map_sum, map_sum]
      simp only [map_mul, map_pow, PresentationPolynomialG, map_sum, map_prod, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm, PresentationExponentSet, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun α _ => ?_)
      by_cases h1 : ∑ u, (α u : ℕ) < d
      · by_cases h2 : ∀ u ∈ Set.range W, (α u : ℕ) = 0
        · rw [if_pos h1, if_pos (show ∑ u, (α u : ℕ) < d ∧ ∀ u ∈ Set.range W, (α u : ℕ) = 0 from ⟨h1, h2⟩)]
          have hA : π (aeval (fun u => PresentationVariableInclusion W K (a u)) (hd (Finsupp.equivFunOnFinite.symm
              fun u => (α u : ℕ)) g)) = ψ (PresentationPolynomialN d nv) * ∑ i, ψ (X (Sum.inr (Sum.inr (Sum.inl i)))) ^ (2 * d) *
              ψ (X (Sum.inr (Sum.inr (Sum.inr (α, i))))) := by
            have e2 : aeval a (hd (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) g) =
                N⁻¹ • ∑ i, ε i ^ (2 * d) * xs α i := by
              rw [← hxs α h1, inv_smul_smul₀ hN]
            rw [← algHom_map_aeval_int (PresentationVariableInclusion W K) a, e2, map_smul, smul_eq_C_mul, map_mul, hnh, map_sum,
              map_sum]
            congr 1
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_mul, map_mul, map_pow, map_pow, hψe i, hψx α i]
          have hPu : ∀ u ∈ (Finset.univ : Finset V), π (((if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u) -
              PresentationVariableInclusion W K (a u)) ^ (α u : ℕ)) = ψ (PresentationPolynomialD d nv u) ^ (α u : ℕ) := by
            intro u _
            rw [map_pow]
            by_cases hu : u ∈ Set.range W
            · rw [h2 u hu, pow_zero, pow_zero]
            · rw [hD u hu, if_neg hu]
          rw [map_mul, map_prod, hA, Finset.prod_congr rfl hPu, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        · rw [if_pos h1, if_neg (show ¬(∑ u, (α u : ℕ) < d ∧ ∀ u ∈ Set.range W, (α u : ℕ) = 0) from
            fun h => h2 h.2)]
          push_neg at h2
          obtain ⟨u, hu, hα⟩ := h2
          have hz : ((if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u) - PresentationVariableInclusion W K (a u)) ^
              (α u : ℕ) = 0 := by rw [if_pos hu, sub_self, zero_pow hα]
          rw [Finset.prod_eq_zero (f := fun u => ((if u ∈ Set.range W then PresentationVariableInclusion W K (a u) else X u) -
            PresentationVariableInclusion W K (a u)) ^ (α u : ℕ)) (Finset.mem_univ u) hz, mul_zero, map_zero]
      · rw [if_neg h1, if_neg (show ¬(∑ u, (α u : ℕ) < d ∧ ∀ u ∈ Set.range W, (α u : ℕ) = 0) from
          fun h => h1 h.1), map_zero]
    rw [map_sub, map_sub, map_sum, map_sum, sub_eq_zero, hmain, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hψ]
    simp only [PresentationPolynomialR, map_mul, map_sub, map_pow, ho, zero_mul, sub_zero]

end MumfordTateTateForms.LU
