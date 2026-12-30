import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.Rotation
import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.CompanionMatrix
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K} {Om : Type} [Field Om] {k : ℕ}

def NormCharpolyFiber (X : Ce ka K) (k : ℕ) (Q : K[X]) : Set (G X k) := {δ | Q.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly}

theorem trace_eq_sum_normCharpolyFiber [CharZero Om] (h0 : E0) (hC : TwistedClassNorms) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N N' T} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx)
    (hd : HasFiniteTwistedSupport X N' Φ) (S : Finset K[X]) (hS : ∀ Q δ, Sup X Φ δ → δ ∈ NormCharpolyFiber X k Q → Q ∈ S) (d : ℤ) :
    Tr X N' d Φ = ∑ Q ∈ S, TwistedKernelTrace X N' d Φ (NormCharpolyFiber X k Q) := by
  simp only [Tr, TwistedKernelTrace, DegreeClassIntegral]
  rw [← finsum_sum_comm]
  · refine finsum_congr fun c => ?_
    by_cases hc : IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d
    · simp only [finsum_eq_if, if_pos hc]
      rw [← Finset.sum_div, ← finsum_sum_comm]
      · congr 1
        refine finsum_congr fun δ => ?_
        by_cases h : Φ ((Quot.out c)⁻¹ * cst δ * tf X (Quot.out c)) = 0
        · simp [h]
        · obtain ⟨Q, hQ⟩ := (hC ka K X Om k hX hk δ).1
          rw [Finset.sum_eq_single_of_mem Q (hS Q δ ⟨_, hc.1, h⟩ hQ) fun Q' _ e => if_neg fun (e' : δ ∈ NormCharpolyFiber X k Q') =>
            e (map_injective _ (algebraMap K X.L).injective (Eq.trans e' hQ.symm)), if_pos (Set.mem_univ _), if_pos (show δ ∈ NormCharpolyFiber X k Q from hQ)]
      · exact fun Q _ => ((hF ka K X Om k hX hk N T Φ Φx H).2 _ _ hc.1 (ad_tf h0 hX hc.1)).subset fun δ h => (ite_ne_right_iff.1 h).2
    · simp only [finsum_eq_if, if_neg hc, Finset.sum_const_zero]
  · refine fun Q _ => (hd d).subset fun c h => ?_
    simp only [Function.mem_support, finsum_eq_if] at h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    refine ⟨h1.1, h1.2, by_contra fun e => h2 ?_⟩
    simp only [not_exists, not_not] at e
    simp [e]

theorem exists_finset_irreducible_charpoly [CharZero Om] (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N T} {Φ : ExtendedMatrixFamily X k → Om} {Φx} (H : IsProductOfLocalFunctions X N T Φ Φx) (e : IsEllipticSupported X Φ) :
    ∃ S : Finset K[X], (∀ Q δ, Sup X Φ δ → δ ∈ NormCharpolyFiber X k Q → Q ∈ S) ∧ ∀ Q ∈ S, Irreducible Q ∧ ∃ γ : GL (Fin k) K, γ.val.charpoly = Q := by
  have h := (hF ka K X Om k hX hk N T Φ Φx H).1.preimage (map_injective _ (algebraMap K X.L).injective).injOn
  refine ⟨h.toFinset, fun Q δ a b => h.mem_toFinset.2 ⟨δ, a, b⟩, fun Q hQ => ?_⟩
  obtain ⟨δ, a, b⟩ := h.mem_toFinset.1 hQ
  exact ⟨e δ a Q b, exists_gl_charpoly_eq_of_irreducible (e δ a Q b) b⟩

theorem normCharpolyFiber_eq_twistedConjClass (hC : TwistedClassNorms) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {γ : GL (Fin k) K} {δ} (p : IsEllipticNormPair X γ δ) :
    NormCharpolyFiber X k γ.val.charpoly = {δ' | ∃ u, δ' = u⁻¹ * δ * tg X u} := by
  have hC := hC ka K X ℚ k hX hk
  refine Set.ext fun δ' => ⟨fun r => ?_, ?_⟩
  · obtain ⟨v, p'⟩ := ((hC δ').2 γ p.1).1 r
    obtain ⟨w, -, t⟩ := (((hC _).2 γ p.1).2 p).2 _ p'
    refine ⟨w * v⁻¹, ?_⟩
    rw [show (w * v⁻¹)⁻¹ * δ * tg X (w * v⁻¹) = v * (w⁻¹ * δ * tg X w) * (tg X v)⁻¹ by rw [map_mul, map_inv]; group, ← t]
    group
  · rintro ⟨u, rfl⟩
    show _ = _
    rw [norm_twistedConj hX, p.2.2, ← charpoly_map]
    rw [Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj']; rfl

theorem twistedTraceComparison_of_premises : E0 → TwistedClassNorms → LocalGlobalNormPrinciple → OrbitalSumFiniteness → L1 → ClassSumVolumeFactorization → SupportedCharpolySet → TwistedTraceComparison :=
    fun h0 hC hN _ hL hG hF ka K _ _ _ X Om _ _ k hX hk N N' T Φ' Φ Φx' Φx z M hP H' H hM e' e => by
  have h1 := (h0 ka K X ℚ k hX hk).1
  have hP1 : IsPullbackDivisor (one ka K) N N := fun x V hV => by rw [show V = x from Subtype.ext hV]
  have f' := fd_of_tn_of_el hC hG hF hX hk z hP H' e'
  have f := fd_of_tn_of_el hC hG hF h1 hk z hP1 H e
  obtain ⟨S', a', b'⟩ := exists_finset_irreducible_charpoly hF hX hk H' e'
  obtain ⟨S, a, b⟩ := exists_finset_irreducible_charpoly hF h1 hk H e
  refine ⟨f', ?_⟩
  rw [Finset.sum_congr rfl fun d _ => trace_eq_sum_normCharpolyFiber h0 hC hF hX hk H' f' (S' ∪ S) (fun Q δ x y => Finset.mem_union_left _ (a' Q δ x y)) _,
    Finset.sum_congr rfl fun d _ => trace_eq_sum_normCharpolyFiber h0 hC hF h1 hk H f (S' ∪ S) (fun Q δ x y => Finset.mem_union_right _ (a Q δ x y)) _,
    Finset.sum_comm, Finset.sum_comm (t := S' ∪ S)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨i, γ, rfl⟩ := (Finset.mem_union.1 hQ).elim (b' Q) (b Q)
  have p1 : IsEllipticNormPair (one ka K) γ γ := ⟨i, rfl, mul_one γ⟩
  obtain ⟨vol, g⟩ := hG ka K Om k M z γ
  obtain ⟨T₁, g1⟩ := (g _ N N T Φ Φx γ h1 hP1 H p1).2
  have m : ∀ x, HasMatchingOrbitalIntegrals X x (N x) (if x ∈ T then Φx' x else un X x) (if x ∈ T then Φx x else un (one ka K) x) := fun x => by
    split_ifs with hx
    · exact hM x hx
    · rw [H.2.1 x hx]; exact hL ka K X Om k hX hk x
  rw [normCharpolyFiber_eq_twistedConjClass hC h1 hk p1]
  by_cases hδ : ∃ δ, IsEllipticNormPair X γ δ
  · obtain ⟨δ, p⟩ := hδ
    obtain ⟨T₂, g2⟩ := (g X N N' T Φ' Φx' δ hX hP H' p).2
    rw [normCharpolyFiber_eq_twistedConjClass hC hX hk p, g1 (T ∪ T₁ ∪ (T ∪ T₂)) Finset.subset_union_left, g2 (T ∪ T₁ ∪ (T ∪ T₂)) Finset.subset_union_right]
    exact congrArg _ (Finset.prod_congr rfl fun x _ => ((m x).2.2 γ i).1 δ p)
  · obtain ⟨x, hx⟩ := not_forall.1 fun h => hδ (hN ka K X Om k hX hk γ i h)
    have : NormCharpolyFiber X k γ.val.charpoly = ∅ := Set.eq_empty_of_forall_notMem fun δ h =>
      hδ ((((hC ka K X Om k hX hk δ).2 γ i).1 h).elim fun _ h => ⟨_, h⟩)
    rw [this, g1 _ (Finset.subset_insert x _), Finset.prod_eq_zero (Finset.mem_insert_self x _) (by_contra fun h => hx (((m x).2.2 γ i).2 h))]
    simp [TwistedKernelTrace, DegreeClassIntegral]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
