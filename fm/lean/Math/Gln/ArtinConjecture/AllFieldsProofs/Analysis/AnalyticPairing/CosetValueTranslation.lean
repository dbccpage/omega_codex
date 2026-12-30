import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.CosetValueProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing.ShVal
open ArtinAllFields ArtinAllFields.EF.An ArtinAllFields.EF.An.Overconvergence ArtinAllFields.EF.An.Circ ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.L.Vec.OverconvergentVectorExistence (compactSubgroupGL)
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Bdry (over_algebraMap)
open scoped ArtinAllFields.EF.Op.Weak
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} {s : Bool}

theorem isPoint : IsPoint (algebraMap (NormalClosureIntegers K) ℂ_[p]) := by
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (NormalClosureIntegers K)
  refine ⟨1, ‖ϖ.1‖, norm_nonneg _, not_le.1 fun l => h.not_dvd_one (NormalClosureIntegers.dvd_iff.2 (by simpa using l)), fun k a m => ?_⟩
  rw [h.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, NormalClosureIntegers.dvd_iff] at m
  rw [one_mul, show ‖algebraMap (NormalClosureIntegers K) ℂ_[p] a‖ = ‖a.1‖ from norm_algebraMap' ℂ_[p] a.1]
  simpa using m

theorem over_coef (a : NormalClosureIntegers K) (c m : ℕ) : (algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) a).Over c m := by
  rw [IsScalarTower.algebraMap_apply (NormalClosureIntegers K) (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K))]
  exact over_algebraMap _

theorem val_sum {r : ℕ} {δ : Chars G ℂ_[p]} (cv : E.Conv (algebraMap (NormalClosureIntegers K) ℂ_[p]) r δ)
    (lim : ∀ (κ : Type) (L : Filter κ) y (x : E.𝔸 (NormalClosureIntegers K)), IsWeakAdicLimit L y x → (∀ᶠ i in L, (y i).Over r r) →
      Tendsto (fun i => E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (y i) δ) L (𝓝 (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x δ)))
    {ι : Type} {c : ι → NormalClosureIntegers K} {y : ι → E.𝔸 (NormalClosureIntegers K)} {x : E.𝔸 (NormalClosureIntegers K)} (hs : HasSum (fun i => c i • y i) x) (hy : ∀ i, (y i).Over r r)
    {u X : ℂ_[p]} {Y : ι → ℂ_[p]} (hv : ∀ i, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (y i) δ = u * Y i)
    (hS : HasSum (fun i => algebraMap (NormalClosureIntegers K) ℂ_[p] (c i) * Y i) X) :
    x.Over r r ∧ E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x δ = u * X := by
  have o (i) : (c i • y i).Over r r := by
    rw [Algebra.smul_def]
    simpa using (over_coef (E := E) (c i) r 0).mul (hy i)
  have v (i) : E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (c i • y i) δ = u * (algebraMap (NormalClosureIntegers K) ℂ_[p] (c i) * Y i) := by
    rw [Algebra.smul_def, Edge.val, Bdry.Conv.val_mul cv (over_coef (c i) r 0) (hy i), ← Edge.val, ← Edge.val, hv, mul_left_comm]
    congr 1
    rw [Edge.val, IsScalarTower.algebraMap_apply (NormalClosureIntegers K) (Iwasawa (NormalClosureIntegers K) G) (E.𝔸 (NormalClosureIntegers K)), Bdry.Conv.val_algebraMap cv, ev_algebraMap]
  have w : IsWeakAdicLimit atTop (fun t : Finset ι => ∑ i ∈ t, c i • y i) x := EF.Op.wSum_iff_hasSum.2 hs
  have ot : ∀ᶠ t : Finset ι in atTop, (∑ i ∈ t, c i • y i).Over r r := .of_forall fun t => Bdry.Over.sum t fun i _ => o i
  refine ⟨w.isOver ot, tendsto_nhds_unique (lim _ _ _ _ w ot) ?_⟩
  refine Tendsto.congr (fun t => ?_) (hS.mul_left u)
  induction t using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact (Bdry.Conv.val_zero cv).symm
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Edge.val, Bdry.Conv.val_add cv (o a) (Bdry.Over.sum t fun i _ => o i), ← Edge.val, ← Edge.val, ← ih, v]

theorem det_norm {x : GL (Fin N) K} (h : x ∈ Vec.cpt K N) : ‖((x.det : Kˣ) : K)‖ = 1 := h.2

theorem value_eq {h r : ℕ} {y : Vec.Pt K × Chars G ℂ_[p]} (cv : E.Conv (algebraMap (NormalClosureIntegers K) ℂ_[p]) r y.2)
    (lim : ∀ (κ : Type) (L : Filter κ) z (x : E.𝔸 (NormalClosureIntegers K)), IsWeakAdicLimit L z x → (∀ᶠ i in L, (z i).Over r r) →
      Tendsto (fun i => E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (z i) y.2) L (𝓝 (E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) x y.2)))
    (lifts : S.Lifts y.2 y.1.χ) {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K} (H : Lip h Ω)
    (P : (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k)) ∈ prods s y.1.χ) {u : ℂ_[p]}
    (ov : ∀ α β, (pm F s S Ω α β).Over r r)
    (hv : ∀ α β, E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (pm F s S Ω α β) y.2 = u * doublePairing F s (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω k)) y.1 α β)
    {a b c d : GL (Fin N) K} (ha : a ∈ compactSubgroupGL K N) (hb : b ∈ compactSubgroupGL K N) (hc : c ∈ compactSubgroupGL K N) (hd : d ∈ compactSubgroupGL K N) (α β) :
    E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (pm F s S (fun k => Ω (a * k.1 * b, c * k.2 * d)) α β) y.2 =
      u * doublePairing F s (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω (a * k.1 * b, c * k.2 * d))) y.1 α β := by
  let Ω₁ := fun k : GL (Fin N) K × GL (Fin N) K => Ω (k.1, c * k.2 * d)
  let U₂ : E.𝔸 (NormalClosureIntegers K) := E.univ (NormalClosureIntegers K) (S.π (c * d).det)⁻¹
  let U₁ : E.𝔸 (NormalClosureIntegers K) := E.univ (NormalClosureIntegers K) (S.π (a * b).det)⁻¹
  have H₁ : Lip h Ω₁ := by simpa [Ω₁] using H.translate (one_mem _) (one_mem _) hc hd
  have P₁ : (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω₁ k)) ∈ prods s y.1.χ := by simpa [Ω₁] using prods_translate P 1 1 c d
  have s₂ (α') := val_sum cv lim (H.hasSum₂ (F := F) (s := s) (S := S) hc hd α' β) (fun β' => ov α' β') (fun β' => hv α' β')
    (hasSum_doublePairing_right P c d α' β)
  obtain ⟨oW, vW⟩ := val_sum cv lim (c := fun α' => cf F a b α' α) (y := fun α' => U₂ * pm F s S Ω₁ α' β) (x := U₂ * (U₁ * pm F s S (fun k => Ω₁ (a * k.1 * b, k.2)) α β))
    (by simpa only [mul_smul_comm] using (H₁.hasSum₁ (F := F) (s := s) (S := S) ha hb α β).mul_left U₂)
    (fun α' => (s₂ α').1) (Y := fun α' => (y.1.χ (c * d).det : ℂ_[p])⁻¹ * doublePairing F s (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (Ω₁ k)) y.1 α' β)
    (fun α' => (s₂ α').2)
    (((hasSum_doublePairing_left P₁ a b α β).mul_left (y.1.χ (c * d).det : ℂ_[p])⁻¹).congr_fun fun _ => mul_left_comm _ _ _)
  let g : G := (S.π (c * d).det)⁻¹ * (S.π (a * b).det)⁻¹
  have eU : U₂ * U₁ = algebraMap (Iwasawa (NormalClosureIntegers K) G) _ (Iwasawa.of (NormalClosureIntegers K) g) := by
    simp only [U₁, U₂, g, ← Units.val_mul, ← map_mul, ← Edge.coe_univ]
  have inv : (E.univ (NormalClosureIntegers K) g⁻¹ : E.𝔸 (NormalClosureIntegers K)) * (U₂ * U₁) = 1 := by
    rw [eU, ← Edge.coe_univ, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  rw [← mul_assoc] at oW vW
  have o : (pm F s S (fun k => Ω₁ (a * k.1 * b, k.2)) α β).Over r r := by
    have := (over_algebraMap (I := E.I (NormalClosureIntegers K)) (T := E.T (NormalClosureIntegers K)) (c := r) (m := 0) (Iwasawa.of (NormalClosureIntegers K) g⁻¹)).mul oW
    rw [← Edge.coe_univ, ← mul_assoc, inv, one_mul, zero_add] at this
    exact this
  rw [eU, Edge.val, Bdry.Conv.val_mul cv (over_algebraMap (c := r) (m := 0) _) o, Bdry.Conv.val_algebraMap cv, ← Edge.val, ev_of] at vW
  have eg : (y.2 g : ℂ_[p]) = (y.1.χ (c * d).det : ℂ_[p])⁻¹ * (y.1.χ (a * b).det : ℂ_[p])⁻¹ := by
    simp only [g, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, lifts _ (det_norm ha), lifts _ (det_norm hb), lifts _ (det_norm hc), lifts _ (det_norm hd), Algebra.algebraMap_self, RingHom.id_apply]
  rw [Algebra.algebraMap_self, RingHom.id_apply, eg] at vW
  refine mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (Units.ne_zero (y.1.χ (c * d).det))) (inv_ne_zero (Units.ne_zero (y.1.χ (a * b).det)))) ?_
  exact vW.trans (by ring)

end ArtinAllFieldsProofs.AnalyticPairing.ShVal
