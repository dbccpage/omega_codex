import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.CoverConductors
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GaussSumTwisting
open HE HR LocalFrobenius BrauerInductionTensorProduct TwistingFormula ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces RankOneTwistsPart01 DifferentAndSwanConductor CoverConductors FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {ka K ka' K' : Type} [Field ka] [Field K] [Algebra ka K] [Field ka'] [Field K'] [Algebra ka' K'] {H : Subgroup (GK K)} {s : ClosureValuationSubring K}
  {j : Cl K' ≃+* Cl K} {i : GK K' ≃ₜ* H} {r : ℕ} {b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}} {pi : B.HPlace ka' K' → K'ˣ}
  {M : Finset (B.HPlace ka' K')} {ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ} {F : GK K → PadicAlgClosure₃ l} {f : B.HDiv ka' K'} {Z S : ValuationSubringSet K} {m : ℕ}
theorem tp (D : CoverFieldWithUniformizers l p H j i r b pi) (hK : HeckeReciprocalRoots) {g K0 om} {ψ : AddChar ka' (PadicAlgClosure₃ l)} (hE : FunctionalEquationEnv g K0 om ψ pi) (hf : PrD f ch) (f0 : f ≠ 0) (hs : f.support ⊆ M)
    (hM : ∀ x, x ∈ M ↔ below (b x).1.out ∈ Z) (h : MatchesFrobeniusOffPlaces p b pi M ch F) (d : ℕ) {κ : GK K → (PadicAlgClosure₃ l)[X]} (hκ : ∀ g ∈ H, κ g = (1 - C (F g) * X) ^ d) :
    HasLFunctionTopTerm p H Z κ (d * (r * (2 * g - 2 + f.deg) + (∑ x ∈ M \ f.support, r * x.deg : ℕ)))
      (((Nat.card ka' : PadicAlgClosure₃ l) ^ (g - 1) * GsD ψ om pi K0 ch⁻¹ f * ∏ x ∈ M \ f.support, -(ch (piE pi (Finsupp.single x 1)) : PadicAlgClosure₃ l)) ^ d) := by
  obtain ⟨a1, a2, _, _, -⟩ := D.bs
  obtain ⟨B, b1, b2, b3, b4⟩ := hK l p a1 a2 ka' K' g K0 om ψ pi hE f ch hf f0
  obtain ⟨x, -⟩ := Finsupp.support_nonempty_iff.2 f0
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun e => frobeniusDegree_ne_zero D.ek D.op (b x).2 (by rw [D.dg, e, zero_mul])
  obtain ⟨P, c1, c2⟩ := eul f.support M hs (fun x => x.deg) (fun x => (ch (piE pi (Finsupp.single x 1)) : PadicAlgClosure₃ l)) (fun _ => Units.ne_zero _) r hr
    (fun x => (D.ba.2.2.2.2.2.2.1 x).1) (fun n => (((Set.finite_lt_nat n).biUnion fun k _ => D.fn k).preimage (f := fun x => (b x).1)
      (Subtype.val_injective.comp b.injective).injOn).subset fun x hx => Set.mem_biUnion hx ⟨(b x).2, D.dg x⟩)
    B (fun y hy e => by simpa [e] using b2 y hy) (fun m hm => by simpa only [tS, mul_one] using (b1 m hm).1) d
  refine ⟨P, 1, ⟨by simp, fun n => ?_⟩, c1.2.1 ▸ c1.2.2, by simp, by rw [c1.1, ← b3]; simp, ?_⟩
  · rw [fpr b _ fun o e => by simp [IsPlaceOff, e]]
    convert c2 n using 4
    funext x
    simp only [IsPlaceOff, ← hM, D.dg, eq_true (b x).2, true_and]
    exact finprod_congr fun hx => by rw [hκ _ (H.inv_mem (fm D x)), h x hx.1]
  · rw [c1.2.1, b4, ← mul_assoc ((-1) ^ _), ← mul_pow]; simp
def HasLocalShapeWithDifferential (S : ValuationSubringSet K) (m : ℕ) (y : Cl K) (D : ClosureValuationSubring K → ℤ) : Prop := ∀ s ≠ ⊤, IsOrderOfDifferential ⊤ y s (if below s ∈ S then -2 * m else D s) ∧ (below s ∉ S → y ∈ s) ∧
  (below s ∈ S → ∀ t, IsUniformizerFixedBy ⊤ s t → s.valuation y = s.valuation t ^ (1 - 2 * m : ℤ))
theorem lc (hD : DD) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hm : 1 ≤ m) (hp : ¬ p ∣ 2 * m - 1) (φ : K) (D : B.HDiv ka K) (D' : ClosureValuationSubring K → ℤ) (e : ∀ (x : P ka K) s, below s = x.1 → D' s = D x)
    (h : ∀ (V : P ka K) t, B.IsUnif V t → (V.1 ∈ S → D V = 0 ∧ V.1.valuation φ * V.1.valuation t ^ (2 * m - 1) = 1) ∧
    (V.1 ∉ S → φ ∈ V.1 ∧ ∀ δ : Derivation ka K K, δ t = 1 → V.1.valuation (δ φ) = V.1.valuation t ^ D V)) : HasLocalShapeWithDifferential S m (algebraMap K _ φ) D' := by
  intro s hs
  obtain ⟨_, -, _, _, hK⟩ := id hB
  obtain ⟨v, hv⟩ := exists_place_eq_below (ka := ka) hs
  obtain ⟨t, ht⟩ := (base_holds ka K hK).1 v
  obtain ⟨n, hn⟩ : ∃ n, 2 * m - 1 = n + 1 := ⟨2 * m - 2, by omega⟩
  rw [hn] at h hp
  refine ⟨dd hD hB _ ft hv.symm ht fun δ d1 d2 => ?_, fun z => show φ ∈ below s from hv ▸ ((h v t ht).2 (hv ▸ z)).1, fun z t ht => ?_⟩
  · rw [← hv]
    split_ifs with z
    swap
    · rw [e v s hv.symm]; exact ((h v t ht).2 z).2 δ d1
    have u := ((h v t ht).1 z).2
    rw [← map_pow, ← map_mul] at u
    have n1 : v.1.valuation ((n + 1 : ℕ) : K) = 1 := by
      rw [← map_natCast (algebraMap ka K)]
      have n0 : ((n + 1 : ℕ) : ka) ≠ 0 := fun z => hp ((CharP.cast_eq_zero_iff ka p _).1 z)
      refine le_antisymm ((v.1.valuation_le_one_iff _).2 (v.2.1 _)) ?_
      have := (v.1.valuation_le_one_iff _).2 (v.2.1 ((n + 1 : ℕ) : ka)⁻¹)
      rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by rwa [Valuation.ne_zero_iff, _root_.map_ne_zero]))] at this
    have q : v.1.valuation (δ φ * t ^ (n + 2)) = v.1.valuation (-((n + 1 : ℕ) * (φ * t ^ (n + 1)))) := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      have : δ φ * t ^ (n + 2) - -((n + 1 : ℕ) * (φ * t ^ (n + 1))) = δ (φ * t ^ (n + 1)) * t := by
        simp [d1]; ring
      rw [this, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, n1, u, one_mul]
      exact (mul_le_of_le_one_left' ((v.1.valuation_le_one_iff _).2 (d2 _ ((v.1.valuation_le_one_iff _).1 u.le)))).trans_lt ht.1
    rw [Valuation.map_neg, map_mul, map_mul, n1, u, one_mul, map_pow] at q
    rw [eq_inv_of_mul_eq_one_left q, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  · obtain ⟨t, rfl⟩ := (ft t).1 ht.1
    have u := ((h v t ((uf_map_iff_isUnif _ ft v hv.symm t).1 ht)).1 (hv ▸ z)).2
    rw [hv] at u
    refine (comap_valuation_eq_zpow_iff _ _ _ _ _).1 ((eq_inv_of_mul_eq_one_left u).trans ?_)
    rw [← zpow_natCast, ← zpow_neg]; congr 1; omega
theorem st (D : CoverFieldWithUniformizers l p H j i r b pi) (hD : DD) (hF : DifferentInCovers) (hA : A0) (hG : G5) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hs : s ≠ ⊤) {φ : K} {D' : ClosureValuationSubring K → ℤ} (L : HasLocalShapeWithDifferential S m (algebraMap K _ φ) D')
    {y : Cl K} {ψ₀ : AddChar (Cl K) (PadicAlgClosure₃ l)} (h1 : ψ₀ 1 ≠ 1) (hy : y ^ p - y = algebraMap K _ φ) {c₀ : GK K → PadicAlgClosureIntegers₅ l} {J} (hc : IsOpenKernelRepresentation ⊤ J (o1 c₀))
    (h2 : ∀ g, up _ c₀ g = ψ₀ (g y - y)) (hM : ∀ x, x ∈ M ↔ below (b x).1.out ∈ S) {n : ℕ} (hn : 2 * n + 1 ≤ m) (hk : ∀ v ∈ M, kk H (b v).1.out ≤ n * ee H (b v).1.out) :
    ∃ (g : ℤ) (K0 : B.HDiv ka' K') (om : _) (ψ : AddChar ka' (PadicAlgClosure₃ l)) (c : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ), FunctionalEquationEnv g K0 om ψ pi ∧ MatchesFrobeniusOffPlaces p b pi M c (up _ c₀) ∧
      (∀ v ∉ M, K0 v = ee H (b v).1.out * D' (b v).1.out + kk H (b v).1.out) ∧ (∀ v ∈ M, n * ee H (b v).1.out < -K0 v) ∧
      ∀ f₁ f₂ (χ μ : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ), PrD f₁ χ → Disjoint f₁.support M → IsHeckeCharacterModDivisor f₂ μ → f₂.support ⊆ M → (∀ v ∈ M, f₂ v ≤ n * ee H (b v).1.out) →
        PrD (f₁ - K0.filter (· ∈ M)) (c * χ * μ) ∧ GsD ψ om pi K0 (c * χ * μ)⁻¹ (f₁ - K0.filter (· ∈ M)) =
          GsD ψ om pi K0 (c * χ)⁻¹ (f₁ - K0.filter (· ∈ M)) * μ (piE pi (f₁ + K0.filter (· ∉ M))) := by
  have fφ := (ft _).2 ⟨φ, rfl⟩
  obtain ⟨a, ha⟩ := (D.fx _).1 (fixedBy_of_le le_top fφ)
  rw [ha] at L fφ hy
  have e1 : ∀ v, (1 : ℤ) ≤ ee H (b v).1.out := fun v => by have := (D.ek H D.op _ (b v).2).2.2.1; omega
  have m1 : (1 : ℤ) ≤ m := by omega
  have n1 : (2 * n + 1 : ℤ) ≤ m := by omega
  have po : ∀ v ∈ M, ∀ t, B.IsUnif v t → v.1.valuation a = v.1.valuation t ^ (ee H (b v).1.out * (1 - 2 * m) : ℤ) := fun v hv t ht => by
    obtain ⟨-, -, -, ⟨u, hu, -⟩, z⟩ := kk_spec₂ hD hF hB D.op (b v).2
    rw [← D.comapEqPlace₂, comap_valuation_eq_zpow_iff, (L _ (b v).2).2.2 ((hM v).1 hv) u hu, z u _ hu ((uf_map_iff_isUnif _ D.fx v (D.comapEqPlace₂ v) t).2 ht), zpow_mul, zpow_natCast]
  obtain ⟨η, -, hη⟩ := ex_et (i := i) (isOpenKernelRepresentation_mono hc D.op le_top subset_rfl)
  have z := fun s hs n => (kk_spec₂ hD hF hB D.op hs).2.1 _ _ n fφ (L s hs).1
  have X := hA l p ka' K' D.bs pi M a (j.symm y) (ψ₀⁻¹.compAddMonoidHom j.toAddMonoidHom) η D.un
    (fun v => ⟨fun hv => ?_, fun hv => by_contra fun e => hv (D.comapEqPlace₂ v ▸ (L _ (b v).2).2.1 (mt (hM v).2 e))⟩)
    (exists_derivation_ne_zero_of_order hD D.bs _ D.fx (pl D hs) ((z s hs _).2 rfl) fun e => succ_ne_self _ ((z s hs _).1 e))
    (j.injective (by simpa [ph] using hy)) (by simpa [AddChar.map_neg_eq_inv] using h1) fun g => ?_
  · obtain ⟨g, K0, om, ψ, f, c, b1, b2, b3, b4, b5, b6⟩ := X
    have k0 := fun v => (z _ (b v).2 _).1 (dd hD D.bs _ D.fx (D.comapEqPlace₂ v) (D.un v) fun δ e _ => b2 v δ e)
    simp only [← hM] at k0
    have k1 : ∀ v ∈ M, (n * ee H (b v).1.out : ℤ) < -K0 v - m * ee H (b v).1.out := fun v hv => by
      have := hk v hv; have := e1 v
      rw [k0 v, if_pos hv]; nlinarith
    obtain ⟨a1, a2, _, _, -⟩ := D.bs
    refine ⟨g, K0, om, ψ, c, b1, gal D b5 hη, fun v hv => by rw [k0 v, if_neg hv], fun v hv => by have := k1 v hv; have := e1 v; nlinarith,
      fun f₁ f₂ χ μ c1 c2 c3 c4 c5 => hG l p a1 a2 ka' K' g K0 om ψ pi b1 M (fun v => m * ee H (b v).1.out) f f₁ f₂ c χ μ b3 b4
        (fun u hu => b6 u (fun v => m * ee H (b v).1.out) fun v => ?_) c1 c2 c3 c4 fun v hv => ?_⟩
    · have := hu v
      split_ifs at this ⊢ with hv
      · exact ⟨this, BoundedPoleProjection.mono (fun t ht => (po v hv t ht).le) (by have := e1 v; nlinarith)⟩
      · exact this
    · have := k1 v hv; have := e1 v; have := c5 v hv
      have : (0 : ℤ) ≤ n := by omega
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rw [← ValuationSubring.valuation_le_one_iff, not_le, po v hv _ (D.un v)]
    exact one_lt_zpow_of_neg₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero v (D.un v))) (D.un v).1 (by have := e1 v; nlinarith)
  · have := congrArg (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l)) ((isMultiplicativeOn_rankOne_iff.1 hc.1).2 (i g).1⁻¹ trivial (i g).1 trivial)
    rw [inv_mul_cancel, (isMultiplicativeOn_rankOne_iff.1 hc.1).1, map_one, map_mul] at this
    rw [hη, show up _ c₀ _ = _ from eq_inv_of_mul_eq_one_left this.symm, show algebraMap _ _ _ = _ from h2 _, ← AddChar.map_neg_eq_inv]
    simp [D.ji]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.GaussSumTwisting
