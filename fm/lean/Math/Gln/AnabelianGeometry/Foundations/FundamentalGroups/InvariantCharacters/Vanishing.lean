import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.FrobeniusFixedCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Part03
noncomputable section
open Classical Multiplicative
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Vanishing₂
open HE B LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed FoxDerivatives InvariantCharactersPart03
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H : Subgroup (GK K)} {Z : ValuationSubringSet K}
theorem core (h0 : T0) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) {V₀} (v1 : V₀ ∈ Z) (v2 : V₀ ≠ ⊤) {n : ℕ} (s : Fin n → ClosureValuationSubring K)
    (hs : ∀ i, s i ≠ ⊤ ∧ (below (s i) ∈ Z ∧ below (s i) ≠ V₀) ∧ ∀ j, ∀ g ∈ GeometricGaloisSubgroup₇ p H, act g (s i) = s j → i = j) :
    ∃ (J : Type) (_ : Finite J) (x : J → GeometricGaloisSubgroup₇ p H) (e : Fin n → J), Function.Injective e ∧ FrI l {g | g.1 ∈ InertiaOff₂ Z} x ∧ ∀ i, InertAt (x (e i)).1 (s i) ∧
      ∀ (P : Type) [Group P], IsPGroup l P → ∀ f : GeometricGaloisSubgroup₇ p H →* P, IsOpen (f.ker : Set (GeometricGaloisSubgroup₇ p H)) → (∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → f g = 1) →
        ∀ g : GeometricGaloisSubgroup₇ p H, InertAt g.1 (s i) → f g ∈ Subgroup.zpowers (f (x (e i))) := by
  obtain ⟨Z', z1, z2, z3⟩ := big (H := GeometricGaloisSubgroup₇ p H) hB hZ
  obtain ⟨k, L, _, _, _, _, S, b, res, t1, t2, t3, t4, t5, t6, t7, t8, t9, ta, tb, tc, td, -⟩ := h0 l p ka K hB H Z' hH z1
  obtain ⟨-, y1, y2⟩ := z3 k L S b t1 t2 t3 t4 (fun x => (t7 x).2) t8
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (GeometricGaloisSubgroup₇ p H) := isCompact_iff_compactSpace.1 (isClosed_geometric_subgroup hB hH).isCompact
  have := isGalois_proLTower k L (Cl K) l S
  obtain ⟨x₀, rfl⟩ := pt b v2
  let π : Fin n → HPlace k L := fun i => b.symm ⟨mk _ (s i), on (hs i).1⟩
  have π1 : ∀ i, (b (π i)).1 = mk _ (s i) := fun i => by simp only [π, b.apply_symm_apply]
  have π2 : Function.Injective π := fun i j h => by
    obtain ⟨g, hg, e⟩ := (eqv _).trans ((mk_eq _).1 (π1 i).symm) ((mk_eq' _).1 (h ▸ (π1 j).symm))
    exact (hs i).2.2 j g hg e
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ : HPlace k L → ClosureValuationSubring K, (∀ V, mk _ (σ V) = (b V).1) ∧ ∀ i, σ (π i) = s i :=
    ⟨Function.extend π s fun V => (b V).1.out, fun V => by
      by_cases h : ∃ i, π i = V
      · obtain ⟨i, rfl⟩ := h; rw [π2.extend_apply, π1]
      · rw [Function.extend_apply' _ _ _ h]; exact Quot.out_eq _, fun i => π2.extend_apply _ _ _⟩
  have σ3 : ∀ V, below (b V).1.out = below (σ V) := fun V => by rw [← σ1, ob]
  have σ4 : ∀ V y, algebraMap L (Cl K) y ∈ σ V ↔ y ∈ V.1 := fun V y => by
    obtain ⟨g, hg, e⟩ := (mk_eq _).1 (σ1 V)
    rw [← (t7 V).1, ← e, ValuationSubring.mem_comap, mem_act, ((t5 _).2 ⟨y, rfl⟩).2 _ (inv_mem hg)]
  have σ5 : ∀ V, σ V ≠ ⊤ := fun V h => V.2.2 (eq_top_iff.2 fun y _ => (σ4 V y).1 (h ▸ trivial))
  let W : HPlace k L → towerPlace k L (Cl K) l S := fun V => ⟨(σ V).comap (twT k L (Cl K) l S).val.toRingHom,
    fun h => V.2.2 (eq_top_iff.2 fun y _ => (σ4 V y).1 (h.ge (ValuationSubring.mem_top (algebraMap L _ y)))), fun c => (σ4 V _).2 (V.2.1 c)⟩
  obtain ⟨c, r, w, hf, hc⟩ := FrobeniusFixedCharacters.bas ((t7 x₀).2.2 (z2 v1)) (y2 x₀) y1.2.2.2.2.2.2.2 (fun V => W V.1) fun V => ValuationSubring.ext _ _ (σ4 V.1)
  choose τ τ1 τ2 using fun V => lift (isClosed_geometric_subgroup hB hH) _ t5 res ta tb (σ V.1) (c V)
    ((hc V).ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
  have τ3 : ∀ V, InertAt (τ V).1 (σ V.1) := fun V => (in_iff hB (σ5 _)).2 ⟨τ2 V, actsAsFrobeniusPow_zero_of_geometric (τ V).2⟩
  choose ω hω using fun i => ta (w i)
  have st : ∀ V (g : GeometricGaloisSubgroup₇ p H), act g.1 (σ V.1) = σ V.1 → res g ∈ (Subgroup.zpowers (c V)).topologicalClosure := fun V g hg =>
    (hc V).le fun a => by
      have := act_iff.1 hg a.1
      rw [← tb] at this
      exact this
  have de : ∀ (P : Type) [Group P], IsPGroup l P → ∀ f : GeometricGaloisSubgroup₇ p H →* P, IsOpen (f.ker : Set (GeometricGaloisSubgroup₇ p H)) → (∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → f g = 1) →
      ∃ f' : towerGaloisGroup₂ k L (Cl K) l S →* P, IsOpen (f'.ker : Set (towerGaloisGroup₂ k L (Cl K) l S)) ∧ f'.comp res = f := fun P _ hP f f1 f2 =>
    desc res t9 ta f f1 (kr td hP f f1 fun g ⟨u, hu, hg⟩ => f2 g ⟨u, ⟨hu.1, fun h => hu.2 (z2 h)⟩, hg⟩)
  have : Finite ↥(S \ {x₀}) := t8.sdiff
  have πS : ∀ i, π i ∈ S \ {x₀} := fun i => ⟨(t7 _).2.2 (by rw [σ3, σ2]; exact z2 (hs i).2.1.1), fun h => (hs i).2.1.2 (by rw [← σ2, ← σ3, h])⟩
  refine ⟨{V : ↥(S \ {x₀}) // below (σ V.1) ∈ Z} ⊕ Fin r, inferInstance, Sum.elim (fun V => τ V.1) ω,
    fun i => .inl ⟨⟨π i, πS i⟩, by rw [σ2]; exact (hs i).2.1.1⟩, fun i j h => π2 (by simpa using h), fun Q _ _ hQ y => ?_,
    fun i => ⟨σ2 i ▸ τ3 ⟨π i, πS i⟩, fun P _ hP f f1 f2 g hg => ?_⟩⟩
  · obtain ⟨f, ⟨f1, -, f2⟩, f3⟩ := hf Q hQ (Sum.elim (fun V => if h : below (σ V.1) ∈ Z then y (.inl ⟨V, h⟩) else 1) fun i => y (.inr i))
    refine ⟨f.comp res, ⟨f1.preimage t9, ?_, ?_⟩, fun f' ⟨g1, g2, g3⟩ => ?_⟩
    · rintro g ⟨u, ⟨u1, u2⟩, hg⟩
      by_cases h : below u ∈ Z'
      swap
      · simp [tc g ⟨u, ⟨u1, h⟩, hg⟩]
      obtain ⟨V, hV⟩ := b.surjective ⟨mk _ u, on u1⟩
      have e : below (b V).1.out = below u := by rw [hV, ob]
      obtain ⟨a, ha, ea⟩ := (eqv _).trans ((mk_eq _).1 (congrArg Subtype.val hV).symm) ((mk_eq' _).1 (σ1 V))
      have hV' : V ∈ S \ {x₀} := ⟨(t7 _).2.2 (e ▸ h), fun h => u2 (by rw [← e, h]; exact v1)⟩
      have := zp f f1 (st ⟨V, hV'⟩ (⟨a, ha⟩ * g * ⟨a, ha⟩⁻¹) (by
        change act (a * g.1 * a⁻¹) (σ V) = σ V
        rw [← ea, act_mul, act_inv, act_mul, act_iff.2 hg.1]))
      have e2 := f2 (.inl ⟨V, hV'⟩)
      simp only [Sum.elim_inl] at e2
      rw [dif_neg (by rwa [← σ3, e])] at e2
      simpa [e2] using this
    · rintro (V | i)
      · simpa [τ1, V.2] using f2 (.inl V.1)
      · simpa [hω] using f2 (.inr i)
    · obtain ⟨f', g4, rfl⟩ := de Q hQ f' g1 g2
      rw [f3 f' ⟨g4, by simp, ?_⟩]
      rintro (V | i)
      · by_cases h : below (σ V.1) ∈ Z
        · simpa [τ1, h] using g3 (.inl ⟨V, h⟩)
        · simpa [τ1, h] using g2 (τ V) ⟨_, ⟨σ5 _, h⟩, τ3 V⟩
      · simpa [hω] using g3 (.inr i)
  · obtain ⟨f, f3, rfl⟩ := de P hP f f1 f2
    simpa [τ1] using zp f f3 (st ⟨π i, πS i⟩ g (by simp only [σ2]; exact act_iff.2 hg.1))
theorem eig (h0 : T0) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hZ : Z.Finite) (χ : GeometricGaloisSubgroup₇ p H →* Multiplicative ℤ_[l]) (hc : Continuous χ)
    (hI : ∀ g : GeometricGaloisSubgroup₇ p H, g.1 ∈ InertiaOff₂ Z → χ g = 1) (hi : ∀ F ∈ H, ∀ g g' : GeometricGaloisSubgroup₇ p H, g'.1 = F * g.1 * F⁻¹ → χ g' = χ g) (g : GeometricGaloisSubgroup₇ p H) : χ g = 1 := by
  obtain ⟨Z', z1, z2, z3⟩ := big (H := GeometricGaloisSubgroup₇ p H) hB hZ
  obtain ⟨k, L, _, _, _, _, S, b, res, t1, t2, t3, t4, t5, t6, t7, t8, t9, ta, tb, tc, td, te⟩ := h0 l p ka K hB H Z' hH z1
  obtain ⟨y0, y1, -⟩ := z3 k L S b t1 t2 t3 t4 (fun x => (t7 x).2) t8
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (GeometricGaloisSubgroup₇ p H) := isCompact_iff_compactSpace.1 (isClosed_geometric_subgroup hB hH).isCompact
  have := isGalois_proLTower k L (Cl K) l S
  obtain ⟨r, r1, -, -, F, hF, r2⟩ := ConstantFieldCardinality.cst hB H hH
  obtain ⟨ph, p1, p2⟩ := te F r r1 (by simpa using r2 1) fun h => by rw [H.mul_mem_cancel_right (inv_mem hF), H.mul_mem_cancel_left hF]
  obtain ⟨e, he⟩ := FrobeniusFixedCharacters.eig y1 y0 p1
  have : (l : ℤ_[l]) ^ e * toAdd (χ g) = 0 := PadicInt.ext_of_toZModPow.1 fun c => by
    let f : GeometricGaloisSubgroup₇ p H →* Multiplicative (ZMod (l ^ c)) := (AddMonoidHom.toMultiplicative (PadicInt.toZModPow c).toAddMonoidHom).comp χ
    have f1 : IsOpen (f.ker : Set (GeometricGaloisSubgroup₇ p H)) := by
      have : IsOpen (Metric.closedBall (0 : ℤ_[l]) ((l : ℝ) ^ (-c : ℤ))) := IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
      convert this.preimage (continuous_toAdd.comp hc)
      ext a
      rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]; rfl
    obtain ⟨f', f2, f3⟩ := desc res t9 ta f f1 (kr td (fun g => ⟨c, toAdd.injective (by simp [-Nat.cast_pow])⟩) f f1
      fun g ⟨u, hu, hg⟩ => by simp [f, hI g ⟨u, ⟨hu.1, fun h => hu.2 (z2 h)⟩, hg⟩])
    have f4 : ∀ g, toAdd (f' (res g)) = PadicInt.toZModPow c (toAdd (χ g)) := fun g => congrArg toAdd (DFunLike.congr_fun f3 g)
    rw [map_mul, map_pow, map_natCast, map_zero, ← f4]
    refine he c f' f2 (fun a a' h => ?_) _
    obtain ⟨a, rfl⟩ := ta a
    obtain rfl : a' = res ⟨F * a.1 * F⁻¹, conj_mem_geometricSubgroup a.2 (mul_mem (mul_mem hF a.2.1) (inv_mem hF))⟩ := AlgEquiv.ext fun y => Subtype.ext (by
      obtain ⟨y, rfl⟩ := ph.surjective y
      rw [h, tb, p2, p2, tb]; simp)
    exact toAdd.injective (by rw [f4, f4, hi F hF a _ rfl])
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Vanishing₂
