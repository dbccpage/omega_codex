import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.MonomialBoxSpan
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.GenericModule.DifferentialPairingProduct

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {𝒜 σ κ : Type} [CommRing 𝒜] [Fintype σ] [Fintype κ] {U : σ → 𝒜ˣ} {n m : ℕ} {x y g : 𝒜}
def MonomialBoxSums (U : σ → 𝒜ˣ) (n : ℕ) : AddSubmonoid 𝒜 := .closure {x | ∃ a : σ → ℕ, (∀ s, a s ≤ n) ∧ x = ∏ s, (U s : 𝒜) ^ a s}
theorem one_mem_monomialBoxSums : 1 ∈ MonomialBoxSums U n := AddSubmonoid.subset_closure ⟨0, fun _ => Nat.zero_le _, by simp⟩
theorem mul_mem_monomialBoxSums (h : x ∈ MonomialBoxSums U n) (h' : y ∈ MonomialBoxSums U m) : x * y ∈ MonomialBoxSums U (n + m) := by
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | mem x h =>
    induction h' using AddSubmonoid.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact add_mem a b
    | mem y h' =>
      obtain ⟨a, l, rfl⟩ := h; obtain ⟨a', l', rfl⟩ := h'
      exact AddSubmonoid.subset_closure ⟨a + a', fun s => add_le_add (l s) (l' s), by simp [pow_add, Finset.prod_mul_distrib]⟩
theorem prod_mem_monomialBoxSums {τ : Type} (s : Finset τ) {p : τ → 𝒜} (h : ∀ k, p k ∈ MonomialBoxSums U n) : ∏ k ∈ s, p k ∈ MonomialBoxSums U (s.card * n) := by
  induction s using Finset.induction_on with
  | empty => exact one_mem_monomialBoxSums
  | insert k s a i => rw [Finset.prod_insert a, Finset.card_insert_of_notMem a, Nat.succ_mul, mul_comm (p k)]; exact mul_mem_monomialBoxSums i (h k)
theorem prod_pow_mem_monomialSpan {p : κ → 𝒜} (h : ∀ k, p k ∈ MonomialBoxSums U n) {a : κ → ℕ} (l : ∀ k, a k ≤ m) : ∏ k, p k ^ a k ∈ MonomialBoxSums U (card κ * n * m) := by
  rw [mul_assoc]
  refine prod_mem_monomialBoxSums _ fun k => ?_
  have := mul_mem_monomialBoxSums (prod_mem_monomialBoxSums (Finset.range (a k)) fun _ => h k) (one_mem_monomialBoxSums (n := (m - a k) * n))
  rwa [Finset.card_range, ← add_mul, Nat.add_sub_cancel' (l k), mul_one, Finset.prod_const, Finset.card_range, mul_comm m] at this
theorem prod_mul_eq {p q : κ → 𝒜} (h : ∀ k, p k * g = q k * g) (a : κ → ℕ) : (∏ k, p k ^ a k) * g = (∏ k, q k ^ a k) * g := by
  have m : ∀ x y x' y' : 𝒜, x * g = y * g → x' * g = y' * g → x * x' * g = y * y' * g := fun x y x' y' e e' => by linear_combination x * e' + y' * e
  refine Finset.prod_hom_rel (r := fun x y => x * g = y * g) rfl fun k _ _ e => m _ _ _ _ ?_ e
  induction a k with
  | zero => simp
  | succ n i => rw [pow_succ, pow_succ]; exact m _ _ _ _ i (h k)
end
theorem add_core {𝒜 κ Γ I ν K : Type} [CommRing 𝒜] [Fintype κ] [Fintype Γ] [Fintype I] [DecidableEq I] [Fintype ν] [DecidableEq ν] [CommRing K]
    (Pm : 𝒜 →+* Matrix I I ℂ) {B : Subring ℂ} (Λ : B →+* Matrix ν ν K) (U : Bool × κ ⊕ Γ → 𝒜ˣ) (g : 𝒜) (w : Option Bool → κ → 𝒜) (p q r : κ → 𝒜) {C D : ℕ}
    (H : Option Bool → (κ → ℕ) → Matrix I I B) (mem : ∀ J ∈ insert g (Set.range r ∪ Set.range (fun s => (U s).1) ∪ Set.range fun s => (U s)⁻¹.1), ∀ y x, Pm J y x ∈ B)
    (hw : ∀ (i : Bool) k, w i k = U (.inl (i, k))) {E : Subring ℂ} (hc : ∀ c, ∃ t : B, t.1 ∈ E ∧ Pm (U (.inr c)) = t.1 • 1)
    (hH : ∀ i a, (∀ k, a k ≤ D) → (H i a).map (↑) * Pm g = (H i 0).map (↑) * Pm ((∏ k, w i k ^ a k) * g))
    (hp : ∀ k, p k ∈ MonomialBoxSums U C ∧ q k ∈ MonomialBoxSums U C ∧ w none k * q k * g = p k * g ∧ q k * r k * g = 1 * g) :
    ∃ u : Multiplicative (Bool × κ ⊕ Γ → ℤ) →* _, ∃ G : Matrix I I B, G.map (↑) = Pm g ∧
      AdditionLawLevelData (R := K) (fun i a => via Λ (H i a)) ((fun t => (1 : Matrix I I K) ⊗ₖ Λ t) '' {t | t.1 ∈ E}) (card κ * C) D u (via Λ G) := by
  let φ : Matrix I I B →+* Matrix I I ℂ := B.subtype.mapMatrix
  have i : Function.Injective φ := Matrix.map_injective Subtype.val_injective
  let 𝓑 := φ.range.comap Pm
  have mem : ∀ J, _ → J ∈ 𝓑 := fun J a => ⟨fun y x => ⟨_, mem J a y x⟩, rfl⟩
  let ε := RingEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ e => i (congrArg Subtype.val e), φ.rangeRestrict_surjective⟩
  let L : 𝓑 →+* Matrix I I B := ε.symm.toRingHom.comp (Pm.restrict 𝓑 φ.range fun _ a => a)
  have hL : ∀ J, φ (L J) = Pm J := fun J => congrArg Subtype.val (ε.apply_symm_apply _)
  let V : _ → 𝓑ˣ := fun s => ⟨⟨U s, mem _ (by simp)⟩, ⟨(U s)⁻¹.1, mem _ (by simp)⟩, Subtype.ext (U s).mul_inv, Subtype.ext (U s).inv_mul⟩
  let v := blockMatrixHom Λ I
  let u : Multiplicative (Bool × κ ⊕ Γ → ℤ) →* _ := (Units.map (v.comp L).toMonoidHom).comp (.mk' (fun a => ∏ s, V s ^ a.toAdd s) fun a b => by
    simp [_root_.zpow_add, Finset.prod_mul_distrib])
  have hu : ∀ a : _ → ℕ, (u (ofAdd fun s => (a s : ℤ))).1 = v (L (∏ s, (V s).1 ^ a s)) := fun a => by simp [u, -map_prod]
  have hs : ∀ s (n : ℕ), (u (ofAdd (Pi.single s (n : ℤ)))).1 = v (L ((V s).1 ^ n)) := fun s n => by
    rw [show Pi.single s (n : ℤ) = fun t => ((Pi.single s n : _ → ℕ) t : ℤ) from funext fun t => by simp [Pi.single_apply], hu]
    simp [Pi.single_apply, -map_pow]
  have hm : ∀ {n x}, x ∈ MonomialBoxSums U n → ∃ y : 𝓑, y.1 = x ∧ v (L y) ∈ spn (R := K) u n := fun {n x} a => by
    induction a using AddSubmonoid.closure_induction with
    | mem x a =>
      obtain ⟨a, l, rfl⟩ := a
      exact ⟨_, by simp [V], Submodule.subset_span ⟨_, fun s => by simpa using l s, (hu a).symm⟩⟩
    | zero => exact ⟨0, rfl, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨y, rfl, a⟩ := a; obtain ⟨y', rfl, b⟩ := b
      exact ⟨y + y', rfl, by simpa using add_mem a b⟩
  let g' : 𝓑 := ⟨g, mem _ (by simp)⟩
  refine ⟨u, L g', hL _, fun t k n l => ?_, fun c n => ?_, fun a l => ?_⟩
  · have := hH t (Pi.single k n) fun k' => by rw [Pi.single_apply]; split_ifs; exacts [l, Nat.zero_le _]
    rw [hs]; change v _ * v _ = v _ * _ * v _
    simp only [← map_mul]
    refine congrArg v (i ?_)
    simpa [hL, Pi.single_apply, hw, mul_assoc] using! this
  · obtain ⟨t, o, e⟩ := hc c
    refine ⟨t ^ n, E.pow_mem o n, (via_smul Λ _).symm.trans ((congrArg v (i ?_)).trans (hs _ _).symm)⟩
    rw [hL, SubmonoidClass.coe_pow, map_pow, e, smul_pow, one_pow]
    ext y x; change ((t ^ n * (1 : Matrix I I B) y x : B) : ℂ) = _; by_cases h : y = x <;> simp [one_apply, h]
  · obtain ⟨p', e, a₁⟩ := hm (prod_pow_mem_monomialSpan (fun k => (hp k).1) l)
    obtain ⟨q', e', a₂⟩ := hm (prod_pow_mem_monomialSpan (fun k => (hp k).2.1) l)
    refine ⟨_, _, a₁, a₂, ?_, v (L ((∏ k, ⟨r k, mem _ (by simp)⟩ ^ a k) * g')), ?_⟩
    · change v _ * _ * v _ = v _ * _ * v _
      simp only [← map_mul, mul_assoc]
      refine congrArg v (i ?_)
      rw [mul_comm q', map_mul, map_mul, map_mul, map_mul φ, hL, hL, hL, ← mul_assoc]
      refine (congrArg (· * _) (hH none a l)).trans ?_
      rw [mul_assoc, ← map_mul, e', mul_right_comm, ← Finset.prod_mul_distrib]
      simp only [← mul_pow]
      rw [prod_mul_eq fun k => (hp k).2.2.1, ← e]; rfl
    · rw [← map_mul, ← map_mul]
      refine congrArg (fun y => v (L y)) (Subtype.ext ?_)
      simpa [mul_pow, Finset.prod_mul_distrib, e', mul_assoc] using prod_mul_eq (fun k => (hp k).2.2.2) a
theorem inv_mem_sub {I : Type} [Fintype I] [DecidableEq I] {F : Subfield ℂ} {M N : Matrix I I ℂ} (h : M * N = 1) (m : ∀ y x, M y x ∈ F) (y x) : N y x ∈ F := by
  let M' : Matrix I I F := fun y x => ⟨_, m y x⟩
  have d : M'.det ≠ 0 := fun z => (isUnit_det_of_right_inverse h).ne_zero ((F.subtype.map_det M').symm.trans (by rw [z, map_zero]))
  have : F.subtype.mapMatrix M'⁻¹ * M = 1 := by rw [← map_one F.subtype.mapMatrix, ← nonsing_inv_mul M' d.isUnit, map_mul]; rfl
  rw [← left_inv_eq_right_inv this h]; exact (M'⁻¹ y x).2
section
open MumfordTateTateForms.LU MvPolynomial
variable {σ I : Type} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
variable (σ) in
def AnS : Subring ((σ → ℂ) → ℂ) where
  carrier := {F | AnalyticAt ℂ F 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  neg_mem' := AnalyticAt.neg
  one_mem' := analyticAt_const
  zero_mem' := analyticAt_const
variable (σ) in
def AnG : Subring (Germ (𝓝 (0 : σ → ℂ)) ℂ) := (AnS σ).map (Germ.coeRingHom _)
def AnG.mk : AnS σ →+* AnG σ := (Germ.coeRingHom _).restrict _ _ fun F h => ⟨F, h, rfl⟩
theorem AnG.surj : Function.Surjective (AnG.mk (σ := σ)) := fun ⟨_, F, h, rfl⟩ => ⟨⟨F, h⟩, rfl⟩
theorem AnG.eq {F G} (h : F.1 =ᶠ[𝓝 0] G.1) : AnG.mk (σ := σ) F = AnG.mk G := Subtype.ext (Germ.coe_eq.2 h)
theorem AnG.unit {F} (h : F.1 0 ≠ 0) : IsUnit (AnG.mk (σ := σ) F) := .of_mul_eq_one (AnG.mk ⟨F.1⁻¹, AnalyticAt.inv F.2 h⟩) (by
  rw [← map_mul, ← map_one AnG.mk]
  exact AnG.eq (((AnalyticAt.continuousAt F.2).eventually_ne h).mono fun _ a => mul_inv_cancel₀ a))
theorem AnG.exists_germ_ringHom_matrix (T : Matrix I I (MvPolynomial σ ℤ)) (h₀ : T.map constantCoeff = 1)
    (h : T.map (aeval fun i => (X (.inl i) + X (.inr i) : MvPolynomial (σ ⊕ σ) ℤ)) = T.map (rename .inl) * T.map (rename .inr)) :
    ∃ φ : AnG σ →+* Matrix I I ℂ, (∀ F, φ (AnG.mk F) = T.map (differentialPairing F.1)) ∧ ∀ c h, φ (AnG.mk ⟨fun _ => c, h⟩) = c • 1 := by
  have k : ∀ c, T.map (differentialPairing fun _ => c) = c • 1 := fun c => by
    ext y x; rw [map_apply, differentialPairing_const, show constantCoeff (T y x) = _ from congrFun₂ h₀ y x]; simp [one_apply]
  exact ⟨{ toFun F := F.1.liftOn (fun F => T.map (differentialPairing F)) fun _ _ e => congrArg T.map (differentialPairing_congr e)
           map_one' := (k 1).trans (one_smul _ _)
           map_zero' := (k 0).trans (zero_smul _ _)
           map_mul' := AnG.surj.forall₂.2 fun F G => map_differentialPairing_mul F.2 G.2 T h
           map_add' := AnG.surj.forall₂.2 fun F G => Matrix.ext fun _ _ => differentialPairing_add_left F.2 G.2 _ }, fun _ => rfl, fun c _ => k c⟩
end

end TranscendenceDegreeOne.E
