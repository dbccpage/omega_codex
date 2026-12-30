import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {n : ℕ}
theorem topPowerAction_comp {c c' : Q → Q} {u u' : ℤ_[p]} (h : ActsOnExteriorPowerBy p O n c u) (h' : ActsOnExteriorPowerBy p O n c' u') : ActsOnExteriorPowerBy p O n (c ∘ c') (u * u') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  refine ⟨fun x hx => h1 _ (h3 x hx), fun l x hl => ?_⟩
  rw [mul_assoc, ← h4 l x hl]
  exact h2 l (fun k => ⟨_, h3 _ (x k).2⟩) hl

theorem dt_conj_one {q : Q} (hq : q ∈ O) : ActsOnExteriorPowerBy p O n (fun x => q * x * q⁻¹) 1 := by
  refine ⟨fun x hx => mul_mem (mul_mem hq hx) (inv_mem hq), fun l x _ => ?_⟩
  rw [one_mul]
  refine congrArg _ (Matrix.ext fun i k => congrArg Multiplicative.toAdd ?_)
  change l i (⟨q, hq⟩ * x k * ⟨q, hq⟩⁻¹) = l i (x k)
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem units_pow_sub_one_eq_one_of_pow_eq_one (h2 : p ≠ 2) {u : ℤ_[p]ˣ} (hn : n ≠ 0) (h : u ^ n = 1) : u ^ (p - 1) = 1 :=
  by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ u h2 h').1 n hn h
end

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → p ≠ 2 →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E), Continuous φ →
    IsOpen (Set.range φ) → (∀ s : Ge L, s ∈ MaxProPUnramifiedKernel L C p → s.1 ∈ φ.ker) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → ∀ j : Q →* E, Function.Injective j → Continuous j →
    j.range.Normal → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → ∀ O : OpenSubgroup Q, (O.toSubgroup.map j).Normal →
    ∃ η : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ, Continuous η ∧ (∀ s ∈ Ge L, η s = 1) ∧ ∀ s (c : Q → Q) u, (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) →
      (ActsOnExteriorPowerBy p O.toSubgroup (O.toSubgroup.index * (r - 1) + 1) c u ↔ u = (η s).1)) ↔ CharacterOnTopExteriorPower :=
  ⟨fun H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O hO =>
    H p r K Ω L C hc h2 E φ f1 f2 f3 Q a hF hP j j2 j1 j3 e1 e2 ⟨O, hO⟩,
   fun H p _ r K Ω _ _ _ _ _ L C hc h2 E _ _ _ _ φ f1 f2 f3 Q _ _ _ _ _ a hF hP j j2 j1 j3 e1 e2 O =>
    H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O.toSubgroup O.isOpen⟩

theorem topExteriorPowerCharacter_of_homologyCoordinates (hb : allHomologyCoordinates) (hq : ExtensionTowerCorrespondence) : CharacterOnTopExteriorPower := by
  intro p hp K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 O hO hN
  have : T2Space Q := .of_injective_continuous j2 j1
  obtain ⟨e, ab, b1, b2, -, -, -, b3⟩ := hb p Q r (hq p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3).1 O hO
  obtain ⟨κ, k1, k2, k3⟩ := exists_continuous_conj_mulAut_normal j φ j1 j2 j3 f1
  have k4 : ∀ s, ∀ v ∈ O, κ s v ∈ O := fun s v hv =>
    (Subgroup.mem_map_iff_mem j2).1 (k1 s v ▸ hN.conj_mem _ (Subgroup.mem_map_of_mem j hv) _)
  let d : (Ω ≃ₐ[L] Ω) → ℤ_[p] := fun s => (Matrix.of fun i l => ab (κ s (e l)) i).det
  have hd : ∀ s (c : Q → Q) u, (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → (ActsOnExteriorPowerBy p O (rk O r) c u ↔ u = d s) := fun s c u h => by
    obtain rfl : c = κ s := funext fun x => j2 ((h x).trans (k1 s x).symm)
    exact b3 _ (k4 s) (k2 s).continuousOn (fun v _ v' _ => map_mul _ v v') u
  have d1 : ∀ s, ∀ q ∈ O, j q = φ s → d s = 1 := fun s q hq h =>
    ((hd s _ 1 fun x => by rw [map_mul, map_mul, map_inv, h]).1 (dt_conj_one hq)).symm
  let η : (Ω ≃ₐ[L] Ω) →* ℤ_[p] := ⟨⟨d, d1 1 1 O.one_mem (by simp)⟩, fun s t =>
    ((hd (s * t) _ _ fun x => by simp [k1, mul_assoc]).1 (topPowerAction_comp ((hd s _ _ (k1 s)).2 rfl) ((hd t _ _ (k1 t)).2 rfl))).symm⟩
  have d2 : Continuous d := Continuous.matrix_det (continuous_matrix fun i l =>
    (b2 i).1.comp_continuous (k3 (e l)) fun s => k4 s _ (b1 l))
  refine ⟨η.toHomUnits, Units.continuous_iff.2 ⟨d2, d2.comp continuous_inv⟩, fun s hs => ?_, hd⟩
  obtain ⟨q, hq⟩ := e2.ge hs
  have : O.Normal := Subgroup.comap_map_eq_self_of_injective j2 O ▸ hN.comap j
  obtain ⟨m, hm⟩ := hP ⟨O, hO⟩
  have h1 : η.toHomUnits s ^ p ^ m = 1 := by
    rw [← map_pow]
    exact Units.ext (d1 _ (q ^ p ^ m) (hm ▸ O.pow_index_mem q) (by rw [map_pow, map_pow, hq]))
  have h3 := units_pow_sub_one_eq_one_of_pow_eq_one h2 (pow_ne_zero m hp.out.ne_zero) h1
  exact (pow_eq_one_iff_of_coprime (Nat.Coprime.pow_left m ((Nat.coprime_self_sub_right hp.out.one_le).2 (Nat.coprime_one_right p)))).1 ⟨h1, h3⟩
end ProPGrothendieck.FreeGroupTowers
