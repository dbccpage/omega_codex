import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Flags
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.FixedIntegralElement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function R.Setting

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {K : Type} [Field K] [CharZero K] {L : D.Layer} {Q : Finset D.Probe}
  {lam lam' : ℤ_[p]ˣ} {F F' : Forms D K} {w w' : Lifts D K}

omit [CharZero K] in
theorem Good.equiv (h : Good L Q F lam w) (rg : Rigid L.cGal L.r (w L Q)) {v} (k : IsPair L.r (F.lay L Q) v) :
    ∃ (d : L.Places Q → K) (e u : ℤˣ), (∀ z, d z ≠ 0) ∧ (∀ b, flag v b = (flag (w L Q) b).map (move (cPl L Q) d e)) ∧
      both v = ((u : ℤ) : K) • formPreservingAction (cPl L Q) d e (both (w L Q)) ∧ ∀ X, tensor v X = ((u : ℤ) : K) • formPreservingAction (cPl L Q) d e (tensor (w L Q) X) := by
  obtain ⟨d, e, n, s⟩ := rg.unique v (by simpa only [h.form] using k)
  obtain ⟨u, hu⟩ := exists_eq_sign_smul_gaugeAction cPl_invol h.vec k.pluck n s (by simp [k.form, h.form]) h.exists_ne
  exact ⟨d, e, u, n, flag_eq_map (mono_injective (flipPerm_invol cPl_invol e).surjective (isUnit_flipCoef (fun z => (n z).isUnit) e)) s, hu⟩

omit [CharZero K] in
theorem Good.eqv (h : Good L Q F lam w) (rg : Rigid L.cGal L.r (w L Q)) {v} (k : IsPair L.r (F.lay L Q) v) (X) :
    Eqv (cPl L Q) (tensor (w L Q) X) (tensor v X) :=
  let ⟨d, e, u, n, x⟩ := h.equiv rg k; ⟨d, e, u, n, x.2.2 X⟩

theorem Good.conj [IsAlgClosed K] (h : Good L Q F lam w) (rg : Rigid L.cGal L.r (w L Q)) {ℋ P v} (k : HolUpTo ℋ P L.r (F.lay L Q) v) (σ : K ≃+* K)
    (hσ : ∀ x ∈ ℋ, σ x = x) {X a} (hX : Fits L.r X) (ha : tensor (w L Q) X a ≠ 0) : ∃ (d : L.Places Q → K) (e u : ℤˣ), (∀ z, d z ≠ 0) ∧
      (∀ b, flag (w.map σ.toRingHom L Q) b = (flag (w L Q) b).map (move (cPl L Q) d e)) ∧
      σ.toRingHom ∘ tensor (w L Q) X = ((u : ℤ) : K) • formPreservingAction (cPl L Q) d e (tensor (w L Q) X) := by
  obtain ⟨v', k', x⟩ := k.conj σ hσ
  obtain ⟨d, e, u, n, eq⟩ := (x X hX ▸ h.eqv rg k' X).trans cPl_invol (((h.eqv rg k.1 X).map σ.toRingHom).symm cPl_invol)
  have g := h.map σ.toRingHom
  exact ⟨d, e, u, n, flag_eq_of_tensor (a := a) h.vec g.vec h.rank g.rank hX (by rw [tensor_map]; simpa) (flipPerm_invol cPl_invol e).surjective
    (isUnit_flipCoef (fun z => (n z).isUnit) e) ((tensor_map ..).trans (eq.trans (smul_smul _ _ _))), eq⟩

variable (L Q F lam w) in
structure IsRigidSolution : Prop where
  good : Good L Q F lam w
  top : Good ⊤ Q F lam w
  rigid : Rigid L.cGal L.r (w L Q)
  rigid_top : Rigid (⊤ : D.Layer).cGal (⊤ : D.Layer).r (w ⊤ Q)

namespace IsRigidSolution
variable (h : IsRigidSolution L Q lam F w)
include h

theorem signs (g : Good L Q F' lam' w') {d e d' e'} (n : ∀ z, d z ≠ 0) (n' : ∀ z, d' z ≠ 0)
    (hL : ∀ b, flag (w' L Q) b = (flag (w L Q) b).map (move (cPl L Q) d e))
    (hT : flag (w' ⊤ Q) true = (flag (w ⊤ Q) true).map (move (cPl ⊤ Q) d' e')) (u : ℤˣ) (m Ω) :
    orbitSum₂ (cPl L Q) (under le_top) m (((u : ℤ) : K) • formPreservingAction (cPl L Q) d e Ω) = orbitSum₂ (cPl L Q) (under le_top) m Ω := by
  suffices ∃ k ≠ (0 : K), ∃ s : (⊤ : D.Layer).Places Q → ℤˣ, d = fun z => k * (s (under le_top z) : ℤ) by
    obtain ⟨k, nk, s, rfl⟩ := this
    rw [gaugeAction_signs nk, orbitSum_act cPl_invol under_cPl₂]
  have one := h.rigid.once (fun z => (d (fl (cPl L Q) e z))⁻¹ * (d' ∘ under le_top) (fl (cPl L Q) e z)) (e * e')
    (fun z => mul_ne_zero (inv_ne_zero (n _)) (n' _)) fun v hv => by
      rw [show v ∘ Sum.map Prod.fst Prod.fst = (v ∘ two Prod.fst) ∘ two (under (le_top : L ≤ ⊤)) by ext (k | k) <;> rfl] at hv ⊢
      obtain ⟨x, hx, eq⟩ := (hL _).le (g.flag_pull le_top _ _ (hT.ge ⟨_, h.good.of_pull h.top le_top hv, rfl⟩))
      rw [← move_move cPl_invol, ← move_pull, ← eq, move_inv cPl_invol n]; exact hx
  have lab (z z') (x : under le_top z = under le_top z') : d z = d z' := by
    simpa [fl_involutive cPl_invol e _, x, n'] using one (fl (cPl L Q) e z) (fl (cPl L Q) e z')
  have sq := h.rigid.once (fun z => d z * d (cPl L Q z)) 1 (fun z => mul_ne_zero (n _) (n _)) fun v hv => h.good.mem_iff.2 fun z hz => by
    have := g.mem_iff.1 ((hL _).ge ⟨_, hv, rfl⟩) _ ((hL _).ge ⟨_, hz, rfl⟩)
    rwa [form_move cPl_invol, (isUnit_sign e).mul_right_eq_zero] at this
  simp only [lab _ _ (under_cPl₂ _), mul_self_eq_mul_self_iff] at sq
  obtain _ | ⟨⟨z₀⟩⟩ := isEmpty_or_nonempty (L.Places Q)
  · exact ⟨1, one_ne_zero, 1, Subsingleton.elim _ _⟩
  classical
  refine ⟨_, n z₀, fun P => if ∃ z, under le_top z = P ∧ d z = d z₀ then 1 else -1, funext fun z => ?_⟩
  beta_reduce; split_ifs with x
  · obtain ⟨y, a, b⟩ := x; simp [← b, lab _ _ a]
  · simpa using (sq z z₀).resolve_left fun e => x ⟨z, rfl, e⟩

theorem orbitSum_eq_of_forms_eq (g : Good L Q F' lam' w') (gT : Good ⊤ Q F' lam' w') (eq : ∀ M, M = L ∨ M = ⊤ → F'.lay M Q = F.lay M Q) (m) :
    orbitSum₂ (cPl L Q) (under le_top) m (both (w' L Q)) = orbitSum₂ (cPl L Q) (under le_top) m (both (w L Q)) ∧
    ∀ X, orbitSum₂ (cPl L Q) (under le_top) m (tensor (w' L Q) X) = orbitSum₂ (cPl L Q) (under le_top) m (tensor (w L Q) X) := by
  obtain ⟨d, e, u, n, f, a, b⟩ := h.good.equiv h.rigid (eq _ (.inl rfl) ▸ g.toIsPair)
  obtain ⟨d', e', _, n', f', -⟩ := h.top.equiv h.rigid_top (eq _ (.inr rfl) ▸ gT.toIsPair)
  simp only [a, b, h.signs g n n' f (f' _), implies_true, and_self]

variable [IsAlgClosed K]

theorem mem_of_hol {ℋ : Subring K} [IsIntegrallyClosed ℋ] {P P' v v'} (hP : P ∈ ℋ) (hv : HolUpTo ℋ P L.r (F.lay L Q) v)
    (hv' : HolUpTo ℋ P' (⊤ : D.Layer).r (F.lay ⊤ Q) v') {X} (hX : Fits L.r X) (m) :
    P ^ List.length m * orbitSum₂ (cPl L Q) (under le_top) m (tensor (w L Q) X) ∈ ℋ := by
  rw [← orbitSum_smul_eq_pow_length_mul]
  by_cases z : ∀ a, tensor (w L Q) X a = 0
  · exact orbitSum_mem_subring (by simp [z]) m
  obtain ⟨a, ha⟩ := not_forall.1 z
  obtain ⟨X', a', hX', ha'⟩ := exists_tensor_ne_zero h.top.vec h.rigid_top.rank
  refine Subtype.range_coe.le (mem_range_of_fixed ℋ.subtype_injective (orbitSum_mem_subring (A := integralClosure ℋ K) (fun b => ?_) m) fun σ hσ => ?_)
  · by_contra n
    have : IsIntegrallyClosedIn (integralClosure ℋ K).toSubring K := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℋ K) K)
    obtain ⟨V, le, nV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℋ K).toSubring) n
    obtain ⟨d, n, hd⟩ := hv.null V fun x hx => le ((integralClosure ℋ K).algebraMap_mem ⟨x, hx⟩)
    refine nV (mem_of_eqv cPl_invol h.good.vec h.good.iso h.good.rank hX V (galPerm L Q)
      (fun z => ⟨L.cGal z.2 * z.2⁻¹, by ext <;> simp [galPerm]⟩) (h.good.tensor_inv X)
      ((h.good.eqv h.rigid hv.1 X).trans cPl_invol ⟨d, 1, 1, n, rfl⟩) (fun a => ?_) b)
    simpa [formPreservingAction, flipCoef, div_eq_inv_mul] using hd X hX a
  obtain ⟨d, e, u, n, f, eq⟩ := h.good.conj h.rigid hv σ (fun x hx => hσ ⟨x, hx⟩) hX ha
  obtain ⟨d', e', _, n', f', -⟩ := h.top.conj h.rigid_top hv' σ (fun x hx => hσ ⟨x, hx⟩) hX' ha'
  rw [orbitSum_smul_eq_pow_length_mul, map_mul]
  refine congrArg₂ _ (hσ ⟨_, pow_mem hP _⟩) ((orbitSum_map σ.toRingHom ..).symm.trans ?_)
  rw [eq, h.signs (h.good.map σ.toRingHom) n n' f (f' _)]

end IsRigidSolution

theorem IsRigidSolution.rational [IsAlgClosed K] {𝔸 : Type} [CommRing 𝔸] [IsDomain 𝔸] [IsIntegrallyClosed 𝔸] [Algebra 𝔸 K] [FaithfulSMul 𝔸 K]
    [Algebra.IsAlgebraic 𝔸 K] {F : Forms D 𝔸} {A : Set 𝔸} (h : IsRigidSolution L Q lam (F.map (algebraMap 𝔸 K)) w) (an : F.Analytic A L Q)
    (ex : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (j : 𝔸 →+* K), Injective j → ∃ lam w, IsRigidSolution L Q lam (F.map j) w) :
    Rational (algebraMap 𝔸 K '' A) (Set.range (algebraMap 𝔸 K)) (w L Q) := by
  have inj := FaithfulSMul.algebraMap_injective 𝔸 K
  have fix (σ : K ≃+* K) (hσ : ∀ a ∈ F.coeffs L Q, σ (algebraMap _ _ a) = algebraMap _ _ a) :=
    h.orbitSum_eq_of_forms_eq (h.good.map σ.toRingHom) (h.top.map _) fun M hM => funext₂ fun t J => hσ _ ⟨M, hM, t, J, rfl⟩
  unfold Lifts.map at fix
  simp only [both_map, tensor_map, orbitSum_map] at fix
  let B := Subring.closure (F.coeffs L Q)
  have int (t a) : w L Q t a ∈ integralClosure B K := isIntegral_of_isLagr (h.good.isLagrangianPlucker_of_solves t) _
    (fun J => ⟨⟨_, Subring.subset_closure ⟨L, .inl rfl, t, J, rfl⟩⟩, (h.good.form t J).symm⟩) a
  have int' (t a) : w L Q t a ∈ integralClosure 𝔸 K := IsIntegral.tower_top (R := B) (int t a)
  refine ⟨fun m => mem_range_of_fixed inj (orbitSum_mem_subring (fun _ => mul_mem (int' _ _) (int' _ _)) m) fun σ hσ => (fix σ (fun a _ => hσ a) m).1,
    fun X hX m => ?_⟩
  obtain ⟨x, hx⟩ := mem_range_of_fixed inj (orbitSum_mem_subring (tensor_mem int' X) m) fun σ hσ => (fix σ (fun a _ => hσ a) m).2 X
  obtain ⟨a, b, n, e⟩ := exists_frac_of_fixed (j := algebraMap B K) (inj.comp Subtype.coe_injective) (orbitSum_mem_subring (tensor_mem int X) m)
    fun σ hσ => (fix σ (fun a ha => hσ ⟨a, Subring.subset_closure ha⟩) m).2 X
  refine ⟨x, by_contra fun no => ?_, hx⟩
  have e : b * x = a := inj (by rw [map_mul, hx]; exact e)
  obtain ⟨K', _, _, j, ℋ, hj, _, P, hP, no, ⟨v, hv⟩, P', v', hv'⟩ := an m.length x no b b.2 (by simpa using n) (e ▸ a.2)
  let := j.toAlgebra
  have : FaithfulSMul 𝔸 K' := (faithfulSMul_iff_algebraMap_injective _ _).2 hj
  let φ : K →ₐ[𝔸] K' := IsAlgClosed.lift
  have : CharZero K' := charZero_of_injective_ringHom φ.toRingHom.injective
  obtain ⟨lam', w', h'⟩ := ex K' j hj
  have := h'.mem_of_hol hP hv hv' hX m
  rw [← (h'.orbitSum_eq_of_forms_eq (h.good.map φ.toRingHom) (h.top.map _) (fun M _ => funext₂ fun t J => φ.commutes _) m).2, tensor_map, orbitSum_map, ← hx] at this
  exact no (congrArg (P ^ m.length * · ∈ ℋ) (φ.commutes x) |>.mp this)

end ArtinSoluble.L.LagrangianBundles
