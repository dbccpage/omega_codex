import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part27

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p}
theorem o2_mk {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (hy : 2 ≤ 2 * g + n) (V : Subgroup P) (o : IsOpen (V : Set P)) :
    ∃ (h k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) V) (ι : Fin (k + 1) → Fin (n + 1)) (γ : Fin (k + 1) → P) (θ : Fin (k + 1) → ℤ_[p]), 2 ≤ 2 * h + k ∧ (∀ b, θ b ≠ 0) ∧
      (∀ b t, (T.c b (ofAdd t) : P) = γ b * S.c (ι b) (ofAdd (θ b * t)) * (γ b)⁻¹) ∧ ∀ i x, ∃ b, ι b = i ∧ ∃ v ∈ V, ∃ t, x = v * γ b * S.c i t := by
  obtain ⟨⟨k, ι, q, e, cs⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p g (n + 1) P S V (by omega) n.succ_pos o
  obtain ⟨⟨h, T, hk, hT⟩, -⟩ := H k ι q e cs
  obtain ⟨b0, -⟩ := (cs.2 0 1).exists
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := b0.pos; omega⟩
  choose u v hv using hT
  refine ⟨h, k, T, ι, fun b => (v b)⁻¹.1 * q b, fun b => p ^ e b * (u b)⁻¹.1, ?_, fun b => ?_, fun b t => ?_, fun i x => ?_⟩
  · obtain ⟨m, hm⟩ := S.pro ⟨V, o⟩
    have h1 : 0 < V.index := by rw [show V.index = p ^ m from hm]; exact pow_pos (Fact.out : p.Prime).pos _
    have h2 : 0 < V.index * (2 * g + (n + 1) - 2) := Nat.mul_pos h1 (by omega)
    omega
  · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) (Units.ne_zero _)
  · have key : (fun t : ℤ_[p] => (T.c b (ofAdd ((u b).1 * t)) : P)) = fun t => ((v b)⁻¹.1 * q b) * S.c (ι b) (ofAdd (p ^ e b * t)) * ((v b)⁻¹.1 * q b)⁻¹ :=
      continuous_oneParameter_ext (continuous_subtype_val.comp ((T.c b).continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id))))
        ((continuous_const.mul ((S.c (ι b)).continuous_toFun.comp (continuous_ofAdd.comp (continuous_const.mul continuous_id)))).mul continuous_const)
        (fun s t => by rw [mul_add, ofAdd_add, map_mul]; rfl) (fun s t => by rw [mul_add, ofAdd_add, map_mul]; group) (by
          have h0 : (v b).1 * (T.c b (ofAdd (u b).1) : P) * (v b).1⁻¹ = q b * S.c (ι b) (ofAdd (p ^ e b)) * (q b)⁻¹ := hv b
          simp only [mul_one]
          rw [show ((v b)⁻¹.1 * q b) * S.c (ι b) (ofAdd (p ^ e b)) * ((v b)⁻¹.1 * q b)⁻¹ = (v b).1⁻¹ * (q b * S.c (ι b) (ofAdd (p ^ e b)) * (q b)⁻¹) * (v b).1 by
            rw [show ((v b)⁻¹.1 : P) = (v b).1⁻¹ from rfl]; group, ← h0]
          group)
    have := congrFun key ((u b)⁻¹.1 * t)
    simp only at this ⊢
    rwa [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at this
  · obtain ⟨b, ⟨hb, w, hw, t, ht⟩, -⟩ := cs.2 i x
    exact ⟨b, hb, w * (v b).1, V.mul_mem hw (v b).2, t, by
      show x = w * (v b).1 * ((v b).1⁻¹ * q b) * S.c i t
      rw [ht]; group⟩
theorem orbifold_cusp_monodromy_condition (hA : IsFiniteIndexLocalAction j κ r) {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) (nv : OrbifoldSurfaceGroup.NotVirtuallyCommutative P) (hM : SurfaceGroupCondition κ r S) (V : Subgroup P) [nV : V.Normal] (o : IsOpen (V : Set P)) (hV : ∀ e q, q ∈ V → κ e q ∈ V)
    {h k : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) V) (ι : Fin (k + 1) → Fin (n + 1)) (γ : Fin (k + 1) → P) (θ : Fin (k + 1) → ℤ_[p]) (hk : 2 ≤ 2 * h + k)
    (hT : ∀ b t, (T.c b (ofAdd t) : P) = γ b * S.c (ι b) (ofAdd (θ b * t)) * (γ b)⁻¹) : SurfaceGroupCondition (o2K κ V hV) r T := by
  refine ⟨hk, ?_⟩
  have e1 : ∀ᶠ e in 𝓝 (1 : E), ∀ b, (γ b)⁻¹ * κ e (γ b) ∈ V := eventually_all.2 fun b => by
    have c : Continuous fun e => (γ b)⁻¹ * κ e (γ b) := continuous_const.mul (continuous_orbit_of_isFiniteIndexLocalAction hA _)
    exact c.continuousAt.eventually_mem (o.mem_nhds (by simp))
  filter_upwards [o2_b1 hA S nv hM V o, e1] with e h1 h2 b
  obtain ⟨x, hx, ex⟩ := h1 (ι b)
  have ep : κ e (S.c (ι b) (ofAdd (θ b))) = x * S.c (ι b) (ofAdd (((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * θ b)) * x⁻¹ :=
    ProPGrothendieck.MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one (S.c (ι b)) (S.c (ι b)) (κ e).toMonoidHom (continuous_apply_of_isFiniteIndexLocalAction hA e) _ x ex (θ b)
  have mv : κ e (γ b) * x * (γ b)⁻¹ ∈ V := by
    have := nV.conj_mem _ (V.mul_mem (h2 b) hx) (γ b)
    simpa [mul_assoc] using this
  refine isConj_iff.2 ⟨⟨_, mv⟩, Subtype.ext ?_⟩
  show κ e (γ b) * x * (γ b)⁻¹ * (T.c b (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) : P) * (κ e (γ b) * x * (γ b)⁻¹)⁻¹ = κ e (T.c b (ofAdd 1) : P)
  have e3 : κ e (γ b * S.c (ι b) (ofAdd (θ b)) * (γ b)⁻¹) = κ e (γ b) * κ e (S.c (ι b) (ofAdd (θ b))) * (κ e (γ b))⁻¹ := by simp
  rw [hT, hT, mul_one, e3, ep, mul_comm (θ b)]
  group
omit [Pf P] [Pf E] in
theorem hasWeightsZeroOneKilling_open_subgroup (hW : HasWeightsZeroOneAlong p (κ ·) r Set.univ) (V : Subgroup P) (o : IsOpen (V : Set P)) (hV : ∀ e q, q ∈ V → κ e q ∈ V) : HasWeightsZeroOneKilling (o2K κ V hV) r ⊤ ∅ := by
  intro F hF _
  have F1 : F 1 = 0 := by simpa using hF.2.2 1 trivial 1 trivial
  let f : (⟨V, o⟩ : OpenSubgroup P) →* Multiplicative ℂ_[p] :=
    { toFun := fun u => ofAdd (F u)
      map_one' := by rw [show F (1 : (⟨V, o⟩ : OpenSubgroup P)) = 0 from F1]; rfl
      map_mul' := fun a b => by rw [← ofAdd_add]; exact congrArg _ (hF.2.2 a trivial b trivial) }
  have := hW ⟨V, o⟩ f (continuous_ofAdd.comp hF.1)
  refine Submodule.span_mono ?_ this
  rintro ψ ⟨c, a, m, hm, ev⟩
  exact ⟨fun _ h => h.elim, m, hm, ⟨c, fun x hx => (hx trivial).elim, fun x _ y _ => a x y⟩, ev.mono fun e he y => he trivial y _ rfl⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
