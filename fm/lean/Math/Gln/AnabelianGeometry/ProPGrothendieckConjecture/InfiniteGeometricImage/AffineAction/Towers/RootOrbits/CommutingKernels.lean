import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.OpenSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LiftPowers

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology Module ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F MulAut Multiplicative
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q} {s k : MulAut Y.Q} {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} {q : ℤ_[p]ˣ}
theorem permutes_roots_up_to_factor (o : IsOpen (U : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) (ne : B ≠ U) (cυ : Continuous fun z : _ × Y.Q => τ z.1 z.2) (hk : τ (ofAdd 1) = k) (hs : Continuous s) (ke : IsOpenInvariant s U) (sB : ∀ b ∈ B, s b ∈ B) {d} (dU : d ∈ U)
    (e : s * k * s⁻¹ = conj d * τ (ofAdd q.1)) (kb : Kb U k B) {r} {c : Fin r → U} (rt : SO.U.HasRootsOnCharacters U k B c) (j) : ∃ i, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l (s (c j)) = l d + zC p q * l (c i) := by
  obtain ⟨y₀, y0⟩ : ∃ y : U, y.1 ∉ B := by_contra fun n => ne (le_antisymm (fun y m => ((st y).1 m).1) fun y m => by_contra fun z => n ⟨⟨y, m⟩, z⟩)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨a', a1, a2⟩ := mem_closure_iff_seq_limit.1 (PadicInt.denseRange_natCast (q : ℤ_[p]))
  choose a a1 using a1
  obtain rfl : (fun ν => ((a ν : ℕ) : ℤ_[p])) = a' := funext a1
  have al : Tendsto (fun ν => (a ν : ℂ_[p])) (hyperfilter ℕ) (𝓝 (zC p q)) := (((SurfaceActionWeightCriterion.continuous_zC.tendsto _).comp a2).congr fun ν => map_natCast _ _).mono_left Nat.hyperfilter_le_atTop
  have tn : ∀ y, Tendsto (fun ν => (conj d * k ^ a ν) y) atTop (𝓝 ((s * k * s⁻¹) y)) := fun y => by
    rw [e]
    have := (cυ.tendsto (ofAdd (q : ℤ_[p]), y)).comp (((continuous_ofAdd.tendsto _).comp a2).prodMk_nhds (tendsto_const_nhds (x := y)))
    refine ((this.const_mul d).mul_const d⁻¹).congr fun ν => ?_
    rw [← hk, ← map_pow, ← ofAdd_nsmul, nsmul_one]; rfl
  have lm' : ∀ f : ℕ → U, ∃ u, Tendsto f (hyperfilter ℕ) (𝓝 u) := fun f => (isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map f) (by simp)).imp fun _ a => a.2
  choose u hu using fun i => lm' fun ν => ⟨d, dU⟩ * c i ^ a ν
  let s' : U →* U := (s.toMonoidHom.comp U.subtype).codRestrict U fun y => (ke.2 y).2 y.2
  have cs : Continuous s' := (hs.comp continuous_subtype_val).subtype_mk _
  have ss : Function.Surjective s' := fun y => ⟨⟨s⁻¹ y, (ke.inv.2 y).2 y.2⟩, Subtype.ext (apply_inv_self _ s _)⟩
  let κ : U → U := fun y => ⟨k y, (kb.2 y).1.2 y.2⟩
  obtain ⟨ψ, c1, c2, c3⟩ := exists_continuous_character_separating_finset₂ o st (insert y₀ (Finset.univ.image₂ (fun i j => u i * (s' (c j))⁻¹) Finset.univ))
  have c4 : ψ y₀ ≠ 1 := fun e => y0 (c3 _ (by simp) e)
  have ψ1 : ψ ≠ 1 := fun e => c4 (by rw [e]; rfl)
  have ψκ : ∀ y, ψ (κ y) = ψ y := fun y => by rw [← inv_mul_cancel_right (κ y) y, map_mul, show ψ (κ y * y⁻¹) = 1 from c2 ((kb.2 y).2 y.2), one_mul]
  have key : ∀ i, ∃ j, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l (s (c j)) = l d + zC p q * l (c i) := fun i => by
    obtain ⟨f, f1, f2, b, f3⟩ := (tfE_iff_exists_eq_apply o kb rt (k' := κ) (fun _ => rfl) c1 ψ1 c2 _).2 ⟨i, rfl⟩
    obtain ⟨g1, g2⟩ := mem_Zc_iff_continuous_cocycle.1 f1
    have bc : ∀ {b : ℂ_[p]}, (fun y => b * (ψ y - 1)) ∈ TwistedCoboundaries ψ := Submodule.mem_span_singleton.2 ⟨_, rfl⟩
    have pw : ∀ m : ℕ, ∃ b, ∀ y, f (κ^[m] y) = ψ (c i) ^ m * f y + b * (ψ y - 1) ∧ ψ (κ^[m] y) = ψ y ∧ (κ^[m] y : Y.Q) = (k ^ m) y := fun m => by
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ob => exact ob.elim fun b' ob => ⟨ψ (c i) * b' + b, fun y => by
          rw [Function.iterate_succ_apply', f3, ψκ, (ob y).1, (ob y).2.1, pow_succ' k, MulAut.mul_apply, ← (ob y).2.2]; exact ⟨by ring, rfl, rfl⟩⟩
    have : FiniteDimensional ℂ_[p] (TwistedCoboundaries ψ) := FiniteDimensional.span_singleton ℂ_[p] fun y => ψ y - 1
    obtain ⟨b, e1⟩ := Submodule.mem_span_singleton.1 ((TwistedCoboundaries ψ).closed_of_finiteDimensional.mem_of_tendsto (b := hyperfilter ℕ) (f := fun ν (y : U) => lex f ((conj d * k ^ a ν) y) - ψ (⟨d, dU⟩ * c i ^ a ν) * f y) (x := fun y : U => lex f ((s * k * s⁻¹) y) - ψ (u i) * f y)
      (tendsto_pi_nhds.2 fun y => ((((continuous_extension_by_zero o g1).tendsto _).comp (tn y)).mono_left Nat.hyperfilter_le_atTop).sub (((c1.tendsto _).comp (hu i)).mul_const _)) (.of_forall fun ν => by
        obtain ⟨b, ob⟩ := pw (a ν)
        refine Set.mem_of_eq_of_mem (funext fun y => ?_) (bc (b := ψ ⟨_, dU⟩ * b - f ⟨_, dU⟩))
        have e := g2 (⟨_, dU⟩ * κ^[a ν] y * ⟨_, dU⟩⁻¹) ⟨_, dU⟩
        rw [inv_mul_cancel_right, g2, map_mul, map_mul, mul_right_comm (ψ ⟨_, dU⟩), ← map_mul, mul_inv_cancel, map_one, one_mul, (ob y).1, (ob y).2.1] at e
        rw [MulAut.mul_apply, ← (ob y).2.2, show lex f (conj d _) = _ from lex_in f (⟨_, dU⟩ * κ^[a ν] y * ⟨_, dU⟩⁻¹), map_mul, map_pow]
        linear_combination -e))
    obtain ⟨j, e2⟩ := (tfE_iff_exists_eq_apply o kb rt (k' := κ) (fun _ => rfl) (ψ := ψ.comp s') (c1.comp cs) (fun ob => c4 ((ss y₀).elim fun y e => e ▸ DFunLike.congr_fun ob y))
      (fun y m => c2 (show (s' y).1 ∈ B from sB _ m)) (ψ (u i))).1 ⟨f ∘ s', mem_Zc_iff_continuous_cocycle.2 ⟨g1.comp cs, fun x y => by simp [g2]⟩, fun ob => f2 (by
        obtain ⟨b, e⟩ := Submodule.mem_span_singleton.1 ob
        exact Submodule.mem_span_singleton.2 ⟨b, funext (ss.forall.2 (congrFun e))⟩), b, fun y => by
        have := congrFun e1 (s' y)
        rw [show (s * k * s⁻¹) (s' y).1 = (s' (κ y)).1 by simp [s', κ], lex_in] at this
        exact eq_add_of_sub_eq' this.symm⟩
    refine ⟨j, fun l h w => ?_⟩
    have := w _ (c3 _ (Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem (Finset.mem_univ i) (Finset.mem_univ j))) (by rw [map_mul, e2, MonoidHom.comp_apply, ← map_mul, mul_inv_cancel, map_one]))
    rw [Subgroup.coe_mul, h.2.2 _ (u i).2 _ (s' (c j))⁻¹.2, Subgroup.coe_inv, form_apply_inv h (s' (c j)).2, add_neg_eq_zero] at this
    have cl := h.1.comp (continuous_subtype_val (p := (· ∈ U)))
    exact this.symm.trans (tendsto_nhds_unique ((cl.tendsto _).comp (hu i)) (((al.mul_const _).const_add (l d)).congr fun ν => by
      simp only [Function.comp_apply, Subgroup.coe_mul, h.2.2 _ dU _ (pow_mem (c i).2 _), Subgroup.coe_pow, SO.U.u_n h (c i).2, nsmul_eq_mul]))
  choose f hf using key
  let φ : Fin r → {l : Y.Q → ℂ_[p] // IsZeroExtendedHom U l ∧ ∀ b ∈ B, l b = 0} → ℂ_[p] := fun i l => l.1 (c i)
  have w : ∀ {i j}, φ i = φ j → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l (s (c i)) = l (s (c j)) := fun e l h z => congrFun e ⟨_, isForm_comp_of_isOpenInvariant h hs ke, fun b m => z _ (sB b m)⟩
  obtain ⟨x, g⟩ := Finite.surjective_of_injective (f := fun x : Set.range φ => ⟨φ (f x.2.choose), _, rfl⟩) (fun x y e => Subtype.ext (x.2.choose_spec.symm.trans (Eq.trans (funext fun l => mul_left_cancel₀ ((map_ne_zero_iff _ zC_injective).2 q.ne_zero)
    (add_left_cancel ((hf _ _ l.2.1 l.2.2).symm.trans ((w (congrArg Subtype.val e) _ l.2.1 l.2.2).trans (hf _ _ l.2.1 l.2.2))))) y.2.choose_spec))) ⟨_, j, rfl⟩
  exact ⟨_, fun l h z => (w (congrArg Subtype.val g) l h z).symm.trans (hf _ l h z)⟩
theorem pow_ker_le_pow_ker_of_commute {Z : Type} [AddCommGroup Z] [Module ℂ_[p] Z] {N T : End ℂ_[p] Z} (c : Commute N T) (E : Submodule ℂ_[p] Z) (a : ∀ z ∈ E, N z ∈ E ∧ T z ∈ E ∧ (N z = 0 → T z = 0)) (j : ℕ) : ∀ z ∈ E, (N ^ j) z ∈ E ∧ ((N ^ j) z = 0 → (T ^ j) z = 0) :=
  j.rec (fun _ m => ⟨m, id⟩) fun j i z m => ⟨pow_succ N j ▸ (i _ (a z m).1).1, fun o => pow_succ T j ▸ (i _ (a z m).2.1).2 ((DFunLike.congr_fun (c.pow_left j).eq z).trans ((a _ (i z m).1).2.2 (by rwa [pow_succ'] at o)))⟩
end ProPGrothendieck.SO.A.B
