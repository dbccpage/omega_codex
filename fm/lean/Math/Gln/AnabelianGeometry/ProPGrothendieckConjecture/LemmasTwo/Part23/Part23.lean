import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p} {V : Subgroup P}
  {g n h k : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n P) (T : CuspidalExtension.ProPSurfaceGroup p h k V)
theorem subgroup_cusp_eq_conj_cusp (hy : 2 < 2 * g + n) {b : Fin k} {i : Fin n} {q : P} {e : ℕ} {u : ℤ_[p]ˣ} {v : V} (hT : ((v * T.c b (ofAdd (u : ℤ_[p])) * v⁻¹ : V) : P) = q * S.c i (ofAdd (p ^ e)) * q⁻¹) :
    ∃ (w : P) (s : ℤ_[p]), (∀ t, (T.c b (ofAdd t) : P) = w * S.c i (ofAdd (s * t)) * w⁻¹) ∧ s * u = p ^ e ∧ q * w⁻¹ ∈ V := by
  obtain ⟨c0, c1, -⟩ := (CuspidalExtension.unitriangular_CU_holds p g n P S hy).2.2 i
  have d1 : S.c i (ofAdd ((p : ℤ_[p]) ^ e)) ≠ 1 := fun o => pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℤ_[p]) ≠ 0) (ofAdd_eq_one.1 (c0 (o.trans (map_one _).symm)))
  obtain ⟨x, -, x1, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n P S _ hy d1
  have hz : ((v : P)⁻¹ * q)⁻¹ * (T.c b (ofAdd (u : ℤ_[p])) : P) * ((v : P)⁻¹ * q) = S.c i (ofAdd (p ^ e)) := by
    have : (v : P) * T.c b (ofAdd (u : ℤ_[p])) * (v : P)⁻¹ = q * S.c i (ofAdd (p ^ e)) * q⁻¹ := hT
    rw [show S.c i (ofAdd ((p : ℤ_[p]) ^ e)) = q⁻¹ * (q * S.c i (ofAdd (p ^ e)) * q⁻¹) * q by group, ← this]
    group
  have hv : q * ((v : P)⁻¹ * q)⁻¹ ∈ V := by simp
  generalize (v : P)⁻¹ * q = w at hz hv
  have cm : Commute (w⁻¹ * (T.c b (ofAdd 1) : P) * w) (S.c i (ofAdd (p ^ e))) := by
    rw [← hz]
    have : Commute (T.c b (ofAdd 1) : P) (T.c b (ofAdd (u : ℤ_[p])) : P) := ((Commute.all (ofAdd (1 : ℤ_[p])) (ofAdd (u : ℤ_[p]))).map (T.c b)).map V.subtype
    have := congrArg (w⁻¹ * · * w) this.eq
    show _ * _ = _ * _
    simpa [mul_assoc] using this
  obtain ⟨t1, h1⟩ := (x1 _).1 cm
  obtain ⟨t2, h2⟩ := (x1 (S.c i (ofAdd 1))).1 ((Commute.all _ _).map _)
  obtain ⟨s, hs⟩ := c1 _ (show Commute (w⁻¹ * (T.c b (ofAdd 1) : P) * w) (S.c i (ofAdd 1)) by rw [h1, h2]; exact (Commute.all _ _).map _)
  have pw := map_apply_ofAdd_eq_conj_of_one (T.c b) (S.c i) V.subtype continuous_subtype_val s.toAdd w (show (T.c b (ofAdd 1) : P) = w * S.c i s * w⁻¹ by rw [← hs]; group)
  refine ⟨w, s.toAdd, pw, ?_, hv⟩
  have := pw u
  rw [show V.subtype (T.c b (ofAdd (u : ℤ_[p]))) = w * (w⁻¹ * (T.c b (ofAdd (u : ℤ_[p])) : P) * w) * w⁻¹ by simp [mul_assoc], hz] at this
  exact (ofAdd.injective (c0 (mul_left_cancel (mul_right_cancel this)))).symm
theorem eventually_subgroup_cusp_conj_in_subgroup (hy : 2 < 2 * g + n) (ax : IsFiniteIndexLocalAction j κ r) (mn : ∀ᶠ e in 𝓝 1, ∀ i, IsConj (S.c i (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ))) (κ e (S.c i (ofAdd 1)))) (oV : IsOpen (V : Set P)) (hV : ∀ e q, κ e q ∈ V ↔ q ∈ V)
    {i : Fin k → Fin n} {w : Fin k → P} {s : Fin k → ℤ_[p]} (hw : ∀ b t, (T.c b (ofAdd t) : P) = w b * S.c (i b) (ofAdd (s b * t)) * (w b)⁻¹) :
    ∀ᶠ e in 𝓝 1, ∀ b, IsConj (T.c b (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ))) (o1_k hV e (T.c b (ofAdd 1))) := by
  have nV := normal_of_action_stable ax hV
  have ck := continuous_uncurry_of_isFiniteIndexLocalAction ax
  have cχ : Continuous fun e : E => ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) := padicCyclotomicChar_cont.comp ax.2.2.2.2.1
  have s1 : ∀ i, ∀ᶠ e in 𝓝 (1 : E), ∀ t, κ e (S.c i (ofAdd 1)) = t * S.c i (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) * t⁻¹ → ∃ m, t * (S.c i m)⁻¹ ∈ V := fun i => by
    have cM : IsClosed {z : E × P | κ z.1 (S.c i (ofAdd 1)) = z.2 * S.c i (ofAdd (padicCyclotomicChar (r z.1) : ℤ_[p]ˣ)) * z.2⁻¹} :=
      isClosed_eq (ck.comp (continuous_fst.prodMk continuous_const)) ((continuous_snd.mul ((S.c i).continuous.comp (continuous_ofAdd.comp (cχ.comp continuous_fst)))).mul continuous_snd.inv)
    have oW : IsOpen (⋃ m, (fun t => t * (S.c i m)⁻¹) ⁻¹' (V : Set P)) := isOpen_iUnion fun m => oV.preimage (continuous_mul_const _)
    have cZ := isClosedMap_fst_of_compactSpace _ (cM.inter (oW.isClosed_compl.preimage continuous_snd))
    refine mem_of_superset (cZ.isOpen_compl.mem_nhds ?_) fun e he t ht => ?_
    · rintro ⟨⟨_, t⟩, ⟨a, b⟩, rfl⟩
      refine b (Set.mem_iUnion.2 ?_)
      obtain ⟨m, rfl⟩ := ((CuspidalExtension.unitriangular_CU_holds p g n P S hy).2.2 i).2.1 t (by
        have : S.c i (ofAdd 1) = t * S.c i (ofAdd 1) * t⁻¹ := by simpa using a
        exact (eq_mul_inv_iff_mul_eq.1 this).symm)
      exact ⟨m, by simp⟩
    · by_contra o
      exact he ⟨(e, t), ⟨ht, fun c => o (Set.mem_iUnion.1 c)⟩, rfl⟩
  have s3 : ∀ b, ∀ᶠ e in 𝓝 (1 : E), κ e (w b) * (w b)⁻¹ ∈ V := fun b =>
    ((ck.comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt (x := (1 : E)) (oV.mem_nhds (by simp))
  filter_upwards [mn, eventually_all.2 s1, eventually_all.2 s3] with e h1 h2 h3 b
  obtain ⟨t, ht⟩ := isConj_iff.1 (h1 (i b))
  obtain ⟨m, hm⟩ := h2 (i b) t ht.symm
  have e1 : κ e (S.c (i b) (ofAdd 1)) = (t * (S.c (i b) m)⁻¹) * S.c (i b) (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) * (t * (S.c (i b) m)⁻¹)⁻¹ := by
    have cc : (S.c (i b) m)⁻¹ * S.c (i b) (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) * S.c (i b) m = S.c (i b) (ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm m⁻¹, inv_mul_cancel_right]
    rw [← ht]
    conv_lhs => rw [← cc]
    group
  generalize t * (S.c (i b) m)⁻¹ = v at hm e1
  have pw := map_apply_ofAdd_eq_conj_of_one (S.c (i b)) (S.c (i b)) (κ e).toMonoidHom (ck.comp (continuous_const.prodMk continuous_id)) _ v e1 (s b)
  refine isConj_iff.2 ⟨⟨κ e (w b) * v * (w b)⁻¹, ?_⟩, Subtype.ext ?_⟩
  · rw [show κ e (w b) * v * (w b)⁻¹ = κ e (w b) * (w b)⁻¹ * (w b * v * (w b)⁻¹) by group]
    exact mul_mem (h3 b) (nV.conj_mem v hm _)
  · show κ e (w b) * v * (w b)⁻¹ * (T.c b (ofAdd _) : P) * (κ e (w b) * v * (w b)⁻¹)⁻¹ = κ e (T.c b (ofAdd 1) : P)
    rw [hw, hw, mul_one, map_mul (κ e), map_mul (κ e), map_inv (κ e), show κ e (S.c (i b) (ofAdd (s b))) = _ from pw, mul_comm (s b)]
    group
end ProPGrothendieck.MotivicMarkedExtensions.W
