import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HilbertNinetySemilocal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedMatching.SplitPlace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidRelations

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k] {K : Type} [Field K] [NumberField K] [Algebra k K] {m : ℕ}

namespace TwistedTraceAlgebra
section
variable {H H' G G' ι ι' : Type} [Group H] [Group H'] [Group G] [Group G'] {j : H →* G} {φ : G → ℂ} {w : G' → ℂ}
theorem like_sum {j' : H →* G'} (h : Like j φ j' w) (s : Finset ι) (y : ι → H) (c : ℂ)
    (e : ∀ g, ∑ i ∈ s, φ (g * j (y i)) = c * φ g) (g : G') : ∑ i ∈ s, w (g * j' (y i)) = c * w g := by
  have key (u : H → ℂ) : ((∑ i ∈ s, .single (y i) 1 - .single 1 c : H →₀ ℂ).sum fun y c => c * u y) = ∑ i ∈ s, u (y i) - c * u 1 := by
    simpa [Finsupp.linearCombination_apply, -map_sub, -map_sum] using
      show Finsupp.linearCombination ℂ u (∑ i ∈ s, .single (y i) 1 - .single 1 c) = _ by simp
  simpa using sub_eq_zero.1 ((key fun y => w (g * j' y)).symm.trans (h _ (fun g => (key fun y => φ (g * j y)).trans (sub_eq_zero.2 (by simpa using e g))) g))
theorem like_fix {j' : H →* G'} (h : Like j φ j' w) {y : H} (e : ∀ g, φ (g * j y) = φ g) (g : G') : w (g * j' y) = w g := by
  simpa using like_sum h {y} id 1 (by simpa using e) g
theorem like_cos {j' : H' →* G'} {e : H →* H'} (h : Like j φ (j'.comp e) w) (π : H → ι) (π' : H' → ι') (o : ι → H) (o' : ι' → H') (P : Set H) (c : ℂ)
    (fin : (π '' P).Finite) (hπ : ∀ x y, π' (e x) = π' (e y) ↔ π x = π y) (ho : ∀ g x, φ (g * j (o (π x))) = φ (g * j x)) (ho' : ∀ g x, w (g * j' (o' (π' x))) = w (g * j' x))
    (r : ∀ g, ∑ᶠ i ∈ π '' P, φ (g * j (o i)) = c * φ g) (g : G') : ∑ᶠ i ∈ π' '' (e '' P), w (g * j' (o' i)) = c * w g := by
  have σ1 := fun i (hi : i ∈ π '' P) => Function.invFunOn_pos (f := π) (s := P) hi
  rw [← finsum_mem_eq_of_bijOn (s := π '' P) (t := π' '' (e '' P)) (g := fun i => w (g * j' (o' i))) (f := fun i => w (g * j' (e (Function.invFunOn π P i)))) (fun i => π' (e (Function.invFunOn π P i)))
    ⟨fun i hi => ⟨_, ⟨_, (σ1 i hi).1, rfl⟩, rfl⟩, fun a ha b hb c => by rw [← (σ1 a ha).2, ← (σ1 b hb).2]; exact (hπ _ _).1 c, ?_⟩ fun i _ => (ho' _ _).symm]
  · simp only [finsum_mem_eq_finite_toFinset_sum _ fin] at r ⊢
    refine like_sum h _ _ c (fun g => (Finset.sum_congr rfl fun i hi => ?_).trans (r g)) g
    rw [← ho, (σ1 i (fin.mem_toFinset.1 hi)).2]
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (hπ _ _).2 (σ1 _ ⟨x, hx, rfl⟩).2⟩
theorem orb_eq (U : Subgroup H) (t : H) : MulAction.orbit U (t : H ⧸ U) = (↑) '' {x | x * t⁻¹ ∈ U} :=
  Set.ext fun _ => ⟨fun ⟨κ, h⟩ => ⟨κ.1 * t, by simp, h⟩, fun ⟨x, hx, h⟩ => ⟨⟨_, hx⟩, (congrArg QuotientGroup.mk (inv_mul_cancel_right x t)).trans h⟩⟩
theorem out_eq {U : Subgroup H} (h : ∀ κ ∈ U, ∀ g, φ (g * j κ) = φ g) (g : G) (x : H) : φ (g * j (x : H ⧸ U).out) = φ (g * j x) := by
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [e, map_mul, ← mul_assoc, h _ κ.2]
end

theorem finite_iwahori_cosets_para {v : Pl k} (i : Fin m) : ((· • iwahoriSet₅ v m) '' para v i).Finite := by
  obtain ⟨t, ht⟩ := (Braid.top _).1.elim_finite_subcover (s := para v i) (· • iwahoriSet₅ v m) (fun x : AdicGeneralLinear v m => (Braid.top _).2.smul x)
    fun x _ => Set.mem_iUnion.2 ⟨x, 1, (Braid.IwahoriGroup m v).one_mem, mul_one x⟩
  refine (t.finite_toSet.image (· • iwahoriSet₅ v m)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨y, hy, (leftCoset_eq_iff (Braid.IwahoriGroup m v)).2 ((mem_leftCoset_iff y).1 h)⟩

variable (X : CyclicTwistData k K) {v : Pl k} (h : Splits K v) (w : Ov K v)
include h
theorem lo_surj : Function.Surjective (X.lo (m := m) w) := fun y =>
  mp_ex (RingHom.injective _) y (fun _ _ => (X.iso' v h w).1.2 _) fun _ _ => (X.iso' v h w).1.2 _
theorem unif_iff (ϖ : (v.adicCompletion k)ˣ) : Unif w.1 (Units.map (X.loc w.1 v w.2).toMonoidHom ϖ) ↔ Unif v ϖ := by
  refine (((adelic_analysis_basis_statement K).nrm w.1 _).2.1 1).trans (.trans ?_ (((adelic_analysis_basis_statement k).nrm v _).2.1 1).symm)
  rw [(X.iso' v h w).2.1, ← ((X.iso' v h w).2.2 ϖ.val).1]; rfl
theorem lo_stab (y : Fin m → ℝ) (x : AdicGeneralLinear v m) : X.lo w x ∈ stab w.1 y ↔ x ∈ stab v y := by
  refine and_congr ?_ (forall₂_congr fun a b => ?_)
  · rw [← ((X.iso' v h w).2.2 _).1, RingHom.map_det]; rfl
  · rw [(X.iso' v h w).2.1, ← ((X.iso' v h w).2.2 _).1]; rfl
theorem lo_im {P : Set (AdicGeneralLinear v m)} {P' : Set (AdicGeneralLinear w.1 m)} (e : ∀ x, X.lo w x ∈ P' ↔ x ∈ P) : P' = X.lo w '' P := by
  rw [← Set.image_preimage_eq P' (lo_surj X h w)]; exact congrArg _ (Set.ext e)
end TwistedTraceAlgebra

theorem s_carry (X : CyclicTwistData k K) : St_carry X where
  ty m u w δ ϖ h hδ hϖ := by
    obtain ⟨⟨-, su⟩, -, n⟩ := X.iso' u h w
    refine ⟨Units.map (X.loc w.1 u w.2).toMonoidHom δ, _, ⟨fun x hx => ?_, ?_⟩, (unif_iff X h w ϖ).2 hϖ, fun a' x' hx => ?_⟩
    · obtain ⟨x, rfl⟩ := su x
      rw [← hδ.1 x ((n x).1 ▸ hx), ← (n _).2, map_mul]; rfl
    · obtain ⟨x, a, b⟩ := hδ.2
      exact ⟨_, (n x).1.trans_le a, by rw [← (n _).2, map_mul] at b; exact b⟩
    obtain ⟨a, rfl⟩ := su a'
    obtain ⟨x, rfl⟩ := lo_surj X h w x'
    refine ⟨a, x, ⟨(n a).1 ▸ hx.1, fun i j => ?_⟩, rfl, ?_⟩
    · rw [← (n δ.val).1, ← (n (x.val i j)).1, ← (n (_ - _)).1, map_sub]; exact hx.2 i j
    · rw [chi, chi, ← (n _).2]
      congr 2
      simp [sup, apply_ite (X.loc w.1 u w.2)]
  like m v w φ φ' h L := by
    refine ⟨fun a hs => ?_, fun hs => ?_⟩
    · have f : ∀ κ ∈ KO w.1 m, ∀ g, φ' (g * finitePlaceEmbedding w.1 κ) = φ' g := fun κ hκ => by
        obtain ⟨κ, rfl⟩ := lo_surj X h w κ
        exact like_fix L (hs.1 κ ((X.localMap_mem_integralGL_iff h w κ).1 hκ))
      refine ⟨f, fun ϖ' hϖ i h1 hi g => ?_⟩
      obtain ⟨ϖ, rfl⟩ : ∃ ϖ, Units.map (X.loc w.1 v w.2).toMonoidHom ϖ = ϖ' := by
        obtain ⟨x, hx⟩ := (X.iso' v h w).1.2 ϖ'.val
        exact ⟨.mk0 x fun e => ϖ'.ne_zero (by rw [← hx, e, map_zero]), Units.ext hx⟩
      have r := hs.2 ϖ ((unif_iff X h w ϖ).1 hϖ) i h1 hi
      have fin := s_EigenvectorFromZeros_doubleCosetFiniteUnion k v m (RamanujanBound.Statement.heckeMatrix ϖ i)
      have e : (RamanujanBound.Statement.heckeMatrix (Units.map (X.loc w.1 v w.2).toMonoidHom ϖ) i : AdicGeneralLinear w.1 m) = X.lo w (RamanujanBound.Statement.heckeMatrix ϖ i) := by
        ext a b
        simp [RamanujanBound.Statement.heckeMatrix, diagonal_apply, apply_ite (X.loc w.1 v w.2), apply_ite Units.val]
      have eq : (Ideal.absNorm w.1.asIdeal : ℝ) = Ideal.absNorm v.asIdeal := (X.iso' v h w).2.1
      rw [orb_eq] at r fin ⊢
      rw [e, eq, lo_im X h w (P := {x | x * (RamanujanBound.Statement.heckeMatrix ϖ i)⁻¹ ∈ KO v m})
        (P' := {x | x * (X.lo w (RamanujanBound.Statement.heckeMatrix ϖ i))⁻¹ ∈ RamanujanBound.Statement.maximalCompact m w.1}) fun x => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← X.localMap_mem_integralGL_iff h w, map_mul, map_inv]; rfl]
      exact like_cos L _ _ Quotient.out Quotient.out _ _ fin (fun x y => by
        rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]; exact X.localMap_mem_integralGL_iff h w _) (out_eq hs.1) (out_eq f) r g
    · have f : Fix w.1 (finitePlaceEmbedding w.1) (iwahoriSet₅ w.1 m) φ' := fun κ hκ => by
        obtain ⟨κ, rfl⟩ := lo_surj X h w κ
        exact like_fix L (hs.1 κ ((lo_stab X h w _ κ).1 hκ))
      refine ⟨f, fun i => funext fun g => div_eq_zero_iff.2 (.inl ?_)⟩
      rw [lo_im X h w (P := para v i) (P' := para w.1 i) (lo_stab X h w _), ← zero_mul (φ' g)]
      refine like_cos L _ _ (fun C => Classical.epsilon (· ∈ C)) (fun C => Classical.epsilon (· ∈ C)) _ 0 (finite_iwahori_cosets_para i) (fun x y => ?_) (Braid.eps hs.1) (Braid.eps f) (fun g => ?_) g
      · refine (leftCoset_eq_iff (Braid.IwahoriGroup m w.1)).trans (.trans ?_ (leftCoset_eq_iff (Braid.IwahoriGroup m v)).symm)
        rw [← map_inv, ← map_mul]; exact lo_stab X h w _ _
      · rw [zero_mul]; exact (div_eq_zero_iff.1 (congrFun (hs.2 i) g)).resolve_right Braid.q1

end GeneralLinearForms.TwistedTrace
