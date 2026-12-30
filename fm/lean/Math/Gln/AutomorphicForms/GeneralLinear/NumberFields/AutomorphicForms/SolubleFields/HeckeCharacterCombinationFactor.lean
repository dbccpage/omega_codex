import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.PowerSumInterpolationFactor

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)

namespace Factor
open GeneralLinearForms.Descent Submodule
open GeneralLinearForms.Local (Tr Slices)
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] {R : Sys K → Prop} {Λ : Level K R} {X : Nat.Primes → Slices Λ.H}

theorem every (r : LanglandsGroupStatements.Ring R) (hX : Sliced Λ X) {φ γ} (t : Tr Λ φ γ) (h : R γ) (p) (j : ℕ+) : (X p).E j φ = sm (lr (inductionToRat γ)) p j :=
  cmp _ _ (r.ind _ h) (hX φ γ t).1 ((hX φ γ t).2.mono fun p h j => (h j).trans ((Local.inverseRootsTwistInduction_holds K).1 γ p j).symm) p j

theorem agree (hR : ∀ e, Chr e → R (ch e)) (hX : Sliced Λ X) {φ b} (t : Tr Λ φ b) : ∀ᶠ p in cofinite, ∀ j : ℕ+, ∃ (W : Finset (Pl K)), ∃ y ∈ span ℂ (UnramifiedHeckeCharacterPairs Λ),
    (∀ γ : Sys K, sm γ p j = ∑ w ∈ W, primeDegreeK w * FunctorialLifts₂.ps (j / primeDegreeK w) (γ w)) ∧
    (∀ w ∈ W, y.2 (w, j / primeDegreeK w) = FunctorialLifts₂.ps (j / primeDegreeK w) (b w)) ∧ ∀ u ∈ (X p).T j, φ u = y.1 u := by
  obtain ⟨r, μ, cμ, sep⟩ := famA K
  choose χ tχ _ using fun i => (Local.s_tr K R Λ).chr _ (hR _ (cμ i))
  let g : Fin r → Both Λ := fun i => (χ i, fun a => μ i a.1 ^ a.2)
  let s : Set (Both Λ) := insert 1 (Set.range g)
  have sH : s ^ finrank ℚ K ⊆ UnramifiedHeckeCharacterPairs Λ := UnramifiedHeckeCharacterPairs.pow (Set.insert_subset UnramifiedHeckeCharacterPairs.one (Set.range_subset_iff.2 fun i => ⟨_, cμ i, tχ i, rfl⟩)) _
  let Φ : Both Λ := (φ, fun a => FunctorialLifts₂.ps a.2 (b a.1))
  let F : Set (Both Λ) := insert Φ (s ^ finrank ℚ K)
  have fp : ∀ n, (s ^ n).Finite := fun n => n.rec (by simp) fun n ih => pow_succ s n ▸ ih.mul ((Set.finite_range g).insert 1)
  have fin : F.Finite := (fp _).insert _
  have FG : F ⊆ Gd Λ := Set.insert_subset ⟨b, t, rfl⟩ fun x hx => UnramifiedHeckeCharacterPairs.gd (sH hx)
  choose W cW pW sW using places K
  have ev : ∀ᶠ p in cofinite, ∀ x ∈ F, ∀ y ∈ F, ∀ j : ℕ+, (X p).E j (x * star y).1 = ∑ w ∈ W p j, primeDegreeK w * (x * star y).2 (w, j / primeDegreeK w) :=
    (eventually_all_finite fin).2 fun x hx => (eventually_all_finite fin).2 fun y hy => by
      obtain ⟨γ, tγ, v⟩ := Gd.mul_star (FG hx) (FG hy)
      exact (hX _ _ tγ).2.mono fun p h j => by rw [h, sW, v]
  refine ev.mono fun p h j => ?_
  obtain ⟨y, m, hy⟩ := interp (fun w => (Pi.evalAlgHom ℂ _ (w, (j : ℕ) / primeDegreeK w)).comp (AlgHom.snd ℂ C(Λ.H, ℂ) (Pl K × ℕ → ℂ))) (s := s) (Set.mem_insert _ _) (cW p j)
    (fun v hv w hw ne => have ⟨i, e⟩ := sep v w _ _ ne (pW p j v hv).1 (pW p j w hw).1 ((pW p j v hv).2.trans (pW p j w hw).2.symm)
      ⟨g i, .inr ⟨i, rfl⟩, e⟩) fun w => FunctorialLifts₂.ps (j / primeDegreeK w) (b w)
  refine ⟨W p j, y, span_mono sH m, sW p j, hy, fun u hu => sub_eq_zero.1 ((X p).faith j (Φ - y).1 ?_ u hu)⟩
  have all : ∀ x ∈ span ℂ F, ∀ y ∈ span ℂ F, (X p).E j (x * star y).1 = ∑ w ∈ W p j, primeDegreeK w * (x * star y).2 (w, j / primeDegreeK w) := fun x hx y hy => by
    induction hx, hy using span_induction₂ with
    | mem_mem x y hx hy => exact h x hx y hy j
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ a c => simp only [add_mul, Prod.fst_add, Prod.snd_add, map_add, a, c, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | add_right x y z _ _ _ a c => simp only [star_add, Prod.fst_add, Prod.snd_add, map_add, a, c, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | smul_left c x y _ _ a => simp only [smul_mul_assoc, Prod.smul_fst, Prod.smul_snd, map_smul, a, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm c]
    | smul_right c x y _ _ a => simp only [star_smul, mul_smul_comm, Prod.smul_fst, Prod.smul_snd, map_smul, a, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (star c)]
  have mem : Φ - y ∈ span ℂ F := sub_mem (subset_span (Set.mem_insert _ _)) (span_mono (Set.subset_insert _ _) m)
  exact (all _ mem _ mem).trans (Finset.sum_eq_zero fun w hw => mul_eq_zero_of_right _ (mul_eq_zero_of_left (sub_eq_zero.2 (hy w hw).symm) _))

end Factor

open Factor GeneralLinearForms.Descent in
theorem s_factor : St_factor := by
  intro li R r K _ _
  have rg := (r.ring K).1
  have T := fun Λ => Local.s_tr K (R K) Λ
  have first : ∀ S τ, IsUnimodularCuspidalOff S τ → R K τ → ∀ p (j : ℕ+), sm (lr (inductionToRat τ)) p j = sm (lr τ) p j := fun S τ ⟨⟨f, hf⟩, _⟩ h p j => by
    rw [li ℚ K f S τ hf (rg.ind _ h), (Local.inverseRootsTwistInduction_holds K).1]
  refine ⟨first, fun b hb => ?_⟩
  obtain ⟨Λ, X, hX⟩ := r.sliced K
  obtain ⟨φ, t⟩ := exists_tr (Λ := Λ) hb
  refine (agree (fun e he => r.low K ∅ _ 1 one_le_two (NoTransfers.rk_chr he)) hX t).mono fun p h S τ c hτ j => ?_
  obtain ⟨W, y, m, sW, hy, e⟩ := h j
  obtain ⟨ψ, t'⟩ := exists_tr (Λ := Λ) hτ
  have all : ∀ y ∈ Submodule.span ℂ (UnramifiedHeckeCharacterPairs Λ), (X p).E j (y.1 * ψ) =
      ∑ w ∈ W, primeDegreeK w * (y.2 (w, j / primeDegreeK w) * FunctorialLifts₂.ps (j / primeDegreeK w) (lr τ w)) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, ce, te, v⟩ := hx
      rw [every rg hX (ten_ch_eq_tw e τ ▸ (T Λ).mul _ _ _ _ te t') (rg.tw _ _ hτ ce), first S _ (((was K).tw S τ e ce).2 c) (rg.tw _ _ hτ ce),
        lrTw K τ e ((was K).cuspCondition₂ S τ c).1 ce, sW, v]
      simp only [ps_tw]
    | zero => simp
    | add x y _ _ a c => simp only [add_mul, Prod.fst_add, Prod.snd_add, map_add, a, c, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    | smul c x _ a => simp only [smul_mul_assoc, Prod.smul_fst, Prod.smul_snd, map_smul, a, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm c]
  have z := (X p).zero j (φ * ψ - y.1 * ψ) fun u hu => by simp [e u hu]
  rw [map_sub, sub_eq_zero, all y m] at z
  rw [← every rg hX (γ := tn b τ) ((T Λ).mul _ _ _ _ t t') (rg.tn _ _ hb hτ), z, sW]
  exact Finset.sum_congr rfl fun w hw => by rw [hy w hw, tn, ten, FunctorialLifts₂.powerSum_tensor₅]

end GeneralLinearForms.Soluble
