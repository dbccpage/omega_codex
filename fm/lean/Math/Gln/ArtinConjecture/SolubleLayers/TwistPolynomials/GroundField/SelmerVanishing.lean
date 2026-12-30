import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.BilinearDensity
namespace ArtinSoluble.G.Base.Pt
open R Charts Matrix MatRep Module

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} (P : Pt C) {b : Bool} {F : Set (Place p)}

structure AllButOneGood (F : Set (Place p)) {σ : Type} (z : σ → Place p) (c : σ → σ) : Prop where
  norm : Norm D z c
  new : ∀ a, New F (z a)
  thr : ∀ {b} a, P.PassesThroughLine b (z a)
  one : ∀ a a', ¬ D.Good (z a) → ¬ D.Good (z a') → a = a'

theorem exists_basis (X : Submodule C.κ (D.GK → ZMod p → C.κ)) (hX : X ≤ (P.U b).cocycles P.A P.S) (hF : Bdd F) :
    ∃ (σ : Type) (_ : Fintype σ) (z : σ → Place p) (c : σ → σ), P.AllButOneGood F z c ∧
      (∀ k ∈ X, (∀ a, fz C (z a) k = 0) → k ∈ LinearMap.range (cobd (P.U b).lin)) ∧
      ∀ s : σ → C.κ, (∀ k ∈ X, ∑ a, s a * fz C (z a) k = 0) → ∀ a, s a = 0 := by
  induction hn : finrank C.κ X using Nat.strong_induction_on generalizing X F with | _ n ih =>
  by_cases h0 : X ≤ LinearMap.range (cobd (P.U b).lin)
  · exact ⟨Empty, inferInstance, (·.elim), id, ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun⟩, fun k hk _ => h0 hk, fun _ _ => nofun⟩
  obtain ⟨k, hk, k0⟩ := SetLike.not_le_iff_exists.mp h0
  by_cases! h1 : ∀ k' ∈ X, ∃ x : C.κ, k' + x • k ∈ LinearMap.range (cobd (P.U b).lin)
  · obtain ⟨q, qn, qt, q0⟩ := P.exists_probe_ne_zero (hX hk) k0 hF
    refine ⟨Unit, inferInstance, fun _ => q.w, id, ⟨⟨fun _ => qt.line, fun _ _ _ => rfl, fun _ => exists_mem_smul_eq_conj_smul q⟩, fun _ => qn,
      fun _ => { qt with split := fun _ => C.frob_testPrime q ▸ D.K1_le_Kω q.φ_mem_K1 }, by simp⟩,
      fun k' hk' e => ?_, fun s h _ => by simpa [q0] using h k hk⟩
    obtain ⟨x, hx⟩ := h1 k' hk'
    obtain ⟨y, hy⟩ := Bundle.mem_range_iff.mp hx
    have : fz C q.w (k' + x • k) = 0 := by
      have := congrArg (· ⬝ᵥ y) (Bundle.ℓ_φ ((P.tw b).lined (w := fun _ : Unit => q.w) (fun _ _ _ => rfl) (fun _ => qt) false) ())
      simp only [← dotProduct_mulVec, single_dotProduct, one_mul] at this
      rw [fz_apply, hy, Pi.sub_apply, this, sub_self]
    obtain rfl : x = 0 := by simpa [e (), q0] using this
    simpa using hx
  obtain ⟨k', hk', h1⟩ := h1
  have hc : ∀ i : Bool, cond i k' k ∈ (P.U b).cocycles P.A P.S := by rintro (_ | _); exacts [hX hk, hX hk']
  have all : ∀ x j, x ∈ values C (cond · k' k) j := fun x => mem_values hc fun a ha => by
    rw [Fintype.sum_bool, cond_true, cond_false] at ha
    have a1 : a true = 0 := by_contra fun n => h1 ((a true)⁻¹ * a false) (by
      simpa only [smul_add, smul_smul, inv_mul_cancel₀ n, one_smul] using Submodule.smul_mem _ (a true)⁻¹ ha)
    have a0 : a false = 0 := by_contra fun n => k0 (by rwa [a1, zero_smul, zero_add, Submodule.smul_mem_iff _ n] at ha)
    simp [a0, a1]
  obtain ⟨v, vg, vn, vt, det⟩ : ∃ v, D.Good v ∧ New F v ∧ (∀ b, P.PassesThroughLine b v) ∧ fz C v k * fz C (D.c • v) k' - fz C v k' * fz C (D.c • v) k ≠ 0 := by
    obtain ⟨m, z, hz, sp⟩ := exists_bilinear (fun _ => P.tw b) hc (M := C.κ) (LinearMap.mk₂ C.κ (fun x y => x false * y true - x true * y false)
      (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)) P.level.toIsPrimeSet hF
    by_contra! h
    have := sp (cond · 0 1) 1 (all _) (all _)
    rw [Submodule.span_eq_bot.mpr (by rintro _ ⟨s, rfl⟩; exact h _ (hz.good (.inl s)) (hz.new (.inl s)) (hz.thr · (.inl s)))] at this
    simp at this
  have := Bundle.finiteDim D.K_le_E P.level (P.isRep b) hX
  obtain ⟨σ, _, z, c, few, inj, ind⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr fun h => det (by
      rw [show fz C v k = 0 from (h hk).1, show fz C v k' = 0 from (h hk').1]; simp)))
    (X ⊓ (LinearMap.ker (fz C v) ⊓ LinearMap.ker (fz C (D.c • v)))) (inf_le_left.trans hX) (bdd_union hF (bdd_range (pairs D fun _ : Unit => v))) rfl
  have gd : ∀ a, D.Good (pairs D (fun _ : Unit => v) a) := by rintro (_ | _); exacts [vg, (D.good_smul D.c_mem_F).mpr vg]
  refine ⟨_, inferInstance, _, _, ⟨(norm_pairs (z := fun _ : Unit => v) (fun _ => (vt b).line) (fun _ => vg) fun _ _ _ => rfl).sum few.norm
    fun a x h => few.new a x (.inr h), ?_, ?_, ?_⟩, fun x hx e => inj x ⟨hx, e (.inl (.inl ())), e (.inl (.inr ()))⟩ fun a => e (.inr a), fun s h => ?_⟩
  · rintro (a | a); exacts [new_pairs (fun _ => vn) a, fun x h => few.new a x (.inl h)]
  · rintro b ((_ | _) | a); exacts [vt b, (vt b).conj, few.thr a]
  · rintro (a | a) (a' | a') x y
    exacts [(x (gd _)).elim, (x (gd _)).elim, (y (gd _)).elim, congrArg _ (few.one _ _ x y)]
  have s0 := ind (fun a => s (.inr a)) fun x hx => by
    simpa [pairs, show fz C v x = 0 from hx.2.1, show fz C (D.c • v) x = 0 from hx.2.2] using h x hx.1
  simp [pairs, s0] at h
  rintro ((⟨⟨⟩⟩ | ⟨⟨⟩⟩) | a)
  · exact mul_right_cancel₀ det (by linear_combination h k hk * fz C (D.c • v) k' - h k' hk' * fz C (D.c • v) k)
  · exact mul_right_cancel₀ det (by linear_combination h k' hk' * fz C v k - h k hk * fz C v k')
  · exact s0 a

theorem exists_galVec (b e : Bool) (hF : Bdd F) : ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → Place p) (c : σ → σ), P.AllButOneGood F z c ∧
    (P.U b).galVec P.A P.S (P.Z e) (marks C z) (rows C C.κ z) (sel .univ) ≠ 0 := by
  classical
  obtain ⟨σ, _, z, c, few, inj, ind⟩ := P.exists_basis (b := b) ((P.U b).selmerCocyclesTrivialOn P.A P.S (P.Z e)) (fun _ h => h.1) hF
  have L := (P.tw b).lined few.norm.distinct few.thr e
  refine ⟨σ, _, _, z, c, few, (L.galVec_ne_zero_iff (fun _ h => (P.regular b h.1).1) _).mpr fun k hk hf => ?_⟩
  replace hf : ∀ a, k (fr C (z a)) (idx C (z a)) = 0 := by simpa [sel] using hf
  refine inj k ⟨L.mem_cocycles_of_s hk.1 (few.norm.invol.surjective.forall.mpr (ind _ fun k' hk' => ?_)), hk.2⟩ hf
  have := L.form_eq_zero ((P.tw b).dualLines few.thr) (P.polar b few.norm) (P.c_Z e) ⟨k, hk, rfl⟩
    ⟨k', ⟨cocycles_mono Set.subset_union_left hk'.1, hk'.2⟩, rfl⟩
  first
  | simpa [Charts.form, hf, fz_apply, mul_comm] using this
  | (rw [← few.norm.invol.bijective.sum_comp]; simpa [Charts.form, hf, fz_apply, few.norm.invol _, mul_comm] using this)

end ArtinSoluble.G.Base.Pt
