import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds Equidistributed fixed mat)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open Multiplicative (ofAdd toAdd)

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels N K}

namespace lifts
variable {J : Type} {n : J → ℕ} {m : ℕ}

def realProdFlowing {G : Type} [Group G] [TopologicalSpace G] {g : Pl K → G} (h : Equidistributed g) : Flowing K (Multiplicative ℝ × G) where
  pos := ⟨fun w => toAdd w.1, continuous_toAdd.comp continuous_fst⟩
  z := ⟨fun y => (ofAdd y, 1), continuous_ofAdd.prodMk continuous_const⟩
  Fr v := (ofAdd (lg v), g v)
  pos_mul _ _ := rfl
  z_add _ _ := Prod.ext rfl (one_mul _).symm
  pos_z _ := rfl
  comm _ _ := Prod.ext (mul_comm _ _) (Commute.one_left _)
  pos_Fr _ := rfl
  sharp d ρ k := by
    have e (w : Multiplicative ℝ × G) : ρ w = ρ (1, w.2) := by
      have : ρ (w.1, 1) = 1 := k (toAdd w.1)
      rw [← Prod.fst_mul_snd w, map_mul, this, one_mul]; simp
    have := h.2 d (ModelCorollaries.Statement.toGL.comp (ρ.comp (.inr _ _)))
    convert this using 2 with v
    · exact congrArg (·.1.trace) (e _)
    · unfold fixed
      congr 1; ext x
      exact ⟨fun a s => a (1, s), fun a w => by beta_reduce; rw [e]; exact a w.2⟩

def zt (n : J → ℕ) (t : J → ℝ) (y : ℝ) : ST.UnitaryGroupProduct₂ n := fun i => ⟨expImaginary (t i) y • 1, mem_unitaryGroup_iff'.2 (by
  rw [star_smul, star_one, smul_mul_smul_comm, one_mul, star_def, conj_expImaginary, expImaginary_neg_mul_self, one_smul])⟩
theorem centralTwist_mul_apply (t : J → ℝ) (y : ℝ) (w : ST.UnitaryGroupProduct₂ n) (i : J) : ((zt n t y * w) i).1 = expImaginary (t i) y • (w i).1 := (smul_mul_assoc _ _ _).trans (by rw [one_mul])
theorem centralTwist_add (t : J → ℝ) (y y' : ℝ) : zt n t (y + y') = zt n t y * zt n t y' := funext fun i => Subtype.ext (by rw [centralTwist_mul_apply]; simp [zt, expImaginary_add_right, mul_smul])
theorem commute_zt (t : J → ℝ) (y : ℝ) (w : ST.UnitaryGroupProduct₂ n) : Commute (zt n t y) w := funext fun i => Subtype.ext ((centralTwist_mul_apply t y w i).trans ((mul_smul_comm _ _ _).trans (by rw [mul_one])).symm)
theorem continuous_centralTwist (t : J → ℝ) : Continuous (zt n t) := continuous_pi fun _ => ((continuous_expImaginary _).smul continuous_const).subtype_mk _
theorem centralTwist_zero_right (t : J → ℝ) : zt n t 0 = 1 := funext fun i => Subtype.ext (by simp [zt])
theorem centralTwist_zero_left (y : ℝ) : zt n 0 y = 1 := funext fun i => Subtype.ext (by simp [zt])

def emb (t : J → ℝ) (G : Subgroup (ST.UnitaryGroupProduct₂ n)) : Multiplicative ℝ × G →ₜ* ST.UnitaryGroupProduct₂ n where
  toMonoidHom := .mk' (fun w => zt n t (toAdd w.1) * w.2) fun a b => by
    rw [Prod.fst_mul, toAdd_mul, centralTwist_add, Prod.snd_mul, Subgroup.coe_mul, (commute_zt _ _ _).mul_mul_mul_comm]
  continuous_toFun := ((continuous_centralTwist t).comp (continuous_toAdd.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)

theorem roots_eq (r : Rep (ST.UnitaryGroupProduct₂ n) m) {U U' : ST.UnitaryGroupProduct₂ n} (h : ∀ i, (U i).1.charpoly.roots = (U' i).1.charpoly.roots) : (r U).1.charpoly.roots = (r U').1.charpoly.roots := by
  choose W hW using fun i => uni_conj _ _ (h i)
  rw [show U' = W * U * W⁻¹ from funext hW, map_mul, map_mul, map_inv, ST.roots_conj']

theorem weight_scalar {C : Type} [Group C] (r : C → unitaryGroup (Fin m) ℂ) (G : Subgroup C) {z : ℝ → C} {τ : ℝ} (h : ∀ y, (r (z y)).1 = expImaginary τ y • 1) (u : ℝ) :
    weight r G z u = if τ = u then fixed fun g : G => (r g).1 else 0 := by
  simp only [weight, h, smul_mulVec, one_mulVec]
  split_ifs with e
  · simp [e, fixed]
  · obtain ⟨y, ne⟩ := not_forall.1 (mt expImaginary_inj e)
    rw [Set.finrank, Submodule.span_eq_bot.2 fun x k => by_contra fun x0 => ne (smul_left_injective ℂ x0 (k.2 y)), finrank_bot]

end lifts
open lifts

theorem s_lifts (k : PoleHypotheses Λ) : St_lifts K Θ := by
  rintro J _ n α t G rep ⟨-, g, hg, eq⟩
  refine ⟨zt n t, fun _ _ => rfl, fun m r U hU => ?_⟩
  have : Infinite (Pl K) := (GeneralLinearForms.Proofs₂.PlaceNormsFirst.main K).2.1
  choose ρ hρ using fun i => show ∃ ρ : Rep Λ.group (n i), Corresponds Λ ρ (α i) by
    obtain ⟨d, ρ, h⟩ := k.rep _ (rep i)
    obtain ⟨v, a, b⟩ := (h.card.and hU).exists
    obtain rfl : d = n i := by rw [← a, ← b, uni_card]
    exact ⟨ρ, h⟩
  let φ : Λ.group →ₜ* ST.UnitaryGroupProduct₂ n := ⟨MonoidHom.pi fun i => (ρ i).toMonoidHom, continuous_pi fun i => (ρ i).continuous_toFun⟩
  have c : Corresponds Λ (r.comp φ) fun v => (r (U v)).1.charpoly.roots :=
    ((Λ.eventually_exists.and hU).and (eventually_all.2 hρ)).mono fun v h => ⟨h.1.1, fun w f => roots_eq r fun i => ((h.2 i).2 w f).trans (h.1.2 i).symm⟩
  obtain ⟨T, p, -⟩ := k.part _ _ _ c
  obtain ⟨T', p', ct⟩ := k.main _ (realProdFlowing eq) m (r.comp (emb t G))
  obtain rfl : T = T' := k.sums.unique _ _ _ p.primes <| k.sums.congr _ _ _ p' <| (hg.and hU).mono fun v h => (trace_eq_sum _).trans <| congrArg _ <|
    roots_eq r (U := zt n t (lg v) * g v) fun i => by
      simp [centralTwist_mul_apply, ST.roots_smul, h.1, h.2, tw_eq, ← mul_assoc, ← expImaginary_add_left, -Pi.mul_apply]
  have w (u : ℝ) : T.count u = weight r G (zt n t) u := by
    rw [(ct u).2, weight]
    congr 1; ext x
    change (∀ w : Multiplicative ℝ × G, (r (zt n t (toAdd w.1) * w.2)).1 *ᵥ x = expImaginary u (toAdd w.1) • x) ↔ _
    exact ⟨fun h => ⟨fun s hs => by simpa [centralTwist_zero_right] using h (1, ⟨s, hs⟩), fun y => by simpa using h (ofAdd y, 1)⟩,
      fun h w => by rw [map_mul, Submonoid.coe_mul, ← mulVec_mulVec, h.1 _ w.2.2, h.2]⟩
  refine ⟨T, ⟨c.represents, p⟩, w, fun h => ?_⟩
  obtain ⟨τ, h0, hτ⟩ : ∃ τ, (t = 0 → τ = 0) ∧ ∀ y, (r (zt n t y)).1 = expImaginary τ y • 1 := by
    by_cases t0 : t = 0
    · exact ⟨0, fun _ => rfl, fun y => by simp [t0, centralTwist_zero_left]⟩
    · have i := h.resolve_left t0
      exact (k.oneParameterFrequencies₂ _ m r _ (continuous_centralTwist t) (centralTwist_add t) (commute_zt t) i.1 i.schur).imp fun τ e => ⟨(absurd · t0), e⟩
  exact ⟨τ, h0, Multiset.ext' fun u => by rw [w, weight_scalar r G hτ, Multiset.count_replicate]⟩

end GeneralLinearForms.Link.LFunctionPoles₂
