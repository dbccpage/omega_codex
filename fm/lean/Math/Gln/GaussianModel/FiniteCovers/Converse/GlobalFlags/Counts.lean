import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.SubbundleProportion

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Values Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Motives.Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ a : ℝ} {l : Nat.Primes →₀ ℝ} {m : ι → Integers.PrimePlace L → L.SubspaceFlag}

theorem exists_filling (h : S.Sees ξ δ α l m) (P : C.IsLocalizedTestProfile ξ (δ ^ 2 / 4) α) (cost : S.cost ≤ δ ^ 4 * (∑ g, mass (α g)) * exp ξ) (a : ℝ) :
    ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z ≤ a) ∧ ∃ X : ℝ → L.Sub Unit, AntitoneOn X (Icc (-S.top) S.top) ∧
      (∀ τ ∈ Ico (-S.top) S.top, Bdl (C.K w ((w - S.top + τ) • ϑ)) ∧ X τ ≤ S.sections ⊓ C.K w ((w - S.top + τ) • ϑ) ∧
        |w * rk (S.sections ⊓ C.K w ((w - S.top + τ) • ϑ)) - meanAbove α (fun g => average D l (exp ξ) (m g)) τ| ≤ 1000 * δ * w) ∧
      ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ X τ) (C.K w (α g) ⊔ average D l (exp ξ) (m g) τ) ≤ 1000 * δ * ∑ g, mass (α g) := by
  have ⟨δ0, m0, w0⟩ := And.intro h.pos (And.intro P.mass_pos S.width_pos)
  have w1 : (1 : ℝ) ≤ w := mod_cast w0
  set H := δ ^ 2 * (∑ g, mass (α g)) * exp ξ with e
  have H0 : 0 < H := by positivity
  obtain ⟨c, c1, c2, c3⟩ := ((eventually_ge_atTop (-ξ)).and ((eventually_ge_atTop (-a)).and
    (l.support.eventually_all.2 fun p _ => eventually_ge_atTop (log p - ξ)))).exists
  obtain ⟨η, η0, k⟩ := exists_between (lt_min (by positivity : 0 < δ ^ 2 * H) (by positivity : 0 < δ ^ 2 * w / 2))
  rw [lt_min_iff] at k
  obtain ⟨Q, anti, b, ⟨ϑ, o, one, low, eq⟩, z⟩ := C.exists_zeros (w := w) c (mod_cast w0) η0
  have two := S.two_top_lt
  have mem {τ} (t : τ ∈ Icc (-S.top) S.top) : w - S.top + τ ∈ Icc (0 : ℝ) w := ⟨by linarith [t.1], by linarith [t.2]⟩
  have ch : S.IsChain H δ fun τ => Q (w - S.top + τ) := ⟨H0, by rw [e]; linarith, fun _ _ _ _ l => anti (by linarith),
    fun _ _ => ⟨(b _).1, (b _).2.1.trans k.1.le⟩, fun τ t => by linarith [(z _ (mem t)).1]⟩
  have deep τ (t : τ ∈ Icc (-S.top) S.top) : S.Deep ξ δ α l τ (Q (w - S.top + τ)) := fun g =>
    ((z _ (mem t)).2 ι α ξ _ g P (by linarith)).mono (fun p q => by_contra fun n => by linarith [c3 p (Finsupp.mem_support_iff.2 n), q.out])
      (by gcongr ?_ * _; linarith)
  refine ⟨ϑ, o, one, fun z p => by linarith [low z p], _, ch.antitone_trim, fun τ t => ?_, Stepanov.values h ch deep le_rfl⟩
  have t' := Ico_subset_Icc_self t
  rw [← eq _ ⟨by linarith [t.1], by linarith [t.2]⟩]
  refine ⟨(b _).1, trim_le (ch.bundle_sections_inf_chain t') _, abs_le.2 ⟨?_, ?_⟩⟩
  · grw [Stepanov.le_rk h ch deep le_rfl τ t', trim_le (ch.bundle_sections_inf_chain t')]; simp
  have := Stepanov.rk_le (τ := τ) h inf_le_left (fun g => (deep τ t' g).of_le (ch.bundle_sections_inf_chain t') inf_le_right) <| by
    have : 2 * δ ^ 3 ≤ 1 := by nlinarith [h.probe.small]
    grw [ht_inf_le S.isSections.bdl (b _).1, S.isSections.ht_le, ch.cost_le, (ch.ht_le τ t').2, e]
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ δ * (∑ g, mass (α g)) * exp ξ)]
  nlinarith

end FiniteCoverTheory.Converse.Global
