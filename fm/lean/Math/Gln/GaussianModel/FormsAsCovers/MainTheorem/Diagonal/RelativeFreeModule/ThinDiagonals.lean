import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Purity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.LineProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Dilation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ThickPointLayers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.UnitCongruence

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Limit Set Filter Topology Seeds Model
open Grand.Variety hiding Term
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {D : P → ℝ} {t : ℚ}

local notation "𝔽" => X.self.Fn

theorem Fibration.exists_pos (B : Fibration X) (e : B.e ≠ 0) : ∃ p, 0 < B.Z p := by
  by_contra! no
  obtain ⟨c, p, big⟩ := B.big
  obtain ⟨b, l⟩ := ((((tendsto_pow_atTop e).comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_gt_atTop (X.vol X.first)).exists
  exact l.not_ge ((big b).trans_eq (show X.vol (X.first + (b : ℝ) • B.Z) = _ by simp [le_antisymm (α := P → ℝ) (b := 0) no B.Z_nonneg]))

theorem Seeds.tendsto_singleton (c : IsConvex D) : Tendsto (fun a : X.F => ({a} : Set X.F)) ((X.self.nearby D).comap X.self.embed) (X.systems D) := tendsto_systems.2 fun _ p =>
  (tendsto_comap.eventually (Over.nearby_cleared c (X.isBig_first.smul p).1 (X.isBig_first.smul p).3 p)).mono fun _ h => ⟨finite_singleton _, by rwa [image_singleton]⟩

theorem Seeds.twice_mem {φ : X.F →ₒ X.F} {D' s} (h : Tendsto (φ '' ·) (X.systems D) (X.systems D')) (c : IsConvex D) (c' : IsConvex D') (m : s ∈ secs X D) :
    twice φ s ∈ secs X D' := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  exact mem_of_eq_of_mem (twice_mk ..) ((mk_mem_secs_iff_tendsto c').2 ((h.comp ((mk_mem_secs_iff_tendsto c).1 m)).congr fun _ => image_singleton))

namespace True.Fibred.Flows

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {B : Fibred 𝓖 X ι} (Φ : B.Flows)

theorem twice_inv (p : 0 < t) (s : 𝔽) : twice (Φ.hom t⁻¹) (twice (Φ.hom t) s) = s := by obtain ⟨s, rfl⟩ := mk₂_surjective s; simp only [twice_mk, Φ.inv p]

theorem twice_hom_mem_sections (p : 0 < t) {s : 𝔽} : s ∈ secs X D → twice (Φ.hom t) s ∈ secs X ((t : ℝ) • D) := by
  rintro (z | ⟨E, c, l, w⟩)
  · simp [(map_eq_zero_iff _ (termwise X).injective).1 z]
  exact sections_mono₂ (smul_le_smul_of_nonneg_left l (by positivity)) (twice_mem (Φ.systems p c) c (Divisors.smul_mem (by positivity) c) (.inr ⟨E, c, le_rfl, w⟩))

theorem dilates (p : 0 < t) : IsDegreeDilation (X := X) (twice (Φ.hom t)) t where
  onto s := ⟨_, inv_inv t ▸ Φ.twice_inv (inv_pos.2 p) s⟩
  secs := ⟨fun m => by simpa [Φ.twice_inv p, p.ne'] using Φ.twice_hom_mem_sections (inv_pos.2 p) m, Φ.twice_hom_mem_sections p⟩
  monomial m ψ := (twice_mk (Φ.hom t) fun _ => (X.chart m).x ψ).trans (congrArg X.self.embed (Φ.x p m ψ))

theorem eventually_slow (p : 0 < t) (c : IsConvex D) {η : ℝ} (z : 0 < η) : ∀ᶠ θ in 𝓝[>] 0, ∀ s, IsSlow X θ D s → IsSlow X η ((t : ℝ) • D) (twice (Φ.hom t) s) := by
  obtain ⟨δ, pos, near⟩ := ((Over.hasBasis_nearby D).comap _).eventually_iff.1 (((Φ.systems p c).comp (tendsto_singleton c)).eventually (eventually_isSystem _ z))
  filter_upwards [Ioo_mem_nhdsGT pos, Ioo_mem_nhdsGT z, nhdsWithin_le_nhds (((continuous_const_mul (t : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const z)]
    with θ a b (l : t * θ ≤ η) s ⟨⟨x, close, nearly⟩, σ, m, u, k⟩
  refine ⟨⟨Φ.hom t x, ?_, IsSystem.isNearly (near (nearly.mono a.2.le le_rfl)) ⟨x, rfl, rfl⟩⟩, _, sections_mono₂ ((smul_smul ..).trans_le (first_mono X l)) (Φ.twice_hom_mem_sections p m), u.map _, ?_⟩
  · grw [← show twice (Φ.hom t) (X.self.embed x) = X.self.embed (Φ.hom t x) from twice_mk (Φ.hom t) fun _ => x, ← map_sub, OpHom.rank_map, close, b.2]
  · rw [← map_mul]; exact sections_mono₂ (by rw [smul_add, smul_smul]; exact add_le_add le_rfl (first_mono X l)) (Φ.twice_hom_mem_sections p k)

structure IsBase (E : Base X) (wide : ℕ → Set (UltraPower X.F tripleUltrafilter)) : Prop where
  cube : ∃ D ∈ E.cone, B.Z ≤ D
  spans : ∀ D ∈ E.cone, ∀ w > (0 : ℝ), ∃ g ∈ secs X (w • X.first), IsUnit g ∧ Spans (secs X) g (E.secs D ∩ range (twice (emb B.L X.F))) D (w • X.first)
  flow {t : ℚ} {D s} : 0 < t → s ∈ E.secs D → twice (Φ.hom t) s ∈ E.secs ((t : ℝ) • D)
  wide {t : ℚ} (b) : 0 < t → ∀ᶠ n in atTop, MapsTo (UltraPower.map tripleUltrafilter (Φ.hom t)) (B.wide b) (wide n)

variable {Φ} {E : Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} (h : Φ.IsBase E wide) (Z : B.Seed) (S : B.Square) {Λ : Set (X.F →ₒ X.F)} {F₀ : Subring X.F}
include h

theorem IsBase.flows (p : 0 < t) (comm : ∀ φ ∈ Λ, ∀ a, φ (Φ.hom t a) = Φ.hom t (φ a)) (keep : ∀ a ∈ F₀, Φ.hom t a ∈ F₀) :
    (Z.pairing S).Flows E wide (twice '' Λ) F₀ t (twice (Φ.hom t)) (UltraPower.map tripleUltrafilter (Φ.hom t⁻¹)).toRingHom where
  mem m := mem_all (Φ.twice_hom_mem_sections p m)
  fixed a m := ⟨_, keep a m, (twice_mk (Φ.hom t) fun _ => a).symm⟩
  const c := (Φ.const p c).imp fun _ e => (twice_mk (Φ.hom t) fun _ => emb X.k X.F c).trans (congrArg X.self.embed e.symm)
  back := mk₂_surjective.forall.2 fun s => by change UltraPower.map tripleUltrafilter _ (raise _) = _; simp only [twice_mk, raise_mk, UltraPower.map_mk, Φ.inv p]
  onto := (Φ.dilates p).onto
  secs := (Φ.dilates p).secs
  base m := by simpa [Φ.twice_inv p, p.ne'] using h.flow (inv_pos.2 p) m
  slow c η z := (Φ.eventually_slow (inv_pos.2 p) (Divisors.smul_mem (by positivity : (0 : ℝ) ≤ t) c) z).mono fun _ k s m => by simpa [Φ.twice_inv p, p.ne'] using k _ m
  labels := mk₂_surjective.forall.2 fun s => forall_mem_image.2 fun φ m => by simp only [twice_mk, comm φ m]
  consts := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := UltraPower.mk_surjective _ c
    choose b e using fun q => Φ.const (inv_pos.2 p) (c q)
    exact ⟨.mk tripleUltrafilter b, by simp only [OpHom.coe_toRingHom, emb_mk, UltraPower.map_mk, e]⟩
  wide D := by
    obtain ⟨x, pos⟩ := B.exists_pos B.dim
    obtain ⟨n, k⟩ := ((finite_le_nat ⌊D.1 x / B.Z x⌋₊).eventually_all.2 fun b _ => h.wide b (inv_pos.2 p)).exists
    exact ⟨n, mapsTo_iUnion₂.2 fun b l => k b (Nat.le_floor ((le_div_iff₀ pos).2 (l x)))⟩

omit h in
theorem isPure (point : ∃ (Ω : Type) (_ : Countable Ω) (𝒰 : Ultrafilter Ω) (φ : S.G →ₒ UltraPower X.F 𝒰), ∀ a, φ (S.y a) = .diag 𝒰 a) (p : 0 < t) :
    (Z.pairing S).IsPure (Z.gens S) (twice (Φ.hom t)) (UltraPower.map tripleUltrafilter (Φ.hom t⁻¹)).toRingHom where
  closed := Ambient.saturated_bot
  smul := map_smul (UltraPower.map tripleUltrafilter (Φ.hom t⁻¹))
  const := mk₂_surjective.forall.2 fun c => by
    choose b e using fun q => Φ.const p (c q)
    exact ⟨mk₂ b, (emb_mk₂ b).trans (by rw [show emb X.self.C X.self.Fn (mk₂ c) = _ from emb_mk₂ c, twice_mk]; simp only [e])⟩
  out k odd := Far.Halves.reflects_of_point S Z point (Φ.inv p) (Φ.const p) (R := (Z.A ·.2.2)) k disjoint_halves odd

theorem IsBase.tradesBase (T : (Z.pairing S).Contacts) : T.ExchangesWithinBase E := T.tradesBase fun D m w p => by
  obtain ⟨g, i, u, spans⟩ := h.spans D m w p
  refine ⟨g, i, u, spans.mono fun _ => .imp_right fun m => ?_⟩
  obtain ⟨z, rfl⟩ := mk₂_surjective.exists.1 m
  change twice S.x _ = twice S.y _
  simp only [twice_mk, S.agree]

theorem IsBase.hasKernels (fix : ∀ φ ∈ Λ, ∃ ψ : X.F →ₒ X.F, EqOn φ ψ F₀ ∧ ∀ c, ψ (emb B.L X.F c) = emb B.L X.F c) (maps : ∀ φ ∈ Λ, MapsTo φ F₀ F₀)
    (comm : ∀ t > 0, ∀ φ ∈ Λ, ∀ a, φ (Φ.hom t a) = Φ.hom t (φ a)) (keep : ∀ t > 0, ∀ a ∈ F₀, Φ.hom t a ∈ F₀)
    (thick : ∀ β ∈ 𝓝 1, ∃ R, Within (B := B) R β ∧ ∀ S, B.Grows ((slight S R).Thick 4⁻¹) ∧ ∃ (K : Type) (_ : OpField K) (_ : Consts K S.G) (j : K →ₒ X.F),
      (square S).IsCore j F₀ ∧ (slight S R).HasCertificates K (range j) F₀ Λ) : HasKernels E wide (twice '' Λ) F₀ := fun A good => by
  choose m Ψ f v pos far using fun a : A => B.exists_eventuallyExchanges (fun _ p => ⟨_, Φ.dilates p⟩) (good a a.2).1 (good a a.2).2
  have this (a : A) (φ) : ∀ᶠ β in (𝓝 1).smallSets, ∀ R, Within (B := B) R β → ∀ S, ∀ᶠ t in atTop, (slight S R).Moves (n := m a) φ (v a) t :=
    let ⟨t₀, _, k⟩ := Φ.trade (m a) φ (pos a)
    k.mono fun β k R w S => (eventually_ge_atTop t₀).mono fun t l γ p => let ⟨κ, i, s, a, b⟩ := k R w t l γ p; ⟨κ, i, s, a, b S⟩
  obtain ⟨β, cell, moves⟩ := eventually_smallSets.1 (eventually_all.2 fun a => (f a).eventually_all.2 fun φ _ => this a φ)
  obtain ⟨⟨R, within, thick⟩, S, point⟩ := And.intro (thick β cell) (Far.Halves.exists_pointed B)
  obtain ⟨⟨grows, K, _, _, j, core, cert⟩, D, mem, le⟩ := And.intro (thick S) h.cube
  obtain ⟨Z, T, same, -⟩ := (slight S R).exists_contacts (γ := 4⁻¹) (by simp) grows univ_mem one_pos
  choose! b bases using fun D (ε : ℝ) (c : IsConvex D) (p : 0 < ε) => Z.exists_hasBases (square S) c (half_pos p)
  refine ⟨{
      S := Z.pairing (square S), C := T, k := UltraPower X.k tripleUltrafilter, V := Z.gens _, c := fun D ε => ⟨_, E.cone.smul_mem (b D ε).cast_nonneg mem⟩, free := Z.isFree _
      plain := Z.isPlain _, flat := fun G => (Z.isPlain _).isFlat G (Z.finite_gen _) E fun c p L sub f => ?_, freezes := Z.stabilises_of_eq_exact _ _ T same, base := h.tradesBase Z _ T
      layers := Z.hasLayers core fix (fun φ m _ i => core.subset (.inl (maps φ m i))) cert T same
      flows := (tendsto_ratCast_atTop_iff.2 tendsto_id).frequently ((eventually_gt_atTop 0).mono fun t p => ⟨_, _, h.flows Z _ p (comm t p) (keep t p),
        isPure Z (square S) point p⟩).frequently },
    fun a m => far ⟨a, m⟩ Z T same fun φ i => moves β le_rfl _ φ i R within S⟩
  obtain ⟨n, u, e, sum, k⟩ := bases _ _ c p L sub f
  exact ⟨n, u, e, sum, fun v m => (k v m).imp fun _ k => ⟨fun j => mem_iUnion₂.2 ⟨_, smul_le_smul_of_nonneg_left le (Nat.cast_nonneg _), k.1 j⟩, k.2⟩⟩

end True.Fibred.Flows

end FormsAsCovers.Summit.Diagonal
