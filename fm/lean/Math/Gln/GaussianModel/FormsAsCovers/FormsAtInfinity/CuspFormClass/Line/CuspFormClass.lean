import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.BaseDivisors
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.FinitePlaces

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex units majorant)
open Grand.Cusp (IsCusp IsForm Decays)
open FormsAsCovers.Graph (IsDivisor IsGauss IsChains Pair graph)
open FormsAsCovers.Infinity.Norm (Setup)
open Near.Copy (whole isWhole IsQuarter)
open Tests.Global (Charts)
open Tests.Cusp (weight IsTame)
open RamanujanBound.Cusp (GA)
open Polar (large)
open Capelli (IsOrbit HasCharacter Takes envelope)
open scoped ContDiff Classical

noncomputable section

section

variable {k N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin k) ℂ ≃ₜ* GL (Fin k) (mixedEmbedding.mixedSpace E))

structure IsSmoothCusp (N : ℕ) (μ : Bool → Fin k → ℂ) (φ : GA k E → ℂ) : Prop where
  cusp : IsCusp φ
  level : ∃ M, M ∣ N ∧ ∀ h ∈ RamanujanBound.Cusp.Spectrum.principal k M E, ∀ g, φ (g * h) = φ g
  decays : Decays φ
  character (x) : ∃ f, IsOrbit ι φ x f ∧ HasCharacter μ f
  derivatives : ∀ D ∈ envelope k, ∃ ψ, Takes ι D φ ψ ∧ Decays ψ

variable {ι} {μ : Bool → Fin k → ℂ} {φ : GA k E → ℂ}

theorem IsSmoothCusp.mono {M} (h : IsSmoothCusp ι N μ φ) (l : N ∣ M) : IsSmoothCusp ι M μ φ := { h with level := h.level.imp fun _ => .imp_left (·.trans l) }

theorem IsSmoothCusp.smul (h : IsSmoothCusp ι N μ φ) (c : ℂ) : IsSmoothCusp ι N μ (c • φ) := by
  have decays {ψ : GA k E → ℂ} (d : Decays ψ) : Decays (c • ψ) := fun j => (d j).elim fun C l => ⟨‖c‖ * C, fun g => by grw [Pi.smul_apply, norm_smul, mul_left_comm, l]⟩
  have orbit {ψ x f} (o : IsOrbit ι ψ x f) : IsOrbit ι (c • ψ) x (c • f) := fun g => congrArg (c • ·) (o g)
  refine ⟨⟨h.cusp.1.const_smul c, h.cusp.2.elim fun C l => ⟨‖c‖ * C, fun g => by grw [Pi.smul_apply, norm_smul, l]⟩, by simp [h.cusp.3],
    fun j a b g => by simp [MeasureTheory.integral_const_mul, h.cusp.4 j a b g]⟩, h.level.imp fun _ l => ⟨l.1, fun x m g => congrArg (c • ·) (l.2 x m g)⟩, decays h.decays,
    fun x => (h.character x).elim fun f l => ⟨_, orbit l.1, fun e t => ?_⟩, fun D m => (h.derivatives D m).elim fun ψ l =>
      ⟨_, fun x => (l.1 x).elim fun f o => ⟨_, orbit o.1, D.map_smul c f ▸ orbit o.2⟩, decays l.2⟩⟩
  rw [smul_comm _ c, l.2 e t, smul_comm]

end

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {X : Type} [Divisors X] {pr : X → Pair n} {υ : X → ℝ}

theorem weight_smul [NeZero N] (c : ℂ) (φ : GA (frank n) (Fld n) → ℂ) (χ : ℝ → ℂ) : weight N (c • φ) χ = weight N φ (c * χ ·) := by
  ext z; simp only [weight, Tests.Cusp.value, Function.extend]; congr 1; split_ifs <;> simp; ring

theorem isHomogeneous_thom {P : Type} {Y : Tests.Space P} {k z ξ η Θ} (h : Near.IsThom Y k z ξ η Θ) : Θ.IsHomogeneous (k - 1) := by
  obtain ⟨γ, -, deg, rfl⟩ := h
  refine .add (.sum _ _ _ fun i m => ?_) deg.rename_isHomogeneous
  convert ((MvPolynomial.isHomogeneous_X ℝ ξ).pow i).mul ((MvPolynomial.isHomogeneous_X ℝ η).neg.pow (k - 1 - i)) using 1
  have := Finset.mem_range.1 m; omega

theorem exists_above {s : Set (X → ℝ)} (fin : s.Finite) (div : ∀ u ∈ s, IsDivisor u) : ∃ Z : X → ℝ, IsConvex Z ∧ 0 ≤ Z ∧ ∀ u ∈ s, (whole X).Dominates Z u := by
  have each u (m : u ∈ s) : ∀ᶠ Z in large X, (whole X).Dominates Z u := let ⟨H, d⟩ := Tests.Space.exists_dominates (isWhole.div.2 (div u m)); ⟨H, d.convex, fun _ => d.mono⟩
  obtain ⟨Z, c, k⟩ := fin.eventually_all.2 each
  obtain ⟨M, l⟩ := Divisors.exists_le c
  have m := Divisors.smul_mem (abs_nonneg M) (Divisors.majorant_mem (P := X))
  refine ⟨_, Divisors.add_mem c m, fun p => ?_, k _ (IsConvex.congr m (by simp))⟩
  have := mul_le_mul_of_nonneg_right (le_abs_self M) (Grand.Limit.majorant_pos p).le
  dsimp; linarith [neg_le_of_abs_le (l p)]

theorem eventually_setup {c : X → Grand.Chain n} (U : IsChains c) (C : ℕ) : ∀ᶠ H in large X, ∃ F : Setup (whole X), F.z = (fun p => (c p).z) ∧ F.H = H ∧ F.C = C := by
  have cz := Near.Copy.convex_z ⟨U.2, U.3⟩
  obtain ⟨u, m, e⟩ := (Patch.HasUnits.mk U.2 U.3).exists_z
  refine ⟨_, cz, fun H h => ⟨⟨⟨_, H, fun p => (c p).z_nonneg, ⟨(cz.dominates.mono h).1, h⟩, ⟨u, IsConvex.of_unit m, IsConvex.of_unit (neg_mem m), funext (by simp [e])⟩,
    fun h => IsConvex.of_limit fun ε p => ?_⟩, C, 1, le_rfl⟩, rfl, rfl, rfl⟩⟩
  obtain ⟨S, s⟩ := cz.exists_size
  have := s.nonneg
  obtain ⟨v, c, l⟩ := h (ε / (S + 1)) (by positivity)
  exact ⟨v, c, fun q => (l q).trans (by grw [(s.mono (le_add_of_nonneg_right zero_le_one)).le q]; exact le_of_eq (by field_simp))⟩

structure AreBandCutoffProfiles (η : ℝ) (ψ ρ : ℝ → ℝ) : Prop where
  band : ContDiff ℝ ∞ ψ
  le : ψ ≤ 1
  narrow (t) : ψ t ≠ 0 → |t| ≤ η
  cutoff : ContDiff ℝ ∞ ρ
  one (t) : |t| ≤ η → ρ t = 1
  wide (t) : ρ t ≠ 0 → |t| ≤ 2 * η

variable (pr) in
structure IsTransform (ψ : ℝ → ℝ) (N d : ℕ) (V : X → ℝ) : Prop where
  concave : IsConvex (-V)
  order : ∃ M M' : ℝ, ∀ p, letI c := (pr p).det
    Pole.IsOrder c ψ M (4 * V p + (M * c.mirror.z + M' * c.z + c.zp N + c.zp d)) ∨ V p = 0 ∧ ∀ f, c.G f = 0

variable (pr υ) in
structure IsClass (C : ℕ) (L B : ℝ) (τ W D Z : X → ℝ) (ζ : ℕ → Tests.Poly X) : Prop where
  basic : IsBasic (fun p => (pr p).det) υ Z
  nonneg : 0 ≤ Z
  depth : IsDivisor τ
  near : ∃ (F : Setup (whole X)) (π : _) (u : Unit → _), F.z = (fun p => (pr p).chain.z) ∧ F.C = C ∧ IsNear F τ W D u π L B ζ ∧
    ∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range u, (whole X).Dominates Z v

noncomputable def halfPoint (υ V : X → ℝ) : X → ℝ := υ ⊓ ((2⁻¹ : ℝ) • V ⊓ V)

variable (pr) in
def IsSmallOnWall (C : ℕ) (L : ℝ) (τ W D Z E : X → ℝ) (ζ : ℕ → Tests.Poly X) : Prop := ∃ (F : Setup (whole X)) (u : _), F.z = (fun p => (pr p).chain.z) ∧ F.C = C ∧
  Wall.HasWalls F τ W D L ζ u E ∧ ∀ v ∈ {F.z, W ⊔ 0, D} ∪ Set.range fun _ : Unit => u, (whole X).Dominates Z v

variable (pr N) in
abbrev FiniteCharts := Charts {p | (pr p).chain.z = 0} (fun p => (pr p).chain) (fun p => graph (pr p).det) N

variable (pr) in
structure IsFamily : Prop where
  chains : IsChains fun p => (pr p).chain
  dets : IsChains fun p => (pr p).det
  good : ∃ y > 0, ∀ p, pr p ∈ Pole.good n y

variable [IsGauss (Fld n)] [NeZero n] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)

theorem IsFamily.tropical (h : IsFamily pr) (p) : FormsAsCovers.Tube.Tropical (pr p).chain (graph (pr p).det) := let ⟨_, _, k⟩ := h.good; (k p).1.1.1

theorem IsFamily.nonempty_charts [NeZero N] (h : IsFamily pr) (rank : 2 ≤ frank n) : Nonempty (FiniteCharts N pr) :=
  (Tests.Global.exists_charts ⟨h.chains.2, h.chains.3⟩ rank (fun p _ => (pr p).fixed) (fun _ => id) (fun p _ => h.tropical p) one_pos).nonempty

variable {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)

include e in
theorem IsSmoothCusp.tame {μ φ} (h : IsSmoothCusp ι N μ φ) : IsTame N φ := by
  obtain ⟨_, l, k⟩ := h.level
  obtain ⟨F, rfl⟩ := h.cusp.exists_bounded
  exact (IsTame.of_orbits e h.cusp (fun x m => DFunLike.ext _ _ (k x m)) h.decays fun x => (h.character x).imp fun _ => And.left).mono l

include hi two e in
set_option maxHeartbeats 800000 in
theorem exists_class (rank : 2 ≤ frank n) (h : IsFamily pr) (unit : υ ∈ units X) {P : Type} [Divisors P] {pr' : P → Pair n} (h' : IsFamily pr') :
    ∀ᶠ N in atTop, ∀ [NeZero N] {μ φ}, IsSmoothCusp ι N μ φ → IsAllowed ι μ φ → ∀ (K : FiniteCharts N pr) (K' : FiniteCharts N pr'),
      ∃ d ≠ 0, ∃ W M, IsDivisor W ∧ IsQuarter pr N d M W ∧ ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V ≤ W, IsTransform pr ψ N d V ∧
        (∀ p q, (pr p).det = (pr q).det → υ p ≠ 0 → υ q ≠ 0 → V p = V q) ∧ ∀ D ∈ ({V ⊔ 0, (υ ⊔ 0) ⊓ (V ⊔ 0), halfPoint υ V ⊔ 0} : Set _), ∀ C L, ∃ B τ Z ζ,
          (IsClass pr υ C L B τ W D Z ζ ∧ (0 < L ∧ Wall.IsHalf W D (halfPoint υ V) → IsSmallOnWall pr C L τ W D Z (halfPoint υ V) ζ) ∧
            IsBasic (fun p => (pr p).det) υ (-V)) ∧
          Extends K id ζ (weight N φ (ρ ·)) (fun p => (pr p).chain.z) W D ∧
          (∀ σ : P ↪ X, (∀ u : X → ℝ, IsConvex u → IsConvex (u ∘ σ)) → pr' = (fun p => pr (σ p)) → Extends K' σ ζ (weight N φ (ρ ·)) (fun p => (pr p).chain.z) W D) ∧
          IsConvex (-W) ∧ (∀ j, (ζ j).IsHomogeneous (frank n)) ∧ ExtendsAll K ζ (weight N φ (ρ ·)) W D := by
  obtain ⟨i, K₀, t, l, hi, bases, same⟩ := Tubes.exists_bases hi two e
  obtain ⟨y, py, good⟩ := h.good
  obtain ⟨_, S, pulls, dets, line, zero, basic⟩ := exists_ground h.dets unit
  have lies : LiesOver (Q := Ground X) pr S id fun p => (pr p).det := ⟨pulls, dets, fun _ _ => rfl, fun p m => (zero p m).2⟩
  filter_upwards [lies.exists_isNear isWhole hi two rank bases same ⟨h.chains.2, h.chains.3⟩ py good] with N main _ μ φ form free K K'
  have tame := form.tame e
  obtain ⟨j, main⟩ := (main tame form.character form.derivatives free).exists
  obtain ⟨ε, ⟨δ, pδ, d, nd, main⟩, ⟨pε, every⟩, ext, ext'⟩ := (main.and
    ((eventually_mem_nhdsWithin.and (eventually_extendsAll K (fun _ => id) h.dets (fun p _ => h.tropical p) bases)).and
    ((eventually_extends pr K (fun _ => id) h.dets (fun p _ => h.tropical p) bases).and (eventually_extends pr K' (fun _ => id) h'.dets (fun p _ => h'.tropical p) bases)))).exists
  have : NeZero d := ⟨nd⟩
  obtain ⟨M, main, pM⟩ := (main.and (eventually_ge_atTop 0)).exists
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 10, 1 / 5, by norm_num, by norm_num⟩
  have near t (ne : β t ≠ 0) : |t| ≤ 1 / 5 := not_lt.1 fun l => ne (β.zero_of_le_dist (by simpa [β] using l.le))
  obtain ⟨W, strict, -⟩ := Base.exists_strict N d (n := FormsAsCovers.Graph.base n) (Q := Ground X) two dets β.contDiff β.hasCompactSupport pM le_rfl
  obtain ⟨τ, dτ, -, main⟩ := main strict near fun _ => β.le_one
  have quarter := lies.isQuarter strict near fun _ => β.le_one
  have neg {u : Ground X → ℝ} (c : IsConvex (-u)) : IsConvex (-pull (Q := Ground X) S id u) := (pulls _ c).congr fun p => by by_cases m : p ∈ S <;> simp [pull, m]; rfl
  obtain ⟨η₀, pη, parts⟩ := Near.Copy.exists_cusp_parts (n := n) N pδ pε
  refine ⟨d, nd, _, M, pulls.divisor strict.isDivisor, quarter, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos pη), Ioo_mem_nhdsGT β.rIn_pos] with η a b ψ ρ pro
  have top t (ne : ψ t ≠ 0) : β t = 1 := β.one_of_mem_closedBall (by simpa using (pro.narrow t ne).trans b.2.le)
  obtain ⟨V, band, le, main⟩ := main (η := η / 2) pro.band (fun t => if z : ψ t = 0 then z.trans_le β.nonneg else (pro.le t).trans (top t z).ge)
    fun t ne => ⟨by linarith [pro.narrow t ne], top t ne⟩
  have on {p} (m : p ∈ S) (u : Ground X → ℝ) : pull (Q := Ground X) S id u p = u p := Set.indicator_of_mem m _
  have off {p} (m : p ∉ S) (u : Ground X → ℝ) : pull (Q := Ground X) S id u p = 0 := Set.indicator_of_notMem m _
  refine ⟨_, pull_mono le, ⟨neg band.concave, band.order.elim fun _ k => ⟨_, _, fun p => if m : p ∈ S then .inl (on m V ▸ k.2 p) else .inr ⟨off m V, (zero p m).2⟩⟩⟩,
    fun p q e a b => by rw [on (not_imp_comm.1 (zero p · |>.1) a), on (not_imp_comm.1 (zero q · |>.1) b)]; exact band.base e, fun D mem C L => ?_⟩
  obtain ⟨D, dD, pD, lD, rfl⟩ : ∃ E : Ground X → ℝ, IsDivisor E ∧ 0 ≤ E ∧ E ≤ V ⊔ 0 ∧ pull (Q := Ground X) S id E = D := by
    obtain rfl | rfl | rfl := mem
    on_goal 3 => refine ⟨_, ((IsDivisor.of_unit line).min ((band.isDivisor.const_mul 2⁻¹).min band.isDivisor)).max .zero, fun _ => le_max_right ..,
      fun _ => max_le_max_right _ (min_le_of_right_le (min_le_right ..)), ?_⟩
    on_goal 1 => refine ⟨V ⊔ 0, band.isDivisor.max .zero, le_sup_right, le_rfl, ?_⟩
    on_goal 2 => refine ⟨_, ((IsDivisor.of_unit line).max .zero).min (band.isDivisor.max .zero), fun _ => le_min (le_max_right ..) (le_max_right ..), fun _ => min_le_right .., ?_⟩
    all_goals
      ext p; by_cases m : p ∈ S
      exacts [by simp only [halfPoint, Pi.sup_apply, Pi.inf_apply, Pi.smul_apply, on m]; rfl, by simp [halfPoint, off m]]
  have smooth : ContDiff ℝ ∞ fun t => (ρ t : ℂ) := Complex.ofRealCLM.contDiff.comp pro.cutoff
  have wide t (ne : (ρ t : ℂ) ≠ 0) := pro.wide t (Complex.ofReal_ne_zero.1 ne)
  obtain ⟨f, supp, sum⟩ := parts e tame form.derivatives smooth fun t ne => by linarith [wide t ne, a.2]
  obtain ⟨T, u, real, main⟩ := main D dD pD lD
  obtain ⟨Z₀, main, c₀⟩ := ((main f (fun t l => by simp [pro.one t (by linarith)]) supp sum 0 C L (halfPoint υ (pull (Q := Ground X) S id V))).and Polar.eventually_convex).exists
  obtain ⟨_, main, F, ez, eH, eC⟩ := (main.and (eventually_setup h.chains C)).exists
  obtain ⟨a, pa, B, ζ, main, wall, plain⟩ := main F ez eH eC
  obtain ⟨Z, cZ, pZ, dom⟩ := exists_above (X := Ground X) ((((Set.finite_singleton (a • Z₀)).insert D).insert (W ⊔ 0)).insert fun p : Ground X => (pr p).det.z) (by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [(Near.Copy.convex_z (P := Ground X) ⟨dets.2, dets.3⟩).isDivisor, strict.isDivisor.max .zero, dD, c₀.isDivisor.const_mul a])
  replace dom u (m : u ∈ ({fun p : Ground X => (pr p).det.z, W ⊔ 0, D, a • Z₀} : Set _)) :=
    one_smul ℝ (pull (Q := Ground X) S id Z) ▸ pulls.dominates isWhole (c := 1) (Z := Z) (u := u) (by rw [one_smul]; exact ⟨(dom u m).1, (dom u m).2⟩)
  have rapid := tame.isWeight (smooth.of_le (by simp)).locallyLipschitz (.intro (isCompact_closedBall 0 (2 * η)) fun t m => by_contra fun ne => m (by simpa using wide t ne))
  have adds : AddsUp N f (weight N φ (ρ ·)) := fun x => by
    by_cases m : x ∈ Tests.Global.span N '' Tests.Global.frames n
    · simp only [partFn, Set.indicator_of_mem m]; obtain ⟨_, m, rfl⟩ := m; exact sum _ m
    rw [show weight N φ (ρ ·) x = 0 from by_contra fun ne =>
      let ⟨g, e⟩ := (rapid.bound 0).choose_spec.support ne; let ⟨_, _, k⟩ := Tests.Cusp.exists_size n N; m ((k g).imp fun _ k => ⟨k.1, k.2.1.trans e⟩)]
    simp [partFn, Set.indicator_of_notMem m]
  have cz := Near.Copy.convex_z ⟨h.chains.2, h.chains.3⟩
  refine ⟨B, _, _, ζ, ⟨⟨basic Z cZ, Set.indicator_nonneg fun p _ => pZ p, pulls.divisor dτ, F, _, _, ez, eC, main, ?all⟩, fun k => ⟨F, _, ez, eC, wall k, ?all⟩,
    (basic _ band.concave).congr fun p => by by_cases m : p ∈ S <;> simp [pull, m]; rfl⟩,
    ext (σ := .refl _) (fun _ => id) rfl T (neg strict.concave) quarter real.close.choose_spec real.thom f supp adds (rapid.smooth K) (ez ▸ main.near) cz,
    fun σ p q => ext' p q T (neg strict.concave) quarter real.close.choose_spec real.thom f supp adds (rapid.smooth K') (ez ▸ main.near) cz, neg strict.concave,
    fun j => Nat.add_sub_cancel' (one_le_two.trans rank) ▸ (plain j).1 fun _ => (isHomogeneous_thom real.thom).rename_isHomogeneous,
    every T (neg strict.concave) quarter real.close.choose_spec real.thom f supp adds (rapid.smooth K) fun j => ((ez ▸ plain) j).2⟩
  rintro _ ((rfl | rfl | rfl) | ⟨_, rfl⟩)
  · rw [ez, ← lies.pull_z]; exact dom _ (.inl rfl)
  · convert dom _ (.inr (.inl rfl)) using 1
    ext p; by_cases m : p ∈ S
    exacts [by simp only [Pi.sup_apply, on m]; rfl, by simp [off m]]
  · exact dom _ (.inr (.inr (.inl rfl)))
  convert dom _ (.inr (.inr (.inr rfl))) using 1
  ext p; by_cases m : p ∈ S
  exacts [by simp only [Pi.smul_apply, on m]; rfl, by simp [off m]]

end

end FormsAsCovers.Infinity.True
