import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.EffectiveThetas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.ProfileEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.CrossingWeights
import Gln.GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.FibreClasses

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Close FormsAsCovers.Cover FormsAsCovers.Cover.Link FormsAsCovers.Cover.GraphMeasures Filter Topology MeasureTheory NumberField
open FormsAsCovers.Powers.Bands (IsTheta)
open FormsAsCovers.Period.Over (extra)
open Grand.Limit (units Divisors IsConvex)

section
variable {n : ℕ} [HasField n] [NeZero n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [Divisors P] {c : P → Chain n} (k : IsChains c)
include k

theorem convex_legs : (IsConvex fun p => (c p).z) ∧ (IsConvex fun p => (c p).mirror.z) ∧ ∀ 𝔭, IsConvex (leg c 𝔭) ∧ IsConvex (leg (fun p => (c p).fieldMirror) 𝔭) := by
  have fast := Plain.leg_convex k.fixed fun b => Set.mem_of_eq_of_mem (funext fun p => (val_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).val)
  have slow := Plain.leg_convex (k.fixed · |>.isFixed_fieldMirror) fun b =>
    Set.mem_of_eq_of_mem (funext fun p => (val_fmirror_anomalyExponent (c p) b).symm) (k.unit (anomalyExponent b).exponentFieldMirror.val)
  obtain ⟨𝔭⟩ : Nonempty (Ideles.Place (Fld n)) := inferInstance
  have scale {u : P → ℝ} (h : IsConvex fun p => u p / fdeg n) : IsConvex u :=
    Set.mem_of_eq_of_mem (funext fun p => (mul_div_cancel₀ _ (Link.field_degree_pos (n := n)).ne').symm) (Divisors.smul_mem (fdeg n).cast_nonneg h)
  exact ⟨scale (fast 𝔭).2.2, by simpa only [Chain.fieldMirror_z] using scale (slow 𝔭).2.2, fun 𝔭 => ⟨(fast 𝔭).2.1, (slow 𝔭).2.1⟩⟩

end

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {Γ : LanglandsGroupTheory.Labels N (Fld n)} (S : Finset (Ideles.Place (Fld n))) (Fr : Ideles.DegOne (Fld n) → flow Γ)

def IsGood (G : Set (Chain (base n) × (ℕ → ℝ))) : Prop := ∀ ⦃P : Type⦄ [Divisors P] (y : P → Chain (base n) × (ℕ → ℝ)), (∀ p, y p ∈ G) → IsChains (fun p => (y p).1) →
  (∀ χ, (fun p => extra (y p).2 χ) ∈ units P) → Nonempty (Cover.Bands (n := base n) R Γ S Fr fun p => (y p).1)

variable {Fr} [NeZero n] [IsGauss (Fld n)] (le : legField L (base n) ≤ N.field) (group : Γ.group = Graph.Base.fixing le)
include group

local notation "𝔽" => CoverField.of N

theorem exists_good (even : IsEven (n := base n) R Fr) (rich : (Powers.Bands.consts R.curve).Rich) (lie : Z.Lie) (two : 2 ≤ frank n) (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n))
    (𝓜 : (𝔽).Moderate) (𝓣 : (𝔽).Two) : ∃ E u, AreEquations R E u ∧ ∀ᶠ p in R.ext.copies, ∃ U cauchy, Over.IsSteady ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..) ∧
      ∀ J : Over.Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u p) U cauchy) (.inr ..), HaveSameLegs (F := 𝔽) J.left J.third →
        ∀ A (P : Type) [Meets (2 * frank n - 1) P] (x : P → _), Over.Realises x J.numbers A →
          ∃ G, IsGood R S Fr G ∧ (∀ᶠ p in almost P, ((x p).1.det, (x p).2) ∈ G) ∧ FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G} := by
  have half := group ▸ isHalf le
  obtain ⟨𝓕, Θ, s, near, count, ready⟩ := exists_ready R le group lie
  have bump (t) : 0 < back (base n) Θ t := mul_pos (div_pos (Real.exp_pos t) Link.field_degree_pos) ((ready ⊤ (by simp)).pos _)
  choose 𝒯 slack supplies tiny using fun K : ℕ => exists_slack near (K := K + 2) (by simp) (by have := (ready ⊤ (by simp)).fast.1; unfold back; fun_prop) bump
  have few (K) := (supplies K).countable
  choose A small good enough using fun K => (FormsAsCovers.Cover.boxes (n := base n) R Γ).exists_enough S (𝒯 K)
  have few' (K) := (small K).to_subtype
  have all := Set.countable_iUnion small
  obtain ⟨χ, prof, dense⟩ := GraphMeasures.exists_dense (flow Γ)
  choose θ B₁ B₂ early close theta₁ theta₂ signed using fun (i : {i // Window (3 / 4) 0 (χ i)} × ℕ) => exists_early (n := base n) R half i.1.2 (Nat.one_div_pos_of_nat (n := i.2))
  obtain ⟨Ω, tame, wide⟩ := have r := ready ⊤ (by simp); exists_wide (n := base n) (R := R) half r.fast r.pos (by simpa using! (r.bump 0).2)
  obtain ⟨E, u, eqs, mem, h⟩ := Link.main le rich lie 𝓖 𝓗 𝓜 𝓣 <| (((count.insert Ω).union ((Set.countable_range fun i : _ × ℤ => Z.shift (Z.real i.2) (B₁ i.1)).union
    (Set.countable_range fun i : _ × ℤ => Z.shift (Z.real i.2) (B₂ i.1)))).image (·, 0, 0)).union <| ((((all.image (·.whole)).union
      (all.image fun J => J.whole ⊓ J.depth • crossings R)).insert (crossings R)).union (t := gens (n := base n) R (𝒯 0)) (Set.countable_range _)).image (0, ·, 0)
  have bands {f} (m) (t) : f ∈ trueEquationBands R (base n) E.range := mem _ (.inl ⟨f, m, rfl⟩) (theta_mem_triples t)
  have firsts {J} (m) (t) : (0, J, 0) ∈ named R (base n) E.range := mem _ (.inr ⟨J, m, rfl⟩) (first_mem t)
  replace ready := ready _ fun f m => bands (.inl (.inr m))
  have cross := (exists_crossings R).choose_spec.1
  have has (K J) (m : J ∈ A K) : HasFibre E.range J := have m := Set.mem_iUnion_of_mem K m
    ⟨firsts (.inl (.inr (.inl ⟨J, m, rfl⟩))) J.stable, firsts (.inl (.inl rfl)) cross, firsts (.inl (.inr (.inr ⟨J, m, rfl⟩))) (J.stable.inf (cross.smul J.depth_pos.le))⟩
  replace firsts := fun J m => firsts (J := J) (.inr m) (stable_gens le m)
  refine ⟨E, u, eqs, h.mono fun _ ⟨U, cauchy, steady, h⟩ => ⟨U, cauchy, steady, fun J tie _ P₀ _ x₀ r => ?_⟩⟩
  obtain ⟨o, h⟩ := h J tie r
  obtain ⟨τ, zero, spreads⟩ : ∃ τ : P₀ → (Z → ℝ) →ₗ[ℝ] ℝ, (∀ p, (x₀ p).1.det.z ≠ 0 → τ p = 0) ∧ ∀ᶠ p in almost P₀, (x₀ p).1.det.z = 0 →
      Spreads Γ.group (trueEquationBands R (base n) E.range) (graph (x₀ p).1.det) (τ p) ∧
        ∀ f ∈ trueEquationBands R (base n) E.range, τ p f = orderAt R o (fun p => (x₀ p).1.det) p (f, 0, 0) := by
    obtain ⟨G, full, k⟩ := h.spreads.exists_mem
    choose! τ k using k
    exact ⟨fun p => if (x₀ p).1.det.z = 0 then τ p else 0, fun _ z => ite_eq_right z, Eventually.mono full fun p m z => by rw [group]; simpa only [z, ite_true] using k p m z⟩
  choose T full obeys using fun K => (h.toAnchored.rules ready (has K) (supplies K).1 zero spreads).exists_top
  obtain ⟨G, full, facts⟩ := ((eventually_countable_forall (p := fun p K => p ∈ T K)).2 full |>.and <| h.eq.and <| h.bounded.and <| h.nonneg.and <| spreads.and <|
    eventually_sharp h.toAnchored ready (supplies 0).1 firsts spreads).exists_mem
  let G' := (fun p => ((x₀ p).1.det, (x₀ p).2)) '' G
  replace full : ∀ᶠ p in almost P₀, ((x₀ p).1.det, (x₀ p).2) ∈ G' := mem_of_superset full fun p m => ⟨p, m, rfl⟩
  have bounded : FormsAsCovers.Cover.Model.IsBounded {q : Pair n × _ | (q.1.det, q.2) ∈ G'} := fun i => ⟨(0, .single i 1), fun q ⟨p, m, e⟩ fin => by
    rw [Prod.mk.injEq] at e; simp [Over.val, extra, abs_of_nonneg (e.2 ▸ (facts p m).2.2.1 (e.1 ▸ fin) i)]⟩
  have key {P : Type} [Divisors P] (y : P → _) (m : ∀ p, y p ∈ G') (chains : IsChains fun p => (y p).1) (unit : ∀ χ, (fun p => extra (y p).2 χ) ∈ units P) :
      ∃ τ w, AreOrders (n := base n) R Γ E.range (y · |>.1) τ w ∧ Sharp (n := base n) R (𝒯 0) (y · |>.1) (τ · ∘ₗ profileDivisor Γ) (w · ∘ₗ .inr .. ∘ₗ .inl ..) ∧
        ∀ K, GraphMeasures.Obeys ((FormsAsCovers.Cover.boxes (n := base n) R Γ).only (A K)) (𝒯 K) (y · |>.1) (τ · ∘ₗ profileDivisor (n := base n) Γ)
          (fun J p => w p (0, J.1.div, 0) / (fdeg (base n) * ∫ v, J.1.div v)) ⊤ := by
    choose f m e using m
    obtain rfl := funext e
    replace facts (p) := facts _ (m p)
    have k : AreOrders (n := base n) R Γ E.range (fun p => (x₀ (f p)).1.det) (τ <| f ·) fun p => orderAt R o (fun p => (x₀ p).1.det) (f p) :=
      ⟨chains, fun ⟨t, χ, eq⟩ => Set.mem_of_eq_of_mem (funext fun p => by rw [orderAt_eq t, ← eq, (facts p).2.1]; ring) (unit χ),
        fun p _ m l => (facts p).2.2.2.1 _ m l .rfl .rfl, fun _ => zero _, (facts · |>.2.2.2.2.1)⟩
    exact ⟨_, _, k, ⟨k.lies, le, (supplies 0).1, few 0, (facts · |>.2.2.2.2.2), fun m => by simpa [Triple.deg₁, Triple.deg₂] using k.unit (firsts _ m)⟩,
      fun K => obeys K f fun p => (facts p).1 K⟩
  replace wide : ∃ Ω ∈ trueEquationBands R (base n) E.range ⊓ (mild _).map (profileDivisor (n := base n) Γ), IsTheta R.curve.square Ω ∧ ∀ u ∈ Γ.group, slow Z 1 u ≤ Ω u :=
    ⟨Ω, ⟨bands (.inl (.inl rfl)) wide.1, tame⟩, wide⟩
  refine ⟨G', fun P _ y m chains unit => ?_, full, bounded⟩
  obtain ⟨τ, w, k, sharp, obeys⟩ := key y m chains unit
  obtain ⟨K, make⟩ := ((tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop).eventually (GraphMeasures.exists_base (Y := flow Γ) chains)).exists
  obtain ⟨D, orders, fibre, slacks⟩ := make (supplies K) (obeys K) (fun _ => near.1) (fun θ m => (k.exists_unit (ready.signed m).1.mem).imp fun u => .imp_right fun e p fin =>
      ((k.spreads p fin.1).2 _ (ready.signed m).1.mem).trans (by rw [e, fin.1, fin.2]; ring)) fun J => by
    have := Link.field_degree_pos (n := base n); have : 0 < ∫ v, J.1.div v := J.1.pos
    convert Submodule.smul_mem _ (fdeg (base n) * ∫ v, J.1.div v)⁻¹ (k.unit (has K J J.2).div) using 2 with p
    simp only [Triple.deg₁, Triple.deg₂]
    generalize ∫ v, J.1.div v = a at this; simp; field_simp
  refine ⟨⟨_, k.lies.nonneg, k.lies.plain, fun {ψ} window ε pos => ?_, _, sharp.areFibres, degree (n := base n) R, fun _ ε => ?_, fun 𝔭 _ _ a e _ => sharp.squeeze a 𝔭 e⟩, A K, 𝒯 K,
    ⟨small K, few K⟩, good K, (supplies K).1, enough K, D, orders, fibre ▸ obeys K, fun j => ⟨_, (slacks j).2.1, (slacks j).1, (supplies K).small j⟩,
    have ⟨m, e⟩ := fast_mild (n := base n) (Γ := Γ) ready.fast
    ⟨_, m, fun _ => (bump _).le, k.exists_max m (fun _ => (bump _).le) (by simpa [e] using! (ready.bump 0).1), fun j y l => by
      rw [(slacks j).1, two_nsmul]; exact (add_le_add (tiny K j _ l) (tiny K j _ l)).trans_eq (by dsimp; ring)⟩, fun m c _ => k.above half ready wide m c,
      k.thetas half ready wide, fun J => by rw [fibre]; exact k.unit_fibre (has K J J.2)⟩
  · obtain ⟨⟨i, under⟩, j, tiny⟩ := And.intro (dense window.1 _ (half_pos pos)) (exists_nat_one_div_lt (half_pos pos))
    let x : {i // Window (3 / 4) 0 (χ i)} × ℕ := (⟨i, prof i, fun z => window.near fun e => z (((under _).1.trans_eq e).antisymm ((prof i).1 _))⟩, j)
    exact ⟨θ x, early x, fun y l => (abs_sub_le _ (χ i y) _).trans ((add_le_add ((close x y l).trans tiny.le)
      (abs_le.2 (by constructor <;> linarith [under y]))).trans_eq (add_halves ε)), k.sized (theta₁ x) (theta₂ x) (signed x) fun j =>
        ⟨bands (.inr (.inl ⟨(x, j), rfl⟩)) (Eqns.isTheta_shift (theta₁ x) _), bands (.inr (.inr ⟨(x, j), rfl⟩)) (Eqns.isTheta_shift (theta₂ x) _)⟩⟩
  obtain ⟨P, _, x, places⟩ := FormsAsCovers.Cover.Model.exists_places (S := {q | (q.1.det, q.2) ∈ G'}) J steady two (r.lives full) bounded
  obtain ⟨τ, w, k, sharp, -⟩ := key (fun p => ((x p).1.det, (x p).2)) (places.mem · |>.1) places.dets fun χ => (places.mem_units _).2 ⟨(0, χ), by simp [Over.val]⟩
  refine sharp.degree_near ⟨by omega, (convex_legs k.1).1, (convex_legs k.1).2.1, Thick.exists_pos places.toRealises, fun {φ} a z => ?_⟩ lie even
  have pos := a.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) a.3 a.1 z.ne'
  obtain ⟨u, m, s, near, l⟩ := k.above half ready wide (neg_mem (mem_weightDominated a)) a.2.neg (half_pos pos)
  rw [integral_neg'] at near
  exact ⟨-u, neg_mem m, -s, by linarith [le_of_abs_le near], fun p z => by
    have := (l p z).1; simp only [map_neg] at this; exact (neg_le.1 this).trans_eq' (by dsimp; ring)⟩

end FormsAsCovers.Summit.Cover
