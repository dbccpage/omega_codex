import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Entries
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Readings.Trace
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ImageEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.RemainingCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.ClassSheets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Fintype Matrix
open scoped Classical NNReal Kronecker

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Readings

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E MumfordTateTateForms.LG
open MumfordTateTateForms.N (mx)

variable {K₀ K : IntermediateField ℚ ℂ} [NumberField K] {n g l k δ p : ℕ} [Fact p.Prime]
  {Φ : Raw K₀ n g} {A : Arith} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}

section

variable {π : c.Pt p} (Λ : π.Loc)

noncomputable def frameMatrix : PeriodBoundConeSystems.Mat π.o.O (Λ.I c.F₁) (Λ.I c.F₁) := fun j =>
  (1 : Matrix ((c.F₁.mul Λ.o.ix).ι j) _ (π.o.O j)) ⊗ₖ
    ((of fun q q' => π.o.rd j (π.φ j ((Λ.sh j q').1 (fS' c j (Λ.sh j q))))) ⊗ₖ
      (1 : Matrix (Λ.a.ix.ι j) _ (π.o.O j)))

theorem frameMatrix_property_of_surjective (deep : ∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ π.r j)
    (all : ∀ j, Function.Surjective (Λ.sh j)) : π.w.S.AsymptoticMatrixCondition (frameMatrix Λ) := by
  have inv : ∀ᶠ j in c.UU, ∃ t : Matrix (Λ.Sh.ι j) (Λ.Sh.ι j) (π.o.O j), ∀ q q',
      ∑ y, π.o.rd j (π.φ j ((Λ.sh j y).1 (fS' c j (Λ.sh j q)))) * t y q' =
        if q = q' then (p : π.o.O j) ^ c.Q₀ j ^ 1 else 0 := by
    filter_upwards [π.ok, frame_small c] with j ok small
    have int := fun f => E.mem_admissible_iff.1 (ok.2.1 f)
    obtain ⟨M, e, bd⟩ := exists_left_inverse_conjugate_matrix_norm_le (π.φ j) (fun f => (int f).2) (ok.2.2.2.2 _ fun _ _ => rfl).1
    have two : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.2 (Fact.out : p.Prime).two_le
    have mem (a σ) : (p : ℂ_[p]) ^ c.Q₀ j * M a σ ∈ E.PadicFieldIntegerSubring (π.o.k j) := pow_mul_mem_integers_iff.2
      ⟨MumfordTateTateForms.LU.left_inverse_entry_mem_of_entry_mem _ _ M (e.trans (by congr!)) (fun _ _ => (int _).1) a σ, (bd a σ).trans
        ((pow_le_pow_right₀ one_le_two small.2.1).trans (pow_le_pow_left₀ zero_le_two two _))⟩
    refine ⟨fun y q => π.o.rd j (p ^ c.Q₀ j * M (Λ.sh j q) (Λ.sh j y)), fun q q' =>
      (reduction_sum_mul (fun _ => ok.2.1 _) fun _ => mem _ _).trans ?_⟩
    have e := congrFun₂ e (Λ.sh j q') (Λ.sh j q)
    rw [Matrix.mul_apply, ← Function.Bijective.sum_comp ⟨(Λ.sh j).injective, all j⟩] at e
    simp only [of_apply] at e
    simp only [mul_comm (π.φ j _), mul_assoc, ← Finset.mul_sum, e]
    by_cases h : q = q'
    · rw [h, Matrix.one_apply_eq, mul_one, Pw.placeReduction_prime_pow, ite_eq_left rfl, pow_one]
    · rw [Matrix.one_apply_ne' ((Λ.sh j).injective.ne h), mul_zero, Pw.placeReduction_zero, ite_eq_right h]
  obtain ⟨t, inv⟩ := Filter.skolem.1 inv
  exact (X.lw π.w.S).quasiIso_kronecker (ι := c.F₁.mul Λ.o.ix) (κ := c.F₁.mul Λ.o.ix) (ν := Λ.B) (ν' := Λ.B)
    _ _ .one ((X.lw π.w.S).quasiIso_kronecker (ι := Λ.Sh) (κ := Λ.Sh) (ν := Λ.a.ix) (ν' := Λ.a.ix) _ _
      (quasiInvertible_of_mul_eq_prime_pow (.of_eq (.of_forall fun _ => rfl)) (isLittle_of_lt_ten deep (by omega)) inv).1 .one)

noncomputable def turn (θ : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) (j : ℕ) : Equiv.Perm ((Λ.I c.F₁).ι j) :=
  Equiv.prodCongrLeft fun q => (FP.rtE (θ j (Λ.sh j q.1))).prodCongr (.refl _)

theorem parameter_eq_omega_turn (θ : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : Λ.sheetwiseRightProduct θ = X.om π.w.S (turn Λ θ) := rfl

theorem red_of_eq {j : ℕ} {I I' : Type} (int : ∀ f, π.φ j f ∈ E.PadicFieldIntegerSubring (π.o.k j))
    {t : Matrix I' I ℂ_[p]} {t' : Matrix I' I (π.o.O j)} (F : Matrix I' I (c.X j).S)
    (h : ∀ y x, t y x = π.φ j (F y x)) (h' : ∀ y x, t' y x = π.o.rd j (t y x)) : π.Red t t' :=
  fun y x => ⟨h y x ▸ int _, (h' y x).trans (Pw.placeReduction_eq_projection _)⟩

variable {e : BoxSides c.b c.V} {j : ℕ} (f : Λ.o.ix.ι j → Λ.a.ix.ι j → c.β.ι j → e.ix.ι j → (c.X j).S)

noncomputable def traces :
    ((c.X j).G → c.AffineMapsAtLevel j) → Matrix ((Λ.I c.F₁).ι j) (((c.F₁.mul c.β).mul e.ix).ι j) (c.X j).S :=
  twistedTrace (fun h y x => (FP.rtE h).symm y.1.1 = x.1.1)
    fun y x => fS' c j (Λ.sh j y.2.1) * f y.1.2 y.2.2 x.1.2 x.2

theorem size_traces {M : ℕ} (big : 3 ≤ M) (hb : ∀ y, (c.X j).Nice M M (fS' c j y))
    (hG : card (c.X j).G ≤ 2 ^ M) (hf : ∀ m a β μ, (c.X j).HasIntegralSize (M ^ 7) (f m a β μ)) (θ y x) :
    (c.X j).HasIntegralSize (M ^ 8) (traces Λ f θ y x) := by
  have z := (c.X j).isSz c.st
  refine z.mono (z.sum' _ _ (M + M ^ 7) M (fun σ _ => ?_) hG) ?_
  · split_ifs
    exacts [(z.mul ((hb _).sz c.st) (hf _ _ _ _)).smul c.st σ, z.zero _]
  · linarith [Nat.le_self_pow (n := 7) (by omega) M, Nat.mul_le_mul_right (M ^ 7) big]

theorem red_traces (int : ∀ f, π.φ j f ∈ E.PadicFieldIntegerSubring (π.o.k j)) (all : Function.Surjective (Λ.sh j))
    {t : Matrix ((Λ.I c.F₁).ι j) (((c.F₁.mul c.β).mul e.ix).ι j) (π.o.O j)}
    (ht : ∀ y x, t y x = π.o.rd j
      (π.φ j (if y.1.1 = x.1.1 then (Λ.sh j y.2.1).1 (f y.1.2 y.2.2 x.1.2 x.2) else 0)))
    (θ : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : π.Red ((traces Λ f (θ j)).map (π.φ j))
      (frameMatrix Λ j * (mx (π.o.O j) (turn Λ θ j) * t)) := by
  refine red_of_eq int _ (fun _ _ => rfl) fun y x => (middle_mul_apply _ _ y x).trans ?_
  have turned (z) := (E.indexMatrix_mul_apply (turn Λ θ j).injective t x).1 ((turn Λ θ j).symm z)
  simp only [Equiv.apply_symm_apply, ht] at turned
  refine (Finset.sum_congr rfl fun q _ => congrArg _ (turned _)).trans
    ((reduction_sum_mul (fun _ => int _) fun _ => int _).trans (congrArg _ ?_))
  refine Eq.trans (Fintype.sum_bijective _ ⟨(Λ.sh j).injective, all⟩ _ _ fun q => ?_)
    (map_sum (π.φ j) _ _).symm
  rw [← map_mul, mul_ite, mul_zero]
  exact congrArg _ (X.ite_congr_of_iff_of_eq .rfl (map_mul _ _ _).symm rfl)

theorem card_source (ex : Λ.SidesAgreeExceptOrderOne e fun _ => False) (all : ∀ j, Function.Surjective (Λ.sh j)) :
    ∀ᶠ j in c.UU, card (((c.F₁.mul c.β).mul e.ix).ι j) = c.d₀ * card ((Λ.I c.F₁).ι j) := by
  filter_upwards [ex.2] with j h
  have sides : card (e.ix.ι j) = card (Λ.o.ix.ι j) * card (Λ.a.ix.ι j) := by
    simp only [card_pi, Fintype.card_fin, h.1, h.2, ite_false]
    exact Fintype.prod_sum_type (α₁ := Fin n) (α₂ := Ax) _
  simp only [card_prod, card_congr (c.eβ j), sides, Fintype.card_fin,
    card_of_bijective ⟨(Λ.sh j).injective, all j⟩]
  ring

end

theorem exists_relation [Fact l.Prime] {s : Bse c p} {D : ∀ j, Subgroup (c.X j).G} {ϱ : ℕ}
    {T : Trn s.π s.lam ϱ} (Λ : s.π.Loc) (ex : Λ.SidesAgreeExceptOrderOne s.e fun _ => False)
    (all : ∀ j, Function.Surjective (Λ.sh j)) (deep : ∀ᶠ j in c.UU, c.Q₀ j ^ 10 ≤ s.π.r j)
    (small : SmallCentres Λ) (agree : ConjugatesAgree s.π D) (orbit : InOneOrbit T D)
    (a : Option (Fin ϱ)) : ∃ R, KeepsDistances s.π.w (c.hb (c.Q₀ ^ 4)) R ∧ ∀ u ∈ s.L,
      R (s.π.w.S.op (frameMatrix Λ) (Λ.sheetwiseRightProduct (T.θ a) (Λ.bar u)))
        (s.π.w.S.op (frameMatrix Λ) (Λ.sheetwiseRightProduct (T.θ none) (Λ.bar u))) := by
  obtain ⟨Δ, h⟩ := Filter.skolem.1 (exists_entries s Λ ex small)
  obtain ⟨f, h⟩ := Filter.skolem.1 h
  obtain ⟨C, orbit⟩ := orbit
  let t : PeriodBoundConeSystems.Mat s.π.o.O (Λ.I c.F₁) ((c.F₁.mul c.β).mul s.e.ix) :=
    fun j y x => s.π.o.rd j (Λ.row c.F₁ s.e (s.π.φ j (Δ j)) j y x)
  have img (θ) {u} (hu : u ∈ s.L) := (E.Img.op (frameMatrix_property_of_surjective Λ deep all) _).comp
    ((E.Img.op (.equiv (turn Λ θ)) _).comp (v_img (t := t) (log_le_of_deep deep)
      (Cx.Pt.Loc.bar_V (log_le_of_deep deep) ex.localData_fits_of_exact hu.1) ex hu.1
      (isLittle_of_lt_ten deep (i := 6) (by omega)) ((h.and s.π.ok).mono fun j h =>
        ⟨h.2.2.1 (Δ j), h.1.1, red_of_eq h.2.2.1 _ h.1.2.2 fun _ _ => rfl⟩)))
  refine (agree _ _ (fun j => traces Λ (f j) (T.θ a j)) _ _ (C + c.d₀) ?_).imp fun R hR =>
    ⟨hR.1, fun u hu => hR.2 u hu.2 _ _ (img (T.θ a) hu) (img (T.θ none) hu)⟩
  filter_upwards [h, orbit, s.π.ok, card_source Λ ex all, frame_small c, const_le_scale c 3]
    with j h orbit ok card frame big
  obtain ⟨γ, hγ, e⟩ := orbit.2 a
  have pos : 0 < c.d₀ := (c.eβ j (Classical.arbitrary _)).2.pos
  have red := red_traces Λ (f j) ok.2.1 (all j) (t := t j)
    fun y x => congrArg (s.π.o.rd j) (h.2.2 y x)
  refine ⟨card.trans_le (Nat.mul_le_mul_right _ (by omega)),
    ((Nat.le_mul_of_pos_left _ pos).trans card.ge).trans (Nat.le_mul_of_pos_left _ (by omega)),
    size_traces Λ _ big frame.1 frame.2.2 h.2.1 _,
    (ncard_conjugates_le _ _ hγ e).trans (orbit.1.trans (by omega)), red (T.θ a), γ, hγ, ?_⟩
  have red := red (T.θ none)
  rwa [traces, ← map_twistedTrace _ _ e] at red

end MainClauses.AnabelianReciprocity.ProP.Bound.Readings
