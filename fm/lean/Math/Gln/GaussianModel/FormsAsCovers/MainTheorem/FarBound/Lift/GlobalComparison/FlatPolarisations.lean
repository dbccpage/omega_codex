import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Same
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Transport GenericFibreTheory.Rational ZeroObject
open FormsAsCovers.Shear (tw sec twAdd natural_sec)
open Robustness.Ranks (isIso_sec isIso_of_split)
open Hall.Angles.Ordinary (h₀ isLength_h₀)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' 𝔸'' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R} {g : G} {y : Subring.center B} {θ : ℝ}

variable (𝒜 g y) in
def Divides (p : Subring.center B) (k : G) : Prop := ∃ q : Subring.center B, p.1 ∈ 𝒜 k ∧ q.1 ∈ 𝒜 (g - k) ∧ p.1 * q.1 = y.1

theorem Divides.inverts {p k} (d : Divides 𝒜 g y p k) (x : inverts 𝔸 R g y X) : inverts 𝔸 R k p X := fun a => hasSum_le (fun j => by
  obtain ⟨q, u, v, e⟩ := d
  have := isIso_sec.2 x
  have iso (a b) (h : a + g = b) : IsIso ((coh j X).act a b y) := h ▸ Robustness.Ranks.isIso_act ..
  have := iso a _ rfl; have := iso (a + k - g) (a + k) (by simp)
  have : Mono ((coh j X).act a (a + k) p) := mono_of_mono_fac (h := (coh j X).act a (a + g) y) (f := (coh j X).act _ _ q)
    (by rw [GrMod.act_comp _ (show p.1 ∈ 𝒜 (a + k - a) by simpa), Subring.mem_center_iff.1 p.2, e])
  have : Epi ((coh j X).act a (a + k) p) := epi_of_epi_fac (h := (coh j X).act (a + k - g) (a + k) y) (f := (coh j X).act _ _ q)
    (by rw [GrMod.act_comp _ (by convert v using 2; abel), e])
  have := isIso_of_mono_of_epi ((coh j X).act a (a + k) p)
  exact (isoError_of_isIso _).le) (hasSum_lossAt ..) hasSum_zero

variable [Module ℝ G] {k : G}

variable (𝒜 g y k) in
def IsFlat : Prop := ∀ c : ℚ, (c : ℝ) • k ∈ AddSubgroup.closure {k | ∃ p, Divides 𝒜 g y p k}

theorem IsFlat.smul (h : IsFlat 𝒜 g y k) (c : ℚ) : IsFlat 𝒜 g y ((c : ℝ) • k) := fun d => by simpa [mul_smul] using h (d * c)

theorem isFlat_of (h : ∀ n > (0 : ℕ), ∃ p, Divides 𝒜 g y p ((n : ℝ)⁻¹ • k)) : IsFlat 𝒜 g y k := fun c => by
  rw [Rat.cast_def, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]; exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (k := {k | ∃ p, Divides 𝒜 g y p k}) (h _ c.pos)) _

theorem IsFlat.nonempty (h : IsFlat 𝒜 g y k) (c : ℚ) (x : inverts 𝔸 R g y X) {u v} (e : u + (c : ℝ) • k = v) : Nonempty ((tw 𝔸 R u).obj X ≅ (tw 𝔸 R v).obj X) := by
  replace h := h c
  generalize (c : ℝ) • k = l at h e
  induction h using AddSubgroup.closure_induction generalizing u v with
  | mem _ d => exact e ▸ ⟨period (d.choose_spec.inverts x) u⟩
  | zero => rw [← e, add_zero]; exact ⟨.refl _⟩
  | add _ _ _ _ a b => exact ⟨(a rfl).some ≪≫ (b ((add_assoc ..).trans e)).some⟩
  | neg _ _ a => exact (a (u := v) (v := u) (by simp [← e])).map (·.symm)

variable (A : Rich 𝔸) (A' : Rich 𝔸') [Transport.Same 𝔸 𝔸']

theorem χ_flat (e : IsFlat 𝒜 g y (𝔸'.h - 𝔸.h)) (m : inverts 𝔸 R g y X) :
    (A'.divisible.setting R one_pos).χ ((switch 𝔸').obj X) = (A.divisible.setting R one_pos).χ X := by
  refine congrArg (fun q : Polynomial ℝ => Hall.Angles.Regular.jet r (q.comp _)) (Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (Rat.cast_injective (α := ℝ)) fun n => ?_))
  refine ((A'.divisible.exists_poly _).choose_spec.2 _).symm.trans (.trans ?_ ((A.divisible.exists_poly X).choose_spec.2 _))
  have per := (GenericFibreTheory.Test.additive_chi (0 : G)).iso (e.nonempty n m (u := (n : ℝ) • 𝔸.h) (v := (n : ℝ) • 𝔸'.h) (by module)).some
  simp only [Frame.chi_shift, zero_add] at per
  rw [Rich.deg_eq, Rich.deg_eq]
  refine .trans ?_ per.symm
  simp only [Large.chi, show ∀ a j, ((switch 𝔸').obj X).obj.hl a j = _ from Same.homologyLength_large_obj X.obj]

theorem embeds_flat (e : IsFlat 𝒜 g y (𝔸'.h - 𝔸.h)) (nef : g ∈ A'.nef) : Embeds (into R g y A A') := by
  refine ⟨fun X => χ_flat A A' e X.2, fun {σ z K} good => ?_, fun {σ z K} good a θ X => ?_⟩
  · let τ : Stability (𝔸.Mod R) := Stability.comap (D := 𝔸'.Mod R) σ (switch 𝔸')
    have cut (θ X) (m : inverts 𝔸 R g y X) : inverts 𝔸 R g y (τ.lo θ X) ∧ inverts 𝔸 R g y (τ.hi θ X) :=
      have t := τ.cuts θ X
      (inverts_cut (σ := σ) ⟨t.1.map (switch 𝔸'), t.2, t.3⟩ (up_of_good A' good nef t.2) (inverts_switch.2 m)).imp inverts_switch.1 inverts_switch.1
    exact ⟨⟨τ.restrict (inverts 𝔸 R g y) cut, _, τ.additive.comp (inverts 𝔸 R g y).ι,
      fun a b l n => τ.sector a b l (mt (IsZero.of_full_of_faithful_of_isZero (inverts 𝔸 R g y).ι _) n)⟩, .rfl, .rfl, fun _ => rfl⟩
  · obtain ⟨i⟩ := e.nonempty (1 * a) X.2 (u := A.divisible.deg (1 * a)) (v := A'.divisible.deg (1 * a)) (by rw [Rich.deg_eq, Rich.deg_eq]; module)
    replace i := (switch 𝔸').mapIso i ≪≫ (switchTw _ X.obj).symm
    exact ⟨below_congr i, above_congr i⟩

theorem exists_rooted_flat (e : IsFlat 𝒜 g y (𝔸'.h - 𝔸.h)) (nef : g ∈ A'.nef) {τ} (b : IsBased R A' τ) :
    ∃ ρ, Pulls (into R g y A A') ρ τ ∧ Rooted (s := (part R g y A).setting) (margin r) (width r) (fun X => h₀ X.obj) ρ := by
  have k := embeds_flat (R := R) A A' e nef
  obtain ⟨ρ, p⟩ := k.pull b.1
  refine ⟨ρ, p, p.rooted k b (isLength_h₀ _) (fun X => ?_) fun {σ σ' K} q c le => ?_⟩
  · exact congrArg ENNReal.toReal (Same.homologyLength_large_obj (𝔸' := 𝔸') X.obj.obj 0 0)
  · exact complete (𝔸 := 𝔸) (g := g) (y := y) (σ := σ) (τ := σ') A' c le q.mass (fun _ _ => q.below.1) fun _ _ => q.above.1

include A in
theorem agree_flat [Transport.Same 𝔸 𝔸''] (A'' : Rich 𝔸'') (e : IsFlat 𝒜 g y (𝔸'.h - 𝔸.h)) (e' : IsFlat 𝒜 g y (𝔸''.h - 𝔸.h)) (nef : g ∈ A'.nef) (nef' : g ∈ A''.nef)
    {σ τ} (b : IsBased R A' σ) (b' : IsBased R A'' τ) (m : inverts 𝔸 R g y X) (θ) :
    (σ.below θ ((switch 𝔸').obj X) ↔ τ.below θ ((switch 𝔸'').obj X)) ∧ (σ.above θ ((switch 𝔸').obj X) ↔ τ.above θ ((switch 𝔸'').obj X)) := by
  obtain ⟨ρ, p, u⟩ := exists_rooted_flat A A' e nef b
  obtain ⟨ρ', q, v⟩ := exists_rooted_flat A A'' e' nef' b'
  obtain rfl : ρ = ρ' := u.eq ((part R g y A).action (Hall.Angles.Ordinary.action A.divisible R) fun V _ => inverts_onMod V) (Part.hasKoszul _) (Part.isLength _ (isLength_h₀ _)) v
  exact ⟨(p.below (X := ⟨X, m⟩)).symm.trans q.below, (p.above (X := ⟨X, m⟩)).symm.trans q.above⟩

theorem Comes.agree_flat {r} {i : Frame.Case r} {h h' g : i.G} {σ σ' y X} (u : Comes i h σ) (v : Comes i h' σ') (flat : IsFlat i.𝒜 g y (h' - h)) (nef : g ∈ i.A.nef)
    (m : IsIso (sec y g X)) (θ) : (σ'.below θ X ↔ σ.below θ X) ∧ (σ'.above θ X ↔ σ.above θ X) := by
  obtain ⟨𝔸, A, s, rfl, n, τ, b, rfl⟩ := u
  obtain ⟨𝔸', A', s', e, n', τ', b', rfl⟩ := v
  have : Transport.Same 𝔸 𝔸 := .refl
  have : Transport.Same 𝔸 𝔸' := ⟨fun j => Hall.Angles.Ordinary.pow_mem_of_noZero (𝔸.central j) (s.2 j) s'.1,
    fun j => Hall.Angles.Ordinary.pow_mem_of_noZero (𝔸'.central j) (s'.2 j) s.1⟩
  have iso (𝔹 : Axes i.𝒜 r) [Transport.Same 𝔸 𝔹] [Transport.Same i.𝔸 𝔹] : (switch 𝔹).obj ((switch 𝔸).obj X) ≅ (switch 𝔹).obj X :=
    ObjectProperty.isoMk _ ((((Transport.Same.model 𝔸).comp (Transport.Same.model 𝔹)).liftIso (Transport.Same.model 𝔹) (.refl _)).app X.obj)
  have k := Same.agree_flat A A' A (e ▸ flat) (by simp [IsFlat]) (n' ▸ nef) (n ▸ nef) b' b (Same.inverts_switch.2 (Robustness.Ranks.isIso_sec.1 m)) (θ - 2 * (r + 1) * Real.pi)
  rwa [Slicing.below_congr (iso 𝔸), Slicing.below_congr (iso 𝔸'), Slicing.above_congr (iso 𝔸), Slicing.above_congr (iso 𝔸')] at k

theorem IsFlat.same [Algebra ℚ R] [NeZero r] {A : Rich 𝔸} {h h'} (flat : IsFlat 𝒜 g y (h' - h)) (a : IsAmple A h) (a' : IsAmple A h') (nef : g ∈ A.nef) (m : IsIso (sec y g X)) (θ) :
    ((sharp R A h').below θ X ↔ (sharp R A h).below θ X) ∧ ((sharp R A h').above θ X ↔ (sharp R A h).above θ X) := by
  obtain zero | ⟨ρ, comes⟩ := (numbers r).comes
  · have z := zero { A, c := { R } } X
    exact ⟨iff_of_true (.zero z) (.zero z), iff_of_true (.zero z) (.zero z)⟩
  exact Comes.agree_flat (i := { A, c := { R } }) (comes _ h a) (comes _ h' a') (by simpa [smul_sub] using! flat.smul (ρ : ℚ)⁻¹) nef m θ

end FormsAsCovers.Summit.Far.Lift.Same
