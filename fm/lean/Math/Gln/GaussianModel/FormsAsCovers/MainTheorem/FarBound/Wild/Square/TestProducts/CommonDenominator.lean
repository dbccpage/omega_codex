import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.FiniteScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.CountableRowChoice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.ExteriorProduct
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ExactRows

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Set Filter Topology FormsAsCovers.Blur.ModuleRanks
open Grand.Variety (emb ev od late)
open QuaternionForms (move moveHom)
open Robustness.Bridge (lies_image)
open Robustness.Polytopes (Absorbs)
open FormsAsCovers.Blur.True (ground)
open scoped Pointwise ENNReal

section
variable {F : Type} [OpField F] {N : Set F} {T T' V : Set Site}

theorem exists_back (c : V.Countable) (on : ∀ a ∈ N, Lies V a) (few : (T ∪ T').Countable) (σ y : F) : ∃ g : Laurent.Sym, (∀ a ∈ N, g • ev a = a) ∧ Lies (T ∪ T')ᶜ (g • od σ) ∧
    (V ⊆ Tᶜ → Lies Tᶜ (g • y)) := by
  obtain ⟨γ, same⟩ := GaussianFoundations.Site.exists_extend c TestsBoundedBy.even.injective.injOn
  obtain ⟨A, sub, cA, den⟩ := (lies_image γ⁻¹ (Variety.lies_range_odd_oddEmbedding σ)).exists_countable
  obtain ⟨B, -, cB, share⟩ := (OpField.lies (γ⁻¹ • y)).exists_countable
  obtain ⟨g, fix, away⟩ := exists_away (T := (A ∪ B) \ V) ((cA.union cB).mono sdiff_le) c few fun _ => And.right
  refine ⟨g * γ⁻¹, fun a m => ?_, mul_smul g γ⁻¹ (od σ) ▸ (lies_image g den).mono ((image_mono (show A ⊆ (A ∪ B) \ V from fun s m => ⟨.inl m, fun i => ?_⟩)).trans away), fun h =>
    mul_smul g γ⁻¹ y ▸ (lies_image g share).mono (image_subset_iff.2 fun s m => (em (s ∈ V)).elim (fun i => mem_of_eq_of_mem (s := Tᶜ) (fix s i) (h i))
      fun i => mt .inl (away ⟨s, ⟨.inr m, i⟩, rfl⟩))⟩
  · rw [show ev a = _ from QuaternionForms.move_eq _ (on a m) same, mul_smul, inv_smul_smul, (on a m).fixed fix]
  obtain ⟨_, o, rfl⟩ := sub m
  exact Variety.disjoint_halves.notMem_of_mem_right o ⟨_, (same _ i).symm.trans (by simp)⟩

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

local notation "𝕊" => Op (Sht (matrices L) n)

theorem finite_tiny {𝓖 : Setting L n} {δ} {R : Set 𝕊} : Variety.Cover.Tiny 𝓖.factor.H δ R → R.Finite
  | ⟨_, _, ⟨_, A, _, _, _, e⟩, l, _⟩ => A.finite_toSet.subset (l.trans e.ge)

open Classical in
def unit (𝓖 : Setting L n) (ψ : Exponent n) : ℕ → 𝕊 := if ψ = 0 then 1 else fun j => Volume.ofMap (𝓖.u ψ j).rep.1

theorem isUnit_unit (𝓖 : Setting L n) (ψ j) : IsUnit (unit 𝓖 ψ j) := by unfold unit; split; exacts [isUnit_one, (Units.isUnit _).map _]

variable [NeZero (2 * frank n - 2)] (c : Setup L n) {D : ℚ} {η : ℚ}

local notation "𝒜" => Graded.sec (sections c.R)

def fam : 𝕊 →ₒ c.R := (UltraPower.diag late).comp (emb 𝕊 c.M.X.F)

def limit : (ℕ → 𝕊) →+* c.R := (UltraPower.mk late).comp ((emb 𝕊 c.M.X.F).toRingHom.compLeft ℕ)

def power (v : c.V) : c.R := UltraPower.diag late (c.M.x v)

def IsJoint (η D : ℚ) (S : Set 𝕊) (o₀ := c.γ 0) : Prop := S.Finite ∧ ∀ T : Set Site, T.Countable →
  ∃ σ ∈ 𝒜 η, IsUnit σ ∧ Lies Tᶜ σ ∧ ∃ y : c.R, ‖y‖ ≤ η ∧ ∀ a ∈ S, ∃ q ∈ 𝒜 (D + η), y ∣ power c (D • o₀) * fam c a * σ - q

def Near (v : c.V) : AddSubmonoid (ℕ → 𝕊) := (𝒜 0).toAddSubmonoid.comap ((AddMonoidHom.mulLeft (power c (-v))).comp (limit c).toAddMonoidHom)

theorem sec_zero : 𝒜 0 = FormsAsCovers.Blur.sec c.R 0 := congrArg (FormsAsCovers.Blur.sec c.R) Rat.cast_zero

theorem fam_const (k : Op (ground c.𝓖).k.lin) : fam c (emb _ 𝕊 k) ∈ 𝒜 0 := by
  have : fam c (emb _ 𝕊 k) = emb _ c.M.X.Lim (UltraPower.diag late k) :=
    (congrArg (UltraPower.diag late) (c.M.adjoins.tower k)).trans (UltraPower.map_diag ..).symm
  rw [this, sec_zero]
  exact FormsAsCovers.Blur.Sections.const_mem (RingHom.mem_range_self ..)

theorem smul_power (g : Laurent.Sym) (v) : g • power c v = power c v := (map_smul ..).symm.trans (congrArg _ ((c.M.scalar v).2 g))

theorem power_mul (v w) (a b : c.R) : power c v * a * (power c w * b) = power c (v + w) * (a * b) := by
  rw [(Apart.of_fixed (smul_power c · w)).commute.symm.mul_mul_mul_comm]; exact congrArg (· * _) ((congrArg _ (c.M.x.map_add_eq_mul ..)).trans (map_mul ..)).symm

variable {c}

theorem copy_sec (g : Laurent.Sym) {s} (m : s ∈ 𝒜 D) : g • s ∈ 𝒜 D := FormsAsCovers.Blur.Image.copy_mem g m

theorem move_sec {s} (J) (m : s ∈ 𝒜 D) : move J s ∈ 𝒜 D := (QuaternionForms.exists_move_eq J s).elim fun g e => e ▸ copy_sec g m

theorem Near.mul {v w y z} (a : y ∈ Near c v) (b : z ∈ Near c w) : y * z ∈ Near c (v + w) := by
  have : power c _ * limit c y * (power c _ * limit c z) ∈ _ := (sections c.R).mul_mem a b
  rwa [power_mul, ← map_mul, ← neg_add, add_zero] at this

theorem Near.move {v z} (J) (a : z ∈ Near c v) : (moveHom J <| z ·) ∈ Near c v := by
  obtain ⟨g, e⟩ := Variety.exists_move_on J (countable_range z)
  refine mem_of_eq_of_mem (s := 𝒜 0) (show power c _ * limit c _ = g • (power c _ * limit c z) from ?_) (copy_sec g a)
  rw [smul_mul', smul_power]
  exact congrArg _ (.trans (congrArg (UltraPower.mk late) (funext fun j => (congrArg _ (e _ ⟨j, rfl⟩)).trans (map_smul (emb 𝕊 c.M.X.F) ..))) (UltraPower.smul_mk ..).symm)

variable {E : Submodule ℚ (Exponent n)} (sub : ∀ ψ ∈ E, ψ.val ∈ c.V)

def into : E →+ c.V := .mk' (fun ψ => ⟨_, sub ψ ψ.2⟩) fun _ _ => rfl

theorem unit_near (ψ : E) : unit c.𝓖 ψ ∈ Near c (into sub ψ) := by
  unfold unit; split_ifs with z; swap
  · exact mem_of_eq_of_mem (s := 𝒜 0) (map_mul (UltraPower.mk late) (fun _ => c.M.x (-into sub ψ)) fun j => emb 𝕊 c.M.X.F (Volume.ofMap (c.𝓖.u ψ.1 j).rep.1)).symm
      ((sec_zero c).ge (c.M.unit (sub ψ ψ.2) z))
  simpa [Near, Submodule.coe_eq_zero.1 z, power] using (sections c.R).one_mem

theorem unitProductAddClosure_le (ψ : E) : unitProductAddClosure (Op (ground c.𝓖).k.lin) (fun φ : E => unit c.𝓖 φ) ψ ≤ Near c (into sub ψ) := AddSubmonoid.closure_le.2 fun _ ⟨φ, k, e⟩ => by
  simpa only [e, ← map_add, add_neg_cancel_right, add_zero] using! Near.mul (Near.move TestsBoundedBy.even (Near.mul (unit_near sub (ψ + φ)) (unit_near sub (-φ))))
    (show (fun _ => emb _ 𝕊 k) ∈ Near c 0 by simpa [Near, power] using! fam_const c k)

set_option maxHeartbeats 1600000 in
theorem exists_isJoint {𝓡} (absorbs : Absorbs c 𝓡) (pos : 0 < η) (o₀ := c.γ 0) : ∃ δ > 0, ∀ ⦃D⦄ ⦃Z : Set (ℕ → 𝕊)⦄ ⦃V⦄, 0 ≤ D → Z.Finite →
    (∀ z ∈ Z, (∀ j, Lies V (z j)) ∧ ∃ v, z ∈ Near c v ∧ power c (D • o₀ + v) ∈ 𝒜 D) → ∀ᶠ j in late, ∀ R ∈ 𝓡, Variety.Cover.Tiny c.𝓖.factor.H δ R →
      ∀ J, (∀ a ∈ R, Lies Vᶜ (move J a)) → IsJoint c η D (move J '' R * (· j) '' Z) o₀ := by
  have half : Blur.True.Pos fun _ : Unit => η / 2 := fun _ => half_pos pos
  obtain ⟨δ, z, rows⟩ := absorbs fun l k => eventually_inf_principal.1 ((Blur.True.Tower.Terms.exact (l := l.comap (Subtype.val : {R : Set 𝕊 // R.Finite} → _))
    (fun _ _ p q => tendsto_comap.eventually (k p q)) (·.2.image _) half (by rwa [zero_add]) (show (0 : ℝ) < η / 2 by positivity)) |> fun h =>
      eventually_inf_principal.2 ((eventually_comap.1 h).mono fun R h (f : R ∈ {R : Set 𝕊 | R.Finite}) => (h ⟨R, f⟩ rfl : ∃ s ∈ 𝒜 (η / 2), IsUnit s ∧ ∃ y : c.R, ‖y‖ ≤ η / 2 ∧
        ∀ a ∈ emb 𝕊 c.M.X.F '' R, ∃ q ∈ 𝒜 (0 + η / 2), y ∣ ev (UltraPower.diag late a) * od s - q)))
  refine ⟨δ, z, fun D Z V nonneg fin mem => ?_⟩
  have := fin.to_subtype
  refine ((Blur.True.Tower.terms_range (z := fun (z : Z) j => c.M.x (D • o₀) * emb 𝕊 c.M.X.F (z.1 j)) fun z => Blur.True.Tower.terms_of_mem (X := c.M.X.tower) (a := fun _ => D) <| by
    obtain ⟨v, a, b⟩ := (mem z z.2).2
    have : power c _ * 1 * (power c _ * limit c z) ∈ _ := (sections c.R).mul_mem ((mul_one (power c _)).symm ▸ b) a
    rw [power_mul, add_neg_cancel_right, one_mul, add_zero] at this
    exact mem_of_eq_of_mem (s := 𝒜 D) (map_mul (UltraPower.mk late) (fun _ => c.M.x _) _) this).exact (fun _ => finite_range _) half
      (fun _ => add_pos_of_nonneg_of_pos nonneg (half ())) (show (0 : ℝ) < η / 2 by positivity)).mono fun j ⟨s, ms, us, y, ny, first⟩ R m tiny J off => ?_
  have few : R.Finite := finite_tiny tiny
  obtain ⟨t, mt, ut, w, nw, second⟩ := rows R m tiny few
  refine ⟨(few.image _).mul (fin.image _), fun T count => ?_⟩
  obtain ⟨γ, copy⟩ := Variety.exists_move_on J few.countable
  have := few.to_subtype
  obtain ⟨A, out, cA, on⟩ := (lies_pi.2 fun a : R => off a a.2).exists_countable
  obtain ⟨B, low, cB, lies⟩ := (lies_pi.2 fun z : Z => (mem z z.2).1 j).exists_countable
  simp only [forall_mem_range] at first
  choose q num dvd using first
  obtain ⟨g, back, fresh, share⟩ := exists_back (N := range fun z : Z => power c (D • o₀) * fam c (z.1 j)) cB (forall_mem_range.2 fun z =>
    (lying c.R _).mul_mem (Lies.of_fixed (smul_power c · _)) ((OpHom.lies_iff _).2 (lies.apply z))) (cA.union count) s y
  obtain ⟨⟨C, cC, old⟩, G, cG, row⟩ := And.intro (exists_sites (countable_range (g • q ·))) (exists_sites (few.image (fam c)).countable)
  obtain ⟨k, home, new, -⟩ := exists_back cG row ((cC.preimage γ.injective).union (count.preimage γ.injective)) t w
  replace new : Lies (C ∪ T)ᶜ (γ • k • od t) := (lies_image γ new).mono (image_subset_iff.2 le_rfl)
  obtain ⟨x, left, right, small⟩ := Variety.exists_ideal_sup (UltraPower (Op (ground c.𝓖).k.lin) late) (g • y) (γ • k • w)
  refine ⟨g • od s * γ • k • od t, add_halves η ▸ (sections c.R).mul_mem (copy_sec g (move_sec _ ms)) (copy_sec γ (copy_sec k (move_sec _ mt))),
    ((us.map od).map (MulSemiringAction.toRingHom _ _ g)).mul (((ut.map od).map (MulSemiringAction.toRingHom _ _ k)).map (MulSemiringAction.toRingHom _ _ γ)),
    (lying c.R _).mul_mem (fresh.mono (by simp)) (new.mono (by simp)), x, by simp only [rank_smul] at small; linarith!, ?_⟩
  rintro _ ⟨_, ⟨a, i, rfl⟩, _, ⟨z, o, rfl⟩, rfl⟩
  obtain ⟨p, mp, second⟩ := second _ ⟨a, i, rfl⟩
  have first := map_dvd (MulSemiringAction.toRingHom _ _ g) (dvd ⟨z, o⟩)
  replace second := map_dvd (MulSemiringAction.toRingHom _ _ γ) (map_dvd (MulSemiringAction.toRingHom _ _ k) second)
  simp only [MulSemiringAction.toRingHom_apply, smul_sub, smul_mul'] at first second
  rw [show UltraPower.diag late (c.M.x (D • o₀) * emb 𝕊 c.M.X.F (z j)) = power c (D • o₀) * fam c (z j) from map_mul ..,
    back (power c (D • o₀) * fam c (z j)) ⟨⟨z, o⟩, rfl⟩] at first
  rw [show k • ev (UltraPower.diag late (emb 𝕊 c.M.X.F a)) = fam c a from home _ ⟨a, i, rfl⟩, ← map_smul, ← copy a i] at second
  refine ⟨γ • k • p * g • q ⟨z, o⟩, by convert (sections c.R).mul_mem (copy_sec γ (copy_sec k mp)) (copy_sec (D := D + η / 2) g (num ⟨z, o⟩)) using 2; ring,
    (((left (dvd_refl _) : x ∣ _).trans (.trans ⟨_, (((OpHom.lies_iff (fam c)).2 (on.apply ⟨a, i⟩)).apart (share fun _ m i => out i (low m)) disjoint_compl_right).commute⟩
      ((mul_dvd_mul_left (fam c (move J a)) first).mul_right (γ • k • od t)))).add (((right (dvd_refl _) : x ∣ _).trans second).mul_right (g • q ⟨z, o⟩))).trans (dvd_of_eq ?_)⟩
  simp only [mul_sub, sub_mul, map_mul (fam c), mul_assoc, ((old _ ⟨⟨z, o⟩, rfl⟩).apart new (disjoint_compl_right.mono_left subset_union_left)).commute.eq, sub_add_sub_cancel]
  exact congrArg (· - _) ((Apart.of_fixed (smul_power c · _)).commute.left_comm _).symm

end FormsAsCovers.Summit.Far.Halves.Kept
