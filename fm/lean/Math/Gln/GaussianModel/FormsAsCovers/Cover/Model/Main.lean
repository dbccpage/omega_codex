import Gln.GaussianModel.FormsAsCovers.Cover.Model.DegreeInvariance
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Main
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Main

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period NumberField
open GaussianFoundations.Laurent (Op OpHom)
open Over (Wide Total val)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (base n)} {𝓒 : Powers.Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E}

structure IsModel (J : Total 𝓖 𝓗 𝓒 f) (σ : Special n → SitedFieldEmbedding J.Ω J.Ω) : Prop extends Acts J σ where
  places {S} {P : Type} [Meets (2 * frank n - 1) P] {x : P → _} : ArePlaces S J x → (∀ q ∈ S, ∀ p : Graph.Pair n, p.det = q.1.det → (p, q.2) ∈ S) →
    ∃ _ : MulAction (Special n) P, Moves x ∧ Nonempty (Sections (Op J.k.lin) (val <| x ·) J.monos.Mono (OpHom.ofFEmb <| σ ·) move)

theorem Acts.isModel {B} {Φ : Host L B} {x y} {T : Over.Third 𝓖 𝓒 f x} {h : Φ.Has (T.compositum 𝓗 y)} {C : h.Count} {σ} (a : Acts C.total σ) : IsModel C.total σ :=
  ⟨a, fun r stable => (a.exists_moves r stable).imp fun _ m => ⟨m, by
    let _ := C.total.algebra
    obtain ⟨Q, q, -, big⟩ := C.exists_big
    exact nonempty_sections (𝓢 := C.𝓢) (f := Over.exponents 𝓖 𝓗 𝓒 f) C.dim Joined.two_mul_frank a.one_apply a.mul_apply a.const (by simp [move]) (by simp [move, mul_smul])
      a.tail a.mono q big r.computes r.mem_units r.big (fun g => ⟨(m.bound g).imp fun _ h => ⟨h.1, (h.2 · |>.2)⟩, m.convex g⟩)
      fun g p ψ => by rw [m.eq, val_shift, inv_inv]; rfl⟩⟩

variable (𝓖 𝓗) (rank : 2 ≤ frank n)
include rank

theorem exists_total {F : CoverField L} (𝓜 : F.Moderate) {𝓣 : F.Two} (two : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (𝓣.x i))
    {u : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq} (U cauchy) : ∃ J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := u) U cauchy) (.inr ..), IsAdelic J ∧ ∃ σ, IsModel J σ :=
  let ⟨_, _, _, C, h⟩ := exists_count 𝓖 𝓗 𝓜 rank two U cauchy; ⟨C.total, h, h.acts.imp fun _ => Acts.isModel⟩

omit rank in
variable {𝓖 𝓗} in
theorem livesOn_of_trivial (J : Total 𝓖 𝓗 𝓒 f) (one : ∀ χ, 𝓒.isUnits.Agrees (f χ) 1) : Over.IsSteady 𝓒 f ∧ Graph.LivesOn J.numbers (val '' {q | q.2 = 0}) := by
  have steady : Over.IsSteady 𝓒 f := fun i => ⟨0, le_rfl, fun t _ h m => by simpa [Grand.Sizes.Agree, Grand.Sizes.Within] using! (one (.single i t) h m).symm⟩
  refine ⟨steady, ?_⟩
  choose N null le using fun i : ℕ => Over.mem_trivialUnits (Y := J.numbers) (v := (0, .single i 1)) fun _ q => J.counts.vol_add_seg (p := q) fun t _ => by
    simpa [show JointVariety.ops J.third 1 = 1 from funext fun _ => by simp [JointVariety.ops]] using! J.mono_third (one (-(t • .single i 1)))
  refine (Over.livesOn_null ((J.sized steady).livesOn J.livesOn) (Set.countable_range N) (Set.forall_mem_range.2 null)).mono ?_
  rintro _ ⟨⟨q, -, rfl⟩, z⟩
  exact ⟨q, funext fun i => by simpa [val, Over.extra] using (le i (val q)).trans_eq (z _ ⟨i, rfl⟩), rfl⟩

theorem nonvacuous {Z : GaussianFoundations.Flow} (N : Integers.Cover (thetaCode L) Z) (lie : Z.Lie) : ∃ (F : CoverField L) (𝓜 : F.Moderate) (𝓣 : _) (U cauchy : _)
    (J : Total 𝓖 𝓗 ((𝓜.sqFactor 𝓣).adjoin (u := (1 : (ℕ →₀ ℝ) → _)) U cauchy) (.inr ..)) (σ : _) (P : Type) (_ : Meets (2 * frank n - 1) P) (x : P → _)
    (_ : MulAction (Special n) P), N.field ≤ F.field ∧ IsAdelic J ∧ Acts J σ ∧ ArePlaces {q | q.2 = 0} J x ∧ Moves x ∧
      Nonempty (Sections (Op J.k.lin) (val <| x ·) J.monos.Mono (OpHom.ofFEmb <| σ ·) move) := by
  obtain ⟨_, M, -, le, ⟨𝓜⟩, ⟨𝓣, two⟩, -⟩ := Over.exists_data n N lie
  have small {h} (m : h ∈ (𝓜.sqFactor 𝓣).H) {I : Type} (l : Filter I) : h.matrixSizes.Agree l 1 1 := fun ε e => .of_forall fun _ => by
    simpa using (((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).trans ((𝓜.sqFactor 𝓣).isUnits.agrees_one h m).symm ε e).exists
  obtain ⟨J, adelic, σ, h⟩ := exists_total 𝓖 𝓗 rank 𝓜 two (u := 1)
    ⟨fun m _ => ⟨0, fun ε e => by simpa using small m (hyperfilter ℕ).toFilter ε e⟩, fun m _ _ => by simpa using! small m (hyperfilter ℕ).toFilter,
      fun m _ _ _ => by simpa using! small m (hyperfilter ℕ).toFilter⟩ fun _ m _ => small m _
  obtain ⟨steady, lives⟩ := livesOn_of_trivial J fun _ h m => by simpa using! 𝓣.isUnits_sq.agrees_one h m
  obtain ⟨P, _, x, r⟩ := exists_places J steady rank lives fun i => ⟨0, by simp +contextual⟩
  obtain ⟨act, m⟩ := h.places r fun _ m _ _ => m
  exact ⟨_, 𝓜, 𝓣, _, _, J, σ, P, _, x, act, le, adelic, h.toActs, r, m⟩

end FormsAsCovers.Cover.Model
