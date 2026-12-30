import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BigPolytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set Far.Halves Counted NumberField
open Grand.Limit (IsConvex majorant)
open scoped Grand.Volume

namespace Far.Halves

variable {P P' Q ι : Type} {d d' n : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets d' P'] [Limit.Divisors Q] {W : Counted P} {W' : Counted P'} {L : Lin} [World L] [Arith L]
  [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι]

theorem Core.shares {A : W.Atlas} {B : W'.Atlas} {Y : B.Places Q} {F : Diagonal.True.Fibred 𝓖 A.model Unit} {F' : Diagonal.True.Fibred 𝓖 Y.model ι} {i π K}
    {c : Core F F' i π K} {f : W.Hom W'.toSource} (e : c.change = f.change) (val : ∀ p ψ, Y.val p (f.exp ψ) = W.val (π p) ψ) {m k} {ψ : (A.piece m).V}
    (mem : f.exp ψ ∈ (B.piece k).V) : c.Shares m ψ :=
  ⟨k, ⟨_, mem⟩, e ▸ (congrArg _ ((A.piece m).x ψ)).trans ((f.change_x _).trans ((B.piece k).x ⟨_, mem⟩).symm), (val · ψ)⟩

variable (Q) in
theorem eventually_rest {E : Type} [AddCommGroup E] {o} {g : E →+ W.E} (z : ∀ φ, g φ o = 0) {val : Q → Val W.E} {w u : Q → ℝ} (c : IsConvex u)
    (h : ∀ ε > 0, ∃ Δ, IsPolytope Δ ∧ ∀ p, |u p - Δ ((val p).comp g)| ≤ ε * w p) : ∀ᶠ B in W.models, ∀ Y : B.Places Q, Y.val = val → Y.weak = w → u ∈ (rest Y o).cone := by
  choose Δ poly near using fun k : ℕ => h _ (Nat.one_div_pos_of_nat (n := k))
  choose s ne e using poly
  filter_upwards [eventually_countable_forall.2 fun k => (s k).eventually_all.2 fun φ _ => W.eventually_mem (g φ)]
  rintro B mem Y rfl rfl
  refine Kind.limit_mem c fun ε p => let ⟨k, l⟩ := exists_nat_one_div_lt p; ⟨_, Finset.sup'_mem ((rest Y o).cone : Set (Q → ℝ)) (fun _ a _ b => Kind.sup_mem a b) _ (ne k) _
    fun φ m => val_mem_rest Y (mem k φ m).exists.choose_spec (z φ), fun p => ?_⟩
  have := near k p
  rw [e, abs_sub_comm] at this
  rw [Finset.sup'_apply]; exact this.trans (mul_le_mul_of_nonneg_right l.le (Y.model.weak_pos p).le)

def someSplit {H : W.Fibres 𝓖 ι} {C A} : Split H C A := Classical.ofNonempty

variable (W) in
def same : W.Hom W.toSource where
  emb := .id _
  exp := .id _
  injective _ _ := id
  const _ := by simp
  small := tendsto_id.congr fun _ => funext fun _ => (Finset.image_id.symm.trans (Finset.image_congr fun _ _ => Op.graph_inj.1 (by simp)))
  mono h := by convert! h; exact funext fun _ => Op.graph_inj.1 (by simp)

theorem same_hom : (same W).change.hom = .id _ := Laurent.Generates.ext W.scalars.generates fun
  | .inl a => ((same W).change_emb a).trans (congrArg (Variety.emb _ W.F) (Op.graph_inj.1 (by simp [same])))
  | .inr ψ => (same W).change_x ψ

theorem eventually_core (H : W.Fibres 𝓖 Unit) (base : ∀ ψ, H.hom.exp ψ (H.index ()) = 0) (C) : ∀ᶠ B in W.models, ∀ᶠ A in W.models,
    ∀ (good : IsGood P H C A) (S C') (good' : IsGood P H C' B) (S'),
      ∃ c : Core (good.fibred A.places S) (good'.fibred B.places S') () id (rest B.places (H.index ())), c.change = (same W).change :=
  (Beside.eventually_core P (H := H) (H' := H) (i := ()) (f := same W) ⟨SitedFieldEmbedding.ext fun _ _ _ => rfl, fun _ => id, .id _, fun _ => rfl, by simp [same], base⟩ C).mono fun B h =>
    (h B).mono fun _ h good S C' good' S' => h good S C' good' S' B.places id ⟨⟨(.inl ⟨·, fun _ => rfl⟩), id⟩, (same W).change, fun _ => .id _,
      fun k => by rw [same_hom]; exact ⟨fun _ => rfl, (B.base (le_refl k)).congr fun _ => (image_id _).symm⟩, fun _ _ => rfl, 1, one_pos, fun _ => (one_mul _).ge⟩ rfl
        (fun _ _ => rfl) ⟨1, one_pos, (⟨·, rfl, (one_mul _).ge⟩)⟩ ⟨_, Limit.Divisors.majorant_mem, 0, zero_mem _, (add_zero _).ge⟩

end Far.Halves

namespace Total

open Twin (π)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

theorem exp_fibre (full : T.IsFull) (ψ) : full.hom.exp ψ (some true) = 0 := by simp [Core.IsFull.hom, Powers.expMap]

namespace HasSquare

variable (h : T.HasSquare)


def beside (i : Fin 2) : Beside (W := T.counted) (W' := h.counted) h.full.fibres h.fibres i (h.hom i) :=
  have left (ψ b) : Square.expo 𝓖 𝓗 S (u := 1) i ψ (.at' i b) = ψ b := by
    simp only [Square.expo, Powers.expMap, AddMonoidHom.mk'_apply, Finset.sum_apply]
    exact (Fintype.sum_eq_single b fun _ k => Pi.single_eq_of_ne' (mt (congrArg Sigma.fst) k) _).trans (Pi.single_eq_same ..)
  ⟨rfl, fun X m => ⟨X, m, h.full.same_wide _ _ m⟩, .mk' (fun ψ b => ψ (.at' i b)) fun _ _ => rfl, (funext <| left ·),
    fun ψ => sub_eq_zero.2 (left (fun b => ψ (.at' i b)) (some true)).symm, fun ψ => (left ..).trans (exp_fibre h.full ψ)⟩

variable {h} {A₀ : T.counted.Atlas} {B : h.counted.Atlas} (k : h.Above A₀ B)

abbrev Above.pairs : B.Places (Twin T.under) := { k.model with val := val T, unit := unit }

example : k.pairs.model = k.model := rfl

theorem Above.mem_rest {i j : Fin 2} (ne : j ≠ i) {D} (c : IsConvex D) : D ∘ π j ∈ (rest k.pairs (h.fibres.index i)).cone :=
  Kind.pull_mem (K' := rest k.pairs _) (k.over.hom j) (fun m ψ _ => ((k j m).chart.x ψ).symm ▸ rest_is k.pairs (by
    show Square.expo 𝓖 𝓗 S (u := 1) j ψ.1 (.at' i (some true)) = 0
    simp only [Square.expo, Powers.expMap, AddMonoidHom.mk'_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne' (fun e => ?_) _
    obtain rfl : b = some true := congrArg Sigma.fst e
    exact ne (congrArg Square.Index.copy e)) _) (Kind.mem_all c)

variable (h) in
theorem eventually_core (C) (i : Fin 2) : ∀ᶠ B in h.counted.models, ∀ {A₀} (k : h.Above A₀ B), ∀ᶠ A in T.counted.models,
    ∀ (good : IsGood (W := T.counted) T.P h.full.fibres C A) (R C') (good' : IsGood (Twin T.under) h.fibres C' B) (R'),
      ∃ c : Far.Halves.Core (good.fibred A.places R) (good'.fibred k.pairs R') i (π i) (rest k.pairs (h.fibres.index i)), c.change = (h.hom i).change :=
  ((h.beside i).eventually_core (Twin T.under) C).mono fun _ e A₀ k => (e A₀).mono fun _ e good R C' good' R' => e good R C' good' R' k.pairs (π i) (k.over.hom i) rfl
    (val_expo_eq_val_proj · i) ⟨2, two_pos, fun p => ⟨.diag _ p, rfl, show Twin.weak _ ≤ _ by simp [Twin.weak]⟩⟩
      ⟨_, Limit.Divisors.majorant_mem, _, k.mem_rest (j := 1 - i) (by omega) Limit.Divisors.majorant_mem, fun x => by fin_cases i <;> simp [Twin.majorant_eq, add_comm]⟩

variable (h) in
theorem exists_half (gen : Powers.HasGenerators S.F.consts) (A₀) {p : T.counted.Atlas → Prop} {q : h.counted.Atlas → Prop}
    (a : ∀ᶠ A in T.counted.models, p A) (b : ∀ᶠ B in h.counted.models, q B) : ∃ (B : _) (k : h.Above A₀ B), q B ∧
    ∀ i, ∃ A : T.counted.Atlas, p A ∧ Nonempty (Half A.model k.model.line.line (LinearMap.funLeft ℝ ℝ (π i ·.1.1))) := by
  obtain ⟨C⟩ := h.full.source.nonempty_small (by rintro (_ | _); exacts [S.F.hasGenerators_sq gen, Powers.hasGenerators_shtuka (L := L) (Graph.base n)]) h.full.generated
  obtain ⟨B, k, b, good', core⟩ := ((h.eventually_above A₀).and (aligned_le (b.and ((eventually_isGood (Twin T.under) h.fibres C).and
    (eventually_all.2 (h.eventually_core C)))))).exists
  refine ⟨B, k, b, fun i => ?_⟩
  obtain ⟨A, a, good, core⟩ := (a.and ((eventually_isGood (W := T.counted) T.P h.full.fibres C).and (core i k))).exists
  exact ⟨A, a, ⟨(core good someSplit C good' someSplit).choose.line.line.half⟩⟩

end HasSquare

end Total

end FormsAsCovers.Summit
