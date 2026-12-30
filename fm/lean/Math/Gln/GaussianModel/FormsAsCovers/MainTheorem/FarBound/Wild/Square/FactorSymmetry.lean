import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ThetaHalves

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Filter Set Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Counted Total Robustness Robustness.Bridge
open GaussianFoundations (Lin World)
open Diagonal.True (Fibred)
open scoped Grand.Volume

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

def andLine {π : P' → P} (f : X.Hom X' (· ∘ π)) : X.Hom X'.line (· ∘ fun p => π p.1) where
  isPull := ⟨fun _ => .inl ⟨_, fun _ => rfl⟩, fun c => X'.toLine.isPull.convex (f.isPull.convex c)⟩
  change := f.change.trans X'.toLine.change
  exp n := (X'.toLine.exp n).comp (f.exp n)
  maps n := ⟨fun φ => (congrArg _ ((f.maps n).x φ)).trans ((X'.toLine.maps n).x _),
    ((X'.slow n).tendsto_emb_image_sections.comp (f.maps n).base).congr fun _ => image_image (up X') f.change.hom _⟩
  val n φ := (X'.toLine.val n _).trans (congrArg (· ∘ Prod.fst) (f.val n φ))
  weak := let ⟨⟨a, p, h⟩, b, q, k⟩ := And.intro f.weak X'.toLine.weak
    ⟨a * b, mul_pos p q, fun x => (h x.1).trans ((mul_le_mul_of_nonneg_left (k x) p.le).trans (mul_assoc ..).ge)⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (c : Polytopes.Ready L n)
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total c.𝓖 𝓗 S) (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0))

local notation "𝔠" => fun p => Pair.chain (Prod.fst (Total.place T p))

structure Core.IsOver (full : T.IsFull) (C : full.fibres.base.Small) (A₀ : T.counted.Atlas) {A : T.counted.Atlas} {B : Fibred c.𝓖 A.model Unit} {F : Fibred c.𝓖 X' ι} {i π K}
    (k : Core B F i π K) : Prop where
  hom : ∃ f : A₀.model.Hom X' (· ∘ π), f.change.hom = k.change.hom
  shares (m) (ψ : (A.piece m).V) : ψ.1 ∈ range (exps c T E) → k.Shares m ψ
  base (ψ : C.V) : (fun p => T.counted.val (π p) (full.fibres.hom.exp ψ.1)) ∈ K.cone
  legs : Polytopes.legs 𝔠 ∘ π ∈ K.cone

variable {c T E} in
set_option maxHeartbeats 800000 in
theorem Core.IsOver.line {full C A₀} {A : T.counted.Atlas} {B : Fibred c.𝓖 A.model Unit} {F : Fibred c.𝓖 X' ι} {i π K} {k : Core B F i π K} (h : k.IsOver c T E full C A₀) :
    k.line.IsOver c T E full C A₀ :=
  let ⟨f, e⟩ := h.hom
  ⟨⟨andLine f, DFunLike.ext _ _ fun a => (congrArg (up X') (DFunLike.congr_fun e a)).trans (k.line_hom a).symm⟩, fun m ψ i => (h.shares m ψ i).line,
    fun ψ => Kind.fst_mem (h.base ψ), Kind.fst_mem h.legs⟩

set_option maxHeartbeats 3200000 in
theorem eventually_isOver (h : T.HasSquare) (C) (i : Fin 2) : ∀ᶠ B in h.counted.models, ∀ {A₀} (a : h.Above A₀ B), ∀ᶠ A in T.counted.models,
    ∀ (good : IsGood (W := T.counted) T.P h.full.fibres C A) (R C') (good' : IsGood (Twin T.under) h.fibres C' B) (R'),
      ∃ k : Core (good.fibred A.places R) (good'.fibred a.pairs R') i (Twin.π i) (rest a.pairs (h.fibres.index i)),
        k.change = (h.hom i).change ∧ k.IsOver c T E h.full C A₀ := by
  have := c.M.countable
  have : Countable C.V := have : Module.Finite ℚ C.V := C.chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨_, ⟨s, ne, rfl⟩, -, eq⟩ := exists_legs_polytope h.full
  filter_upwards [h.eventually_core C i, eventually_countable_forall.2 fun v : c.V => h.counted.eventually_mem ((h.hom i).exp (exps c T E v)),
    eventually_countable_forall.2 fun ψ : C.V => h.counted.eventually_mem ((h.hom i).exp (h.full.fibres.hom.exp ψ.1)),
    s.eventually_all.2 fun ψ _ => h.counted.eventually_mem ((h.hom i).exp (h.full.hom.exp ψ))] with B core has small legs A₀ a
  filter_upwards [core a] with A core good R C' good' R'
  obtain ⟨k, e⟩ := core good R C' good' R'
  have base {ψ} (m : ∀ᶠ m in atTop, (h.hom i).exp (h.full.hom.exp ψ) ∈ (B.piece m).V) :
      (fun p => T.counted.val (Twin.π i p) (h.full.hom.exp ψ)) ∈ (rest a.pairs (h.fibres.index i)).cone :=
    mem_of_eq_of_mem (funext fun p => (HasSquare.val_expo_eq_val_proj p i _).symm) (val_mem_rest a.pairs m.exists.choose_spec ((h.beside i).base ψ))
  have log := Real.log_pos one_lt_two
  exact ⟨k, e, ⟨a.over.hom i, congrArg (·.hom) e.symm⟩, fun m ψ ⟨v, mem⟩ => Core.shares e (HasSquare.val_expo_eq_val_proj · i) (k := (has v).exists.choose)
    (mem_of_eq_of_mem (congrArg _ mem.symm) (has v).exists.choose_spec), (base <| small ·), mem_of_eq_of_mem (funext fun p =>
      (eq_inv_mul_iff_mul_eq₀ log.ne').2 ((congrFun eq (Twin.π i p)).symm.trans (Finset.sup'_apply ne (fun ψ p => T.counted.val (Twin.π i p) (h.full.hom.exp ψ)) p).symm))
      (PointedCone.smul_mem _ (inv_pos.2 log).le (Finset.sup'_mem _ (fun _ m _ => Kind.sup_mem m) s ne _ fun ψ m => base (legs ψ m)))⟩

end FormsAsCovers.Summit.Far.Halves
