import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ProjectionFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.TotalSpaceBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.CellWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ThinRows

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit Model.Over Filter Topology
open Grand.Variety (late Consts HasPoints)
open FormsAsCovers.Graph (Meets)

section
variable {P P' K F F' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} [OpField K] [Algebra ℚ K] [OpField F] [Consts K F] [HasPoints K F]
  [OpField F'] [Consts K F'] [HasPoints K F'] {pull : (P → ℝ) → P' → ℝ} {g : X.Hom X' pull} {c : Change X.k X.F K F} {c' : Change X'.k X'.F K F'} (e : g.Extends c c')

local notation "𝐘" => Model.Over.mk (X := X) K F c
local notation "𝐙" => Model.Over.mk (X := X') K F' c'

def widen : (𝐘).flat.Fn →ₒ (𝐙).flat.Fn := UltraPower.map late <| UltraPower.map late <| UltraPower.map late <| UltraPower.map late <| UltraPower.map late e.hom

theorem widen_mem {A s} (m : s ∈ (𝐘).wideSec A) : widen e s ∈ (𝐙).wideSec (pull A) := by
  obtain rfl | ⟨D, cv, le, a, rfl, t⟩ := m
  · exact .inl (map_zero _)
  have k := g.isPull.convex cv; have first := g.isPull.convex X.isConvex_first
  let φ : (𝐘).Fn →ₒ (𝐙).Fn := UltraPower.map late (UltraPower.map late e.hom)
  have mem {D s V} (m : s ∈ (𝐘).all.sec D) (v : V ∈ (𝐙).nearby (g.isPull.linear D)) : φ ((𝐘).fn s) ∈ V := Set.mem_of_eq_of_mem (UltraPower.map_mk ..) <|
    mem_pure.1 (nearby_sec (Y := 𝐙) (s := fun _ : Unit => e.ring s) (l := pure ()) (.of_forall fun _ => e.mem_sec m) v)
  refine .inr ⟨_, k, g.isPull.monotone le, (φ <| a ·), by simp only [widen, mk₃_apply, mk₂_apply, UltraPower.map_mk, φ], nearby_of_fractions k fun U u V v ε p => ?_⟩
  obtain ⟨δ, u, v, z, l⟩ := ((eventually_mem_nearby convex_zero first u).and ((eventually_mem_nearby k first v).and (Ioc_mem_nhdsGT (half_pos p)))).exists
  filter_upwards [t ((hasBasis_nearby D).mem_of_mem z)] with q ⟨τ, x, β, y, unit, small⟩
  obtain ⟨r, eq⟩ : ∃ r, (𝐘).fn τ * r * (𝐘).fn τ = (𝐘).fn τ := let ⟨r, e, _⟩ := Mx.regular (.of fun _ _ : Unit => (𝐘).fn τ)
    ⟨r () (), by simpa [Matrix.mul_apply] using congrFun₂ e () ()⟩
  have one := Diagonal.Seeds.Ann.norm (q := (𝐘).fn τ * r - 1) (g := (𝐘).fn τ) ⟨by rw [sub_mul, eq, one_mul, sub_self], -1, r, by noncomm_ring⟩
  refine ⟨_, mem x (by rwa [map_smul, ← zero_add (_ • _)]), _, mem y (by rwa [map_add, map_smul]), φ r, ?_, .inl ?_⟩
  · rw [← map_mul, ← map_one φ, ← map_sub, φ.rank_map]; linarith
  grw [← map_mul, ← map_sub, φ.rank_map, show a q - (𝐘).fn β * r = (a q * (𝐘).fn τ - (𝐘).fn β) * r - a q * ((𝐘).fn τ * r - 1) by noncomm_ring, norm_sub_le,
    rank_mul_le_left _ r, rank_mul_le_right (a q) (_ - 1)]; linarith

end

variable {P P' : Type} [Meets 1 P] {d : ℕ} {X : Model P 2} {Y : X.Over} {C : Cone P}

def link [Divisors P'] {X' : Model P' d} {pull} (g : X.Hom X' pull) {c} (e : g.change = c) : Boxes.Link (surface (⟨X'.k, X'.F, c⟩ : X.Over) C) X' where
  pull := g.isPull.linear
  sup D E := funext fun p => show pull _ p = max (pull D p) (pull E p) by obtain ⟨_, h⟩ | h := g.isPull.apply p <;> simp [h]
  convex m := g.isPull.convex (C.convex m)
  j := low X'.self
  sec {D s} _ m := by
    subst e
    obtain ⟨a, rfl⟩ := UltraPower.mk_surjective tripleUltrafilter s
    have id {F} [OpField F] : UltraPower.map late (.id F) = .id _ := DFunLike.ext _ _ ((UltraPower.mk_surjective late).forall.2 fun _ => UltraPower.map_mk ..)
    have := widen_mem (g := g) (c := g.change) (c' := X'.self.change) ⟨.id _, fun _ => rfl, fun _ => rfl⟩ (mem_sec.1 m)
    simp only [widen, id] at this
    rw [low_mk (⟨X'.k, X'.F, g.change⟩ : X.Over) a] at this
    exact (low_mk X'.self a).symm ▸ this

def linkLine [Divisors P'] {X' : Model P' d} (π : Boxes.Link (surface Y C) X') : Boxes.Link (surface Y C) X'.line :=
  letI : Consts X'.k X'.line.F := X'.line.consts
  haveI : HasPoints X'.k X'.line.F := X'.line.points
  letI e : X'.toLine.Extends (.id X'.k X'.F) (K := X'.k) (.id X'.k X'.line.F) := ⟨X'.toLine.change.hom, X'.toLine.change.const, fun _ => rfl⟩
  { pull := .funLeft ℝ ℝ Prod.fst ∘ₗ π.pull
    sup D E := congrArg (· ∘ Prod.fst) (π.sup D E)
    convex m := Summit.Line.isConvex_fst (π.convex m)
    j := (widen e).toRingHom.comp π.j
    sec c m := widen_mem e (π.sec c m) }

theorem Projects.exists_fits [Divisors P'] {X' : Model P' d} {pull g} (k : Projects (P₀ := P) X' pull) (big : X'.IsBig g) :
    ∃ (D₀ : (surface Y C).Offset) (u : ℝ), D₀.Fits (X'.vol <| g + pull ·) u := by
  obtain ⟨u, p, lin, h⟩ := k.exists_rank big
  refine ⟨⟨u⁻¹ • lin, ⟨_, (div_pos (mul_pos two_pos big.3) p).le⟩, fun m => mul_nonneg (inv_pos.2 p).le (h (C.convex m)).1⟩, u, p, fun D m => ?_⟩
  obtain ⟨l, e⟩ := h (C.convex m)
  exact ⟨show u * dot D D / 2 ≤ X'.vol _ by linarith [big.3], e.trans_le (le_of_eq (show _ = u * (dot D D + 2 * (u⁻¹ * lin D) + 2 * X'.vol g / u) / 2 by field))⟩

abbrev Pencils.reference (π : Pencils Y) (vol : X.vol = Tests.volume) {f} (Z : Boxes.Cross (surface Y C) f) (poles : ∃ t : ℕ, π.deg 1 1 ≤ t • Z.A)
    (fibre : Z.z ∈ C.toAddSubmonoid) (fast : π.v = f - Z.z) : Boxes.Reference (surface Y C) 2 0 where
  grid := π.grid
  free := π.free
  eq := by
    have := @length_eq P _ 2 X Y
    change Words.length (values Y) = Rk
    generalize Words.length (values Y) = a, (Rk : Gauge (Coeff Y)) = b at this
    cases a; cases b; congr; funext M _ _ Z W; exact this Z W
  rows := (bundle Y C vol).toRows
  cross := Z
  wide := by
    have a := (C.convex Z.mem).isDivisor
    simpa [Boxes.Cross.width, dot_eq] using (Graph.Made.pow (C.convex Z.fast.1) 1).nonneg (D := Z.U) (by simpa using (C.convex Z.band.1).isDivisor.sub a) Z.U_nonneg
  𝓜 := models Y
  models := π.hasModels
  sec c m := areModels.mem (C.convex c) ((rows_eq (C.convex c)).le m)
  row t s := let ⟨n, l⟩ := poles; ⟨(t + s) * n, row_le_rows (π.convex t s) <|
    (le_add_of_nonneg_right (add_nonneg (nsmul_nonneg (sub_nonneg.2 l) (t + s)) (π.nonneg s t))).trans_eq (by unfold Pencils.deg; module)⟩
  fibre
  mem := sec_mono fast.le π.fast.mem
  inv := ⟨_, sec_mono (by simpa [fast] using Z.fast.2.2.1) π.fast.inv_mem, π.ξ.mul_inv⟩

variable (Y C) in
abbrev scaledRows (vol : X.vol = Tests.volume) {r : ℝ} (pos : 0 < r) : Boxes.Rows (surface Y C) 2 0 (Boxes.space (scaled (values Y) r) (N := SectionAmbientModule Y) (space Y).φ) :=
  letI B := bundle Y C vol
  have e (x : ℝ) : .ofReal (r * x / 2) = .ofReal r * ENNReal.ofReal (1 * x / 2) := by rw [← ENNReal.ofReal_mul pos.le, one_mul, mul_div]
  ⟨rows Y, r, pos, B.mono, B.keeps, fun m => (e _).trans_le ((mul_le_mul_right (B.large m) _).trans (length_scaled ..).ge),
    fun m => (length_scaled ..).trans_le ((mul_le_mul_right (B.small m) _).trans (e _).ge), B.skoda, B.axes⟩

theorem lat_eq (vol : X.vol = Tests.volume) {r f} (pos : 0 < r) {Z : Boxes.Cross (surface Y C) f} (T : Z.Thin 0 (scaledRows Y C vol pos).bundle) (a) :
    (T.lat a a).hi = Z.hi (bundle Y C vol) 0 ∧ (T.lat a a).lo = Z.lo (bundle Y C vol) a a 0 := ⟨T.hi_lat, rfl⟩

open NumberField in
theorem eventually_link {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)}
    {S : Total.Surface L n} [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {T : Total 𝓖 𝓗 S} {full : T.IsFull} (A₀ : (chained T full).counted.Atlas) (C) :
    letI 𝒮 := surface (inside (chained T full).hom A₀) C
    ∀ᶠ A in T.counted.aligned, ∃ π : Boxes.Link 𝒮 A.model, π.pull = (chained T full).pull ∧ π.j = low A.model.self ∧
      ∀ g, A.model.IsBig g → ∃ (D₀ : 𝒮.Offset) (u : ℝ), D₀.Fits (A.model.vol <| g + π.pull ·) u :=
  ((chained T full).eventually_hom A₀).mono fun A ⟨g, e⟩ => ⟨link g e, rfl, rfl, fun _ => (projects (chained T full) full.covers A A₀).exists_fits⟩

end FormsAsCovers.Summit.Far.Wild.Base
