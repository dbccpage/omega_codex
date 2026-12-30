import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs

noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close NumberField
open Grand.Limit (Divisors units IsConvex)

variable {P Q : Type} [Divisors P] [Divisors Q] {π : Q → P} (convex : ∀ ⦃u : P → ℝ⦄, IsConvex u → IsConvex (u ∘ π)) (unit : ∀ u ∈ units P, u ∘ π ∈ units Q)

def _root_.FormsAsCovers.Period.Base.pull {F ι : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {B : Boxes F Y ι} {𝒯} (D : Period.Base B (total P) 𝒯) :
    Period.Base B (total Q) 𝒯 :=
  have div {u} (h : u ∈ (total P).Div) : u ∘ π ∈ (total Q).Div := let ⟨_, a, b⟩ := Tests.mem_span_cone.1 h; Tests.mem_span_cone.2 ⟨_, convex a, convex b⟩
  have flat {A u} : (total P).FlatOn A u → (total Q).FlatOn (π ⁻¹' A) (u ∘ π) := fun ⟨⟨_, a, x⟩, _, b, y⟩ => ⟨⟨_, convex a, fun _ m => x m⟩, _, convex b, fun _ m => y m⟩
  { D with
    fast := D.fast ∘ π
    fibre J := D.fibre J ∘ π
    fibre_nonneg J _ := D.fibre_nonneg J _
    fibre_class J n := ⟨convex (D.fibre_class J n).1, convex (D.fibre_class J n).2⟩
    z 𝔭 := D.z 𝔭 ∘ π
    z' 𝔭 := D.z' 𝔭 ∘ π
    legs_div 𝔭 := (D.legs_div 𝔭).imp div div
    legs_nonneg 𝔭 := (D.legs_nonneg 𝔭).imp (fun l _ => l _) fun l _ => l _
    fibre_le J := (D.fibre_le J).imp fun _ => .imp_right fun l _ => l _
    flat_fibre 𝔭 J := flat (D.flat_fibre 𝔭 J)
    order := D.order ∘ π
    order_nonneg m l _ := D.order_nonneg m l _
    theta θ := D.theta θ ∘ π
    theta_div m l := have h := D.theta_div m l; ⟨div h.1, fun _ => h.2.1 _, fun 𝔭 _ => h.2.2 𝔭 _⟩
    order_meet 𝔭 _ m l := (D.order_meet 𝔭 m l).imp fun _ => .imp_right fun l _ => l _
    flat 𝔭 _ m := flat (D.flat 𝔭 m)
    band ψ := D.band ψ ∘ π
    band_mem_div m := div (D.band_mem_div m)
    bandFunctionNonneg m _ := D.bandFunctionNonneg m _
    band_le a b l 𝔭 _ := D.band_le a b l 𝔭 _
    leBandFunction J _ m := (D.leBandFunction J m).mono fun _ h _ a l => (h a l).imp fun _ => .imp_right fun l _ => l _
    divides a b d x y l k := (D.divides a b d x y l k).imp fun _ => .imp_right fun l _ => l _ }

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {c : P → Chain n}

include unit in
theorem IsSized.pull {a b u} (h : IsSized c a b u) : IsSized (c ∘ π) a b (u ∘ π) := ⟨unit _ h.1, let ⟨_, m, l⟩ := h.2; ⟨_, unit _ m, fun _ => l _⟩⟩

@[simps order weight] def Graphs.pull {Y : GaussianFoundations.Flow} {Fr : _ → Y} (G : Graphs Fr c) : Graphs Fr (c ∘ π) where
  order := G.order ∘ π
  nonneg _ := G.nonneg _
  plain _ := G.plain _
  dense w ε e := let ⟨θ, a, b, M, p, h⟩ := G.dense w ε e; ⟨θ, a, b, M, p, fun j => let ⟨_, s, e⟩ := h j; ⟨_, s.pull unit, fun _ => e _⟩⟩
  fibres 𝔭 := (G.fibres 𝔭).map ((LinearMap.funLeft ℚ ℝ π).prodMap .id)
  areFibres 𝔭 := by
    have h := G.areFibres 𝔭
    refine ⟨((Set.countable_coe_iff.1 h.1).image _).to_subtype, ⟨_, h.mem, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨J, m, rfl⟩; exact unit _ (h.unit m)
    · rintro _ ⟨J, m, rfl⟩; exact (h.below m).imp fun _ => .imp_right fun l _ => l _
    · rintro _ _ ⟨J, m, rfl⟩ ⟨J', m', rfl⟩; exact (h.inf m m').imp fun _ => .imp_right (⟨_, ·, rfl⟩)
  weight := G.weight
  weight_near := G.weight_near
  squeeze 𝔭 _ _ a e δ p := let ⟨J, m, J', m', near, φ, k, x, y, l⟩ := G.squeeze 𝔭 a e δ p; ⟨_, ⟨J, m, rfl⟩, _, ⟨J', m', rfl⟩, near, φ, k, x, y, fun _ => l _⟩

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Integers.Realisation N L'}
  {Γ : LanglandsGroupTheory.Labels N (Fld n)}

abbrev Bands.pull {S Fr} (X : Cover.Bands R Γ S Fr c) : Cover.Bands R Γ S Fr (c ∘ π) where
  toGraphs := X.toGraphs.pull unit
  legs := X.legs
  profiles := X.profiles
  countable := X.countable
  good := X.good
  supply := X.supply
  enough := X.enough
  base := X.base.pull convex
  orders := have h := X.orders
    ⟨congrArg (· ∘ π) h.1, fun _ => h.2 _, ⟨funext₂ fun 𝔭 p => congrFun₂ h.3.1 𝔭 (π p), funext₂ fun 𝔭 p => congrFun₂ h.3.2 𝔭 (π p)⟩,
      fun _ m => let ⟨l, _, _, a, b, e⟩ := h.4 m; ⟨l, _, _, convex a, convex b, fun _ => e _⟩, h.5, h.6, h.7⟩
  obeys := have h := X.obeys
    ⟨fun _ => h.1 _, fun J => (h.2 J).imp fun _ => .imp_right fun l _ => l _, fun J φ ψ d => (h.3 J φ ψ d).imp fun _ => .imp_right fun l _ => l _,
      fun J φ ψ d => (h.4 J φ ψ d).imp fun _ => .imp_right fun l _ => l _⟩
  slack := X.slack
  thin := let ⟨Θ, m, p, ⟨_, u, e⟩, l⟩ := X.thin; ⟨Θ, m, p, ⟨_, unit _ u, fun _ => e _⟩, l⟩
  above m co ε e := let ⟨_, u, a, near, l⟩ := X.above m co ε e; ⟨_, unit _ u, a, near, fun _ => l _⟩
  thetas := have pull {E b} (h : IsThetaClass c E b) : IsThetaClass (c ∘ π) (E ∘ π) b := ⟨fun _ => h.1 _, h.2.1, h.2.2.imp fun _ => .imp_right (unit _)⟩
    ⟨fun a ε e => let ⟨_, _, _, _, x, y, near, small, θ, m, l⟩ := X.thetas.1 a ε e; ⟨_, _, _, _, pull x, pull y, near, small, θ, m, fun _ => l _⟩,
      fun m => let ⟨_, _, x, θ, m, l⟩ := X.thetas.2 m; ⟨_, _, pull x, θ, m, fun _ => l _⟩⟩
  flat J := unit _ (X.flat J)

end FormsAsCovers.Summit.Cover
