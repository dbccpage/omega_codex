import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.BoxedBlocks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.GrowingFamily

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃.Script
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit FormsAsCovers.Summit.Diagonal FormsAsCovers.Summit.Diagonal.Pairing FormsAsCovers.Summit.Far.Line Filter Topology
open GaussianFoundations.TestsBoundedBy (even)
open Words (length Lat)
open GenericFibreTheory.Rational (Spaces)

variable {P P' P₀ K Ψ α ι I N σ : Type} [Divisors P] [Divisors P'] [Nonempty P] {d d' n : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} [OpField K] [OpField Ψ]
  [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype σ] {list : Option α → Terms X X'} {H : (Summit.convex P).Convex} {g : Deg H} {U : P' → ℝ}
  {t : ℝ} {S : Pairing X'} {f : Lined ι X X'} {Λ₀ Λ : Degrees K Ψ} {δ : f.link.Lowering S Λ₀} {l : Filter I}

theorem _root_.FormsAsCovers.Summit.Far.Subquotient₃.deep_move {W : I → Lat Λ} (h : Lat.IsDeep l W {A | Λ.IsTame A}) (J) : Lat.IsDeep l (W · |>.move J) {A | Λ.IsTame A} :=
  h.move J fun A tame => ⟨tame, A.map (moveHom J), fun e p => (tame e p).imp fun c h R N _ _ _ G φ Z =>
    (congrArg (G · ⊥) iSup_image).trans_le ((h G (φ.comp (moveHom J)) Z).trans (mul_le_mul' le_rfl (G.mono_left (times_le.2 fun _ m _ => mem_times (φ := φ) (Λ.copy _ m))))),
    fun x m => ⟨x, m, rfl⟩⟩

theorem norm_moved (J : Site ↪ Site) (x : Ψ) : ‖move J x‖ = ‖x‖ := by obtain ⟨γ, e⟩ := exists_move_eq J x; rw [e, GaussianFoundations.Laurent.rank_smul]

variable (s : Script list δ n (t • g) U) {fl : Flow X Λ t} {κ : X.k →ₒ K} {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : I → S.Scene c} [∀ i, Algebra ℚ (𝓢 i).R]
  [∀ i, RamanujanBound.BigLength (𝓢 i).R] {V : Boxes.Surface K Ψ P₀} {D₀ : V.Offset} {z : P₀ → ℝ} {C : Boxes.Cross V z} {π : Boxes.Link V X'} {Γ : ∀ i, Boxes.Total (𝓢 i).N X' (valuesOf (𝓢 i))}
  {B : ∀ i, Boxes.BoxBlockData (Block α) D₀ (Γ i) π C} (acts : ∀ i x, (Γ i).w.comp π.j (fl.back x) = Module.toModuleEnd (𝓢 i).R (S := S.Φ) (𝓢 i).N (δ.j x))
  (passes : ∀ i, s.Passes (B i).blocks) (same : ∀ i, (𝓢 i).G = length (valuesOf (𝓢 i))) (deep : Lat.IsDeep l (B · |>.blocks.lat) {A | C.degrees.IsTame A})
  {H' : (Summit.convex P').Convex} {fits : f.lines.Fits H H'} {D : Lift.Support (X'.self.all.rich H')} {ξ : Lift.Frac (X'.self.all.rich H') → Submonoid.center Ψ}
  {k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {k' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ C.degrees.sec d}
  (ρ : Ray n (centred n g) (fits.mid D.h) (s.frame k fl k')) (real : s.IsTrue κ) (T : ℕ+) (far : d' + 1 ≤ n ∧ (Lift.numbers d').b ≤ n) (mem : ∀ q, ∃ c, (ξ q).1 ∈ C.degrees.sec c)
  {ε : NNReal}
include same deep

theorem eventually_localises (R : Words.Rule _ N) {M} (bounded : ∀ᶠ i in l, (B i).Bounded M) (narrow : ∀ j, ∀ θ > (0 : ℝ), ∀ᶠ i in l, π.pull C.A ≤ θ • ((B i).a j - (B i).κ)) (pos : 0 < ε)
    (kernel : ∀ᶠ i in l, length _ (.pi .univ (B i).top ⊓ (B i).blocks.lat.lo) (.pi .univ (B i).bot) ≤ ε) :
    ∀ᶠ i in l, Localises (𝒱 := valuesOf (𝓢 i)) (wordOf (s.case κ (acts i) (passes i) (s.letters ρ real T far mem) R)) (s.plain (𝓢 i) <| (B i).top ·) (s.plain (𝓢 i) <| (B i).bot ·) (ε + ε) := by
  have tame := (s.frame k fl k').isRing.tame
  have small := (tendsto_finsetSum .univ fun j _ => Boxes.BoxBlockData.tendsto_word bounded j (narrow j) (ψ := fun i => s.regroup ((Γ i).w.comp π.j))
    (fun _ _ x m => ⟨moveHom _ x, C.degrees.copy _ m, rfl⟩) tame).add ((deep_move deep (s.b.g⁻¹ : Site ≃ Site).toEmbedding).pure _ tame)
  filter_upwards [kernel, small.eventually_le_const (u := (ε : ENNReal)) (by simpa)] with i a b
  have eq Y : s.plain (𝓢 i) Y = word (length (valuesOf (𝓢 i))) (s.regroup ((Γ i).w.comp π.j)) (s.frame k fl k').ring Y := s.plain_eq (acts i) (same i) Y
  simp only [eq]
  refine localises (ψ := (s.case κ (acts i) (passes i) (s.letters ρ real T far mem) R).P.φ) (Z := (B i).blocks.lat.lo) (fun _ => rfl) (by rw [← (B i).hi_lat]; rfl) rfl ?_
  rw [← (B i).hi_lat, ← add_assoc]; exact add_le_add b a

set_option maxHeartbeats 800000 in
theorem eventually_excess {L C₁ C₂ γ m} (excess : HasExcess d' L C₁) (rounds : HasRounds ι d d' (L + 1) n C₂) (C0 : 0 ≤ C₂) (share : 0 < s.b.n * ‖s.b.e‖) (le : L ≤ n) (long : IsLong n fits D.h T γ)
    (row : (ρ.row (d' + 1 : ℕ)).1 = d' + 1 + n) (finite : D.charts.Finite) (small : ∀ c ∈ D.charts, Transport.Dom (X'.self.all.rich H') ((n : ℝ)⁻¹ • D.h) c.u.g)
    {τ : σ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ} (test : ∀ i V, D.IsTest (τ i V)) {w : σ → N → ℤ} {part}
    (bits : ∀ i a, Lift.Worlds.weight w part i a = 0 ∨ Lift.Worlds.weight w part i a = 1) (contracts : ∀ i, Contracts (𝓢 i)) (fine : C₂ * (γ / (T : ℕ) * m) < ε) :
    ∀ᶠ i in l, letI p a : Lift.Worlds.Part _ := ⟨D, τ a, test a⟩; letI Z := s.case κ (acts i) (passes i) (s.letters ρ real T far mem) (Lift.Worlds.ruleOf p w)
      letI φ := Z.P.φ.comp (moveHom Z.F.J); letI G j := s.plain (𝓢 i) ((B i).top j); letI G' j := s.plain (𝓢 i) ((B i).bot j)
      Z.len ≤ m → Ray.Acts f.toProduct (s.frame k fl k') φ (wordOf Z) D.charts ξ → (∀ ⦃e Q⦄, ρ.Rounds T Z.len e φ (wordOf Z) D.charts ξ (L + 1) Q → D.Has Q) →
      Localises (𝒱 := valuesOf (𝓢 i)) (wordOf Z) G G' ε → (𝓢 i).G (G .main) ⊥ ≠ ⊤ →
      ∀ ⦃M : Sheet (𝓢 i).T.A X H (valuesOf (𝓢 i))⦄ ⦃𝓐 e⦄ ⦃θ : X.self.Cˣ⦄ (blur : IsBlur f.link (𝓢 i) M ((moveHom even).comp fl.φ.toRingHom) s.b.J 𝓐)
        (undo : ∀ x ∈ 𝓐, SemiconjBy (cst S f.link θ) (moveHom s.b.J x) x),
      Spells (s.onRows (𝓢 i) 0 none) (s.onRows (𝓢 i) 1 <| some ·) ρ ((s.regroup ((Γ i).w.comp π.j)).comp (moveHom (evenMap even))) L e (blur.corner undo s.b.off s.b.n) G G'
        (fun j => coords (𝓢 i) s.b (0, ρ.row j)) → (∀ q, q.1 ∈ D.charts → ∃ Y, s.Divides fl (B i).blocks fits D.h M ξ ((B i).top .main) Y q) →
      ∀ {A : Type} [AddCommGroup A] [Module (𝓢 i).R A] {M' : Sheet A X H (valuesOf (𝓢 i))} {𝒲 : FormsAsCovers.Bound.Flat.Values} (J : Spaces (𝓢 i).R ⥤ Spaces 𝒲.R) [J.Additive]
        ⦃Q : (X'.self.all.axes H').Mod 𝒲.R⦄ ⦃η⦄, (∀ ⦃x y⦄ (a : x ⟶ y), M.rank a = M'.rank a) → (∀ {U V} (a : U ⟶ V), RamanujanBound.rank (J.map a) = RamanujanBound.rank a) →
      Rounded D (L + 1) η ((M'.mod.free fits T).map J) Q → s.b.n * ‖s.b.e‖ * η ≤ e.1 → ∀ a,
        |Z.excess part none ((Orders.Formula.map ⊤ (polyOf list false)).comap (polyOf list true)) a - s.b.n * ‖s.b.e‖ * ∑ j, Lift.Worlds.weight w part j a * (p j).expectedLength Q| ≤
          Fintype.card σ * (C₁ * (e + 2 * ε : NNReal)) := by
  obtain ⟨ν, pos, room⟩ := ((Continuous.tendsto' (f := fun ν => C₂ * (γ / (T : ℕ) * m + ν)) (by fun_prop) 0 _ (by rw [add_zero])).eventually_le_const fine).exists_gt
  have moved {x} (m : x ∈ (s.frame k fl k').ring) := (s.letters ρ real T far mem).move_mem m
  filter_upwards [(show ρ.list.Finite from finite_frameList ..).eventually_all.2 fun x m => eventually_generic (s.frame k fl k').isRing.tame (deep_move deep (s.b.g⁻¹ : Site ≃ Site).toEmbedding)
    (s.frame k fl k').isRing.tame (moved (ρ.list_subset (fits.ample (Y := X.self) long.ample) m)) pos] with i generic short ratios has near fin M 𝓐 e θ blur undo spells divides A _ _ M' 𝒲 J _ Q η ranks keeps second tiny a
  let R := Lift.Worlds.ruleOf (fun a => (⟨D, τ a, test a⟩ : Lift.Worlds.Part _)) w
  have word := s.isWord (acts i) (passes i) ρ real T far mem R
  obtain ⟨codes⟩ := s.codes (acts i) (passes i) blur undo (same i) ρ real T far mem R (contracts i) le row fin spells divides near
  obtain ⟨F, first⟩ := rounds ρ long (m := (s.case κ (acts i) (passes i) (s.letters ρ real T far mem) R).len) (η := ν) word ENNReal.toReal_nonneg
    (fun x m => by have := generic x m; rwa [Line.IsGeneric, norm_moved] at this) ratios small
  obtain ⟨Z, u, v, iso, close⟩ := first.span word
  have := long.mem.1
  refine excess (s.case κ (acts i) (passes i) (s.letters ρ real T far mem) R) (ρ := ρ) test (T := T) (o := none) (y := polyOf list) (κ := s.b.n * ‖s.b.e‖₊) word J (s.countable.image _) rfl
    (Subtype.ext (map_one fl.back)) bits rfl le finite ratios codes share (tiny.trans (NNReal.coe_le_coe.2 le_self_add))
    (fun _ _ x => (blur.rank_corner undo s.b.off s.b.n x).trans (congrArg _ (ranks x))) keeps
    ⟨has first, Z, u, v, iso, fun j m => (close j m).trans (le_trans (by gcongr) (room.trans (NNReal.coe_le_coe.2 (le_add_left (le_mul_of_one_le_left' one_le_two)))))⟩ second a

end FormsAsCovers.Summit.Far.Subquotient₃.Script
