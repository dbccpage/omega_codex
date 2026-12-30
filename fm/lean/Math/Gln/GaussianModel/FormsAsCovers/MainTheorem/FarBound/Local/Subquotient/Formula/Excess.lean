import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Lifts.PolynomialsAndScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.SimpleFamilies

noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Summit.Far.Line Finset
open Grand.Limit (Divisors)
open Words (Case length Lat)
open Lift.Worlds (onPencil)

section
variable {K Φ Arr B J I E : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {Q : Set Site} (Y : Case K Φ Arr B J I E Q)

abbrev wordOf := Y.P.pair Y.F.isRing.tame

abbrev symbols : J ⊕ I ⊕ E → Module.End Y.P.V.R Y.P.N := Sum.elim Y.w (Y.P.φ <| Y.F.letter ·)

theorem sends_word {x} (m : x ∈ Y.F.ring) : Sends (wordOf Y) (wordOf Y) (Y.P.φ x) := ⟨fun _ => mem_word m, fun _ => mem_word m⟩

theorem onPencil_eq (count : Q.Countable) (g) : Sends (wordOf Y) (wordOf Y) (symbols Y g) ∧ (onPencil Y g).f = onPairs (wordOf Y) (wordOf Y) (symbols Y g) := by
  have apart : Disjoint Y.F.S Q := Set.disjoint_left.2 fun _ a b =>
    (Y.F.isRing.subset a).elim fun _ x => (Y.F.subset b).elim fun _ y => TestsBoundedBy.even_ne_odd _ _ (y.trans x.symm)
  have comm a : Commute (symbols Y g) (Y.P.φ (move Y.F.J (Y.F.arrow a))) :=
    g.rec (Y.comm · _ ((lies_move _ (Nominal.lies _)).mono ((Set.image_subset_range ..).trans Y.F.aside.subset_compl_left))) fun e => (Y.F.comm e a).map _
  refine ⟨g.rec (fun j => ⟨Y.P.between_hi.natural Y.F.isRing count apart (fun y _ => Y.comm j y) (Y.keeps j).1,
    Y.P.between_lo.natural Y.F.isRing count apart (fun y _ => Y.comm j y) (Y.keeps j).2⟩) fun e => sends_word Y (Y.F.letter e).2, ?_⟩
  rw [onPencil, show Y.single.op (.inr (Case.onPart 0 g)) = (wordOf Y).act (symbols Y g) by cases g <;> rfl,
    Lift.Worlds.hom_eq fun a _ => LinearMap.congr_fun (Words.Pair.commute (P := wordOf Y) (comm a))]
  exact (congrFun (spaces_ops (wordOf Y) (symbols Y)) g).symm

end

theorem abs_weights {σ : Type} [Fintype σ] {w : σ → ℤ} {a b : σ → ℝ} {κ e : ℝ} (bits : ∀ i, w i = 0 ∨ w i = 1) (h : ∀ i, |a i - κ * b i| ≤ e) :
    |∑ i, w i * a i - κ * ∑ i, w i * b i| ≤ Fintype.card σ * e := by
  rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul (Fintype.card σ)]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun i _ => le_trans ?_ (h i))
  rcases bits i with h | h <;> simp [h]

def HasExcess (d' L : ℕ) [NeZero d'] (C : ℝ) : Prop := ∀ {P P' ι V K Φ B J I E σ A A' : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι]
    [DecidableEq ι] [Fintype V] [Fintype σ] [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {d n} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Product ι X X'} {H H' Q}
    {k : f.lines.Fits H H'} (Y : Case K Φ (Lift.Sym (X'.self.all.rich H')) B J I E Q) [AddCommGroup A] [Module Y.P.V.R A] [AddCommGroup A'] [Module Y.P.V.R A'] {deg : V → Deg H}
    {F : Y.Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)} {D : Lift.Support (X'.self.all.rich H')} {ρ : Ray n deg (k.mid D.h) F} 
    {t : σ → ∀ V : FormsAsCovers.Bound.Flat.Values, (X'.self.all.axes H').Mod V.R → ℝ} (test : ∀ i V, D.IsTest (t i V))
    {w : σ → B → ℤ} {part o T ξ η R} {e : NNReal} {y : Bool → FreeRing (J ⊕ I ⊕ E)}
    {M : Sheet A X H Y.P.V} {M' : Sheet A' X H Y.P.V} {κ : NNReal} (word : IsWord F (Y.P.φ.comp (moveHom Y.F.J)) (wordOf Y))
    {𝒲 : FormsAsCovers.Bound.Flat.Values} (G : GenericFibreTheory.Rational.Spaces Y.P.V.R ⥤ GenericFibreTheory.Rational.Spaces 𝒲.R) [G.Additive] {R' : (X'.self.all.axes H').Mod 𝒲.R},
    letI p i : Lift.Worlds.Part _ := ⟨D, t i, test i⟩; letI im (b : Bool) : Submodule Y.P.V.R Y.P.N := (wordOf Y).hi.map (FreeRing.lift (symbols Y) (y b))
    Q.Countable → Y.R = Lift.Worlds.ruleOf p w → Y.F.letter (.inl o) = 1 → (∀ i a, Lift.Worlds.weight w part i a = 0 ∨ Lift.Worlds.weight w part i a = 1) →
    Y.F.arrow = ρ.arrow T ξ → L ≤ n → D.charts.Finite → Ray.Acts f F (Y.P.φ.comp (moveHom Y.F.J)) (wordOf Y) D.charts ξ →
    Codes ρ (Y.P.φ.comp (moveHom Y.F.J)) (wordOf Y) D.charts ξ L e (im false) (im true ⊔ im false) M' → 0 < κ → κ * η ≤ e.1 → (∀ ⦃x y⦄ (s : x ⟶ y), M'.rank s = κ * M.rank s) →
    (∀ {U V} (s : U ⟶ V), RamanujanBound.rank (G.map s) = RamanujanBound.rank s) → Rounded D (L + 1) e ((ρ.mod word).free k T) R → Rounded D (L + 1) η ((M.mod.free k T).map G) R' → ∀ a,
      |Y.excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)) a - κ * ∑ i, Lift.Worlds.weight w part i a * (p i).expectedLength R'| ≤ Fintype.card σ * (C * e)

set_option maxHeartbeats 400000 in
theorem exists_excess (d' : ℕ) [NeZero d'] : ∃ L > (Lift.numbers d').N + d', ∃ C ≥ 0, HasExcess d' L C := by
  refine (exists_lifts d').imp fun L => .imp_right <| .imp fun C => .imp_right fun main => ?_
  intro P P' ι V K Φ B J I E σ A A' _ _ _ _ _ _ _ _ _ _ _ d n X X' f H H' Q k Y _ _ _ _ deg F D ρ t test w part o T ξ η R e y M M' κ word 𝒲 G _ R' count rule one bits arrow le fin
    acts codes pos small ranks same first second a
  rw [Lift.Worlds.excess_eq rule one bits y a]
  refine abs_weights (bits · a) fun i => ?_
  have := main ⟨D, t i, test i⟩ (T := T) (ρ := ρ) (ξ := ξ) (g := fun b => FreeRing.lift (symbols Y) (y b)) (ω := (Y.single.comap .inl).spaces.e) word G
    (fun b => Lift.Worlds.poly (onPencil Y) (y b)) le fin acts
    ((congrArg (fun a s => onPairs (wordOf Y) (wordOf Y) (Y.P.φ (move Y.F.J (a s)))) arrow).symm.trans (spaces_ops (wordOf Y) _))
    (fun b => poly_onPairs (e := (Y.single.comap .inl).spaces.e) (onPencil_eq Y count) (y b)) codes pos small ranks same first second
  exact this

section
variable {K Φ N α : Type} [OpField K] [OpField Φ] [Consts K Φ] [Fintype α] [DecidableEq α] {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N]
  {φ : Φ →+* Module.End 𝒱.R N} {ψ : Φ →+* Module.End 𝒱.R (α → N)} {A : Subring Φ}

theorem word_comap {N' : Type} [AddCommGroup N'] [Module 𝒱.R N'] {ψ : Φ →+* Module.End 𝒱.R N'} (u : N →ₗ[𝒱.R] N') (comm : ∀ x v, u (φ x v) = ψ x (u v)) {Y Z}
    (l : Y ≤ Submodule.comap u Z) : word (length 𝒱) φ A Y ≤ (word (length 𝒱) ψ A Z).comap u :=
  closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun x m v i => by rw [Submodule.mem_comap, comm]; exact mem_times m (l i))))

theorem word_pi (eq : ∀ x, ψ x = (φ x).compLeft _) (Y : α → Submodule 𝒱.R N) : word (length 𝒱) ψ A (.pi .univ Y) = .pi .univ fun j => word (length 𝒱) φ A (Y j) :=
  le_antisymm (fun _ m j _ => word_comap (φ := ψ) (ψ := φ) (Y := .pi .univ Y) (.proj j) (fun x _ => by rw [eq]; rfl) (fun _ i => i j trivial) m) <|
    Submodule.iSup_map_single.ge.trans <| iSup_le fun j => Submodule.map_le_iff_le_comap.2 <| word_comap _
      (fun x v => by rw [eq]; exact funext fun k => (Pi.apply_single (fun _ => φ x) (fun _ => map_zero _) j v k).symm) (Submodule.le_comap_single_pi Y)

theorem mem_base {Λ : Degrees K Φ} (P : Lat Λ) {c x} (m : x ∈ Λ.sec c) : P.φ x ∈ P.base.ring := ⟨P.between_hi.stable m, P.stable m⟩

theorem localises {ψ : Φ →+* Module.End 𝒱.R (Block α → N)} (eq : ∀ x, ψ x = (φ x).compLeft _) {Y Y' : Block α → Submodule 𝒱.R N} {W : Words.Pair _ 𝒱} {Z} {η : NNReal}
    (hi : W.hi = word (length 𝒱) ψ A (.pi .univ Y ⊔ Z)) (lo : W.lo = word (length 𝒱) ψ A Z)
    (le : ∑ j, length 𝒱 (word (length 𝒱) φ A (Y j)) (Y j) + (length 𝒱 ((.pi .univ Y ⊔ Z) ⊓ W.lo) Z + length 𝒱 (.pi .univ Y ⊓ Z) (.pi .univ Y')) ≤ η) :
    Localises W (word (length 𝒱) φ A <| Y ·) (word (length 𝒱) φ A <| Y' ·) η := by
  refine ⟨by rw [hi, ← word_pi eq]; exact word_mono le_rfl le_sup_left, ?_, le_trans ?_ le⟩
  · rw [hi, lo, ← word_pi eq]
    exact ((Gauge.closure_left ..).trans (Gauge.eq_zero _ (times_sup.trans_le (sup_le_sup (Gauge.le_closure ..) (Gauge.le_closure ..))))).trans_le bot_le
  refine (length_via (.pi .univ Y)).trans (add_le_add ((Gauge.mono_left _ inf_le_left).trans ((length 𝒱).pi ..).le) ((length_via Z).trans (add_le_add ?_ ?_)))
  · exact Gauge.mono_left _ fun _ m => ⟨Submodule.mem_sup_left m.2, m.1.2⟩
  exact (Gauge.anti_right _ (Submodule.pi_mono fun _ _ => le_word)).trans (Gauge.mono_left _ fun _ m => ⟨m.1.2, m.2⟩)

end
end FormsAsCovers.Summit.Far.Subquotient₃
