import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Near
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Near.Copy (whole)

variable {P Q : Type} [Divisors P] [Divisors Q] {d : ℕ} [NeZero d] {H Z : P × ℝ → ℝ} {ρ σ : Q → P × ℝ} {G G' u : Q → ℝ} {N c : ℝ}

theorem eq_of_basic {k} {c : P → Grand.Chain k} {υ u p q} (h : Infinity.True.IsBasic c υ u) (e : c p = c q) (line : υ p = υ q) : u p = u q := by
  induction h with
  | @limit u v _ near ih =>
    refine eq_of_abs_sub_nonpos (Infinity.Norm.Setup.le_of_eps (f := fun ε => ε * Divisors.majorant p + ε * Divisors.majorant q) fun ε pos => ?_)
    grw [← near ε pos p, ← near ε pos q, ih ε pos, abs_sub_comm (u q)]; exact abs_sub_le ..
  | _ => simp_all

def Class.change (ζ : Class P) (V : P → ℝ) (ρ σ : Q → P × ℝ) (j : ℕ) : Tests.Poly Q := (ζ.line V j).rename (· ∘ ρ) - (ζ.line V j).rename (· ∘ σ)

def Class.HasSmallChangeOn (ζ : Class P) (V : P → ℝ) (ρ σ : Q → P × ℝ) (ε A B N : ℝ) (T : Sheaves Q) : Prop := ∀ᶠ j in atTop, ∀ χ M, T.IsTest (fun _ => True) 1 χ →
  N * |T.op (ζ.change V ρ σ j) χ M| ≤ ε * T.mass M + B * T.mass (T.cone (A • FormsAsCovers.Near.Line.pt ∘ ρ) M)

variable (H Z ρ σ N) in
def Exceeds (T : Sheaves Q) : Prop := ∀ φ ∈ ({ρ, σ} : Set _), (2 : ℝ) • T.H - H ∘ φ ∈ T.Nef ∧ T.H - N • Z ∘ φ ∈ T.Nef

theorem exceeds_mean (r : Pulls ρ) (s : Pulls σ) (cH : IsConvex H) (cZ : IsConvex Z) (same : Z ∘ σ = Z ∘ ρ) (a : IsConvex (G - H ∘ ρ)) (b : IsConvex (G' - H ∘ σ))
    (cu : IsConvex u) (pN : 0 < N) (pc : 0 < c) {L : (convex Q).Convex} (eq : L.1 = (2⁻¹ : ℝ) • (G + G') + N • (Z ∘ ρ + c⁻¹ • u)) {X : Model Q d} (Y : X.Over) :
    IsConvex (L.1 - (2⁻¹ : ℝ) • G) ∧ Exceeds H Z ρ σ N (theory Y L) ∧ (theory Y L).Dom (c / N) u := by
  have x := (a.add (r cH)).const_mul one_half_pos.le; have y := (b.add (s cH)).const_mul one_half_pos.le
  have z := (r cZ).const_mul pN.le; have w := cu.const_mul (div_pos pN pc).le; have p := (div_pos pc pN).le
  have deep := polar_sub_mem (Y := Y) (L := L) (Divisors.smul_mem pN.le (r cZ)) (((x.add y).add w).congr fun _ => by rw [eq]; dsimp; ring)
  have sub := sub_mem_nef (Y := Y) (L := L) p cu ((((x.add y).add z).const_mul p).congr fun _ => by rw [eq]; dsimp; field_simp; ring)
  refine ⟨((y.add z).add w).congr ?_, Set.forall_mem_insert.2 ⟨⟨sub_mem_nef zero_le_two (r cH) ((a.add (((y.add z).add w).const_mul zero_le_two)).congr ?_), deep⟩,
    forall_eq.2 ⟨sub_mem_nef zero_le_two (s cH) ((b.add (((x.add z).add w).const_mul zero_le_two)).congr ?_), same ▸ deep⟩⟩,
    add_mem ((theory Y L).Nef.smul_mem p (theory Y L).nef) (Y.all.nef_of_dom Y.Cᵐᵒᵖ p cu ((Y.all.mem_nef L).1 sub).1), sub⟩
  all_goals intro _; rw [eq]; dsimp; ring

variable (d) in
theorem exists_serving {I : Type} [Countable I] (Φ : I → Sheaves Q → Prop) (cG : IsConvex G) : ∃ H₀ : Q → ℝ, IsConvex H₀ ∧ IsConvex (H₀ - G) ∧
    ∀ i, (∀ᶠ T in (whole Q).rich, Fit (modelConstantsCost d) T → Φ i T) → ∀ L : (convex Q).Convex, IsConvex (L.1 - (2⁻¹ : ℝ) • H₀) → ∀ {X : Model Q d} (Y : X.Over), Φ i (theory Y L) := by
  obtain ⟨U, cU, -, k⟩ := exists_tiny (eventually_countable_forall.2 fun i => eventually_imp_distrib_left.2 (eventually_true (d := d) (Φ := Φ i))) one_pos
  exact ⟨U + G, cU.add cG, by rwa [add_sub_cancel_right], fun i h L c =>
    k L 2⁻¹ (by positivity) ((c.add (cG.const_mul one_half_pos.le)).congr fun _ => by dsimp; ring) i h⟩

end FormsAsCovers.Summit.Exact

namespace FormsAsCovers.Summit.Total
open Filter Topology NumberField
open Grand (HasField Fld Arith resGL)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Exact (TubeFamily Suite Pulls Exceeds modelConstantsCost theory)
open FormsAsCovers.Near.Line (pt)

variable {n k d o N₁ : ℕ} [HasField n] [NeZero n] [NeZero d] [NeZero N₁] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L]
  {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {X : Surface L n} (T : Total 𝓖 𝓗 X)

theorem tendsto_resGL : Tendsto (fun g : Special n => resGL n g.toGL) (𝓝 1) (𝓝 1) :=
  (Continuous.comp (g := resGL n) (by apply Grand.continuous_restrictScalarsGL) Matrix.SpecialLinearGroup.continuous_toGL).tendsto' _ _ (by simp)

theorem isMoved (s g) : Exact.Slope.Moved (T.moved k) (resGL n g.toGL) (T.translate k s 1) (T.translate k s g) :=
  ⟨T.pulls_translate s 1, T.pulls_translate s g, T.moved_translate s g, fun _ => rfl⟩

variable {J : Type} {δ : ℝ} {κ : Exact.TheoryConstantsCost} {tubes : TubeFamily N₁ (T.moved k) δ} {V : Exact.Positions T.P k → ℝ} {F : J → FormsAsCovers.Tests.Global.Lattices n N₁ → ℝ} (S : Suite tubes V F o κ)

def meanPolar (H Z : T.P × ℝ → ℝ) (g : Special n) (N : ℝ) : T.P × ℝ → ℝ := (2⁻¹ : ℝ) • (H + H ∘ Prod.map (g • ·) id) + N • Z

theorem exists_exceeds {s N c : ℝ} {H₀ u} (g) (c₀ : IsConvex H₀) (big : IsConvex (H₀ - S.H ∘ T.translate k s 1)) (cu : IsConvex u) (pN : 0 < N) (pc : 0 < c) :
    ∃ H : (convex (T.P × ℝ)).Convex, H.1 = T.meanPolar H₀ (S.Z ∘ T.translate k s 1 + c⁻¹ • u) g N ∧ ∀ {X : Model (T.P × ℝ) d} (Y : X.Over),
      IsConvex (H.1 - (2⁻¹ : ℝ) • H₀) ∧ Exceeds S.H S.Z (T.translate k s 1) (T.translate k s g) N (theory Y H) ∧ (theory Y H).Dom (c / N) u := by
  have turn : Pulls (Prod.map (g • · : T.P → T.P) (id : ℝ → ℝ)) := Pulls.map fun _ => T.moves.convex g
  have cZ : IsConvex S.Z := (S.dominates _ (.inl rfl)).convex
  have m := T.isMoved (k := k) s g
  exact ⟨⟨_, ((c₀.add (turn c₀)).const_mul (inv_pos.2 two_pos).le).add (((m.left cZ).add (cu.const_mul (inv_pos.2 pc).le)).const_mul pN.le)⟩, rfl,
    Exact.exceeds_mean (G' := H₀ ∘ Prod.map (g • ·) id) m.left m.right S.convex cZ (funext fun y => Exact.eq_of_basic S.base.basic (m.takes y).2 rfl) big
      (by rw [translate_one] at big; exact turn big) cu pN pc rfl⟩

variable (le : modelConstantsCost d ≤ κ) (s : ℝ) {Γ : Set (Special n)} (count : Γ.Countable)
include le count

theorem exists_smallChange_totalSpace {a} (calm : (S.ζ a).HasSmallDefect (T.moved k) V S.H S.Z κ) : ∃ H₀, IsConvex H₀ ∧ ∀ ε > 0, ∃ A > 0, ∃ B N₀,
    ∀ᶠ g in 𝓝 1, g ∈ Γ → ∀ N > N₀,
      ∃ H : (convex (T.P × ℝ)).Convex, H.1 = T.meanPolar H₀ (S.Z ∘ T.translate k s 1 + pt) g N ∧ ∀ {X : Model (T.P × ℝ) d} (Y : X.Over),
        (S.ζ a).HasSmallChangeOn V (T.translate k s 1) (T.translate k s g) ε A B N (theory Y H) := by
  have := count.to_subtype
  choose A pA B calm using fun e : ℕ => calm.lower le 2 one_le_two (1 / (e + 1)) (by positivity)
  obtain ⟨H₀, c₀, big, serves⟩ := Exact.exists_serving d (fun (i : ℕ × Γ × ℕ) 𝓣 => ∀ N ≥ (i.2.2 : ℝ), Exceeds S.H S.Z (T.translate k s 1) (T.translate k s i.2.1) N 𝓣 → 𝓣.Dom N⁻¹ pt →
    (S.ζ a).HasSmallChangeOn V (T.translate k s 1) (T.translate k s i.2.1) (1 / (i.1 + 1)) (A i.1) (B i.1) N 𝓣) (T.pulls_translate s 1 S.convex)
  refine ⟨H₀, c₀, fun ε pos => ?_⟩
  obtain ⟨e, small⟩ := exists_nat_one_div_lt pos
  obtain ⟨N₀, calm⟩ := (tendsto_natCast_atTop_atTop.eventually (calm e)).exists
  refine ⟨A e, pA e, B e, N₀, (tendsto_resGL.eventually calm).mono fun g calm mem N late => ?_⟩
  obtain ⟨H, eq, h⟩ := T.exists_exceeds (d := d) S g c₀ big Exact.convex_pt (N₀.cast_nonneg.trans_lt late) one_pos
  refine ⟨H, by rw [eq, inv_one, one_smul], fun Y => Eventually.mono
    (serves (e, ⟨g, mem⟩, N₀) (calm (Grand.restrictScalarsGL_mem ..) _ _ _ (T.isMoved s g)) H (h Y).1 Y N late.le (h Y).2.1 (one_div N ▸ (h Y).2.2)) fun j l χ M t => (l χ M t).trans ?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right small.le ((theory Y H).mass_nonneg M)) le_rfl

theorem exists_slow (a) : letI c (x : T.P × ℝ) := (T.moved k (T.translate k s 1 x).1).chain
    ∃ H₀, IsConvex H₀ ∧ ∀ ε > 0, ∃ t > (0 : ℝ), ∃ l : ℕ, ∀ᶠ g in 𝓝 1, g ∈ Γ → ∀ᶠ N in atTop,
      ∃ H : (convex (T.P × ℝ)).Convex, H.1 = T.meanPolar H₀ (S.Z ∘ T.translate k s 1 + t⁻¹ • fun x => (c x).z) g N ∧ ∀ {X : Model (T.P × ℝ) d} (Y : X.Over), ∀ᶠ j in atTop,
        FormsAsCovers.Near.NormOn (theory Y H) ((theory Y H).LiesOn fun x => V (T.translate k s 1 x).1 - l * ((c x).z + (c x).zp tubes.d₀))
          ((S.ζ a).change V (T.translate k s 1) (T.translate k s g) j) (ε / N) := by
  have := count.to_subtype
  let c (x : T.P × ℝ) := (T.moved k (T.translate k s 1 x).1).chain
  choose t pt l slow using fun e : ℕ => (S.slow a).lower le 2 one_le_two (1 / (e + 1)) (by positivity)
  obtain ⟨H₀, c₀, big, serves⟩ := Exact.exists_serving d (fun (i : ℕ × Γ × ℕ) 𝓣 => ∀ N ≥ (i.2.2 : ℝ), Exceeds S.H S.Z (T.translate k s 1) (T.translate k s i.2.1) N 𝓣 →
    𝓣.Dom (t i.1 / N) (fun x => (c x).z) → ∀ᶠ j in atTop, FormsAsCovers.Near.NormOn 𝓣 (𝓣.LiesOn fun x => V (T.translate k s 1 x).1 - l i.1 * ((c x).z + (c x).zp tubes.d₀))
      ((S.ζ a).change V (T.translate k s 1) (T.translate k s i.2.1) j) (1 / (i.1 + 1) / N)) (T.pulls_translate s 1 S.convex)
  refine ⟨H₀, c₀, fun ε pos => ?_⟩
  obtain ⟨e, small⟩ := exists_nat_one_div_lt pos
  refine ⟨t e, pt e, l e, (tendsto_resGL.eventually (slow e)).mono fun g slow mem => ?_⟩
  obtain ⟨N₀, slow⟩ := (tendsto_natCast_atTop_atTop.eventually (slow (Grand.restrictScalarsGL_mem ..))).exists
  filter_upwards [eventually_gt_atTop (N₀ : ℝ)] with N late
  have pN := N₀.cast_nonneg.trans_lt late; have m := T.isMoved (k := k) s g
  have cz : IsConvex fun x => (c x).z := by
    let _ := T.coverPlaces
    simp only [c, translate_one, Prod.map_fst, Exact.scale_z]
    exact Pulls.fst (u := fun p => (T.place p).1.chain.z) (Graph.Covered.convex_pole (n := n) (P := T.P))
  obtain ⟨H, eq, h⟩ := T.exists_exceeds (d := d) S g c₀ big cz pN (pt e)
  exact ⟨H, eq, fun Y => (serves (e, ⟨g, mem⟩, N₀) (slow _ _ _ m.left m.right fun y => ⟨m.takes y, rfl⟩) H (h Y).1 Y N late.le (h Y).2.1 (h Y).2.2).mono fun _ h =>
    h.mono (div_le_div_of_nonneg_right small.le pN.le)⟩

omit le count [NeZero d] in
theorem frequently_slow {ψ} (band : tubes.IsBand o ψ V) (cont : Continuous ψ) (nonneg : 0 ≤ ψ) (pos : 0 < ψ 0) (l : ℕ) : ∃ᶠ p in Graph.almost T.P,
    letI c := (T.moved k (Exact.place k s p)).chain; 0 < V (Exact.place k s p) - l * (c.z + c.zp tubes.d₀) := by
  let _ := T.coverPlaces
  simp only [Exact.scale_z, Exact.scale_chain_coordinate]
  refine (Graph.Covered.Seen.frequently_deep (n := n) (P := T.P) (Near.Volume.hasNumbers T) ⟨T.places.chains, T.places.dets, T.good⟩ band cont nonneg pos s l).mono fun p h => ?_
  erw [(mul_eq_zero.1 ((T.place p).1.chain.z_mul_fibreWeight tubes.d₀)).resolve_left h.1.ne', add_zero]; exact h.2

omit le count in
example (A : T.counted.Atlas) : Model (T.P × ℝ) (2 * Grand.frank n - 1 + 1 + 1) := A.model.line

end FormsAsCovers.Summit.Total
