import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DecompositionGroups
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.TreeOfDiscs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField

variable {q : ℕ} [Fact q.Prime] {G Ω L : Type} [Field Ω] [Algebra (PadicAlgCl q) Ω] {x : Ω}
  {R U V W : ValuationSubring Ω} {a b ρ : PadicAlgCl q} {α : L → PadicAlgCl q}

def chart (x : Ω) (a ρ : PadicAlgCl q) : Ω := (x - algebraMap _ Ω a) / algebraMap _ Ω ρ

theorem chart_sub (x : Ω) (a b ρ : PadicAlgCl q) :
    chart x a ρ - algebraMap _ Ω ((b - a) / ρ) = chart x b ρ := by
  simp [chart, ← sub_div]

theorem chart_mul_add (hρ : ρ ≠ 0) : chart x a ρ * algebraMap _ Ω ρ + algebraMap _ Ω a = x := by
  simp [chart, hρ]

theorem chart_mem (hW : IsPlace (PadicAlgCl q) W) (hρ : ρ ≠ 0) : chart x a ρ ∈ W ↔ x ∈ W :=
  ⟨fun h => chart_mul_add (x := x) (a := a) hρ ▸ add_mem (mul_mem h (hW.2 ρ)) (hW.2 a), fun h => by
    simpa [chart, div_eq_mul_inv] using mul_mem (sub_mem h (hW.2 a)) (hW.2 ρ⁻¹)⟩

theorem IsGauss.recentre (h : IsGauss q (chart x a ρ) R) (le : ‖b - a‖ ≤ ‖ρ‖) :
    IsGauss q (chart x b ρ) R :=
  chart_sub x a b ρ ▸ h.sub (by simpa using div_le_one_of_le₀ le (norm_nonneg ρ))

theorem IsEnd.recentre (h : IsEnd q (chart x a ρ) V) (lt : ‖b - a‖ < ‖ρ‖) : IsEnd q (chart x b ρ) V :=
  chart_sub x a b ρ ▸ h.sub (by rwa [norm_div, div_lt_one ((norm_nonneg _).trans_lt lt)])

theorem IsGauss.le_of_chart {ρ' : PadicAlgCl q} (h : IsGauss q (chart x a ρ) R)
    (h' : IsGauss q (chart x b ρ') R) (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0) : ‖ρ‖ ≤ ‖ρ'‖ ∧ ‖b - a‖ ≤ ‖ρ'‖ := by
  have e := h.valuation_sub ((b - a) / ρ)
  rw [chart_sub, show chart x b ρ = chart x b ρ' * algebraMap _ Ω (ρ' / ρ) by
      rw [chart, chart, map_div₀, div_mul_div_cancel₀ (by simpa)],
    map_mul, h'.eq_one, one_mul] at e
  have le := h.constants.le_iff.1 e.ge
  have pos := norm_pos_iff.2 hρ
  rw [← one_le_div pos, ← div_le_div_iff_of_pos_right (a := ‖b - a‖) pos, ← norm_div, ← norm_div]
  split_ifs at le with k
  · rw [norm_one] at le
    exact ⟨le, k.trans le⟩
  · exact ⟨(le_of_not_ge k).trans le, le⟩

namespace DiscTree
variable (T : DiscTree α)

abbrev Edge := {v // v ≠ T.root}

abbrev Flag := (T.Edge ⊕ L) ⊕ T.V

def foot : T.Flag → T.V := Sum.elim T.base id

def disc (x : Ω) (v : T.V) : Ω := chart x (T.centre v) (T.radius v)

def coordinate (x : Ω) : T.Flag → Ω
  | .inl j => chart x (Sum.elim (T.centre ·.1) α j) (T.radius (T.base j))
  | .inr v => (T.disc x v)⁻¹

def half (e : T.Edge) : Bool → T.Flag
  | false => .inl (.inl e)
  | true => .inr e

theorem isGauss_coordinate {b : T.Flag} :
    IsGauss q (T.coordinate x b) R ↔ IsGauss q (T.disc x (T.foot b)) R := by
  rcases b with j | v
  · exact ⟨(IsGauss.recentre · ((norm_sub_rev _ _).trans_le (T.inside j))), (IsGauss.recentre · (T.inside j))⟩
  · exact ⟨fun h => inv_inv (T.disc x _) ▸ h.inv, IsGauss.inv⟩

theorem eq_of_isGauss {v w : T.V} (h : IsGauss q (T.disc x v) R) (h' : IsGauss q (T.disc x w) R) : v = w :=
  have k := h'.le_of_chart h (T.radius_ne w) (T.radius_ne v)
  T.injective v w ((h.le_of_chart h' (T.radius_ne v) (T.radius_ne w)).1.antisymm k.1) k.2

theorem eq_of_isEnd {b b' : T.Flag} (e : T.foot b = T.foot b') (h : IsEnd q (T.coordinate x b) V)
    (h' : IsEnd q (T.coordinate x b') V) : b = b' := by
  have mixed {j v} (e : T.base j = v) (h : IsEnd q (T.coordinate x (.inl j)) V)
      (h' : IsEnd q (T.disc x v)⁻¹ V) : False := by
    subst e
    refine (V.inv_mem_nonunits_iff.1 h'.lt_one).resolve_left (by simpa using h'.ne_zero) ?_
    rw [disc, ← chart_sub x (Sum.elim (T.centre ·.1) α j)]
    refine sub_mem (V.mem_of_valuation_le_one _ h.lt_one.le) ((h.constants _).2 ?_)
    rw [norm_div, norm_sub_rev]
    exact div_le_one_of_le₀ (T.inside j) (norm_nonneg _)
  rcases b with i | v <;> rcases b' with j | w
  · refine congrArg _ (T.distinct i j e ?_)
    have lt := V.valuation.map_sub_lt h'.lt_one h.lt_one
    rwa [coordinate, coordinate, show T.base i = T.base j from e,
      ← chart_sub x (Sum.elim (T.centre ·.1) α j) (Sum.elim (T.centre ·.1) α i), sub_sub_cancel,
      h.constants.lt_one, norm_div, div_lt_one (norm_pos_iff.2 (T.radius_ne _))] at lt
  · exact (mixed e h h').elim
  · exact (mixed e.symm h' h).elim
  · exact congrArg _ e

theorem norm_ratio (e : T.Edge) : ‖T.radius e / T.radius (T.base (.inl e))‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (T.radius_ne _))]
  exact T.radius_lt e

variable [Group G] [MulSemiringAction G Ω] {P : Subgroup G} {π : G →* LocalGalois q}

section
variable (unr : ∀ a ∉ Set.range α, IsUnramified q P x a)
include unr

theorem unramified_chart (hρ : ρ ≠ 0) (h : ∀ l, ‖α l - b‖ ≠ ‖a‖ * ‖ρ‖) :
    IsUnramified q P (chart x b ρ) a := fun W hW =>
  unr (a * ρ + b) (fun ⟨l, e⟩ => h l (by simp [e])) W (chart_mul_add (x := x) hρ ▸ (hW.mul ρ).add b)

theorem unramified_leaf (l : L) :
    ∀ a ≠ 0, ‖a‖ < 1 → IsUnramified q P (T.coordinate x (.inl (.inr l))) a := fun a ha lt =>
  unramified_chart unr (T.radius_ne _) fun l' e => by
    simp [T.leaf l l' (e.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 (T.radius_ne _)) lt)), ha,
      T.radius_ne] at e

theorem unramified_root : ∀ a ≠ 0, ‖a‖ < 1 → IsUnramified q P (T.coordinate x (.inr T.root)) a :=
  fun a ha lt => IsUnramified.inv (unramified_chart unr (T.radius_ne _) fun l =>
    ((T.mem_root l).trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.2 (T.radius_ne _))
      (by rwa [norm_inv, one_lt_inv₀ (norm_pos_iff.2 ha)]))).ne) ha

theorem unramified_edge (e : T.Edge) (a) (gt : ‖T.radius e / T.radius (T.base (.inl e))‖ < ‖a‖)
    (lt : ‖a‖ < 1) : IsUnramified q P (T.coordinate x (T.half e false)) a := by
  have pos := norm_pos_iff.2 (T.radius_ne (T.base (.inl e)))
  rw [norm_div, div_lt_iff₀ pos] at gt
  exact unramified_chart unr (T.radius_ne _) fun l k =>
    ((T.annulus e l (k.trans_lt (mul_lt_of_lt_one_left pos lt))).trans_lt gt).ne k

end

variable [TopologicalSpace G]

theorem tame_chart (h : IsTameCover q P x) (a) (v : T.V) : IsTameCover q P (chart x a (T.radius v)) :=
  (h.sub a).div (T.radius_ne v)

theorem tame_disc (h : IsTameCover q P x) (v : T.V) : IsTameCover q P (T.disc x v) := T.tame_chart h _ v

theorem tame_coordinate (h : IsTameCover q P x) : ∀ b, IsTameCover q P (T.coordinate x b)
  | .inl _ => T.tame_chart h _ _
  | .inr v => (T.tame_disc h v).inv

theorem half_mul (h : IsTameCover q P x) (e : T.Edge) :
    T.coordinate x (T.half e false) * T.coordinate x (T.half e true) =
      algebraMap _ Ω (T.radius e / T.radius (T.base (.inl e))) := by
  have := (h.sub (T.centre e)).ne_zero
  simp only [half, coordinate, disc, chart, Sum.elim_inl, map_div₀, inv_div]
  field_simp

variable [IsTopologicalGroup G] [CompactSpace G]

theorem classify (h : IsTameCover q P x) (unr : ∀ a ∉ Set.range α, IsUnramified q P x a) {v : T.V}
    (hR : IsGauss q (T.disc x v) R) (lt : V < R) (hV : Extends q V) :
    (∃ b, T.foot b = v ∧ IsEnd q (T.coordinate x b) V) ∨
      ∃ b, ‖T.centre v - b‖ ≤ ‖T.radius v‖ ∧ IsEnd q (chart x b (T.radius v)) V ∧
        ∀ a, ‖a‖ < 1 → IsUnramified q P (chart x b (T.radius v)) a := by
  rcases hR.isEnd_of_lt (T.tame_disc h v).isAlgebraic lt hV with k | ⟨a, ha, k⟩
  · exact .inl ⟨.inr v, rfl, k⟩
  have pos := norm_pos_iff.2 (T.radius_ne v)
  obtain ⟨b, rfl⟩ : ∃ b, a = (b - T.centre v) / T.radius v :=
    ⟨a * T.radius v + T.centre v, by simp [T.radius_ne]⟩
  rw [disc, chart_sub] at k
  rw [norm_div, div_le_one pos] at ha
  by_cases H : ∃ l, ‖α l - b‖ < ‖T.radius v‖
  · obtain ⟨l, hl⟩ := H
    obtain ⟨j, rfl, hj⟩ := T.cover v l ((norm_sub_le_max _ _ _).trans (max_le hl.le ha))
    exact .inl ⟨.inl j, rfl, (k.recentre hl).recentre ((norm_sub_rev _ _).trans_lt hj)⟩
  · exact .inr ⟨b, by rwa [norm_sub_rev], k, fun a lt => unramified_chart unr (T.radius_ne v)
      fun l e => H ⟨l, e.trans_lt (mul_lt_of_lt_one_left pos lt)⟩⟩

theorem connected [T2Space G] [TotallyDisconnectedSpace G] (discs : DiscCovers) (zariski : Connectedness)
    (h : IsTameCover q π.ker x) (unr : ∀ a ∉ Set.range α, IsUnramified q π.ker x a)
    {V : T.Edge → Bool → ValuationSubring Ω}
    (hV : ∀ e, IsAnnulusEnds π (fun i => T.coordinate x (T.half e i)) (V e))
    (ψ : ValuationSubring Ω → Prop) (O : OpenNormalSubgroup G)
    (finite : ∀ g ∈ π.ker, g ∈ O → ∀ R, ψ R → ψ (g • R))
    (component : ∀ {v R U}, IsGauss q (T.disc x v) R → U ≤ R → (ψ U ↔ ψ R))
    (edge : ∀ e, ∀ g ∈ π.ker, ψ (g • V e false) ↔ ψ (g • V e true)) {v w R R'}
    (hR : IsGauss q (T.disc x v) R) (hR' : IsGauss q (T.disc x w) R') : ψ R → ψ R' := by
  have tame := T.tame_coordinate h
  have climb (v) : ∀ R, IsGauss q (T.disc x v) R → ∃ R', IsGauss q (T.disc x T.root) R' ∧ (ψ R ↔ ψ R') := by
    refine ((Set.finite_range (‖T.radius ·‖)).wellFoundedOn (r := (· > ·)) |> Set.wellFoundedOn_range.1).induction v
      (C := fun v => ∀ R, IsGauss q (T.disc x v) R → ∃ R', IsGauss q (T.disc x T.root) R' ∧ (ψ R ↔ ψ R'))
      fun v ih R hR => ?_
    rcases eq_or_ne v T.root with rfl | ne
    · exact ⟨R, hR, Iff.rfl⟩
    let e : T.Edge := ⟨v, ne⟩
    obtain ⟨g, hg, le⟩ := (tame _).exists_smul_le ((hV e).isEnd true) hR.inv
    obtain ⟨R₁, h₁⟩ := exists_isGauss (tame (T.half e false)).transcendental
    obtain ⟨k, hk, le'⟩ := (tame _).exists_smul_le ((tame _).smul_isEnd hg ((hV e).isEnd false)) h₁
    have gauss := T.isGauss_coordinate.1 ((tame _).smul_isGauss (inv_mem hk) h₁)
    rw [← component hR le, ← edge e g hg, component gauss (ValuationSubring.pointwise_smul_subset_iff.1 le')]
    exact ih _ (T.radius_lt e) _ gauss
  obtain ⟨R₁, h₁, e₁⟩ := climb v R hR
  obtain ⟨R₂, h₂, e₂⟩ := climb w R' hR'
  rw [e₁, e₂]
  let t := T.coordinate x (.inr T.root)
  let Z := {z : Ω | (Transcendental (PadicAlgCl q) z ∧ ∀ g ∈ π.ker, g • z = z) ∧
    (∀ R, IsGauss q z R → ∃ v, IsGauss q (T.disc x v) R) ∧
    (z = t ∨ ∀ W, IsPlace (PadicAlgCl q) W → z ∈ W → x ∈ W) ∧
    ∀ U U', IsEnd q z U → IsEnd q z U' → SameCentre q z U U' → ψ U → ψ U'}
  have disc {z v} (hz : IsTameCover q π.ker z) (unr : ∀ a ≠ 0, ‖a‖ < 1 → IsUnramified q π.ker z a)
      (gauss : ∀ R, IsGauss q z R → IsGauss q (T.disc x v) R) (pole : z = t ∨ ∃ b, z = chart x b (T.radius v)) :
      z ∈ Z :=
    ⟨⟨hz.transcendental, fun _ => hz.smul_self⟩, fun R k => ⟨v, gauss R k⟩,
      pole.imp_right fun ⟨b, e⟩ W hW => e ▸ (chart_mem hW (T.radius_ne v)).1,
      fun U U' k k' same => (discs q G Ω _ z hz unr).1 U U' k k' same ▸ id⟩
  have root : t ∈ Z := disc (tame _) (T.unramified_root unr) (fun _ => T.isGauss_coordinate.1) (.inl rfl)
  have annulus (e i) {U} (hU : IsEnd q (T.coordinate x (T.half e i)) U) : ∃ z ∈ Z, IsEnd q z U := by
    have k := (isEnd_sum_iff (V := U) (T.half_mul h e) (T.norm_ratio e)).2 (by cases i <;> simp [hU])
    refine ⟨_, ⟨⟨k.transcendental, fun g hg => by simp [(tame _).smul_self hg]⟩, fun R hR => ?_,
      .inr fun W hW mem => by_contra fun hx => hx ?_, fun U U' k k' same => ?_⟩, k⟩
    · rcases isGauss_of_sum (T.half_mul h e) (T.norm_ratio e) hR with k | k <;>
        exact ⟨_, T.isGauss_coordinate.1 k⟩
    · exact (chart_mem hW (T.radius_ne _)).1 ((add_mem_cancel_right
        ((W.mem_or_inv_mem (T.disc x e)).resolve_left (mt (chart_mem hW (T.radius_ne _)).1 hx))).1 mem)
    · obtain ⟨g, hg, i, j, rfl, rfl⟩ := (hV e).conj U U' k k' same
      cases i <;> cases j <;> simp [edge e g hg]
  refine zariski q G Ω π.ker t (Set.range (T.disc x)) Z O ψ (tame _) (Set.finite_range _) root
    (Set.forall_mem_range.2 (T.tame_disc h)) (fun z hz => hz.1)
    (fun z hz R k => Set.exists_range_iff.2 (hz.2.1 R k)) ?_ ?_ finite ?_ R₁ R₂ h₁.inv h₂.inv
  · rintro _ ⟨v, rfl⟩ R U hR lt hU
    rcases T.classify h unr hR lt hU with ⟨(e | l) | w, -, k⟩ | ⟨b, le, k, free⟩
    · exact annulus e false k
    · exact ⟨_, disc (tame _) (T.unramified_leaf unr l) (fun _ => T.isGauss_coordinate.1) (.inr ⟨_, rfl⟩), k⟩
    · rcases eq_or_ne w T.root with rfl | ne
      exacts [⟨t, root, k⟩, annulus ⟨w, ne⟩ true k]
    · exact ⟨_, disc (v := v) (T.tame_chart h b v) (fun a _ => free a) (fun _ k => k.recentre le)
        (.inr ⟨b, rfl⟩), k⟩
  · refine fun z hz W a hW _ value => hz.2.2.1.resolve_right fun k => ?_
    have : W.valuation t < 1 := by simpa using hW.lt_one
    exact (W.inv_mem_nonunits_iff.1 this).resolve_left (T.tame_disc h _).ne_zero
      ((chart_mem hW.isPlace (T.radius_ne _)).2 (k W hW.isPlace value.mem))
  · intro z hz U U' R R' k k' same hR hR' le le'
    rw [← component (hz.2.1 R hR).choose_spec le, ← component (hz.2.1 R' hR').choose_spec le']
    exact hz.2.2.2 U U' k k' same

end DiscTree
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
