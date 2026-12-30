import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Compositum

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Grand Grand.Far Grand.Volume Grand.Toric FarHeightComposite FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety
open GaussianFoundations.Laurent (Op Products)
open Grand.Variety (late HasPoints)
open Grand.Lower (push cube)
open FormsAsCovers.Powers (Factor Compositum)
open FormsAsCovers.Powers.Shtuka (Kbar)
open FormsAsCovers.Period.Over (Third Total Wide)
open FormsAsCovers.Period
open scoped Grand.Volume
noncomputable section
variable {L : Lin} [World L] [Arith L] {B : Powers.Shtuka.Base} {ι : Type} [Finite ι]

variable (L B) in
structure Host where
  field : SubField (B.Field L)
  consts_le : B.consts L ≤ field
  flow_mem (t : ℝ) : field ≤ field.preimage ((B.flow L).emb t)

namespace Host
variable (Φ : Host L B)

abbrev lin : Lin := Φ.field.lin
abbrev incl : SitedFieldEmbedding Φ.lin (B.Field L) := Φ.field.incl

theorem ext {X Y : Φ.lin.Sub ι} (e : Φ.incl X = Φ.incl Y) : X = Y := Φ.incl.isometry.injective e

def const : SitedFieldEmbedding (Const L) Φ.lin := ((Kbar L).powConst B.𝒰).codRestrict _ fun _ _ C => Φ.consts_le (SitedFieldEmbedding.range_self _ C)

abbrev consts : SubField Φ.lin := Φ.const.range

@[simp] theorem incl_const (C : (Const L).Sub ι) : Φ.incl (Φ.const C) = (Kbar L).powConst B.𝒰 C := SitedFieldEmbedding.incl_codRestrict ..

theorem consts_iff {X : Φ.lin.Sub ι} : Φ.consts X ↔ B.consts L (Φ.incl X) := by
  simp only [SitedFieldEmbedding.range_apply, ← Φ.incl_const, Φ.incl.isometry.injective.eq_iff]

instance : Exact Φ.consts := Powers.Cover.exact_range _ (((Kbar L).incl.upow B.𝒰).comp Φ.incl) (by simp [Powers.CoverField.powConst])
instance : Products Φ.lin := Exact.products Φ.consts
instance : HasPoints (Op Φ.consts.lin) (Op Φ.lin) := (Kbar L).hasPoints_of_emb _ Φ.incl Φ.incl_const

def scale (t : ℝ) : SitedFieldEmbedding Φ.lin Φ.lin := (((B.flow L).emb t).comp Φ.incl).codRestrict _ fun _ _ X => Φ.flow_mem t (SubField.incl_mem _ X)

@[simp] theorem incl_scale (t) (X : Φ.lin.Sub ι) : Φ.incl (Φ.scale t X) = (B.flow L).emb t (Φ.incl X) := SitedFieldEmbedding.incl_codRestrict ..

def flow : Powers.Flow Φ.consts where
  emb := Φ.scale
  emb_one X := Φ.ext (by rw [incl_scale, Powers.Flow.emb_one])
  emb_mul p q X := Φ.ext (by simp only [incl_scale, Powers.Flow.emb_mul _ p q])
  emb_mem p m := by rw [consts_iff, incl_scale]; exact (B.flow L).emb_mem p (Φ.consts_iff.1 m)

def Has {J : Type} {𝓕 : J → Factor} (𝓚 : Compositum 𝓕 (B.flow L)) : Prop := ∀ j ⦃ι : Type⦄ [Finite ι] (X : (𝓕 j).F.Sub ι), Φ.field (𝓚.emb j X)

namespace Has
variable {Φ}

section
variable {J : Type} {𝓕 : J → Factor} {𝓚 : Compositum 𝓕 (B.flow L)} (h : Φ.Has 𝓚)

def compositum : Compositum 𝓕 Φ.flow where
  emb j := (𝓚.emb j).codRestrict _ (h j)
  const j _ _ _ m := by rw [consts_iff, SitedFieldEmbedding.incl_codRestrict]; exact 𝓚.const j m
  flow j _ _ _ p X := Φ.ext (.trans (by rw [SitedFieldEmbedding.incl_codRestrict, SitedFieldEmbedding.incl_codRestrict, 𝓚.flow j p]) (Φ.incl_scale ..).symm)

theorem incl_emb (j) (X : (𝓕 j).F.Sub ι) : Φ.incl (h.compositum.emb j X) = 𝓚.emb j X := SitedFieldEmbedding.incl_codRestrict ..

theorem same (i j) {X : (𝓕 i).F.Sub ι} {Y} (e : 𝓚.emb i X = 𝓚.emb j Y) : h.compositum.emb i X = h.compositum.emb j Y := Φ.ext (by rwa [incl_emb, incl_emb])

end

variable {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝓗 : Setting L (base n)} {𝓒 : Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E}
  {x : B.Point L n} {y : B.Point L (base n)} {T : Third 𝓖 𝓒 f x} (h : Φ.Has (T.compositum 𝓗 y))

theorem exists_const (j) {ι : Type} [Finite ι] (A : Φ.lin.Sub ι) (m : Φ.consts A) : ∃ C, (Over.factors 𝓖 𝓗 𝓒 j).k C ∧ h.compositum.emb j C = A :=
  (T.exists_const 𝓗 y j _ (Φ.consts_iff.1 m)).imp fun _ => .imp_right fun e => Φ.ext ((h.incl_emb ..).trans e)

theorem share (j) : ∃ a b, 𝓖.isUnits.Agrees (![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] j) a ∧ 𝓒.isUnits.Agrees (T.edge j) b ∧
    ∀ k, h.compositum.emb (some true) (a k).1.graph = h.compositum.emb none (b k).1.graph :=
  let ⟨a, b, p, q, e⟩ := T.share j; ⟨a, b, p, q, fun k => h.same (some true) none (e k)⟩

structure Count where
  R : ∀ j, (Over.factors 𝓖 𝓗 𝓒 j).Ruler
  𝓢 : h.compositum.smallness.Stable late (h.compositum.ruler R)
  dim : 𝓢.D = (2 * frank n : ℕ)
  degree : ∃ c > (0 : ℝ), ((Compositum.numbers _ 𝓢 dim).comap (.single _ (some true))).num = c • 𝓖.numbers.num

instance [Subsingleton (NumberField.InfinitePlace (Fld n))] : Nonempty h.Count := by
  obtain ⟨e, a, b, pos⟩ := exists_cube 𝓖
  obtain ⟨g, edges, pos'⟩ := exists_square 𝓗 rfl
  have s := shares_anomaly 𝓖 𝓗 (σ := h.compositum.emb (some true)) (τ := h.compositum.emb (some false))
    (fun _ z => (same_legs x y z).imp (h.same (some true) (some false)) (h.same (some true) (some false))) (two n)
  obtain ⟨R, big⟩ := Over.exists_rulers h.compositum (some true) e <| by
    rintro (_ | _ | _)
    · exact ⟨_, _, T.big, fun j => ⟨_, by fin_cases j; exacts [a, b], h.share j⟩⟩
    · exact ⟨_, g, pos', fun j => by obtain k | k := edges j <;> rw [k]; exacts [⟨_, a, s.1⟩, ⟨_, b, s.2⟩]⟩
    · exact ⟨_, e, pos, fun j => ⟨_, ⟨j, rfl⟩, _, _, 𝓖.isUnits.agrees_rep _, 𝓖.isUnits.agrees_rep _, fun _ => rfl⟩⟩
  obtain ⟨𝓢⟩ := (h.compositum.isRuler R).nonempty_stable
  obtain ⟨m, eq⟩ := Compositum.exists_nat _ 𝓢
  replace big := big 𝓢 eq
  obtain rfl : m = 2 * frank n := (le_of_vol_pos big).antisymm (Nat.cast_le.1 ((Powers.Shtuka.le_dim (𝓕 := Over.factors 𝓖 𝓗 𝓒)
    (Option.rec T.sharp (Bool.rec 𝓗.isSharp 𝓖.isSharp)) 𝓢 (some true) (h.exists_const _)).trans_eq eq))
  obtain ⟨c, s⟩ := Compositum.exists_num_eq (m := 0) (T := Fin.elim0) _ 𝓢 eq (some true) (Nat.mul_pos two_pos (fieldRank_pos n)) rfl (·.elim0)
  simp only [Fin.prod_univ_zero, mul_one] at s
  replace s : ((Compositum.numbers _ 𝓢 eq).comap (.single _ (some true))).num = c • 𝓖.numbers.num := LinearMap.ext s
  exact ⟨R, 𝓢, eq, c, pos_of_mul_pos_left (big.trans_eq (Lower.vol_of_num s _)) pos.le, s⟩

namespace Count
variable {h} (C : h.Count)

abbrev all := Compositum.numbers _ C.𝓢 C.dim

abbrev numbers : Numbers (Wide n) (2 * frank n) := C.all.comap (Over.exponents 𝓖 𝓗 𝓒 f)

theorem exists_sub_mem (v) : ∃ φ, v - Over.exponents 𝓖 𝓗 𝓒 f φ ∈ Over.trivialUnits C.all := by
  obtain ⟨q, χ, eq⟩ := T.span (v none)
  choose a b p r same using h.share
  refine ⟨((-(v (some true) + ∑ j, q j • ![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] j), -v (some false)), -χ), ?_⟩
  convert sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (q j) <| Over.mem_trivialUnits fun _ =>
    vol_add_shared _ C.𝓢 C.dim (i := some true) (j := none) (p j) (r j) (same j) using 1
  generalize ![anomalyExponent (two n), (anomalyExponent (two n)).exponentFieldMirror] = w
  refine funext ?_
  rintro (_ | _ | _) <;> simp [Over.exponents, ← eq, -Fin.sum_univ_two]

theorem variety (s : Finset (Wide n)) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (g : E →+ Wide n) (X : Variety (Op Φ.consts.lin) E (2 * frank n)),
    ↑s ⊆ Set.range g ∧ X.numbers = C.numbers.comap g := by
  classical
  let _ := ratAlgebra (((Laurent.OpHom.ofFEmb (h.compositum.emb (some true))).comp (Variety.emb (Sht.Ground L n) (Op (Sht (matrices L) n)))).toRingHom.comp (algebraMap ℚ _))
  obtain ⟨M, sub⟩ := Compositum.exists_model _ C.𝓢 C.dim (Nat.mul_pos two_pos (fieldRank_pos n)) (s.image (Over.exponents 𝓖 𝓗 𝓒 f))
  obtain ⟨r, back, same⟩ := Over.exists_retraction (g := Over.exponents 𝓖 𝓗 𝓒 f) (fun _ _ e => Prod.ext (Prod.ext (neg_injective (congrFun e (some true)))
    (neg_injective (congrFun e (some false)))) (T.injective (neg_injective (congrFun e none)))) C.exists_sub_mem
  exact ⟨M.E, _, M.module, r.comp M.f, M.X, fun φ m => (Set.mem_range.1 (sub (Finset.mem_image_of_mem _ m))).imp fun _ e => (congrArg r e).trans (back φ),
    by rw [← JointVariety.comap_comap, same, M.numbers]⟩

variable (n) in
abbrev old : Exponent n →+ Wide n := -(AddMonoidHom.inl (Joint n) (ℕ →₀ ℝ)).comp (.inl ..)

theorem restrict : ∃ c > (0 : ℝ), (C.numbers.comap (old n)).num = c • 𝓖.numbers.num := by
  rw [JointVariety.comap_comap, show (Over.exponents 𝓖 𝓗 𝓒 f).comp (old n) = .single (fun j => (Over.factors 𝓖 𝓗 𝓒 j).E) (some true) from
    AddMonoidHom.ext fun ψ => (congrArg (Over.exponents 𝓖 𝓗 𝓒 f) (by simp)).trans (Over.exponents_left 𝓖 𝓗 𝓒 f ψ)]
  exact C.degree

theorem exists_big : ∃ Q, IsPolytope Q ∧ 0 ≤ Q ∧ 0 < vol C.numbers Q :=
  let ⟨u, _, _, pos⟩ := exists_cube 𝓖; let ⟨_, c0, degree⟩ := C.restrict
  ⟨push (old n) (cube u), (Lower.isPolytope_cube u).comp _, fun _ => Lower.cube_nonneg u _,
    (mul_pos c0 pos).trans_eq ((Lower.vol_of_num degree _).symm.trans (Lower.vol_comap _ _ (Lower.isPolytope_cube u)))⟩

abbrev total : Total 𝓖 𝓗 𝓒 f :=
  have q := C.exists_big.choose_spec
  have hold (j) := Holds.comap (f := Over.exponents 𝓖 𝓗 𝓒 f) q.1 <|
    holds _ C.𝓢 C.dim j (h.exists_const j) (q.1.comp _) (fun _ => q.2.1 _) (q.2.2.trans_eq (Lower.vol_comap _ _ q.1))
  { Ω := Φ.lin, k := Φ.consts, left := h.compositum.emb (some true), right := h.compositum.emb (some false), third := h.compositum.emb none
    algebra := ratAlgebra ((Powers.exists_constHom (h.compositum.const (some true))).choose.comp (algebraMap ℚ (Sht.Ground L n)))
    legs z := (same_legs x y z).imp (h.same (some true) (some false)) (h.same (some true) (some false))
    counter := C.𝓢.counter
    monos := JointVariety.comap (Compositum.monos _ C.𝓢) (Over.exponents 𝓖 𝓗 𝓒 f)
    mono_left {ψ a} h := show (Compositum.monos _ C.𝓢).Mono (Over.exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [Over.exponents_left]; exact Compositum.mono_op _ C.𝓢 (j := some true) ⟨a, h, rfl⟩
    mono_right {ψ a} h := show (Compositum.monos _ C.𝓢).Mono (Over.exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [Over.exponents_right]; exact Compositum.mono_op _ C.𝓢 (j := some false) ⟨a, h, rfl⟩
    mono_third {χ a} h := show (Compositum.monos _ C.𝓢).Mono (Over.exponents 𝓖 𝓗 𝓒 f _) _ by
      rw [Over.exponents_third, map_neg, neg_neg]; exact Compositum.mono_op _ C.𝓢 (j := none) ⟨a, h, rfl⟩
    numbers := C.numbers
    counts := (counts _ C.𝓢 C.dim).comap _
    Q := C.exists_big.choose
    polytope := q.1
    nonneg := q.2.1
    big := (div_pos_iff_of_pos_right (by positivity)).1 q.2.2
    holds_left := hold (some true)
    holds_right := hold (some false)
    holds_third := hold none
    restrict := C.restrict
    null {D} a p z := ⟨a.comp _, fun _ => p _, fun w => by
      rw [Numbers.comap_num, map_mul, Chow.map_of _ (a.comp _)]
      convert Compositum.num_lift_eq_zero _ C.𝓢 C.dim (j := none) z.1 z.2 (fun _ _ => (z.3 _).le) (Chow.map (Over.exponents 𝓖 𝓗 𝓒 f) w) using 4
      exact funext fun G => congrArg D (AddMonoidHom.ext fun χ => congrArg G (Over.exponents_third 𝓖 𝓗 𝓒 f χ))⟩
    variety := C.variety }

end Count
end Has
end Host
end
end FormsAsCovers.Cover.Model
