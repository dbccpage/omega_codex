import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.MixedFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.LineProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SmallSystemsOnRays
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.CommutingTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.ThinTermFractions

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open Grand.Count (sysMap)
open Submodule (span subset_span span_le)
open scoped Pointwise Grand.Volume

theorem under_tensAll {k F ι : Type} [OpField k] [OpField F] [Consts k F] [Serves k F] {A B : ι → Set F} (a : ∀ i, (A i).Finite) (b : ∀ i, (B i).Finite) :
    ∀ l, Under k 0 (tens (tensAll A l) (tensAll B l)) (tensAll (fun i => tens (B i) (A i)) l)
  | [] => under_of_span (forall_tens.2 fun _ (x : _ = _) _ (y : _ = _) => subset_span (show _ = 1 by simp [x, y]))
  | i :: l => (under_middle (finite_tensAll a l) (a i) (finite_tensAll b l) (b i)).left (((under_tensAll a b l).tens (under_comm (a i) (b i))).mono (add_zero 0).le)

structure Port {d : ℕ} (W : Source d) (j : W.J) (p : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω) where
  exp : p.1.E →+ W.E
  proj : W.E →+ p.1.E
  inv (φ) : proj (exp φ) = φ
  same (ψ) : exp (proj ψ) = Pi.single j (ψ j)
  mono (φ) : W.monos.Mono (exp φ) fun n => ofFEmb p.2 (Volume.ofMap (p.1.u φ n).rep.1)
  rows {δ R} : Variety.Cover.Tiny (W.𝓕 j).H δ R → ∃ S, Variety.Cover.Tiny p.1.H δ S ∧ ofFEmb p.2 '' S = W.𝓚.op j '' R
  tiny {δ R} : 0 ≤ δ → Variety.Cover.Tiny p.1.H (δ / 2) R → W.𝓚.smallness.TinySet δ (ofFEmb p.2 '' R)

theorem Port.zero {d : ℕ} {W : Source d} {j p} (h : Port W j p) {ψ : W.E} (z : ψ j = 0) : h.proj ψ = 0 := by rw [← h.inv (h.proj ψ), h.same, z]; simp

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {P P' ι : Type} [Fintype ι] [Limit.Divisors P'] {d : ℕ} {δ : ℝ} {l : List ι}

local notation "𝕊" => Op (Sht (matrices L) n)

section
variable {W : Source d} (H : W.Fibres 𝓖 ι)

def port (i : ι) : Port W (H.index i) ⟨𝓖.factor, H.emb i⟩ := H.eq i ▸
  ⟨(W.has _).exp, Pi.evalAddMonoidHom _ (H.index i), fun _ => Pi.single_eq_same .., fun _ => rfl, (W.has _).mono, fun h => ⟨_, h, rfl⟩,
    fun z h => (W.𝓚.tinySet_op z h).subset (subset_insert ..)⟩

variable (once : l.Nodup) (all : ∀ i, i ∈ l)
include once all

theorem exists_factors (pos : 0 < δ) : ∃ η > 0, ∀ M, W.𝓚.smallness.TinySet η M → ∃ B ⊆ range (ofFEmb H.hom.emb), B.Finite ∧ ∃ R : ι → Set 𝕊,
    (∀ i, Variety.Cover.Tiny 𝓖.factor.H δ (R i)) ∧ Under W.K δ M (tens B (tensAll (fun i => ofFEmb (H.emb i) '' R i) l)) := by
  classical
  refine (Powers.exists_frac (𝓕 := W.𝓕) pos).imp fun η => .imp_right fun h M t => ?_
  lift M to Finset (Op W.Ω) using t.finite
  obtain ⟨N, small, frac⟩ := h W.𝓚 M t
  have (j : W.J) : ∃ T, Variety.Cover.Tiny (W.𝓕 j).H δ T ∧ Variety.Cover.Row W.k (sysMap (W.𝓚.emb j) (N j)) (W.𝓚.op j '' T) :=
    let ⟨A, ⟨_, Q, q, r⟩, o, _⟩ := Powers.Fraction.exists_row (small j).1 ∅
    ⟨A, ⟨_, _, ⟨Q, A, q, r, o, rfl⟩, le_rfl, small j⟩, row_op _ ⟨Q, A, q, r, o, rfl⟩⟩
  choose T tiny row using this
  choose R tiny same using fun i => (port H i).rows (tiny _)
  let X (j) := sysMap (W.𝓚.emb j) (N j)
  have top (l : List ι) : Variety.Cover.Row W.k (l.map (X <| H.index ·)).prod (tensAll (fun i => ofFEmb (H.emb i) '' R i) l) :=
    l.rec .one fun i l ih => by rw [List.map_cons, List.prod_cons, mul_comm]; exact ih.tens ((congrArg (Variety.Cover.Row W.k _) (same i)).mpr (row _))
  obtain ⟨B, sub, low⟩ := Finset.prod_induction (s := (Finset.univ.map H.index)ᶜ) X (fun X => ∃ B ⊆ range (ofFEmb H.hom.emb), Variety.Cover.Row W.k X B)
    (fun _ _ ⟨_, a, r⟩ ⟨_, b, s⟩ => ⟨_, tens_subset.2 fun _ i _ j => by
      obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (a i) (b j); exact ⟨ev x * od y, by rw [map_mul, hom_ev, map_odd₂]⟩, r.tens s⟩) ⟨_, one_subset.2 ⟨1, map_one _⟩, .one⟩
    fun j m => ⟨_, (image_subset_range ..).trans (range_mono (H.lower j (by simpa using m))), row j⟩
  obtain ⟨Q, A, k, r, one, e⟩ := low.tens (top l)
  rw [← List.prod_toFinset _ once, Finset.eq_univ_of_forall (List.mem_toFinset.2 <| all ·), ← Finset.prod_map, Finset.prod_compl_mul_prod, ← W.𝓚.prod_apply] at r
  exact ⟨B, sub, let ⟨_, A, _, _, _, e⟩ := low; e ▸ A.finite_toSet, R, tiny, e ▸ under_of_frac (frac A ⟨Q, A, k, r, one, rfl⟩)⟩

def lowest (ψ : W.E) : W.E := ψ - ∑ i, (port H i).exp ((port H i).proj ψ)

omit once all in
theorem lowest_index (ψ i) : lowest H ψ (H.index i) = 0 := by
  rw [lowest, Finset.sum_congr rfl fun i _ => (port H i).same ψ, Pi.sub_apply, Finset.sum_apply]
  rw [Fintype.sum_eq_single i fun j h => Pi.single_eq_of_ne' (H.index.injective.ne h) _, Pi.single_eq_same, sub_self]

set_option maxHeartbeats 800000 in
theorem exists_thin [NeZero d] (pos : 0 < δ) : ∃ η > 0, ∀ {t} {E : Submodule ℚ (Exponent n)} (s : Finset E), W.Thin η t → (∀ p ∈ t, ∀ i, ∃ φ ∈ s, φ.1 = (port H i).proj p.1) → ∀ᶠ j in late,
    ∃ R : ι → Set 𝕊, (∀ i, Variety.Cover.Tiny 𝓖.factor.H δ (R i)) ∧ ∃ B ⊆ (fun p => W.x (lowest H p.1)) '' t * range ((emb _ W.F).comp (ofFEmb H.hom.emb)), B.Finite ∧
      Under W.K δ (term W.x '' t) (tens B (tensAll (fun i => thin 𝓖 (H.f i) (W.x <| (port H i).exp ·.1) j (s : Set E) (R i)) l)) := by
  classical
  obtain ⟨η, z, factors⟩ := exists_factors H once all (half_pos pos)
  have p := lt_min z (half_pos pos)
  have base (ψ : W.E) : ∃ a : ℕ → _, W.monos.Mono (-lowest H ψ) (ofFEmb H.hom.emb <| a ·) := Finset.univ_sum_single (-lowest H ψ) ▸
    Finset.sum_induction _ (fun ψ => ∃ a : ℕ → _, W.monos.Mono ψ (ofFEmb H.hom.emb <| a ·)) (fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨fun j => ev (a j) * od (b j), by
      simpa only [map_mul, hom_ev, map_odd₂] using! W.monos.mul (W.monos.copy x _) (W.monos.copy y _)⟩) ⟨1, by simpa using! W.monos.one⟩ fun j _ => by
      by_cases m : j ∈ range H.index
      · obtain ⟨i, rfl⟩ := m; exact ⟨1, by simpa [lowest_index] using! W.monos.one⟩
      choose a e using range_subset_iff.1 (range_mono (H.lower j m))
      exact ⟨fun n => a (Volume.ofMap ((W.𝓕 j).u ((-lowest H ψ) j) n).rep.1), by simpa only [e] using! (W.has j).mono _⟩
  choose b base using base
  let word (l : List ι) (ψ j) := l.foldr (fun i a => ev a * od (ofFEmb (H.emb i) (unit 𝓖 (-(port H i).proj ψ) j))) 1
  have sum (ψ) : lowest H ψ + (l.map fun i => (port H i).exp ((port H i).proj ψ)).sum = ψ := by
    rw [← List.sum_toFinset _ once, Finset.eq_univ_of_forall (List.mem_toFinset.2 <| all ·)]; exact sub_add_cancel ..
  have each (i φ) : W.monos.Mono ((port H i).exp φ) (ofFEmb (H.emb i) <| unit 𝓖 φ ·) := by
    unfold unit; split_ifs with h; exacts [by simpa [h] using! W.monos.one, (port H i).mono φ]
  have mono (ψ) (l : List ι) : W.monos.Mono (-(l.map fun i => (port H i).exp ((port H i).proj ψ)).sum) (word l ψ) := l.rec (by simpa using! W.monos.one) fun i l ih => by
    rw [List.map_cons, List.sum_cons, neg_add_rev, ← map_neg]; exact W.monos.mul (W.monos.copy ih _) (W.monos.copy (each ..) _)
  refine ⟨_, div_pos p three_pos, fun {t E} s small mem => (eventually_terms W p small (u := fun ψ j => ev (ofFEmb H.hom.emb (b ψ j)) * od (word l ψ j)) fun ψ => by
    convert! W.monos.mul (W.monos.copy (base ψ) _) (W.monos.copy (mono ψ l) _) using 1; rw [← neg_add, sum]).mono fun j ⟨M, tiny, under⟩ => ?_⟩
  obtain ⟨B, sub, fin, R, tiny, rows⟩ := factors M (tiny.mono (min_le_left ..))
  replace rows := rows.map (K := W.K) (emb _ W.F).toRingHom fun a => ⟨a, (W.scalars.adjoins.1 a).symm⟩
  simp only [coe_toRingHom, image_tens, image_tensAll, image_image] at rows
  have mul (ψ χ a b) : W.x (ψ + χ) * emb (Op W.Ω) W.F (ev a * od b) = ev (W.x ψ * emb _ W.F a) * od (W.x χ * emb _ W.F b) := by
    rw [map_mul, map_mul, map_mul, hom_ev, map_odd₂, show ev (W.x ψ) = _ from W.scalars.scalar .., show od (W.x χ) = _ from W.scalars.scalar .., W.x.map_add_eq_mul]
    exact (Apart.of_fixed (W.scalars.scalar · χ)).commute.mul_mul_mul_comm ..
  let Q (i) := (fun ψ : E => W.x ((port H i).exp ψ.1) * H.f i (unit 𝓖 (-ψ : E) j)) '' s
  have inside (p) (m : p ∈ t) (l : List ι) : W.x (l.map fun i => (port H i).exp ((port H i).proj p.1)).sum * emb _ W.F (word l p.1 j) ∈ tensAll Q l :=
    l.rec (by simp [word, tensAll]) fun i l ih => by
      obtain ⟨φ, k, e⟩ := mem p m i
      rw [List.map_cons, List.sum_cons, add_comm]
      exact mem_of_eq_of_mem (mul ..) (mul_mem_tens ih ⟨φ, k, by rw [← e]; rfl⟩)
  have fQ (i) : (Q i).Finite := s.finite_toSet.image _
  have fR (i) := (finite_tiny (tiny i)).image (H.f i)
  have f₁ := small.1.image fun p => W.x (lowest H p.1) * emb _ W.F (ofFEmb H.hom.emb (b p.1 j))
  refine ⟨R, fun i => (tiny i).weaken (half_le_self pos.le), _, ?_, finite_tens f₁ (fin.image (emb _ W.F)), ((under.trans ((under_of_span (forall_mem_image.2 fun p m =>
    subset_span (mem_of_eq_of_mem (s := tens ((fun p : W.Term => W.x (lowest H p.1) * emb _ W.F (ofFEmb H.hom.emb (b p.1 j))) '' t) (tensAll Q l))
      (.trans (by rw [sum]) (mul ..)) (mul_mem_tens ⟨p, m, rfl⟩ (inside p m l))))).tens rows)).trans
      ((under_middle f₁ (finite_tensAll fQ l) (fin.image _) (finite_tensAll fR l)).left ((under_of_span subset_span).tens (under_tensAll fQ fR l)))).mono
        (by linarith [min_le_right η (δ / 2)])⟩
  refine tens_subset.2 (forall_mem_image.2 fun p m => forall_mem_image.2 fun _ i => ?_)
  obtain ⟨a, rfl⟩ := sub i
  exact ⟨_, ⟨p, m, rfl⟩, _, ⟨ev (b p.1 j) * od a, rfl⟩, by simpa [hom_ev, map_odd₂] using mul (lowest H p.1) 0 (ofFEmb H.hom.emb (b p.1 j)) (ofFEmb H.hom.emb a)⟩

end

variable {X : Summit.Model P' d} (B : Fibred 𝓖 X ι)

structure Outline where
  E : Submodule ℚ (Exponent n)
  𝓡 : Set (Set 𝕊)
  count : Countable E ∧ Countable 𝓡
  x : ι → AddChar E X.F
  scalar (i) (g : Laurent.Sym) (ψ) : g • x i ψ = x i ψ
  add (a b) : B.T.z (a + b) = B.T.z a * B.T.z b
  p : ι → B.T.E →+ E
  weight (j ψ) : ∃ w, (p j w = ψ ∧ ∀ i ≠ j, p i w = 0) ∧ ∃ a ∈ range (emb B.L X.F), x j ψ = B.T.z w * a
  low : Set X.F
  light : ∀ b ∈ low, (∀ g : Laurent.Sym, g • b = b) ∧ ∃ w, (∀ i, p i w = 0) ∧ ∃ a ∈ range (emb B.L X.F), b = B.T.z w * a
  splits {l : List ι} {δ : ℝ} : l.Nodup → (∀ i, i ∈ l) → 0 < δ → ∀ᶠ N in X.systems 0, ∃ s : Finset E, ∀ᶠ j in late, ∃ M ⊆ low * range (emb B.Ω X.F), M.Finite ∧ ∃ R : ι → Set 𝕊,
    (∀ i, R i ∈ 𝓡 ∧ Variety.Cover.Tiny 𝓖.factor.H δ (R i)) ∧ Under X.k δ N (tens M (tensAll (fun i => thin 𝓖 (B.T.f i) (x i) j s (R i)) l))

namespace Outline
variable {B} (G : Outline B)

abbrev gens (i : ι) : Set X.F := (range (emb B.L X.F) ∪ ⋃ j, range (B.T.f j)) ∪ B.T.z '' {w | G.p i w = 0}

abbrev shape : Shape ι X 𝓖 := { G with
  f := B.T.f
  below := B.below
  base := G.low * range (emb B.Ω X.F)
  rest i := (field (G.gens i)).toSubmonoid
  copy i J _ m := copy_mem_field (s := G.gens i) (by
    rintro g _ ((⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, a, rfl⟩) | ⟨w, m, rfl⟩)
    exacts [.inl (.inl ⟨g • a, map_smul ..⟩), .inl (.inr (mem_iUnion.2 ⟨j, g • a, map_smul ..⟩)), .inr ⟨w, m, (B.T.scalar ..).symm⟩]) _ m
  le i :=
    have mem {w b} (z : G.p i w = 0) : (∃ a ∈ range (emb B.L X.F), b = B.T.z w * a) → b ∈ field (G.gens i) := fun ⟨_, m, e⟩ =>
      e ▸ mul_mem (subset_field _ (.inr ⟨w, z, rfl⟩)) (subset_field _ (.inl (.inl m)))
    ⟨mul_subset_iff.2 fun b m _ k => let ⟨_, z, h⟩ := (G.light b m).2; (field _).mul_mem (mem (z i) h) (subset_field _ (.inl (.inl (B.le k)))),
      fun j => ⟨fun _ m => subset_field _ (.inl (.inr (mem_iUnion_of_mem j m))), fun h => range_subset_iff.2 fun ψ => let ⟨_, z, k⟩ := G.weight j ψ; mem (z.2 i h.symm) k⟩⟩
  twists i c := by
    obtain ⟨j, lift⟩ := Variety.exists_lift (emb B.L X.F) ((B.T.f i).comp (emb _ 𝕊)) (B.T.legs i)
    obtain ⟨θ, old, new⟩ := B.T.exists_twist G.add (j.toRingHom.toMonoidHom.compAddChar (c.compAddMonoidHom (G.p i)))
    refine ⟨θ, fun a m => field_le (isSub_eq θ ev) (union_subset (fun a m => old a (subset_field _ m)) (image_subset_iff.2 fun w (z : _ = _) =>
      (new w).trans (.trans (by simp [z]) (B.T.scalar ..).symm))) m, fun ψ => ?_⟩
    obtain ⟨w, ⟨rfl, -⟩, a, m, e⟩ := G.weight i ψ
    conv_rhs => rw [← show ev (G.x i _) = _ from G.scalar ..]
    rw [e, map_mul, map_mul, new, old a (subset_field _ (.inl m)), show ev (B.T.z w) = _ from B.T.scalar .., ← (commute_evenEmbedding_oddEmbedding ..).right_comm]
    exact congrArg (_ * od ·) (lift _) }

abbrev line [NeZero d] : Outline B.line := { G with
  x i := (up X).toRingHom.toMonoidHom.compAddChar (G.x i)
  scalar i g ψ := (map_smul (up X) ..).symm.trans (congrArg _ (G.scalar ..))
  add a b := (congrArg (up X) (G.add a b)).trans (map_mul ..)
  weight j ψ := (G.weight j ψ).imp fun _ => .imp_right fun ⟨_, m, e⟩ => ⟨_, B.mem_range_emb_large m, (congrArg (up X) e).trans (map_mul ..)⟩
  low := up X '' G.low
  light := forall_mem_image.2 fun b m => (G.light b m).imp (fun h g => (map_smul (up X) ..).symm.trans (congrArg _ (h g))) <|
    .imp fun _ => .imp_right fun ⟨_, m, e⟩ => ⟨_, B.mem_range_emb_large m, (congrArg (up X) e).trans (map_mul ..)⟩
  splits {l δ} once all pos := (eventually_powers X (G.splits once all (half_pos pos)) (half_pos pos)).mono fun N ⟨V, ⟨s, h⟩, A, powers, sys, first⟩ =>
    ⟨s, h.mono fun j ⟨M, sub, fin, R, tiny, second⟩ => by
      replace second := second.map (k := X.k) (K := X.line.k) (up X).toRingHom fun a => ⟨_, (X.toLine.change.const a).symm⟩
      simp only [coe_toRingHom, image_tens, image_tensAll, thin, image_image, map_mul] at second
      obtain ⟨g, e⟩ := exists_assoc
      refine ⟨_, tens_subset.2 fun _ a => forall_mem_image.2 fun _ b => ?_, finite_tens sys.1 (fin.image (up X)), R, fun i => (tiny i).imp_right (.weaken (half_le_self pos.le)),
        ((first.trans ((under_of_span subset_span).tens second)).mono (by linarith)).right (under_copy (finite_tens sys.1 (finite_tens (fin.image _)
          (finite_tensAll (fun i => finite_tens ((finite_tiny (tiny i).2).image _) (toFinite _)) l))).countable g⁻¹ (forall_tens.2 fun a i => forall_tens.2 fun b j c k =>
            mem_of_eq_of_mem (inv_smul_eq_iff.2 (by simp only [map_mul, smul_mul', e, mul_assoc])) (mul_mem_tens (mul_mem_tens i j) k)))⟩
      obtain ⟨⟨q, rfl⟩, m, i, _, ⟨a, rfl⟩, rfl⟩ := And.intro (powers a) (sub b)
      have fix (g : Laurent.Sym) := (map_smul (up X) ..).symm.trans (congrArg _ ((G.light m i).1 g))
      obtain ⟨⟨x, left⟩, y, right⟩ : (∃ x, emb B.line.Ω X.line.F x = new X q) ∧ ∃ y, emb B.line.Ω X.line.F y = up X (emb B.Ω X.F a) := ⟨⟨_, B.line_new q⟩, _, B.emb_lineBase_eq_line_inclusion a⟩
      refine ⟨_, ⟨m, i, rfl⟩, _, ⟨ev x * od y, rfl⟩, ?_⟩
      change _ * emb B.line.Ω X.line.F _ = _ * od (up X (_ * _))
      rw [map_mul, map_mul, map_mul, hom_ev, map_odd₂, show od (up X m) = _ from fix _, (Apart.of_fixed fix).commute.left_comm]
      rw [left, right]⟩ }

end Outline

section
variable [FormsAsCovers.Graph.Meets d P] {W : Counted P} (H : W.Fibres 𝓖 ι) {C : H.base.Small} {A : W.Atlas}

abbrev exponents (A : W.Atlas) : Submodule ℚ W.E := ⨆ m, (A.piece m).V

def IsEven (A : W.Atlas) : Prop := ∀ i j, exponents A ≤ (exponents A).comap ((port H i).exp.comp (port H j).proj).toRatLinearMap

theorem eventually_isEven : ∀ᶠ A in W.models, IsEven H A := eventually_all.2 fun i => eventually_all.2 fun j =>
  (Counted.CountableUnitData.eventually ⟨fun B => range fun ψ : B.V => (port H i).exp ((port H j).proj ψ), ∅, fun _ => ∅, by simp [countable_range]⟩).mono fun _ h =>
    iSup_le fun m ψ k => let ⟨n, e⟩ := h.units m _ ⟨⟨ψ, k⟩, rfl⟩; Submodule.mem_iSup_of_mem n e

variable {H}

set_option maxHeartbeats 800000 in
theorem IsEven.exists_outline [Nonempty ι] (even : IsEven H A) (base : ∀ φ i, H.hom.exp φ (H.index i) = 0)
    (good : Counted.IsGood P' H C A) (Y : A.Places P') (S : Counted.Split H C A) :
    ∃ G : Outline (good.fibred Y S), (∀ φ, φ ∈ G.E ↔ ∀ i, (port H i).exp φ ∈ exponents A) ∧ (∀ i φ, G.x i φ = W.x ((port H i).exp φ.1)) ∧
      G.low = W.x '' {ψ ∈ exponents A | ∀ i, ψ (H.index i) = 0} := by
  classical
  obtain ⟨E, mem⟩ : ∃ E : Submodule ℚ (Exponent n), ∀ φ, φ ∈ E ↔ ∀ i, (port H i).exp φ ∈ exponents A :=
    ⟨⨅ i, (exponents A).comap (port H i).exp.toRatLinearMap, fun _ => Submodule.mem_iInf _⟩
  obtain ⟨r, inv⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  have few : (exponents A : Set W.E).Countable := Set.Countable.mono (show exponents A ≤ span ℚ (range fun p : Σ m, (A.piece m).V => p.2.1) from
    iSup_le fun m ψ k => subset_span ⟨⟨m, ψ, k⟩, rfl⟩)
    (inferInstance : Countable (span ℚ (range fun p : Σ m, (A.piece m).V => p.2.1)))
  have count : Countable E := let i : ι := Classical.arbitrary _
    (few.preimage (Function.LeftInverse.injective (port H i).inv)).mono fun φ k => (mem φ).1 k i
  have proj (i) {ψ} (m : ψ ∈ exponents A) : (port H i).proj (S.σ (S.π ψ)) = (port H i).proj ψ := by
    obtain ⟨φ, -, e⟩ := (show exponents A ≤ (Counted.lower H C).comap (AddMonoidHom.id W.E - S.σ.comp S.π : W.E →+ W.E).toRatLinearMap from iSup_le S.sub) m
    exact (sub_eq_zero.1 ((map_sub ..).symm.trans ((congrArg _ e.symm).trans ((port H i).zero (base φ i))))).symm
  have split (ψ) : ∃ a ∈ range (emb S.B W.F), W.x ψ = W.x (S.σ (S.π ψ)) * a := ⟨_, S.x_mem (by simp [S.inv]), S.x_eq ψ⟩
  let Good (t : Set W.Term) (q : Finset E × ℕ × ℚ × List ι) (R : ι → Set 𝕊) := (∀ i, Variety.Cover.Tiny 𝓖.factor.H q.2.2.1 (R i)) ∧
    ∃ B ⊆ (fun p => W.x (lowest H p.1)) '' t * range ((emb _ W.F).comp (ofFEmb H.hom.emb)), B.Finite ∧
      Under W.K q.2.2.1 (term W.x '' t) (tens B (tensAll (fun i => thin 𝓖 (H.f i) (W.x <| (port H i).exp ·.1) q.2.1 (q.1 : Set E) (R i)) q.2.2.2))
  have this (m : ℕ) : Countable {t | t.Finite ∧ t ⊆ Counted.padTerms (A.piece m)} := (countable_ofPred_finite_subset (Counted.countable_padTerms (A.piece m))).to_subtype
  refine ⟨⟨E, range fun p : (Σ m, {t | t.Finite ∧ t ⊆ Counted.padTerms (A.piece m)}) × _ × ι => Classical.epsilon (Good p.1.2 p.2.1) p.2.2, ⟨count, countable_range _⟩,
    fun i => W.x.compAddMonoidHom ((port H i).exp.comp E.subtype.toAddMonoidHom), fun _ _ _ => W.scalars.scalar .., fun _ _ => (congrArg W.x (map_add ..)).trans (W.x.map_add_eq_mul ..),
    fun i => r.toAddMonoidHom.comp ((port H i).proj.comp S.σ), fun j ψ => ⟨_, ⟨?_, fun i h => ?_⟩, split _⟩, _, forall_mem_image.2 fun ψ m =>
      ⟨fun _ => W.scalars.scalar .., _, fun i => (congrArg r ((proj i m.1).trans ((port H i).zero (m.2 i)))).trans r.map_zero, split _⟩, fun {l δ} once all pos => ?_⟩, mem, fun _ _ => rfl, rfl⟩
  · exact (congrArg r ((proj j ((mem _).1 ψ.2 j)).trans ((port H j).inv _))).trans congr($inv ψ)
  · exact (congrArg r ((proj i ((mem _).1 ψ.2 j)).trans ((port H i).zero (by rw [← (port H j).inv ψ.1, Port.same, Pi.single_eq_of_ne (H.index.injective.ne h)])))).trans r.map_zero
  obtain ⟨q, z, half⟩ := exists_rat_btwn (half_pos pos)
  obtain ⟨η, p, terms⟩ := exists_thin H once all z
  refine (Counted.eventually_thin Y (lt_min p z)).mono fun N ⟨m, t, sub, small, under⟩ => ?_
  have := small.1.fintype
  have inside {p} (k : p ∈ t) : p.1 ∈ exponents A := Submodule.mem_iSup_of_mem m (sub k).1
  let s := Finset.univ.image fun p : t × ι => (⟨(port H p.2).proj p.1.1.1, (mem _).2 (even · p.2 (inside p.1.2))⟩ : E)
  refine ⟨s, (terms s ⟨small.1, small.2.mono fun _ h => h.mono (min_le_left ..)⟩ fun p k i => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨p, k⟩, i)), rfl⟩).mono fun j h => ?_⟩
  obtain ⟨tiny, B, le, fin, h⟩ := Classical.epsilon_spec (p := Good t (s, j, q, l)) h
  exact ⟨B, le.trans (mul_subset_mul (image_subset_iff.2 fun p k => ⟨_, ⟨sub_mem (inside k) (sum_mem fun i _ => even i i (inside k)), lowest_index H _⟩, rfl⟩)
    (range_subset_iff.2 fun a => ⟨_, C.emb_compatibility _ a⟩)), fin, _, fun i => ⟨⟨(⟨m, t, small.1, sub⟩, (s, j, q, l), i), rfl⟩, (tiny i).weaken (by dsimp only; linarith)⟩,
      (under.trans h).mono (by dsimp only; linarith [min_le_right η q])⟩

end
end FormsAsCovers.Summit.Far.Halves.Kept
