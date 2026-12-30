import Gln.GaussianModel.AllRanks.Weight.Sections.ResultantOrders
import Gln.GaussianModel.AllRanks.Theta.RatioDivisor
import Gln.GaussianModel.AllRanks.Line.PointAtInfinity
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Sheaf Filter Topology MeasureTheory Sections

variable {Ω : Lin} {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ψ ψ' β : Profile G} {x₀ : P} {ε : ℝ} {q : Auto Ω} {B K K' N : Ω.Sub Unit}

namespace Sections

def quotientRel (N B K K' : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) := (link N K' K).relComp (link B K K') ⊔ link ⊥ N N

@[simp] theorem map_quotientRel {Ω' : Lin} (φ : Hom Ω Ω') : φ (quotientRel N B K K') = quotientRel (φ N) (φ B) (φ K) (φ K') := by simp [quotientRel, link]

theorem le_preimage_quotientRel (e : K ⊔ N = ⊤) : K ⊓ (K' ⊔ B) ⊔ N ≤ (quotientRel N B K K').relPreimage (K' ⊓ (K ⊔ B) ⊔ N) := by
  refine sup_le (le_trans (fun x ⟨k, m⟩ => ?_) (relPreimage_mono le_sup_left le_rfl))
    (le_trans (fun x m => mem_relPreimage.2 ⟨x, m, by simpa⟩) (relPreimage_mono le_sup_right le_sup_right))
  obtain ⟨y, k', b, i, rfl⟩ := Lin.Sub.mem_sup.1 m
  obtain ⟨z, j, n, l, rfl⟩ := Lin.Sub.mem_sup.1 (show y ∈ K ⊔ N by simp [e])
  exact mem_relPreimage.2 ⟨z, Lin.Sub.mem_sup.2 ⟨z + n, ⟨k', Lin.Sub.mem_sup.2 ⟨_, k, -b, neg_mem i, by simp⟩⟩, -n, neg_mem l, by simp⟩,
    rel_relComp.2 ⟨z + n, rel_link.2 ⟨⟨k, k'⟩, by simpa⟩, rel_link.2 ⟨⟨k', j⟩, by simpa⟩⟩⟩

variable [World Ω] [Sheaves Ω] {I I' J : Ω.Sheaf Unit} {R S : Ω.Sub (Unit ⊕ Unit)} {U U' : Set Site} {g : ℕ → Equiv.Perm Site} {V V' Z Z' : Ω.Div}

def Sends (R : Ω.Sub (Unit ⊕ Unit)) (I J : Ω.Sheaf Unit) : Prop := Bdl R ∧ I ≤ (sheaf R).relPreimage J

theorem Sends.comp (k : Sends S I J) (h : Sends R I' I) : Sends (S.relComp R) I' J :=
  ⟨Class.relComp _ k.1 h.1, (h.2.trans (relPreimage_mono le_rfl k.2)).trans <| (relPreimage_relComp ..).ge.trans <|
    relPreimage_mono (le_sheaf (Class.relComp _ k.1 h.1) (by simp [sat_sheaf h.1, sat_sheaf k.1])) le_rfl⟩

theorem Sends.copy (h : Sends R I J) (g) : Sends (perm g R) (move g I) (move g J) :=
  ⟨by simpa using h.1, by simpa only [← move_sheaf, ← Hom.map_relPreimage, move_le_move] using h.2⟩

theorem Sends.mul (h : Sends R I' I) (o : On U R) (i : Lies U I) (j : Lies U' J) (d : Disjoint U' U) : Sends R (J * I') (J * I) := by
  have a {ι : Type} [Finite ι] {F : Ω.Sheaf ι} (f : Lies U F) := Lies.apart j f d
  have r := lies_sheaf o
  refine ⟨h.1, (smul_le_smul_right (a (Class.relPreimage _ r i)) h.2).trans ?_⟩
  rw [relPreimage, smul_map _ (a (Class.inf _ (Class.comap _ i) r)), (a (Class.comap _ i)).smul_inf (a r), smul_comap _ (a i)]
  exact Lin.Sub.map_mono _ (inf_le_inf inf_le_left (Sheaf.smul_le_self ..))

theorem Sends.pow (h : Sends q.1.graph I' I) (d : Spaced U g) (o : On U q.1.graph) (i : Lies U I) (i' : Lies U I') (n : ℕ) :
    ∃ a : Auto Ω, matrixClass a = matrixClass q ^ n ∧ On (upTo g U n) a.1.graph ∧ Sends a.1.graph (power g I' n) (power g I n) := by
  induction n with
  | zero =>
    refine ⟨1, by simp, Auto.one_mem _, Auto.one_mem _, ?_⟩
    rw [Auto.graph_one, relOfMat, sheaf_ker, ← relOfMat]; simp
  | succ n ih =>
    obtain ⟨a, e, oa, s⟩ := ih
    have ob : On (g n '' U) (Auto.copy (g n) q).1.graph := by rw [Auto.graph_copy]; exact On.image o _
    refine ⟨a * Auto.copy (g n) q, by rw [matrixClass_mul_of_indep (On.indep oa ob (d.upTo n)), matrixClass_copy, e, pow_succ],
      Auto.mul_mem (On.mono oa (Set.iUnion₂_subset fun _ l => subset_upTo (by omega))) (On.mono ob (subset_upTo (by omega))), ?_⟩
    have u := s.mul oa (lies_power i g n) (Lies.image i (g n)) (d.upTo n).symm
    rw [mul_comm _ (power ..), mul_comm _ (power ..)] at u
    rw [Auto.graph_mul, Auto.graph_copy, power_succ, power_succ]
    exact u.comp ((h.copy _).mul (On.image o _) (Lies.image i _) (lies_power i' g n) (d.upTo n))

theorem Sends.height_le (h : Sends q.1.graph I' I) (s : sat I' = ⊤) :
    height (sheaf q.1.graph ⊓ (ideal V').prod (ideal V)) ≤ height I' + len I' (ideal V') + len I (ideal V) := by
  let F := sheaf q.1.graph ⊓ I'.prod I
  have f : F.map .fst = I' := (Lin.Sub.map_le_iff.2 (inf_le_right.trans inf_le_left)).antisymm fun x m =>
    let ⟨y, n, r⟩ := mem_relPreimage.1 (h.2 m); mem_map_fst.2 ⟨y, rel_inf.2 ⟨r, rel_prod.2 ⟨m, n⟩⟩⟩
  have l : sat F ≤ q.1.graph := (le_sheaf_iff h.1).1 inf_le_left
  have e : sat F = q.1.graph := eq_of_le_of_rk_le l <| by
    rw [Theta.rk_graphIso q.graphIso, ← s, ← f, Hom.map_map]; exact rk_map_le ..
  have t : height I' = height F := f ▸ height_map_eq fun x m z => by
    have k : q.1.graph ⊓ ker .fst = ⊥ := rk_eq_zero.1 <| by
      linarith [rk_exact .fst q.1.graph, Theta.rk_graphIso q.graphIso, congrArg rk q.graphIso.source]
    have u := sheaf_inf h.1 (show Bdl (ker .fst) by in_class)
    rw [k, sheaf_bot, sheaf_ker] at u
    simpa using u.ge ⟨m.1, by simpa using z⟩
  have a := height_anti (inf_le_inf_right ((ideal V').prod (ideal V)) (inf_le_left : F ≤ _)) (by rw [Hom.map_inf, Hom.map_inf sat F, e, sat_sheaf h.1])
  have b : len F ((ideal V').prod (ideal V)) ≤ _ := len_inf_le (by simp [sat_ideal]) (by simp [sat_ideal])
  rw [← len_map, ← len_map, f, len_eq] at b
  linarith [len_mono (Lin.Sub.map_le_iff.2 (inf_le_right.trans inf_le_right) : F.map .snd ≤ I) (le_refl (ideal V)) (by simp [sat_ideal])]

variable [Places Ω]

structure HasMean (I : Ω.Sheaf Unit) (V Z : Ω.Div) (ε : ℝ) : Prop where
  nonneg : 0 ≤ Z
  bound : len (ideal Z) I ≤ ε
  sat : sat I = ⊤
  height : height I ≤ ddeg V
  le : ∀ᵐ p : Ω.Place, Places.order V p ≤ Places.locLen I p

open Maass.Reduction.Valuation in
theorem HasMean.restrict (h : HasMean J V Z ε) (k : Neutral K) (n : Neutral N) (c : IsCompl K N) (e : sheaf K ⊔ J = ⊤) : 
    HasMean (sheaf K ⊓ J ⊔ sheaf N) V Z ε := by
  have s : Sheaf.sat (sheaf K ⊓ J ⊔ sheaf N) = ⊤ := by simp [h.sat, sat_sheaf k.1, sat_sheaf n.1, c.sup_eq_top]
  have a : sheaf K ⊔ (sheaf K ⊓ J ⊔ sheaf N) = sheaf K ⊔ J := by rw [← sup_assoc, sup_inf_self, ← sheaf_sup k n, c.sup_eq_top, e, sheaf_top]
  have b : sheaf K ⊓ (sheaf K ⊓ J ⊔ sheaf N) = sheaf K ⊓ J := by
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, ← sheaf_inf n.1 k.1, c.symm.inf_eq_bot]; simp
  refine ⟨h.nonneg, ?_, s, ?_, ?_⟩
  · rw [← Sheaf.mul_top (ideal Z), ← sheaf_top, ← c.sup_eq_top, sheaf_sup k n, Apart.mul_sup .ideal_left .ideal_left, mul_sheaf .ideal_left, mul_sheaf .ideal_left,
      inf_comm _ J]
    grw [len_sup_sup (by simp [h.sat]) (by simp), len_of_le (G := sheaf N) inf_le_right, len_inf_right (by simp [h.sat]), h.bound, add_zero]
  · have u := height_sup_add_inf (sheaf K) (sheaf K ⊓ J ⊔ sheaf N)
    rw [a, b, height_sup_add_inf] at u; linarith [h.height]
  · filter_upwards [h.le, locLen_sup_add_inf (F := sheaf K) (le_top.trans s.ge), locLen_sup_add_inf (F := sheaf K) (le_top.trans h.sat.ge)] with p _ u _
    rw [a, b] at u; linarith

variable [IsRich Ω] {C : Maass.Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P}

theorem Sends.hasDiv {b : ℝ} (h : Sends q.1.graph I' I) (r : v.Rational x₀) (i : HasMean I (W.div (ψ.about x₀)) Z ε) (i' : HasMean I' (W.div (ψ'.about x₀)) Z' ε)
    (e : ψ.mass = ψ'.mass) (b0 : 0 < b) (b1 : b ≤ 1) (n : ℕ) :
    HasDiv v x₀ (fun g => n * (ψ g - ψ' g)) (matrixClass q ^ n).graph (2 * n * (b * ψ.mass + ε) + (ddeg Z + ddeg Z') / b) 0 := by
  obtain ⟨U, c, o, j, j'⟩ := Site.exists_large ((eventually_on q.1.graph).and ((eventually_lies I).and (eventually_lies I')))
  obtain ⟨g, d⟩ := exists_spaced c
  have small := add_le_add (len_power_le d j i.sat (W.div_nonneg _) i.nonneg b0 b1 i.le n) (len_power_le d j' i'.sat (W.div_nonneg _) i'.nonneg b0 b1 i'.le n)
  grw [i.bound, i'.bound, W.divisorDegree_div (r.div _), W.divisorDegree_div (r.div _), Divisor.mass_about, Divisor.mass_about, e] at small
  obtain ⟨a, m, -, s⟩ := h.pow d o j j' n
  rw [← m, hasDiv_mtx_graph_iff]
  refine ⟨r, (n : ℝ) • ψ, (n : ℝ) • ψ', by ext; simp [mul_sub], by simp [e], _, W.bdl_iff.1 s.1, ?_, by simp⟩
  have u : _ = v.htm (Theta.marking x₀ ((n : ℝ) • ψ) ((n : ℝ) • ψ')) a.1.graph :=
    (height_inf_ideals (fun _ => W.div_nonneg _) s.1).trans (neg_eq_iff_eq_neg.2 (W.deg_eq (Theta.div_elim r) (W.bdl_iff.1 s.1)))
  have k (φ : Profile G) : W.div (((n : ℝ) • φ).about x₀) = n • W.div (φ.about x₀) := by
    rw [Divisor.about_smul, W.div_smul _ n.cast_nonneg, Nat.cast_smul_eq_nsmul]
  rw [← Function.comp_def, Sum.comp_elim, ideals_elim] at u
  simp only [Function.comp_def, k, ideals_const, pow_unit] at u
  grw [divHt, ← u, s.height_le (sat_power d j' i'.sat n), height_power d j' i'.sat, i'.height, W.divisorDegree_div (r.div _), Theta.rk_graphIso a.graphIso]
  simp [e, add_div]; linarith

theorem hasMean_resultant (r : v.Rational x₀) (ψ β : Profile G) (p : 0 < ε) : ∃ Z, ∀ T ∈ v.frames, T.K 0 = ⊤ → ψ.mass + β.mass = T.width →
    ht (T.K (β.about v.pt)) ≤ T.unit * (β.mass * ψ.mass) → HasMean (resultant v T (ψ.about x₀) β) (W.div ((T.unit • cross ψ β).about x₀)) Z (T.unit * ε) := by
  obtain ⟨Z, z, l⟩ := exists_len_resultant W r ψ β p
  refine ⟨Z, fun T m top w h => ?_⟩
  have k := W.neutral_iff.2 (r T m ψ)
  have b := W.bdl_iff.2 (v.subbundle_kernel m β)
  have u : height (resultant v T (ψ.about x₀) β) ≤ T.unit * (ψ.mass * β.mass) := by
    rw [resultant, height_sheaf_sup k.1 b, k.2]; linarith [ht_nonneg (Class.inf _ k.1 b)]
  replace l := l T m w.le
  rw [top, sheaf_top, Sheaf.mul_top] at l
  exact ⟨z, by linarith, top ▸ sat_resultant W m (r.div ψ) (by simp [w]), by simpa [W.divisorDegree_div (r.div _), T.unit_pos.le], le_locLen W m r w.le⟩

include W in
theorem hasDiv_mtx_pow_integral (r : v.Rational x₀) (β : Profile G) (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ T ∈ v.frames, ψ.mass + β.mass = T.width →
    ht (T.K (β.about v.pt)) ≤ T.unit * (β.mass * ψ.mass) → T.K (ψ.about x₀) ⊔ T.K (ψ'.about x₀) = ⊤ → ∀ N (q : Auto Ω), Neutral N →
    IsCompl (T.K (ψ.about x₀)) N → IsCompl (T.K (ψ'.about x₀)) N → q.1.graph = quotientRel N (T.K (β.about v.pt)) (T.K (ψ.about x₀)) (T.K (ψ'.about x₀)) →
      HasDiv v x₀ (fun g => l * T.unit * ∫ u, (ψ (u * g) - ψ' (u * g)) * β u) (matrixClass q ^ l).graph (ε * l) 0 := by
  obtain ⟨δ, (d : 0 < δ), d1, small⟩ := (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) |>.and <| nhdsWithin_le_nhds <| (eventually_le_nhds one_pos).and <|
    ((continuous_mul_const ((ψ.mass + β.mass)⁻¹ * (ψ.mass * β.mass + 1))).tendsto 0).eventually_le_const (u := ε / 4) (by simpa)).exists
  obtain ⟨Z, i⟩ := hasMean_resultant W r ψ β d
  obtain ⟨Z', i'⟩ := hasMean_resultant W r ψ' β d
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos p)).eventually_ge_atTop ((ddeg Z + ddeg Z') / δ)] with l big T m w h s N q n c c' g
  have top : T.K 0 = ⊤ := top_unique (s ▸ sup_le (T.K_le _) (T.K_le _))
  rw [w, inv_eq_of_mul_eq_one_left (a := T.unit) (by simpa [top] using (T.rk_K_of_le (E := 0) (by simp [← w, add_nonneg])).symm)] at small
  have k φ := W.neutral_iff.2 (r T m φ)
  have b := W.bdl_iff.2 (v.subbundle_kernel m β)
  have t : sheaf (T.K (ψ.about x₀)) ⊔ sheaf (T.K (ψ'.about x₀)) = ⊤ := by rw [← sheaf_sup (k _) (k _), s, sheaf_top]
  have i := (i T m top w h).restrict (k ψ') n c' (by simp [resultant, ← sup_assoc, (sup_comm ..).trans t])
  have i' := (i' T m top (e ▸ w) (e ▸ h)).restrict (k ψ) n c (by simp [resultant, ← sup_assoc, t])
  have u : sat (quotientRel (sheaf N) (sheaf (T.K (β.about v.pt))) (sheaf (T.K (ψ.about x₀))) (sheaf (T.K (ψ'.about x₀)))) = q.1.graph := by
    simp [g, sat_sheaf n.1, sat_sheaf b, sat_sheaf (k _).1]
  have bq : Bdl q.1.graph := u ▸ isBundle_sat _
  have z := Sends.hasDiv W ⟨bq, (le_preimage_quotientRel (by rw [← sheaf_sup (k _) n, c.sup_eq_top, sheaf_top])).trans
    (relPreimage_mono (le_sheaf bq u.le) le_rfl)⟩ r i i' (by simp [e]) d d1 l
  convert z.mono (t := ε * l) (by simp [T.unit_pos.le]; linarith [mul_le_mul_of_nonneg_left small l.cast_nonneg]) le_rfl using 2 with y
  simp [sub_mul, integral_sub (integrable_cross ..) (integrable_cross ..), cross_apply, T.unit_pos.le]; ring

end Sections

theorem hasDiv_quotient [Tensor Ω] [Complete Ω] [IsRich Ω] {C : Maass.Curve Ω G P} [C.IsAdditive] {v : C.Var} (r : v.Rational x₀) (β : Profile G)
    (e : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ T ∈ v.frames, ψ.mass + β.mass = T.width → ∀ {K K' N} {q : Auto Ω},
    T.K (ψ.about x₀) = K → T.K (ψ'.about x₀) = K' → K ⊔ K' = ⊤ → v.const N → IsCompl K N → IsCompl K' N →
    q.1.graph = (link N K' K).relComp (link (T.K (β.about v.pt)) K K') ⊔ link ⊥ N N →
      HasDiv v x₀ (fun g => l * T.unit * ∫ u, (ψ (u * g) - ψ' (u * g)) * β u) (matrixClass q ^ l).graph (ε * l) 0 := by
  obtain ⟨L, _, _, Q, _, _, ⟨S⟩⟩ := v.exists_small
  obtain ⟨x, r', rfl⟩ : ∃ x, S.var.Rational x ∧ S.ext.pt x = x₀ := S.rational.subset r
  filter_upwards [hasDiv_mtx_pow_integral S.world r' β e p] with l main T t w K K' N q k k' s n c c' g
  subst k k'
  have h := v.ht_K t β
  rw [← w, add_sub_cancel_right, max_eq_left ψ.mass_nonneg] at h
  obtain ⟨T, m, rfl⟩ := S.frames_eq.subset t
  obtain ⟨N, rfl⟩ : ∃ X, S.ext.emb X = N := by simpa [← S.range_eq] using v.const_le n
  let ρ : S.var.Hom v (.refl G) := ⟨S.ext.emb.toPartialFieldEmb _, fun c => by rw [S.const_eq] at c; exact c, fun w =>
    let ⟨T, m, w, o⟩ := S.var.wide w
    ⟨T, ⟨m, o⟩, S.ext.frame T, S.frames_eq ▸ ⟨T, ⟨m, o⟩, rfl⟩, w, S.pt_eq ▸ S.ext.maps m _⟩⟩
  have K y (φ : Profile G) : (S.ext.frame T).K (φ.about (S.ext.pt y)) = S.ext.emb (T.K (φ.about y)) := by simpa using ((S.ext.maps m.1 y).K φ).symm
  rw [← S.pt_eq] at g h
  simp only [K] at g h s c c'
  have inj {ι : Type} [Finite ι] {X Y : L.Sub ι} (h : S.ext.emb X = S.ext.emb Y) : X = Y := by simpa using h
  have compl {X : L.Sub Unit} (c : IsCompl (S.ext.emb X) (S.ext.emb N)) : IsCompl X N :=
    .of_eq (inj (by simp [c.inf_eq_bot])) (inj (by simp [c.sup_eq_top]))
  replace g := g.trans (map_quotientRel S.ext.emb.toHom).symm
  obtain ⟨a, f⟩ := Auto.exists_graph (G := quotientRel N (T.K (β.about S.var.pt)) (T.K (ψ.about x)) (T.K (ψ'.about x))) <| by
    constructor <;> apply inj <;> simp [-map_quotientRel, ← g, q.graphIso.source, q.graphIso.kernel, q.graphIso.target, q.graphIso.slack]
  rw [S.ext.unit_eq m.1] at h ⊢
  rw [S.ext.width_eq m.1] at w
  replace h := main T m w ((S.ht_eq _).ge.trans h.le) (inj (by simp [s])) N a (S.world.neutral_iff.2 (by rw [S.const_eq]; exact n)) (compl c) (compl c') f
  obtain ⟨σ, u⟩ := (matrixClass a ^ l).exists_graph_emb S.ext.emb
  rw [_root_.map_pow, InvertibleMatrixClass.emb_eq _ (f ▸ g.symm)] at u
  exact u ▸ (h.hom_refl (ρ := ρ) ⟨r, fun A _ => S.val_eq _ A⟩ (S.world.field _)).perm σ

end Grand
