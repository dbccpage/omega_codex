import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.MinimalRules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Lengths

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Pairing
open Submodule (span map_le_iff_le_comap)
open scoped ENNReal

variable {P I : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {c : (P → ℝ) → ℝ → B.cone} {S : Pairing X} {C : S.Contacts} {𝒞 : Alphabet X} {D D' D₀ D₁ H w : P → ℝ}
  {T : Set Site} {p q u : S.Rule} {a e t₀ : ℝ} {ε : ℝ≥0∞} {N N' : Set S.E}

variable (C) in
def HasSectionExchange (D w : P → ℝ) : Prop := ∀ ε > 0, ∃ (p : S.Rule) (b : Set S.E), b.Finite ∧ b ⊆ S.poly w (D + w + w) ∧ p.GeneratesSectionsModulo D w b ∧ C.Slight ε p.B

theorem HasSectionExchange.of (h : C.TransfersDegree D w) : HasSectionExchange C D w := fun ε z =>
  let ⟨_, h⟩ := h ε z; let ⟨p, _, _, _, _, t, s, m⟩ := h 1 one_pos; ⟨p, _, finite_range _, range_subset_iff.2 m, t, s⟩

theorem rule_comm (h : q.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) : Commute q p :=
  Rule.ext (Units.ext (commute_of_lies h.σ.1 k.σ.1)) (Units.ext (commute_of_lies h.σ.2 k.σ.2)) (union_comm ..)

def bare (q : S.Rule) : S.Rule := ⟨1, 1, q.B, q.finite, let ⟨D, cD, _, _, sub⟩ := q.deg
  ⟨D ⊔ 0, Divisors.sup_mem cD convex_zero, one_mem_secs_of_nonneg le_sup_right, one_mem_secs_of_nonneg le_sup_right, sub.trans (poly_mono le_sup_left le_sup_left)⟩⟩

theorem on_bare (h : q.RuleLiesOnSites T) : (bare q).RuleLiesOnSites T := ⟨⟨.of_fixed smul_one, .of_fixed smul_one⟩, h.B⟩

variable (C) in
theorem exists_minimal (fin : Rk (S.gen D) ⊥ ≠ ∞) (pos : 0 < ε) :
    ∃ δ > 0, ∀ η > 0, ∃ p : S.Rule, C.Slight η p.B ∧ ∃ μ, Rk (S.gen D) p.ker < μ + ε ∧ ∀ r : S.Rule, C.Slight δ r.B → μ ≤ Rk (S.gen D) r.ker := by
  let μ (δ : Ioi (0 : ℝ)) := ⨅ (p : S.Rule) (_ : C.Slight δ p.B), Rk (S.gen D) p.ker
  have ne : ⨆ δ, μ δ ≠ ∞ := ne_top_of_le_ne_top fin (iSup_le fun δ => iInf₂_le_of_le (1 : S.Rule) (C.mono δ.2.out.le le_rfl C.empty) (Rk.anti_right bot_le))
  obtain ⟨δ, l⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right ne pos.ne').trans_eq (ENNReal.iSup_add μ))
  refine ⟨δ, δ.2, fun η z => ?_⟩
  obtain ⟨p, k⟩ := iInf_lt_iff.1 ((le_iSup μ ⟨η, z⟩).trans_lt l)
  exact let ⟨s, k⟩ := iInf_lt_iff.1 k; ⟨p, s, _, k, iInf₂_le⟩

section

variable (𝓢 : S.Scene c)

abbrev closedRow (D : P → ℝ) (Y : Submodule 𝓢.R 𝓢.N) := 𝓢.G.closure (𝓢.row D Y)

def plain (N : Set S.E) (D : P → ℝ) (Y : Submodule 𝓢.R 𝓢.N) := ⨆ f ∈ N, (closedRow 𝓢 D Y).map (𝓢.T.act f)

abbrev kernel (p : S.Rule) := 𝓢.G.closure (𝓢.T.whole p.ker)

theorem act_mul (f g : S.E) : 𝓢.T.act (f * g) = 𝓢.T.act f ∘ₗ 𝓢.T.act g := LinearMap.ext (mul_smul f g)

theorem map_bare (q : S.Rule) (U : Submodule 𝓢.R 𝓢.T.A) : U.map (𝓢.T.act (bare q).den) = U := by ext; simp [Rule.val_den, bare]

theorem kernel_eq (p : S.Rule) : kernel 𝓢 p = (𝓢.G.closure (𝓢.T.whole (S.ideal p.B))).comap (𝓢.T.act p.den) := by
  rw [← Gauge.closure_comap, ← p.map_ker, ← Product.map_whole, Submodule.comap_map_eq_of_injective (𝓢.T.injective_act _)]

theorem plain_le (cv : IsConvex D) (sub : N ⊆ N') (Y) : plain 𝓢 N D Y ≤ 𝓢.G.closure (𝓢.T.whole (S.ideal N')) :=
  iSup₂_le fun _ m => map_le_iff_le_comap.2 <| closure_le_comap <| Gauge.eq_zero _ <| (𝓢.T.map_prod ..).trans_le <|
    𝓢.T.prod_mono ((Set.image_mono (lat_subset.trans (gen_le_all cv))).trans (le_image (W := S.all) (sub m))) le_top

theorem plain_mono {Y Y'} (sub : N ⊆ N') (le : closedRow 𝓢 D Y ≤ closedRow 𝓢 D' Y') : plain 𝓢 N D Y ≤ plain 𝓢 N' D' Y' := iSup₂_mono' fun f m => ⟨f, sub m, Submodule.map_mono le⟩

theorem formula_le (cv : IsConvex D) (h : p.ker ≤ q.ker) (Y) : (plain 𝓢 p.B D Y).comap (𝓢.T.act p.den) ≤ kernel 𝓢 q :=
  ((Submodule.comap_mono (plain_le 𝓢 cv le_rfl Y)).trans (kernel_eq 𝓢 p).ge).trans (Gauge.closure_mono _ (𝓢.T.prod_mono h le_rfl))

theorem plain_null {Y V} (h : ∀ f ∈ N, ∀ v ∈ S.lat D, ∀ ξ ∈ Y, 𝓢.T.mul (f • v) ξ ∈ V) : 𝓢.G (plain 𝓢 N D Y) V = 0 :=
  𝓢.G.iSup_eq_zero.2 fun f => 𝓢.G.iSup_eq_zero.2 fun m => by
    rw [Gauge.map_left, Gauge.closure_left, ← Gauge.map_left, Product.map_prod]; exact Gauge.eq_zero _ (𝓢.T.prod_le.2 (forall_mem_image.2 (h f m)))

theorem kernel_trade (free : S.IsFree) (a : q.RuleLiesOnSites T) (b : u.RuleLiesOnSites T) (k : p.RuleLiesOnSites Tᶜ) (e : u.B = q.B) (cv : IsConvex D) (U V Y) :
    𝓢.G ((U ⊓ kernel 𝓢 (q * p)).map (𝓢.T.act q.den)) ((V ⊓ kernel 𝓢 (u * p)).map (𝓢.T.act u.den) ⊔ plain 𝓢 q.B D Y) ≤
      𝓢.G (U.map (𝓢.T.act q.den)) (V.map (𝓢.T.act u.den) ⊔ plain 𝓢 q.B D Y) := by
  let W := (𝓢.G.closure (𝓢.T.whole (S.ideal (q.B ∪ p.B)))).comap (𝓢.T.act p.den)
  have eq {u : S.Rule} (b : u.RuleLiesOnSites T) (e : u.B = q.B) : kernel 𝓢 (u * p) = W.comap (𝓢.T.act u.den) := by
    rw [kernel_eq, Rule.den_mul b k, (commute_of_lies b.den k.den).eq, act_mul, Submodule.comap_comp, show (u * p).B = q.B ∪ p.B from congr($e ∪ _)]
  have le : plain 𝓢 q.B D Y ≤ W := (plain_le 𝓢 cv le_rfl Y).trans <| closure_le_comap <| Gauge.eq_zero _ <| (𝓢.T.map_whole ..).trans_le <|
    𝓢.T.prod_mono ((map_ideal (free.den_mem p) fun f m => (commute_of_lies (a.B f m) k.den).symm).trans (Pairing.ideal_mono subset_union_left)) le_rfl
  rw [eq a rfl, eq b e, ← Submodule.map_inf_eq_map_inf_comap, ← Submodule.map_inf_eq_map_inf_comap, sup_comm, ← sup_inf_assoc_of_le _ le, sup_comm]
  exact (Gauge.inf_inf ..).trans (by rw [Gauge.self, add_zero])

end

variable {l : Filter I} {𝓢 : I → S.Scene c} {Y Y' Y₀ : ∀ i, Submodule (𝓢 i).R (𝓢 i).N} {Z : ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N}

variable (l H Z) in
structure IsRows : Prop where
  free : S.IsFree
  convex : IsConvex H
  large : IsLarge H
  deep {a : ℝ} : 0 ≤ a → Pairing.IsDeep l (Z a)
  times {a e : ℝ} {D : P → ℝ} (i) : 0 ≤ a → a ≤ e → D ≤ (e - a) • H → S.times (secs X D) (Z a i) ≤ Z e i

variable (C 𝒞 l H Z) in
def Moves (D : P → ℝ) (Y : ∀ i, Submodule (𝓢 i).R (𝓢 i).N) (D' : P → ℝ) (Y' : ∀ i, Submodule (𝓢 i).R (𝓢 i).N) : Prop :=
  ∀ ⦃T : Set Site⦄, T.Countable → ∀ η > 0, ∀ ε > 0, ∃ U ⊆ Tᶜ, ∃ q, 𝒞.Shaped U q ∧ ∀ᶠ a : ℝ in atTop, ∀ᶠ j in tripleUltrafilter, C.Slight η (q j).B ∧ ∀ᶠ i in l,
    (𝓢 i).G (((𝓢 i).row D (Y i)).map ((𝓢 i).T.act (q j).den)) ((𝓢 i).row D' (Y' i) ⊔ plain (𝓢 i) (q j).B (a • H) (Z a i)) ≤ ε

theorem inf_whole_le (free : S.IsFree) (h : Pairing.IsDeep l Y) (cv : IsConvex D) {W} (le : W ≤ S.gen D) (pos : 0 < ε) :
    ∀ᶠ i in l, ∀ U ≤ closedRow (𝓢 i) D (Y i) ⊓ (𝓢 i).T.whole W, (𝓢 i).G U ⊥ ≤ Rk W ⊥ * (𝓢 i).G (Y i) ⊥ + ε := by
  obtain ⟨m, bound⟩ := h.bounded
  filter_upwards [bound, Below.iff.1 (h.below free cv) ε pos] with i bound len U k
  refine ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (free.ne_top cv W) (ne_top_of_le_ne_top ENNReal.coe_ne_top bound)) ?_
  grw [← add_assoc, ← add_mul, Rk.add_of_le le bot_le, ← len, Rk_gen, (𝓢 i).flat.positive _ W (h.full i), Gauge.anti_right _ (le_inf_iff.1 k).2, ← Gauge.closure_left,
    Gauge.add_of_le _ (le_inf_iff.1 k).1 bot_le, Gauge.closure_left]

namespace IsRows

variable (h : IsRows H l Z)
include h

theorem mono (z : 0 ≤ a) (le : a ≤ e) (i) : Z a i ≤ Z e i := fun v m =>
  h.times i z le (smul_nonneg (sub_nonneg.2 le) h.large.nonneg) (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (one_mem_secs_of_nonneg le_rfl) ⟨v, m, by simp⟩))

theorem eventually_le (cv : IsConvex D) (z : 0 ≤ a) : ∀ᶠ b : ℝ in atTop, ∀ i, closedRow (𝓢 i) D (Z a i) ≤ closedRow (𝓢 i) (b • H) (Z b i) :=
  ((h.large.eventually_le cv).and (eventually_ge_atTop a)).mono fun _ k i => Gauge.closure_mono _ ((𝓢 i).T.prod_mono (lat_mono k.1) (h.mono z k.2 i))

theorem poly (cv : IsConvex w) (z : 0 ≤ a) (le : a ≤ e) (k : D' ≤ (e - a) • H) {f} (m : f ∈ S.poly D D') :
    ∀ᶠ i in l, ∀ v ∈ closedRow (𝓢 i) w (Z a i), f • v ∈ closedRow (𝓢 i) (D + w) (Z e i) := by
  filter_upwards [(h.deep z).finite h.free cv] with i fin v x
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun s m t j => ?_) (by simp) (fun f g _ _ a b => add_smul f g v ▸ add_mem a b) m
  rw [mul_smul]
  exact closure_le_comap (Gauge.eq_zero _ ((𝓢 i).T.map_lat m ..)) (closure_le_comap ((𝓢 i).flat.y_le w ((h.deep z).full i) ((h.deep (z.trans le)).full i)
    ((iSup_le_iSup_of_subset (singleton_subset_iff.2 j)).trans (h.times i z le k)) fin) x)

theorem map_plain {q} (s : 𝒞.Shaped (S := S) T q) (z : 0 ≤ a) : ∀ᶠ b : ℝ in atTop, ∀ j ⦃N N'⦄, (∀ f ∈ N, Commute (q j).den.1 f) → N ⊆ N' →
    ∀ᶠ i in l, (plain (𝓢 i) N (a • H) (Z a i)).map ((𝓢 i).T.act (q j).den) ≤ plain (𝓢 i) N' (b • H) (Z b i) := by
  obtain ⟨D, cv, den⟩ := s.spells.choose_spec.deg
  obtain ⟨e, k, pos⟩ := ((h.large.eventually_le cv).and (eventually_ge_atTop 0)).exists
  have ca : IsConvex (a • H) := Divisors.smul_mem z h.convex
  filter_upwards [h.eventually_le (Divisors.add_mem cv ca) (add_nonneg z pos)] with b le j N N' comm sub
  filter_upwards [h.poly ca z (le_add_of_nonneg_right pos) (by simpa) (den j)] with i k
  refine map_le_iff_le_comap.2 (iSup₂_le fun f m => map_le_iff_le_comap.2 fun v x =>
    Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem (sub m) ⟨_, le i (k v x), ?_⟩))
  simp [smul_smul, (comm f m).eq]

theorem trans (first : Moves C 𝒞 H l Z D Y D' Y') (second : Moves C 𝒞 H l Z D' Y' D₀ Y₀) : Moves C 𝒞 H l Z D Y D₀ Y₀ := fun T c η z ε pos => by
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨U, sub, q, sq, k⟩ := first c _ (half_pos z) _ half
  obtain ⟨V, off, r, sr, k'⟩ := second (c.union sq.1) _ (half_pos z) _ half
  obtain ⟨a, a0, k, k'⟩ := ((eventually_ge_atTop 0).and (k.and k')).exists
  refine ⟨_, union_subset sub (off.trans (by simp)), _, sq.mul sr (off.trans (by simp)), ?_⟩
  filter_upwards [h.map_plain sr a0, h.eventually_le (Divisors.smul_mem a0 h.convex) a0] with b x y
  filter_upwards [k, k'] with j ⟨s, k⟩ ⟨t, k'⟩
  have qU := sq.2.1 j
  have rU := (sr.2.1 j).mono (T' := Uᶜ) (off.trans (by simp))
  refine ⟨add_halves η ▸ C.union s t, ?_⟩
  filter_upwards [k, k', x j (fun f m => (commute_of_lies (qU.B f m) rU.den).symm) (subset_union_left (t := (r j).B))] with i k k' x
  rw [Pi.mul_apply, Rule.den_mul qU rU, (commute_of_lies qU.den rU.den).eq, act_mul, Submodule.map_comp, ← ε.add_halves]
  refine (Gauge.triangle ..).trans (add_le_add ((Gauge.map_le ..).trans k) (le_trans ?_ k'))
  grw [Submodule.map_sup, Gauge.sup_le_add, show (q j * r j).B = (q j).B ∪ (r j).B from rfl, Gauge.eq_zero _ (le_sup_of_le_right x), add_zero]
  exact Gauge.anti_right _ (sup_le_sup_left (plain_mono _ subset_union_right (y i)) _)

theorem bottom {σ} (cv₀ : IsConvex D₀) (cv₁ : IsConvex D₁) (cv : IsConvex D) (fin : N.Finite) (den : σ ∈ S.poly D D') (sub : N ⊆ S.poly D D') (z : 0 ≤ a) (le : a ≤ e)
    (k : D' ≤ (e - a) • H) (pos : 0 < ε) : ∀ᶠ i in l, (𝓢 i).G (((𝓢 i).row D₀ (Z a i)).map ((𝓢 i).T.act σ)) (plain (𝓢 i) N D₁ (Z a i)) ≤
      Rk ((S.gen D₀).map (S.act σ)) (S.image N (S.gen D₁)) * (𝓢 i).G (Z a i) ⊥ + (Rk (S.gen (D + D₀ ⊔ D₁)) ⊥ * (𝓢 i).G (Z e i) (Z a i) + ε) := by
  have x : D + D₀ ≤ D + D₀ ⊔ D₁ := add_le_add le_rfl le_sup_left
  have y : D + D₁ ≤ D + D₀ ⊔ D₁ := add_le_add le_rfl le_sup_right
  have top : S.image N (S.gen D₁) ⊔ (S.gen D₀).map (S.act σ) ≤ S.gen (D + D₀ ⊔ D₁) :=
    sup_le (iSup₂_le fun f m => map_le_iff_le_comap.2 fun _ k => gen_mono y (h.free.poly_gen (sub m) k)) (map_le_iff_le_comap.2 fun _ k => gen_mono x (h.free.poly_gen den k))
  obtain ⟨m, bound⟩ := (h.deep z).bounded
  filter_upwards [bound, inf_whole_le h.free (h.deep (z.trans le)) (Divisors.add_mem cv (Divisors.sup_mem cv₀ cv₁)) top pos, h.poly cv₀ z le k den,
    fin.eventually_all.2 fun f m => h.poly cv₁ z le k (sub m)] with i bound len first others
  set V := ⨆ f ∈ N, ((𝓢 i).row D₁ (Z a i)).map ((𝓢 i).T.act f) with eq
  have few := (𝓢 i).le_row (⋃ f ∈ N, S.act f '' S.lat D₁) ((h.deep z).full i)
  have le : S.image N (S.gen D₁) ≤ Rk.closure (span _ (⋃ f ∈ N, S.act f '' S.lat D₁)) :=
    iSup₂_le fun f m => Rk.le_closure_iff.2 (Rk_map_gen fun u x => Submodule.subset_span (mem_biUnion m ⟨u, x, rfl⟩))
  grw [← Rk.closure_left, ← le, show Product.prod _ _ _ = V by simp only [eq, Product.map_prod]; simp only [Product.prod, iSup_iUnion]] at few
  have whole (f D) {W} (le : (S.gen D).map (S.act f) ≤ W) : ((𝓢 i).row D (Z a i)).map ((𝓢 i).T.act f) ≤ (𝓢 i).T.whole W :=
    ((𝓢 i).T.map_prod ..).trans_le ((𝓢 i).T.prod_mono ((Set.image_mono lat_subset).trans le) le_top)
  specialize len (V ⊔ ((𝓢 i).row D₀ (Z a i)).map ((𝓢 i).T.act σ)) (sup_le (iSup₂_le fun f m => le_inf ?_ (whole _ _ (le_sup_of_le_left (le_image m)))) (le_inf ?_ (whole _ _ le_sup_right)))
  · exact map_le_iff_le_comap.2 fun v k => Gauge.closure_mono _ ((𝓢 i).T.prod_mono (lat_mono y) le_rfl) (others f m v (Gauge.le_closure _ _ k))
  · exact map_le_iff_le_comap.2 fun v k => Gauge.closure_mono _ ((𝓢 i).T.prod_mono (lat_mono x) le_rfl) (first v (Gauge.le_closure _ _ k))
  grw [Gauge.sup_left, sup_bot_eq, ← few, (𝓢 i).G.triangle (Z e i) (Z a i) ⊥, mul_add] at len
  nth_grw 1 [top] at len
  refine (Gauge.anti_right _ (Y' := V) (iSup₂_mono fun _ _ => Submodule.map_mono (Gauge.le_closure ..))).trans <| ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top (h.free.finite (Divisors.add_mem cv (Divisors.sup_mem cv₀ cv₁))) (Rk.mono_left (le_sup_left.trans top))) (ne_top_of_le_ne_top ENNReal.coe_ne_top bound))
    (len.trans_eq ?_)
  rw [Rk.sup_left, sup_bot_eq]; ring

theorem near_trade (Θ : Thaws C) (t : HasNearExchanges C 𝒞 D w D') (cD : IsConvex D) (cw : IsConvex w) (z : 0 ≤ a) (le : a ≤ e) (k : D' ≤ (e - a) • H) :
    Moves C 𝒞 H l Z D (Z a) (w + w) (Z e) := fun T c η η0 ε pos => by
  have half := ENNReal.half_pos (ENNReal.half_pos pos.ne').ne'
  obtain ⟨m, bound⟩ := (h.deep z).bounded
  obtain ⟨r, r0, small⟩ := ENNReal.exists_pos_mul_lt (a := m) ENNReal.coe_ne_top half.ne'
  obtain ⟨E, cE, t⟩ := t η η0 r r0
  obtain ⟨b, wide, b0⟩ := ((h.large.eventually_le cE).and (eventually_ge_atTop 0)).exists
  obtain ⟨m', bound'⟩ := (h.deep (add_nonneg z b0)).bounded
  obtain ⟨r', r0', small'⟩ := ENNReal.exists_pos_mul_lt (a := m') ENNReal.coe_ne_top half.ne'
  have cF := Divisors.sup_mem cE cw
  obtain ⟨δ, δ0, modulus⟩ := Θ.modulus (Divisors.add_mem cE cF) r0'
  obtain ⟨_, p, spells, t⟩ := t δ δ0
  obtain ⟨U, shaped⟩ := spells.exists_shaped
  obtain ⟨γ, sub⟩ := shaped.exists_odd c
  refine ⟨_, sub.trans (sdiff_subset_compl ..), _, shaped.copy γ, (h.eventually_le cw z).mono fun g above => t.mono fun j ⟨slight, ⟨t⟩⟩ => ⟨C.copy γ slight, ?_⟩⟩
  replace t := t.copy Θ γ
  generalize (p j).copy γ = q at t ⊢
  have sec {s} (m : s ∈ insert t.σ t.A) : S.x s ∈ S.poly E 0 := AddSubmonoid.subset_closure ⟨s, t.sec m, 1, one_mem_secs_of_nonneg le_rfl, by simp⟩
  filter_upwards [bound, bound', h.bottom cD convex_zero cE (t.finite.1.image S.x) (sec (.inl rfl)) (image_subset_iff.2 fun _ m => sec (.inr m)) z le_rfl (by simp) half,
    inf_whole_le h.free (h.deep (add_nonneg z b0)) (Divisors.add_mem cE cF) (inf_le_left (b := (S.act t.v).range)) half,
    ((t.finite.2.union q.finite).insert t.f).eventually_all.2 fun f m => h.poly cF z (le_add_of_nonneg_right b0) (by simpa) (t.poly m),
    t.finite.2.eventually_all.2 fun f m => h.poly cw z le k (t.narrow m)] with i bound bound' first error big narrow
  grw [t.spans, bound, small.le, Gauge.self, mul_zero, zero_add, ENNReal.add_halves] at first
  specialize error _ le_rfl
  grw [modulus _ t.small, bound', small'.le, ENNReal.add_halves] at error
  rw [t.den, act_mul, Submodule.map_comp, ← ε.add_halves]
  refine (Gauge.triangle ..).trans (add_le_add ((Gauge.map_le ..).trans first) ?_)
  let V := closedRow (𝓢 i) (w + w) (Z e i) ⊔ plain (𝓢 i) q.B (g • H) (Z g i)
  grw [Gauge.triangle _ _ V, Gauge.sup_sup, Gauge.closure_self, Gauge.self, add_zero, add_zero]
  refine (Gauge.triangle ..).trans ((add_le_add (b := 0) ((Gauge.map_left ..).trans (plain_null _ (forall_mem_image.2 fun s j v x ξ y => ?_))).le
    ((Gauge.self_sup ..).trans_le ((Gauge.anti_right _ bot_le).trans error))).trans (zero_add _).le)
  have mem {f s} (m : f ∈ insert t.f (t.b ∪ q.B)) (k : s ∈ secs X (E ⊔ w)) :
      (f * S.x s) • v ∈ S.gen (E + E ⊔ w) ∧ (𝓢 i).T.mul ((f * S.x s) • v) ξ ∈ closedRow (𝓢 i) (E + E ⊔ w) (Z (a + b) i) := by
    replace k := add_zero (E ⊔ w) ▸ smul_mem_lat k x
    rw [mul_smul, Product.smul_mul]; exact ⟨h.free.poly_gen (t.poly m) (lat_subset k), big f m _ (Gauge.le_closure _ _ ((𝓢 i).T.mul_mem k y))⟩
  obtain ⟨f, m, d, eq⟩ := t.trades s j
  obtain ⟨good, gen, row⟩ : (𝓢 i).T.mul (f • v) ξ ∈ V ∧ f • v ∈ S.gen (E + E ⊔ w) ∧ (𝓢 i).T.mul (f • v) ξ ∈ closedRow (𝓢 i) (E + E ⊔ w) (Z (a + b) i) := by
    clear eq
    refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun f m s k => ⟨?_, mem (.inr m) (sections_mono₂ le_sup_right k)⟩) (by simp) (fun _ _ _ _ x y => ?_) m
    · replace k := (𝓢 i).G.le_closure _ ((𝓢 i).T.mul_mem (add_zero w ▸ smul_mem_lat k x) y)
      rw [mul_smul, Product.smul_mul]
      exact m.elim (Submodule.mem_sup_left <| narrow f · _ k) fun m => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem m ⟨_, above i k, rfl⟩))
    rw [add_smul, map_add]; exact ⟨add_mem x.1 y.1, add_mem x.2.1 y.2.1, add_mem x.2.2 y.2.2⟩
  replace mem := mem (.inl rfl) (sections_mono₂ le_sup_left (t.sec (.inr j)))
  rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← Product.smul_mul, smul_smul]
  refine Submodule.mem_sup.2 ⟨_, good, _, ⟨sub_mem mem.2 row, ?_⟩, add_sub_cancel ..⟩
  rw [← LinearMap.sub_apply, ← map_sub]
  exact (𝓢 i).T.mul_mem ⟨sub_mem mem.1 gen, d • v, by rw [← sub_smul, eq, mul_smul]; rfl⟩ trivial

theorem trade (Θ : Thaws C) {s κ : ℝ} (t : HasSectionExchange C D (s • X.first)) (cD : IsConvex D) (pos : 0 < s) (z : 0 ≤ a) (k0 : 0 ≤ κ) (k : D + (5 / 2 * s) • X.first ≤ κ • H) :
    Moves C 𝒞 H l Z D (Z a) ((3 * s) • X.first) (Z (a + κ)) := by
  have cs := convex_first X pos.le
  convert h.near_trade (e := a + κ) Θ (Θ.nearTrades 𝒞 h.free t cD (𝒞.first pos.le) (Divisors.add_mem (Divisors.add_mem cD cs) cs) (half_pos pos)) cD
    (Divisors.add_mem cs (convex_first X (half_pos pos).le)) z (le_add_of_nonneg_right k0) (by convert k using 1 <;> module) using 1
  module

theorem ladder (Θ : Thaws C) (pos : 0 < t₀) (halves : ∀ t ≥ t₀, HasSectionExchange C (t • X.first) ((4⁻¹ * t) • X.first)) {κ t : ℝ} (k : 0 ≤ κ) (big : X.first ≤ κ • H) (z : 0 ≤ a)
    (t0 : 0 ≤ t) : Moves C 𝒞 H l Z (t • X.first) (Z a) (t₀ • X.first) (Z (a + 13 / 2 * κ * t)) := by
  have base {a t : ℝ} (z : 0 ≤ a) (t0 : 0 ≤ t) (le : t ≤ t₀) : Moves C 𝒞 H l Z (t • X.first) (Z a) (t₀ • X.first) (Z (a + 13 / 2 * κ * t)) := fun _ _ _ p _ _ =>
    ⟨∅, empty_subset _, 1, .one, .of_forall fun _ => .of_forall fun _ => .intro (C.mono p.le le_rfl C.empty) <| .of_forall fun i => (Gauge.eq_zero _ (le_sup_of_le_left ((map_bare _ 1 _).trans_le
      ((𝓢 i).T.prod_mono (lat_mono (first_mono X le)) (h.mono z (le_add_of_nonneg_right (by positivity)) i))))).trans_le bot_le⟩
  obtain ⟨n, le⟩ := pow_unbounded_of_one_lt (t / t₀) (y := 4 / 3) (by norm_num)
  rw [div_lt_iff₀ pos] at le
  induction n generalizing a t with
  | zero => exact base z t0 (by linarith)
  | succ n ih =>
    refine (le_total t t₀).elim (base z t0) fun far => h.trans (h.trade (κ := 13 / 8 * κ * t) Θ (halves t far) (convex_first X t0) (by linarith) z (by positivity) ?_) ?_
    · convert smul_le_smul_of_nonneg_left big (a := 13 / 8 * t) (by positivity) using 1 <;> module
    convert ih (a := a + 13 / 8 * κ * t) (t := 3 * (4⁻¹ * t)) (by positivity) (by positivity) (by rw [pow_succ] at le; linarith) using 1
    exact congrArg Z (by ring)

end IsRows

variable (𝒞) in
theorem exists_formula (Θ : Thaws C) (free : S.IsFree) (cv : IsConvex H) (large : IsLarge H) (halves : ∀ᶠ t : ℝ in atTop, HasSectionExchange C (t • X.first) ((4⁻¹ * t) • X.first))
    (far : ∀ᶠ t : ℝ in atTop, HasSectionExchange C (t • majorant) (t • X.first)) :
    ∃ κ > (0 : ℝ), ∀ θ > 0, ∃ δ > 0, ∀ η > 0, ∃ e > (0 : ℝ), ∃ K ≠ ∞, ∀ᶠ t : ℝ in atTop, ∀ ⦃c⦄ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := B) c⦄ ⦃Z⦄, IsRows (𝓢 := 𝓢) H l Z →
      ∀ ε > 0, ∃ T q, 𝒞.Shaped T q ∧ ∀ᶠ a : ℝ in atTop, ∀ᶠ j in tripleUltrafilter, C.Slight η (q j).B ∧ ∀ᶠ i in l, ∀ r : S.Rule, r.RuleLiesOnSites Tᶜ → C.Slight δ r.B →
        (𝓢 i).G ((𝓢 i).row (t • majorant) (Z 0 i) ⊓ kernel (𝓢 i) (r * q j)) ((plain (𝓢 i) (q j).B (a • H) (Z a i)).comap ((𝓢 i).T.act (q j).den)) ≤
          θ * (𝓢 i).G (Z (κ * t) i) ⊥ + K * (𝓢 i).G (Z (κ * t + e) i) (Z (κ * t) i) + ε := by
  obtain ⟨t₀, pos, halves⟩ := ((eventually_gt_atTop 0).and (eventually_forall_ge_atTop.2 halves)).exists
  obtain ⟨κ, κ0, big, wide⟩ := ((eventually_gt_atTop 0).and ((large.eventually_le X.isConvex_first).and (large.eventually_le (D := majorant) (by simpa using convex_majorant (P := P) 1)))).exists
  have c₀ := convex_first X pos.le
  refine ⟨23 * κ, by positivity, fun θ θ0 => ?_⟩
  obtain ⟨δ, δ0, least⟩ := exists_minimal C (free.finite c₀) θ0
  refine ⟨δ / 2, by positivity, fun η η0 => ?_⟩
  have small : 0 < min η (δ / 2) / 2 := by positivity
  obtain ⟨_, slight, μ, lt, least⟩ := least _ (half_pos small)
  obtain ⟨D, c₁, _, p, spells, first⟩ := Θ.exists_bottom 𝒞 free c₀ slight (half_lt_self small) lt
  obtain ⟨⟨T, sp⟩, G, cG, den⟩ := And.intro spells.exists_shaped spells.deg
  have cD := Divisors.sup_mem cG c₁
  obtain ⟨e, e0, le⟩ := ((eventually_gt_atTop 0).and (large.eventually_le cD)).exists
  refine ⟨e, e0, _, free.finite (Divisors.add_mem cD (Divisors.sup_mem c₀ c₁)), (far.and (eventually_gt_atTop 0)).mono fun t ⟨far, z⟩ c I l 𝓢 Z h ε ε0 => ?_⟩
  have moves := h.trans (𝒞 := 𝒞) (h.trade (κ := 7 / 2 * κ * t) Θ far (Divisors.smul_mem z.le (by simpa using! convex_majorant (P := P) 1)) z le_rfl (by positivity)
    (by grw [big, wide]; exact le_of_eq (by module))) (h.ladder Θ pos halves κ0.le big (by positivity) (by positivity))
  rw [show 0 + 7 / 2 * κ * t + 13 / 2 * κ * (3 * t) = 23 * κ * t by ring] at moves
  have half := ENNReal.half_pos ε0.ne'
  have up : 0 ≤ 23 * κ * t := by positivity
  obtain ⟨U, sub, q, sq, k⟩ := moves sp.1 _ small _ half
  obtain ⟨a, a0, k⟩ := ((eventually_ge_atTop 0).and k).exists
  refine ⟨_, _, sp.mul sq sub, ?_⟩
  filter_upwards [h.map_plain sp a0, h.eventually_le c₁ up] with b x y
  filter_upwards [first, k] with j ⟨slight, poly, lt⟩ ⟨s, k⟩
  refine ⟨C.mono (by simp) le_rfl (C.union slight s), ?_⟩
  have pT := sp.2.1 j
  have qU := sq.2.1 j
  obtain ⟨m, bound⟩ := (h.deep up).bounded
  filter_upwards [k, x j (fun f m => commute_of_lies pT.den ((qU.mono sub).B f m)) (subset_union_right (s := (p j).B)), bound, h.bottom c₀ c₁ cD (p j).finite
    (poly_mono le_sup_left le_sup_left (den j)) (poly.trans (poly_mono le_sup_right le_sup_right)) up (le_add_of_nonneg_right e0.le) (by rwa [add_sub_cancel_left]) half]
    with i k x bound bottom r off thin
  have rest : (r * p j).RuleLiesOnSites Uᶜ := (off.mono (by simp)).mul (pT.mono (subset_compl_comm.1 sub))
  rw [← map_bare (𝓢 i) (q j) ((𝓢 i).row (t₀ • X.first) _)] at k
  replace k := (kernel_trade (𝓢 i) free qU (on_bare qU) rest rfl (Divisors.smul_mem a0 cv) ..).trans k
  have last : (𝓢 i).G (((𝓢 i).row (t₀ • X.first) (Z (23 * κ * t) i) ⊓ kernel (𝓢 i) (bare (q j) * (r * p j))).map ((𝓢 i).T.act (p j).den)) (plain (𝓢 i) (p j).B D (Z (23 * κ * t) i)) ≤
      θ * (𝓢 i).G (Z (23 * κ * t) i) ⊥ + (Rk (S.gen (G ⊔ D + (t₀ • X.first) ⊔ D)) ⊥ * (𝓢 i).G (Z (23 * κ * t + e) i) (Z (23 * κ * t) i) + ε / 2) := by
    specialize least (bare (q j) * (r * p j)) (C.mono (by linarith [min_le_right η (δ / 2)]) le_rfl (C.union s (C.union thin slight)))
    refine ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (ne_top_of_le_ne_top (free.ne_top c₀ _) least) (ne_top_of_le_ne_top ENNReal.coe_ne_top bound)) ?_
    grw [← add_assoc, ← add_mul, ← lt, ← bottom, least, Rk_gen, (𝓢 i).flat.positive _ _ ((h.deep up).full i), ← Gauge.closure_right, Gauge.map_left, Gauge.map_left]
    exact (Gauge.inf_right ..).ge.trans (Gauge.anti_right _ (le_inf (formula_le _ c₁ ((Rule.le_ker_mul free (off.mono (T' := Tᶜ) (by simp)) (by simpa)).trans
      (Rule.le_ker_mul free (on_bare qU) rest)) _) le_rfl))
  rw [Pi.mul_apply, ← Gauge.map_left, ← mul_assoc r, ← (rule_comm qU rest).eq, Rule.den_mul pT (qU.mono sub), act_mul, Submodule.map_comp]
  refine (Gauge.triangle ..).trans ((add_le_add ((Gauge.map_le ..).trans k) (le_trans ?_ last)).trans_eq (by nth_rw 3 [← ε.add_halves]; ring))
  grw [Submodule.map_sup, Gauge.sup_le_add, show (p j * q j).B = (p j).B ∪ (q j).B from rfl, Gauge.eq_zero _ x, add_zero, map_bare]
  exact Gauge.anti_right _ (plain_mono _ subset_union_left (y i))

end FormsAsCovers.Summit.Far
