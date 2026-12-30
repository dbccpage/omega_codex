import Gln.GaussianModel.Arakelov.Lattices.SheafRing
import Gln.GaussianModel.Foundations.Places.Basic

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places Function Filter Topology MeasureTheory
open scoped ENNReal
variable [Ground] {ι κ M M' : Type} [Finite ι] [Finite κ] [AddCommGroup M] [Module Arrows M] [AddCommGroup M'] [Module Arrows M']
  {F G X : L.Sheaf ι} {N P : Submodule Arrows M} {x y : M} {S T : Set L.Place} {v : L.Place} {f g : L.Place → ℝ≥0∞} {h k ε : ℝ≥0∞}

instance instNeBotPlaceLMinFilterNhdsAeMeasureVolume : (𝓝 v ⊓ ae volume).NeBot := inf_neBot_iff.2 fun _ s _ t => Set.inter_comm .. ▸ (Measure.dense_of_ae t).inter_nhds_nonempty s

def approach (v : L.Place) : Ultrafilter L.Place := .of (𝓝 v ⊓ ae volume)

theorem approach_nhds : ↑(approach v) ≤ 𝓝 v := (Ultrafilter.of_le _).trans inf_le_left
theorem approach_ae : ↑(approach v) ≤ ae (volume : Measure L.Place) := (Ultrafilter.of_le _).trans inf_le_right

def germ (v : L.Place) (f : L.Place → ℝ≥0∞) : ℝ≥0∞ := ((approach v).map f).lim

theorem tendsto_germ (v f) : Tendsto f (approach v) (𝓝 (germ v f)) := ((approach v).map f).le_nhds_lim
theorem germ_eq (t : Tendsto f (approach v) (𝓝 h)) : germ v f = h := tendsto_nhds_unique (tendsto_germ v f) t
@[simp] theorem germ_const : germ v (fun _ => h) = h := germ_eq tendsto_const_nhds
theorem germ_add : germ v (fun w => f w + g w) = germ v f + germ v g := germ_eq ((tendsto_germ ..).add (tendsto_germ ..))
theorem germ_mono (l : ∀ᵐ w, f w ≤ g w) : germ v f ≤ germ v g := le_of_tendsto_of_tendsto (tendsto_germ ..) (tendsto_germ ..) (approach_ae l)
theorem germ_congr (e : ∀ᵐ w, f w = g w) : germ v f = germ v g := (germ_mono (e.mono fun _ => Eq.le)).antisymm (germ_mono (e.mono fun _ => Eq.ge))

theorem ae_germ (m : Measurable f) : ∀ᵐ v, germ v f = f v :=
  have ⟨_, c, e⟩ := Orders.exists_continuous m
  e.mono fun v k => k ▸ (germ_congr e).trans (germ_eq ((c.tendsto v).mono_left approach_nhds))

def loc (F G : L.Sheaf ι) (v : L.Place) : ℝ≥0∞ := .ofReal (locLen G v - locLen F v)

@[fun_prop] theorem measurable_loc : Measurable (loc F G) :=
  have m (F : L.Sheaf ι) : Measurable (locLen F) := (((measurable_tail F).sub_const _).stronglyMeasurable.integral_prod_right').measurable
  ((m G).sub (m F)).ennreal_ofReal

theorem ae_loc (l : G ≤ F) (s : sat F ≤ sat G) : ∀ᵐ v, locLen F v ≤ locLen G v ∧ loc F G v = ∫⁻ a in .Ioi 0, .ofReal (tail G v a - tail F v a) := by
  filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v a b
  have c : sheafCorank G = sheafCorank F := by rw [sheafCorank, sheafCorank, s.antisymm (sat.mono l)]
  have e : locLen G v - locLen F v = ∫ a in .Ioi 0, tail G v a - tail F v a := (integral_sub b a).symm.trans (by simp [c])
  have p (a) := sub_nonneg.2 (tail_anti l v a)
  exact ⟨sub_nonneg.1 (e ▸ integral_nonneg p), by rw [loc, e, ofReal_integral_eq_lintegral_ofReal (by simpa [c, Pi.sub_def] using! b.sub a) (.of_forall p)]⟩

namespace AdditiveSheafSize

open Classical in
def ofLocal (Φ : (L.Place → ℝ≥0∞) → ℝ≥0∞) (h : ℝ≥0∞) (zero : Φ 0 = 0) (add : ∀ {f g k}, Measurable f → (∀ᵐ v, f v + g v = k v) → Φ f + Φ g = Φ k) : AdditiveSheafSize where
  of F G := if sat F ≤ sat G then Φ (loc F (F ⊓ G)) + h * .ofReal (hid (F ⊓ G) - hid F) else ∞
  self F := by unfold loc; simpa
  self_inf F G := by simp
  add_of_le {_ _ F G H} l k := by
    simp only [inf_eq_right.2, l, k, k.trans l]
    by_cases s : sat F ≤ sat H
    swap; grind [top_add, add_top]
    have a := s.trans (sat.mono k); have b := (sat.mono l).trans s
    simp only [s, a, b, ite_true]
    rw [add_add_add_comm, ← mul_add, ← ENNReal.ofReal_add (sub_nonneg.2 (hiddenLength_anti l a)) (sub_nonneg.2 (hiddenLength_anti k b)), sub_add_sub_cancel', add measurable_loc]
    filter_upwards [ae_loc l a, ae_loc k b] with v p q
    exact (ENNReal.ofReal_add (sub_nonneg.2 p.1) (sub_nonneg.2 q.1)).symm.trans (by simp [loc])
  map_left f F G := by
    have i : sat (F.map f) ≤ sat G ↔ sat F ≤ sat (G.comap f) := by simp [Lin.Sub.map_le_iff]
    refine if_ctx_congr i (fun s => ?_) fun _ => rfl
    have k : F ⊓ G.comap f ⊓ .ker f = F ⊓ .ker f := by ext; simp +contextual
    have e := locLen_exact f (inf_le_left (a := F) (b := G.comap f)) (by simpa using s)
    have a := height_exact f (F ⊓ G.comap f)
    simp only [k, Lin.Sub.map_inf_comap, sub_self, zero_add] at e a
    have b := integral_congr_ae e
    rw [integral_sub (integrable_locLen _) (integrable_locLen _), integral_sub (integrable_locLen _) (integrable_locLen _)] at b
    rw [← add (f := loc F (F ⊓ G.comap f)) (g := 0) measurable_loc (e.mono fun _ e => by simp [loc, e]), zero, add_zero]
    congr 3; simp only [hid]; linarith [height_exact f F]

def region (S : Set L.Place) (h : ℝ≥0∞) : AdditiveSheafSize :=
  ofLocal (∫⁻ v in S, · v) h (by simp) fun m e => (lintegral_add_left m _).symm.trans (lintegral_congr_ae (ae_restrict_of_ae e))

abbrev total : AdditiveSheafSize := region .univ 1

def place (v : L.Place) : AdditiveSheafSize := ofLocal (germ v) 0 germ_const fun _ e => germ_add.symm.trans (germ_congr e)

theorem region_of (l : G ≤ F) (s : sat F ≤ sat G) : (region S h).of F G = (∫⁻ v in S, loc F G v) + h * .ofReal (hid G - hid F) := by simp [region, ofLocal, l, s]
theorem place_of (l : G ≤ F) (s : sat F ≤ sat G) : (place v).of F G = germ v (loc F G) := by simp [place, ofLocal, l, s]
theorem region_top (s : ¬sat F ≤ sat G) : (region S h).of F G = ∞ := by simp [region, ofLocal, s]
theorem sat_le (fin : (region S h).of F G ≠ ∞) : sat F ≤ sat G := not_not.1 (mt region_top fin)

theorem ae_place (l : G ≤ F) (s : sat F ≤ sat G) : ∀ᵐ v, (place v).of F G = .ofReal (locLen G v - locLen F v) :=
  (ae_germ measurable_loc).mono fun _ => (place_of l s).trans

theorem total_of (s : sat F ≤ sat G) : total.of F G = .ofReal (len F G) := by
  have t : sat F ≤ sat (F ⊓ G) := by simpa
  have p := (ae_loc inf_le_left t).mono fun _ h => sub_nonneg.2 h.1
  have i := ofReal_integral_eq_lintegral_ofReal ((integrable_locLen (F ⊓ G)).sub (integrable_locLen F)) p
  simp only [Pi.sub_apply] at i
  rw [← total.self_inf, region_of inf_le_left t]
  simp only [loc, Measure.restrict_univ, one_mul, ← i]
  rw [← ENNReal.ofReal_add (integral_nonneg_of_ae p) (sub_nonneg.2 (hiddenLength_anti inf_le_left t)), integral_sub (integrable_locLen _) (integrable_locLen _), len_eq, hid, hid]
  congr 1; ring

variable {μ μ' ν : AdditiveSheafSize}

def Adds (μ μ' ν : AdditiveSheafSize) : Prop := ∀ {ι : Type} [Finite ι] (F G : L.Sheaf ι), ν.of F G = μ.of F G + μ'.of F G

theorem adds_region (m : MeasurableSet T) (S h k) : Adds (region (S ∩ T) h) (region (S \ T) k) (region S (h + k)) := fun F G => by
  simp only [region, ofLocal]; split_ifs; exacts [by rw [← lintegral_inter_add_sdiff _ S m]; ring, rfl]

def image (μ : AdditiveSheafSize) (P : Submodule Arrows M) (X : L.Sheaf ι) (x : M) : ℝ≥0∞ := ⨅ (G) (_ : Colon P X x G), μ.of X G

theorem image_le (c : Colon P X x G) : μ.image P X x ≤ μ.of X G := iInf₂_le G c
theorem image_le_gauge (m : x ∈ N) : μ.image P X x ≤ μ.gauge N P := μ.le_size X m

theorem Adds.image (a : Adds μ μ' ν) : ν.image P X x = μ.image P X x + μ'.image P X x :=
  le_antisymm (ENNReal.le_iInf₂_add_iInf₂ fun _ c _ d => (image_le (c.sup d)).trans ((a X _).trans_le (add_le_add (μ.anti le_sup_left) (μ'.anti le_sup_right))))
    (le_iInf₂ fun _ c => (add_le_add (image_le c) (image_le c)).trans (a X _).ge)

theorem exists_both (X : L.Sheaf ι) (Y : L.Sheaf κ) (h : x ∈ N) (k : y ∈ N) :
    ∃ z ∈ N, ∀ μ : AdditiveSheafSize, μ.image P X x ≤ μ.image P (X.prod Y) z ∧ μ.image P Y y ≤ μ.image P (X.prod Y) z := by
  have p : Into (X.prod Y) X .fst := ⟨by simp +contextual⟩
  have q : Into (X.prod Y) Y .snd := ⟨by simp⟩
  have i : Into X (X.prod Y) .inl := ⟨by simp [← Pi.zero_def]⟩
  have j : Into Y (X.prod Y) .inr := ⟨by simp [← Pi.zero_def]⟩
  have one {ν : Type} [Finite ν] {Z : L.Sheaf ν} {n x z} (μ : AdditiveSheafSize) (i : Into Z (X.prod Y) n) (s : gen Z (X.prod Y) n • z = gen Z Z 1 • x) :
      μ.image P Z x ≤ μ.image P (X.prod Y) z := le_iInf₂ fun G g => by
    have := (Colon.gen_iff i (G := Z ⊓ G.comap n)).2 ⟨inf_le_left, g.anti (Lin.Sub.map_le_iff.2 inf_le_right)⟩
    grw [image_le ((Colon.gen_iff (.one Z)).1 (s ▸ this)).2, Lin.Sub.map_one, μ.self_inf, ← μ.map_left, μ.mono i.le]
  refine ⟨_, add_mem (N.smul_mem (gen (X.prod Y) X .fst) h) (N.smul_mem (gen (X.prod Y) Y .snd) k), fun μ => ⟨one μ i ?_, one μ j ?_⟩⟩
  · rw [smul_add, smul_smul, smul_smul, gen_mul p i, gen_mul q i, gen_zero (q.comp i) (by ext; simp), gen_congr (m' := 1) (p.comp i) (by simp)]; simp
  · rw [smul_add, smul_smul, smul_smul, gen_mul p j, gen_mul q j, gen_zero (p.comp j) (by ext; simp), gen_congr (m' := 1) (q.comp j) (by simp)]; simp

theorem Adds.gauge (a : Adds μ μ' ν) (N P : Submodule Arrows M) : ν.gauge N P = μ.gauge N P + μ'.gauge N P := by
  refine le_antisymm (ν.size_le fun _ _ X x m => a.image.trans_le (add_le_add (image_le_gauge m) (image_le_gauge m)))
    (μ.size_add_le fun _ _ X x h => (add_comm ..).trans_le (μ'.size_add_le fun _ _ Y y k => ?_))
  obtain ⟨z, m, e⟩ := exists_both (P := P) X Y h k
  exact (add_comm ..).trans_le ((add_le_add (e μ).1 (e μ').2).trans (a.image.ge.trans (image_le_gauge m)))

theorem exists_near (fin : ν.gauge N P ≠ ∞) (p : ε ≠ 0) : ∃ (ι : Type) (_ : Finite ι) (X G : L.Sheaf ι), ∃ x ∈ N, Colon P X x G ∧ ν.of X G ≠ ∞ ∧
    ∀ {μ μ'}, Adds μ μ' ν → μ.gauge N P ≤ μ.image P X x + ε ∧ μ.of X G ≤ μ.image P X x + ε := by
  obtain ⟨ι, _, X, x, m, l⟩ : ∃ (ι : Type) (_ : Finite ι) (X : L.Sheaf ι), ∃ x ∈ N, ν.gauge N P ≤ ν.image P X x + ε := by
    by_contra! n
    exact (ENNReal.sub_lt_self fin (n Unit inferInstance ⊤ 0 (zero_mem _)).ne_bot p).not_ge
      (ν.size_le fun ι i X x m => ENNReal.le_sub_of_add_le_right (le_add_self.trans_lt (n ι i X x m)).ne_top (n ι i X x m).le)
  have f := ne_top_of_le_ne_top fin (image_le_gauge (X := X) m)
  obtain ⟨G, c, k⟩ : ∃ G, Colon P X x G ∧ ν.of X G < ν.image P X x + ε := by
    have := ENNReal.lt_add_right f p
    conv_lhs at this => unfold image
    simpa only [iInf_lt_iff, exists_prop] using this
  refine ⟨ι, ‹_›, X, G, x, m, c, k.ne_top, fun {μ μ'} a => ?_⟩
  rw [a.image] at f l k; rw [add_right_comm] at l k; rw [a.gauge] at l; rw [a] at k
  exact ⟨ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 f).2 ((add_le_add_right (image_le_gauge m) _).trans l),
    ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.1 f).2 ((add_le_add_right (image_le c) _).trans k.le)⟩

end AdditiveSheafSize

open AdditiveSheafSize

theorem adds_part (m : MeasurableSet T) (S) : AdditiveSheafSize.Adds (region (S ∩ T) 0) (region (S \ T) 1) (region S 1) := by
  have := @adds_region _ _ m S 0 1; rwa [zero_add] at this

theorem part_ne_top (m : MeasurableSet T) (fin : (region S 1).gauge N P ≠ ∞) : (region (S ∩ T) 0).gauge N P ≠ ∞ :=
  (ENNReal.add_ne_top.1 (AdditiveSheafSize.Adds.gauge (adds_part m S) N P ▸ fin)).1

theorem exists_density (s : MeasurableSet S) (fin : (region S 1).gauge N P ≠ ∞) :
    ∃ d, Measurable d ∧ ∀ T, MeasurableSet T → ∫⁻ v in T, d v = (region (S ∩ T) 0).gauge N P := by
  have one (n : ℕ) : ∃ u : L.Place →₁[volume] ℝ, ∀ T, MeasurableSet T → |(∫ v in T, u v) - (region (S ∩ T) 0).gauge.real N P| ≤ (n + 1 : ℝ)⁻¹ := by
    obtain ⟨ι, _, X, G, x, m, c, f, e⟩ := AdditiveSheafSize.exists_near fin (ε := .ofReal (n + 1)⁻¹) (by positivity)
    have i := ((integrable_locLen G).sub (integrable_locLen X)).indicator s
    refine ⟨i.toL1, fun T t => ?_⟩
    obtain ⟨a, b⟩ := e (adds_part t S)
    grw [image_le c] at a; grw [image_le_gauge m] at b
    have p := (ae_restrict_of_ae (s := S ∩ T) (ae_loc c.le (sat_le f))).mono fun _ h => sub_nonneg.2 h.1
    have r : (region (S ∩ T) 0).of X G = .ofReal (∫ v in S ∩ T, locLen G v - locLen X v) := by
      rw [region_of c.le (sat_le f), zero_mul, add_zero]; exact (ofReal_integral_eq_lintegral_ofReal ((integrable_locLen G).sub (integrable_locLen X)).restrict p).symm
    rw [r] at a b
    replace a := ENNReal.toReal_le_add a (by simp) (by simp); replace b := ENNReal.toReal_le_add b (part_ne_top t fin) (by simp)
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae p), ENNReal.toReal_ofReal (by positivity)] at a b
    rw [integral_congr_ae (ae_restrict_of_ae i.coeFn_toL1), setIntegral_indicator s, Set.inter_comm T]
    exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 b, sub_le_iff_le_add'.2 a⟩
  choose u e using one
  have z : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨d, t⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := u) (fun n => 4 * (n + 1 : ℝ)⁻¹) (fun n m l => by
    have t : MeasurableSet {v | 0 ≤ u n v - u m v} := measurableSet_le measurable_const ((Lp.stronglyMeasurable _).sub (Lp.stronglyMeasurable _)).measurable
    have i (n) := L1.integrable_coeFn (u n)
    have : (m + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ)⁻¹ := by gcongr
    rw [L1.dist_eq_integral_dist, ← integral_add_compl t (f := fun v => dist (u n v) (u m v)) ((i n).sub (i m)).abs,
      setIntegral_congr_fun t (f := fun v => dist (u n v) (u m v)) (g := fun v => u n v - u m v) fun _ h => abs_of_nonneg h,
      setIntegral_congr_fun t.compl (f := fun v => dist (u n v) (u m v)) (g := fun v => u m v - u n v) fun v (h : ¬0 ≤ u n v - u m v) => (abs_of_neg (not_le.1 h)).trans (neg_sub ..),
      integral_sub (i n).restrict (i m).restrict, integral_sub (i m).restrict (i n).restrict]
    linarith [(abs_le.1 (e n _ t)).2, (abs_le.1 (e m _ t)).1, (abs_le.1 (e n _ t.compl)).1, (abs_le.1 (e m _ t.compl)).2]) (by simpa using z.const_mul 4)
  have k (T) (m : MeasurableSet T) : ∫ v in T, d v = (region (S ∩ T) 0).gauge.real N P :=
    tendsto_nhds_unique (((continuous_setIntegral T).tendsto d).comp t) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (e · T m) z))
  have i := L1.integrable_coeFn d
  have p := ae_nonneg_of_forall_setIntegral_nonneg i fun T m _ => by simp [k T m]
  exact ⟨_, (Lp.stronglyMeasurable d).measurable.ennreal_ofReal, fun T m => by
    rw [← ofReal_integral_eq_lintegral_ofReal i.restrict (ae_restrict_of_ae p), k T m, QuaternionForms.Gauge.ofReal_real _ (part_ne_top m fin)]⟩

theorem ae_le_of_sets (m : Measurable f) (n : Measurable g) (fin : ∫⁻ v, g v ≠ ∞) (l : ∀ T, MeasurableSet T → ∫⁻ v in T, f v ≤ ∫⁻ v in T, g v) : ∀ᵐ v, f v ≤ g v := by
  by_contra h
  exact (l _ (measurableSet_lt n m)).not_gt (setLIntegral_strict_mono (measurableSet_lt n m) (by simpa [ae_iff] using h) m
    (ne_top_of_le_ne_top fin (setLIntegral_le_lintegral ..)) (.of_forall fun _ => id))

end Arakelov.Lattice
