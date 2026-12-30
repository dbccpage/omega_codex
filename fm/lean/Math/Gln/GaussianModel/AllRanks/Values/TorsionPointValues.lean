import Gln.GaussianModel.AllRanks.Values.Orders

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Place
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField poleAt)

section
variable {E : Type} [VField E] {X Y : (lin E).Sub Unit} {g : E} {t : ℝ}

def capped (k : ℕ) (X Y : (lin E).Sub Unit) : ℝ := ∫ s in 0..k, gap s X Y

theorem continuous_capped (k) (Y : (lin E).Sub Unit) : Continuous (capped k · Y) := by
  simp only [capped, gap, intervalIntegral.integral_sub intervalIntegrable_const (monotone_rksQuot ..).intervalIntegrable, intervalIntegral.integral_const]
  simp only [intervalIntegral.integral_of_le k.cast_nonneg]
  exact .sub (by fun_prop) (continuous_lenQuot_left ..)

theorem toReal_excess (t) (X Y : (lin E).Sub Unit) : (excess t X Y).toReal = ∫ s in Set.Ioi t, gap s X Y :=
  (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => gap_nonneg ..) (measurable_gap X Y).aestronglyMeasurable).symm

theorem integrableOn_gap (f : excess t X Y ≠ ⊤) : IntegrableOn (gap · X Y) (.Ioi t) :=
  (lintegral_ofReal_ne_top_iff_integrable (measurable_gap X Y).aestronglyMeasurable (.of_forall fun _ => gap_nonneg ..)).1 f

theorem tendsto_capped (f : excess 0 X Y ≠ ⊤) : Tendsto (capped · X Y) atTop (𝓝 (excess 0 X Y).toReal) :=
  toReal_excess 0 X Y ▸ intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gap f) tendsto_natCast_atTop_atTop

theorem Splitting.excess_eq (h : Splitting X Y g) (r : rk X + rk Y = 1) (l : 0 ≤ t) : excess t X Y = poleAt (-t) g := (h.excess_le t).antisymm <| by
  obtain e | n := eq_or_ne (excess t X Y) ⊤
  · simp [e]
  obtain ⟨g', k, le⟩ := exists_splitting l n
  have := rk_mono (le_inf (by simpa using ran_sub_le k.left h.left : ran (g - g') ≤ X) (ran_sub_le h.right k.right))
  rw [show rk (X ⊓ Y) = 0 by simpa [h.sup, r, -rk_eq_zero] using rk_sup_add_inf X Y, rk_ran, norm_le_zero_iff, sub_eq_zero] at this
  rwa [this]

end

theorem ae_ae_tendsto {U I : Type} [TopologicalSpace U] [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [SecondCountableTopology U]
    [OpensMeasurableSpace U] [MeasurableSpace I] {μ : Measure I} [IsFiniteMeasure μ] (ν : Measure U) [SFinite ν] {f : ℕ → U → I → ℝ}
    (c : ∀ k x, Continuous (f k · x)) (m : ∀ k u, AEMeasurable (f k u) μ)
    (h : ∀ u u', ∀ᵐ x ∂μ, ∃ c, Tendsto (f · u x) atTop (𝓝 c) ∧ Tendsto (f · u' x) atTop (𝓝 c)) : ∀ᵐ x ∂μ, ∃ c, ∀ᵐ u ∂ν, Tendsto (f · u x) atTop (𝓝 c) := by
  obtain e | ⟨⟨o⟩⟩ := isEmpty_or_nonempty U
  · exact .of_forall fun _ => ⟨0, .of_forall e.elim⟩
  have : IsFiniteMeasure μ.completion := ⟨measure_lt_top μ _⟩
  have j (k) := measurable_uncurry_of_continuous_of_measurable (α := NullMeasurableSpace I μ) (c k) fun u => (m k u).nullMeasurable.measurable'
  have : ∀ᵐ x ∂μ, ∀ᵐ u ∂ν, Tendsto (fun k => f k u x - f k o x) atTop (𝓝 0) :=
    (Measure.ae_ae_comm (μ := ν) (ν := μ.completion) (p := fun u x => Tendsto (fun k => f k u x - f k o x) atTop (𝓝 0))
      (measurableSet_tendsto (l := atTop) (𝓝 0) fun k => (j k).sub ((j k).comp ((measurable_const (a := o)).prodMk measurable_snd)))).1
      (.of_forall fun u => (h u o).mono fun x ⟨c, a, b⟩ => sub_self c ▸ a.sub b)
  filter_upwards [this, h o o] with x a ⟨c, t, _⟩
  exact ⟨c, a.mono fun u a => by simpa using a.add t⟩

variable {Ω : Lin}

namespace Cross
variable (c : Cross Ω) {B : Ω.Sub Unit}

def ratio (B : Ω.Sub Unit) : Ω.Sub (Unit ⊕ Unit) :=
  inter fun j => (c.x'.graph.relComp (c.b j).graph).relSymm.relComp ((B.comap (.fst - .snd)).relComp (c.x.graph.relComp (c.b j).graph))

theorem rel_ratio {y z} : (c.ratio B).Rel y z ↔ ∀ j, c.x (c.b j y) - c.x' (c.b j z) ∈ B := mem_inter.trans <| forall_congr' fun j => by
  have {y z} : (B.comap (.fst - .snd)).Rel y z ↔ y - z ∈ B := by simp [Lin.Sub.Rel]
  change Lin.Sub.Rel _ y z ↔ _
  simp [this]

theorem ratio_mem {Q : Class Ω} (b : ∀ j, Q (c.b j).graph) (x : Q c.x.graph) (x' : Q c.x'.graph) (m : Q B) : Q (c.ratio B) :=
  Q.inter fun j => Q.relComp (Q.relSymm (Q.relComp x' (b j))) (Q.relComp (Q.comap m) (Q.relComp x (b j)))

theorem e_b (j) : c.e * c.b j = c.b j := by simpa [Finset.mul_sum, ← mul_assoc, c.mul, -Fin.sum_univ_two] using congrArg (c.b j * ·) c.sum

theorem e_e : c.e * c.e = c.e := by nth_rw 1 [← c.left]; rw [mul_assoc, c.right, c.left]

variable [Ranked Ω]

theorem dist_ratio (B B' : Ω.Sub Unit) : dist (c.ratio B) (c.ratio B') ≤ 2 * dist B B' := by
  have e (X : Fin 2 → Ω.Sub (Unit ⊕ Unit)) : inter X = X 0 ⊓ X 1 := by ext; simp
  grw [ratio, ratio, e, e, dist_inf_inf, two_mul]
  gcongr <;> grw [dist_relComp, dist_self, dist_relComp, dist_self, dist_comap_le, zero_add, add_zero]

theorem exists_auto (i : IsCompl c.x'.range B) (s : c.x.range ⊔ B = ⊤) : ∃ m : Auto Ω, c.Gives B m ∧ m.1.graph = c.ratio B := by
  obtain ⟨m, d⟩ : ∃ m, m = ∑ j, c.a j * (c.e * projAlong i * c.x) * c.b j := ⟨_, rfl⟩
  have b (j) : c.b j * m = c.e * projAlong i * c.x * c.b j := by simp [d, Finset.mul_sum, ← mul_assoc, c.mul, c.e_e, -Fin.sum_univ_two]
  have r : c.b 0 * m * c.a 0 = c.e * projAlong i * c.x := by rw [b]; simp [mul_assoc, c.mul, c.x_e]
  have p (y) : c.x' (c.e (projAlong i y)) = projAlong i y := by
    obtain ⟨z, -, e⟩ := Lin.Map.mem_image.1 (projAlong_mem i y)
    rw [← e, ← Lin.Map.mul_apply _ c.e, c.left, ← Lin.Map.mul_apply, c.right]
  have g : m.graph = c.ratio B := rel_ext fun y z => by
    rw [rel_ratio, Lin.Map.rel_graph]
    refine ⟨fun e j => by rw [← e, ← Lin.Map.mul_apply _ _ m, b]; simp [p], fun h => ?_⟩
    have (j : Fin 2) : projAlong i (c.x (c.b j y)) = c.x' (c.b j z) := (projAlong_eq_iff i).2 ⟨Lin.Map.mem_image.2 ⟨_, trivial, rfl⟩, h j⟩
    have k := congrArg (· z) (show ∑ j, c.a j * (c.e * c.x' * c.b j) = 1 by simp only [c.left, c.e_b, c.sum])
    simpa [d, this] using k
  have u : Function.Surjective m := fun z => by
    have := fun j => Lin.Sub.mem_sup.1 (s.ge (show c.x' (c.b j z) ∈ (⊤ : Ω.Sub Unit) from trivial))
    simp only [Lin.Map.mem_image, Lin.Sub.mem_top, true_and, exists_exists_eq_and] at this
    choose y w n e using this
    refine ⟨∑ j, c.a j (y j), Lin.Map.rel_graph.1 (g ▸ c.rel_ratio.2 fun j => ?_)⟩
    simpa [← e, ← Lin.Map.mul_apply _ _ (c.a _), ← Lin.Map.mul_apply _ c.x, c.mul, c.x_e, DFunLike.ite_apply, apply_ite c.x, -Fin.sum_univ_two] using n j
  replace u : Function.Bijective m := ⟨(m.injective_iff_surjective rfl).2 u, u⟩
  refine ⟨Auto.ofMap m u, ⟨?_, by rw [Auto.val_ofMap, r, d]⟩, g⟩
  rw [Auto.val_ofMap, r, c.right]
  exact Lin.Map.image_le_iff.2 fun y _ => by simp [p]

end Cross

variable [Tensor Ω] {k F : SubField Ω} {β : Type} {h : β → Height k F} {s δ ε : ℝ}

theorem sizes_pow {M : Type*} [DivisionCommMonoid M] {S : Sizes M} [S.Cancels] {X : M} (h : S X s δ) (k : ℕ) : S (X ^ k) (k * s) (k * δ) := by
  induction k with
  | zero => simpa using S.one
  | succ k i => simpa [pow_succ, add_mul] using Sizes.Cancels.add i h

theorem sizes_move (h : Height k F) {a b : Auto Ω} {X : InvertibleMatrixClass Ω} {n : ℕ} (z : h.matrixSizes (matrixClass a ^ n * X) s δ) (f : F a.1.graph) (g : F b.1.graph) (x : X.Over F)
    (d : dist a.1.graph b.1.graph ≤ ε) : h.matrixSizes (matrixClass b ^ n * X) s (δ + n * ε) := by
  induction n generalizing X with
  | zero => simpa using z
  | succ n i =>
    rw [pow_succ, mul_assoc] at z
    have o := ((InvertibleMatrixClass.over_matrixClass_iff.2 g).pow n).mul x
    have := (i z ((InvertibleMatrixClass.over_matrixClass_iff.2 f).mul x)).2
    rw [mul_left_comm, InvertibleMatrixClass.map_mul _ (InvertibleMatrixClass.over_matrixClass_iff.2 f) o, InvertibleMatrixClass.map_matrixClass _ f] at this
    rw [pow_succ', mul_assoc, Height.matrixSizes_apply, InvertibleMatrixClass.map_mul _ (InvertibleMatrixClass.over_matrixClass_iff.2 g) o, InvertibleMatrixClass.map_matrixClass _ g, Nat.cast_succ, add_one_mul, ← add_assoc]
    exact ⟨(InvertibleMatrixClass.over_matrixClass_iff.2 g).mul o, this.move (by rwa [Auto.graph_map _ f, Auto.graph_map _ g, h.emb.dist_eq f g])⟩

theorem Near.move {m m' r r' : Auto Ω} {X Y : InvertibleMatrixClass Ω} {a n : ℕ} (z : Near h m m' X a n ε) (x : X.Over F) (f : F m.1.graph) (f' : F m'.1.graph) (g : F r.1.graph)
    (g' : F r'.1.graph) (d : dist m.1.graph r.1.graph ≤ δ) (d' : dist m'.1.graph r'.1.graph ≤ δ) (e : ∀ b, (h b).matrixSizes (X / Y) δ δ) (l : δ ≤ ε)
    (l' : 3 * (a * n) * δ ≤ ε) : Near h r r' Y a n (ε + ε) := fun b => by
  have p {m r : Auto Ω} (d : dist m.1.graph r.1.graph ≤ δ) (a : ℕ) : dist (m ^ a).1.graph (r ^ a).1.graph ≤ a * δ := by
    induction a with
    | zero => simp
    | succ a i => grw [pow_succ, pow_succ, Auto.graph_mul, Auto.graph_mul, dist_relComp, i, d, Nat.cast_succ, add_one_mul]
  have := sizes_move (h b) (b := r ^ a * r'⁻¹ ^ a) (ε := a * δ + a * δ) (z b) (Auto.mul_mem (Auto.pow_mem f a) (Auto.pow_mem (Auto.inv_mem f') a))
    (Auto.mul_mem (Auto.pow_mem g a) (Auto.pow_mem (Auto.inv_mem g') a)) (x.pow _).inv
    (by grw [Auto.graph_mul, Auto.graph_mul, dist_relComp, p d, p (by rw [Auto.graph_inv, Auto.graph_inv]; exact (dist_comap_le ..).trans d')])
  exact Sizes.mono _ (Sizes.Cancels.trans (Y := X ^ (a * n)) this (div_pow X Y _ ▸ sizes_pow (e b) _)) (by grw [l]; push_cast; linarith) (by push_cast; linarith)

variable [Complete Ω] [IsRich Ω] {J : Type} [Countable J] {𝒰 : Ultrafilter J} (S : ModeratePlaces h 𝒰)

theorem ae_capped {X Y : (FieldUltrapower 𝒰 Ω).Sub Unit} (a : sized 𝒰 h X) (b : sized 𝒰 h Y) (i : IsCompl Y X) :
    (∀ᵐ x ∂S.μ, excess 0 ((S.place x).point X) ((S.place x).point Y) ≠ ⊤) ∧
      ∀ k, AEMeasurable (fun x => capped k ((S.place x).point X) ((S.place x).point Y)) S.μ := by
  have e := (ae_pole S (hasMap_projAlong i b a)).mono fun x ⟨t, p⟩ => And.intro p fun s => Splitting.excess_eq (t := s)
    ⟨(ValuedPoint.Takes.one.sub t).ran_le_of_range (sized_le a) (Lin.Map.image_le_iff.2 fun _ _ => by simp),
      t.ran_le_of_range (sized_le b) (Lin.Map.image_le_iff.2 fun _ _ => by simp)⟩
    (by simp [(S.place x).point.rk_eq (sized_le a), (S.place x).point.rk_eq (sized_le b), rk_add_of_isCompl i.symm])
  have f := e.mono fun x e => (e.2 0 le_rfl).trans_ne (c := ⊤) (by rw [neg_zero]; exact e.1)
  have m (s) : Measurable fun x => (poleAt s ((S.place x).val (projAlong i))).toReal :=
    (S.lawMeasurable _).uncurry.ennreal_ofReal.lintegral_prod_right'.ennreal_toReal
  refine ⟨f, fun k => ((m (-0)).sub (m (-k))).aemeasurable.congr ?_⟩
  filter_upwards [e, f] with x e f
  rw [Pi.sub_apply, ← e.2 0 le_rfl, ← e.2 k k.cast_nonneg, toReal_excess, toReal_excess]
  exact intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_gap f) k.cast_nonneg

variable {I : Type*} {U : Type} [TopologicalSpace U] {L : Filter I} {c : I → Cross Ω} {K K' : I → Ω.Sub Unit} {B : U → I → Ω.Sub Unit} {X : U × U → J → InvertibleMatrixClass Ω}

variable (h 𝒰 L c K K' B X) in
structure Links : Prop where
  isFor (i) : (c i).IsFor k (K i) (K' i)
  mem (i) : F (c i).x.graph ∧ F (c i).x'.graph ∧ ∀ u, F (B u i)
  rk_eq (i) : rk (K i) = 2⁻¹ ∧ rk (K' i) = 2⁻¹ ∧ ∀ u, rk (B u i) = 2⁻¹
  compl (u i) : IsCompl (K i) (B u i) ∧ IsCompl (K' i) (B u i)
  fine : Fine L h K ∧ Fine L h K' ∧ (Fine L h fun i => (c i).x.graph) ∧ (Fine L h fun i => (c i).x'.graph) ∧ ∀ u, Fine L h (B u)
  continuous (u) : ∀ ε > 0, ∀ᶠ u' in 𝓝 u, ∀ i, dist (B u i) (B u' i) ≤ ε
  near (p : U × U) : ∀ ε > 0, ∃ᶠ n in atTop, ∃ a > 0, ∀ᶠ j in 𝒰, ∀ᶠ i in L, ∀ m m' : Auto Ω,
    m.1.graph = (c i).ratio (B p.1 i) → m'.1.graph = (c i).ratio (B p.2 i) → Near h m m' (X p j) a n ε

theorem Links.late [TopologicalSpace.MetrizableSpace U] [MeasurableSpace U] [SecondCountableTopology U] [OpensMeasurableSpace U] (ν : Measure U) [SFinite ν]
    (l : Links h 𝒰 L c K K' B X) (unit : ∀ p, IsBoundedSelfAgreeing h 𝒰 (X p))
    (cont : ∀ p, ∀ ε > 0, ∀ᶠ q in 𝓝 p, ∀ᶠ j in 𝒰, ∀ b, (h b).matrixSizes (X p j / X q j) ε ε) {g : S.Index → U → ℝ} (gc : ∀ x, Continuous (g x))
    (gm : ∀ u, Measurable (g · u)) (ord : ∀ p, ∀ᵐ x ∂S.μ, S.order (X p) x = g x p.1 - g x p.2) :
    ∀ᶠ f in late 𝒰 L, ∀ᵐ x ∂S.μ, ∃ κ, ∀ᵐ u ∂ν, letI v (Y : I → Ω.Sub Unit) := (S.place x).point (ulim 𝒰 fun j => Y (f j))
      Tendsto (fun k => 2 * (capped k (v (B u)) (v K) - capped k (v (B u)) (v K'))) atTop (𝓝 (g x u + κ)) := by
  choose m gives graph using fun u i => (c i).exists_auto ((l.isFor i).x' ▸ (l.compl u i).2) ((l.isFor i).x ▸ (l.compl u i).1.sup_eq_top)
  have mem (u i) : F (m u i).1.graph := graph u i ▸ (c i).ratio_mem (fun j => S.le ((l.isFor i).b j)) (l.mem i).1 (l.mem i).2.1 ((l.mem i).2.2 u)
  have near (N : ℕ) : ∀ᶠ f in Value.late 𝒰 L, ∀ p ∈ Set.univ, ∃ n ≥ N, ∃ a > 0, ∀ᶠ j in 𝒰, Near h (m p.1 (f j)) (m p.2 (f j)) (X p j) a n (2⁻¹ ^ N) :=
    eventually_forall_of_locally fun (p : U × U) _ => by
      have q : (0 : ℝ) < 2⁻¹ ^ N / 2 := by positivity
      obtain ⟨n, big, a, pos, z⟩ := (l.near p _ q).forall_exists_of_atTop N
      obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt q (3 * (a * n) + 1)
      have : 0 ≤ 3 * (a * n) * δ := by positivity
      refine ⟨_, (cont p δ δ0).and ((l.continuous p.1 _ (half_pos δ0)).prod_nhds (l.continuous p.2 _ (half_pos δ0))),
        (eventually_diagonal_of_eventually_eventually z).mono fun f z q ⟨e, d, d'⟩ _ => ⟨n, big, a, pos, e.mp (z.mono fun j z e => ?_)⟩⟩
      simpa only [add_halves] using (z _ _ (graph ..) (graph ..)).move ((unit p).over j) (mem ..) (mem ..) (mem q.1 (f j)) (mem q.2 (f j))
        (by grw [graph, graph, Cross.dist_ratio, d]; linarith) (by grw [graph, graph, Cross.dist_ratio, d']; linarith) e (by linarith) (by linarith)
  obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := l.fine
  filter_upwards [eventually_countable_forall.2 near, f₁.late, f₂.late, f₃.late, f₄.late,
    eventually_sized_ulim f₅ fun u ε p => ⟨_, l.continuous u ε p, .of_forall fun i u d => ⟨(l.mem i).2.2 u, d i⟩⟩] with f near sK sK' sx sx' sB
  have sm (u) : sized 𝒰 h (ultralimitAuto 𝒰 fun j => m u (f j)).graph := by
    have b (t) : sized 𝒰 h (ulim 𝒰 fun j => ((c (f j)).b t).graph) := le_sized S.le (SubField.uprod_ultralimit (.of_forall fun j => (l.isFor _).b t))
    simp only [graph_ultralimitAuto, graph, Cross.ratio, ultralimit_inter, ultralimit_relComp, ultralimit_relSymm, ultralimit_comap]
    exact Class.inter _ fun j => Class.relComp _ (Class.relSymm _ (Class.relComp _ sx' (b j))) (Class.relComp _ (Class.comap _ (sB u)) (Class.relComp _ sx (b j)))
  have compl {X Y : J → Ω.Sub Unit} (i : ∀ j, IsCompl (X j) (Y j)) : IsCompl (ulim 𝒰 X) (ulim 𝒰 Y) :=
    .of_eq (by simp [← ultralimit_inf, (i _).inf_eq_bot]) (by simp [← ultralimit_sup, (i _).sup_eq_top])
  choose fin meas using fun u => ae_capped S (sB u) sK (compl fun j => (l.compl ..).1)
  choose fin' meas' using fun u => ae_capped S (sB u) sK' (compl fun j => (l.compl ..).2)
  have cB (x) := (S.place x).point.continuous (fun u => sized_le (sB u)) <| Metric.continuous_iff'.2 fun u ε p =>
    (l.continuous u _ (half_pos p)).mono fun u' d => (dist_comm ..).trans_lt ((dist_ultralimit_le (.of_forall fun j => d (f j))).trans_lt (half_lt_self p))
  refine (ae_ae_tendsto ν (f := fun k u x => letI v (Y : I → Ω.Sub Unit) := (S.place x).point (ulim 𝒰 fun j => Y (f j))
      2 * (capped k (v (B u)) (v K) - capped k (v (B u)) (v K')) - g x u)
    (fun k x => ((((continuous_capped ..).comp (cB x)).sub ((continuous_capped ..).comp (cB x))).const_mul 2).sub (gc x))
    (fun k u => (((meas u k).sub (meas' u k)).const_mul 2).sub (gm u).aemeasurable) fun u u' => ?_).mono
    fun x => .imp fun κ a => a.mono fun u t => by simpa using t.const_add (g x u)
  have le (p : U × U) := ae_order_le S (unit p) (fun j => mem ..) (fun j => mem ..) (sm p.1) (sm p.2) fun N => near N p trivial
  filter_upwards [le (u, u'), le (u', u), ord (u, u'), ord (u', u), fin u, fin u', fin' u, fin' u', ae_hasMean S (sm u), ae_hasMean S (sm u'), ae_pole S (sm u),
    ae_pole S (sm u'), ae_cross S (fun j => l.isFor (f j)) (rk_ultralimit_eq (by simp [l.rk_eq])) (rk_ultralimit_eq (by simp [l.rk_eq])) (sized_le sx) sx']
    with x a a' o o' w w' z z' μ μ' t t' ⟨κ, H⟩
  have e (u t μ) := H _ _ ((S.place x).val (ultralimitAuto 𝒰 fun j => m u (f j))) (sized_le (sB u)) (rk_ultralimit_eq (by simp [l.rk_eq])) (fun j => gives u (f j)) t μ _ _ rfl rfl
  refine ⟨_, (((tendsto_capped w).sub (tendsto_capped z)).const_mul 2).sub_const _, ?_⟩
  convert (((tendsto_capped w').sub (tendsto_capped z')).const_mul 2).sub_const (g x u') using 2
  linarith [e u t.1 μ w z, e u' t'.1 μ' w' z']

end Grand.Value
