import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']
  {U U' Z Z' : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]} {L : Submodule ℤ (n × X.Φ → ℂ)}

namespace TowerAvatar
variable {x t : n → Af k} {G : (n × X.Φ → ℂ) → ℂ}
variable (X) in
abbrev fl (x : n → Af k) : Filter (n → k) := (𝓝 x).comap X.co

theorem dense_co : DenseRange (X.co (n := n)) :=
  DenseRange.piMap fun _ => X.b⁻¹.mulLeft.surjective.denseRange.comp denseRange_algebraMap (continuous_const_mul _)
instance : (fl X x).NeBot := comap_neBot fun _ => dense_co.mem_nhds
theorem at_co {P : (n → k) → Prop} {y} (h : ∀ᶠ z in fl X (X.co y), P z) : P y := let ⟨_, a, b⟩ := h; b (mem_preimage.2 (mem_of_mem_nhds a))
theorem near {P : (n → k) → Prop} (h : ∀ᶠ y in fl X x, P y) : ∀ᶠ x' in 𝓝 x, ∀ᶠ y in fl X x', P y := by
  simp only [eventually_comap] at h ⊢; exact h.eventually_nhds
theorem tendsto_approxFilter_of_continuous {f : (n → k) → n' → k} {g : (n → Af k) → n' → Af k} (c : Continuous g) (h : ∀ y, X.co (f y) = g (X.co y)) (x) :
    Tendsto f (fl X x) (fl X (g x)) := tendsto_comap_iff.2 (((c.tendsto x).comp tendsto_comap).congr fun y => (h y).symm)
theorem exists_add_of_frequently_approxFilter {P Q R : (n → k) → Prop} (a : ∀ᶠ y in fl X x, P y) (b : ∃ᶠ y in fl X t, Q y) (c : ∀ᶠ y in fl X (x + t), R y) :
    ∃ y s, P y ∧ Q s ∧ R (y + s) := by
  obtain ⟨s, b, c⟩ := (b.and_eventually ((tendsto_comap.const_add x).eventually (near c))).exists
  obtain ⟨y, a, c⟩ := (a.and ((tendsto_approxFilter_of_continuous (continuous_add_const (X.co s)) (fun y => map_add _ y s) x).eventually c)).exists
  exact ⟨y, s, a, b, c⟩
theorem small (hL : tors L = X.M n) : ∀ᶠ t in 𝓝 0, ∀ᶠ y in fl X t, emb X.Φ y ∈ L := near (X.lat_mem_nhds hL)
theorem cauchy (hL : tors L = X.M n) (x) : ∀ᶠ y in fl X x, ∀ᶠ y' in fl X x, emb X.Φ (y' - y) ∈ L := by
  have c : Tendsto X.co (fl X x) (𝓝 x) := tendsto_comap
  have : Tendsto (fun a => a.2 - a.1) (fl X x ×ˢ fl X x) (fl X 0) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using (c.comp tendsto_snd).sub (c.comp tendsto_fst))
  exact (this.eventually (X.lat_mem_nhds hL)).curry

theorem mem_tube_iff_frequently {c : Chart X.ι L} : x ∈ X.tube c ↔ ∃ᶠ y in fl X x, emb X.Φ y ∈ c.tube := by
  simp [tube, mem_closure_iff_frequently, and_comm]
theorem ev_tube (hL : tors L = X.M n) {c : Chart X.ι L} : x ∈ X.tube c ↔ ∀ᶠ y in fl X x, emb X.Φ y ∈ c.tube := by
  refine mem_tube_iff_frequently.trans ⟨fun h => ?_, (·.frequently)⟩
  obtain ⟨y, a, b⟩ := (h.and_eventually (cauchy hL x)).exists
  exact b.mono fun z h => by simpa using c.add_mem_tube a h
theorem add_tube (hL : tors L = X.M n) {c : Chart X.ι L} (hx : x ∈ X.tube c) (ht : ∃ᶠ y in fl X t, emb X.Φ y ∈ L) : x + t ∈ X.tube c :=
  mem_tube_iff_frequently.2 fun h => let ⟨y, s, a, b, e⟩ := exists_add_of_frequently_approxFilter ((ev_tube hL).1 hx) ht h; e (by simpa using c.add_mem_tube a b)

theorem uniform (h : X.IsTube U) (t) : ∀ᶠ s in 𝓝 t, ∀ x, x + s ∈ U ↔ x + t ∈ U := by
  obtain ⟨L, hL, c, rfl⟩ := h
  filter_upwards [((continuous_sub_left t).tendsto' t 0 (sub_self t)).eventually (small hL),
    ((continuous_sub_right t).tendsto' t 0 (sub_self t)).eventually (small hL)] with s a b x
  exact ⟨fun h => by simpa using add_tube hL h a.frequently, fun h => by simpa using add_tube hL h b.frequently⟩

theorem exists_sub {P : (n → Af k) → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ S : Submodule (𝓞 k) (n → Af k), IsCompact (S : Set (n → Af k)) ∧ IsOpen (S : Set (n → Af k)) ∧ ∀ t ∈ S, P t := by
  obtain ⟨m, hm, h⟩ := (hasBasis_box 0).mem_iff.1 h
  have e (y : n → Af k) : y ∈ box univ 0 (m : k) ↔ ∀ i w, Valued.v (y i w) ≤ w.valuation k m := by
    simp [box, show ∀ w, (0 : Af k) w = 0 from fun _ => rfl]
  refine ⟨⟨⟨⟨box univ 0 (m : k), fun a b => (e _).2 fun i w => Valued.v.map_add_le ((e _).1 a i w) ((e _).1 b i w)⟩, by simp [box]⟩,
    fun a y b => (e _).2 fun i w => le_trans ?_ ((e _).1 b i w)⟩, isCompact_box _ _, (isClopen_box _ _ (mod_cast hm)).2, h⟩
  rw [Pi.smul_apply, Algebra.smul_def]
  exact (Valued.v.map_mul (algebraMap (𝓞 k) (Af k) a w) (y i w)).trans_le (mul_le_of_le_one_left' (w.coe_mem_adicCompletionIntegers a))

variable (X) in
def Reg (V : Set (n × X.Φ → ℂ)) (G : (n × X.Φ → ℂ) → ℂ) : Prop := ∃ L, tors L = X.M n ∧ IsReg L V G

theorem tors_inf' {L'} (h : tors L = X.M n) (h' : tors L' = X.M n) : tors (L ⊓ L') = X.M n := by simp [tors_inf, h, h']

theorem exists_mul (h : IsLat L) {m : ℕ} (hm : m ≠ 0) : ∃ L', IsLat L' ∧ L' ≤ L ∧ tors L' = tors L ∧ ∀ b ∈ L', ∃ a ∈ L, m • a = b := by
  let L' := L.map (m • LinearMap.id (R := ℤ))
  have le : L' ≤ L := Submodule.map_le_iff_le_comap.2 fun _ h => nsmul_mem h m
  have ge : tors L ⊆ tors L' := fun x ⟨r, a, b⟩ => ⟨m * r, mul_ne_zero hm a, _, b, (mul_smul m r x).symm⟩
  exact ⟨L', h.of_nsmul hm (fun _ a => nsmul_mem (le a) m) fun _ a => ge (mem_tors a), le, (tors_mono le).antisymm ge, fun _ => id⟩

variable (X) in
structure Mor (f : (n' → k) → n → k) (g : (n' → Af k) → n → Af k) : Prop where
  tendsto : ∀ x, Tendsto f (fl X x) (fl X (g x))
  chart : ∀ L, tors L = X.M n → ∀ c : Chart X.ι L, ∃ L', tors L' = X.M n' ∧ ∃ c' : Chart X.ι L', (∀ y, emb X.Φ y ∈ c'.tube ↔ emb X.Φ (f y) ∈ c.tube) ∧
    ∀ G, Reg X c.gen G → ∃ G', Reg X c'.gen G' ∧ ∀ y, G' (emb X.Φ y) = G (emb X.Φ (f y))

theorem Mor.isTube {f : (n' → k) → n → k} {g} (m : Mor X f g) (h : X.IsTube U) : X.IsTube (g ⁻¹' U) := by
  obtain ⟨L, hL, c, rfl⟩ := h
  obtain ⟨L', h', c', e, -⟩ := m.chart L hL c
  refine ⟨L', h', c', Set.ext fun x => Iff.trans ?_ mem_tube_iff_frequently.symm⟩
  simp only [e]
  exact ⟨fun h => ((m.tendsto x).eventually ((ev_tube hL).1 h)).frequently, fun h => mem_tube_iff_frequently.2 ((m.tendsto x).frequently h)⟩

variable (X) in
def mat (A : Matrix n n' k) : Matrix (n × X.Φ) (n' × X.Φ) ℂ := blockDiagonal fun σ => A.map σ.1
theorem mat_apply (A : Matrix n n' k) (z a) : (mat X A *ᵥ z) a = ∑ j, a.2.1 (A a.1 j) * z (j, a.2) := by
  simp [mat, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
theorem mat_emb (A : Matrix n n' k) (y) : mat X A *ᵥ emb X.Φ y = emb X.Φ (A *ᵥ y) := by ext; rw [mat_apply]; simp [emb, mulVec, dotProduct]
theorem tendsto_mulVec_fl (A : Matrix n n' k) (x) : Tendsto (A *ᵥ ·) (fl X x) (fl X (A.map (algebraMap k _) *ᵥ x)) :=
  tendsto_approxFilter_of_continuous (continuous_const.matrix_mulVec continuous_id) (fun y => funext fun i => by simp [co, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]) x

theorem exists_into (A : Matrix n n' k) (hL : tors L = X.M n) : ∃ L', IsLat L' ∧ tors L' = X.M n' ∧ ∀ a ∈ L', mat X A *ᵥ a ∈ L := by
  have s := X.isLevel_std (n := n')
  obtain ⟨m, hm, h⟩ := exists_nsmul_le (L' := L.comap ((mat X A).mulVecLin.restrictScalars ℤ)) s.lat.fg fun a ha => by
    obtain ⟨y, rfl⟩ := s.tors.le (mem_tors ha)
    obtain ⟨m, hm, h⟩ := hL.ge ⟨_, (mat_emb A y).symm⟩
    exact ⟨m, hm, by rwa [Submodule.mem_comap, map_nsmul]⟩
  obtain ⟨L', a, -, b, c⟩ := exists_mul s.lat hm
  exact ⟨L', a, b.trans s.tors, fun z hz => by obtain ⟨z, q, rfl⟩ := c z hz; exact h z q⟩

theorem mor_mat (A : Matrix n n' k) (hA : Function.Injective A.mulVec) : Mor X (A *ᵥ ·) (A.map (algebraMap k (Af k)) *ᵥ ·) := by
  have := Classical.decEq n; have := Classical.decEq n'
  have inj : Function.Injective (mat X A).mulVec := by
    obtain ⟨g, hg⟩ := (toLin' A).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
    have e : g.toMatrix' * A = 1 := by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hg
    refine Function.LeftInverse.injective (g := (mat X g.toMatrix').mulVec) fun z => ?_
    simp only [mulVec_mulVec, mat, ← blockDiagonal_mul, ← Matrix.map_mul, e]; simp [← Pi.one_def]
  refine ⟨tendsto_mulVec_fl A, fun L hL c => ?_⟩
  obtain ⟨L', l, t, h⟩ := exists_into A hL
  refine ⟨L', t, c.comap _ inj l h, fun y => by simp [Chart.tube, Chart.comap, normalizedValue_comp_mulVec, mat_emb, t, hL, M], ?_⟩
  rintro G ⟨L, hL, H, o, a, ha, b, hb, e⟩
  obtain ⟨L', l, t, h⟩ := exists_into A hL
  exact ⟨fun z => G (mat X A *ᵥ z), ⟨L', t, _, ⟨l, posDef_pullbackHermitianForm inj o.pos, fun a ha b hb => by simpa using o.even _ (h a ha) _ (h b hb)⟩,
    _, comp_mem_theta ha _ h, _, comp_mem_theta hb _ h, fun z => e _⟩, by simp [mat_emb]⟩

theorem exists_shift {H a} (o : IsPol L H) (ha : a ∈ tors L) : ∃ L', IsPol L' H ∧ tors L' = tors L ∧ ∀ θ ∈ theta L H, shift H a θ ∈ theta L' H := by
  obtain ⟨m, hm, ha⟩ := ha
  obtain ⟨L', l, le, t, h⟩ := exists_mul o.lat hm
  refine ⟨L', o.mono l le, t, fun θ hθ => ⟨fun z => ?_, fun b hb => ?_⟩⟩
  · have : AnalyticAt ℂ (herm H · a) z := ((dotProductBilin ℂ ℂ).flip (H *ᵥ star a)).toContinuousLinearMap.analyticAt z
    exact ((analyticAt_const.mul this).add analyticAt_const).neg.cexp.mul ((hθ.1 _).comp (analyticAt_id.add analyticAt_const))
  conv_rhs => rw [← hθ.2 b (le hb)]
  obtain ⟨b, q, rfl⟩ := h b hb
  rw [shift_shift o.pos.1, shift_shift o.pos.1, add_comm]
  congr 1
  simpa only [phase, herm_nsmul_left, herm_nsmul_right] using (o.phase_eq_one q ha).trans (o.phase_eq_one ha q).symm

theorem mor_add (s : n → k) : Mor X (· + s) (· + X.co s) := by
  refine ⟨tendsto_approxFilter_of_continuous (continuous_add_const _) fun y => map_add _ y s, fun L hL c => ?_⟩
  have hs := hL.ge ⟨s, rfl⟩
  obtain ⟨L', o, t, h⟩ := exists_shift c.pol hs
  have e (x) (hx : x ∈ tors L) : ‖X.ι (normalisedValue c.H (shift c.H (emb X.Φ s) c.θ) x)‖ = ‖X.ι (normalisedValue c.H c.θ (x + emb X.Φ s))‖ := by
    simp [normalizedValue_shift c.pol.pos.1, c.pol.norm_phase hx hs]
  refine ⟨L', t.trans hL, ⟨_, _, o, h _ c.int.mem, fun x hx => (e x (t.le hx)).trans_le (c.int.le _ (add_mem_tors (t.le hx) hs))⟩,
    fun y => by simp [Chart.tube, e _ (hL.ge ⟨y, rfl⟩), t, hL, M, ← map_add], ?_⟩
  rintro G ⟨L, hL, H, o, a, ha, b, hb, e⟩
  obtain ⟨L', o, t, h⟩ := exists_shift o (hL.ge ⟨s, rfl⟩)
  exact ⟨fun z => G (z + emb X.Φ s), ⟨L', t.trans hL, H, o, _, h a ha, _, h b hb, fun z hz => by
    simpa [shift_apply, mul_div_mul_left] using e _ (right_ne_zero_of_mul hz)⟩, by simp⟩

theorem neg_zeroAt {S} (h : t ∈ zeroAt S) : -t ∈ zeroAt S := fun i w hw => neg_eq_zero.2 (h i w hw)

theorem compact_trans {S : Smoothing k n} (hS : S.Good X) : IsCompact S.trans := by
  classical
  let f : (n → S.w.adicCompletion k) →+ n → Af k := .mk' (fun μ i => RestrictedProduct.single (fun w : Pl k => w.adicCompletionIntegers k) S.w (μ i))
    fun _ _ => funext fun _ => RestrictedProduct.single_add ..
  have e (μ i w) : f μ i w = Pi.single (M := fun w : Pl k => w.adicCompletion k) S.w (μ i) w := rfl
  convert hS.Λ_compact.image (continuous_of_continuousAt_zero f ((hasBasis_box _).tendsto_right_iff.2 fun m hm => ?_))
  · refine Subset.antisymm (fun t h => ⟨_, h.2, funext fun i => DFunLike.ext _ _ fun w => ?_⟩) (image_subset_iff.2 fun μ h =>
      ⟨fun i w hw => (e ..).trans (Pi.single_eq_of_ne hw _), by simpa [e] using h⟩)
    obtain rfl | ne := eq_or_ne w S.w
    exacts [by simp [e], by simp [e, ne, h.1 i w ne]]
  refine eventually_all.2 fun i => (((continuous_apply i).norm.tendsto 0).eventually (ge_mem_nhds
    (a := ‖algebraMap k (S.w.adicCompletion k) m‖) (by rw [Pi.zero_apply, norm_zero, norm_pos_iff, _root_.map_ne_zero]; exact mod_cast hm))).mono fun μ h w _ => ?_
  rw [e, e]
  obtain rfl | ne := eq_or_ne w S.w
  exacts [by simpa using (Valued.toNormedField.norm_le_iff.1 h).trans_eq (S.w.valuedAdicCompletion_eq_valuation' (m : k)), by simp [ne]]
end TowerAvatar
open TowerAvatar

theorem co_mem_tube (hL : tors L = X.M n) (c : Chart X.ι L) (x : n → k) : X.co x ∈ X.tube c ↔ emb X.Φ x ∈ c.tube :=
  ⟨fun h => at_co (y := x) ((ev_tube hL).1 h), fun h => subset_closure ⟨x, h, rfl⟩⟩

theorem IsTube.isClopen (h : X.IsTube U) : IsClopen U :=
  ⟨by obtain ⟨_, _, _, rfl⟩ := h; exact isClosed_closure, isOpen_iff_eventually.2 fun x hx => (uniform h x).mono fun _ e => by simpa [hx] using e 0⟩

theorem TowerAvatar.exists_inter {L'} (h : tors L = X.M n) (h' : tors L' = X.M n) (c : Chart X.ι L) (c' : Chart X.ι L') :
    ∃ d : Chart X.ι (L ⊓ L'), X.tube c ∩ X.tube c' = X.tube d ∧ d.gen = c.gen ∩ c'.gen := by
  have l := c.pol.lat.inf (h.trans h'.symm)
  have t := tors_inf' h h'
  refine ⟨(c.down l inf_le_left).mul (c'.down l inf_le_right), Set.ext fun x => ?_, by simp⟩
  rw [ev_tube t, Chart.tube_mul, c.tube_down _ _ (t.trans h.symm), c'.tube_down _ _ (t.trans h'.symm)]
  exact ((ev_tube h).and (ev_tube h')).trans eventually_and.symm

theorem IsTube.inter (h : X.IsTube U) (h' : X.IsTube U') : X.IsTube (U ∩ U') := by
  obtain ⟨⟨L, a, c, rfl⟩, L', b, c', rfl⟩ := And.intro h h'
  exact ⟨_, tors_inf' a b, (exists_inter a b c c').imp fun _ => (·.1)⟩

theorem TowerAvatar.add_conn (l : X.IsLevel L) {S : Submodule (𝓞 k) (n → Af k)} (o : IsOpen (S : Set (n → Af k)))
    (e : ∀ x, X.IsConn L x ↔ ∃ z ∈ S, X.co x - z ∈ zeroAt X.connᶜ) {c : Chart X.ι L} {x s t} (hx : x ∈ X.tube c) (hs : s ∈ S)
    (ht : t ∈ zeroAt X.connᶜ) : x + (s + t) ∈ X.tube c := mem_tube_iff_frequently.2 fun h => by
  obtain ⟨y, u, a, b, n⟩ := exists_add_of_frequently_approxFilter ((ev_tube l.tors).1 hx) ((tendsto_comap.sub_const t).eventually (o.eventually_mem (by simpa using hs))).frequently h
  exact n (IsConn.congr X l c ((e _).2 ⟨_, b, by simpa using ht⟩) a).1

theorem IsTube.add_mem (h : X.IsTube U) {x t : n → Af k} (hx : x ∈ U) (ht : t ∈ zeroAt X.connᶜ) : x + t ∈ U := by
  obtain ⟨L, hL, c, rfl⟩ := h
  obtain ⟨S, cp, o, s⟩ := exists_sub (small hL)
  obtain ⟨L', l, m, e⟩ := X.exists_level S cp o
  have le : L' ≤ L := fun a h => by obtain ⟨y, rfl⟩ := l.tors.le (mem_tors h); exact at_co (y := y) (s _ ((m y).1 h))
  rw [tube, ← c.tube_down l.lat le (l.tors.trans hL.symm)] at hx ⊢
  exact zero_add t ▸ add_conn l o e hx S.zero_mem ht

theorem IsTube.translate (h : X.IsTube U) (t : n → Af k) : X.IsTube ((· + t) ⁻¹' U) := by
  obtain ⟨s, e⟩ := ((uniform h t).comap X.co).exists
  convert (mor_add s).isTube h using 1
  exact (Set.ext e).symm

theorem exists_tube (h : X.IsFin Z) (h' : X.IsFin Z') (hd : Disjoint Z Z') : ∃ U, X.IsTube U ∧ Z ⊆ U ∧ Disjoint U Z' := by
  classical
  obtain ⟨⟨Z, c, o, rfl⟩, Z', c', o', rfl⟩ := And.intro h h'
  obtain ⟨V, hV, sub⟩ := compact_open_separated_add_right c o subset_rfl
  obtain ⟨S, cp, oS, s⟩ := exists_sub hV
  obtain ⟨L, l, -, e⟩ := X.exists_level S cp oS
  have cov {Z : Set (n → Af k)} (c : IsCompact Z) (o : IsOpen Z) : ∃ A : Finset (n → k), (∀ a ∈ A, X.co a ∈ Z) ∧ ∀ z ∈ Z, ∃ a ∈ A, z - X.co a ∈ S := by
    obtain ⟨A, a, f, b⟩ := c.elim_finite_subcover_image (b := X.co ⁻¹' Z) (fun a _ => oS.preimage (continuous_sub_right (X.co a))) fun z hz => by
      simpa using (dense_co (X := X)).exists_mem_open (o.inter (oS.preimage (continuous_sub_left z))) ⟨z, hz, by simp⟩
    exact ⟨f.toFinset, fun _ h => a (by simpa using h), fun z hz => by simpa using b hz⟩
  obtain ⟨A, A1, A2⟩ := cov c o
  obtain ⟨B, B1, B2⟩ := cov c' o'
  obtain ⟨d, d1, -, d2⟩ := X.exists_chart l A B ∅ (fun a ha b hb h => by
    obtain ⟨z, hz, h⟩ := (e _).1 h
    refine hd.notMem_of_mem_left (a := X.co b) ⟨_, sub (Set.add_mem_add (A1 a ha) (s _ (neg_mem hz))), ?_⟩ ⟨_, B1 b hb, fun _ _ _ => sub_self _⟩
    convert neg_zeroAt h using 1; rw [map_sub]; abel) (by simp)
  refine ⟨_, ⟨L, l.tors, d, rfl⟩, fun x ⟨z, hz, h⟩ => ?_, disjoint_left.2 fun x hx ⟨z, hz, h⟩ => ?_⟩
  · obtain ⟨a, ha, m⟩ := A2 z hz
    simpa using add_conn l oS e ((co_mem_tube l.tors d a).2 (d1 a ha)) m h
  · obtain ⟨a, ha, m⟩ := B2 z hz
    exact d2 a ha (d.tube_subset_gen ((co_mem_tube l.tors d a).1 (by simpa using add_conn l oS e hx (neg_mem m) (neg_zeroAt h))))
end ArtinSoluble.Z.K.CMTypeData
