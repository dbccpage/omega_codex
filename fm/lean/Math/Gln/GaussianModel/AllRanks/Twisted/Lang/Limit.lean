import Gln.GaussianModel.AllRanks.Twisted.Lang.Factors
import Gln.GaussianModel.AllRanks.Twisted.Lang.Kernels
import Gln.GaussianModel.AllRanks.Twisted.Lang.PlaneEquidistribution

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Mirror Lin.Sub Far Function MeasureTheory
open RankTwoForms.Planes hiding Frame
open Finset hiding mem_pow mem_inf
open ZMod (toCircle)
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] (m : Crossings W n) [Tensor Ω] [Complete Ω] [IsRich Ω] {P ι : Type} [Finite ι]
  [MulAction (Addr n) P] [Points (Addr n) P] {C : Maass.Curve Ω (Addr n) P} [C.IsAdditive] (v : C.Var) {t μ δ : ℝ}

def share {p} (c : Crossing n p) (w : ℝ) (ψ : Addr n → ℝ) (j : ZMod p) : ℝ := orders c (ψ <| shift ·) j / (w * density c.g)

structure Setting where
  emb : SitedFieldEmbedding m.field Ω
  const : emb.range ≤ v.const
  (Q Q' : ∀ i, Width (deepScale τ (m.p i)))
  [linear : ∀ i, (Q i).Linear]
  [linear' : ∀ i, (Q' i).Linear]
  B (i) : Board (Q i) (Q' i) (m.𝕜 i)
  g : Graded v
  T : Frame Ω (Addr n) (Addr n)
  pos : 0 < T.width
  pos' : 0 < g.T.width
  unit_eq : T.unit = T.width⁻¹
  scale_eq (i) : (Q' i).scale = (Q i).scale * (g.T.width * density (m.c i).h / T.width)
  line_le (i) : (B i).line.sites ⊆ g.T.sites ∪ g.sites
  fibre_le (i) : (B i).fibre.sites ∪ (B i).new ⊆ g.sites
  line_eq (ψ : Profile (Addr n)) (u : ℝ) :
    g.T.K (ψ.about v.base) ⊓ g.polys u = emb (ulim m.𝒰 fun i => (B i).line.residueOrderPolys (u / g.T.width) (share (m.c i).swap g.T.width (dualProfile ψ)))
  fibre_eq (ψ : Profile (Addr n)) : T.K ψ = emb (ulim m.𝒰 fun i => (B i).fibre.residueOrderPolys 1 (share (m.c i) T.width ψ))

attribute [instance] Setting.linear Setting.linear'

theorem share_nonneg {p} (c : Crossing n p) (z : 0 < t) (ψ : Profile (Addr n)) : 0 ≤ share c t ψ := fun _ =>
  div_nonneg (orders_nonneg _ (by simp) _) (mul_pos z (density_pos _)).le

theorem tendsto_share (w) (ψ : Profile (Addr n)) : Tendsto (fun i => ∑ j, share (m.c i) w ψ j) m.𝒰 (𝓝 (ψ.mass / w)) := by
  let F : ContinuousProfile n := ⟨⟨(ψ <| shift ·), by fun_prop⟩, ψ.hasCompactSupport.comp_homeomorph shift⟩
  rw [ψ.mass_eq_integral, ← integral_shift]
  refine (((tendsto_finsum F).comp m.tendsto_g).div_const w).congr fun i => ?_
  simp only [share, ← sum_div, comp_apply, div_div, mul_comm w]
  exact congrArg (· / _) ((sum_orders _ (summable_of_compact F.hasCompactSupport (subset_tsupport F) _)).trans
    (tsum_eq_finsum ((finite_address _ F.hasCompactSupport).subset fun _ h => subset_tsupport F h))).symm

theorem eventually_share_le {K} (k : IsCompact K) {w : ℝ} (p : 0 < w) : ∀ᶠ i in m.𝒰, ∀ (ψ : Addr n → ℝ) t j, support (ψ <| shift ·) ⊆ K → 0 ≤ t → (∀ u, ψ u ≤ t) →
    share (m.c i) w ψ j ≤ t / (w * density (m.c i).g) := (eventually_distinct m k).mono fun _ i _ _ _ s z l =>
  div_le_div_of_nonneg_right (orders_le _ i s z fun _ _ _ => l _) (mul_pos p (density_pos _)).le

theorem eventually_div_le_one (t) {w : ℝ} (p : 0 < w) : ∀ᶠ i in m.𝒰, t / (w * density (m.c i).g) ≤ 1 :=
  (tendsto_const_nhds.div_atTop ((tendsto_density.comp m.tendsto_g).const_mul_atTop p)).eventually_le_const one_pos

namespace Setting
variable {m v} (s : Setting m v) {a b : ∀ i, Square (s.Q i)}

def lim (X : ∀ i, (m.𝕜 i).k.Sub ι) : Ω.Sub ι := s.emb (ulim m.𝒰 X)

section
variable {X Y : ∀ i, (m.𝕜 i).k.Sub ι}

theorem const_lim : v.const (s.lim X) := s.const ⟨_, trivial, rfl⟩
theorem sites_le (i) : (s.B i).sites ∪ (s.B i).new ⊆ s.g.T.sites ∪ s.g.sites := by rw [Product.sites]; sites [s.line_le i, s.fibre_le i]
theorem hasLim (o : ∀ i, On ((s.B i).sites ∪ (s.B i).new) (X i)) : HasLim X := .of_on (s.g.T.countable.union s.g.countable) fun i => On.mono (o i) (s.sites_le i)

theorem on_lim (o : ∀ i, On ((s.B i).sites ∪ (s.B i).new) (X i)) : On (s.g.T.sites ∪ s.g.sites) (s.lim X) :=
  have := s.hasLim o; s.emb.on (on_ultralimit (.of_forall fun i => On.mono (o i) (s.sites_le i)))

theorem fibre_lim (o : ∀ i, On ((s.B i).fibre.sites ∪ (s.B i).new) (X i)) : s.g.fibre (s.lim X) :=
  have o i := On.mono (o i) (s.fibre_le i); have := HasLim.of_on s.g.countable o; ⟨s.const_lim, s.emb.on (on_ultralimit (.of_forall o))⟩

variable [HasLim X] [HasLim Y]

theorem lim_mono (l : ∀ᶠ i in m.𝒰, X i ≤ Y i) : s.lim X ≤ s.lim Y := s.emb.mono (ultralimit_mono₄ l)
theorem lim_inf : s.lim X ⊓ s.lim Y = s.lim fun i => X i ⊓ Y i := by simp [lim]
theorem tendsto_rk : Tendsto (fun i => rk (X i)) m.𝒰 (𝓝 (rk (s.lim X))) := s.emb.rk_eq (ulim m.𝒰 X) ▸ tendsto_rk_ultralimit _ X
theorem rk_lim (h : Tendsto (fun i => rk (X i)) m.𝒰 (𝓝 t)) : rk (s.lim X) = t := tendsto_nhds_unique s.tendsto_rk h

end

instance : HasLim fun i => ((s.B i).op (a i)).graph := s.hasLim fun _ => Board.on_op ..
instance (u : _ → ℝ) (o : ∀ i, _ → ℝ) : HasLim fun i => (s.B i).line.residueOrderPolys (u i) (o i) := s.hasLim fun _ => On.inl (On.inl (Ordinary.Frame.on_residueOrderPolys _))
instance (u : _ → ℝ) (o : ∀ i, _ → ℝ) : HasLim fun i => (s.B i).fibre.residueOrderPolys (u i) (o i) := s.hasLim fun _ => On.inl (On.inr (Ordinary.Frame.on_residueOrderPolys _))
instance (u : _ → ℝ) : HasLim fun i => (s.B i).line.polys Unit (u i) := s.hasLim fun _ => On.inl (On.inl (Ordinary.Frame.on_polys_unit _))
instance (u : _ → ℝ) : HasLim fun i => (s.B i).fibre.polys Unit (u i) := s.hasLim fun _ => On.inl (On.inr (Ordinary.Frame.on_polys_unit _))

section
variable (φ : ∀ i, (m.𝕜 i).k.Map Unit Unit) [HasLim fun i => (φ i).graph] {X : ∀ i, (m.𝕜 i).k.Sub Unit} [HasLim X]

def map : Ω.Map Unit Unit := s.emb.onMap (ultralimitMap m.𝒰 φ)

theorem graph_map : (s.map φ).graph = s.lim fun i => (φ i).graph := by simp [lim, map]
theorem preimage_lim : (s.map φ).preimage (s.lim X) = s.lim fun i => (φ i).preimage (X i) := by simp [lim, map]
theorem range_map : (s.map φ).range = s.lim fun i => (φ i).range := by simp [lim, map]
theorem ker_map : (s.map φ).ker = s.lim fun i => (φ i).ker := by simp [lim, map]

end

def op : (∀ i, Square (s.Q i)) →+* Ω.Map Unit Unit := .mk' ⟨⟨fun a => s.map fun i => (s.B i).op (a i),
  Lin.Map.graph_injective (by simp only [graph_map, Pi.one_apply, RingHom.map_one, ← Lin.Map.ofMat_one, Lin.Map.graph_ofMat, lim, ultralimit_relOfMat, Hom.map_relOfMat])⟩,
  fun a b => Lin.Map.graph_injective (by simp only [graph_map, Pi.mul_apply, map_mul, Lin.Map.mul_eq_comp, Lin.Map.graph_comp, lim, ultralimit_relComp, Hom.map_relComp])⟩
  fun a b => Lin.Map.graph_injective <| by
    have e {k : Lin} (f g : k.Map Unit Unit) : (f + g).graph = (relOfMat (.fst + .snd)).relComp ((f.graph.relProd g.graph).relComp (relOfMat (.pair 1 1))) := by
      simp only [← Lin.Map.graph_ofMat, ← Lin.Map.graph_prod, ← Lin.Map.graph_comp]; congr 1; ext; simp
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, graph_map, Pi.add_apply, map_add, e, lim, ultralimit_relComp, ultralimit_relProd, ultralimit_relOfMat, Hom.map_relComp, Hom.map_relProd,
      Hom.map_relOfMat]

theorem op_eq (a) : s.op a = s.map fun i => (s.B i).op (a i) := rfl

theorem graph_op (a) : (s.op a).graph = s.lim fun i => ((s.B i).op (a i)).graph := s.graph_map fun i => (s.B i).op (a i)

theorem op_congr' (h : ∀ᶠ i in m.𝒰, (s.B i).op (a i) = (s.B i).op (b i)) : s.op a = s.op b :=
  Lin.Map.graph_injective (by simp only [op_eq, graph_map, lim, ultralimit_congr₄ (h.mono fun _ => congrArg Lin.Map.graph)])

theorem op_mul {c} (h : ∀ᶠ i in m.𝒰, a i * b i = (c : ∀ i, _) i) : s.op a * s.op b = s.op c := (map_mul ..).symm.trans (s.op_congr' (h.mono fun _ => congrArg _))

theorem polys_eq (u) : s.g.polys u = s.lim fun i => (s.B i).line.polys Unit (u / s.g.T.width) := by
  have this i : share (m.c i).swap s.g.T.width (dualProfile (0 : Profile (Addr n))) = 0 := by ext; simp [share, orders]
  simpa [s.g.whole, this, Ordinary.Frame.residueOrderPolys, lim] using s.line_eq 0 u

theorem K_eq (ψ : Profile (Addr n)) : s.g.T.K (ψ.about v.base) = s.lim fun i => (s.B i).line.residueOrderPolys 1 (share (m.c i).swap s.g.T.width (dualProfile ψ)) := by
  rw [← div_self s.pos'.ne', lim, ← line_eq]
  exact (eq_of_le_of_rk_le inf_le_left (by rw [s.g.rk_inf le_rfl, Frame.rk_K])).symm

theorem isPoly (z : 0 ≤ t) (h : ∀ᶠ i in m.𝒰, (a i).Low (s.Q' i) (t / s.g.T.width)) : s.g.IsPoly t (s.op a) := by
  refine ⟨z, s.graph_op a ▸ s.const_lim, s.graph_op a ▸ s.on_lim fun i => Board.on_op _ (a i), fun ψ u l => ?_⟩
  rw [line_eq, line_eq, ← lim, ← lim, op_eq, preimage_lim, add_div]
  exact s.lim_mono (h.mono fun i h x k => Lin.Map.mem_preimage.2 ((s.B i).op_mem_residueOrderPolys h (div_nonneg z s.pos'.le) (by rwa [← add_div, div_le_one s.pos'])
    (share_nonneg _ s.pos' (dualProfile ψ)) k))

theorem fibre_op (h : ∀ i k u w, (a i k u w).natDegree ≤ 0) : s.g.fibre (s.op a).graph := s.graph_op a ▸ s.fibre_lim fun i => (s.B i).on_const (h i)

variable {β β' : m.I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Fintype (β' i)] [∀ i, DecidableEq (β' i)] {o : ∀ i, β i → ℝ} {o' : ∀ i, β' i → ℝ}

structure _root_.Grand.Twisted.HasRank (o : ∀ i, β i → ℝ) (μ : ℝ) : Prop where
  light : ∀ᶠ i in m.𝒰, Light (m.p i) (o i)
  tendsto : Tendsto (fun i => (∑ b, o i b) / (m.p i : ℕ)) m.𝒰 (𝓝 μ)

variable (o) in
def space : Ω.Sub Unit := (s.op fun i => mulSq _ (o i) 1).range

theorem tendsto_part (h : HasRank o μ) (S : ∀ i, Finset (β i)) :
    Tendsto (fun i => (∑ b ∈ S i, o i b) / (m.p i : ℕ)) m.𝒰 (𝓝 (rk (s.op fun i => projSq _ (o i) (S i)).range)) := by
  rw [op_eq, range_map]; exact s.tendsto_rk.congr' (h.light.mono fun i l => (s.B i).ratio_projSq l _)

theorem rk_space (h : HasRank o μ) : rk (s.space o) = μ := by simpa only [projSq_univ, space] using tendsto_nhds_unique (s.tendsto_part h fun _ => univ) h.tendsto
theorem fibre_space : s.g.fibre (s.space o) := Class.HasMap.image (s.fibre_op fun i => projSq_univ (o := o i) (Q := s.Q i) ▸ const_projSq _) (Class.top _)

theorem space_eq (h : HasRank o μ) (k : HasRank o' μ) : s.space o = s.space o' := by
  have e := (s.rk_space h).trans (s.rk_space k).symm
  simp only [space, op_eq, range_map] at e ⊢
  obtain l | l := Ultrafilter.eventually_or.1 ((h.light.and k.light).mono fun i l => (s.B i).range_total l.1 l.2)
  exacts [eq_of_le_of_rk_le (s.lim_mono l) e.ge, (eq_of_le_of_rk_le (s.lim_mono l) e.le).symm]

theorem mem_space (h : ∀ᶠ i in m.𝒰, mulSq _ (o i) 1 * a i = a i) (x) : s.op a x ∈ s.space o := Lin.Map.mem_image.2 ⟨_, trivial, congr($(s.op_mul h) x)⟩

theorem mul_mem_space (h : HasRank o μ) (f : ∀ i, _) (x) : s.op (fun i => mulSq _ (o i) (f i)) x ∈ s.space o :=
  s.mem_space (h.light.mono fun _ l => by rw [l.mul_mul, one_mul]) x

theorem injective (h : HasRank o μ) (k : ∀ᶠ i in m.𝒰, ∃ b, (s.B i).op (b * a i) = (s.B i).op (mulSq _ (o i) 1)) : ∀ x ∈ s.space o, s.op a x = 0 → x = 0 := fun x r z => by
  obtain ⟨b, e⟩ := Filter.skolem.1 k
  obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 r
  replace z := congr(s.op b $z)
  rwa [← Lin.Map.mul_apply, ← map_mul, s.op_congr' (a := b * a) e, ← Lin.Map.mul_apply, s.op_mul (c := fun i => mulSq _ (o i) 1) (h.light.mono fun _ l => by rw [l.mul_mul, one_mul]),
    map_zero] at z

theorem isUnit (h : HasRank o μ) {f : ∀ i (k : deepScale τ (m.p i)), β i → Polynomial (Polynomial (Digits k))} (p : s.g.IsPoly t (s.op fun i => mulSq _ (o i) (f i)))
    (k : ∀ᶠ i in m.𝒰, ∀ k b, IsSlopes (m.p i) ((f i k b).coeff 0)) : s.g.IsUnit (s.space o) t (s.op fun i => mulSq _ (o i) (f i)) :=
  ⟨p, fun _ _ => s.mul_mem_space h .., s.injective h ((h.light.and k).mono fun i h => (s.B i).exists_inv h.1 h.2)⟩

end Setting
end
end Grand.Twisted
