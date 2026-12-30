import Gln.GaussianModel.AllRanks.Theta.Defs
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω Ω' L : Lin} [Tensor Ω] [Tensor Ω'] [World L] {F F' : Auto Ω} {s t δ ε : ℝ}

namespace Theta
variable {N : SubField Ω}

theorem point_relSymm {ι κ : Type} [Finite ι] [Finite κ] (x : PPoint N Ω') {R : Ω.Sub (ι ⊕ κ)} (r : N R) : x R.relSymm = (x R).relSymm :=
  x.eq_of_le (N.relSymm r) (x.comap_le _ r) (by rw [rk_relSymm, rk_relSymm, x.rk_eq r])

theorem dist_point_mul (x : PPoint N Ω') (f : N F.1.graph) (f' : N F'.1.graph) (a b : Auto Ω') :
    dist (a * b).1.graph (x (F * F').1.graph) ≤ dist a.1.graph (x F.1.graph) + dist b.1.graph (x F'.1.graph) := by
  let Z {Ω : Lin} (a b : Auto Ω) : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit) := b.1.graph.comap (Mat.fst.prod 1) ⊓ a.1.graph.relSymm.comap (Mat.snd.prod 1)
  have e {Ω : Lin} (a b : Auto Ω) : (a * b).1.graph = (Z a b).map .fst := Auto.graph_mul a b
  have r {Ω : Lin} [Ranked Ω] (a b : Auto Ω) : rk (Z a b) = 1 := by
    rw [← rk_map_eq (f := .fst), ← e]; · simp
    intro u m z
    have := (Lin.Map.mem_graph.1 (Lin.Sub.mem_comap.1 m.1)).symm
    simp_all [funext_iff]
  have z : N (Z F F') := N.inf (N.comap f') (N.comap (N.relSymm f))
  have h₁ : exc (x (Z F F')) (Z a b) ≤ exc (x F'.1.graph) b.1.graph + exc (x F.1.graph) a.1.graph := by
    grw [x.inf_le (N.comap f') (N.comap (N.relSymm f)), x.comap_le _ f', x.comap_le _ (N.relSymm f), point_relSymm x f, excess_inf_inf, excess_comap_le₄,
      excess_comap_le₄, relSymm, relSymm, excess_comap_le₄]
  have h₂ : exc (a * b).1.graph (x (F * F').1.graph) ≤ exc (Z a b) (x (Z F F')) := by grw [e, e, ← x.map_le _ z, excess_map_le₃]
  rw [excess_swap₂ (x _) (Z a b), x.rk_eq z, r, r] at h₂
  rw [dist_comm a.1.graph, dist_comm b.1.graph]
  simp only [dist_eq_two_mul_excess, x.rk_eq f, x.rk_eq f', x.rk_eq (Auto.mul_mem f f'), Lin.Map.rk_graph]; linarith

theorem relDisc_point_mul (x : PPoint N L) (f : N F.1.graph) (f' : N F'.1.graph) (X Y : InvertibleMatrixClass L) :
    relDisc (x (F * F').1.graph) (X * Y) ≤ relDisc (x F.1.graph) X + relDisc (x F'.1.graph) Y := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨a, h⟩ := exists_relDisc_lt (lt_add_of_pos_right (relDisc (x F.1.graph) X) (half_pos p))
  obtain ⟨b, k⟩ := exists_relDisc_lt (lt_add_of_pos_right (relDisc (x F'.1.graph) Y) (half_pos p))
  linarith [relDisc_le (x (F * F').1.graph) (a * b) (X * Y), dist_point_mul x f f' a b, disc_comp a b X Y]

theorem tiltHt_le_relDisc (R : L.Sub (Unit ⊕ Unit)) {X : InvertibleMatrixClass L} (h : X.Size s δ) {Λ : ℝ} (p : 0 ≤ Λ) :
    tiltHt Λ R ≤ s + Λ * δ + (1 + Λ) * relDisc R X := le_of_forall_pos_le_add fun ε q => by
  obtain ⟨η, r, l⟩ := exists_pos_mul_lt q (1 + Λ)
  obtain ⟨a, k⟩ := exists_relDisc_lt (lt_add_of_pos_right (relDisc R X) r)
  have := ((InvertibleMatrixClass.size_matrixClass.1 (h.of_disc (le_refl (disc (matrixClass a) X)))).move (le_refl (dist _ R))).tiltHt_le p
  nlinarith [dist_nonneg (x := a.1.graph) (y := R)]

theorem disc_self_le (R : L.Sub (Unit ⊕ Unit)) (X : InvertibleMatrixClass L) : disc X X ≤ 2 * relDisc R X := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨a, h⟩ := exists_relDisc_lt (lt_add_of_pos_right (relDisc R X) (half_pos p))
  linarith [disc_triangle X (matrixClass a) X, disc_comm X (matrixClass a), dist_nonneg (x := a.1.graph) (y := R)]

end Theta

namespace General
variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} (H : General v L)
  {σ σ' : G → ℝ} {ρ ρ' : P → InvertibleMatrixClass L} {K K' : Set G} {y : P}

noncomputable def point (r : v.Rational y) : PPoint v.field L := H.emb.toPPoint.comp (v.val y) fun _ _ _ => v.const_val r

theorem point_apply (r : v.Rational y) {ι : Type} [Finite ι] (X : Ω.Sub ι) : H.point r X = H.emb (v.val y X) := rfl

noncomputable def gap (F : Auto Ω) (ρ : P → InvertibleMatrixClass L) (y : P) : ℝ := relDisc (H.emb (v.val y F.1.graph)) (ρ y)

theorem gap_mul (r : v.Rational y) (f : v.field F.1.graph) (f' : v.field F'.1.graph) : H.gap (F * F') (ρ * ρ') y ≤ H.gap F ρ y + H.gap F' ρ' y :=
  Theta.relDisc_point_mul (H.point r) f f' ..

theorem gap_inv (r : v.Rational y) (f : v.field F.1.graph) : H.gap F⁻¹ ρ⁻¹ y = H.gap F ρ y :=
  show relDisc (H.point r _) _ = _ by rw [Auto.graph_inv, Theta.point_relSymm _ f]; exact relDisc_symm ..

theorem gap_copy (r : v.Rational y) (f : v.field F.1.graph) (g) : H.gap (Auto.copy g F) ρ y = H.gap F ρ y :=
  show relDisc (H.point r _) _ = _ by rw [Auto.graph_copy, (H.point r).map_perm g f]; exact relDisc_perm ..

structure NearTheta (σ : G → ℝ) (ρ : P → InvertibleMatrixClass L) (K : Set G) (ε : ℝ) (F : Auto Ω) : Prop where
  field : v.field F.1.graph
  divisor : HasDiv v v.base σ F.1.graph ε ε
  values : ∀ u ∈ K, H.gap F ρ (u • v.base) ≤ ε
  mean : H.Le (H.gap F ρ) ε

variable {H}

namespace NearTheta
variable (h : H.NearTheta σ ρ K ε F)
include h

omit [IsRich Ω] in
theorem mono (l : K' ⊆ K) (le : ε ≤ δ) : H.NearTheta σ ρ K' δ F := ⟨h.1, h.2.mono le le, fun u m => (h.3 u (l m)).trans le, h.4.trans le⟩

protected theorem mul (k : H.NearTheta σ' ρ' K δ F') : H.NearTheta (σ + σ') (ρ * ρ') K (ε + δ) (F * F') :=
  ⟨Auto.mul_mem h.1 k.1, h.2.mul k.2, fun u m => (H.gap_mul (v.rational_base.smul u) h.1 k.1).trans (add_le_add (h.3 u m) (k.3 u m)),
    (h.4.add k.4).mono (H.rational.mono fun _ r => H.gap_mul r h.1 k.1)⟩

protected theorem inv : H.NearTheta (-σ) ρ⁻¹ K ε F⁻¹ :=
  ⟨Auto.inv_mem h.1, h.2.inv, fun u m => (H.gap_inv (v.rational_base.smul u) h.1).trans_le (h.3 u m),
    h.4.mono (H.rational.mono fun _ r => (H.gap_inv r h.1).le)⟩

protected theorem copy (g) : H.NearTheta σ ρ K ε (Auto.copy g F) :=
  ⟨Auto.graph_copy g F ▸ (SubField.perm_iff ..).2 h.1, Auto.graph_copy g F ▸ h.2.perm g,
    fun u m => (H.gap_copy (v.rational_base.smul u) h.1 g).trans_le (h.3 u m),
    h.4.mono (H.rational.mono fun _ r => (H.gap_copy r h.1 g).le)⟩

theorem change {ψ ψ' : Profile G} (e : ψ.mass = ψ'.mass) (d : ∫ g, |σ g - (ψ g - ψ' g)| ≤ δ) (a : ∀ u ∈ K, disc (ρ (u • v.base)) (ρ' (u • v.base)) ≤ δ)
    (b : H.Le (fun y => disc (ρ y) (ρ' y)) δ) : H.NearTheta (⇑ψ - ⇑ψ') ρ' K (ε + δ) F :=
  ⟨h.1, (h.2.change e).mono (by simpa) (by simpa using b.nonneg (by simp)), fun u m => (relDisc_triangle ..).trans (add_le_add (h.3 u m) (a u m)),
    (h.4.add b).mono (.of_forall fun _ => relDisc_triangle ..)⟩

theorem size {f g : P → ℝ} (a : H.Le f s) (b : H.Le g δ) (k : ∀ᶠ y in H.filter, (ρ y).Size (f y) (g y)) : H.Size F.1.graph (s + ε) (δ + ε) :=
  ⟨h.1, fun Λ p => (((a.add (b.mul p)).add (h.4.mul (c := 1 + Λ) (by linarith))).trans (by linarith)).mono
    (k.mono fun _ k => Theta.tiltHt_le_relDisc _ k p)⟩

theorem sizes_div (k : H.NearTheta σ ρ K ε F') : H.sizes (matrixClass F / matrixClass F') (4 * ε) (4 * ε) := by
  obtain ⟨c, i, -, e⟩ := (matrixClass F').exists_indep F 1
  obtain ⟨g, e⟩ := matrixClass_eq_iff.1 e.symm
  obtain rfl := Auto.graph_inj.1 ((Auto.graph_copy g F').trans e)
  rw [← matrixClass_copy g F', General.sizes_div i]
  exact ((h.mul (k.copy g).inv).size (h.4.mul zero_le_two) (h.4.mul zero_le_two)
    (.of_forall fun y => size_of_disc (Theta.disc_self_le ..))).mono (by linarith) (by linarith)

end NearTheta

theorem exists_isTheta {f : P → ℝ} (h : ∀ K, IsCompact K → Disjoint K (tsupport σ) → ∀ ε > 0, ∃ F, H.NearTheta σ ρ K ε F) (a : H.Le f s)
    (b : ∀ᶠ y in H.filter, (ρ y).Size (f y) 0) : ∃ Θ, H.IsTheta σ (fun u => ρ (u • v.base)) s Θ := by
  have := (isClosed_tsupport σ).isOpen_compl.locallyCompactSpace
  let E := CompactExhaustion.choice ↥(tsupport σ)ᶜ
  choose Θ h using fun j => h ((↑) '' E j) ((E.isCompact j).image continuous_subtype_val) (Set.disjoint_left.2 fun _ ⟨u, _, e⟩ => e ▸ u.2) _
    (Nat.one_div_pos_of_nat (n := j))
  have key {K} (c : IsCompact K) (d : Disjoint K (tsupport σ)) {ε} (p : 0 < ε) : ∀ᶠ j in atTop, H.NearTheta σ ρ K ε (Θ j) := by
    obtain ⟨i, l⟩ := E.exists_superset_of_isCompact (IsInducing.subtypeVal.isCompact_preimage' c (by simpa only [Subtype.range_coe] using d.subset_compl_right))
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p, eventually_ge_atTop i] with j a b
    exact (h j).mono (fun u m => ⟨⟨u, d.subset_compl_right m⟩, E.subset b (l m), rfl⟩) a
  have k {ε} := key isCompact_empty (by simp) (ε := ε)
  refine ⟨Θ, fun j => (h j).1, fun ε p => (k p).mono fun _ h => ⟨h.1, h.2⟩, fun c d ε p => (key c d p).mono fun _ h => h.3, fun ε p => ?_,
    fun ε p => (k p).mono fun _ h => sizes_mtx_iff_size_graph.2 (by simpa using h.size a (H.le_const 0) b)⟩
  have k := k (div_pos p four_pos)
  rw [← prod_atTop_atTop_eq]
  exact (k.prod_mk k).mono fun _ h => mul_div_cancel₀ ε four_ne_zero ▸ h.1.sizes_div h.2

end General
end Grand
