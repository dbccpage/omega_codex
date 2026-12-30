import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.ThetaNullstellensatz
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {J α β : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x : J → ℂ} {U : Set (J → ℂ)}

theorem gen_mem (h : ∀ z, AnalyticAt ℂ θ z) (hx : θ x ≠ 0) : ∀ᶠ z in residual _, θ z ≠ 0 :=
  residual_of_dense_open (isOpen_ne_fun (continuous_iff_continuousAt.2 fun z => (h z).continuousAt) continuous_const) fun z =>
    mem_closure_iff_frequently.2 fun e => hx (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => h z)
      isPreconnected_univ (z₀ := z) trivial (e.mono fun _ => not_not.1) trivial)

theorem unit_of_ne (h : ∀ᶠ z in residual _, θ z ≠ 0) : IsUnit (θ : Fn J) :=
  .of_mul_eq_one (↑θ⁻¹ : Fn J) (Germ.coe_eq.2 (h.mono fun _ => mul_inv_cancel₀))

theorem eq_of_ae (hF : ContinuousAt F x) (hG : ContinuousAt G x) (h : F =ᶠ[𝓝 x ⊓ residual _] G) : F x = G x :=
  have : (𝓝 x ⊓ residual _).NeBot := inf_neBot_iff.2 fun _ a _ b => Set.inter_comm _ _ ▸ (dense_of_mem_residual b).inter_nhds_nonempty a
  tendsto_nhds_unique_of_eventuallyEq (hF.mono_left inf_le_left) (hG.mono_left inf_le_left) h

theorem near_of_ae (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x) (h : F =ᶠ[𝓝 x ⊓ residual _] G) : F =ᶠ[𝓝 x] G := by
  obtain ⟨a, ha, b, hb, e⟩ := eventually_inf.1 h
  filter_upwards [hF.eventually_analyticAt, hG.eventually_analyticAt, eventually_mem_nhds_iff.2 ha] with z f g m
  exact eq_of_ae f.continuousAt g.continuousAt (eventually_inf.2 ⟨a, m, b, hb, e⟩)

theorem krull {A : Type} [CommRing A] [IsNoetherianRing A] [Fintype α] [Fintype β] (I : Ideal A) (g : α → β → A) (v : β → A)
    (h : ∀ r : ℕ, ∃ w : α → A, ∀ b, v b - ∑ a, w a * g a b ∈ I ^ r) : ∃ u, u - 1 ∈ I ∧ ∃ w : α → A, ∀ b, u * v b = ∑ a, w a * g a b := by
  classical
  let P := Submodule.span A (.range g)
  obtain ⟨u, hu⟩ := (I.mem_iInf_smul_pow_eq_bot_iff (P.mkQ v)).1 <| (Submodule.mem_iInf _).2 fun r => by
    obtain ⟨w, hw⟩ := h r
    rw [← sub_add_cancel v (∑ a, w a • g a), map_add, P.mkQ_apply (∑ _, _), (Submodule.Quotient.mk_eq_zero P).2
      ((Submodule.mem_span_range_iff_exists_fun A).2 ⟨w, rfl⟩), add_zero, LinearMap.pi_apply_eq_sum_univ]
    exact sum_mem fun b _ => Submodule.smul_mem_smul (by simpa using hw b) trivial
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 ((Submodule.Quotient.eq P (y := u.1 • v)).1 hu.symm)
  exact ⟨1 - u, by simp, w, fun b => by simpa [sub_mul] using (congrFun hw b).symm⟩

theorem solve_at [Fintype α] [Fintype β] (hU : IsAff L U) (hx : x ∈ U) {g : α → β → (J → ℂ) → ℂ} {v : β → (J → ℂ) → ℂ}
    {h : α → (J → ℂ) → ℂ} (hg : ∀ a b, IsReg L U (g a b)) (hv : ∀ b, IsReg L U (v b)) (hh : ∀ a, AnalyticAt ℂ (h a) x)
    (e : ∀ b, v b =ᶠ[𝓝 x ⊓ residual _] fun z => ∑ a, h a z * g a b z) : ∃ u, IsReg L U u ∧ u x = 1 ∧
      ∃ w : α → (J → ℂ) → ℂ, (∀ a, IsReg L U (w a)) ∧ ∀ b, ∀ z ∈ U, u z * v b z = ∑ a, w a z * g a b z := by
  have := hU.finiteType
  have := Algebra.FiniteType.isNoetherianRing ℂ (regRing L U)
  have nh := hU.isOpen.mem_nhds hx
  obtain ⟨u, u1, w, hw⟩ := krull (RingHom.ker (Variety.ev L ⟨x, hx⟩)) (fun a b => Variety.mk (hg a b)) (fun b => Variety.mk (hv b)) fun r => by
    choose w hw o using fun a => hU.jets {x} (by simpa) (by simp) (fun _ => h a) (by simp [hh]) r
    refine ⟨fun a => Variety.mk (hw a), fun b => hU.mem_pow (G := fun z => v b z - ∑ a, w a z * g a b z) ⟨x, hx⟩ r _ (by simp) ?_⟩
    refine (Asymptotics.IsBigO.sum (s := .univ) fun a _ => (o a x (by simp)).neg_left.mul
      (((hg a b).analyticAt nh).continuousAt.isBigO_one ℝ)).congr' ?_ (by simp)
    filter_upwards [near_of_ae ((hv b).analyticAt nh) (Finset.analyticAt_fun_sum _ fun a _ => (hh a).mul ((hg a b).analyticAt nh)) (e b)] with z e
    simp [e, sub_mul]
  obtain ⟨u, hu, rfl⟩ := Variety.exists_mk hU u
  choose w' h1 h2 using fun a => Variety.exists_mk hU (w a)
  exact ⟨u, hu, sub_eq_zero.1 u1, w', h1, fun b z hz => by simpa [← h2] using congrArg (·.1 ⟨z, hz⟩) (hw b)⟩

def fracs (hU : IsAff L U) : AddSubgroup (Fn J) where
  carrier := {F | ∃ q, IsReg L U q ∧ IsUnit (q : Fn J) ∧ ∃ a, IsReg L U a ∧ ↑q * F = (a : Fn J)}
  zero_mem' := ⟨1, hU.isReg_const 1, isUnit_one, 0, hU.isReg_const 0, mul_zero _⟩
  add_mem' := fun ⟨q, h, u, a, k, e⟩ ⟨q', h', u', a', k', e'⟩ => ⟨_, h.mul h', u.mul u', _, (k.mul h').add (k'.mul h), by
    simp only [Germ.coe_add, Germ.coe_mul, ← e, ← e']; ring⟩
  neg_mem' := fun ⟨q, h, u, a, k, e⟩ => ⟨q, h, u, -a, by simpa using k.smul (-1), by rw [Germ.coe_neg, ← e, mul_neg]⟩

theorem div_mem_fracs (hU : IsAff L U) (ae : U ∈ residual _) (h : IsPol L H) (hθ : θ ∈ theta L H) (hF : F ∈ theta L H)
    (ne : ∀ᶠ z in residual _, θ z ≠ 0) : (↑(F / θ) : Fn J) ∈ fracs hU := by
  obtain ⟨H', h', θ', m', rfl⟩ := hU
  obtain ⟨m, hm⟩ := Variety.exists_isPol_sub h' h
  obtain ⟨g, hg, g0⟩ := hm.exists_ne_zero 0
  have {F} (hF : F ∈ theta L H) : IsReg L {z | θ' z ≠ 0} (g * F / θ' ^ m) :=
    (Variety.isReg_iff h' m').2 ⟨m, g * F, by simpa only [sub_add_cancel] using mul_mem_theta hg hF, fun _ _ => rfl⟩
  refine ⟨_, this hθ, unit_of_ne ?_, _, this hF, Germ.coe_eq.2 (ne.mono fun z hz => by simp; field_simp)⟩
  filter_upwards [ne, ae, gen_mem hg.1 g0] with z a b c using by simp [*]

theorem exists_den (hU : IsAff L U) [Finite α] (F : α → Fn J) (h : ∀ i, F i ∈ fracs hU) :
    ∃ q, IsReg L U q ∧ IsUnit (q : Fn J) ∧ ∀ i, ∃ a, IsReg L U a ∧ ↑q * F i = (a : Fn J) := by
  classical
  have := Fintype.ofFinite α
  choose q hq u a ha e using h
  have (s : Finset α) := s.prod_induction q (fun q => IsReg L U q ∧ IsUnit (q : Fn J)) (fun _ _ a b => ⟨a.1.mul b.1, a.2.mul b.2⟩)
    ⟨hU.isReg_const 1, isUnit_one⟩ fun i _ => ⟨hq i, u i⟩
  refine ⟨_, (this .univ).1, (this _).2, fun i => ⟨_, (this (Finset.univ.erase i)).1.mul (ha i), ?_⟩⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Germ.coe_mul, mul_assoc, e, Germ.coe_mul]

theorem gaga_mem_of_locally_holomorphic_solution [Fintype α] [Fintype β] (hU : IsAff L U) (ae : U ∈ residual _) (M : AddSubgroup (β → Fn J))
    (hM : ∀ G, IsReg L U G → ∀ g ∈ M, (G : Fn J) • g ∈ M) {E : Fn J} (hE : IsUnit E) (v : β → Fn J) (hv : ∀ b, E * v b ∈ fracs hU)
    (h : ∀ x ∈ U, ∃ (g : α → β → Fn J) (h : α → (J → ℂ) → ℂ), (∀ a, g a ∈ M) ∧ (∀ a, AnalyticAt ℂ (h a) x) ∧
      (∀ a b, E * g a b ∈ fracs hU) ∧ ∀ b, EqNear x (v b) (∑ a, ↑(h a) * g a b)) : v ∈ M := by
  let I : Ideal (regRing L U) :=
    { carrier := {u | ∃ G, ∃ hG : IsReg L U G, Variety.mk hG = u ∧ (G : Fn J) • v ∈ M}
      zero_mem' := ⟨0, hU.isReg_const 0, rfl, by rw [Germ.coe_zero, zero_smul]; exact zero_mem _⟩
      add_mem' := by
        rintro _ _ ⟨G, h, rfl, m⟩ ⟨G', h', rfl, m'⟩
        exact ⟨_, h.add h', rfl, by rw [Germ.coe_add, add_smul]; exact add_mem m m'⟩
      smul_mem' := by
        rintro c _ ⟨G, h, rfl, m⟩
        obtain ⟨c, hc, rfl⟩ := Variety.exists_mk hU c
        exact ⟨_, hc.mul h, rfl, by rw [Germ.coe_mul, mul_smul]; exact hM c hc _ m⟩ }
  suffices I = ⊤ by
    obtain ⟨G, hG, e, m⟩ := I.eq_top_iff_one.1 this
    rwa [show (G : Fn J) = 1 from Germ.coe_eq.2 (mem_of_superset ae fun z hz => congrFun (congrArg Subtype.val e) ⟨z, hz⟩), one_smul] at m
  refine Variety.eq_top hU I fun ⟨x, hx⟩ => ?_
  obtain ⟨g, h, gM, hh, hg, e⟩ := h x hx
  obtain ⟨q, -, uq, hq⟩ := exists_den hU (Sum.elim (E * v ·) fun i : α × β => E * g i.1 i.2) (Sum.rec hv fun _ => hg _ _)
  choose v' v1 v2 using fun b => hq (.inl b)
  choose g' g1 g2 using fun a b => hq (.inr (a, b))
  dsimp only [Sum.elim_inl, Sum.elim_inr] at v2 g2
  have sum (h : α → (J → ℂ) → ℂ) (b) : (↑(∑ a, h a * g' a b) : Fn J) = ↑q * E * ∑ a, ↑(h a) * g a b := by
    rw [Finset.mul_sum]
    exact (map_sum (Germ.coeRingHom _) _ _).trans (Finset.sum_congr rfl fun a _ => (Germ.coe_mul _ _).trans (by rw [← g2]; ring))
  obtain ⟨u, hu, u1, w, hw, eq⟩ := solve_at hU hx g1 v1 hh fun b => by
    obtain ⟨W, hW, e⟩ := e b
    have : (↑((W.indicator 1 : (J → ℂ) → ℂ) * (v' b - ∑ a, h a * g' a b)) : Fn J) = 0 := by
      rw [Germ.coe_mul, Germ.coe_sub, sum, ← v2]; linear_combination (q : Fn J) * E * e
    filter_upwards [mem_inf_of_left hW, mem_inf_of_right (Germ.coe_eq.1 this)] with z a b
    simpa [a, sub_eq_zero] using b
  refine ⟨_, ⟨u, hu, rfl, ?_⟩, by simp [u1]⟩
  rw [show (u : Fn J) • v = ∑ a, (w a : Fn J) • g a from funext fun b => (uq.mul hE).mul_left_cancel ?_]
  · exact sum_mem fun a _ => hM _ (hw a) _ (gM a)
  have : (↑(u * v' b) : Fn J) = ↑(∑ a, w a * g' a b) := Germ.coe_eq.2 (mem_of_superset ae fun z hz => by simpa using eq b z hz)
  rw [Germ.coe_mul, sum, ← v2] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; linear_combination this

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
