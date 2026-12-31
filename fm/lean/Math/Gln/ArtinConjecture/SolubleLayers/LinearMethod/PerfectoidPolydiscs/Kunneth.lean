import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnnulusKunneth
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.PolydiscTower
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec PerfectoidKunneth
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {t : AddChar (PInvertedNaturals p) S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {r ρ ρ' : ℝ} {k : ℤ} {ω : ℚ →₀ AlexanderSpanierDeRhamCochain p R} {η : AlexanderSpanierDeRhamCochain p S}
namespace PerfectoidKunneth
theorem rim_mul_eq_bd (r : ℝ) (a : S) (η) : AlexanderSpanierDeRhamCochain.radialCocycle ρ a * η = bd (small r) (fun y : Pt p S => y a) ρ η := by
  change _ = AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.ind _ * η) - AlexanderSpanierDeRhamCochain.ind _ * AlexanderSpanierDeRhamCochain.D η
  rw [AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_ind _), zpow_zero, one_smul, add_sub_cancel_right]; rfl

theorem of_support {P : ℚ → AlexanderSpanierDeRhamCochain p R → Prop} (z : ∀ a, P a 0) (h : ∀ a ∈ ω.support, P a (ω a)) (a) : P a (ω a) :=
  (em _).elim (h a) fun n => Finsupp.notMem_support_iff.1 n ▸ z a

namespace IsPol
variable (c : IsPol Z k r ρ ω)
include c
theorem exps : ↑ω.support ⊆ exps p ρ := fun a m => .inr ⟨c.pos, (c.neg a m).2⟩
theorem lt0 {a} (m : a ∈ ω.support) : (a : ℝ) < 0 := mod_cast (c.neg a m).1
theorem mono (hr : 0 < r) (l : ρ ≤ ρ') : ∀ a : ℚ, (small (r / ρ' ^ (a : ℝ))).Closed Z k (ω a) :=
  of_support (P := fun a => (small (r / ρ' ^ (a : ℝ))).Closed Z k) (fun _ => .zero) fun a m => closed_mono (c.closed a) (by have := c.pos; positivity)
    (div_le_div_of_nonneg_left hr.le (Real.rpow_pos_of_pos (c.pos.trans_le l) _) (Real.rpow_le_rpow_of_nonpos c.pos l (c.lt0 m).le))
theorem up (hr : 0 < r) (l : ρ ≤ ρ') (l' : ρ' < 1) : IsPol Z k r ρ' ω := ⟨c.pos.trans_le l, l', c.neg, c.mono hr l⟩
theorem laurentCoeffComplex_closed (l : ρ ≤ ρ') : (laurentCoeffComplex r ρ ρ').Closed Z k ω := laurent_closed_iff.2 ⟨c.exps,
  of_support (P := fun a => (small (r / max (ρ ^ (a : ℝ)) (ρ' ^ (a : ℝ)))).Closed Z k) (fun _ => .zero) fun a m => by
    simpa only [max_eq_left (Real.rpow_le_rpow_of_nonpos c.pos l (c.lt0 m).le)] using c.closed a⟩
end IsPol

variable (h : IsPerfDisc f t Z' Z) (hr : 0 < r)
include h hr

theorem IsPol.ann (c : IsPol Z k r ρ ω) (l : ρ ≤ ρ') (l' : ρ' < 1) : (small r).Closed (ann t Z' ρ ρ') k (sum t f ρ ω) :=
  (bij_ann h hr c.pos.le l ⟨c.pos.trans_le l, l'⟩ k).closed _ (c.laurentCoeffComplex_closed l)

theorem exact_change {w : ℚ → ℝ} (s : ↑ω.support ⊆ exps p ρ) (c : ∀ a, (small (w a)).Closed Z k (ω a)) (l : ρ ≤ ρ') :
    (small r).Exact (ann t Z' ρ' ρ') k (sum t f ρ' ω - sum t f ρ ω) :=
  exact_null (sub_mem (sum_deg fun a => (c a).deg) (sum_deg fun a => (c a).deg)) fun y m => sum_change hr s (fun a => (c a).reg _ (h.image.le ⟨y, m.1, rfl⟩)) l m.2.1

theorem circle (l : ρ ∈ Set.Ioo 0 1) (c : (laurentCoeffComplex r ρ ρ).Closed Z k ω) :
    (small r).Exact (ann t Z' ρ ρ) k (sum t f ρ ω) ↔ ∀ a : ℚ, (small (r / ρ ^ (a : ℝ))).Exact Z k (ω a) := by
  simp only [(bij_ann h hr l.1.le le_rfl l k).exact _ c, laurent_exact_iff c.deg.1, max_self]

theorem disc (l : ρ ∈ Set.Ioo 0 1) (c : (small r).Closed (ann t Z' 0 ρ) k η) : ∃ ω : ℚ →₀ AlexanderSpanierDeRhamCochain p R, ↑ω.support ⊆ exps p 0 ∧ (laurentCoeffComplex r ρ ρ).Closed Z k ω ∧
    (small r).Exact (ann t Z' ρ ρ) k (η - sum t f ρ ω) ∧ ((small r).Exact (ann t Z' ρ ρ) k η → (small r).Exact (ann t Z' 0 ρ) k η) := by
  have B := bij_ann h hr le_rfl l.1.le l k
  obtain ⟨ω, c, e⟩ := B.surj _ c
  obtain ⟨s, c'⟩ := laurent_closed_iff.1 c
  have C : (laurentCoeffComplex r ρ ρ).Closed Z k ω := laurent_closed_iff.2 ⟨fun a m => (s m).imp_right (by simp), by simpa only [max_self, max_eq_right (zero_rpow_le l.1 _)] using c'⟩
  have E := (e.restrict (V := ann t Z' ρ ρ) ⟨_, (isClosed_Ici (a := ρ)).preimage (Pt.continuous_val (t 1)),
    Set.ext fun x => ⟨fun m => ⟨⟨m.1, x.nonneg _, m.2.2⟩, m.2.1⟩, fun m => ⟨m.1.1, m.2, m.1.2.2⟩⟩⟩).sub (exact_change h hr s c' l.1.le)
  rw [sub_sub_sub_cancel_right] at E
  refine ⟨ω, s, C, E, ?_⟩
  rw [exact_congr E, exact_congr e, circle h hr l C, B.exact _ c, laurent_exact_iff s]
  simp only [max_eq_right (zero_rpow_le l.1 _), imp_self]
end PerfectoidKunneth

namespace IsPerfDisc
variable (h : IsPerfDisc f t Z' Z) (hr : 0 < r)
include h hr
theorem closed (c : IsPol Z k r ρ ω) : (small r).Closed Z' (k + 1) (AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ ω) := by
  rw [rim_mul_eq_bd r]; exact bd_closed (isSoft_small hr.le) (Pt.continuous_val _) (c.ann h hr le_rfl c.lt)
theorem move (c : IsPol Z k r ρ ω) (l : ρ ≤ ρ') (l' : ρ' < 1) :
    (small r).Exact Z' (k + 1) (AlexanderSpanierDeRhamCochain.radialCocycle ρ' (t 1) * sum t f ρ' ω - AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ ω) := by
  have sf := isSoft_small (p := p) (R := S) hr.le
  have := (bd_exact sf (Pt.continuous_val _) (exact_change h hr c.exps c.closed l)).add (bd_move sf (Pt.continuous_val _) l (c.ann h hr l l'))
  rwa [map_sub, sub_add_sub_cancel, ← rim_mul_eq_bd, ← rim_mul_eq_bd] at this
theorem exact_iff (c : IsPol Z k r ρ ω) :
    (small r).Exact Z' (k + 1) (AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ ω) ↔ ∀ a, (small r).Exact Z k (ω a) := by
  have sf := isSoft_small (p := p) (R := S) hr.le
  have ρ0 := c.pos
  refine ⟨fun ⟨_, b, cb, n⟩ => ?_, fun e => ?_⟩
  · rw [add_sub_cancel_right] at cb
    obtain ⟨K, K1, K2, K3⟩ := cb.supp
    obtain ⟨σ, ⟨s1, s2⟩, s3, -⟩ := ((exists_radius K2 fun y m => h.lt y (K1 m)).and (Ioo_mem_nhdsLT c.lt)).exists
    rw [rim_mul_eq_bd r] at n
    obtain ⟨e, ce, E⟩ := bd_inj sf (Pt.continuous_val _) c.pos.le s3 (c.ann h hr s3.le s1.2) cb n fun y m => K3 y ⟨m.1, fun k => (s2 y k).not_ge m.2.1⟩
    obtain ⟨ω', s, c', E', -⟩ := disc h hr s1 ce
    replace E := (exact_change h hr c.exps c.closed s3.le).add (E.add E')
    rw [sub_add_sub_cancel, sub_add_sub_cancel, ← map_sub] at E
    replace E := (circle h hr s1 (((c.up hr s3.le s1.2).laurentCoeffComplex_closed le_rfl).sub c')).1 E
    refine of_support (P := fun _ => (small r).Exact Z k) (fun _ => .zero) fun a m => ?_
    have := exact_mono (E a) (by have := s1.1; positivity) (div_le_self hr.le (Real.one_le_rpow_of_pos_of_le_one_of_nonpos s1.1 s1.2.le (c.lt0 m).le))
    rwa [Finsupp.sub_apply, Finsupp.notMem_support_iff.1 fun k => (c.neg a m).1.not_ge (nonneg_of_mem_exponents ((s k).resolve_right (by simp))), sub_zero] at this
  · have : ∀ᶠ σ : ℝ in 𝓝 1, ∀ a ∈ ω.support, (small (r / σ ^ (a : ℝ))).Exact Z k (ω a) := ω.support.eventually_all.2 fun a m =>
      Tendsto.eventually (by simpa using ((continuousAt_const (y := r)).div₀ (Real.continuousAt_rpow_const 1 a (by simp)) (by simp)).tendsto)
        (exact_open h.base (c.closed a).toChain (by positivity) (div_lt_self hr (Real.one_lt_rpow_of_pos_of_lt_one_of_neg ρ0 c.lt (c.lt0 m))) (e a))
    obtain ⟨σ, s1, H, s0⟩ := (this.and (eventually_ge_nhds c.lt)).exists_lt
    rw [← exact_congr (h.move hr c s0 s1), rim_mul_eq_bd r]
    exact bd_exact sf (Pt.continuous_val _) ((circle h hr ⟨ρ0.trans_le s0, s1⟩ ((c.up hr s0 s1).laurentCoeffComplex_closed le_rfl)).2
      (of_support (P := fun a => (small (r / σ ^ (a : ℝ))).Exact Z k) (fun _ => .zero) H))
theorem exists_pol (c : (small r).Closed Z' (k + 1) η) :
    ∃ ρ ω, IsPol Z k r ρ ω ∧ (small r).Exact Z' (k + 1) (η - AlexanderSpanierDeRhamCochain.radialCocycle ρ (t 1) * sum t f ρ ω) := by
  classical
  have sf := isSoft_small (p := p) (R := S) hr.le
  have ct := Pt.continuous_val (p := p) (t 1)
  obtain ⟨K, K1, K2, K3⟩ := c.supp
  obtain ⟨ρ, l, s⟩ := (exists_radius K2 fun y m => h.lt y (K1 m)).exists
  have z (y) (m : y ∈ Z') (u : ρ ≤ y (t 1)) := K3 y ⟨m, fun k => (s y k).not_ge u⟩
  obtain ⟨-, -, -, -, e⟩ := disc h hr l (c.restrict ⟨_, isClosed_Icc.preimage ct, rfl⟩)
  obtain ⟨-, b, cb, n⟩ := e (exact_null c.deg fun y m => z y m.1 m.2.1)
  rw [add_sub_cancel_right] at cb
  obtain ⟨cl, E⟩ := bd_prim sf ct (fun y => y.nonneg _) c.deg z cb n
  obtain ⟨ω, cω, E'⟩ := (bij_ann h hr l.1.le le_rfl l k).surj _ cl.neg
  simp only [laurent_closed_iff, max_self] at cω
  have F (P : ℚ → Prop) [DecidablePred P] (a : ℚ) : (small (r / ρ ^ (a : ℝ))).Closed Z k (ω.filter P a) := by
    rw [Finsupp.filter_apply]; split_ifs; exacts [cω.2 a, .zero]
  have sp : ↑(ω.filter (· ∈ PInvertedNaturals p)).support ⊆ exps p 0 := fun a m => .inl (Finset.mem_filter.1 m).2
  have cp := (bij_ann h hr le_rfl l.1.le l k).closed _ (laurent_closed_iff.2 ⟨sp, by simpa only [max_eq_right (zero_rpow_le l.1 _)] using F (· ∈ PInvertedNaturals p)⟩)
  have := (E.add (bd_exact sf ct (E'.add (exact_change h hr sp (F _) l.1.le)))).add (bd_prim sf ct (fun y => y.nonneg _) (zero_mem _) (fun _ _ _ => zero_mem _) cp.toChain
    fun y m => sub_mem (zero_mem _) (cp.closed y m)).2
  refine ⟨ρ, ω.filter (· ∉ PInvertedNaturals p), ⟨l.1, l.2, fun a m => ?_, F _⟩, (congrArg _ ?_).mp this⟩
  · obtain ⟨m, n⟩ := Finset.mem_filter.1 m
    exact ((exps_cases (cω.1 m)).resolve_left (n ·.2)).imp not_le.1 And.right
  · rw [rim_mul_eq_bd r, eq_sub_of_add_eq' (ω.filter_pos_add_filter_neg (· ∈ PInvertedNaturals p))]
    simp only [AddMonoidHom.map_add, AddMonoidHom.map_sub, AddMonoidHom.map_neg, LinearMap.map_sub]; abel
theorem vanishes (v : (small r).Vanishes Z k) : (small r).Vanishes Z' (k + 1) := fun η c => by
  obtain ⟨ρ, ω, c, e⟩ := h.exists_pol hr c
  exact (exact_congr e).2 ((h.exact_iff hr c).2 fun a => v _ (by simpa using c.mono hr c.lt.le a))
end IsPerfDisc
end ArtinSoluble.L.BerkovichSpaces
