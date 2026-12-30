import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.UniformOverconvergence.OverconvergenceCriterion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.MultilinearLimit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Limits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values
noncomputable section
namespace ArtinSoluble.L.Multivectors.UniformOverconvergence
open Filter Topology Iwasawa IsLocalRing
open Ultra (HasLim)
open Fam (Coef)
variable {p : ℕ} [hp : Fact p.Prime] {G Y Λ A K : Type} [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] (E : Edge p G)
  [CommRing Λ] [IsLocalRing Λ] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedField K] [NormedAlgebra ℂ_[p] K] [IsUltrametricDist K] [CompleteSpace K] {c m k : ℕ} {χ : Chars G ℂ_[p]} {ι : Λ →+* A}

variable (c m χ ι) in
def term (b : ℕ → Iwasawa Λ G) (k : ℕ) : A := (E.t χ ^ (c * k + m))⁻¹ • ev ι (b k) χ

variable {E}

theorem sum_term (h : IsPoint ι) (t0 : E.t χ ≠ 0) (b N) : ∑ k ∈ .range (N + 1), term E c m χ ι b k = term E c m χ ι (num (E.T Λ ^ c) b) N := by
  have e : h.evHom χ (E.T Λ) = algebraMap _ A (E.t χ) := by simp only [Edge.T, Edge.t, map_sub, map_one]; rw [h.evHom_apply, ev_of (p := p)]
  simp only [term, Algebra.smul_def, ← inv_pow, map_pow, mul_comm _ (ev ι _ χ)]
  exact sum_eq (h.evHom χ) (by rw [e, ← map_mul, mul_inv_cancel₀ t0, map_one]) N

theorem norm_term {ι : Λ →+* K} (h : IsPoint ι) (one : ∀ a, ‖ι a‖ ≤ 1) (near : χ ∈ E.nearSet ℂ_[p] (c + 1)) {b : ℕ → _} (mem : b k ∈ I₀ Λ E ^ k) :
    ‖term E c m χ ι b k‖ ≤ (‖E.t χ‖ ^ m)⁻¹ * ‖E.t χ‖ ^ k := by
  have t0 := norm_pos_iff.2 (E.t_ne_zero near)
  have := norm_mem (h.evHom χ) (norm_ev_le (p := p) one · χ) (pow_pos t0 (c + 1)).le
    (Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun d m => ?_⟩) k _ mem
  · rw [term, norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity)]
    exact this.trans_eq (by field_simp; ring)
  · rw [map_natCast, ← map_natCast (algebraMap ℂ_[p] K), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
    exact near.1
  · rw [map_sub, map_one, h.evHom_apply, ev_of (p := p), ← map_one (algebraMap ℂ_[p] K), ← map_sub, norm_algebraMap']
    exact near.2 d m.1 m.2

variable (P : Limit p Y A)

theorem has_of_approx {s a} (h : ∀ ε : ℝ, 0 < ε → ∃ t b, P.Has t b ∧ dist a b ≤ ε ∧ ∀ x, ∀ᶠ m in NatHyperfilter, ‖s x m - t x m‖ ≤ ε) : P.Has s a := by
  obtain ⟨a', k⟩ := P.closed (s := s) fun ε ε0 => let ⟨t, b, k, _, l⟩ := h ε ε0; ⟨t, b, k, l⟩
  obtain ⟨C, bd⟩ := P.bound
  suffices a = a' from this ▸ k
  refine eq_of_forall_dist_le fun δ δ0 => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt δ0 (C + 1)
  obtain ⟨t, b, l, d, n⟩ := h ε ε0
  have := bd (P.add k (P.smul (-1) l)) (r := ε) (by simpa [← sub_eq_add_neg] using n)
  rw [neg_one_smul, ← sub_eq_add_neg, ← dist_eq_norm] at this
  linarith [dist_triangle_right a a' b]

theorem norm_WW_le_one {C : Coef p} (a : C.WW) : ‖C.WW.subtype a‖ ≤ 1 := by simpa using C.ultralimitRing_dvd_iff.1 (one_dvd a)
theorem norm_Br_le_one {C : Coef p} (a : C.Br) : ‖C.Br.subtype a‖ ≤ 1 := by simpa using C.unramifiedCompositumRing_dvd_iff.1 (one_dvd a)

theorem dist_ev {M ρ} (h : ∀ a, ‖ι a‖ ≤ M) {U : OpenSubgroup G} [Fintype (G ⧸ U.toSubgroup)] (o : Integ.OscillationLe (fun g => (χ g : ℂ_[p])) U ρ) (b) :
    dist (ev ι b χ) (∑ g, (χ g.out : ℂ_[p]) • ι ((Iwasawa.proj U b).coeff g)) ≤ M * ρ := by
  have := Integ.dist_integral_riemannSum_le (p := p) h (Units.continuous_val.comp χ.continuous) b o
  simp only [Integ.riemannSum₃, Integ.S_mapDomain] at this
  rwa [ev_eq_integ, ← Finsupp.sum_fintype _ (fun (g : G ⧸ U.toSubgroup) a => (χ g.out : ℂ_[p]) • ι a) (by simp)]

variable (y : Y → Fam.Pt p Λ) (hι : IsPoint ι) (has : ∀ a s, (∀ i, HasLim (s i) ((y i).x a)) → P.Has s (ι a))

include hι has in
theorem has_ev {b : Iwasawa Λ G} {s : Y → ℕ → ℂ_[p]} (h : ∀ i, HasLim (s i) (ev (y i).x b χ)) : P.Has s (ev ι b χ) := has_of_approx P fun ε ε0 => by
  obtain ⟨M, hM⟩ := hι.bdd
  obtain ⟨ρ, ρ0, lt⟩ := exists_pos_mul_lt ε0 (M ⊔ 1)
  have hc : Continuous fun g => (χ g : ℂ_[p]) := Units.continuous_val.comp χ.continuous
  obtain ⟨U, o⟩ := Integ.exists_oscillationLe (p := p) hc ρ0
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  choose t l using fun a i => Ultra.exists_seq ((y i).x a)
  have k := P.sum (fun g : G ⧸ U.toSubgroup => P.smul (χ g.out).val (has _ _ (l ((Iwasawa.proj U b).coeff g)))) .univ
  have d := (dist_ev (ι := ι) (χ := χ) (fun a => le_sup_of_le_left (hM a)) o b).trans lt.le
  refine ⟨_, _, k, d, fun i => ?_⟩
  have d := (dist_ev (ι := (y i).x) (χ := χ) (fun a => le_sup_of_le_right (show ‖(y i).x a‖ ≤ 1 by
    rw [Fam.Pt.x, RingHom.comp_apply]; exact norm_WW_le_one _)) o b).trans_lt lt
  have k := HasLim.sum .univ fun (g : G ⧸ U.toSubgroup) _ => Fam.OverconvergentLimits.hasLim_smul (χ g.out).val (l ((Iwasawa.proj U b).coeff g) i)
  rw [dist_eq_norm] at d
  simpa only [smul_eq_mul] using ((h i).sub k).tendsto_norm.eventually_le_const d

variable (c m) in
structure IsSeries {C : Coef p} (bs : ℕ → ℕ → Iwasawa C.Br G) (b : ℕ → Iwasawa C.WW G) (Θ : E.𝔸 C.WW) : Prop where
  memIdealPow : ∀ j k, bs j k ∈ I₀ _ E ^ k
  mem : ∀ k, b k ∈ I₀ _ E ^ k
  exp : Θ.HasExp c m b
  lim : ∀ k U g, HasLim (fun j => ((Iwasawa.proj U (bs j k)).coeff g).1) ((Iwasawa.proj U (b k)).coeff g).1

variable (c m) in
theorem exists_series {C : Coef p} {bs : ℕ → ℕ → Iwasawa C.Br G} (h : ∀ j k, bs j k ∈ I₀ _ E ^ k) : ∃ b, ∃ Θ : E.𝔸 _, IsSeries c m bs b Θ := by
  obtain ⟨l, -, hl⟩ := Fam.OverconvergentLimits.exists_lim C
  choose b mem e using fun k => exists_mix E l.toAddMonoidHom (h · k)
  obtain ⟨Θ, ex⟩ := Bdry.exists_hasExp (T := E.T C.WW) c m fun k => Ideal.pow_right_mono (I₀_le E) k (mem k)
  exact ⟨b, Θ, h, mem, ex, fun k U g => by rw [e]; exact hl _⟩

variable [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {F : E.𝔸 Λ}

include hι in
theorem hasSum_of_mul {N : ℕ} (N0 : N ≠ 0) {β : ℕ → Iwasawa Λ G} (o : F.IsOver) (h : Bdry.HasExp c m (algebraMap (Iwasawa Λ G) _ N * F) (N * β ·)) :
    ∀ᶠ χ in E.near ℂ_[p], HasSum (term E c m χ ι β) (E.val ι F χ) := by
  filter_upwards [E.eventually_conv hι c, E.val_mul hι (Bdry.isOver_algebraMap (N : Iwasawa Λ G)) o, E.val_algebraMap hι] with χ cv a b
  have e : ev ι N χ = algebraMap ℂ_[p] A N := (map_natCast (hι.evHom χ) N).trans (map_natCast _ N).symm
  have := (cv.hasSum h).const_smul (N : ℂ_[p])⁻¹
  rw [← Edge.val, a, b] at this
  simp only [hι.ev_mul (p := p), e, ← Algebra.smul_def, smul_comm (E.t χ ^ _)⁻¹ (N : ℂ_[p]), inv_smul_smul₀ (Nat.cast_ne_zero (R := ℂ_[p]) |>.2 N0)] at this
  exact this

include hι has in
theorem has_val [IsDomain Λ] [CharZero Λ] {e : ℕ} (sharp : ∀ k a, (∀ i, ‖(y i).x a‖ ≤ (p : ℝ)⁻¹ ^ (k + e)) → (p : Λ) ^ k ∣ a) (c0 : 0 < c)
    {bs : ∀ i, ℕ → ℕ → Iwasawa (y i).C.Br G} {b : ∀ i, ℕ → Iwasawa (y i).C.WW G}
    (h : ∀ i, IsSeries c m (bs i) (b i) (E.spec (y i).f F)) : F.IsOver ∧ ∀ᶠ χ in E.near ℂ_[p], ∀ s : Y → ℕ → ℂ_[p],
      (∀ i, ∀ᶠ j in NatHyperfilter, HasSum (term E c m χ (y i).C.Br.subtype (bs i j)) (s i j)) → P.Has s (E.val ι F χ) := by
  have := charZero_of_injective_algebraMap (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  obtain ⟨o, β, ex, cong⟩ := descend (fun i => (y i).f) (e := e) (fun k a d => sharp k a fun i => ((y i).C.ultralimitRing_dvd_iff.1 (d i)).trans (by
    rw [Subring.coe_pow, norm_pow, Subring.coe_natCast, ← map_natCast (algebraMap ℂ_[p] (Ultra ℂ_[p])), norm_algebraMap',
      ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p])) c0 (fun i => (h i).exp) fun i => (h i).mem
  refine ⟨o, ?_⟩
  filter_upwards [hasSum_of_mul hι (NeZero.ne _) o ex, E.eventually_nearSet ℂ_[p] (c + 1)] with χ sum near s hs
  have t0 := E.t_ne_zero near
  have t1 : ‖E.t χ‖ < 1 := E.norm_lt_of_mem χ E.γ_mem
  refine has_of_approx P fun ε ε0 => ?_
  have sm := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) t1).const_mul (‖E.t χ‖ ^ m)⁻¹
  obtain ⟨N, l₀, l₁, d⟩ := ((sm.eventually_lt_const (u := ε) (by simpa)).and ((tendsto_add_atTop_nat 1).eventually
    (((sm.div_const (1 - ‖E.t χ‖)).eventually_lt_const (u := ε) (by simpa)).and (Metric.tendsto_nhds.1 sum.tendsto_sum_nat ε ε0)))).exists
  rw [dist_comm, sum_term hι t0] at d
  choose t ht using fun i => Ultra.exists_seq (ev (y i).x (num (E.T Λ ^ c) β N) χ)
  refine ⟨_, _, P.smul _ (has_ev P y hι has ht), d.le, fun i => ?_⟩
  have l : HasLim (fun j => ∑ k ∈ .range (N + 1), term E c m χ (y i).C.Br.subtype (bs i j) k) (∑ k ∈ .range (N + 1), term E c m χ (y i).C.WW.subtype (b i) k) :=
    .sum _ fun k _ => Fam.OverconvergentLimits.hasLim_smul _ (Fam.OverconvergentLimits.hasLim_ev (y i).C.isPoint_unramifiedCompositumRing (y i).C.isPoint_ultralimitRing ((h i).lim k) χ)
  have n := (norm_term (m := m) (y i).C.isPoint_ultralimitRing norm_WW_le_one near (b := fun _ => _) (Ideal.pow_le_pow_right N.le_succ (cong i N))).trans_lt l₀
  rw [term, ← (y i).C.isPoint_ultralimitRing.evHom_apply, RingHom.map_sub, IsPoint.evHom_apply, IsPoint.evHom_apply, ev_mapCoeff (p := p), smul_sub, norm_sub_rev] at n
  rw [sum_term (y i).C.isPoint_ultralimitRing t0] at l
  filter_upwards [hs i, (l.sub (Fam.OverconvergentLimits.hasLim_smul (E.t χ ^ (c * N + m))⁻¹ (ht i))).tendsto_norm.eventually_le_const n] with j a b
  replace a := (norm_sub_le_of_geometric_bound_of_hasSum t1 (fun k => norm_term (y i).C.isPoint_unramifiedCompositumRing norm_Br_le_one near ((h i).memIdealPow j k)) a _).trans l₁.le
  rw [norm_sub_rev] at a
  simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)

end ArtinSoluble.L.Multivectors.UniformOverconvergence
