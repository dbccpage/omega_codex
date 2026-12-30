import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Basic
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.LocalCohomology.Local
noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {N d r : ℕ} (o : Fin d ≃ n × X.Φ) {y : n → k} {S : Set (ChartCandidate (n × X.Φ))} {c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ)}

theorem bd_sec (hS : S ∈ chartsAvoidingLatticeFilter X n N) (ch : ∀ U ∈ S, IsChart X N U) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hr : r ≤ d)
    (hc : ∀ s, IsListOfLengthIn S r s → c s ∈ sec X N y s) (z : Cyc S r c) (h : r = d → ∀ x, PoleAt o S c (Z.K.emb X.Φ x) 0) :
    Bd S (sec X N y) r (p ^ N • c) := by
  obtain ⟨a, -, T, le, hT⟩ := wide_of_far hS
  exact hT.global o le ch y0 y1 hr hc z fun e x => e ▸ noPole o (h e x) le

theorem bd_rat (hS : S ∈ chartsAvoidingLatticeFilter X n N) (ch : ∀ U ∈ S, IsChart X N U) (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) (hr : r ≤ d)
    (hc : ∀ s, IsListOfLengthIn S r s → c s ∈ rat (sec X N y s)) (z : Cyc S r c) (h : r = d → ∀ x, PoleAt o S c (Z.K.emb X.Φ x) 0) :
    Bd S (fun s => rat (sec X N y s)) r c := by
  obtain ⟨a, -, T, le, hT⟩ := wide_of_far hS
  obtain ⟨q, q0, hq⟩ := exists_mul hT.fin fun s h => hc s (h.mono le)
  refine .extend' (Mono.rat fun s t h => CechFormalProperties.sec_mono fun U m => ch U (h U m)) le
    (fun i s h j lt => (hT.exact o (h.good ch) (lt.trans_le hr)).rat hT.fin) hc z (.rat (q := p ^ N * q) ?_ (mul_ne_zero (NeZero.ne _) q0))
  rw [mul_smul]
  refine hT.global o le_rfl hT.ch y0 y1 hr hq ((z.mono le).nsmul q) fun e x => ?_
  obtain ⟨b, m, hb⟩ := noPole o (h e x) le
  exact ⟨fun s => q • b s, fun s => nsmul_mem (m s) q, fun s h => by rw [cob_smul, Pi.smul_apply, ← smul_sub]; exact nsmul_mem (hb s (e ▸ h)) q⟩

theorem poles_rat (y0 : Dvd X 0 y) (y1 : ¬ Dvd X N y) {a : k} (ha : ∀ σ ∈ X.Φ, ‖X.ι (σ a)‖ = p ^ N) (x : n → k)
    (ch : ∀ U ∈ S, IsChart X N U ∧ ∀ l : n → k, (∀ i, IsIntegral ℤ ((l i - x i) / a)) → U.2 (Z.K.emb X.Φ l) = 0) :
    ∃ c : List (ChartCandidate (n × X.Φ)) → Fn (n × X.Φ), (∀ s, IsListOfLengthIn S d s → c s ∈ rat (sec X N y s)) ∧ Cyc S d c ∧
      ∀ l, PoleAt o S c (Z.K.emb X.Φ l) ({l : n → k | ∀ i, IsIntegral ℤ ((l i - x i) / a)}.indicator (chr y) l) := by
  obtain ⟨C, C0, h⟩ := exists_pole (N := N) o
  obtain ⟨c, m, z, h⟩ := h y y x a 1 y0 y1 (by simp [Dvd]) (fun σ m => (ha σ m).ge) (by
    rw [map_one, norm_one, Finset.prod_congr rfl fun (i : n × X.Φ) _ => ha _ i.2.2, Finset.prod_const]
    exact one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.2 NeZero.one_le)))
  have C1 := Nat.cast_ne_zero (R := ℂ).2 C0
  refine ⟨fun s => (C : ℂ)⁻¹ • c s, fun s _ => ⟨C, C0, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ C1]; exact m s⟩,
    fun s h => by rw [cob_smul, z s (h.mono ch), smul_zero], fun l => CechFormalProperties.Pole.poleAt ?_ fun U h => CechFormalProperties.ok_of_isChart (ch U h).1⟩
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h l
  rw [mul_one] at h3 h4
  refine ⟨t, fun s => CechFormalProperties.cst (C : ℂ)⁻¹ * e s, h1, fun s => mul_mem (CechFormalProperties.cst_mem _) (h2 s),
    fun ne U m => h3 (mul_ne_zero C1 ne) U (ch U m), fun U m => ?_⟩
  have := Ideal.mul_mem_left _ (CechFormalProperties.cst (C : ℂ)⁻¹) (h4 U fun i => ch _ (m i))
  rwa [mul_sub, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel_left₀ C1, ← cob_mul, ← CechFormalProperties.smul_eq] at this

theorem van_mem {a : k} (a0 : a ≠ 0) (x : n → k) : van X N a x ∈ chartsAvoidingLatticeFilter X n N := by
  obtain ⟨q, q0, hq⟩ := (X.isLevel_std (n := n)).tors.ge ⟨x, rfl⟩
  obtain ⟨m, m0, hm⟩ := (X.isLevel_std (n := n)).tors.ge ⟨fun _ => a, rfl⟩
  rw [← map_nsmul, mem_std] at hq hm
  refine CechFormalProperties.chartsAvoidingLatticeFilter_basis.mem_iff.2 ⟨q * m, mul_ne_zero q0 m0, fun U h => ⟨h.1, fun l hl => h.2 l fun i => ?_⟩⟩
  refine (congrArg (IsIntegral ℤ) ?_).mpr ((((hl i).mul (hm i)).nsmul q).add ((hq i).nsmul m))
  simp; field_simp; ring

variable {A : List (ChartCandidate (n × X.Φ)) → AddSubgroup (Fn (n × X.Φ))}

theorem ev_far {P : List (ChartCandidate (n × X.Φ)) → Prop} : (∀ᶠ s in far X n N, P s) ↔ ∃ S ∈ chartsAvoidingLatticeFilter X n N, ∀ s, (∀ U ∈ s, U ∈ S) → P s :=
  eventually_lift'_iff (h := fun S => {s : List (ChartCandidate (n × X.Φ)) | ∀ U ∈ s, U ∈ S}) fun _ _ le _ h U m => le (h U m)

theorem coe_mem_cochains (h : ∀ s, c s ∈ A s) (r : ℕ) :
    (↑(fun s : List (ChartCandidate (n × X.Φ)) => if s.length = r then c s else 0) : Cx X n N) ∈ cochains X N A r :=
  ⟨_, fun s _ => by dsimp only; split_ifs; exacts [h s, rfl], rfl⟩

theorem exists_dC_eq_of_chart_exactness {S₀} (h₀ : S₀ ∈ chartsAvoidingLatticeFilter X n N) (hc : (c : Cx X n N) ∈ cochains X N A (r + 1)) (z : dC (c : Cx X n N) = 0)
    (h : ∀ S ∈ chartsAvoidingLatticeFilter X n N, S ⊆ S₀ → (∀ U ∈ S, IsChart X N U) → (∀ s, IsListOfLengthIn S (r + 1) s → c s ∈ A s) → Cyc S (r + 1) c → Bd S A (r + 1) c) :
    ∃ b ∈ cochains X N A r, dC b = c := by
  obtain ⟨f, m, e⟩ := hc
  rw [cechDifferential_coe] at z
  obtain ⟨S, hS, ev⟩ := ev_far.1 ((Germ.coe_eq.1 e).and (Germ.coe_eq.1 z))
  replace hS := inter_mem hS (inter_mem h₀ (CechFormalProperties.chartsAvoidingLatticeFilter_basis.mem_of_mem one_ne_zero))
  obtain ⟨b, b1, b2⟩ := h _ hS (fun _ h => h.2.1) (fun _ h => h.2.2.1)
    (fun s h => by simpa [h.1, (ev s fun U m => (h.2 U m).1).1] using m s trivial) fun s h => (ev s fun U m => (h.2 U m).1).2
  refine ⟨_, coe_mem_cochains b1 r, (cechDifferential_coe _).trans (Germ.coe_eq.2 (ev_far.2 ⟨_, hS, fun s h => ?_⟩))⟩
  by_cases l : s.length = r + 1
  · exact (cob_congr fun t _ e => if_pos (by omega)).trans (b2 s ⟨l, h⟩).symm
  · refine ((cob_congr fun t _ e => if_neg (by omega)).trans cob_zero).trans (.symm ?_)
    simpa [l, (ev s fun U m => (h U m).1).1] using m s trivial

include o in
theorem exact_stalk (hS : S ∈ chartsAvoidingLatticeFilter X n N) (ch : ∀ U ∈ S, IsChart X N U) (hr : r < d) :
    Exact S (stalk X N y) r ∧ Exact S (fun s => rat (stalk X N y s)) r := by
  obtain ⟨a, -, T, le, hT⟩ := wide_of_far hS
  have mo : Mono S (stalk X N y) := fun s t h => CechFormalProperties.stalk_mono fun U m => ch U (h U m)
  have ex := hT.exact_stalk (y := y) (w := []) o (by simp) hr
  exact ⟨fun c m z => .extend' mo le (fun i s h j lt => hT.exact_stalk o (h.ch ch) (lt.trans hr)) (fun s _ => m s) z (ex c m (z.mono le)),
    fun c m z => .extend' mo.rat le (fun i s h j lt => (hT.exact_stalk o (h.ch ch) (lt.trans hr)).rat hT.fin) (fun s _ => m s) z
      (ex.rat hT.fin c m (z.mono le))⟩

include o in
theorem loc_rat_exact (hr : r + 1 < d) {c : Cx X n N} (hc : c ∈ cochains X N (fun s => rat (stalk X N y s)) (r + 1)) (h : dC c = 0) :
    ∃ b ∈ cochains X N (fun s => rat (stalk X N y s)) r, dC b = c := by
  induction c using Germ.inductionOn
  exact exists_dC_eq_of_chart_exactness univ_mem hc h fun S hS _ ch => (exact_stalk o hS ch hr).2.bd

end ArtinSoluble.C.Zeta.EisensteinKronecker.CechLocalCohomology
