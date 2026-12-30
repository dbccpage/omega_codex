import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.PlacesAbovePrime
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct Filter Topology
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum Vax)
variable {p : ℕ} [hp : Fact p.Prime]

def Second (d1 : I1) : Prop := ∃ (l : ℚ) (s : GQ), 0 ≤ l ∧ ArtinGalois.Data.sqrtF l ≤ d1.L ∧ s ∈ Gal d1.Q' ∧ s ∉ Gal (ArtinGalois.Data.sqrtF l) ∧
  s * s ∈ Gal d1.L ∧ Qb.conj * s * (Qb.conj * s) ∈ Gal d1.L

namespace Sec
theorem tendsto_pow {z : PadicAlgCl p} (h : ‖z - 1‖ < 1) : Tendsto (fun n : ℕ => z ^ p ^ n) atTop (𝓝 1) := by
  have two : ∀ u : PadicAlgCl p, ‖u‖ ≤ 1 → ∀ n : ℕ, ∃ v, ‖v‖ ≤ 1 ∧ (1 + u) ^ n = 1 + u * (n + u * v) := fun u hu n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨v, hv, e⟩ := ih
      refine ⟨n + (v + u * v), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsUltrametricDist.norm_natCast_le_one _ n)
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv (by rw [norm_mul]; exact mul_le_one₀ hu (norm_nonneg _) hv)))), ?_⟩
      rw [pow_succ, e]; push_cast; ring
  obtain ⟨r, r1, rp, rz⟩ : ∃ r < 1, ‖(p : PadicAlgCl p)‖ ≤ r ∧ ‖z - 1‖ ≤ r :=
    ⟨_, max_lt (by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one) h, le_max_left .., le_max_right ..⟩
  have r0 := (norm_nonneg _).trans rz
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (a := fun n => r ^ (n + 1)) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).comp (tendsto_add_atTop_nat 1)))
  induction n with
  | zero => simpa
  | succ n ih =>
    have le := ih.trans (pow_le_of_le_one r0 r1.le n.succ_ne_zero)
    obtain ⟨v, hv, e⟩ := two _ (le.trans r1.le) p
    rw [add_sub_cancel] at e
    rw [pow_succ, pow_mul, e, add_sub_cancel_left, pow_succ]
    exact norm_mul_le_of_le ih ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le rp ((norm_mul_le_of_le le hv).trans_eq (mul_one r))))

variable (p) in
def Null (A : Fld) (x : GQ) : Prop := ∃ y ∈ Gal A, MapClusterPt x atTop fun n : ℕ => y ^ p ^ n

variable {A A' : Fld} {x : GQ}

theorem Null.conj (h : Null p A x) (γ : GQ) (k : ∀ y ∈ Gal A, γ⁻¹ * y * γ ∈ Gal A') : Null p A' (γ⁻¹ * x * γ) := by
  obtain ⟨y, m, c⟩ := h
  refine ⟨_, k y m, ?_⟩
  simp only [show ∀ n : ℕ, (γ⁻¹ * y * γ) ^ n = γ⁻¹ * y ^ n * γ from fun n => by simpa only [inv_inv] using conj_pow (a := γ⁻¹) (b := y) (i := n)]
  exact c.continuousAt_comp (f := fun z => γ⁻¹ * z * γ) (by fun_prop)

theorem Null.mem (h : Null p A x) : x ∈ Gal A := let ⟨_, m, c⟩ := h
  (InfiniteGalois.fixingSubgroup_isClosed A).mem_of_mapClusterPt c (.of_forall fun _ => pow_mem m _)

theorem Null.kills {X : Type} [Monoid X] [TopologicalSpace X] [T2Space X] (h : Null p A x) (f : GQ → X)
    (mul : ∀ a ∈ Gal A, ∀ b ∈ Gal A, f (a * b) = f a * f b) (cont : ContinuousOn f (Gal A))
    (lim : ∀ y ∈ Gal A, Tendsto (fun n : ℕ => f y ^ p ^ n) atTop (𝓝 1)) {g} (hg : g ∈ Gal A) : f (g * x) = f g := by
  have mx := h.mem
  obtain ⟨y, m, c⟩ := h
  obtain ⟨U, le, t⟩ := mapClusterPt_iff_ultrafilter.1 c
  have pw : ∀ n : ℕ, 1 ≤ n → f (y ^ n) = f y ^ n := Nat.le_induction (by simp) fun n _ ih => by rw [pow_succ, mul _ (pow_mem m _) _ m, ih, pow_succ]
  rw [mul g hg x mx, tendsto_nhds_unique (((cont x mx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun _ => pow_mem m _⟩)).congr
    fun n => pw (p ^ n) NeZero.one_le) ((lim y m).mono_left le), mul_one]

theorem sq_mem {F N : Subgroup GQ} (nm : ∀ g ∈ F, ∀ x ∈ N, g * x * g⁻¹ ∈ N) {a b} (hb : b ∈ F) (h : a⁻¹ * b ∈ N) (s : a * a ∈ N) : b * b ∈ N := by
  rw [show b * b = a * a * (a⁻¹ * b) * (b⁻¹ * (a⁻¹ * b) * b⁻¹⁻¹) by group]
  exact mul_mem (mul_mem s h) (nm _ (inv_mem hb) _ h)

theorem K_normal (G : R.Construct.Ground p) : ∀ g ∈ G.F, ∀ x ∈ G.K, g * x * g⁻¹ ∈ G.K := fun g hg x hx =>
  let ⟨a, b, c, d⟩ := G.mem_K.1 hx; G.mem_K.2 ⟨mul_mem (mul_mem hg a) (inv_mem hg), G.L_normal g hg x b, by simp [c], by simp [d]⟩

theorem exists_lam (G : R.Construct.Ground p) (θ : GQ →* ℤˣ) (hK : G.K ≤ θ.ker) (cx : ∀ s, GQ.IsComplexConjugation s → θ s = -1) : ∃ l : GQ → ℤ_[p],
    IsChar (G.F ⊓ θ.ker) l ∧ (∃ u ∈ G.K, l u ≠ 0) ∧ ∀ c ∈ G.F, θ c = -1 → ∀ x ∈ G.K, l (c * x * c⁻¹) = -l x := by
  classical
  have le : G.K ≤ G.F ⊓ θ.ker := le_inf G.K_le_F hK
  have o := Subgroup.isOpen_mono G.K1_le_K G.K1_open
  have := G.K.quotient_finite_of_isOpen o
  have := G.K.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le le
  have cc := R.Setting.Aux.isComplexConjugation_conj₇
  obtain ⟨g, a, -, h2, h3, -⟩ := ClassicalResults.anticyclotomic_rank (p := p) (F := G.F) (M := G.F ⊓ θ.ker) (n := 1) (Subgroup.isOpen_mono le o) inf_le_left
    (Subgroup.relIndex_eq_two_iff.2 ⟨_, (G.cx _ cc).1, fun x hx => by
      rcases Int.units_eq_one_or (θ x) with e | e <;> simp [hx, mul_mem hx (G.cx _ cc).1, e, cx _ cc]⟩)
    (fun s hs => ⟨(G.cx s hs).1, by simp [cx s hs]⟩) G.v_char (fun x hx => le (G.K1_le_K (G.split _ G.v_char hx)))
    (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨l, hl⟩ : ∃ l : GQ → ℤ_[p], ∀ x : ↥(G.F ⊓ θ.ker), l x = (a 0 x).toAdd := ⟨fun x => if h : _ then (a 0 ⟨x, h⟩).toAdd else 0, fun x => dif_pos x.2⟩
  obtain ⟨n, n0, -, hn⟩ := G.K.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite (g 0).1
  refine ⟨l, ⟨fun x hx y hy => ?_, continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (a 0).continuous).congr fun x => (hl x).symm)⟩,
    ⟨_, hn, (hl (g 0 ^ n)).trans_ne ?_⟩, fun c hc e x hx => ?_⟩
  · rw [hl ⟨x, hx⟩, hl ⟨y, hy⟩, ← toAdd_mul, ← map_mul, ← hl]; rfl
  · rw [map_pow, toAdd_pow]; exact smul_ne_zero n0.ne' fun e => (h2 0 0).1 e rfl
  · rw [hl ⟨x, le hx⟩, hl ⟨_, le (K_normal G c hc x hx)⟩, ← toAdd_inv]
    exact congrArg _ (h3 0 c hc (by simp [e]) _ _ rfl)
end Sec
open Sec

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

variable (d10) in
structure IsSecond (r : GQ) : Prop where
  mem : r ∈ Gal d10.Ω
  onE : quadChar (-(d2.q1 : ℚ)) r = -1
  cyc : Qb.conj⁻¹ * r ∈ Gal (DworkFamily.St.cyc p)
  notMem : r ∉ Gal d1.L
  complex : ∀ g, r⁻¹ * (g⁻¹ * Qb.conj * g) ∉ Gal d1.L

theorem Sec.conj_mem_gal_Mt {γ y} (hγ : γ ∈ Gal d2.kp) (hy : y ∈ Gal d6.Mt) : γ⁻¹ * y * γ ∈ Gal d6.Mt := by
  obtain ⟨a, b, c⟩ := mem_gal_iff_cocycle_zero_and_quadChar_one.1 hy
  refine mem_gal_iff_cocycle_zero_and_quadChar_one.2 ⟨mul_mem (mul_mem (inv_mem hγ) a) hγ, ?_, by simp [c]⟩
  rw [mul_assoc, d6.cocyc _ (inv_mem hγ) _ (mul_mem a hγ), show d6.c (y * γ) = d6.c γ by simp [d6.cocyc y a γ hγ, b, ω_eq, c],
    ← d6.cocyc _ (inv_mem hγ) _ hγ, inv_mul_cancel]
  exact (mem_gal_iff_cocycle_zero_and_quadChar_one.1 (one_mem _)).2.1

theorem Sec.same (H : InOmega d10 d9.F) {d} {a : GQ → Fin d → ℤ_[p]} (ha : IsChar (Gal (d2.k ⊔ d9.F ⊔ d6.M)) a) {t : Fin p → GQ}
    (ht : ∀ j, t j ∈ Gal d9.F) {r x} (hr : r ∈ Gal d9.F) (hx : Null p (d2.k ⊔ d9.F ⊔ d6.Mt) x) :
    d8.r0 ((r * x) ^ 2) = d8.r0 (r ^ 2) ∧ Vax t (d2.k ⊔ d9.F ⊔ d6.M) a ((r * x) ^ 2) = Vax t (d2.k ⊔ d9.F ⊔ d6.M) a (r ^ 2) := by
  have nm : ∀ γ ∈ Gal d9.F, ∀ y ∈ Gal (d2.k ⊔ d9.F ⊔ d6.Mt), γ⁻¹ * y * γ ∈ Gal (d2.k ⊔ d9.F ⊔ d6.Mt) := fun γ hγ y hy => by
    simp only [R.Construct.mem_sup] at hy ⊢
    have m := mul_mem (mul_mem (inv_mem hγ) hy.1.2) hγ
    exact ⟨⟨(mem_k (H.gal_le_gal_subfield m)).2 (by simp [(mem_k (H.gal_le_gal_subfield hy.1.2)).1 hy.1.1]), m⟩, conj_mem_gal_Mt (H.gal_le_gal_subfield hγ) hy.2⟩
  have toM : ∀ {y}, y ∈ Gal d6.Mt → y ∈ Gal d6.M := fun h => (d6.hM _).2 ((mem_gal_iff_cocycle_zero_and_quadChar_one.1 h).imp_right (·.1))
  have key : ∀ g x, Null p (d2.k ⊔ d9.F ⊔ d6.Mt) x → d8.r0 (g * x) = d8.r0 g ∧ Vax t (d2.k ⊔ d9.F ⊔ d6.M) a (g * x) = Vax t (d2.k ⊔ d9.F ⊔ d6.M) a g := by
    intro g x hx
    have e : ∀ u v : GQ, u⁻¹ * (g * x) * v = u⁻¹ * g * v * (v⁻¹ * x * v) := fun _ _ => by group
    constructor
    · have k : ∀ (A B : Matrix (Fin p) (Fin p) (PadicAlgCl p)) {_ : Decidable (IsUnit A)} {_ : Decidable (IsUnit B)}, (∀ i j, A i j = B i j) →
          (if h : IsUnit A then h.unit else 1) = if h : IsUnit B then h.unit else 1 := fun A B _ _ h => by obtain rfl := Matrix.ext h; congr
      refine k _ _ fun i j => ?_
      have n : Null p d7.frakKCompositumM _ := hx.conj (d8.s j) fun y hy => by
        simp only [R.Construct.mem_sup] at hy
        exact R.Construct.mem_sup.2 ⟨mul_mem (mul_mem (inv_mem (d8.cos.1 j)) (R.Construct.mem_sup.2 ⟨hy.1.1, Gal_anti H.kkp_le_field hy.1.2⟩)) (d8.cos.1 j),
          toM (conj_mem_gal_Mt (Gal_anti ((field_le_largerField d7).trans le_sup_right) (d8.cos.1 j)) hy.2)⟩
      refine @if_ctx_congr _ _ _ (_) (_) _ _ _ _ (by rw [e]; exact mul_mem_cancel_right n.mem) (fun m => ?_) fun _ => rfl
      rw [e]
      refine n.kills (fun g => (d8.ψ g).val 0 0) (fun x hx y hy => by simp [d8.hψ.1.1 x hx y hy, Matrix.mul_apply])
        ((continuous_id.matrix_elem 0 0).comp_continuousOn d8.hψ.1.2) (fun y hy => Sec.tendsto_pow ?_) m
      exact d8.hψ.2.1 y hy
    · funext i j
      have n : Null p (d2.k ⊔ d9.F ⊔ d6.M) _ := hx.conj (t j) fun y hy => R.Construct.mem_sup.2 ((R.Construct.mem_sup.1 (nm _ (ht j) y hy)).imp_right toM)
      refine @if_ctx_congr _ _ _ (_) (_) _ _ _ _ (by rw [e]; exact mul_mem_cancel_right n.mem) (fun m => ?_) fun _ => rfl
      have : T2Space (Multiplicative (Fin d → ℤ_[p])) := inferInstanceAs (T2Space (Fin d → ℤ_[p]))
      have := n.kills (fun g => Multiplicative.ofAdd (a g)) ha.mul ha.cont (fun y _ => show Tendsto (fun n : ℕ => p ^ n • a y) atTop (𝓝 0) from
        tendsto_pi_nhds.2 fun i => by
          simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const (a y i)) m
      unfold ArtinGalois.Data.universalCharacterModP
      rw [e, Multiplicative.ofAdd.injective this]
  rw [show (r * x) ^ 2 = r ^ 2 * (r⁻¹ * x * r) * x by simp [pow_two, mul_assoc], (key _ _ hx).1, (key _ _ hx).2]
  exact key _ _ (hx.conj r (nm r hr))

theorem Second.exists (h : Second d1) (H : InOmega d10 d9.F) {r c : GQ} (hr : ∀ x ∈ d9.K ⊔ d10.Ω, (r : GQ) x = Qb.conj x) (hc : d9.IsAdaptedConjugation c)
    (ηc : H.ground.η c = -1) : ∃ x, Null p (d2.k ⊔ d9.F ⊔ d6.Mt) x ∧ IsSecond d10 (r * x) ∧ ArtinGalois.Data.Good (p := p) d9.K c ((r * x) ^ 2) := by
  obtain ⟨l, s, l0, lL, sQ, sl, s2, cs2⟩ := h
  have cc := R.Setting.Aux.isComplexConjugation_conj₇
  obtain ⟨cF, -, cE, -⟩ := H.cx cc
  have onL : ∀ {g}, g ∈ Gal d1.L → quadChar l g = 1 := fun h => quadChar_eq_one.2 (Gal_anti lL h)
  have nK : ∀ g ∈ Gal d9.F, ∀ x ∈ Gal d9.K, g * x * g⁻¹ ∈ Gal d9.K := K_normal H.ground
  have onK : ∀ {a b}, a⁻¹ * b ∈ Gal d9.K → quadChar l a = quadChar l b ∧ quadChar (-(d2.q1 : ℚ)) a = quadChar (-(d2.q1 : ℚ)) b ∧ epsBar p a = epsBar p b :=
    fun h => by simpa only [map_mul, map_inv, inv_mul_eq_one] using (H.mem_K.1 h).2.imp_left onL
  obtain ⟨y, yΩ, yL, yk, yε, yM⟩ : ∃ y ∈ Gal d10.Ω, s⁻¹ * y ∈ Gal d1.L ∧ y ∈ Gal d2.k ∧ y ∈ Gal (DworkFamily.St.cyc p) ∧ y ∈ Gal d6.Mt := by
    obtain ⟨g, g0, g1, g2, g3, g4⟩ := H.claims9.2.1 s sQ 1 1 (one_mem _) 1 (one_mem _)
    obtain ⟨k, hk, hΩ⟩ := H.approx g0
    simp only [I9.K, ArtinGalois.Data.Kf, R.Construct.mem_sup] at hk
    exact ⟨_, hΩ, mul_assoc s⁻¹ g k ▸ mul_mem (agree g1) hk.1.1.1.1, mul_mem (mem_Gal.2 g2) hk.1.1.1.2, mul_mem (mem_Gal.2 g3) hk.1.2, mul_mem (mem_Gal.2 g4) hk.2⟩
  have yF := Gal_anti H.le yΩ
  have yE := (mem_k (H.gal_le_gal_subfield yF)).1 yk
  rw [mem_cyc_one] at yε
  have yl : quadChar l y = -1 := (Int.units_eq_one_or _).resolve_left fun e => sl (quadChar_eq_one.1 (by simpa [e] using onL yL))
  have c2 : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])
  have y2 : y * y ∈ Gal d9.K := H.mem_K.2 ⟨mul_mem yF yF, sq_mem H.ground.L_normal yF yL s2, by simp, by simp [yε]⟩
  have e2 : Qb.conj * y * (Qb.conj * y) ∈ Gal d9.K := H.mem_K.2 ⟨mul_mem (mul_mem cF yF) (mul_mem cF yF),
    sq_mem H.ground.L_normal (mul_mem cF yF) (by rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left]) cs2, by simp,
    by simpa [yε] using congrArg (epsBar p) c2⟩
  obtain ⟨rK, rΩ⟩ := R.Construct.mem_sup.1 (agree hr)
  rw [mul_mem_cancel_left (inv_mem (mem_Gal.2 (d10.hΩ.2.2.1 _ cc)))] at rΩ
  let θ := quadChar l * quadChar (-(d2.q1 : ℚ))
  have θK : ∀ {u}, u ∈ Gal d9.K → u ∈ H.ground.F ⊓ θ.ker := fun h => let ⟨a, b, c, _⟩ := H.mem_K.1 h; ⟨a, by simp [θ, onL b, c]⟩
  have cl := (quadChar_complexConjugation_eq_one_iff cc).2 l0
  obtain ⟨lam, ch, ⟨u, uK, u0⟩, anti⟩ := exists_lam H.ground θ (fun _ h => (θK h).2) fun s h => by simp [θ, (quadChar_complexConjugation_eq_one_iff h).2 l0, (H.cx h).2.2.1]
  have inθ : ∀ x ∈ Gal d10.Ω, y⁻¹ * x ∈ Gal d9.K → r * x ∈ H.ground.F ⊓ θ.ker := fun x a b =>
    ⟨Gal_anti H.le (mul_mem rΩ a), by simp [θ, ← (onK b).1, ← (onK b).2.1, ← (onK rK).1, ← (onK rK).2.1, yl, yE, cE, cl]⟩
  obtain ⟨x, n, xΩ, xK, x0⟩ : ∃ x, Null p (d2.k ⊔ d9.F ⊔ d6.Mt) x ∧ x ∈ Gal d10.Ω ∧ y⁻¹ * x ∈ Gal d9.K ∧ lam (r * x) ≠ 0 := by
    obtain ⟨x, cp⟩ : ∃ x, MapClusterPt x atTop fun n : ℕ => y ^ p ^ n := exists_clusterPt_of_compactSpace _
    have n : Null p (d2.k ⊔ d9.F ⊔ d6.Mt) x := ⟨y, by simp only [R.Construct.mem_sup]; exact ⟨⟨yk, yF⟩, yM⟩, cp⟩
    have xΩ : x ∈ Gal d10.Ω := Null.mem ⟨y, yΩ, cp⟩
    have xK : y⁻¹ * x ∈ Gal d9.K := ((InfiniteGalois.fixingSubgroup_isClosed d9.K).preimage (continuous_const_mul y⁻¹)).mem_of_mapClusterPt cp (.of_forall fun n => by
      obtain ⟨m, e⟩ : Odd (p ^ n) := (hp.out.odd_of_ne_two (by have := H.ground.seven_le; omega)).pow
      rw [Set.mem_preimage, e, pow_succ', inv_mul_cancel_left, pow_mul, pow_two]; exact pow_mem y2 m)
    by_cases z : lam (r * x) = 0
    swap; exact ⟨x, n, xΩ, xK, z⟩
    have xF := inv_mem (Gal_anti H.le xΩ)
    have uF := (H.mem_K.1 uK).1
    have m := nK _ xF _ (inv_mem uK)
    have e : ∀ g, g * (u⁻¹ * x * u) = g * x * (x⁻¹ * u⁻¹ * x⁻¹⁻¹ * u) := fun _ => by group
    refine ⟨_, n.conj u fun v hv => ?_, conj_Ω d10 (inv_mem uF) xΩ, by rw [e]; exact mul_mem xK (mul_mem m uK), ?_⟩
    · have k : u ∈ Gal (d2.k ⊔ d9.F) := R.Construct.mem_sup.2 ⟨(mem_k (H.gal_le_gal_subfield uF)).2 (H.mem_K.1 uK).2.2.1, uF⟩
      exact R.Construct.mem_sup.2 ((R.Construct.mem_sup.1 hv).imp (fun h => mul_mem (mul_mem (inv_mem k) h) k) (conj_mem_gal_Mt (H.gal_le_gal_subfield uF)))
    rw [e, ch.mul _ (inθ x xΩ xK) _ (θK (mul_mem m uK)), z, ch.mul _ (θK m) _ (θK uK),
      anti _ xF (by simp [θ, ← (onK xK).1, ← (onK xK).2.1, yl, yE]) _ (inv_mem uK)]
    have := ch.mul _ (θK (inv_mem uK)) _ (θK (mul_mem uK uK))
    rw [inv_mul_cancel_left, ch.mul _ (θK uK) _ (θK uK)] at this
    exact fun h => u0 (add_self_eq_zero.1 (by linear_combination h - this))
  refine ⟨x, n, ⟨mul_mem rΩ xΩ, by simp [← (onK xK).2.1, ← (onK rK).2.1, yE, cE], mem_cyc_one.2 (by simp [← (onK xK).2.2, ← (onK rK).2.2, yε]),
    fun h => by simpa [← (onK xK).1, ← (onK rK).1, yl, cl] using onL h, fun g h => ?_⟩,
    ?_, lam, fun a x b y => ch.mul a (θK x) b (θK y), ch.cont.mono fun _ => θK, anti c hc.1 ?_, ?_⟩
  · simpa [← (onK xK).1, ← (onK rK).1, yl, cl] using onL h
  · rw [pow_two]
    refine sq_mem nK (inθ x xΩ xK).1 ?_ e2
    rw [show (Qb.conj * y)⁻¹ * (r * x) = y⁻¹ * (Qb.conj⁻¹ * r) * y⁻¹⁻¹ * (y⁻¹ * x) by group]
    exact mul_mem (nK _ (inv_mem yF) _ rK) xK
  · rw [MonoidHom.mul_apply, onL (R.Construct.mem_sup.1 (R.Construct.mem_sup.1 (mem_Gal.2 hc.2.1)).1).1, one_mul]; exact ηc
  · rw [pow_two, ch.mul _ (inθ x xΩ xK) _ (inθ x xΩ xK)]; exact mt add_self_eq_zero.1 x0

end ArtinSoluble.Main.BoundaryDataConstruction
