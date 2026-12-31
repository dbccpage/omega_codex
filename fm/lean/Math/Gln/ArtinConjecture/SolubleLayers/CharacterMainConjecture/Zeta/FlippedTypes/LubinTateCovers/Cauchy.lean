import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Power
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ShnirelmanIntegralSample
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Subcover
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueSum
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {Ω : Type} [NormedField Ω] [NormedAlgebra (PadicAlgCl p) Ω] {B : P.Boundary p Ω}
  {d : Type} [Fintype d] [DecidableEq d]
open P.Phase hiding Rad ppow
open P.LubinTateResidues
variable [IsUltrametricDist Ω] [CompleteSpace Ω] {U : Unr p f K₀} {L : P.Cover B f κ} {C : Rec.Cover p K₀ Unit} {n : ℕ} (D : Bridge U C L n) (h : ℕ)

def idx : Rec.Pole p d ≃ P.Phase.Idx p d where
  toFun a := ⟨toEx a, a.pos⟩
  invFun a := ⟨fun i => ⟨a.1 i, by
    obtain ⟨n, m, e⟩ := (a.1 i).2
    have : (0 : ℚ) ≤ m := e ▸ mul_nonneg (a.2 i).le (by positivity)
    lift m to ℕ using mod_cast this
    exact ⟨n, m, e⟩⟩, a.2⟩

def ex (a : PInvertedNaturals p) : IntAwayPrime p := ⟨a, let ⟨n, m, h⟩ := a.2; ⟨n, m, h⟩⟩

theorem norm_teichmuller_lt_iff {s t : B.T} : ‖B.tm n s‖ < ‖B.tm n t‖ ↔ ‖s‖ < ‖t‖ := by
  change ‖(B.teich n).tm s‖ < ‖(B.teich n).tm t‖ ↔ _
  rw [Teich.normTeichmuller₂, Teich.normTeichmuller₂, Real.rpow_lt_rpow_iff (norm_nonneg _) (norm_nonneg _) (B.teich n).e_pos]

variable (L n) in
theorem rad_mem : 0 < ‖B.tm n (L.rad h)‖ ∧ ‖B.tm n (L.rad h)‖ < 1 := have r := ann_rad (L := L) h
  ⟨by simpa using r.pos, by simpa using (norm_teichmuller_lt_iff (n := n)).2 (r.lt.trans_eq norm_one.symm)⟩

namespace Bridge

variable (d) in
def Tor : Set (d → C.X) := {y | D.x ∘ y ∈ L.torus (rd L d h)}

variable (d) in
theorem isSampleSet_torus : LT.IsSampleSet (rd L d h) ((D.x ∘ ·) '' D.Tor d h) := by
  refine ⟨rad_rd, Set.image_preimage_subset .., fun {m ω} k => ?_⟩
  choose y e using fun i => D.pts (f * h - 1) (ω i) (by
    have k := Fintype.mem_piFinset.1 k i
    have : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at k
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, this, (Polynomial.mem_nthRootsFinset this _).1 k⟩)
  have o := LT.pt_mem (L := L.toLT) (rad_rd (L := L) (h := h)) k
  have : D.x ∘ y = fun i => L.pt (rd L d h i * ω i) := funext fun i => L.c_inj ((e i).trans (o.1 i).symm)
  exact ⟨y, Set.mem_of_eq_of_mem (s := L.torus (rd L d h)) this o.2, this⟩

def up (F : (d → C.X) → ℂ_[p]) (x : d → L.X) : Ω := D.c (F (invFun D.x ∘ x))

@[simp] theorem up_x (F) (y : d → C.X) : D.up F (D.x ∘ y) = D.c (F y) := by rw [up, ← comp_assoc, invFun_comp D.inj]; rfl

def A (S : Set d) : Subring ((d → C.X) → ℂ_[p]) where
  carrier := {F | L.IsLaurentAnalyticOn (B.teich n) S ((D.x ∘ ·) '' D.Tor d h) (D.up F)}
  zero_mem' := (LT.IsLaurentAnalyticOn.const 0).congr fun _ _ => D.c.map_zero
  one_mem' := (LT.IsLaurentAnalyticOn.const 1).congr fun _ _ => D.c.map_one
  add_mem' a b := (LT.IsLaurentAnalyticOn.add a b).congr fun _ _ => D.c.map_add ..
  mul_mem' a b := (LT.IsLaurentAnalyticOn.mul (D.isSampleSet_torus d h).dom a b).congr fun _ _ => D.c.map_mul ..
  neg_mem' a := ((LT.IsLaurentAnalyticOn.const 0).sub (D.isSampleSet_torus d h).dom a).congr fun _ _ => by simp [up]

def PP (F : (d → C.X) → ℂ_[p]) : P.Phase.Idx p d → Ω := L.pp (B.teich n).tm (rd L d h) (D.up F)

def IsPrincipalPart (α : M p d) (F : (d → C.X) → ℂ_[p]) : Prop := F ∈ D.A h .univ ∧ ∀ b, D.c (α b) = D.PP h F (idx b)

theorem coordinate_eq_teichmuller_pow (y a) : D.c (C.D.T y () a) = B.tm n (pw (L.c (D.x y)) (ex a)) := by
  obtain ⟨l, m, e⟩ := a.2
  have e : (a : ℚ) = m * (p : ℚ) ^ (-l : ℤ) := by simp [← e, pQ (p := p)]
  rw [fracPow_eq_frobenius_zpow (α := ex a) (m := m) _ e, zpow_natCast, map_pow, ← D.T_eq, ← map_pow, ← AddChar.map_nsmul_eq_pow,
    show a = m • ppow p (-l) from Subtype.ext (e.trans (nsmul_eq_mul ..).symm)]

theorem norm_tt (y) : ‖CauchyFormula.tt C.D y‖ = ‖B.tm n (L.c (D.x y))‖ := by
  rw [← D.norm_c, CauchyFormula.tt, coordinate_eq_teichmuller_pow, show ex (1 : PInvertedNaturals p) = 1 from rfl, fracPow_one]

theorem mon_eq (x : d → C.X) (a) : D.c ((C.D.power d).mon a x) = (B.teich n).tm (L.mono (D.x ∘ x) (ex ∘ a)) := by
  rw [Disc.mon, LT.mono, mon, map_prod, map_prod]; exact Finset.prod_congr rfl fun _ _ => D.coordinate_eq_teichmuller_pow ..

theorem norm_o (a) : ‖D.o a‖ = ‖B.type L.τ₀ 0 a‖ := by rw [← D.e_o, D.norm_c, LF.norm_emb]

variable {D h} {α : M p d} {F G g : (d → C.X) → ℂ_[p]} {S : Set d}

theorem tt_tor {x} (hx : x ∈ D.Tor d h) (i) : ‖CauchyFormula.tt C.D (x i)‖ = ‖B.tm n (L.rad h)‖ :=
  have e := (L.norm_c _).trans (hx i)
  (D.norm_tt _).trans (((B.teich n).le e.le).antisymm ((B.teich n).le e.ge))

theorem rad_le {x} (hx : x ∈ D.Tor d h) : (C.D.power d).rad x ≤ ‖B.tm n (L.rad h)‖ :=
  Disc.ReciprocityFractions.rad_le.2 ⟨norm_nonneg _, fun i => (tt_tor hx i).le⟩

theorem A_of {G} (H : L.IsLaurentAnalyticOn (B.teich n) S (L.torus (rd L d h)) G) (e : ∀ y, D.c (F y) = G (D.x ∘ y)) : F ∈ D.A h S :=
  (H.mono subset_rfl (D.isSampleSet_torus d h).sub).congr (by simp [e])

theorem A_close (K : ℝ) (H : ∀ δ > 0, ∃ G ∈ D.A h S, ∀ x ∈ D.Tor d h, ‖F x - G x‖ ≤ K * δ) : F ∈ D.A h S :=
  LT.IsLaurentAnalyticOn.close K fun δ k => let ⟨G, a, c⟩ := H δ k; ⟨_, a, by simpa only [Set.forall_mem_image, up_x, ← map_sub, D.norm_c]⟩

theorem A_bdd (H : F ∈ D.A h S) : ∃ K, ∀ x ∈ D.Tor d h, ‖F x‖ ≤ K := by simpa [D.norm_c] using LT.IsLaurentAnalyticOn.bdd (D.isSampleSet_torus d h).dom H

theorem principalPart_eq_shnirelman {G} (e : ∀ y ∈ D.Tor d h, D.c (F y) = G (D.x ∘ y)) (b) : D.PP h F b = L.pp (B.teich n).tm (rd L d h) G b :=
  congrFun ((D.isSampleSet_torus d h).principalPart_congr (by simpa)) b

theorem IsPrincipalPart.congr (H : D.IsPrincipalPart h α F) (e : ∀ x ∈ D.Tor d h, G x = F x) : D.IsPrincipalPart h α G :=
  ⟨A_close 0 fun _ _ => ⟨F, H.1, fun x o => by simp [e x o]⟩, fun b => (H.2 b).trans (principalPart_eq_shnirelman (fun x o => by simp [e x o]) _)⟩

theorem IsPrincipalPart.lim (J K : ℝ) (H : ∀ δ > 0, ∃ β G, D.IsPrincipalPart h β G ∧ ‖α - β‖ ≤ J * δ ∧ ∀ x ∈ D.Tor d h, ‖F x - G x‖ ≤ K * δ) : D.IsPrincipalPart h α F := by
  have an : F ∈ D.A h .univ := A_close K fun δ k => let ⟨_, G, a, _, c⟩ := H δ k; ⟨G, a.1, c⟩
  refine ⟨an, fun b => eq_of_norm_sub_le_zero (ge_of_tendsto (x := 𝓝[>] 0) (f := fun δ : ℝ =>
    J * δ + ‖(B.teich n).tm (mon (rd L d h) (idx b).1)‖ * (K * δ)) (tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun δ k => ?_))⟩
  obtain ⟨β, G, a, u, c⟩ := H δ k
  refine (norm_sub_le_norm_sub_add_norm_sub _ (D.c (β b)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub, D.norm_c]; exact M.norm_le_iff.1 u b
  have s := D.isSampleSet_torus d h
  rw [a.2, norm_sub_rev, PP, PP, ← s.principalPart_sub an a.1]
  exact s.norm_principalPart_le₂ (LT.IsLaurentAnalyticOn.sub s.dom an a.1) (by simpa only [Set.forall_mem_image, up_x, ← map_sub, D.norm_c]) _

theorem p_ne (D : Bridge U C L n) : (p : Ω) ≠ 0 := by rw [← map_natCast D.c, map_ne_zero]; exact Disc.ReciprocityFractions.p_ne

theorem inv_pow_mem_analytic {i} (hi : i ∈ S) (k : ℕ) : (fun x => (C.q (U.e n) (x i) ^ k)⁻¹) ∈ D.A h S :=
  have dm : L.Dom (L.torus (rd L d h)) := rad_rd.dom
  A_of (((analytic_inv_of_close_mul_Y dm hi (((ann_rad (L := L) h).close n).comp (V := L.torus (rd L d h)) (· i) fun x o => o i) (analytic_logarithm_coord dm n i)).mul dm
    (.const ((p : Ω) ^ (n / f)))).pow dm k) fun y => by simp [Lo_apply, D.q_eq, D.p_ne]

theorem mem_A_of_mem_hol (hg : g ∈ (C.D.power d).hol) : g ∈ D.A h S := A_close 1 fun δ k => by
  obtain ⟨u, hu, e⟩ := Disc.mem_holIn.1 hg _ (rad_mem L n h).2 δ k
  exact ⟨u, Ser.poly_ind (P := (· ∈ D.A h S)) (fun r _ a => A_of (.term (D.c r) (ex ∘ a) fun i _ => PInvertedNaturals.nonneg (a i)) (by simp [mon_eq]))
    (fun _ _ => add_mem) hu, fun x hx => by simpa using e _ (D.rad_le hx)⟩

theorem is_mul (H : D.IsPrincipalPart h α F) (fin : (C.D.power d).IsFin α) (hg : g ∈ (C.D.power d).hol) :
    D.IsPrincipalPart h ((C.D.power d).mul g α) fun x => F x * g x := by
  obtain ⟨ρ, ρ1, A, hA⟩ := fin.norm_mul_le
  obtain ⟨K, hC⟩ := A_bdd H.1
  refine .lim A K fun δ k => ?_
  obtain ⟨u, hu, e⟩ := Disc.mem_holIn.1 hg _ (max_lt ρ1 (rad_mem L n h).2) δ k
  have hu' : u ∈ (C.D.power d).hol := Disc.poly_le hu
  refine ⟨_, _, (Ser.poly_ind (P := fun u => u ∈ (C.D.power d).hol ∧ D.IsPrincipalPart h ((C.D.power d).mul u α) fun x => F x * u x)
    (fun r _ a => ?_) (fun u w a b => ?_) hu).2, ?_, fun x hx => ?_⟩
  · have m := Disc.ReciprocityFractions.smul_mem_hol r (Disc.mon_mem (D := C.D.power d) a)
    refine ⟨m, (D.A h _).mul_mem H.1 (mem_A_of_mem_hol m), fun b => ?_⟩
    have := (D.isSampleSet_torus d h).principalPart_sum {()} (fun _ => D.c r) (fun _ _ => H.1) (idx (b.add a))
    simp only [Finset.sum_singleton] at this
    rw [(Div.dec fin).smul_mul _ (Disc.mon_mem a), ZeroAtInftyContinuousMap.smul_apply, Div.mul_mon, smul_eq_mul, map_mul, H.2, PP, ← this]
    refine (D.isSampleSet_torus d h).shnirelmanIntegral_congr (Set.forall_mem_image.2 fun x hx => ?_)
    simp only [up_x, Pi.smul_apply, mon_eq, LT.mono, show (idx (b.add a)).1 = (idx b).1 + ex ∘ a from rfl, mon_add (rad_rd.dom.ne hx), map_mul, smul_eq_mul]
    ring
  · simp only [Pi.add_apply, mul_add, fin.add_mul a.1 b.1]
    refine ⟨add_mem a.1 b.1, (D.A h _).add_mem a.2.1 b.2.1, fun c => ?_⟩
    rw [ZeroAtInftyContinuousMap.add_apply, map_add, a.2.2, b.2.2]
    exact ((principalPart_eq_shnirelman (by simp) _).trans ((D.isSampleSet_torus d h).principalPart_add a.2.1 b.2.1 _)).symm
  · rw [← sub_add_cancel g u, fin.add_mul (sub_mem hg hu') hu', add_sub_cancel_right]
    exact hA _ (sub_mem hg hu') δ fun x o => e x (le_max_of_le_left o)
  · rw [← mul_sub]; exact norm_mul_le_of_le (hC x hx) (e _ (le_max_of_le_right (D.rad_le hx)))

theorem is_single (a : Rec.Pole p d) : D.IsPrincipalPart h (.single a) fun x => ((C.D.power d).mon a.e x)⁻¹ := by
  let G x := 1 * (B.teich n).tm (L.mono x (-(idx a).1))
  have e x : D.c ((C.D.power d).mon a.e x)⁻¹ = G (D.x ∘ x) := by simp only [G, mon_eq, one_mul, LT.mono, mon_neg, map_inv₀]; rfl
  refine ⟨A_of (G := G) (.term 1 _ (by simp)) e, fun b => ?_⟩
  rw [principalPart_eq_shnirelman (G := G) fun x _ => e x, LT.principalPart_monomial rad_rd, M.single_apply, neg_neg (idx a).1]
  by_cases o : b = a
  · rw [if_pos o, o, if_pos rfl, map_one]
  · rw [if_neg o, if_neg fun e => o (idx.injective (Subtype.ext e)), map_zero]

theorem is_inv {F : d → C.X → ℂ_[p]} {v : K₀ → C.X} {S} (c : ∀ i, Cut C.D (F i) v S ‖B.tm n (L.rad h)‖) :
    (∀ i, ∀ x ∈ D.Tor d h, (c i).Q (x i) ≠ 0) ∧
    D.IsPrincipalPart h ((C.D.power d).inv fun i x => (c i).Q (x i)) fun x => ∏ i, ((c i).Q (x i))⁻¹ := by
  have r := rad_mem L n h
  have le i x (hx : x ∈ D.Tor d h) : ‖(c i).Q (x i) / CauchyFormula.tt C.D (x i) ^ ((c i).n + 1) - 1‖ ≤ ‖(p : ℂ_[p])‖ := by
    have e : ‖CauchyFormula.tt C.D (x i)‖ = ‖B.tm n (L.rad h)‖ := tt_tor hx i
    rw [div_sub_one (pow_ne_zero _ (norm_pos_iff.1 (e ▸ r.1))), norm_div, norm_pow, e, div_le_iff₀ (pow_pos r.1 _), norm_sub_rev]
    exact (c i).near _
  have cl i : Close (D.Tor d h) _ _ := ⟨_, Disc.ReciprocityFractions.p_lt, le i⟩
  obtain ⟨K, hC⟩ : ∃ K, ∀ x ∈ D.Tor d h, ‖∏ i, ((c i).Q (x i))⁻¹‖ ≤ K := ⟨∏ i, (‖B.tm n (L.rad h)‖ ^ ((c i).n + 1))⁻¹, fun x hx => by
    simp only [norm_prod, norm_inv, (cl _).norm hx, norm_pow, tt_tor hx]; rfl⟩
  refine ⟨fun i x hx => ((cl i).ne hx).1, .lim 1 K fun δ o => ?_⟩
  have p1 := Disc.ReciprocityFractions.p_lt (p := p)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one o p1
  replace hk := (pow_le_pow_of_le_one (norm_nonneg _) p1.le k.le_succ).trans hk.le
  obtain ⟨A, e, N⟩ := cut_near c r.1.le r.2.le k
  refine ⟨_, _, is_mul (D.is_single (pol (fun i => (c i).n) k)) ⟨_, Disc.isSys_pows _, Symb.mul_pows _⟩ (Disc.mem_hol (Div.det_mem N.2.1)),
    ((cut_sys c r.1.le r.2.le).norm_inv_sub N).trans (by rwa [one_mul]), fun x hx => ?_⟩
  let η i := (1 - (c i).Q (x i) / CauchyFormula.tt C.D (x i) ^ ((c i).n + 1)) ^ (k + 1)
  have hη i : ‖η i‖ ≤ ‖(p : ℂ_[p])‖ ^ (k + 1) := by simp only [η]; rw [norm_pow, norm_sub_rev]; gcongr; exact le i x hx
  have := (nprod .univ (x := fun i => 1 - η i) o.le fun i _ => ⟨norm_sub_le_of_le_ultrametric₂ norm_one.le ((hη i).trans (pow_le_one₀ (norm_nonneg _) p1.le)),
    by simpa using (hη i).trans hk⟩).2
  refine le_of_eq_of_le ?_ (norm_mul_le_of_le (hC x hx) this)
  rw [norm_sub_rev, mul_sub_one, Matrix.det_diagonal, Finset.prod_apply, Disc.mon, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine congrArg (‖· - _‖) (Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨n1, n2⟩ := (cl i).ne hx
  simp only [η]
  rw [one_sub_div n2, div_pow, one_sub_div (pow_ne_zero _ n2), ← e, ← pow_mul, CauchyFormula.tt_pow, mul_comm (A _ _), mul_div_assoc,
    inv_mul_cancel_left₀ n1, div_eq_inv_mul]; rfl

variable (D h)

theorem inside {a : K₀} (k : ‖a‖ ≤ (p : ℝ)⁻¹ ^ h) : ‖CauchyFormula.tt C.D (a • D.ξ)‖ < ‖B.tm n (L.rad h)‖ := by
  obtain ⟨a, rfl⟩ := D.onto a (k.trans (pow_le_one₀ (by positivity) inv_prime_lt_one₆.le))
  rw [D.norm_tt, D.smul, D.x_ξ, norm_teichmuller_lt_iff, L.norm_c]; exact (ann_rad h).cen (norm_type_le_iff.1 (D.norm_o a ▸ k))

theorem outside : ∃ r, ‖B.tm n (L.rad h)‖ < r ∧ r < 1 ∧ ∀ a : K₀, ‖CauchyFormula.tt C.D (a • D.ξ)‖ ≤ r → ‖a‖ ≤ (p : ℝ)⁻¹ ^ h := by
  have : ‖L.rad h‖ ^ p ^ f < ‖(p : WittVector p κ) ^ h • L.ξ‖ := by
    have := pR0 (p := p)
    rw [ϖ_rad, ϖ_ξ', ϖ_pow, ϖ_lt_iff, Nat.cast_pow, mul_assoc, mul_comm ((p : ℝ) ^ f)]
    exact lt_mul_left (by positivity) (one_lt_prime_pow_div_prime L)
  obtain ⟨r, r0, r1, r2⟩ := ((gt_mem_nhds (ann_rad (L := L) h).lt).and (((continuous_pow (p ^ f)).tendsto _).eventually_lt_const this)).exists_gt
  have nt : ∀ t, ‖B.tm n t‖ = _ := (B.teich n).normTeichmuller₂
  have e0 := (B.teich n).e_pos
  have r3 := (norm_nonneg _).trans r0.le
  refine ⟨r ^ (B.teich n).e, by rw [nt]; gcongr, Real.rpow_lt_one r3 r1 e0, fun a k => not_lt.1 fun o => r2.not_ge ?_⟩
  have a0 := (ppos h).trans o
  have lt : ‖(p : K₀) ^ h / a‖ < 1 := by rwa [norm_div, norm_pow, LF.norm_p p, div_lt_one a0]
  obtain ⟨b, hb⟩ := D.onto _ lt.le
  rw [D.norm_tt, nt, Real.rpow_le_rpow_iff (norm_nonneg _) r3 e0, L.norm_c] at k
  rw [show (p : WittVector p κ) ^ h • L.ξ = b • D.x (a • D.ξ) from (by
    rw [← D.x_ξ, ← D.smul, ← D.smul, hb, smul_smul, div_mul_cancel₀ _ (norm_pos_iff.1 a0), map_pow, map_natCast])]
  refine (L.norm_dvd (k := 1) ?_ _).trans (by rw [mul_one]; gcongr)
  rw [pow_one, p_dvd_iff]; by_contra ne
  obtain ⟨c, e⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero b ne).exists_right_inv
  have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt ((D.norm_o c).trans_le (norm_type_le ..))
  rw [← hb, ← norm_mul, ← map_mul, e] at this; simp at this

theorem cauchy (k : d → ℕ) (hg : g ∈ (C.D.power d).hol) :
    D.IsPrincipalPart h (PowerCoverFraction C (U.e n) D.ξ k ((Metric.closedBall 0 ((p : ℝ)⁻¹ ^ h)).indicator 1) g) 
      fun x => (∏ i, (C.q (U.e n) (x i) ^ (k i + 1))⁻¹) * g x := by
  have := LF.ultra p K₀; have := LF.proper p K₀
  have r := rad_mem L n h
  have ok := fractionHypotheses_power D.base k (indicator_closedBall_mem_schwartz 0 (ppos (p := p) h)) (one_mem _)
  suffices H : D.IsPrincipalPart h (PowerCoverFraction C (U.e n) D.ξ k ((Metric.closedBall 0 ((p : ℝ)⁻¹ ^ h)).indicator 1) 1) fun x => ∏ i, (C.q (U.e n) (x i) ^ (k i + 1))⁻¹ by
    have := is_mul H ok.isFin hg
    rw [PowerCoverFraction, ok.mul_frac hg, mul_one] at this
    exact this
  obtain ⟨R, R0, R1, out⟩ := D.outside h
  have z i : C.D.IsZeros (fun _ => C.q (U.e n) ^ (k i + 1)) fun a : K₀ => a • D.ξ := D.base.zeros.pow fun _ => Nat.succ_ne_zero _
  obtain ⟨y, ey⟩ := D.pts (f * h - 1) 1 .one
  replace ey : ‖CauchyFormula.tt C.D y‖ = ‖B.tm n (L.rad h)‖ := by rw [D.norm_tt, ey, mul_one]; rfl
  have c i := nonempty_cut (z i) (IsUltrametricDist.isClopen_closedBall 0 (ppos (p := p) h).ne') (isCompact_closedBall ..) (z := CauchyFormula.tt C.D y)
  simp only [← norm_pos_iff, ey, mem_closedBall_zero_iff] at c
  replace c i := (c i r.1 r.2.le (fun _ => D.inside h) fun a o => out a (o.trans R0).le).some
  have fr := cut_frac c r.1.le r.2.le fun i => (z i).mem ()
  rw [show (fun z : d → K₀ => ∏ i, (Metric.closedBall 0 ((p : ℝ)⁻¹ ^ h)).indicator (1 : K₀ → ℂ_[p]) (z i)) =
    (Metric.closedBall 0 ((p : ℝ)⁻¹ ^ h)).indicator 1 by ext; simp [Set.indicator, Finset.prod_boole, pi_norm_le_iff_of_nonneg]] at fr
  rw [PowerCoverFraction, ok.frac_eq fr]
  obtain ⟨ne, I⟩ := D.is_inv c
  let η i (x : d → C.X) := (C.q (U.e n) (x i) ^ (k i + 1))⁻¹ * -((c i).c * (c i).Q) (x i)
  have l0 i {x} (hx : x ∈ D.Tor d h) : C.q (U.e n) (x i) ≠ 0 := fun e =>
    (((ann_rad h).close n).ne (hx i)).1 (by simp [Lo_apply, D.q_eq, e])
  have hη S i : η i ∈ D.A h S := by
    obtain ⟨K, hC⟩ := A_bdd (D.inv_pow_mem_analytic (h := h) (Set.mem_univ i) (k i + 1))
    have m := mul_mem (c i).hc (Disc.mem_hol (c i).hQ)
    obtain ⟨A, hA⟩ := A_bdd (D.mem_A_of_mem_hol (h := h) (S := ∅) (hol_eval m i))
    refine A_close (K * A) fun δ o => ?_
    obtain ⟨N, u, hu, -, e⟩ := Disc.ReciprocityFractions.pow_near (z i) (z i).mem m R0 R1 o fun a l _ => by
      have := (c i).val a
      rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 (out a ((Disc.ReciprocityFractions.le_rad _ ()).trans l))), Pi.one_apply, sub_eq_self] at this
      simp [this]
    rw [sup_idem] at hu
    obtain ⟨w, hw, E⟩ := CauchyFormula.mem_ideal (sub_mem (CauchyFormula.idem_pow m (Disc.ReciprocityFractions.ofEq (Disc.ReciprocityFractions.lmul (neg_mem (mul_mem (c i).hc (c i).ha))
      (Disc.ReciprocityFractions.gen (F := fun _ => C.q (U.e n) ^ (k i + 1)) ())) (by
        ext x; simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]; linear_combination -(c i).c x * (c i).eq x)) N) (Disc.ReciprocityFractions.lmul m hu))
    refine ⟨_, mem_A_of_mem_hol (hol_eval hw i), fun x hx => le_of_eq_of_le ((norm_sub_rev ..).trans (congrArg _ ?_))
      (norm_mul_le_of_le (norm_mul_le_of_le (hC x hx) (hA x hx)) (e _ ((rad_eval _ i).trans (D.rad_le hx))))⟩
    have E := congrFun E (x i)
    simp only [η, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply] at E ⊢
    rw [← div_eq_of_eq_mul (pow_ne_zero _ (l0 i hx)) E]; ring
  have an {S : Set d} (t : Finset d) (o : ∀ i ∈ tᶜ, i ∈ S) :=
    mul_mem (prod_mem fun i (_ : i ∈ t) => hη S i) (prod_mem fun i m => inv_pow_mem_analytic (o i m) (k i + 1))
  have J := (is_mul I (cut_sys c r.1.le r.2.le).isFin (prod_mem fun i (_ : i ∈ Finset.univ) => hol_eval (c i).ha i)).congr
    (G := fun x => ∑ t : Finset d, 1 * ((∏ i ∈ t, η i x) * ∏ i ∈ tᶜ, (C.q (U.e n) (x i) ^ (k i + 1))⁻¹)) fun x hx => by
      simp only [one_mul, ← Fintype.prod_add, Finset.prod_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have E := (c i).eq (x i)
      simp only [η, Pi.mul_apply, Pi.pow_apply] at E ⊢
      rw [← div_eq_of_eq_mul (pow_ne_zero _ (l0 i hx)) E, eq_inv_mul_iff_mul_eq₀ (ne i x hx)]; ring
  refine ⟨by rw [← Finset.prod_fn]; exact prod_mem fun i _ => inv_pow_mem_analytic (Set.mem_univ i) _, fun b => ?_⟩
  have := (D.isSampleSet_torus d h).principalPart_sum .univ (fun _ => 1) (fun t _ => an t fun i _ => Set.mem_univ i) (idx b)
  refine ((J.2 b).trans ((principalPart_eq_shnirelman (by simp) _).trans this)).trans ((Fintype.sum_eq_single ∅ fun t o => ?_).trans
    ((one_mul _).trans (principalPart_eq_shnirelman (by simp) _).symm))
  obtain ⟨i, hi⟩ := Finset.nonempty_of_ne_empty o
  exact mul_eq_zero_of_right _ ((D.isSampleSet_torus d h).principalPart_eq_zero_of_notMem (an (S := {i | i ∈ tᶜ}) t fun _ => id) (i := i) (by simpa) _)

end Bridge

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
