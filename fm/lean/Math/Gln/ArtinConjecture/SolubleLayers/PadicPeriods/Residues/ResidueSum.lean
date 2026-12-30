import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueTheorem
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueIndependence
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.TransformationLaw
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Lipschitz
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {h : ℕ} {Ψ : (d × Fin (f - 1) → C) → C}

theorem dvd_iff_truncate {x y : 𝕠} : (p : 𝕠) ^ h ∣ x - y ↔ WittVector.truncate h x = WittVector.truncate h y := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, ← WittVector.mem_ker_truncate, RingHom.sub_mem_ker_iff]

def rep (b : d → TruncatedWittVector p h κ) : d → 𝕠 := fun i => (b i).out

@[simp] theorem truncate_rep (b : d → TruncatedWittVector p h κ) (i) : WittVector.truncate h (rep b i) = b i := (b i).truncateFun_out

variable (L n) in
def Tot (h : ℕ) (F : (d → L.X) → C) (α : Idx p d) : C := ∑ b : d → TruncatedWittVector p h κ, Res L n h (rep b) F α

theorem res_rep (hF : ∀ b, IsAnalyticAtCoset L n h b F) (b : d → 𝕠) : Res L n h (rep fun i => WittVector.truncate h (b i)) F = Res L n h b F := by
  rw [← sub_add_cancel (rep _) b]; exact res_period (fun i => dvd_iff_truncate.2 (by simp)) (hF _)

theorem tot_eq (hF : ∀ b, IsAnalyticAtCoset L n h b F) {ι : Type} [Fintype ι] (e : ι → d → 𝕠) (s : ∀ x : d → 𝕠, ∃ j, ∀ i, (p : 𝕠) ^ h ∣ e j i - x i)
    (c : Fintype.card ι = Fintype.card (d → TruncatedWittVector p h κ)) (α) : Tot L n h F α = ∑ j, Res L n h (e j) F α :=
  (Fintype.sum_bijective (fun j i => WittVector.truncate h (e j i)) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun b => (s (rep b)).imp fun j k => funext fun i => by simpa using dvd_iff_truncate.1 (k i), c⟩) _ _
    fun j => by rw [res_rep hF]).symm

theorem tot_succ (H : Holo L n ‖L.rad h‖ G) (k α) : Tot L n (h + 1) (frac L n G k) α = Tot L n h (frac L n G k) α := by
  rw [tot_eq (H.anAt_frac_of_holo h.le_succ k) (fun j : (d → TruncatedWittVector p h κ) × (d → κ) => dig p h ∘ j.2 + rep j.1), Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun b _ => (res_refine H k (rep b) α).symm
  · intro x
    choose y hy using fun i => (dvd_iff_truncate (h := h) (x := rep (fun i => WittVector.truncate h (x i)) i) (y := x i)).2 (by simp)
    refine ⟨(fun i => WittVector.truncate h (x i), fun i => -WittVector.constantCoeff (y i)), fun i => ?_⟩
    simp only [Pi.add_apply, Function.comp, dig, add_sub_assoc, hy]
    rw [mul_comm, ← mul_add, pow_succ]
    exact mul_dvd_mul_left _ ((p_dvd_iff _).2 (by rw [map_add]; simp))
  · simp [TruncatedWittVector.card, pow_succ, mul_pow]

theorem log_apply (x : d → L.X) (s) : L.log n x s = Lo L n (n + 1 + s.2) (x s.1) / Lo L n (n + 1 + s.2) L.ξ := rfl

theorem log_add (x : d → L.X) (b) : L.log n (x + L.cen b) = movingEmbeddings L n b + L.log n x := by
  rw [add_comm x]; ext s; simp [log_apply, Phase.LT.cen, add_div, Lo_ξ_ne, zz_apply_eq_type]

theorem log_aff (g c) (x : d → L.X) : L.log n (L.aff g c x) = blockEmbeddingMatrix L n g *ᵥ L.log n x + movingEmbeddings L n c := by
  ext s; simp [log_apply, Phase.LT.aff, add_div, Lo_ξ_ne, zz_apply_eq_type, blockEmbeddingMatrix_mulVec, Finset.sum_div, mul_div_assoc]

variable (L n d) in
theorem log_le : ∃ M, ∀ h (x : d → L.X), (∀ i, ‖x i‖ ≤ ‖L.rad h‖) → ‖L.log n x‖ ≤ M * (p : ℝ)⁻¹ ^ h := by
  choose M hM using fun j => Lo_small L n j (norm_nonneg (L.rad 0)) (ann_rad 0).lt
  obtain ⟨K, K0, hK⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun s : Fin (f - 1) =>
    eventually_ge_atTop (M (n + 1 + s) / ‖Lo L n (n + 1 + s) L.ξ‖))).exists
  refine ⟨K, fun h x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s =>
    le_trans ?_ (mul_le_mul_of_nonneg_right (hK s.2) (ppos h).le)⟩
  rw [log_apply, norm_div, div_mul_eq_mul_div]; gcongr
  exact hM _ h _ ((hx _).trans_eq (rad_eq h))

variable (L n d) in
theorem log_small {r : ℝ} (r0 : 0 < r) : ∀ᶠ h in atTop, ∀ x : d → L.X, (∀ i, ‖x i‖ ≤ ‖L.rad h‖) → ‖L.log n x‖ ≤ r := by
  obtain ⟨M, hM⟩ := log_le L n d
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_prime_lt_one₆ (p := p))).const_mul M).eventually_le_const
    (show M * 0 < r by simpa)] with h k x hx using (hM h x hx).trans k

theorem Ana.holo (H : Ana L n Ψ) : ∀ᶠ h in atTop, Holo L n ‖L.rad h‖ fun x => Ψ (L.log n x) := by
  obtain ⟨e, H⟩ := Eventually.exists H
  filter_upwards [log_small L n d (ppos (p := p) e)] with h k b U hU le
  obtain ⟨a, ha, E⟩ := H b
  refine (IsLaurentAnalyticOn.tsum (F := fun m x => a.coeff m * mo (L.log n x) m) (fun m => (IsLaurentAnalyticOn.const _).mul hU (IsLaurentAnalyticOn.prod hU _ fun s _ => IsLaurentAnalyticOn.pow hU ?_ _)) ha
    fun x hx m => norm_term (k x (le x hx)) _ m).congr fun x hx => ?_
  · simp only [log_apply, div_eq_mul_inv]; exact (analytic_logarithm_coord hU _ _).mul hU (.const _)
  · simp only [log_add, ← sumAt_eq]; exact E _ (k x (le x hx))

theorem Ana.testVectorSum_eq_residueSum (H : Ana L n Ψ) {A} (hA : L.IsTaylor n (fun b => Ψ (movingEmbeddings L n b)) A) :
    ∀ᶠ h in atTop, ∀ k α, L.testVectorSum n A k α h = Tot L n h (frac L n (fun x => Ψ (L.log n x)) k) α := by
  obtain ⟨r, r0, E⟩ := H.taylor hA
  filter_upwards [log_small L n d r0] with h le k α
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Res, principalPart_congr₂ rad_rd (G := fun v => sumAt (A (rep b)) (L.log n v) / ∏ i, Lo L n n (v i) ^ (k i + 1))
    fun x hx => by rw [frac_add, log_add, E _ _ (le x fun i => (hx i).le)]]
  rfl

theorem Ana.tv (H : Ana L n Ψ) : ∀ᶠ h in atTop, ∀ k, L.tv n (fun b => Ψ (movingEmbeddings L n b)) k = Tot L n h (frac L n (fun x => Ψ (L.log n x)) k) := by
  filter_upwards [eventually_forall_ge_atTop.2 H.holo] with h ho k
  refine funext fun α => (tendsto_nhds_of_eventually_eq ?_).limUnder_eq
  filter_upwards [H.testVectorSum_eq_residueSum (Classical.epsilon_spec H.isAnalytic), eventually_ge_atTop h] with e E le
  rw [E]; clear E
  induction e, le using Nat.le_induction with
  | base => rfl
  | succ e le ih => rw [tot_succ (ho e le), ih]

theorem Ana.testVector_extension_sum {ι : Type} (s : Finset ι) (c : ι → C) {Ψ : ι → (d × Fin (f - 1) → C) → C} (H : ∀ i ∈ s, Ana L n (Ψ i)) (k α) :
    L.tv n (fun b => ∑ i ∈ s, c i * Ψ i (movingEmbeddings L n b)) k α = ∑ i ∈ s, c i * L.tv n (fun b => Ψ i (movingEmbeddings L n b)) k α := by
  obtain ⟨h, e, E⟩ := ((Ana.sum s c H).tv.and (s.eventually_all.2 fun i hi => (H i hi).tv.and (H i hi).holo)).exists
  rw [e, Finset.sum_congr rfl fun i hi => by rw [(E i hi).1, Tot, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← res_sum s c fun i hi => (E i hi).2.anAt_frac_of_holo le_rfl k _]
  congr 1; ext x; simp [frac, Finset.sum_div, mul_div_assoc]

theorem Ana.lip (H : Ana L n Ψ) (k) : ∀ᶠ h in atTop, ∀ b,
    L.Lip (B.teich n) (L.torus (rd L d h)) fun x => frac L n (fun x => Ψ (L.log n x)) k (x + L.cen b) := by
  obtain ⟨e, S⟩ := Eventually.exists H
  filter_upwards [log_small L n d (ppos (p := p) e), H.holo] with h le ho b
  have U : L.Dom (L.torus (rd L d h)) := rad_rd.dom
  let Q : Submonoid ((d → L.X) → C) :=
    { carrier := {F | L.Lip (B.teich n) (L.torus (rd L d h)) F ∧ L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus (rd L d h)) F}
      one_mem' := ⟨.const 1, .const 1⟩
      mul_mem' := fun a b => ⟨a.1.mul b.1 (a.2.bdd U) (b.2.bdd U), a.2.mul U b.2⟩ }
  suffices (fun x => Ψ (L.log n (x + L.cen b))) * ∏ i, (fun x : d → L.X => (Lo L n n (x i))⁻¹) ^ (k i + 1) ∈ Q by
    convert this.1 using 1; ext x; simp [frac_add, div_eq_mul_inv]
  refine Q.mul_mem ⟨?_, (ho b _ U fun x hx i => (hx i).le).univ⟩ (Q.prod_mem fun i _ => Q.pow_mem ?_ _)
  · obtain ⟨a, ha, E⟩ := S b
    obtain ⟨K, K0, hK⟩ := conv_lip ha (ppos e)
    obtain ⟨M, hM⟩ := log_le L n d
    refine ⟨K * M, _, (ann_rad (L := L) 0).pos, fun j x hx y hy xy => ?_⟩
    have lx := le x fun i => (hx i).le
    have ly := le y fun i => (hy i).le
    simp only [log_add, E _ lx, E _ ly, mul_assoc]
    refine (hK _ _ lx ly).trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hM j (x - y) fun i => (xy i).trans (rad_eq j).ge)) K0)
    congr 1; ext s; simp [log_apply, sub_div]
  · have cl := ((ann_rad (L := L) h).close n).comp (V := L.torus (rd L d h)) (· i) fun x hx => hx i
    have A := analytic_inv_of_close_mul_Y U (Set.mem_univ i) cl (analytic_logarithm_coord U n i)
    obtain ⟨K, hK⟩ := A.bdd U
    obtain ⟨M, hM⟩ := Lo_small L n n (norm_nonneg (L.rad 0)) (ann_rad 0).lt
    refine ⟨⟨K * K * M, _, (ann_rad (L := L) 0).pos, fun j x hx y hy xy => ?_⟩, A⟩
    rw [norm_sub_rev, inv_sub_inv' (cl.ne hy).1 (cl.ne hx).1, ← map_sub]
    exact (norm_mul_le_of_le (norm_mul_le_of_le (hK y hy) (hM j _ (xy i))) (hK x hx)).trans_eq (by simp only [Boundary.teich]; ring)

theorem Ana.testVector_extension_converges_and_decays (H : Ana L n Ψ) (hs : ∀ b, Ψ (movingEmbeddings L n b) ≠ 0 → ∀ i, (p : 𝕠) ^ h ∣ b i) {σ : B.T} (h1 : ‖(p : 𝕠) ^ h • L.ξ‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) (k) : (B.teich n).Conv (fun _ => σ) (L.tv n (fun b => Ψ (movingEmbeddings L n b)) k) ∧
      (B.teich n).Decay f (fun _ => σ) (L.tv n (fun b => Ψ (movingEmbeddings L n b)) k) := by
  obtain ⟨r, hr, S⟩ := ((eventually_ge_atTop h).and H).exists
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [log_small L n d (ppos (p := p) r), H.holo, H.tv, H.lip k, eventually_gt_atTop h] with e le ho E lip he
  suffices ∀ b, (B.teich n).Conv (fun _ => σ) (Res L n e b (frac L n (fun x => Ψ (L.log n x)) k)) ∧
      (B.teich n).Decay f (fun _ => σ) (Res L n e b (frac L n (fun x => Ψ (L.log n x)) k)) by
    rw [E]; unfold Tot
    simpa using And.intro (Teich.Conv.sum .univ 1 fun b _ => (this (rep (h := e) b)).1)
      (Teich.Decay.sum .univ 1 fun b _ => (this (rep (h := e) b)).2)
  intro b
  by_cases hb : ∀ i, (p : 𝕠) ^ h ∣ b i
  · have A : L.Adm (fun _ => σ) 1 (-b) := .one (fun _ => h2)
      (fun i => ((L.norm_dvd (hb i).neg_right _).trans (L.norm_ppow _ _).ge).trans_lt h1)
      fun _ _ => pow_lt_self_of_lt_one₀ ((norm_nonneg _).trans_lt h1) h2 (Nat.one_lt_pow (by have := L.two_le; omega) hp.1.one_lt)
    have l (_ : d) := ((rad_lt he).trans h1).le
    have c := (principalPart_converges rad_rd (ho.anAt_frac_of_holo le_rfl k b)).mono (rad_rd (L := L)).1 l
    rw [Res, op_indep (admissible_radius_zero _) .one A]
    exact ⟨op_conv A .one c, op_decay A .one (.const ((B.teich n).tm 1)) c ((principalPart_decay_of_lipschitz rad_rd (ho.anAt_frac_of_holo le_rfl k b) (lip b)).mono (rad_rd (L := L)).1 l)⟩
  · obtain ⟨i, hi⟩ := not_forall.1 hb
    rw [funext (res_hol (i := i) ((IsLaurentAnalyticOn.const 0).congr fun x hx => ?_))]
    · exact ⟨by simp [Teich.Conv, tendsto_const_nhds], 0, by simp⟩
    rw [frac_add, log_add, (S b).eq (L := L) (n := n) .zero (fun a ha => ?_) (le x fun i => (hx i).le), zero_div]
    rw [← map_add]
    exact by_contra fun o => hi ((dvd_add_left ((pow_dvd_pow _ hr).trans (ha i))).1 (hs _ o i))

theorem Ana.extension_eq_zero_of_sum_testVector_eq_zero {D} {Ψ : Mon d D → (d × Fin (f - 1) → C) → C} (H : ∀ k, Ana L n (Ψ k))
    (Z : ∀ α, ∑ k, L.tv n (fun b => Ψ k (movingEmbeddings L n b)) k.1 α = 0) (k b) : Ψ k (movingEmbeddings L n b) = 0 := by
  by_contra o
  obtain ⟨r, S⟩ := Eventually.exists (H k)
  obtain ⟨a, ha, Ea⟩ := S b
  obtain ⟨K, K0, hK⟩ := conv_lip ha (ppos r)
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (norm_pos_iff.2 o) K
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [log_small L n d (ppos (p := p) r), log_small L n d δ0, eventually_all.2 fun k => (H k).holo,
    eventually_all.2 fun k => (H k).tv] with h le le' ho E
  have A b : IsAnalyticAtCoset L n h b fun x => ∑ k, 1 * frac L n (fun x => Ψ k (L.log n x)) k.1 x :=
    IsLaurentAnalyticOn.sum _ fun k _ => (IsLaurentAnalyticOn.const 1).mul rad_rd.dom ((ho k).anAt_frac_of_holo le_rfl ..)
  have R := res_eq_zero (b := rep (h := h)) (fun j l k => funext fun i => by simpa using dvd_iff_truncate.1 (k i)) A fun α => by
    rw [Finset.sum_congr rfl fun b _ => res_sum .univ (fun _ => 1) (fun k _ => (ho k).anAt_frac_of_holo le_rfl k.1 (rep b)) α, Finset.sum_comm]
    simpa only [E, Tot, one_mul] using Z α
  refine top_pole (h := h) (fun k => ho k b _ rad_rd.dom fun x hx i => (hx i).le) (k := k) (c := Ψ k (movingEmbeddings L n b))
    (.of_le hδ (norm_pos_iff.2 o) (fun x hx => ?_) fun _ _ => rfl) fun α => ?_
  · have lx := le x fun i => (hx i).le
    have := hK _ 0 lx (by simp)
    simp only [← Ea _ lx, ← Ea 0 (by simp), add_zero, sub_zero, ← log_add] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le' x fun i => (hx i).le) K0)
  · have := congrFun (op_res_self (A b)) α
    rw [← res_rep A, funext (R _)] at this
    simp only [Phase.LT.op, mul_zero, tsum_zero, one_mul, frac_add] at this
    exact this.symm

theorem Ana.testVector_extension_comp_affine (h3 : 2 < p) (H : Ana L n Ψ) (S : Finset d) (g : Matrix d d 𝕠) (c : d → 𝕠) (h1 : ∀ i, IsUnit (g i i))
    (h2 : ∀ i j, j ≠ i → (i ∉ S ∧ j ∈ S) ∨ (p : 𝕠) ∣ g i j) {D : ℕ} (k' : Mon d D) (α : Idx p d) :
    L.tv n (fun x => Ψ (movingEmbeddings L n (g *ᵥ x + c))) k'.1 α = ∑ k, sym D (g.map (B.type L.τ₀ n)) k k' *
      L.op (B.teich n).tm (fun i => L.rad 0 ^ (if i ∈ S then 2 else 1)) (L.aff g c) 1 (L.tv n (fun b => Ψ (movingEmbeddings L n b)) k.1) α := by
  have onto : Function.Surjective g.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ fun e : WittVector.constantCoeff g.det = 0 => ?_
    rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff] at e
    obtain ⟨v, v0, e⟩ := e
    have key i (o : i ∉ S → ∀ j ∈ S, v j = 0) : v i = 0 := by
      have : ∑ j, WittVector.constantCoeff (g i j) * v j = 0 := congrFun e i
      rw [Fintype.sum_eq_single i fun j hj => mul_eq_zero.2 ((h2 i j hj).symm.imp (p_dvd_iff _).1 fun k => o k.1 j k.2)] at this
      exact ((h1 i).map _).mul_right_eq_zero.1 this
    exact v0 (funext fun i => key i fun _ j hj => key j (absurd hj))
  let ρ h i := L.rad h ^ (if i ∈ S then 2 else 1)
  have ann h i : Ann L h ‖ρ h i‖ := by unfold ρ; split; exacts [ann_sq h3 h, by simpa using ann_rad h]
  have le h i : ‖ρ h i‖ ≤ ‖L.rad h‖ := by rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg _) (ann_rad h).lt.le (by split <;> simp)
  have adm h (b : d → 𝕠) (hb : ∀ i, (p : 𝕠) ^ h ∣ b i) : L.Adm (ρ h) g b := ⟨fun i => (ann h i).lt, fun i => (ann h i).cen (hb i), h1,
    fun i j ji => (h2 i j ji).imp (fun k => by
      simpa [ρ, k.1, k.2] using pow_lt_self_of_lt_one₀ (ann_rad (L := L) h).pos (ann_rad h).lt one_lt_two)
      fun k => ⟨k, (ann h j).pow_lt (ann h i)⟩⟩
  refine (eventually_const (f := (atTop : Filter ℕ))).1 ?_
  filter_upwards [H.holo, H.tv, (H.comp g c).holo, (H.comp g c).tv] with h ho E ho' E'
  simp only [← log_aff, ← zz_mulVec_eq_blockEmbeddingMatrix_mulVec, ← map_add] at ho' E'
  have A := adm h 0 (by simp)
  have mv {G : (d → L.X) → C} (ho : Holo L n ‖L.rad h‖ G) k b :=
    principalPart_indep_radius (rad_rd (L := L)) A.rad (ho.an₂ (ρ := rd L d h) (fun _ => ann_rad h) (ann h) (fun _ => le_rfl) (le h) k b)
  have an k b := ho.an (ann h) (le h) k (g *ᵥ b + c)
  have le0 i : ‖ρ h i‖ ≤ ‖ρ 0 i‖ := by simp only [ρ, norm_pow]; gcongr; exact rad_anti h.zero_le
  have cv k b : (B.teich n).Conv (ρ 0) (Res L n h b (frac L n (fun x => Ψ (L.log n x)) k)) := by
    have A0 : L.Adm (ρ 0) 1 (-b) := adm_one (ann 0) (by simp)
    rw [Res, mv ho, op_indep (admissible_radius_zero _) .one A0]
    exact op_conv A0 .one ((principalPart_converges A.rad (ho.an (ann h) (le h) k b)).mono A.rad.1 le0)
  have O k : L.op (B.teich n).tm (ρ 0) (L.aff g c) 1 (L.tv n (fun b => Ψ (movingEmbeddings L n b)) k) α = ∑ b : d → TruncatedWittVector p h κ,
      L.op (B.teich n).tm (ρ 0) (L.aff g c) 1 (Res L n h (g *ᵥ rep b + c) (frac L n (fun x => Ψ (L.log n x)) k)) α := by
    rw [E, funext (tot_eq (ho.anAt_frac_of_holo le_rfl k) (fun b => g *ᵥ rep (h := h) b + c) (fun x => ?_) rfl)]
    · simpa using op_sum (adm 0 c (by simp)) .one .univ 1 (fun b _ => cv k (g *ᵥ rep (h := h) b + c)) α
    obtain ⟨y, hy⟩ := onto (x - c)
    obtain rfl := add_eq_of_eq_sub hy
    exact ⟨fun i => WittVector.truncate h (y i), fun i => dvd_iff_truncate.2 (by simp [Matrix.mulVec, dotProduct])⟩
  rw [E', Finset.sum_congr rfl fun k _ => by rw [O, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  generalize rep b = b
  rw [Finset.sum_congr rfl fun k _ => by
    rw [Res, mv ho, op_shift (m := 1) (fun b => adm 0 b (by simp)) (fun _ => adm_one (ann 0) (by simp)) A
      le0 .one .one (an k.1 b)]]
  refine Eq.trans ?_ (op_sum (admissible_radius_zero (L := L) (-b)) .one .univ (sym D (g.map (B.type L.τ₀ n)) · k')
    (fun k _ => (principalPart_converges A.rad (isLaurentAnalyticOn_mul_comp_affine A .one (an k.1 b))).mono A.rad.1 fun i => (le h i).trans (rad_anti h.zero_le)) α)
  rw [Res, mv ho']
  congr 1; ext β
  simpa only [frac_add, aff_add, Pi.one_apply, map_one, one_mul] using
    pp_transformation_law (ann h) A (ho' b _ A.rad.dom fun x hx i => (hx i).trans_le (le h i)) k' β

end ArtinSoluble.P.LubinTateResidues
