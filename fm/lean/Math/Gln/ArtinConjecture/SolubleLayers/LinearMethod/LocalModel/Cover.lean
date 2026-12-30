import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.HondaModule.VectorSpaceCover
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Loc
open C.Rec IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

def embEquiv : Emb p K ≃ C.Rec.Emb p K := .ofBijective _ cEmb_bijective

@[simp] theorem embEquiv_apply (σ : Emb p K) : embEquiv σ = cEmb σ := rfl
@[simp] theorem embEquiv_symm (σ : Emb p K) : embEquiv.symm (cEmb σ) = σ := embEquiv.symm_apply_apply σ

namespace Curve
variable (𝔈) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rad_eq_T (x : 𝔈.X) : 𝔈.D.rad x = ‖𝔈.D.T x () 1‖ := pi_norm_const (𝔈.D.T x () 1)

theorem rad_power_le {x : ι → 𝔈.X} {r : ℝ} (h : 0 ≤ r) : (𝔈.disc ι).rad x ≤ r ↔ ∀ i, 𝔈.D.rad (x i) ≤ r := by
  simp only [rad_eq_T]; exact pi_norm_le_iff_of_nonneg h

theorem rad_p_le (x : 𝔈.X) : 𝔈.D.rad (p • x) ≤ 𝔈.D.rad x ^ 2 := by
  rw [rad_eq_T, rad_eq_T, 𝔈.T_p, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) (𝔈.D.lt _ _).le (by nlinarith [hp.1.two_le])

theorem rad_origin : 𝔈.D.rad 0 = 0 := by
  have := 𝔈.rad_p_le 0
  rw [smul_zero] at this
  nlinarith [𝔈.D.rad_lt 0, show 0 ≤ 𝔈.D.rad 0 from norm_nonneg _]

theorem rad_lin_le {A : Matrix ι κ (Q2 p)} (h : ∀ i j, ‖A i j‖ ≤ 1) (x) (i) : 𝔈.D.rad (𝔈.lin A x i) ≤ (𝔈.disc κ).rad x :=
  Finset.sum_induction _ (𝔈.D.rad · ≤ _) (fun a b h k => (𝔈.rad_add a b).trans (max_le h k)) (𝔈.rad_origin.trans_le (norm_nonneg _))
    fun j _ => (𝔈.rad_smul _ _ (h i j)).trans ((𝔈.rad_power_le (norm_nonneg _)).1 le_rfl j)

theorem q_mem_Wf (le : Q2 p ≤ K) (s) : ⇑(𝔈.q s) ∈ 𝔈.D.holIn (CompletedUnramifiedField p K) := by
  rw [funext fun x => (𝔈.q_eq s x).trans (Std.hasSum_T _ s x).tsum_eq]
  refine Disc.holIn_mono (closure_mono (Subring.closure_mono fun c h => Or.imp_left ?_ h))
    (Tower₄.lam_mem (Std.U2 p) (LF.p_ne p _) (LF.norm_p_lt p _) _ ((Tower₄.Hol.coord ()).frob _) fun x => Tower₄.norm_frobenius_lt_one (Tower₄.co_lt _ _ _) _)
  rintro ⟨τ, a, rfl⟩
  obtain ⟨t, rfl⟩ := e2_bijective.2 τ
  obtain ⟨F⟩ := LocalModelProperties.nonempty 𝔈 le
  exact ⟨cEmb (F.emb (t, 0)), _, (embIn_inclusion le _ a).trans (by rw [F.side_emb])⟩

end Curve

namespace Model
variable (F : Model 𝔈 K)

def mulM (k : K) : Matrix (Fin F.a) (Fin F.a) (Q2 p) := .of fun i i' => F.repr (k * F.b i') i

theorem l_add (σ) (x y) : F.l σ (x + y) = F.l σ x + F.l σ y := by simp [l, mul_add, Finset.sum_add_distrib]

theorem l_mulM (σ) (k : K) (x) : F.l σ (𝔈.lin (F.mulM k) x) = embIn ℂ_[p] σ k * F.l σ x := by
  simp only [l, Curve.lin, map_sum, 𝔈.q_smul, Finset.mul_sum, mulM, Matrix.of_apply, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, F.sum_embIn_repr, map_mul]

theorem l_pt (σ s) (k : K) : F.l σ (𝔈.pt s (F.repr k)) = embIn ℂ_[p] σ k * 𝔈.q (side σ) (𝔈.ξ s) := by
  simp only [l, Curve.pt, 𝔈.q_smul, ← mul_assoc, ← Finset.sum_mul, F.sum_embIn_repr]

theorem det_emb_b (s) : (Matrix.of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j)).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1
    (LocalModelProperties.indep F.le (fun k => ⟨_, F.sum_repr k⟩) (F.emb.injective.comp (Prod.mk_right_injective s)) (F.side_emb s)))).ne_zero

theorem ext_l {x y} (h : ∀ σ, F.l σ x = F.l σ y) : x = y := funext fun j => 𝔈.ext_q fun s =>
  congrFun (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (F.det_emb_b s).isUnit)
    (a₁ := fun j => 𝔈.q s (x j)) (a₂ := fun j => 𝔈.q s (y j)) (funext fun i => by
      have := h (F.emb (s, i))
      rwa [l, l, F.side_emb] at this)) j

abbrev module : Module K (Fin F.a → 𝔈.X) :=
  letI : SMul K (Fin F.a → 𝔈.X) := ⟨fun k => 𝔈.lin (F.mulM k)⟩
  haveI h (σ) (k : K) (x) : F.l σ (k • x) = _ := F.l_mulM σ k x
  .ofMinimalAxioms (fun _ _ _ => F.ext_l fun _ => by simp only [h, l_add, mul_add])
    (fun _ _ _ => F.ext_l fun _ => by simp only [h, l_add, map_add, add_mul])
    (fun _ _ _ => F.ext_l fun _ => by simp only [h, map_mul, mul_assoc]) fun _ => F.ext_l fun _ => by simp only [h, map_one, one_mul]

def cover : Cover p K (Fin F.a) :=
  letI := F.module
  { X := Fin F.a → 𝔈.X
    D := 𝔈.disc _
    rad_zero := le_antisymm ((𝔈.rad_power_le le_rfl).2 fun _ => 𝔈.rad_origin.le) (norm_nonneg _)
    add_mor i :=
      have h : (𝔈.disc (Fin F.a)).IsMor 𝔈.D (CompletedUnramifiedIntegers p K) (· i) := fun _ => Disc.T_mem i
      (𝔈.add_mor.mono (unramifiedQuadratic_integers_le F.le)).comp ((h.comp Disc.isMor_fst).prod (h.comp Disc.isMor_snd)) ()
    smul_mor k := (𝔈.isMor_lin (F.mulM k)).mono (unramifiedQuadratic_integers_le F.le)
    frob := ⟨p, 2, two_pos, fun x i b => by rw [Nat.cast_smul_eq_nsmul]; exact 𝔈.T_p _ _⟩
    contract k hk := by
      have (i j : Fin F.a) : Tendsto (fun n : ℕ => ‖F.repr (k ^ n / (p : K) * F.b j) i‖) atTop (𝓝 0) :=
        (((continuous_apply i).comp (F.repr.toLinearMap.continuous_of_finiteDimensional.comp
          (f := fun k : K => k / (p : K) * F.b j) (by fun_prop))).norm.tendsto' 0 0 (by simp)).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hk)
      obtain ⟨n, hn⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (this i j).eventually_le_const one_pos).exists
      refine ⟨n, fun x => (𝔈.rad_power_le (sq_nonneg _)).2 fun i => ?_⟩
      rw [← mul_div_cancel₀ (k ^ n) (LF.p_ne p K), mul_smul, Nat.cast_smul_eq_nsmul]
      exact (𝔈.rad_p_le _).trans (pow_le_pow_left₀ (norm_nonneg _) (𝔈.rad_lin_le (A := F.mulM _) hn x i) 2)
    q τ := F.l (embEquiv.symm τ)
    q_mem τ := by
      unfold l
      rw [← Finset.sum_fn]
      exact sum_mem fun i _ => mul_mem (Disc.const_mem (subset_closure (Subring.subset_closure (Or.inl ⟨cEmb _, _, rfl⟩))))
        (Disc.IsMor.comp_mem (D := 𝔈.disc (Fin F.a)) (φ := (· i)) (fun _ => Disc.T_mem i) (𝔈.q_mem_Wf F.le _))
    q_add _ := F.l_add _
    q_smul τ k x := by obtain ⟨σ, rfl⟩ := cEmb_bijective.2 τ; rw [embEquiv_symm]; exact F.l_mulM σ k x }

@[simp] theorem cover_q (σ : Emb p K) : F.cover.q (cEmb σ) = F.l σ := congrArg F.l (embEquiv_symm σ)
theorem cover_act (k : K) : F.cover.act k = 𝔈.pull (F.mulM k) := rfl

def xS (s : Bool) : F.cover.X := 𝔈.pt s (F.repr 1)

theorem quasiLog_basePoint (σ s) : F.cover.q (cEmb σ) (F.xS s) = 𝔈.q (side σ) (𝔈.ξ s) := by rw [cover_q, xS, l_pt, map_one, one_mul]

theorem smul_basePoint (k : K) (s) : k • F.xS s = 𝔈.pt s (F.repr k) :=
  F.ext_l fun σ => (F.l_mulM σ k _).trans (by rw [xS, l_pt, l_pt, map_one, one_mul])

theorem isBase (s) : F.cover.IsBase (fun i => cEmb (F.emb (s, i))) (F.xS s) where
  inj := cEmb_bijective.1.comp (F.emb.injective.comp (Prod.mk_right_injective s))
  zeros := by
    have := (LocalModelProperties.isZeros_lin (𝔈.isZeros (ι := Fin F.a) s) (A := (𝔈.per s s)⁻¹ • Matrix.of fun i j => embIn ℂ_[p] (F.emb (s, i)) (F.b j))
      (by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (𝔈.per_ne_zero s s))) (F.det_emb_b s))).comp
        F.repr.toContinuousLinearEquiv.toHomeomorph
    simp only [smul_basePoint, cover_q]
    refine cast (congrArg (Disc.IsZeros (𝔈.disc (Fin F.a)) · fun k => 𝔈.pt s (F.repr k)) (funext₂ fun i x => ?_)) this
    simp only [Finset.sum_apply, l, F.side_emb]
    exact Finset.sum_congr rfl fun j _ => by have := 𝔈.per_ne_zero s s; simp [Curve.coord]; field_simp
  ne τ h := by
    obtain ⟨⟨t, i⟩, rfl⟩ := cEmb_bijective.2.comp F.emb.surjective τ
    rw [comp, quasiLog_basePoint, Ne, 𝔈.q_ξ_eq_zero, F.side_emb]
    rintro rfl
    exact h ⟨i, rfl⟩

theorem isInd : F.cover.IsInd 2 (fun τ => rot (side (embEquiv.symm τ))) F.b where
  two_le := le_rfl
  roots := by
    obtain ⟨t, ht⟩ : ∃ t : Q2 p, IsPrimitiveRoot t (p ^ 2 - 1) := (Std.exists_prim p).elim fun _ h => ⟨_, h.map_of_injective Std.zq_injective⟩
    have tq : t ^ p ^ 2 = t := by rw [← Std.q1_succ, pow_succ t, ht.pow_eq_one, one_mul]
    have key (τ : C.Rec.Emb p K) : τ (inclusion F.le t) = unramifiedQuadraticInclusion t ^ p ^ rot (side (embEquiv.symm τ)) := by
      obtain ⟨σ, rfl⟩ := cEmb_bijective.2 τ
      rw [embEquiv_symm, ← e2_teich _ tq]; exact embIn_inclusion F.le σ t
    refine ⟨inclusion F.le t, ht.map_of_injective (inclusion_injective _), fun σ τ => by rw [key, key, pow_right_comm], ?_⟩
    have ne : e2 true t ≠ e2 false t := fun e => by
      have p2 := hp.1.two_le
      have := Std.q1_succ (p := p)
      rw [e2_teich _ tq, e2_teich _ tq] at e
      have := (ht.map_of_injective (f := unramifiedQuadraticInclusion (p := p)) (unramifiedQuadraticInclusion (p := p)).injective).pow_inj (by simp; nlinarith) (by simp; nlinarith) e
      simp at this; omega
    have : LinearIndependent ℚ_[p] fun i : Fin 2 × Fin F.a => inclusion F.le t ^ (i.1 : ℕ) * F.b i.2 := by
      refine Fintype.linearIndependent_iff.2 fun c h ⟨i, j⟩ => ?_
      have e : F.repr 0 = fun j => ∑ i : Fin 2, c (i, j) • t ^ (i : ℕ) := F.repr_eq_iff.2 (by
        rw [← h, Fintype.sum_prod_type_right]; simp only [map_sum, AlgHom.map_smul_of_tower, map_pow, Finset.sum_mul, smul_mul_assoc])
      have e s : c (0, j) • (1 : ℂ_[p]) + c (1, j) • e2 s t = 0 := by simpa [AlgHom.map_smul_of_tower] using (congrArg (e2 s) (congrFun e j)).symm
      have c1 : c (1, j) = 0 := by_contra fun h => ne (smul_right_injective _ h (add_left_cancel ((e true).trans (e false).symm)))
      fin_cases i
      exacts [by simpa [c1] using e true, c1]
    exact ⟨basisOfLinearIndependentOfCardEqFinrank this (by simp [F.finrank_eq]), by simp⟩
  q_eq τ x := by
    obtain ⟨σ, rfl⟩ := cEmb_bijective.2 τ
    simp only [cover_q, embEquiv_symm, mul_assoc]
    exact hasSum_sum fun i _ => (𝔈.hasSum_q _ _).mul_left _

theorem exists_legs_of_iso {U : Unif p K} (T : Tower U (F.m + F.a)) (e : F.cover.Iso (T.G F.m (Nat.le_add_right _ _))) :
    ∃ Λ : Legs F, Λ.U = U := by
  obtain ⟨v, hv⟩ := T.exists_bases
  obtain ⟨e, m1, m2, hq⟩ := e
  choose c c1 c2 c3 using hq
  have hq τ x : F.cover.q τ (e.symm x) = (c τ)⁻¹ * (T.G F.m _).q τ x := by
    rw [eq_inv_mul_iff_mul_eq₀ (c2 τ), ← c3, e.apply_symm_apply]
  have ps j h (k : Fin (j + 1) → K) (x : Fin (j + 1) → _) : (T.prod j h fun i => k i • x i) = (∏ i, k i) • T.prod j h x := by
    induction j with
    | zero => simp [T.prod_zero]
    | succ j ih =>
      rw [T.prod_succ j h _ 0, T.prod_succ j h _ 0, comp_def, ih, Fin.prod_univ_succAbove k 0, LinearMap.map_smul₂, LinearMap.map_smul, smul_smul]; rfl
  have (s : Bool) : ∃ k : K, k ≠ 0 ∧ k • e.symm (T.prod F.m _ fun i => v (cEmb (F.emb (s, i)))) = F.xS s := by
    have B := (hv F.m (Nat.le_add_right _ _) _ (F.isBase s).inj).zeros
    rw [comp_def] at B
    generalize (T.prod F.m _ fun i => v (cEmb (F.emb (s, i)))) = y at B
    obtain ⟨a, ha⟩ := (F.isBase s).zeros.near _ (F.cover.D.rad_lt (e.symm y)) (pure (e.symm y)) (by simp) fun i => by
      have := B.zero i 1
      rw [one_smul] at this
      exact (hq _ y).trans (mul_eq_zero_of_right _ this) ▸ tendsto_pure_nhds _ _
    have : e.symm y = _ := F.cover.D.inj (funext fun i => AddChar.ext _ _ fun b =>
      tendsto_nhds_unique (tendsto_pure_nhds (F.cover.D.T · i b) _) (ha i b))
    have a0 : a ≠ 0 := fun h => one_ne_zero (B.inj (by rw [h, zero_smul, e.symm.map_eq_zero_iff] at this; simp only [this, smul_zero]))
    exact ⟨a⁻¹, inv_ne_zero a0, by rw [this, inv_smul_smul₀ a0]⟩
  choose k k0 hk using this
  let u (i : Bool × Fin (F.m + 1)) : K := if i.2 = 0 then k i.1 else 1
  refine ⟨⟨U, T, fun σ => u (F.emb.symm σ) • v (cEmb σ), fun j h I hI => ?_, e.symm.toAddEquiv, fun k x => e.symm.map_smul k x, m2, m1,
    fun σ => (c (cEmb σ))⁻¹, fun σ => inv_mem_Wf (c1 _), fun σ => inv_ne_zero (c2 _), fun σ x => F.cover_q σ ▸ hq _ x, fun s => ?_⟩, rfl⟩
  · rw [comp_def _ I, comp_def _ I, ps]
    exact (hv j h _ (cEmb_bijective.1.comp hI)).smul (Finset.prod_ne_zero_iff.2 fun i _ => by simp only [u]; split_ifs <;> simp [k0])
  · rw [ps, show ∏ i, u (F.emb.symm (F.emb (s, i))) = k s by simp [u]]
    exact (e.symm.map_smul _ _).trans (hk s)

end Model

namespace Legs
variable {F : Model 𝔈 K} (Λ : Legs F)

theorem l_prod (σ) (x) : F.l σ (Λ.prod x) = Λ.c σ * ∏ i, Λ.l σ (x i) := by rw [prod, Λ.l_iso, TateModuleBases.q_prod]; rfl

theorem l_t_eq_zero (σ τ) : Λ.l τ (Λ.t σ) = 0 ↔ τ = σ := by
  have := Λ.base 0 (Nat.zero_le _) (fun _ => σ) fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  rw [Λ.T.prod_zero] at this
  exact ⟨fun h => by_contra fun ne => this.ne _ (fun ⟨_, e⟩ => ne (cEmb_bijective.1 e.symm)) h,
    fun h => by simpa [h, l] using this.zeros.zero 0 1⟩

theorem per_ne_zero (σ τ) : Λ.per σ τ ≠ 0 := by
  unfold per; split_ifs with h <;> simp [l_t_eq_zero, Finset.prod_eq_zero_iff, Λ.c_ne, hp.1.ne_zero, h]

theorem prod_per (s σ) : ∏ i, Λ.per (F.emb (s, i)) σ = 𝔈.per s (side σ) * Λ.c σ := by
  have key s : 𝔈.q (side σ) (𝔈.ξ s) = Λ.c σ * ∏ i, Λ.l σ (Λ.t (F.emb (s, i))) := by
    rw [← l_prod, prod, Λ.iso_t, F.l_pt, map_one, one_mul]
  have c0 := Λ.c_ne σ
  let g τ := if σ = τ then 1 else Λ.l σ (Λ.t τ)
  have g0 s : ∏ i, g (F.emb (s, i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    simp only [g]; split_ifs with h; exacts [one_ne_zero, mt (Λ.l_t_eq_zero _ _).1 h]
  have off {s} (h : side σ ≠ s) i : σ ≠ F.emb (s, i) := fun e => h (by rw [e, F.side_emb])
  rw [Curve.per, key, key]
  split_ifs with h
  · have A τ : Λ.per τ σ = (if σ = τ then Λ.per σ σ else 1) / g τ := by
      rcases eq_or_ne σ τ with rfl | e
      · simp [g]
      · simp [g, e, per]
    have B : ∏ τ ∈ Finset.univ.erase σ, Λ.l σ (Λ.t τ) = (∏ i, g (F.emb (s, i))) * ∏ i, g (F.emb (!s, i)) := by
      rw [← Finset.prod_congr rfl (f := g) fun τ h => if_neg (Finset.ne_of_mem_erase h).symm, Finset.prod_erase (f := g) _ (if_pos rfl),
        ← F.emb.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
      cases s; exacts [mul_comm _ _, rfl]
    have C : ∏ i, (if σ = F.emb (s, i) then Λ.per σ σ else 1) = Λ.per σ σ := by
      obtain ⟨⟨t, j⟩, e⟩ := F.emb.surjective σ
      rw [← h, ← e]; simp
    rw [Finset.prod_congr rfl fun i _ => A _, Finset.prod_div_distrib, C, per, if_pos rfl, B,
      show ∏ i, g (F.emb (!s, i)) = _ from Finset.prod_congr rfl fun i _ => if_neg (off (by simp [h]) i)]
    have := g0 s
    field_simp
  · simp only [per, off h, if_false, Finset.prod_inv_distrib]; field_simp

theorem coord_prod (s σ x) : 𝔈.per s (side σ) * F.l σ (Λ.prod x) = ∏ i, Λ.coord (F.emb (s, i)) σ (x i) := by
  simp only [coord, Finset.prod_mul_distrib, prod_per, l_prod, mul_assoc]

end Legs
end ArtinSoluble.L.Loc
