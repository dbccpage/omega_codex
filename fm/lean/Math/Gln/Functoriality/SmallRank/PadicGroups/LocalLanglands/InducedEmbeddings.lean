import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
theorem map_smul' {ι : Type} [Fintype ι] {Y Z : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] (c : ι → ℂ) (A : ∀ i, Y i →ₗ[ℂ] Z i) :
    map (fun i => c i • A i) = (∏ i, c i) • map A := by
  simpa only [mapMultilinear_apply] using (mapMultilinear ℂ Y Z).map_smul_univ c A
theorem nest {ι κ' : Type} [Fintype ι] [Fintype κ'] {κ : ι → Type} [∀ i, Fintype (κ i)] (Y : ∀ i, κ i → Type)
    [∀ i j, AddCommGroup (Y i j)] [∀ i j, Module ℂ (Y i j)] (o : κ' ≃ Σ i, κ i) :
    ∃ N : (⨂[ℂ] i, ⨂[ℂ] j, Y i j) ≃ₗ[ℂ] ⨂[ℂ] k, Y (o k).1 (o k).2, ∀ (A : ∀ i j, Y i j →ₗ[ℂ] Y i j) y,
      N (map (fun i => map (A i)) y) = map (fun k => A (o k).1 (o k).2) (N y) := by
  let b := fun i j => Module.Basis.ofVectorSpace ℂ (Y i j)
  let U := lift ((tprod ℂ (s := fun i => ⨂[ℂ] j, Y i j)).compMultilinearMap fun i => tprod ℂ)
  let B := Basis.piTensorProduct fun k : Σ i, κ i => b k.1 k.2
  let B' := Basis.piTensorProduct fun i => Basis.piTensorProduct (b i)
  let E := B.equiv B' (Equiv.piCurry fun i j => Module.Basis.ofVectorSpaceIndex ℂ (Y i j))
  have hE : E.toLinearMap = U := B.ext fun p => by
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    simp [B, B', U, Basis.piTensorProduct_apply, Sigma.curry]; rfl
  have hE : ∀ y, E (tprod ℂ y) = tprod ℂ fun i => tprod ℂ fun j => y ⟨i, j⟩ := fun y =>
    (LinearMap.congr_fun hE _).trans (by simp [U]; rfl)
  refine ⟨E.symm.trans (reindex ℂ _ o.symm), fun A y => ?_⟩
  obtain ⟨y, rfl⟩ := E.surjective y
  have : map (fun i => map (A i)) (E y) = E (map (fun k => A k.1 k.2) y) := by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c y => simp [hE]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [this]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact (map_reindex (fun k : Σ i, κ i => A k.1 k.2) o.symm y).symm
section ten
variable {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
theorem loc (y : ⨂[ℂ] i, Y i) : ∃ S : ∀ i, Finset (Y i), ∀ A B : ∀ i, Module.End ℂ (Y i),
    (∀ i, ∀ x ∈ S i, A i x = B i x) → map A y = map B y := by
  classical
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x => exact ⟨fun i => {x i}, fun A B h => by simp only [Finset.mem_singleton, forall_eq] at h; simp [h]⟩
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx; obtain ⟨T, hT⟩ := hy
    exact ⟨fun i => S i ∪ T i, fun A B h => by
      rw [map_add, map_add, hS A B fun i x e => h i x (by simp [e]), hT A B fun i x e => h i x (by simp [e])]⟩
theorem tprod_ne {y : ∀ i, Y i} (h : ∀ i, y i ≠ 0) : tprod ℂ y ≠ 0 := fun e => by
  choose l hl using fun i => Module.Projective.exists_dual_eq_one ℂ (h i)
  have := congrArg (lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap l)) e
  simp [hl] at this
theorem tensor_eq_zero_of_forall_map_eq_zero {H : ι → Type} [∀ i, Group (H i)] (π : ∀ i, Representation ℂ (H i) (Y i)) (hi : ∀ i, Nontrivial (Y i) ∧
      ∀ W : Submodule ℂ (Y i), (∀ h, ∀ ξ ∈ W, π i h ξ ∈ W) → W = ⊥ ∨ W = ⊤)
    (hs : ∀ i, ∀ T : Module.End ℂ (Y i), (∀ h x, T (π i h x) = π i h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (Q : (⨂[ℂ] i, Y i) →ₗ[ℂ] Z) (hQ : Q ≠ 0) {p}
    (hp : ∀ l : ∀ i, H i, Q (map (fun i => π i (l i)) p) = 0) : p = 0 := by
  classical
  by_contra h
  have key : ∀ A : ∀ i, Module.End ℂ (Y i), Q (map A p) = 0 := fun A => by
    obtain ⟨S, hS⟩ := loc p
    choose r hr hr' using fun i => SymplecticTransfer.GenericIrreducibility.dens (π i) (hi i).1 (hi i).2 (hs i) (A i) (S i)
    rw [hS A r hr']
    choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hr i)
    obtain rfl : r = _ := funext fun i => (hc i).symm
    have := (mapMultilinear ℂ Y Y).map_sum_finset (fun i a => c i a • π i a) fun i => (c i).support
    simp only [mapMultilinear_apply] at this
    simp only [Finsupp.sum, this, map_smul', LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, hp]
    simp
  let b := fun i => Module.Basis.ofVectorSpace ℂ (Y i)
  obtain ⟨j, hj⟩ := not_forall.1 fun e => h ((Basis.piTensorProduct b).forall_coord_eq_zero_iff.1 e)
  refine hQ (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
  have : ∀ p, map (fun i => ((b i).coord (j i)).smulRight (x i)) p =
      (Basis.piTensorProduct b).coord j p • tprod ℂ x := fun p => by
    induction p using PiTensorProduct.induction_on with
    | smul_tprod c y => simp [MultilinearMap.map_smul_univ, smul_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
  have := this p ▸ key fun i => ((b i).coord (j i)).smulRight (x i)
  simpa [hj] using (smul_eq_zero.1 ((map_smul Q _ _).symm.trans this)).resolve_left hj
end ten
section rep
variable {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
  {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} {ρ ρ' ρ'' : Rp H}
def Emb (P : Submodule ℂ (H → X)) (ρ : Rp H) : Prop := ∃ T : ρ.Y →ₗ[ℂ] (H → X), Function.Injective T ∧
  (∀ y, T y ∈ P) ∧ ∀ g y, T (ρ.π g y) = SymplecticTransfer.rt g (T y)
def EmbedsEquivariantly₂ (P : Submodule ℂ (H → X)) (P' : Submodule ℂ (H → X')) : Prop := ∃ S : (H → X) →ₗ[ℂ] (H → X'),
  (∀ f ∈ P, S f ∈ P') ∧ (∀ f ∈ P, S f = 0 → f = 0) ∧ ∀ g f, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f)
theorem RIso.symm : IsIsomorphicRep ρ ρ' → IsIsomorphicRep ρ' ρ := fun ⟨e, h⟩ => ⟨e.symm, fun g y => e.injective (by simp [h])⟩
theorem RIso.refl : IsIsomorphicRep ρ ρ := ⟨.refl _ _, fun _ _ => rfl⟩
theorem quo_iso : Quo P ρ → IsIsomorphicRep ρ ρ' → Quo P ρ' := fun ⟨T, a, b⟩ ⟨e, h⟩ =>
  ⟨e.toLinearMap ∘ₗ T, by rw [Submodule.map_comp, a]; simp, fun g f hf => by simp [b g f hf, h]⟩
theorem subquotient_of_iso : IsSubquotientRep P ρ → IsIsomorphicRep ρ ρ' → IsSubquotientRep P ρ' := fun ⟨A, a, b, c⟩ e => ⟨A, a, b, quo_iso c e⟩
theorem emb_iso : Emb P ρ → IsIsomorphicRep ρ ρ' → Emb P ρ' := fun ⟨T, a, b, c⟩ e =>
  let ⟨e, h⟩ := RIso.symm e
  ⟨T ∘ₗ e.toLinearMap, a.comp e.injective, fun _ => b _, fun g y => by simp [h, c]⟩
theorem subquotient_of_quotient (h : SymplecticTransfer.IsRightInvariantSpace P) (q : Quo P ρ) : IsSubquotientRep P ρ := ⟨P, le_rfl, h, q⟩
theorem quo_map (S : (H → X) →ₗ[ℂ] (H → X')) (hP : SymplecticTransfer.IsRightInvariantSpace P) (h0 : ∀ f ∈ P, S f = 0 → f = 0)
    (he : ∀ g f, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f)) : Quo P ρ → Quo (P.map S) ρ := fun ⟨T, a, b⟩ => by
  obtain ⟨R, hR⟩ := LocalHarmonicAnalysis.Jac.exists_fac (S ∘ₗ P.subtype) (T ∘ₗ P.subtype) fun f hf => by
    simp [show f = 0 from Subtype.ext (h0 _ f.2 hf)]
  have hR : ∀ f ∈ P, R (S f) = T f := fun f hf => hR ⟨f, hf⟩
  refine ⟨R, eq_top_iff.2 fun y _ => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ : y ∈ P.map T := by simp [a]
    exact ⟨_, ⟨f, hf, rfl⟩, hR f hf⟩
  · rintro g _ ⟨f, hf, rfl⟩
    rw [← he, hR f hf, hR _ (hP g f hf), b g f hf]
theorem EmbedsEquivariantly₂.subquotient_mono : EmbedsEquivariantly₂ P P' → IsSubquotientRep P ρ → IsSubquotientRep P' ρ := fun ⟨S, a, b, c⟩ ⟨A, d, e, q⟩ =>
  ⟨A.map S, by rintro _ ⟨f, hf, rfl⟩; exact a f (d hf), AutomorphicComparison.rightInvariant_map e S fun g f _ => c g f,
    quo_map S e (fun f hf => b f (d hf)) c q⟩
theorem EmbedsEquivariantly₂.irr (hP : SymplecticTransfer.IsRightInvariantSpace P) (h0 : P ≠ ⊥) (h : IrrFn P') : EmbedsEquivariantly₂ P P' → IrrFn P ∧ ∀ ρ, Quo P ρ → Quo P' ρ :=
  fun ⟨S, a, b, c⟩ => by
  have k : ∀ I ≤ P, SymplecticTransfer.IsRightInvariantSpace I → I = ⊥ ∨ I.map S = P' := fun I hI r =>
    (h.2 (I.map S) (by rintro _ ⟨f, hf, rfl⟩; exact a f (hI hf)) (AutomorphicComparison.rightInvariant_map r S fun g f _ => c g f)).imp_left
      fun e => eq_bot_iff.2 fun f hf => b f (hI hf) (e.le ⟨f, hf, rfl⟩)
  have k1 := (k P le_rfl hP).resolve_left h0
  refine ⟨⟨h0, fun I hI r => (k I hI r).imp_right fun e => hI.antisymm fun f hf => ?_⟩,
    fun ρ q => k1 ▸ quo_map S hP b c q⟩
  obtain ⟨f', hf', e'⟩ := e.ge (a f hf)
  rwa [← sub_eq_zero.1 (b _ (sub_mem (hI hf') hf) (by rw [map_sub, e', sub_self]))]
theorem Emb.subquotient_of_embedding : Emb P ρ → IsSubquotientRep P ρ := fun ⟨T, a, b, c⟩ => by
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 a)
  have hr : ∀ x, r (T x) = x := LinearMap.congr_fun hr
  refine ⟨LinearMap.range T, by rintro _ ⟨x, rfl⟩; exact b x, ?_, r, eq_top_iff.2 fun y _ => ⟨_, ⟨y, rfl⟩, hr y⟩, ?_⟩
  · rintro g _ ⟨x, rfl⟩; exact ⟨_, c g x⟩
  · rintro g _ ⟨x, rfl⟩; rw [← c, hr, hr]
theorem quo_emb (hP : SymplecticTransfer.IsRightInvariantSpace P) (h : IrrFn P) [Nontrivial ρ.Y] : Quo P ρ → Emb P ρ := fun ⟨T, a, b⟩ => by
  have k : P ⊓ LinearMap.ker T = ⊥ := (h.2 _ inf_le_left fun g f hf => ⟨hP g f hf.1, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, b g f hf.1, show T f = 0 from hf.2, map_zero]⟩).resolve_right fun e => by
    obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
    obtain ⟨f, hf, rfl⟩ : y ∈ P.map T := by simp [a]
    exact hy (e.ge hf).2
  let E := LinearEquiv.ofBijective (T ∘ₗ P.subtype) ⟨LinearMap.ker_eq_bot.1 (eq_bot_iff.2 fun f hf =>
    Subtype.ext (k.le ⟨f.2, hf⟩)), fun y => by
      obtain ⟨f, hf, rfl⟩ : y ∈ P.map T := by simp [a]
      exact ⟨⟨f, hf⟩, rfl⟩⟩
  refine ⟨P.subtype ∘ₗ E.symm.toLinearMap, P.subtype_injective.comp E.symm.injective, fun y => (E.symm y).2, fun g y => ?_⟩
  obtain ⟨f, rfl⟩ := E.surjective y
  have : ρ.π g (E f) = E ⟨_, hP g f.1 f.2⟩ := (b g f.1 f.2).symm
  simp [this]
end rep
end AutomorphicRepresentationsGL.Lc
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem norm_det_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (g : GLv ι v) : (‖g.val.det‖ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 g.det_ne_zero)
theorem cpow_prod {ι : Type} (s : Finset ι) (a : ι → ℝ) (h : ∀ i, 0 ≤ a i) (z : ℂ) :
    ((∏ i ∈ s, a i : ℝ) : ℂ) ^ z = ∏ i ∈ s, (a i : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (h i) (Finset.prod_nonneg fun i _ => h i), ih]
section
variable (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ)
def act (l : ∀ i, GLv (β.B i) v) : Module.End ℂ (⨂[ℂ] i, (π i).Y) :=
  (∏ i, (‖(l i).val.det‖ : ℂ) ^ (z i + β.rho i)) • map fun i => (π i).π (l i)
theorem act_eq (l) : act β π z l = map fun i => ((π i).tw (z i + β.rho i)).π (l i) := (map_smul' _ _).symm
theorem act_mul (l l' y) : act β π z (l * l') y = act β π z l (act β π z l' y) := by
  simp only [act_eq, Pi.mul_apply, map_mul]
  exact LinearMap.congr_fun (PiTensorProduct.map_mul (fun i => ((π i).tw (z i + β.rho i)).π (l i)) _) y
theorem act_one (y) : act β π z 1 y = y := by
  simp only [act_eq, Pi.one_apply, map_one]; exact LinearMap.congr_fun PiTensorProduct.map_one y
variable {β π z}
theorem mem_I {f} : f ∈ ParabolicInducedSpace β π z ↔ FSmooth f ∧ ∀ l p g, β.HasLeviComponent l p → f (p * g) = act β π z l (f g) := mem_parabolicInducedSpace
theorem ind_tw (w) : ParabolicInducedSpace β (fun i => (π i).tw (z i)) w = ParabolicInducedSpace β π (z + w) := by
  have : ∀ l : ∀ i, GLv (β.B i) v, (∏ i, (‖(l i).val.det‖ : ℂ) ^ (w i + β.rho i)) •
      (map fun i => (‖(l i).val.det‖ : ℂ) ^ z i • (π i).π (l i)) = act β π (z + w) l := fun l => by
    rw [map_smul', smul_smul, ← Finset.prod_mul_distrib, act]
    congr 1; exact Finset.prod_congr rfl fun i _ => by
      rw [← Complex.cpow_add _ _ (norm_det_ne_zero _)]; congr 1; simp; ring
  refine congrArg (Submodule.span ℂ) (Set.ext fun f => and_congr_right fun _ => forall₃_congr fun l p g =>
    imp_congr_right fun _ => Eq.congr_right ?_)
  exact LinearMap.congr_fun (this l) (f g)
theorem ind_ne (h : ∀ i, (π i).Good) : ParabolicInducedSpace β π z ≠ ⊥ := by
  classical
  choose y hy using fun i => @exists_ne _ (h i).2.1 0
  choose m hm using fun i => exists_principalCongruenceSubgroupGL (((h i).1 (y i)).mem_nhds (by simp))
  let M := Finset.univ.sup m
  have fix : ∀ l p, β.HasLeviComponent l p → p ∈ PrincipalCongruenceSubgroupGL v (Fin n) M → act β π z l (tprod ℂ y) = tprod ℂ y := fun l p e hp => by
    have c : ∀ {l : ∀ i, GLv (β.B i) v} {p : GLv (Fin n) v}, β.HasLeviComponent l p → Cong v M p.val → ∀ i, Cong v M (l i).val :=
      fun e hp i a b => by simpa [← e.2, one_apply, Subtype.ext_iff] using hp a.1 b.1
    have k : ∀ i, l i ∈ PrincipalCongruenceSubgroupGL v _ M := fun i => ⟨c e hp.1 i, c e.inv hp.2 i⟩
    have k2 : ∀ i, (π i).π (l i) (y i) = y i := fun i => hm i _ (principalCongruenceSubgroupGL_anti (Finset.le_sup (Finset.mem_univ i)) (k i))
    simp [act, fun i => norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ M (k i)), k2]
  let D : GLv (Fin n) v → Prop := fun g => ∃ l, ∃ p, β.HasLeviComponent l p ∧ p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v (Fin n) M
  let f : GLv (Fin n) v → ⨂[ℂ] i, (π i).Y := fun g => if h : D g then act β π z h.choose (tprod ℂ y) else 0
  have hf : ∀ g l p, β.HasLeviComponent l p → p⁻¹ * g ∈ PrincipalCongruenceSubgroupGL v (Fin n) M → f g = act β π z l (tprod ℂ y) := fun g l p e hp => by
    have d : D g := ⟨l, p, e, hp⟩
    obtain ⟨p', e', hp'⟩ := d.choose_spec
    simp only [f, dif_pos d]
    rw [← fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), ← act_mul,
      fix _ _ (e'.inv.mul e) (by simpa [mul_assoc] using mul_mem hp' (inv_mem hp)), mul_inv_cancel_left]
  refine (Submodule.ne_bot_iff _).2 ⟨f, mem_I.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, principalCongruenceSubgroupGL_open M, fun j hj => funext fun g => ?_⟩,
    fun l p g e => ?_⟩, fun e => tprod_ne hy ?_⟩
  · by_cases d : D g
    · obtain ⟨l, p, e, hp⟩ := d
      rw [hf g l p e hp]; exact hf _ l p e (by rw [← mul_assoc]; exact mul_mem hp hj)
    · simp only [rt, f, dif_neg d]
      exact dif_neg fun ⟨l, p, e, hp⟩ => d ⟨l, p, e, by simpa [mul_assoc] using mul_mem hp (inv_mem hj)⟩
  · by_cases d : D g
    · obtain ⟨l', p', e', hp⟩ := d
      rw [hf g l' p' e' hp, hf _ _ _ (e.mul e') (by simpa [mul_assoc] using hp), act_mul]
    · simp only [f, dif_neg d, map_zero]
      exact dif_neg fun ⟨l', p', e', hp⟩ => d ⟨_, _, e.inv.mul e', by simpa [mul_assoc] using hp⟩
  · rw [← act_one β π z (tprod ℂ y), ← hf 1 1 1 Blocks.HasLeviComponent.one (by simp), e]; rfl
theorem emb_fr {ρ : Rp (GLv (Fin n) v)} (h : ρ.Good) : Emb (ParabolicInducedSpace β π z) ρ ↔ ∃ q : ρ.Y →ₗ[ℂ] ⨂[ℂ] i, (π i).Y,
    q ≠ 0 ∧ ∀ l p y, β.HasLeviComponent l p → q (ρ.π p y) = act β π z l (q y) := by
  constructor
  · rintro ⟨T, a, b, c⟩
    refine ⟨LinearMap.proj 1 ∘ₗ T, fun e => ?_, fun l p y e => ?_⟩
    · obtain ⟨y, hy⟩ := @exists_ne _ h.2.1 0
      refine hy (a (funext fun g => ?_))
      simpa [c, rt] using LinearMap.congr_fun e (ρ.π g y)
    · simpa [c, rt] using (mem_I.1 (b y)).2 l p 1 e
  · rintro ⟨q, a, b⟩
    let T : ρ.Y →ₗ[ℂ] (GLv (Fin n) v → _) := LinearMap.pi fun g => q ∘ₗ ρ.π g
    have c : ∀ g y, T (ρ.π g y) = rt g (T y) := fun g y => funext fun x => by simp [T, rt]
    refine ⟨T, LocalHarmonicAnalysis.Jac.EqOn.inj (τ := AutomorphicComparison.rtR _ _) (fun g y _ => c g y) h.2 fun e => a (LinearMap.ext fun y => ?_),
      fun y => mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 h.1 y).mono ?_), fun l p g e => ?_⟩, c⟩
    · simpa [T] using congrFun (LinearMap.congr_fun e y) 1
    · exact fun j hj => by rw [← c, hj]
    · simp [T, b l p _ e]
end
def rx {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) : GLv ι' v →* GLv ι v :=
  Units.map (Matrix.reindexAlgEquiv (AdelicSymplecticBasics.Fv F v) (AdelicSymplecticBasics.Fv F v) e).toMulEquiv.toMonoidHom
section
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
theorem reindexGL_val₅ (g : GLv ι' v) (a b) : (rx e g).val a b = g.val (e.symm a) (e.symm b) := rfl
theorem rx_rx_symm (g : GLv ι v) : rx e (rx e.symm g) = g := Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅])
theorem det_reindexGL₂ (g : GLv ι' v) : (rx e g).val.det = g.val.det := det_reindex_self e g.val
theorem continuous_reindexGL₇ : Continuous (rx (v := v) e) := Continuous.units_map _ (by
  show Continuous fun g : Matrix ι' ι' _ => g.submatrix e.symm e.symm
  fun_prop)
theorem reidx_pi (ρ : Rp (GLv ι v)) (g) : (reidx e ρ).π g = ρ.π (rx e g) := rfl
theorem good_reidx {ρ : Rp (GLv ι v)} (h : ρ.Good) : (reidx e ρ).Good :=
  ⟨fun y => (h.1 y).preimage (continuous_reindexGL₇ e), h.2.1, fun W hW => h.2.2 W fun g y hy => by
    have := hW (rx e.symm g) y hy
    rwa [reidx_pi, rx_rx_symm] at this⟩
end
end AutomorphicRepresentationsGL.Lc
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lc
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
def IsUpperTriangular₂ (b : GLv (Fin n) v) : Prop := ∀ a c, c < a → b.val a c = 0
def HasBorelExponent (ρ : Rp (GLv (Fin n) v)) (w : Fin n → ℂ) : Prop := ∃ q : ρ.Y →ₗ[ℂ] ℂ, q ≠ 0 ∧
  ∀ b, IsUpperTriangular₂ b → ∀ y, q (ρ.π b y) = (∏ a, (‖b.val a a‖ : ℂ) ^ w a) * q y
theorem IsUpperTriangular₂.det {b : GLv (Fin n) v} (h : IsUpperTriangular₂ b) : b.val.det = ∏ a, b.val a a := det_of_upperTriangular fun _ _ e => h _ _ e
theorem IsUpperTriangular₂.ne {b : GLv (Fin n) v} (h : IsUpperTriangular₂ b) (a) : b.val a a ≠ 0 :=
  Finset.prod_ne_zero_iff.1 (show ∏ a, b.val a a ≠ 0 from h.det ▸ b.det_ne_zero) a (Finset.mem_univ a)
theorem IsUpperTriangular₂.one {b : GLv (Fin n) v} (h : IsUpperTriangular₂ b) (hk : b ∈ IntegralGLSubgroup v (Fin n)) (a) : ‖b.val a a‖ = 1 := by
  refine le_antisymm ((mem_integralGLSubgroup.1 hk).1 a a) ?_
  rw [← norm_det_integralGLSubgroup hk, h.det, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun c _ => (mem_integralGLSubgroup.1 hk).1 c c)
theorem HasBorelExponent.fixes_iwahori_of_borelExponent {ρ : Rp (GLv (Fin n) v)} {w} (hs : Smooth ρ.π) : HasBorelExponent ρ w → Fixes ρ (Iw v n) := fun ⟨q, q0, hq⟩ => by
  let D := glD v (Fin n)
  let μ : Fin n → ℤ := fun a => -(a : ℤ)
  have ut : ∀ b, b ∈ D.P μ ↔ IsUpperTriangular₂ b := fun b => forall₂_congr fun a c => imp_congr_left (by simp [μ])
  have kill : ∀ A : Subgroup (GLv (Fin n) v), (∀ b ∈ A, IsUpperTriangular₂ b ∧ ∀ a, ‖b.val a a‖ = 1) → ∀ y ∈ cv ρ.π A, q y = 0 :=
    fun A h => coinvariantsKer_le₂ (S := LinearMap.ker q) fun b hb y => by simp [hq b (h b hb).1, (h b hb).2]
  have kK : ∀ A : Subgroup (GLv (Fin n) v), A ≤ D.P μ → A ≤ D.K → ∀ hA y, q (ej hs (J := A) hA y) = q y :=
    fun A h1 h2 hA y => sub_eq_zero.1 ((map_sub q _ _).symm.trans
      (kill A (fun b hb => ⟨(ut b).1 (h1 hb), ((ut b).1 (h1 hb)).one (h2 hb)⟩) _ (ej_sub_mem_cv hs hA y)))
  obtain ⟨y0, h0⟩ := not_forall.1 fun e => q0 (LinearMap.ext e)
  have c1 : IsCompact ((D.L μ ⊓ D.J 1 : Subgroup _) : Set (GLv (Fin n) v)) := (D.J_cpt 1).inter_left (D.L_closed μ)
  have c2 : IsCompact ((D.P μ ⊓ D.K : Subgroup _) : Set (GLv (Fin n) v)) := D.K_cpt.inter_left (D.P_closed μ)
  obtain ⟨k, hk⟩ := (D.lift hs one_pos (μ := μ) trivial (ej_mem_fx hs c1 y0)).exists
  have ht : IsUpperTriangular₂ (D.t μ ^ k) := (ut _).1 (pow_mem (D.L_le μ (D.t_L trivial μ)) k)
  have e1 := kill _ (fun b hb => ⟨(ut b).1 (D.U_le μ hb), fun a => by
    rw [mem_unipotentRadicalGL.1 hb a a le_rfl]; simp⟩) _ hk
  rw [map_sub, hq _ ht, kK _ (inf_le_left.trans (D.L_le μ)) (inf_le_right.trans (D.J_le 1)), sub_eq_zero] at e1
  set y1 := ej hs (D.J_cpt 1) (ρ.π (D.t μ ^ k) (ej hs c1 y0))
  have f1 : ej hs c2 y1 ∈ fx ρ.π (D.J 1) := ej_mem_of_invariant hs c2 (fun j hj _ => D.compact_apply_mem_fixed hj.2) (ej_mem_fx _ _ _)
  refine ⟨ej hs c2 y1, fun e => ?_, fun g hg => ?_⟩
  · have := kK _ inf_le_left inf_le_right c2 y1
    rw [e, map_zero, e1] at this
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ e => ht.ne a (by
      simpa using ((Complex.cpow_eq_zero_iff _ _).1 e).1)) h0 this.symm
  · refine (Subgroup.closure_le (AutomorphicComparison.stab ρ.π _)).2 (fun g hg => ?_) hg
    obtain ⟨h1, h2⟩ := hg
    let X : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv F v) := of fun a b => if b < a then g.val a b else 0
    obtain ⟨j, hj, e⟩ := Cong.exists_gl one_pos (g := 1 - X * (g⁻¹).val) fun a b => by
      rw [sub_sub_cancel_left, Matrix.neg_apply, norm_neg, pow_one, ← mul_one (qv v)⁻¹]
      refine norm_mul_entry_le_nonarchimedean (inv_residueCard_pos₂ v).le zero_le_one (fun a b => ?_) (mem_integralGLSubgroup.1 h1).2 a b
      simp only [X, of_apply]; split_ifs with e
      exacts [(norm_lt_one_iff _).1 (h2 a b e), by simpa using (residueCard_pos₃ v).le]
    have hb : j * g ∈ D.P μ ⊓ D.K := ⟨(ut _).2 fun a b h => by
      rw [Units.val_mul, e, sub_mul, Matrix.mul_assoc, Units.inv_mul]; simp [X, h], mul_mem (principalCongruenceSubgroupGL_le₄ 1 hj) h1⟩
    show ρ.π g _ = _
    rw [← inv_mul_cancel_left j g, pi_mul, ej_mem_fx hs c2 y1 _ hb, f1 _ (inv_mem hj)]
theorem HasBorelExponent.emb {ρ : Rp (GLv (Fin n) v)} {w} (h : ρ.Good) (r : ∀ i, (borel n).rho i = rhoB n i) :
    HasBorelExponent ρ w → Emb (ParabolicInducedSpace (borel n) (fun _ => triv _) fun a : Fin n => w a - rhoB n a) ρ := fun ⟨q, q0, hq⟩ => by
  refine (emb_fr h).2 ⟨q.smulRight (tprod ℂ fun _ => (1 : ℂ)), fun e => q0 (LinearMap.ext fun y => ?_), fun l p y e => ?_⟩
  · exact (smul_eq_zero.1 (LinearMap.congr_fun e y)).resolve_right (tprod_ne (Y := fun _ => ℂ) fun _ => one_ne_zero)
  · have : ∀ a, (l a).val.det = p.val a a := fun a => by
      have : Unique ((borel n).B a) := ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
      rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩, ← e.2]
    have k : act (borel n) (fun _ => triv _) (fun a : Fin n => w a - rhoB n a) l =
        (∏ a, (‖p.val a a‖ : ℂ) ^ w a) • 1 := by
      unfold act
      simp only [this, r, sub_add_cancel]
      exact congrArg _ PiTensorProduct.map_one
    rw [k, LinearMap.smulRight_apply, LinearMap.smulRight_apply, hq p e.1, mul_smul]; rfl
end AutomorphicRepresentationsGL.Lc
end
end
