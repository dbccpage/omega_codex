import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Main
import Gln.ArtinConjecture.GaloisFields.Analysis.EquivariantPartitionOfUnity.Main
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsNearPoint
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.LatticeVectorAnnihilator
noncomputable section
namespace ArtinSoluble.X.Z4
open ArtinGalois.Z ArtinGalois.WhitneyFormsOnLists ArtinGaloisProofs Matrix Filter Topology Function
open scoped Classical ContDiff
variable {K I J : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} {x : X.H} {a : FiniteAdelicGeneralLinear₂ K N}

namespace AdaptedPartition
def push (π : I → J) (f : I → ℝ) (j : J) : ℝ := ∑ᶠ i, if π i = j then f i else 0

theorem of_push {π : I → J} {f j} (h : push π f j ≠ 0) : ∃ i, π i = j ∧ f i ≠ 0 := by
  contrapose! h; exact finsum_eq_zero_of_forall_eq_zero fun i => ite_eq_right_iff.2 (h i)

theorem sum_push (π : I → J) {f : I → ℝ} (h : (support f).Finite) : ∑ᶠ j, push π f j = ∑ᶠ i, f i := by
  rw [finsum_eq_sum_of_support_subset _ (s := h.toFinset.image π) fun j k => by simpa [and_comm] using of_push k,
    finsum_eq_sum_of_support_subset f (s := h.toFinset) (by simp)]
  refine Finset.sum_image' _ fun i _ => ?_
  rw [Finset.sum_filter]
  exact finsum_eq_sum_of_support_subset _ (by simp)

theorem exists_col (i : Fin N) (v : Fin N → K) (h : v ≠ 0) : ∃ g : GL (Fin N) K, (g.1 · i) = v := by
  obtain ⟨j, h⟩ := ne_iff.1 h
  suffices d : ((updateCol (1 : Matrix _ _ K) j v).submatrix id (Equiv.swap i j)).det ≠ 0 from
    ⟨.mkOfDetNeZero _ d, funext fun k => show updateCol 1 j v k (Equiv.swap i j i) = _ by simp⟩
  rw [det_permute', ← cramer_apply, cramer_one]
  exact mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h

structure Fam (ρ : GL (Fin N) K → I ≃ I) (f : I → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) : Prop where
  smooth : ∀ g a, ContDiffOn ℝ ∞ (fun x => f g x a) X.cone
  eqv : ∀ γ g, ∀ x ∈ X.cone, ∀ a, f (ρ γ g) (X.act γ x) (iK K N γ * a) = f g x a
  lev : ∀ u ∈ X.U, ∀ g x a, f g x (a * u) = f g x a
  scale : ∀ r : ℝ, 0 < r → ∀ g, ∀ x ∈ X.cone, ∀ a, f g (r • x) a = f g x a
  locfin : ∀ x ∈ X.cone, ∀ a, ∃ V ∈ 𝓝 x, {g | ∃ y ∈ V, f g y a ≠ 0}.Finite

variable {ρ : GL (Fin N) K → I ≃ I} {σ : GL (Fin N) K → J ≃ J} {f : I → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} {g : J → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ}

theorem Fam.fin (F : Fam ρ f) (h : x ∈ X.cone) (a) : (support (f · x a)).Finite :=
  let ⟨_, m, k⟩ := F.locfin x h a; k.subset fun _ n => ⟨x, mem_of_mem_nhds m, n⟩

theorem Fam.sum (F : Fam ρ f) (a) : ContDiffOn ℝ ∞ (fun x => ∑ᶠ i, f i x a) X.cone := EquivariantPartitionOfUnity.contDiffOn_finsum_cone X _ (F.smooth · a) (F.locfin · · a)

theorem Fam.push (F : Fam ρ f) (π : I → J) (e : ∀ γ i, π (ρ γ i) = σ γ (π i)) : Fam σ fun j x a => push π (f · x a) j where
  smooth j a := EquivariantPartitionOfUnity.contDiffOn_finsum_cone X _ (fun i => by split_ifs; exacts [F.smooth i a, contDiffOn_const]) fun x h =>
    (F.locfin x h a).imp fun V k => ⟨k.1, k.2.subset fun i ⟨y, m, n⟩ => ⟨y, m, (ite_ne_right_iff.1 n).2⟩⟩
  eqv γ j x h a := (finsum_comp_equiv (ρ γ)).symm.trans (finsum_congr fun i => by simp only [e, F.eqv γ _ x h, Equiv.apply_eq_iff_eq])
  lev u h j x a := by simp only [F.lev u h]
  scale r p j x h a := by simp only [F.scale r p _ x h]
  locfin x h a := (F.locfin x h a).imp fun V k => ⟨k.1, (k.2.image π).subset fun j ⟨y, m, n⟩ => (of_push n).imp fun _ h => ⟨⟨y, m, h.2⟩, h.1⟩⟩

theorem Fam.prod (F : Fam ρ f) (G : Fam σ g) : Fam (fun γ => (ρ γ).prodCongr (σ γ)) fun i x a => f i.1 x a * g i.2 x a where
  smooth _ a := (F.smooth _ a).mul (G.smooth _ a)
  eqv γ _ x h a := congrArg₂ _ (F.eqv γ _ x h a) (G.eqv γ _ x h a)
  lev u h j x a := by rw [F.lev u h, G.lev u h]
  scale r p j x h a := by rw [F.scale r p _ x h, G.scale r p _ x h]
  locfin x h a := let ⟨_, u, s⟩ := F.locfin x h a; let ⟨_, v, t⟩ := G.locfin x h a
    ⟨_, inter_mem u v, (s.prod t).subset fun _ ⟨y, m, n⟩ => ⟨⟨y, m.1, left_ne_zero_of_mul n⟩, y, m.2, right_ne_zero_of_mul n⟩⟩

theorem Fam.map (F : Fam ρ f) (T : I → ℝ → ℝ → ℝ) (e : ∀ γ i, T (ρ γ i) = T i) (o) (z : ∀ i ≠ o, ∀ s, T i 0 s = 0)
    (s : ∀ i a, ContDiffOn ℝ ∞ (fun x => T i (f i x a) (∑ᶠ j, f j x a)) X.cone) : Fam ρ fun i x a => T i (f i x a) (∑ᶠ j, f j x a) where
  smooth := s
  eqv γ j x h a := by rw [← finsum_comp_equiv (ρ γ)]; simp only [e, F.eqv γ _ x h]
  lev u h j x a := by simp only [F.lev u h]
  scale r p j x h a := by simp only [F.scale r p _ x h]
  locfin x h a := (F.locfin x h a).imp fun V k => ⟨k.1, (k.2.insert o).subset fun i ⟨y, m, n⟩ => or_iff_not_imp_left.2 fun h => ⟨y, m, fun e => n (by rw [e, z i h])⟩⟩

def vec (γ : GL (Fin N) K) : (Fin N → K) ≃ (Fin N → K) := ⟨(γ.1 *ᵥ ·), (γ⁻¹.1 *ᵥ ·), fun _ => by simp, fun _ => by simp⟩

theorem vec_eq_zero (γ : GL (Fin N) K) (v) : vec γ v = 0 ↔ v = 0 := (vec γ).injective.eq_iff' (b := 0) (mulVec_zero γ.1)

def bump (v : Fin N → K) (x : X.H) (a : FiniteAdelicGeneralLinear₂ K N) : ℝ := if ¬ v = 0 ∧ Setup.InLat (a : _ ⧸ X.U).out v then expNegInvGlue (1 / 2 - X.scaleFreeLength (x, a) v) else 0

theorem of_bump {v} (h : bump v x a ≠ 0) : (v ≠ 0 ∧ Setup.InLat (a : _ ⧸ X.U).out v) ∧ X.scaleFreeLength (x, a) v < 1 / 2 :=
  (ite_ne_right_iff.1 h).imp_right fun h => sub_pos.1 (not_le.1 (mt expNegInvGlue.zero_of_nonpos h))

theorem fam_bump (hS : X.Std) : Fam (X := X) vec bump where
  smooth v a := by unfold bump; split_ifs; exacts [expNegInvGlue.contDiff.comp_contDiffOn (contDiffOn_const.sub (ShortLatticeVectorLengths.contDiffOn_scaleFreeLength X _ v)), contDiffOn_const]
  eqv γ v x _ a := if_congr ((vec_eq_zero γ v).not.and ⟨fun h => by
    simpa only [map_inv, inv_mul_cancel_left, mulVec_mulVec, Units.inv_mul, one_mulVec] using ShortLatticeVectorLengths.inLat_act X hS γ⁻¹ _ (v := γ.1 *ᵥ v) h,
    ShortLatticeVectorLengths.inLat_act X hS γ a⟩) (by rw [← ShortLatticeVectorLengths.scaleFreeLength_act X γ x]; rfl) rfl
  lev u h v x a := by rw [bump, QuotientGroup.mk_mul_of_mem a h, bump]
  scale r p v x h a := by rw [bump, FineMeshShortVectors.scaleFreeLength_smul₂ X h _ p, bump]
  locfin x h a := let ⟨F, e⟩ := ShortLatticeVectorLengths.scaleFreeLength_finite X h a (1 / 2); ⟨_, e, F.finite_toSet.subset fun v ⟨_, m, n⟩ => m.2 v (of_bump n).1.2 (of_bump n).2⟩

theorem exists_vec (hS : X.Std) : ∃ b, Fam vec b ∧ ∀ x ∈ X.cone, ∀ a : FiniteAdelicGeneralLinear₂ K N, ∑ᶠ v, b v x a ≠ 0 ∧ (X.Short (1 / 4) (x, a) → ∀ v, b v x a = bump v x a) := by
  have F := fam_bump hS
  have G := F.map (fun v t s => t + if v = 0 then expNegInvGlue (expNegInvGlue (1 / 4) - s) else 0) (by simp [vec_eq_zero]) 0 (by simp +contextual)
    fun v a => (F.smooth v a).add (by split_ifs; exacts [expNegInvGlue.contDiff.comp_contDiffOn (contDiffOn_const.sub (F.sum a)), contDiffOn_const])
  have nn {p : Prop} {_ : Decidable p} {t} : 0 ≤ if p then expNegInvGlue t else 0 := ite_nonneg (expNegInvGlue.nonneg _) le_rfl
  refine ⟨_, G, fun x h a => ⟨fun z => ?_, fun ⟨w, n, l, lt⟩ v => ?_⟩⟩
  · have k (v) := (add_eq_zero_iff_of_nonneg (a := bump v x a) nn nn).1 (((single_le_finsum v (G.fin h a) fun _ => add_nonneg nn nn).trans z.le).antisymm (add_nonneg nn nn))
    have := (k 0).2
    rw [if_pos rfl, finsum_eq_zero_of_forall_eq_zero fun v => (k v).1, sub_zero] at this
    exact (expNegInvGlue.pos_of_pos (expNegInvGlue.pos_of_pos (by norm_num))).ne' this
  have : expNegInvGlue (1 / 4) ≤ ∑ᶠ v, bump v x a := (single_le_finsum w (F.fin h a) fun _ => nn).trans' (by
    rw [bump, if_pos ⟨n, l⟩]; exact expNegInvGlue.monotone (by linarith))
  simp only [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 this), ite_self, add_zero]
end AdaptedPartition

def Adapted (φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ) : Prop := ∀ x ∈ X.cone, ∀ a : FiniteAdelicGeneralLinear₂ K N, X.Short (1 / 4) (x, a) → ∀ g, φ g x a ≠ 0 →
  Setup.InLat (a : _ ⧸ X.U).out (g.1 · ⟨0, X.pos⟩) ∧ X.scaleFreeLength (x, a) (g.1 · ⟨0, X.pos⟩) < 1 / 2

open AdaptedPartition in
theorem exists_adapted (hS : X.Std) (P : EquivariantPartitionOfUnity₂ X φ) : ∃ ψ, EquivariantPartitionOfUnity₂ X ψ ∧ Adapted ψ := by
  obtain ⟨b, B, hb⟩ := exists_vec hS
  obtain ⟨π, eq, col⟩ : ∃ π : GL (Fin N) K × (Fin N → K) → GL (Fin N) K, (∀ γ i, π (γ * i.1, γ.1 *ᵥ i.2) = γ * π i) ∧ ∀ i, i.2 ≠ 0 → ((π i).1 · ⟨0, X.pos⟩) = i.2 := by
    choose! e h using exists_col (K := K) ⟨0, X.pos⟩
    exact ⟨fun i => i.1 * e (i.1⁻¹.1 *ᵥ i.2), by simp [mul_assoc], fun i n => (congrArg (vec i.1) (h _ (mt (vec_eq_zero i.1⁻¹ _).1 n))).trans ((vec i.1).apply_symm_apply i.2)⟩
  have F := Fam.prod (ρ := Equiv.mulLeft) (f := φ) ⟨P.1, P.2, P.3, P.4, P.5⟩ B
  have G := F.push (σ := Equiv.mulLeft) π eq
  have ne (a x) (h : x ∈ X.cone) : ∑ᶠ g, push π (fun i => φ i.1 x a * b i.2 x a) g ≠ 0 := by
    rw [sum_push π (F.fin h a), finsum_curry _ (F.fin h a)]
    simpa only [← mul_finsum, ← finsum_mul, P.sum x h, one_mul] using (hb x h a).1
  have H := G.map (fun _ t s => t * s⁻¹) (fun _ _ => rfl) 1 (by simp) fun g a => (G.smooth g a).mul ((G.sum a).inv (ne a))
  refine ⟨_, ⟨H.1, H.2, H.3, H.4, H.5, fun x h a => (finsum_mul ..).symm.trans (mul_inv_cancel₀ (ne a x h))⟩, fun x h a s g n => ?_⟩
  obtain ⟨i, rfl, m⟩ := of_push (left_ne_zero_of_mul n)
  obtain ⟨⟨n, l⟩, lt⟩ := of_bump (((hb x h a).2 s _).symm.trans_ne (right_ne_zero_of_mul m))
  rw [col i n]; exact ⟨l, lt⟩

theorem Adapted.not_spans (ad : Adapted φ) {Wh} (O : WhitneyFormSplit.IsWhitneyFormSystem Wh φ) (h : x ∈ X.cone) (s : X.Short (1 / 4) (x, a)) {n t} (ne : Wh (WhitneyFormSplit.fa φ a) n t x ≠ 0) :
    ¬ L.Op.Spans (.ofFn t) := by
  have o := (StabilizerFiniteness.cone_open X).eventually_mem h
  have c (v) := (ShortLatticeVectorLengths.contDiffOn_scaleFreeLength X a v).continuousOn.continuousAt o
  obtain ⟨v, v0, l, lt⟩ := s
  have fr (i) := ((frequently_iff.2 (O.supp a n t x h ne i _)).and_eventually (o.and ((c v).eventually_lt_const lt))).mono
    fun y k => ad y k.2.1 a ⟨v, v0, l, k.2.2⟩ (t i) k.1
  obtain ⟨u, u0, k⟩ := HadamardShortVectorsDependent.exists_kill (X := X) (z := (x, a)) h _ (fun i => (fr i).exists.choose_spec.1)
    fun i => lt_of_le_of_lt (isClosed_Iic.mem_of_frequently_of_tendsto ((fr i).mono fun _ h => h.2.le) (c _)) one_half_lt_one
  exact fun sp => u0 (sp u (List.forall_mem_ofFn_iff.2 fun i j e => by rw [show j = ⟨0, X.pos⟩ from Fin.ext e]; exact k i))

theorem Adapted.wf_eq_zero (ad : Adapted φ) {Wh} (O : WhitneyFormSplit.IsWhitneyFormSystem Wh φ) [Fintype I] [DecidableEq I] {η : L.Op.AdelicCochain K N ℂ I} (eq : X.δ ≃ I) (rel : ∀ s, ¬ L.Op.Spans s → η s = 0)
    (h : x ∈ X.cone) (s : X.Short (1 / 4) (x, a)) : WhitneyFormSplit.WhitneyFormOfCochain Wh φ η eq x a = 0 := finsum_eq_zero_of_forall_eq_zero fun t => by
  ext v i
  by_cases z : Wh (WhitneyFormSplit.fa φ a) X.q t x = 0
  · simp [z]
  · simp [-List.ofFn_succ, WhitneyFormSplit.cf, rel _ (ad.not_spans O h s z)]

end ArtinSoluble.X.Z4
