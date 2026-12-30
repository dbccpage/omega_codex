import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Module
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M} {j : M →* G}
  {M' : Type} [Group M'] [TopologicalSpace M'] [IsTopologicalGroup M'] {DM' : JD v (Fin n) M'} {j' : M' →* G}
  {μ μ' ν lam lam' : Fin n → ℤ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ M W} {τ : Representation ℂ M' V}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [T2Space M'] [LocallyCompactSpace M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
theorem geo (L : IsLeviIdentification D DM j ν lam μ) (L' : IsLeviIdentification D DM' j' ν lam' μ') (hs : Smooth σ) (hi : Irred σ) (hc : DM.Cusp σ)
    (hs' : Smooth τ) (hi' : Irred τ) (hc' : DM'.Cusp τ) (q : SubQ (L'.jac (leviInducedRepresentation j (D.U μ) σ)) τ) :
    ∃ s, ∃ g : Gd lam lam' s, ∃ S : W ≃ₗ[ℂ] V, ∀ m y,
      S (tw σ (dl DM ν μ) (cw L.gm L'.gm g m) y) = tw τ (dl DM' ν μ') m (S y) := by
  classical
  obtain ⟨N, A, s, a0, aN, -, st, -, h1, -, -, H⟩ := L.filt hs hc μ'
  obtain ⟨B, T, hB, hT, e⟩ := q
  let X := leviInducedRepresentation j (D.U μ) σ
  let T' := T ∘ₗ (cv X (D.U μ')).mkQ
  let C : ℕ → Submodule ℂ (leviInductionSpace j (D.U μ) σ) := fun i => A i ⊓ B.comap (cv X (D.U μ')).mkQ
  let X' : Representation ℂ M' _ := X.comp j'
  have jP : ∀ m, j' m ∈ D.P μ' := fun m => D.L_le _ (L'.mem m)
  have hC : ∀ i, Inv X' (C i) := fun i m f hf => ⟨st i _ (jP m) f hf.1, hB m _ hf.2⟩
  have eC : ∀ i, EqOn X' τ (C i) T' := fun i m f hf => e m _ hf.2
  have ex : ∃ i, (C i).map T' ≠ ⊥ := ⟨N, fun z => by
    have := hi'.1
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    obtain ⟨x, hx, rfl⟩ : y ∈ B.map T := by simp [hT]
    obtain ⟨x, rfl⟩ := (cv X (D.U μ')).mkQ_surjective x
    exact hy (z.le ⟨x, ⟨by simp [aN], hx⟩, rfl⟩)⟩
  have lt : Nat.find ex ≤ N := Nat.find_min' ex (by
    intro z
    obtain ⟨i, hi⟩ := ex
    exact hi (eq_bot_iff.2 ((Submodule.map_mono (inf_le_inf_right _ (aN ▸ le_top))).trans z.le)))
  obtain ⟨i, ei⟩ : ∃ i, Nat.find ex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun z =>
    (z ▸ Nat.find_spec ex) (by simp [C, a0])
  have c1 : (C (i + 1)).map T' = ⊤ :=
    (hi'.2 _ ((eC _).map (hC _) le_rfl)).resolve_left (ei ▸ Nat.find_spec ex)
  have c0 : ∀ f ∈ C (i + 1), f ∈ A i ⊔ cv X (D.U μ') → T' f = 0 := fun f hf h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    have z : (cv X (D.U μ')).mkQ b = 0 := (Submodule.Quotient.mk_eq_zero _).2 hb
    have : T' a = 0 := (not_not.1 (Nat.find_min ex (m := i) (by omega))).le ⟨a, ⟨ha, by
      have := hf.2; rwa [SetLike.mem_coe, Submodule.mem_comap, map_add, z, add_zero] at this⟩, rfl⟩
    rw [map_add, this]; simp [T', z]
  have nz : ¬ ∀ f ∈ C (i + 1), T' f = 0 := fun z => by
    have := hi'.1
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    obtain ⟨x, hx, rfl⟩ : y ∈ (C (i + 1)).map T' := by simp [c1]
    exact hy (z x hx)
  let k : Fin N := ⟨i, by omega⟩
  obtain ⟨Φ, S⟩ := (H k).resolve_left fun h => nz fun f hf => c0 f hf (h.2 hf.1)
  have sep : ∀ f ∈ C (i + 1), (∀ m, Φ (X' m f) = 0) → T' f = 0 := fun f hf h => c0 f hf (S.sep f hf.1 fun q hq => by
    obtain ⟨m, u, hu, rfl⟩ := L'.dec hq
    rw [show j' m * u = j' m * u * (j' m)⁻¹ * j' m by group, pi_mul]
    exact (S.inv _ (st _ _ (jP m) f hf.1) _ (D.conj_mem_unipotentRadical₂ _ _ (jP m) u hu)).trans (h m))
  by_cases g : Gd lam lam' (s k)
  · have ev : ∀ f ∈ C (i + 1), ∀ m, Φ (tw X' (dl DM' ν μ') m f) = tw σ (dl DM ν μ) (cw L.gm L'.gm g m) (Φ f) :=
      fun f hf m => (map_smul Φ _ _).trans (S.eqv M' DM' j' lam' L' g f hf.1 m)
    have k0 : ∀ f ∈ C (i + 1), Φ f = 0 → T' f = 0 := fun f hf h => sep f hf fun m => by
      have := ev f hf m
      rw [h, map_zero, tw_apply, map_smul] at this
      exact (smul_eq_zero.1 this).resolve_left (Units.ne_zero _)
    obtain ⟨R, hR⟩ := exists_fac (V := C (i + 1)) (Φ.domRestrict (C (i + 1))) (T'.domRestrict (C (i + 1))) (by
      intro f hf; exact k0 f.1 f.2 hf)
    have hR : ∀ f ∈ C (i + 1), R (Φ f) = T' f := fun f hf => hR ⟨f, hf⟩
    have top : (C (i + 1)).map Φ = ⊤ := ((irr_tw (χ := dl DM ν μ) hi).2 _ (by
      rintro m _ ⟨f, hf, rfl⟩
      obtain ⟨m, rfl⟩ := cw_surjective L.gm L'.gm g m
      exact ⟨_, inv_tw.2 (hC _) m f hf, ev f hf m⟩)).resolve_left fun z => nz fun f hf => k0 f hf (z.le ⟨f, hf, rfl⟩)
    have eq : EqOn ((tw σ (dl DM ν μ)).comp (cw L.gm L'.gm g)) (tw τ (dl DM' ν μ')) ⊤ R := fun m y _ => by
      obtain ⟨f, hf, rfl⟩ : y ∈ (C (i + 1)).map Φ := by simp [top]
      refine (congrArg R (ev f hf m).symm).trans ?_
      rw [hR _ (inv_tw.2 (hC _) m f hf), hR f hf, tw_apply, tw_apply, map_smul, eC _ m f hf]
    have R0 : R ≠ 0 := fun z => nz fun f hf => by rw [← hR f hf, z]; rfl
    refine ⟨_, g, LinearEquiv.ofBijective R ⟨eq.inj ⟨hi.1, fun A hA => (irr_tw (χ := dl DM ν μ) hi).2 A fun m => ?_⟩ R0,
      fun y => ?_⟩, fun m y => eq m y trivial⟩
    · obtain ⟨m, rfl⟩ := cw_surjective L.gm L'.gm g m; exact hA m
    · obtain ⟨x, -, h⟩ : y ∈ (⊤ : Submodule ℂ W).map R := by rw [eq.surj (irr_tw hi') R0]; trivial
      exact ⟨x, h⟩
  exfalso
  have nc : ¬ DM'.Cen (μ ∘ s k) := fun c => g fun a b =>
    ⟨fun h => have := (L.e _ _).1 h
      have h2 : ν a = ν b := by rw [← h1 k a, ← h1 k b]; exact this.1
      (L'.e a b).2 ⟨h2, S.fine a b h2 this.2⟩,
     fun h => (L.e _ _).2 ⟨by rw [h1, h1]; exact ((L'.e a b).1 h).1, L'.cen.1 c a b h⟩⟩
  obtain ⟨ρ, T0, e0⟩ := exists_irreducibleUnitaryCuspidal_equiv hs' hi' hc'
  have sX : Smooth X' := smooth_comp (smooth_leviInducedRepresentation _) j' L'.cont
  have := hi'.1
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  obtain ⟨x, hx, h2, rfl⟩ := (eC (i + 1)).exists_mem_typF_map_eq (𝒯 := fun _ : Unit => ρ.toCR) L'.gm.ok sX (hC _) hs' (y := y)
    (typ_le_typF (𝒯 := fun _ : Unit => ρ.toCR) () (by simpa using e0.apply_mem_typ_of_Eq0 (T0.symm y))) (by simp [c1])
  refine hy (sep x hx fun m => (DM'.exh (L'.gm.all (μ ∘ s k))).kill sX (A := A (i + 1))
    (fun u _ f hf => st _ _ (jP u) f hf) Φ (fun u hu f hf => S.inv' f hf _ ⟨L'.U.2 hu, L'.mem u⟩)
    (hC _ m x hx).1 (familyIsotypicPart_le_coinvariantKernel (fun _ : Unit => ρ) (L'.gm.all _) nc (invariant_typF L'.gm.ok m x h2)))
end AutomorphicRepresentationsGL.Red
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac LB Topology
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} (β : Blocks n)
def mu : Fin n → ℤ := fun a => -(β.blk a : ℤ)
theorem hmu (a b) : β.blk a ≤ β.blk b ↔ mu β b ≤ mu β a := by simp [mu]
theorem isClosedEmbedding_eL : IsClosedEmbedding (eL (v := v) (hmu β)) := by
  choose r hr using surjective_eL (v := v) (hmu β)
  have inj : Function.Injective (eL (v := v) (hmu β)) := fun a b e => funext fun i => Units.ext (Matrix.ext fun c d => by
    rw [← leviEquiv_val (hmu β), e, leviEquiv_val])
  refine Function.LeftInverse.isClosedEmbedding (f := r) (fun l => inj (hr _))
    (continuous_pi fun i => cont_gl (fun a b => ?_) fun a b => ?_) (continuous_eL _)
  · exact ((gl_entry_cont a.1 b.1).comp continuous_subtype_val).congr fun g => by
      rw [← leviEquiv_val (hmu β), hr]; rfl
  · exact ((gl_inv_entry_cont a.1 b.1).comp continuous_subtype_val).congr fun g => by
      rw [← Pi.inv_apply, ← leviEquiv_val (hmu β), map_inv, hr]; rfl
variable (v) in
def BlockJacquetDatum : JD v (Fin n) (∀ i, GLv (β.B i) v) := ((glD v _).levi (mu β) trivial).comap _ (isClosedEmbedding_eL β) (surjective_eL _)
theorem DB_phi_eq_levi (l) : (BlockJacquetDatum v β).φ l = β.levi l := rfl
theorem lv : IsLeviIdentification (glD v _) (BlockJacquetDatum v β) β.levi 0 (mu β) (mu β) :=
  have := gt_gl.levi (v := v) (mu β) (lam := mu β) (by simp)
  ⟨gt_gl, ⟨rfl, fun g => ⟨fun ⟨x, e⟩ => (this.rng g).1 ⟨_, e⟩, fun h =>
    let ⟨x, e⟩ := (this.rng g).2 h; let ⟨y, e'⟩ := surjective_eL (hmu β) x; ⟨y, by rw [← e, ← e']; rfl⟩⟩, this.r⟩,
    fun _ => rfl, by simp⟩
theorem lev_val (l : ∀ i, GLv (β.B i) v) (i) (a b : β.B i) : (β.levi l).val a.1 b.1 = (l i).val a b :=
  (β.hasLeviComponent_levi l).2 i a b
theorem lev_single (i) (u : GLv (β.B i) v) (a b) : (β.levi (Pi.mulSingle i u)).val a b =
    if h : β.blk a = i ∧ β.blk b = i then u.val ⟨a, h.1⟩ ⟨b, h.2⟩ else (1 : Matrix (Fin n) (Fin n) _) a b := by
  split_ifs with h
  · exact (lev_val β _ i ⟨a, h.1⟩ ⟨b, h.2⟩).trans (by rw [Pi.mulSingle_eq_same])
  · by_cases e : β.blk b = β.blk a
    · refine (lev_val β _ _ ⟨a, rfl⟩ ⟨b, e⟩).trans ?_
      rw [Pi.mulSingle_eq_of_ne fun c => h ⟨c, e.trans c⟩]; simp [one_apply]
    · rw [one_apply_ne (by rintro rfl; exact e rfl)]; exact dif_neg e
theorem modulus_inv_eq_prod_norm_det_cpow (l) : (dl (BlockJacquetDatum v β) 0 (mu β) l : ℂ)⁻¹ = ∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) := by
  let r : Fin β.r → ℝ := fun i =>
    (((Finset.univ.filter fun a => i < β.blk a).card : ℝ) - (Finset.univ.filter fun a => β.blk a < i).card) / 2
  have hr : ∀ i, (0 : Fin β.r → ℂ) i + β.rho i = r i := fun i => by simp [r, Blocks.rho]
  have := char_ext (lv (v := v) β).gm ⟨⟨fun l => leviHalfSumRealCharacter (BlockJacquetDatum v β) 0 (mu β) l * ∏ i, ‖(l i).val.det‖ ^ r i, by simp⟩,
    fun a b => by
      simp only [map_mul, Pi.mul_apply, Units.val_mul, det_mul, norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Finset.prod_mul_distrib]; ring⟩
    (fun l => mul_pos (leviRealCharacter_pos _ _ _) (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (norm_pos_iff.2 (l i).det_ne_zero) _))
    (fun k hk => by simp [leviHalfSumRealCharacter, realCharacter_eq_one_of_mem_normOne _ _ ((BlockJacquetDatum v β).K_le_G0 hk),
      fun i => norm_det_integralGLSubgroup (LA.levi_mem_integralGL_of_mem (β.hasLeviComponent_levi k) hk i)]) (fun x c => ?_) l
  · simp only [hr, ← Complex.ofReal_cpow (norm_nonneg _), ← Complex.ofReal_prod, leviModulus_eq_leviHalfSumRealCharacter, ← Complex.ofReal_inv]
    exact congrArg _ (inv_eq_of_mul_eq_one_right this)
  have e : ∀ i, ‖((BlockJacquetDatum v β).t x i).val.det‖ = qv v ^ (∑ a : β.B i, -(x a : ℝ)) := fun i => by
    rw [show ((BlockJacquetDatum v β).t x i).val = diagonal fun a : β.B i => (unif v ^ x a).val from Matrix.ext fun a b => by
      rw [← lev_val, ← DB_phi_eq_levi, (BlockJacquetDatum v β).φ_t trivial, uniformizerTorus_val]; simp [diagonal_apply, Subtype.ext_iff],
      det_diagonal, norm_prod, Real.rpow_sum_of_pos (residueCard_pos₃ v)]
    exact Finset.prod_congr rfl fun a _ => by rw [norm_unif_zpow, ← Real.rpow_intCast]; simp
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ ((lv β).gm.all x) c, e, ← Real.rpow_mul (residueCard_pos₃ v).le,
    ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
  rw [← Real.rpow_zero (qv v)]; congr 1
  have h1 : ∑ i, (∑ a : β.B i, -(x a : ℝ)) * r i = ∑ a, -(x a : ℝ) * r (β.blk a) := by
    rw [← Fintype.sum_fiberwise β.blk]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by rw [a.2]
  have h2 : (SS' 0 (mu β) 0 x : ℝ) = ∑ a, ∑ b, (if β.blk a < β.blk b then (x a : ℝ) else 0) -
      ∑ a, ∑ b, (if β.blk b < β.blk a then (x a : ℝ) else 0) := by
    rw [Finset.sum_comm (f := fun a b => if β.blk b < β.blk a then (x a : ℝ) else 0), ← Finset.sum_sub_distrib]
    simp only [SS', ← Finset.sum_sub_distrib]; push_cast
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp only [mu]; split_ifs <;> simp_all
  rw [h1, h2, ← Finset.sum_sub_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, r]; ring
variable {β} (σ : ∀ i, Rp (GLv (β.B i) v))
def tensorBlockRep : Representation ℂ (∀ i, GLv (β.B i) v) (⨂[ℂ] i, (σ i).Y) :=
  PiTensorProduct.mapMonoidHom.comp ⟨⟨fun l j => (σ j).π (l j), by ext; simp⟩, fun a b => by ext; simp⟩
theorem tensorBlockRep_apply (l) : tensorBlockRep σ l = PiTensorProduct.map fun j => (σ j).π (l j) := rfl
abbrev nT := nS (BlockJacquetDatum v β) 0 (mu β) (tensorBlockRep σ)
theorem nT_eq_act_zero (l y) : nT σ l y = act β σ 0 l y := by
  rw [tw_apply, Lc.act, ← modulus_inv_eq_prod_norm_det_cpow]; simp [tensorBlockRep_apply]
theorem ind_eq : leviInductionSpace β.levi ((glD v _).U (mu β)) (nT σ) = ParabolicInducedSpace β σ 0 := Submodule.ext fun f => by
  rw [mem_I]
  refine and_congr_right fun _ => ⟨fun h l p g e => ?_, fun h m u hu g => ?_⟩
  · have := h l _ (Blocks.hasLeviComponent_one_iff.1 (by have := (β.hasLeviComponent_levi l).inv.mul e; rwa [inv_mul_cancel, ← map_inv, map_inv] at this)) g
    rwa [mul_inv_cancel_left, nT_eq_act_zero] at this
  · rw [nT_eq_act_zero]; exact h _ _ _ (mul_one m ▸ (β.hasLeviComponent_levi m).mul (Blocks.hasLeviComponent_one_iff.2 hu) :)
theorem emb_eq (x : ∀ i, (σ i).Y) (i) : EqOn (σ i).π (res (tensorBlockRep σ) i) ⊤ ((PiTensorProduct.tprod ℂ).toLinearMap x i) :=
  fun g z _ => by
    show _ = PiTensorProduct.map _ (PiTensorProduct.tprod ℂ _)
    rw [map_tprod, MultilinearMap.toLinearMap_apply]
    congr 1; funext j
    by_cases e : j = i
    · subst e; simp
    · simp [e]
theorem emb_self (x : ∀ i, (σ i).Y) (i) : (PiTensorProduct.tprod ℂ).toLinearMap x i (x i) = PiTensorProduct.tprod ℂ x := by
  rw [MultilinearMap.toLinearMap_apply, show Function.update x i (x i) = x from Function.update_eq_self i x]
variable {σ}
theorem smooth_ten (h : ∀ i, (σ i).Good) : Smooth (tensorBlockRep σ) := smooth_iff.2 fun y => by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a x =>
    have : ∀ᶠ l in nhds (1 : ∀ i, GLv (β.B i) v), ∀ i, (σ i).π (l i) (x i) = x i := eventually_all.2 fun i =>
      ((continuous_apply i).tendsto (1 : ∀ i, GLv (β.B i) v)).eventually (p := fun g => (σ i).π g (x i) = x i) (smooth_iff.1 (h i).1 (x i))
    filter_upwards [this] with l hl
    simp [tensorBlockRep_apply, hl]
  | add a b ha hb => filter_upwards [ha, hb] with g a b; rw [map_add, a, b]
theorem irred_ten (h : ∀ i, (σ i).Good) : Irred (tensorBlockRep σ) := by
  choose y hy using fun i => @exists_ne _ (h i).2.1 0
  refine ⟨⟨_, 0, tprod_ne hy⟩, fun A hA => or_iff_not_imp_right.2 fun e => eq_bot_iff.2 fun p hp => ?_⟩
  refine tensor_eq_zero_of_forall_map_eq_zero (fun i => (σ i).π) (fun i => (h i).2) (fun i T hT => ?_) A.mkQ (fun z => e ?_)
    fun l => (Submodule.Quotient.mk_eq_zero _).2 (hA l p hp)
  · obtain ⟨c, hc⟩ := (glD v _).schur (h i).1 (h i).2 T fun g => LinearMap.ext (hT g)
    exact ⟨c, fun x => by simp [hc]⟩
  · rw [← A.ker_mkQ, z, LinearMap.ker_zero]
theorem cusp_ten_of_cusp (h : ∀ i, (glD v _).Cusp (σ i).π) : (BlockJacquetDatum v β).Cusp (tensorBlockRep σ) := fun κ _ c => by
  obtain ⟨a, b, e1, e2⟩ : ∃ a b, β.blk b = β.blk a ∧ κ a ≠ κ b := by
    by_contra! k
    exact c ((lv β).cen.2 fun a b e => k a b ((blk_eq (hmu β) _ _).1 e).symm)
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  induction y using PiTensorProduct.induction_on with
  | smul_tprod t x =>
    have h1 : x (β.blk a) ∈ cv (σ _).π (unipotentRadicalGL (fun c => κ c.1) _) :=
      (h _ (fun c => κ c.1) trivial fun k => e2 (k ⟨a, rfl⟩ ⟨b, e1⟩ trivial)).ge trivial
    have h2 := (emb_eq σ x _).cv _ h1
    rw [emb_self] at h2
    refine Submodule.smul_mem _ t (coinvariantsKer_le₂ (S := cv (tensorBlockRep σ) ((BlockJacquetDatum v β).U κ)) (fun u hu ξ => ?_) h2)
    refine action_sub_mem_coinvariantsKer (π := tensorBlockRep σ) (a := Pi.mulSingle _ u) ?_ ξ
    refine mem_unipotentRadicalGL.2 fun c d l => ?_
    refine (lev_single β _ u c d).trans ?_
    split_ifs with e
    · rw [mem_unipotentRadicalGL.1 hu ⟨c, e.1⟩ ⟨d, e.2⟩ l]; simp [one_apply]
    · rfl
  | add a b ha hb => exact add_mem ha hb
theorem contr (h : ∀ i, (σ i).Good) (k) : ∃ p : (⨂[ℂ] i, (σ i).Y) →ₗ[ℂ] (σ k).Y, p ≠ 0 ∧
    EqOn (res (tensorBlockRep σ) k) (σ k).π ⊤ p := by
  classical
  choose y hy using fun i => @exists_ne _ (h i).2.1 0
  choose l hl using fun i => Module.Projective.exists_dual_eq_one ℂ (hy i)
  have u : ∀ [DecidableEq (Fin β.r)] (m : ∀ i, (σ i).Y) i a, i ≠ k → (∏ j ∈ Finset.univ.erase k, l j (Function.update m i a j)) •
      Function.update m i a k = (l i a * ∏ j ∈ (Finset.univ.erase k).erase i, l j (m j)) • m k := fun m i a e => by
    rw [← Finset.mul_prod_erase _ _ (show i ∈ _ by simp [e]), Function.update_self, Function.update_of_ne e.symm,
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  have u' : ∀ [DecidableEq (Fin β.r)] (m : ∀ i, (σ i).Y) a, (∏ j ∈ Finset.univ.erase k, l j (Function.update m k a j)) •
      Function.update m k a k = (∏ j ∈ Finset.univ.erase k, l j (m j)) • a := fun m a => by
    rw [Function.update_self, Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  let m : MultilinearMap ℂ (fun i => (σ i).Y) (σ k).Y := MultilinearMap.mk'
    (fun m => (∏ j ∈ Finset.univ.erase k, l j (m j)) • m k)
    (fun m i a b => by
      by_cases e : i = k
      · subst e; simp only [u', smul_add]
      · simp only [u _ _ _ e, map_add, add_mul, add_smul])
    (fun m i c a => by
      by_cases e : i = k
      · subst e; simp only [u', smul_comm c]
      · simp only [u _ _ _ e, map_smul, smul_smul, smul_eq_mul, mul_assoc])
  refine ⟨lift m, fun z => hy k (by simpa [m, hl] using LinearMap.congr_fun z (PiTensorProduct.tprod ℂ y)), fun g x hx => ?_⟩
  clear hx
  induction x using PiTensorProduct.induction_on with
  | smul_tprod t x =>
    rw [map_smul, map_smul, map_smul, map_smul, ← emb_self σ x k, ← emb_eq σ x k g _ trivial, emb_self]
    rw [MultilinearMap.toLinearMap_apply, lift.tprod, lift.tprod]
    exact congrArg _ ((u' x _).trans (map_smul _ _ _).symm)
  | add a b ha hb => simp only [map_add, ha, hb]
end AutomorphicRepresentationsGL.Red
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open PiTensorProduct
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac LB Topology
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ} {β γ : Blocks n}
  {σ : ∀ i, Rp (GLv (β.B i) v)} {τ : ∀ i, Rp (GLv (γ.B i) v)} {ρ : Rp (GLv (Fin n) v)}
theorem repIso_of_intertwiner_ne_zero {H : Type} [Group H] [TopologicalSpace H] {a b : Rp H} (ha : a.Good) (hb : b.Good) {T : a.Y →ₗ[ℂ] b.Y}
    (e : EqOn a.π b.π ⊤ T) (h : T ≠ 0) : IsIsomorphicRep a b :=
  ⟨LinearEquiv.ofBijective T ⟨e.inj ha.2 h, fun y => by
    obtain ⟨x, -, h⟩ : y ∈ (⊤ : Submodule ℂ a.Y).map T := by rw [e.surj hb.2 h]; trivial
    exact ⟨x, h⟩⟩, fun g y => e g y trivial⟩
theorem step1 (hσ : ∀ i, (σ i).Good ∧ (glD v _).Cusp (σ i).π) (hτ : ∀ i, (τ i).Good ∧ (glD v _).Cusp (τ i).π)
    (g : ρ.Good) (s : IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ) (e : Emb (ParabolicInducedSpace γ τ 0) ρ) : ∃ s, ∃ g : Gd (mu β) (mu γ) s,
      ∃ S : (⨂[ℂ] i, (σ i).Y) ≃ₗ[ℂ] ⨂[ℂ] i, (τ i).Y, ∀ m y, S (tensorBlockRep σ (cw (lv β).gm (lv γ).gm g m) y) = tensorBlockRep τ m (S y) := by
  let : MeasurableSpace (∀ i, GLv (γ.B i) v) := _root_.borel _
  have : BorelSpace (∀ i, GLv (γ.B i) v) := ⟨rfl⟩
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 e
  rw [← ind_eq] at s
  obtain ⟨A, T, a, b, c⟩ := (glD v _).subquotient_jacquetModule (smooth_leviInducedRepresentation _) (μ := mu γ) trivial ((sq_iff _).1 s)
  have i := irr_tw (χ := (dl (BlockJacquetDatum v γ) 0 (mu γ))⁻¹) (irred_ten fun i => (hτ i).1)
  let q' := (cv ρ.π ((glD v _).U (mu γ))).liftQ q (coinvariantsKer_le₂ fun u hu y => by
    rw [LinearMap.mem_ker, map_sub, hq _ u y (Blocks.hasLeviComponent_one_iff.2 hu), sub_eq_zero]; exact act_one _ _ _ _)
  have eq : EqOn ((lv γ).jac ρ.π) (nT τ) ⊤ q' := fun m y _ => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [nT_eq_act_zero]; exact hq m _ y (γ.hasLeviComponent_levi m)
  obtain ⟨s, gd, S, hS⟩ := geo (lv β) (lv γ) (smooth_nS (smooth_ten fun i => (hσ i).1)) (irr_tw (irred_ten fun i => (hσ i).1))
    ((BlockJacquetDatum v β).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (hσ i).2)) (smooth_nS (smooth_ten fun i => (hτ i).1)) i
    ((BlockJacquetDatum v γ).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun i => (hτ i).2))
    (SubQ.trans (τ := (lv γ).jac ρ.π) ⟨A, T, fun m => a _, b, fun m => c _⟩ ⟨⊤, q', inv_top, eq.surj i fun z =>
      q0 (LinearMap.ext fun y => LinearMap.congr_fun z (Submodule.Quotient.mk y)), eq⟩)
  exact ⟨s, gd, S, fun m y => by simpa [smul_smul] using hS m y⟩
theorem step2 (hσ : ∀ i, (σ i).Good) (hτ : ∀ i, (τ i).Good) {s} (g : Gd (mu β) (mu γ) s)
    (S : (⨂[ℂ] i, (σ i).Y) ≃ₗ[ℂ] ⨂[ℂ] i, (τ i).Y) (hS : ∀ m y, S (tensorBlockRep σ (cw (lv β).gm (lv γ).gm g m) y) = tensorBlockRep τ m (S y)) :
    ∃ e : Fin β.r ≃ Fin γ.r, ∀ i k, e i = k → ∃ f : γ.B k ≃ β.B i, IsIsomorphicRep (reidx f (σ i)) (τ k) := by
  classical
  have g' : ∀ a b, β.blk (s a) = β.blk (s b) ↔ γ.blk a = γ.blk b := fun a b => by
    rw [← blk_eq (hmu β), ← blk_eq (hmu γ)]; exact g a b
  choose r hr using γ.surj
  let e := Equiv.ofBijective (fun k => β.blk (s (r k))) ⟨fun a b h => by rw [← hr a, ← hr b]; exact (g' _ _).1 h,
    fun i => by
      obtain ⟨a, rfl⟩ := β.surj i; obtain ⟨a, rfl⟩ := s.surjective a
      exact ⟨_, (g' _ _).2 (hr _)⟩⟩
  refine ⟨e.symm, fun i k h => ?_⟩
  obtain rfl : i = β.blk (s (r k)) := e.symm_apply_eq.1 h
  have m : ∀ a, γ.blk a = k ↔ β.blk (s a) = β.blk (s (r k)) := fun a => by rw [g', hr]
  let f : γ.B k ≃ β.B (β.blk (s (r k))) := s.subtypeEquiv m
  have hc : ∀ u : GLv (γ.B k) v, cw (lv β).gm (lv γ).gm g (Pi.mulSingle k u) =
      Pi.mulSingle (M := fun i => GLv (β.B i) v) (β.blk (s (r k))) (rx f u) := fun u =>
    (BlockJacquetDatum v β).emb.injective (Units.ext (Matrix.ext fun a b => by
      obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
      rw [weylConjugation_val, DB_phi_eq_levi, DB_phi_eq_levi, lev_single, lev_single]
      by_cases c : γ.blk a = k ∧ γ.blk b = k
      · rw [dif_pos c, dif_pos ⟨(m a).1 c.1, (m b).1 c.2⟩, reindexGL_val₅]; simp [f]
      · rw [dif_neg c, dif_neg fun c' => c ⟨(m a).2 c'.1, (m b).2 c'.2⟩]; simp [one_apply]))
  obtain ⟨p, p0, hp⟩ := contr hτ k
  obtain ⟨x, hx⟩ : ∃ x, p (S (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
    by_contra! z
    have : p ∘ₗ S.toLinearMap = 0 := PiTensorProduct.ext (MultilinearMap.ext z)
    exact p0 (LinearMap.ext fun y => by simpa using LinearMap.congr_fun this (S.symm y))
  refine ⟨f, repIso_of_intertwiner_ne_zero (good_reidx f (hσ _)) (hτ k)
    (T := p ∘ₗ S.toLinearMap ∘ₗ (PiTensorProduct.tprod ℂ).toLinearMap x _) (fun u y _ => ?_) fun z => hx ?_⟩
  · refine (congrArg (fun t => p (S t)) (emb_eq σ x _ (rx f u) y trivial)).trans ?_
    refine Eq.trans (congrArg p ?_) (hp u _ trivial)
    exact (congrArg (fun l => S (tensorBlockRep σ l _)) (hc u).symm).trans (hS _ _)
  · rw [← emb_self σ x]; exact LinearMap.congr_fun z _
theorem emb_cusp {x : Pt} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : ∃ (γ : Blocks n) (τ : ∀ i, Rp (GLv (γ.B i) x.v)),
    (∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) ∧ Emb (ParabolicInducedSpace γ τ 0) ρ := by
  obtain ⟨𝔤, sc, z, T, a, b, c, -⟩ := LocalHarmonicAnalysis.exists_emb ρ.π g.1 g.2
  refine ⟨𝔤.β, fun i => (AutomorphicComparison.squareIntegrableRep (𝔤.δ i)).tw (z i), fun i => ⟨good_tw (AutomorphicComparison.sq_good _) _, fun μ h c => ?_⟩, T, a,
    fun y => by rw [induced_twist_zero_eq]; exact b y, c⟩
  refine Eq.trans (coinvariantsKer_congr fun u hu => ?_) (sq_cusp _ (sc i) μ h c)
  show (‖u.val.det‖ : ℂ) ^ z i • (𝔤.δ i).π u = _
  rw [(mem_unipotentRadicalGL.1 hu).det]; simp; rfl
end AutomorphicRepresentationsGL.Red
namespace AutomorphicRepresentationsGL
theorem bernsteinZelevinsky_cuspidal_support : SupercuspidalSupportUnique := fun x n ρ β β' σ σ' g h h' s s' => by
  obtain ⟨γ, τ, hτ, e⟩ := Red.emb_cusp g
  obtain ⟨_, g1, S1, h1⟩ := Red.step1 (fun i => ⟨(h i).1, Red.cusp_of (h i).2⟩) hτ g s e
  obtain ⟨_, g2, S2, h2⟩ := Red.step1 (fun i => ⟨(h' i).1, Red.cusp_of (h' i).2⟩) hτ g s' e
  obtain ⟨e1, k1⟩ := Red.step2 (fun i => (h i).1) (fun i => (hτ i).1) g1 S1 h1
  obtain ⟨e2, k2⟩ := Red.step2 (fun i => (h' i).1) (fun i => (hτ i).1) g2 S2 h2
  refine ⟨e1.trans e2.symm, fun i => ?_⟩
  obtain ⟨f1, a, ha⟩ := k1 i _ rfl
  obtain ⟨f2, b, hb⟩ := k2 _ _ (e2.apply_symm_apply (e1 i))
  refine ⟨f2.symm.trans f1, a.trans b.symm, fun g y => b.injective ?_⟩
  have := hb (Lc.rx f2.symm g) (b.symm (a y))
  rw [Lc.reidx_pi, Lc.rx_rx_symm, b.apply_symm_apply, ← ha] at this
  exact (b.apply_symm_apply _).trans this.symm
end AutomorphicRepresentationsGL
end
end
