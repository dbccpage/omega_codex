import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.WhittakerHeredity
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.DualPairs
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open Polynomial
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ψ : AddChar (Fv F v) Circle}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def W1 [LinearOrder ι] (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ (GLv ι v) V) : Prop :=
  ∀ l l', IsGLWhittakerFunctional ψ π l → IsGLWhittakerFunctional ψ π l' → l ≠ 0 → ∃ c : ℂ, l' = c • l
def IsGenericRepresentation [LinearOrder ι] (ψ : AddChar (Fv F v) Circle) (π : Representation ℂ (GLv ι v) V) : Prop := ∃ l ≠ 0, IsGLWhittakerFunctional ψ π l
theorem w1_cusp [LinearOrder ι] (hc : Continuous ψ) (h1 : ψ ≠ 1) {σ : Rp (GLv ι v)} (g : σ.Good) (c : (glD v ι).Cusp σ.π) :
    W1 ψ σ.π ∧ IsGenericRepresentation ψ σ.π := by
  set D := glD v ι
  have := g.2.1
  obtain ⟨χ, a, b⟩ := D.exists_tw (D.cen_scalar g.1 g.2)
  have s := D.smooth_tw a g.1
  have k := D.cusp_cpt s (D.cusp_tw a c)
  obtain ⟨ip, hp⟩ := D.exists_invariantInner_of_cuspidal s (irr_tw g.2) k b
  have e : ∀ u, WhittakerFunctionals.IsUpperUnitriangular₄ u → ∀ y, tw σ.π χ u y = σ.π u y := fun u hu y => by simp [a u (gl_G0 (by simp [hu.det]))]
  refine ⟨fun l l' x y z => LocalHarmonicAnalysis.GelfandKazhdan.whittakerUniqueGL_holds v ι ψ hc h1 _ _ (D.irr_adm s (irr_tw g.2)) (irr_tw g.2) ⟨ip, hp.1, hp.2.1, hp.2.2⟩ l l'
    (fun u hu w => by rw [e u hu, x u hu]) (fun u hu w => by rw [e u hu, y u hu]) z, ?_⟩
  obtain ⟨l, l0, hl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sqInt_generic (LocalHarmonicAnalysis.casselmanCriterionGL_holds v) (mkSq _ s (irr_tw g.2) hp fun y z =>
    let ⟨C, a, b⟩ := D.coef_cpt s k (χ := 1) (fun _ _ => rfl) (ip := ip) (by convert hp using 1; ext; simp) y z
    ⟨C, a, fun g hg => b g (gl_G0 hg)⟩) hc h1
  exact ⟨l, l0, fun u hu y => (congrArg l (e u hu y).symm).trans (hl u hu y)⟩
variable {π : Representation ℂ (GLv (Fin n) v) V} {X : Representation ℂ (GLv (Fin n) v) W}
theorem IsGLWhittakerFunctional.comp {T} (e : EqOn π X ⊤ T) {l} (h : IsGLWhittakerFunctional ψ X l) : IsGLWhittakerFunctional ψ π (l ∘ₗ T) := fun u hu y => by
  simp [e u y trivial, h u hu]
variable (hc : Continuous ψ)
include hc
theorem exists_whittakerFunctional_extend_of_injective (hs : Smooth X) {T} (e : EqOn π X ⊤ T) (i : Function.Injective T) {l} (h : IsGLWhittakerFunctional ψ π l) :
    ∃ L, IsGLWhittakerFunctional ψ X L ∧ ∀ y, L (T y) = l y := by
  obtain ⟨r, hr⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have hr : ∀ z, r (T z) = z := LinearMap.congr_fun hr
  obtain ⟨L, a, b⟩ := exists_whittakerFunctional_extend_of_subrepresentation hc hs (e.map inv_top le_rfl) (l := l ∘ₗ r ∘ₗ Submodule.subtype _) (by
    rintro u hu ⟨_, y, -, rfl⟩
    exact (congrArg (fun z => l (r z)) (e u y trivial).symm).trans (by simp [hr, h u hu]))
  exact ⟨L, a, fun y => (b ⟨_, y, trivial, rfl⟩).trans (by simp [hr])⟩
theorem W1.inj (hs : Smooth X) {T} (e : EqOn π X ⊤ T) (i : Function.Injective T) (h : W1 ψ X) : W1 ψ π := fun l l' a b c => by
  obtain ⟨L, x, y⟩ := exists_whittakerFunctional_extend_of_injective hc hs e i a
  obtain ⟨L', x', y'⟩ := exists_whittakerFunctional_extend_of_injective hc hs e i b
  obtain ⟨k, rfl⟩ := h L L' x x' fun z => c (LinearMap.ext fun w => by rw [← y, z]; rfl)
  exact ⟨k, LinearMap.ext fun w => by rw [← y']; simp [y]⟩
theorem IsGenericRepresentation.generic_of_generic_subquotient (hs : Smooth X) (s : SubQ X π) (h : IsGenericRepresentation ψ π) : IsGenericRepresentation ψ X := by
  obtain ⟨A, T, a, b, c⟩ := s
  obtain ⟨l, l0, hl⟩ := h
  obtain ⟨L, x, y⟩ := exists_whittakerFunctional_extend_of_subrepresentation hc hs a (hl.comp (c.sub a))
  refine ⟨L, fun z => l0 (LinearMap.ext fun w => ?_), x⟩
  obtain ⟨w, hw, rfl⟩ := b.ge (Submodule.mem_top (x := w))
  exact (y ⟨w, hw⟩).symm.trans (by simp [z])
theorem gen_uniq (hs : Smooth X) (h : W1 ψ X) {a b : Rp (GLv (Fin n) v)} (ga : a.Good) (gb : b.Good) (na : IsGenericRepresentation ψ a.π) (nb : IsGenericRepresentation ψ b.π)
    {T T'} (e : EqOn a.π X ⊤ T) (e' : EqOn b.π X ⊤ T') (i : Function.Injective T) (i' : Function.Injective T') : AutomorphicRepresentationsGL.IsIsomorphicRep a b := by
  refine iso_of_embeddings_of_no_retraction ga gb e e' i i' fun R hR => ?_
  obtain ⟨l, l0, hl⟩ := na
  obtain ⟨l', l0', hl'⟩ := nb
  have mA : ∀ z ∈ LinearMap.range T ⊔ LinearMap.range T', ∃ y y', T y + T' y' = z := fun z hz => by
    obtain ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, h⟩ := Submodule.mem_sup.1 hz; exact ⟨y, y', h⟩
  have mB : ∀ y y', T y + T' y' ∈ LinearMap.range T ⊔ LinearMap.range T' := fun y y' => Submodule.add_mem_sup ⟨y, rfl⟩ ⟨y', rfl⟩
  obtain ⟨L, x, y⟩ := exists_whittakerFunctional_extend_of_subrepresentation hc hs (A := LinearMap.range T ⊔ LinearMap.range T') (fun g z hz => by
    obtain ⟨y, y', rfl⟩ := mA z hz; rw [map_add, ← e g y trivial, ← e' g y' trivial]; exact mB _ _)
    (l := l ∘ₗ R ∘ₗ Submodule.subtype _) fun u hu z => by
      obtain ⟨y, y', h⟩ := mA z.1 z.2
      show l (R (X u z.1)) = _ * l (R z.1)
      rw [← h, map_add, ← e u y trivial, ← e' u y' trivial, hR, hR, hl u hu]
  have y : ∀ w w', L (T w + T' w') = l w := fun w w' => (y ⟨_, mB w w'⟩).trans (congrArg l (hR w w'))
  obtain ⟨L', x', y'⟩ := exists_whittakerFunctional_extend_of_injective hc hs e' i' hl'
  obtain ⟨k, rfl⟩ := h L L' x x' fun z => l0 (LinearMap.ext fun w => by rw [← y w 0, z]; rfl)
  exact l0' (LinearMap.ext fun w => by simpa [← y', -mul_eq_zero] using congrArg (k * ·) (y 0 w))
omit hc
theorem gen_sq (ha : Admis X) (h : IsGenericRepresentation ψ X) : ∃ ρ : Rp (GLv (Fin n) v), ρ.Good ∧ IsGenericRepresentation ψ ρ.π ∧ SubQ X ρ.π := by
  obtain ⟨l, l0, hl⟩ := h
  let K : Submodule ℂ W := ⨅ g, LinearMap.ker (l ∘ₗ X g)
  have mK : ∀ y, y ∈ K ↔ ∀ g, l (X g y) = 0 := by simp [K]
  have iK : Inv X K := fun g y hy => (mK _).2 fun h => by rw [← pi_mul]; exact (mK _).1 hy _
  have : Nontrivial (W ⧸ K) := Submodule.Quotient.nontrivial_iff.2 fun z =>
    l0 (LinearMap.ext fun y => by simpa using (mK y).1 (z.ge trivial) 1)
  obtain ⟨ρ, g, T, a, b, -⟩ := sub_irr ((glD v _).admissible_of_subquotient ha (subquotient_quotient iK)) inv_top top_ne_bot
  let l' := K.liftQ l fun y hy => by simpa using (mK y).1 hy 1
  refine ⟨ρ, g, ⟨l' ∘ₗ T, fun z => ?_, IsGLWhittakerFunctional.comp a fun u hu y => ?_⟩, (subquotient_quotient iK).trans (a.subquotient_of_injective b)⟩
  · obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    obtain ⟨w, hw⟩ := K.mkQ_surjective (T y)
    refine hy (b (hw.symm.trans (((Submodule.Quotient.mk_eq_zero _).2 ((mK w).2 fun h => ?_)).trans (map_zero T).symm)))
    have := LinearMap.congr_fun z (ρ.π h y)
    rwa [LinearMap.comp_apply, a h y trivial, ← hw] at this
  · obtain ⟨y, rfl⟩ := K.mkQ_surjective y
    exact hl u hu y
def IsCentralExponent (ρ : Rp (GLv ι v)) (e : ℝ) : Prop := ∀ z : ℤ, ∃ ω : ℂ, (∀ y, ρ.π (tG v fun _ => z) y = ω • y) ∧ ‖ω‖ = qv v ^ (-(z * e))
theorem exists_isCentralExponent {ρ : Rp (GLv ι v)} (g : ρ.Good) : ∃ e, IsCentralExponent ρ e := by
  have : ∀ z : ℤ, ∃ ω : ℂ, ∀ y, ρ.π (tG v fun _ => z) y = ω • y := fun z => by
    obtain ⟨c, h⟩ := (glD v ι).cen_scalar g.1 g.2 (fun _ => z) trivial fun _ _ _ => rfl
    rw [show (glD v ι).t _ = tG v _ from (glD v ι).φ_t trivial] at h
    exact ⟨c, fun y => by simp [h]⟩
  choose ω hω using this
  obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
  have add : ∀ a b, ω (a + b) = ω a * ω b := fun a b => smul_left_injective ℂ hy (by
    simp only [← hω, mul_smul, ← pi_mul, ← tG_map_add]; rfl)
  have ne : ∀ a, ω a ≠ 0 := fun a z => hy (pi_eq_zero.1 (by rw [hω, z, zero_smul]))
  have z0 : ω 0 = 1 := (mul_eq_left₀ (ne 0)).1 (by rw [← add, add_zero])
  refine ⟨-Real.logb (qv v) ‖ω 1‖, fun z => ⟨ω z, hω z, ?_⟩⟩
  have : ω z = ω 1 ^ z := by
    induction z using Int.induction_on with
    | zero => simp [z0]
    | succ k ih => rw [add, ih, zpow_add_one₀ (ne 1)]
    | pred k ih => rw [zpow_sub_one₀ (ne 1), ← ih, eq_mul_inv_iff_mul_eq₀ (ne 1), ← add, sub_add_cancel]
  rw [mul_neg, neg_neg, mul_comm, Real.rpow_mul (residueCard_pos₃ v).le, Real.rpow_logb (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' (norm_pos_iff.2 (ne 1)),
    this, norm_zpow, Real.rpow_intCast]
theorem norm_det_scalar_torusElement (z : ℤ) : ‖(tG v fun _ : ι => z).val.det‖ = qv v ^ (-(z * Fintype.card ι : ℝ)) := by
  rw [uniformizerTorus_val, det_diagonal, norm_prod, Finset.prod_const, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (residueCard_pos₃ v).le]; simp
theorem IsCentralExponent.tw {ρ : Rp (GLv ι v)} {e} (h : IsCentralExponent ρ e) (t : ℝ) : IsCentralExponent (ρ.tw t) (e + Fintype.card ι * t) := fun z => by
  obtain ⟨ω, a, b⟩ := h z
  refine ⟨(‖(tG v fun _ : ι => z).val.det‖ : ℂ) ^ (t : ℂ) * ω, fun y => by rw [mul_smul, ← a]; rfl, ?_⟩
  rw [norm_mul, b, ← Complex.ofReal_cpow (norm_nonneg _), norm_det_scalar_torusElement, ← Real.rpow_mul (residueCard_pos₃ v).le, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _), ← Real.rpow_add (residueCard_pos₃ v)]
  congr 1; ring
theorem IsCentralExponent.iso {ρ ρ' : Rp (GLv ι v)} {e} (h : IsCentralExponent ρ e) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → IsCentralExponent ρ' e := fun ⟨T, hT⟩ z =>
  let ⟨ω, a, b⟩ := h z
  ⟨ω, fun y => by obtain ⟨y, rfl⟩ := T.surjective y; rw [← hT, a, map_smul], b⟩
theorem IsCentralExponent.rx {ρ : Rp (GLv ι v)} {e} (h : IsCentralExponent ρ e) (f : ι' ≃ ι) : IsCentralExponent (AutomorphicRepresentationsGL.reidx f ρ) e := fun z =>
  let ⟨ω, a, b⟩ := h z
  ⟨ω, fun y => Eq.trans (congrArg (ρ.π · y) (Units.ext (Matrix.ext fun a b => by simp [reindexGL_val₅, uniformizerTorus_val, diagonal_apply]))) (a y), b⟩
theorem IsCentralExponent.dual {ρ ρ' : Rp (GLv ι v)} {e} (h : IsCentralExponent ρ e) (g : ρ'.Good) : AutomorphicRepresentationsGL.IsDual ρ ρ' → IsCentralExponent ρ' (-e) := fun ⟨B, b0, hB⟩ z => by
  obtain ⟨e', h'⟩ := exists_isCentralExponent g
  obtain ⟨ω, a, b⟩ := h z
  obtain ⟨ω', a', -⟩ := h' z
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 b0
  obtain ⟨y', hy'⟩ := DFunLike.ne_iff.1 hy
  have := hB (tG v fun _ => z) y y'
  simp only [a, a', map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc] at this
  have := congrArg norm ((mul_eq_right₀ hy').1 this)
  rw [norm_mul, b, norm_one] at this
  exact ⟨ω', a', by rw [eq_inv_of_mul_eq_one_left this, ← Real.rpow_neg (residueCard_pos₃ v).le]; simp⟩
theorem exists_torus_scalar_normalizedTensor {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} {κ : Fin β.r → ℝ} (h : ∀ i, IsCentralExponent (σ i) (Fintype.card (β.B i) * κ i))
    {y : Fin n → ℤ} (hy : ∀ a b, β.blk a = β.blk b → y a = y b) : ∃ c : ℂ, (∀ w, nT σ ((BlockJacquetDatum v β).t y) w = c • w) ∧
      ‖c‖ = qv v ^ (-(SS' 0 (mu β) 0 y : ℝ) / 2 - ∑ a, y a * κ (β.blk a)) := by
  choose r hr using β.surj
  choose ω a b using fun i => h i (y (r i))
  have e : ∀ i, (BlockJacquetDatum v β).t y i = tG v fun _ => y (r i) := fun i => Units.ext (Matrix.ext fun a b => by
    rw [← lev_val, ← DB_phi_eq_levi, (BlockJacquetDatum v β).φ_t trivial, uniformizerTorus_val, uniformizerTorus_val]
    simp [diagonal_apply, Subtype.ext_iff, hy a.1 (r i) (a.2.trans (hr i).symm)])
  refine ⟨(dl (BlockJacquetDatum v β) 0 (mu β) ((BlockJacquetDatum v β).t y) : ℂ)⁻¹ * ∏ i, ω i, fun w => ?_, ?_⟩
  · rw [tw_apply, tensorBlockRep_apply, show (fun i => (σ i).π ((BlockJacquetDatum v β).t y i)) = fun i => ω i • LinearMap.id from
      funext fun i => LinearMap.ext fun w => by rw [e, a]; rfl, AutomorphicRepresentationsGL.Lc.map_smul', PiTensorProduct.map_id, mul_smul]; simp
  · rw [norm_mul, norm_inv, leviModulus_eq_leviHalfSumRealCharacter, leviHalfSumRealCharacter, realCharacter_torus_eq_rpow _ _ ((lv β).gm.all y) ((lv β).cen.2 fun a b e => hy a b ((blk_eq (hmu β) _ _).1 e)),
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _), norm_prod, ← Real.rpow_neg (residueCard_pos₃ v).le]
    simp only [b, ← Real.rpow_sum_of_pos (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
    congr 1
    rw [← Fintype.sum_fiberwise β.blk, sub_eq_add_neg, neg_div, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun (a : β.B i) _ => show (y a.1 : ℝ) * κ (β.blk a.1) = y (r i) * κ i by
      rw [hy a.1 (r i) (a.2.trans (hr i).symm), a.2]]
    simp; ring
end
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open Polynomial
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {β : Blocks n} {m : Fin β.r → ℕ}
  {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o : Fin γ.r ≃ Σ i, Fin (β' i).r}
  {f : ∀ k, γ.B k ≃ (β' (o k).1).B (o k).2} {σ : ∀ i j, Rp (GLv ((β' i).B j) v)}
theorem pairSum_key {μ l x : Fin n → ℤ} (h : ∀ a b, l a = l b → μ a = μ b) (hx : ∀ a b, μ a = μ b → x a = x b) :
    SS' 0 μ 0 x + SS' 0 l 0 x = 2 * SS' 0 μ l x := by
  have : ∀ g : Fin n → Fin n → ℤ, (∀ a b, g a b + g b a = 0) → ∑ a, ∑ b, g a b = 0 := fun g hg => by
    have : ∑ a, ∑ b, g a b + ∑ a, ∑ b, g a b = 0 := by
      nth_rewrite 2 [Finset.sum_comm]; simp [← Finset.sum_add_distrib, hg]
    omega
  rw [← sub_eq_zero]
  simp only [SS', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine this _ fun a b => ?_
  have := h a b; have := hx a b
  simp only [Pi.zero_apply, le_refl, true_and, and_true]
  split_ifs <;> omega
theorem iso_of_polynomial_mem_coinvariantKernel {G W Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] {X : Representation ℂ G W} (hs : Smooth X) {U : Subgroup G} (hU : Jac.IsExhaustedByCompactSubgroups U) {a b : Rp G}
    (ga : a.Good) (gb : b.Good) {T T'} (e : EqOn a.π X ⊤ T) (e' : EqOn b.π X ⊤ T') (i : Function.Injective T)
    (i' : Function.Injective T') {q : a.Y →ₗ[ℂ] Z} {q' : b.Y →ₗ[ℂ] Z} (q0 : q ≠ 0) (sj : Function.Surjective q')
    (qU : ∀ u ∈ U, ∀ y, q (a.π u y) = q y) {t l} (qt : ∀ y, q (a.π t y) = l • q y) {p : ℂ[X]} (p1 : p.eval l ≠ 0)
    (p2 : ∀ y y', q y + q' y' = 0 → aeval (X t) p (T y + T' y') ∈ cv X U) : AutomorphicRepresentationsGL.IsIsomorphicRep a b := by
  refine iso_of_embeddings_of_no_retraction ga gb e e' i i' fun r hr => q0 (LinearMap.ext fun y => ?_)
  obtain ⟨y', hy'⟩ := sj (-q y)
  have pw : ∀ (k : ℕ), (X t ^ k) (T y + T' y') = T ((a.π t ^ k) y) + T' ((b.π t ^ k) y') ∧ q ((a.π t ^ k) y) = l ^ k • q y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', e _ _ trivial, e' _ _ trivial, qt, ih.2, ← map_add, ← ih.1, smul_smul]
  have k := hU.kill hs (A := LinearMap.range T ⊔ LinearMap.range T')
    (fun u _ z hz => by
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      exact Submodule.mem_sup.2 ⟨_, ⟨a.π u y, rfl⟩, _, ⟨b.π u y', rfl⟩, by simp [e _ _ trivial, e' _ _ trivial]⟩) (q ∘ₗ r)
    (fun u hu z hz => by
      obtain ⟨_, ⟨y, rfl⟩, _, ⟨y', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
      simp only [LinearMap.comp_apply, map_add (X u), ← e _ _ trivial, ← e' _ _ trivial, hr, qU u hu]) (by
      rw [aeval_eq_sum_range, LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun k _ => by
        rw [LinearMap.smul_apply, (pw k).1]
        exact Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩)) (p2 y y' (by simp [hy']))
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, (pw _).1, LinearMap.comp_apply, hr,
    (pw _).2, smul_smul, ← Finset.sum_smul, ← eval_eq_sum_range] at k
  exact (smul_eq_zero.1 k).resolve_left p1
variable (R : Ref e β' γ o f) (hr : β.r = 2)
    (gσ : ∀ i j, (σ i j).Good ∧ AutomorphicRepresentationsGL.SCusp (σ i j)) (κ : ∀ i, Fin (β' i).r → ℝ) (hκ : ∀ i j, IsCentralExponent (σ i j) (Fintype.card ((β' i).B j) * κ i j))
    (K : ℝ) (hK : ∀ i j, (i.val = 0 → κ i j = K) ∧ (i.val ≠ 0 → κ i j < K))
include R hr gσ hκ hK
theorem Ref.poly {x : Fin n → ℤ} (ex : ∀ a, x a = if (β.blk a).val = 0 then 1 else 0) : ∃ (l0 : ℂ) (p : ℂ[X]),
    (∀ w, nT (fl f σ) ((BlockJacquetDatum v γ).t x) w = l0 • w) ∧ p.eval l0 ≠ 0 ∧ ∀ φ : ParabolicInducedSpace γ (fl f σ) 0, (∀ q ∈ PB v β, φ.1 q = 0) →
      aeval (BlockInducedRepresentation (fl f σ) ((glD v _).t x)) p φ ∈ cv (BlockInducedRepresentation (fl f σ)) ((glD v _).U (mu β)) := by
  set D := glD v (Fin n)
  have g' : ∀ k, (fl f σ k).Good := fun k => good_reidx _ (gσ _ _).1
  have c' : ∀ k, D.r = D.r → (glD v _).Cusp (fl f σ k).π := fun k _ μ _ c =>
    (congrArg (cv _) (congrArg (unipotentRadicalGL · _) (by ext; simp))).trans ((cv_reidx_radGL (f k) _ (μ ∘ (f k).symm)).trans
      (cusp_of (gσ _ _).2 _ trivial fun z => c fun a b _ => by simpa using z (f k a) (f k b) trivial))
  have hx : ∀ a b, β.blk a = β.blk b → x a = x b := fun a b e => by simp only [ex, e]
  have rf : ∀ a b, γ.blk a = γ.blk b → β.blk a = β.blk b := fun a b e => by rw [← R.o1, ← R.o1, e]
  have lt : ∀ a b, β.blk a < β.blk b → γ.blk a < γ.blk b := fun a b e => (R.h2 _ _).2 (.inl (by rwa [R.o1, R.o1]))
  let κ' : Fin γ.r → ℝ := fun k => κ (o k).1 (o k).2
  have hκ' : ∀ k, IsCentralExponent (fl f σ k) (Fintype.card (γ.B k) * κ' k) := fun k => Fintype.card_congr (f k) ▸ (hκ _ _).rx _
  obtain ⟨l0, a0, b0⟩ := exists_torus_scalar_normalizedTensor hκ' (y := x) fun a b e => hx a b (rf a b e)
  obtain ⟨p, p1, p2⟩ := exists_polynomial_leviInduced_mem_coinvariantKernel (lv (v := v) γ) (smooth_nS (smooth_ten g') : Smooth (nT (fl f σ)))
    ((BlockJacquetDatum v γ).cusp_tw (fun _ => dl_inv_eq_one_of_mem_G0) (cusp_ten_of_cusp fun k => c' k rfl)) (μ' := mu β)
    (fun u hu => mem_unipotentRadicalGL.2 fun a b l => mem_unipotentRadicalGL.1 hu a b ((hmu β _ _).1 (not_lt.1 fun k => ((hmu γ _ _).2 l).not_gt (lt _ _ k))))
    (fun u hu => (mem_blockParabolic_iff₂ β).2 fun a b l => (mem_blockParabolic_iff₂ γ).1 hu a b (lt _ _ l)) (x := x)
    (fun a b e => hx a b ((blk_eq (hmu β) _ _).1 e)) l0 fun s fine _ hs => by
      obtain ⟨c, a1, b1⟩ := exists_torus_scalar_normalizedTensor hκ' (y := x ∘ s.symm) fun a b e => hx _ _ ((blk_eq (hmu β) _ _).1
        (fine _ _ rfl (by simp [mu, e])))
      refine ⟨c, a1, fun z => hs ((mem_blockParabolic_iff₂ β).2 fun a b l => ?_)⟩
      have z := congrArg norm z
      have k1 := pairSum_key (μ := mu β) (l := mu γ ∘ s) (x := x) (fun a b => fine a b rfl) fun a b e => hx a b ((blk_eq (hmu β) _ _).1 e)
      have k2 : SS' 0 (mu γ) 0 x = SS' 0 (mu β) 0 x := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        have := hx a b; have := lt a b; have := lt b a
        simp only [mu, Pi.zero_apply, le_refl, and_true, Fin.lt_def, Fin.ext_iff] at *
        split_ifs <;> omega
      have k3 := leviRootSum_comp_perm (ν := 0) (μ := mu γ) (s := s) (fun _ => rfl) (x ∘ s.symm)
      rw [show (x ∘ s.symm) ∘ s = x by ext; simp] at k3
      rw [norm_mul, norm_div, b0, b1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _),
        Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ v).le _), ← Real.rpow_sub (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v),
        Real.rpow_right_inj (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne', ← k3, k2, ← Equiv.sum_comp s] at z
      have k1 := congrArg (Int.cast (R := ℝ)) k1
      push_cast at k1
      have z2 : ∑ a, (x a : ℝ) * (κ' (γ.blk a) - κ' (γ.blk (s a))) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]; simp only [Function.comp, Equiv.symm_apply_apply] at z; linarith
      have le : ∀ k, κ' k ≤ K := fun k => by
        by_cases c : (o k).1.val = 0
        exacts [((hK _ _).1 c).le, ((hK _ _).2 c).le]
      have b0 : (β.blk b).val = 0 := by have := (β.blk a).2; have : (β.blk b).val < (β.blk a).val := l; omega
      have := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => by
        simp only [ex]; split_ifs with c
        · simpa [κ', (hK _ _).1 (R.o1 a ▸ c)] using le _
        · simp).1 z2 b (Finset.mem_univ _)
      rw [(monomial_weylElement s).2, if_neg]
      rintro rfl
      simp only [ex, b0, if_true, Equiv.apply_symm_apply, κ', (hK _ _).1 (R.o1 _ ▸ b0), Int.cast_one, one_mul] at this
      have := (hK _ (o (γ.blk a)).2).2 (by rw [R.o1]; have : (β.blk (s.symm a)).val < (β.blk a).val := l; omega)
      linarith
  have key : ∀ P, leviInductionSpace γ.levi (D.U (mu γ)) (nT (fl f σ)) = P → ∀ hP : IsRightInvariantSpace P, ∀ φ : P, (∀ q ∈ PB v β, φ.1 q = 0) →
      aeval (hP.rep (D.t x)) p φ ∈ cv hP.rep (D.U (mu β)) := by rintro _ rfl _; exact p2
  exact ⟨l0, p, a0, p1, key _ (ind_eq _) _⟩
theorem Ref.isomorphic_of_embed_induced {π : ∀ i, Rp (GLv (β.B i) v)} (hπ : ∀ i, (π i).Good)
    (h : ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (AutomorphicRepresentationsGL.reidx (e i).toEquiv (π i))) {a b : Rp (GLv (Fin n) v)} (ga : a.Good) (gb : b.Good)
    (ea : Emb (ParabolicInducedSpace β π 0) a) (eb : Emb (ParabolicInducedSpace β π 0) b) : AutomorphicRepresentationsGL.IsIsomorphicRep a b := by
  obtain ⟨Q, Q0, hQ⟩ := R.stage σ hπ h
  obtain ⟨S, eS, sS, iS⟩ := R.le hπ Q0 hQ
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 ea
  obtain ⟨T', t1', t2'⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 eb
  let x : Fin n → ℤ := fun a => if (β.blk a).val = 0 then 1 else 0
  obtain ⟨l0, p, a0, p1, p2⟩ := R.poly hr gσ κ hκ K hK (x := x) fun _ => rfl
  let ev : ParabolicInducedSpace β π 0 →ₗ[ℂ] _ := LinearMap.proj (1 : GLv (Fin n) v) ∘ₗ Submodule.subtype _
  have e1 : ∀ l p φ, β.HasLeviComponent l p → ev (BlockInducedRepresentation π p φ) = act β π 0 l (ev φ) := fun l p φ h =>
    (congrArg φ.1 ((one_mul p).trans (mul_one p).symm)).trans ((mem_I.1 φ.2).2 l p 1 h)
  have nz : ∀ {a : Rp (GLv (Fin n) v)} {T}, a.Good → EqOn a.π (BlockInducedRepresentation π) ⊤ T → Function.Injective T → ev ∘ₗ T ≠ 0 := fun {a T} g t i z => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    refine hy (i ((Subtype.ext (funext fun g => ?_)).trans (map_zero T).symm))
    have := LinearMap.congr_fun z (a.π g y)
    rw [LinearMap.comp_apply, t g y trivial] at this
    exact (congrArg (T y).1 (one_mul g).symm).trans this
  have sj := EqOn.surj (π := b.π.comp β.levi) (τ := nT π) (T := ev ∘ₗ T') (fun l y _ =>
    (congrArg ev (t1' _ y trivial)).trans ((e1 l _ _ (β.hasLeviComponent_levi l)).trans (nT_eq_act_zero _ _ _).symm)) (irr_tw (irred_ten hπ)) (nz gb t1' t2')
  obtain ⟨l1, a1⟩ := (BlockJacquetDatum v β).cen_scalar (smooth_nS (smooth_ten hπ) : Smooth (nT π)) (irr_tw (irred_ten hπ)) x trivial
    ((lv β).cen.2 fun a b e => by simp only [x, (blk_eq (hmu β) _ _).1 e])
  have iβ : β.HasLeviComponent ((BlockJacquetDatum v β).t x) ((glD v _).t x) := by rw [← (lv (v := v) β).t x]; exact β.hasLeviComponent_levi _
  have iγ : γ.HasLeviComponent ((BlockJacquetDatum v γ).t x) ((glD v _).t x) := by rw [← (lv (v := v) γ).t x]; exact γ.hasLeviComponent_levi _
  have a1 : ∀ w, act β π 0 ((BlockJacquetDatum v β).t x) w = l1 • w := fun w => (nT_eq_act_zero _ _ _).symm.trans (LinearMap.congr_fun a1 w)
  obtain rfl : l1 = l0 := by
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 Q0
    have := hQ _ _ _ iγ iβ y
    rw [← nT_eq_act_zero (fl f σ), a0, a1, map_smul] at this
    exact smul_left_injective ℂ hy this
  refine iso_of_polynomial_mem_coinvariantKernel (X := BlockInducedRepresentation (fl f σ)) smooth_induced_rep ((glD v _).exh (μ := mu β) trivial) ga gb (T := S ∘ₗ T) (T' := S ∘ₗ T')
    (fun g y _ => (congrArg S (t1 g y trivial)).trans (sS g _ trivial)) (fun g y _ => (congrArg S (t1' g y trivial)).trans (sS g _ trivial))
    (iS.comp t2) (iS.comp t2') (nz ga t1 t2) (fun y => let ⟨z, _, h⟩ := sj.ge (Submodule.mem_top (x := y)); ⟨z, h⟩)
    (fun u hu y => (congrArg ev (t1 u y trivial)).trans ((e1 _ _ _ (Blocks.hasLeviComponent_one_iff.2 hu)).trans (act_one _ _ _ _)))
    (fun y => (congrArg ev (t1 _ y trivial)).trans ((e1 _ _ _ iβ).trans (a1 _))) p1 fun y y' h => p2 _ fun q hq => ?_
  have := (mem_I.1 (T y + T' y').2).2 _ q 1 (diagonalBlocks_leviComponent ⟨q, hq⟩)
  rw [mul_one, show (T y + T' y').1 1 = 0 from h, map_zero] at this
  exact (congrArg (·.1 q) (map_add S _ _).symm).trans ((eS _ q).trans (by rw [this, map_zero]))
end
variable {x : WeilDeligneTheory.Pt} {n : ℕ}
def two (c : Fin n) (h : 1 ≤ (c : ℕ)) : Blocks n :=
  ⟨2, fun a => if (a : ℕ) < c then 0 else 1, fun a b l => by
    have : (a : ℕ) ≤ b := l
    simp only; split_ifs <;> first | rfl | omega | simp, fun i => by
    fin_cases i
    exacts [⟨⟨0, c.pos⟩, if_pos h⟩, ⟨c, if_neg (lt_irrefl _)⟩]⟩
theorem ex_emb {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {c : Fin n} (h : 1 ≤ (c : ℕ)) {l} (H : Ex ρ.π c l) :
    ∃ α : ∀ i, Rp (GLv ((two c h).B i) x.v), (∀ i, (α i).Good) ∧ Emb (ParabolicInducedSpace (two c h) α 0) ρ ∧
      Fintype.card ((two c h).B (0 : Fin 2)) = c ∧ ∀ e, IsCentralExponent (α (0 : Fin 2)) e → ‖l‖ = qv x.v ^ (-(e + c * (n - c : ℝ) / 2)) := by
  obtain ⟨q0, h0, h1, h2⟩ := H
  set β := two c h
  have hb : ∀ a b, β.blk a ≤ β.blk b ↔ om n c b ≤ om n c a := fun a b => by
    simp only [β, two, om]; split_ifs <;> simp
  obtain ⟨α, gα, q, qs, hq, hk⟩ := fac g (β := β) h0 fun u hu => h1 u (rad_blk (v := x.v) hb ▸ Blocks.hasLeviComponent_one_iff.1 hu)
  have := (irred_ten gα).1
  obtain ⟨y, hy⟩ := exists_ne (0 : ⨂[ℂ] i, (α i).Y)
  obtain ⟨y, rfl⟩ := qs y
  have c0 : (Finset.univ.filter fun a => β.blk a = (0 : Fin 2)).card = c := by
    rw [show Finset.univ.filter (fun a => β.blk a = (0 : Fin 2)) = Finset.Iio c from by ext; simp [β, two], Fin.card_Iio]
  have c1 : Fintype.card (β.B (0 : Fin 2)) = c := (Fintype.card_subtype _).trans c0
  refine ⟨α, gα, (emb_fr g).2 ⟨q, fun z => hy (LinearMap.congr_fun z y), hq⟩, c1, fun e he => ?_⟩
  obtain ⟨ω, a, b⟩ := he 1
  have et : β.levi (Pi.mulSingle (0 : Fin 2) (tG x.v fun _ => 1)) = tμ n x.v (om n c) := Units.ext (Matrix.ext fun a b => by
    rw [lev_single]
    by_cases e : a = b
    · subst e; by_cases k : a < c <;> simp [β, two, uniformizerTorus_val, tμ, diagonalGL_val, om, k]
    · split_ifs <;> simp [uniformizerTorus_val, tμ, diagonalGL_val, e])
  have k := hk (ρ.π (tμ n x.v (om n c)) y - l • y) fun L => by
    have : β.levi L * tμ n x.v (om n c) = tμ n x.v (om n c) * β.levi L := by
      have := (glD x.v _).t_comm (μ := om n c) trivial (g := β.levi L) (mem_weightLeviGL.2 fun a b e =>
        mem_weightLeviGL.1 ((lv β).mem L) a b fun z => e ((blk_eq hb _ _).2 ((blk_eq (hmu β) _ _).1 z)))
      rw [show (glD x.v _).t (om n c) = tμ n x.v (om n c) from ((glD x.v _).φ_t (μ := om n c) trivial).trans (Units.ext rfl)] at this
      exact this.symm
    rw [map_sub, map_sub, ← pi_mul, this, pi_mul, h2]; simp
  have r : ∀ w, res (tensorBlockRep α) (0 : Fin 2) (tG x.v fun _ => 1) w = ω • w := fun w => by
    induction w using PiTensorProduct.induction_on with
    | smul_tprod t w => rw [map_smul, ← emb_self α w (0 : Fin 2), ← emb_eq α w _ _ _ trivial, a, map_smul, smul_comm]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
  rw [map_sub, ← et, hq _ _ _ (β.hasLeviComponent_levi _), act_single, r, map_smul, smul_smul, sub_eq_zero] at k
  have rh : β.rho (0 : Fin 2) = (((n - c : ℝ) / 2 : ℝ) : ℂ) := by
    rw [Blocks.rho, show Finset.univ.filter (fun a => (0 : Fin 2) < β.blk a) = Finset.Ici c from by
      ext a; by_cases k : (a : ℕ) < c <;> simp only [β, two, k, Finset.mem_filter, Finset.mem_univ, Finset.mem_Ici, Fin.le_def] <;> simp <;> omega, Fin.card_Ici]
    simp [c.2.le]
  rw [← smul_left_injective ℂ hy k, norm_mul, b, rh, ← Complex.ofReal_cpow (norm_nonneg _), norm_det_scalar_torusElement, c1, ← Real.rpow_mul (residueCard_pos₃ _).le,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (residueCard_pos₃ _).le _), ← Real.rpow_add (residueCard_pos₃ _)]
  congr 1; push_cast; ring
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {r : RecFun x}
structure Rc (x : Pt) (r : RecFun x) : Prop where
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι → ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
  twr : ∀ ι [Fintype ι] [DecidableEq ι] ρ (t : ℝ), Rp.Good ρ → r ι (ρ.tw t) = shift t (r ι ρ)
  dual : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → IsDual ρ ρ' → r ι ρ' = dualP (r ι ρ)
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  lang : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ) ρ,
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    Rp.Good ρ → Quo (ParabolicInducedSpace β π 0) ρ → r _ ρ = ∑ i, {a i}
theorem parameter_unramifiedTwist_eq_shift (W : WeilGroupTheorems) (h : ∀ ι [Fintype ι] [DecidableEq ι] ρ (χ : x.Kˣ →* ℂˣ), Rp.Good ρ → Continuous χ →
    r ι (AutomorphicRepresentationsGL.twC ρ (χ.comp GeneralLinearGroup.det)) = tenP (r ι ρ) (parameterOfQuasicharacter x χ)) (ι) [Fintype ι] [DecidableEq ι] (ρ) (t : ℝ)
    (g : Rp.Good ρ) : r ι (ρ.tw t) = shift t (r ι ρ) := by
  rw [tw_eq, h ι ρ _ g (E.continuous_normQuasicharacter t), ← twistParameter_real_eq_shift, ← tenP_normCharacter_eq_twist, parameterOfQuasicharacter, ← one_mul (E.om x t), E.character_mul_normQuasicharacter W.rc, chQ_one_eq_triv, mul_comm]
theorem rc_of (W : WeilGroupTheorems) (R : AutomorphicRepresentationsGL.IsRec x r) : Rc x r :=
  ⟨R.iso, R.inj, R.dim, R.surj, parameter_unramifiedTwist_eq_shift W R.tw, R.dual, R.sc, R.seg, R.lang⟩
theorem rc_of' (W : WeilGroupTheorems) (R : AutomorphicRepresentationsGL.IsRec' x r) : Rc x r :=
  ⟨R.iso, R.inj, R.dim, R.surj, parameter_unramifiedTwist_eq_shift W R.tw, R.dual, R.sc, R.seg, R.lang⟩
theorem Rc.reciprocity_eq_of_iso (P : Rc x r) {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : r ι ρ = r ι ρ' :=
  P.iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : AutomorphicRepresentationsGL.Lc.rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem Rc.rx (P : Rc x r) (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : r ι' (reidx e ρ) = r ι ρ :=
  (P.iso ι ι' e ρ _ h AutomorphicRepresentationsGL.Lc.RIso.refl).symm
def Dat (r : RecFun x) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (L : List (Par x)) : Prop :=
  (∀ i, (π i).Good) ∧ List.ofFn (fun i => r _ (π i)) = L
def InducedParameterRelation (r : RecFun x) (q : ∀ {n} (β : Blocks n), (∀ i, Rp (GLv (β.B i) x.v)) → Rp (GLv (Fin n) x.v) → Prop) (φ : Par x) (L : List (Par x)) : Prop :=
  ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (β : Blocks n) (π : _), ρ.Good ∧ r _ ρ = φ ∧ Dat r β π L ∧ q β π ρ
abbrev EmbedsInInducedParameters (r : RecFun x) : Par x → List (Par x) → Prop := InducedParameterRelation r fun β π ρ => Emb (ParabolicInducedSpace β π 0) ρ
abbrev SubquotientOfInducedParameters (r : RecFun x) : Par x → List (Par x) → Prop := InducedParameterRelation r fun β π ρ => AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ
theorem EmbedsInInducedParameters.sq {φ : Par x} {L} : EmbedsInInducedParameters r φ L → SubquotientOfInducedParameters r φ L := fun ⟨n, ρ, β, π, a, b, c, d⟩ => ⟨n, ρ, β, π, a, b, c, d.subquotient_of_embedding⟩
theorem emb_le {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} {ρ : Rp H} : EmbedsEquivariantly₂ P P' → Emb P ρ → Emb P' ρ :=
  fun ⟨S, a, b, c⟩ ⟨T, d, e, f⟩ => ⟨S ∘ₗ T, (injective_iff_map_eq_zero _).2 fun y h => d ((b _ (e y) h).trans (map_zero T).symm),
    fun y => a _ (e y), fun g y => by simp [f, c]⟩
theorem le_of {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} (h : IsRightInvariantSpace P) (h' : IsRightInvariantSpace P') :
    EmbedsEquivariantly₂ P P' → ∃ S : P →ₗ[ℂ] P', EqOn h.rep h'.rep ⊤ S ∧ Function.Injective S := fun ⟨S, a, b, c⟩ =>
  ⟨S.restrict a, fun g y _ => Subtype.ext (c g y), (injective_iff_map_eq_zero _).2 fun y e =>
    Subtype.ext (b _ y.2 (congrArg Subtype.val e))⟩
theorem blocks_list {α : Type} (l : List α) (d : α → ℕ) (hd : ∀ a ∈ l, 0 < d a) (hn : (l.map d).sum = n) :
    ∃ (β : Blocks n) (a : Fin β.r → α), List.ofFn a = l ∧ ∀ i, Fintype.card (β.B i) = d (a i) := by
  classical
  obtain ⟨β, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin l.length)) (fun i => d l[i]) (fun i => -(i : ℝ))
    (fun i _ => hd _ (by simp)) (by rw [← hn, Fin.univ_val_map, Multiset.sum_coe, ← List.ofFn_getElem_eq_map]; rfl)
  have : List.ofFn a = List.finRange l.length := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_ofFn.2 fun i j h => by simpa using m h.le)
      (List.pairwise_le_finRange _) (Multiset.coe_eq_coe.1 ?_)
    rw [← Fin.univ_val_map, ← AutomorphicComparison.sum_sing, ← e]; rfl
  exact ⟨β, fun i => l[a i], by rw [show (fun i => l[a i]) = (fun j : Fin l.length => l[j]) ∘ a from rfl, ← List.map_ofFn, this]; simp, c⟩
theorem sum_card (β : Blocks n) : ∑ i, Fintype.card (β.B i) = n := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_fin]
theorem le_iso {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} (h : ∀ i, AutomorphicRepresentationsGL.IsIsomorphicRep (π i) (π' i)) : EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β π' 0) := by
  choose e he using h
  refine ⟨(PiTensorProduct.congr e).toLinearMap.compLeft _, fun f hf => mem_I.2 ⟨(mem_I.1 hf).1.comp _, fun l p g k => ?_⟩,
    fun f _ h => funext fun g => (PiTensorProduct.congr e).injective ((congrFun h g).trans (map_zero _).symm), fun _ _ => rfl⟩
  show PiTensorProduct.congr e (f (p * g)) = act β π' 0 l (PiTensorProduct.congr e (f g))
  rw [(mem_I.1 hf).2 l p g k]
  induction f g using PiTensorProduct.induction_on with
  | smul_tprod c y => simp [act, he]
  | add a b ha hb => simp only [map_add, ha, hb]
theorem one_blk (hn : 1 ≤ n) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) : ∃ (β : Blocks n) (f : ∀ i, β.B i ≃ Fin n), β.r = 1 ∧
    ∃ T, EqOn ρ.π (BlockInducedRepresentation fun i => reidx (f i) ρ) ⊤ T ∧ Function.Bijective T := by
  let β : Blocks n := ⟨1, fun _ => 0, monotone_const, fun _ => ⟨⟨0, hn⟩, Subsingleton.elim _ _⟩⟩
  let f : ∀ i, β.B i ≃ Fin n := fun i => Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Fin 1) _ _
  let q : ρ.Y ≃ₗ[ℂ] ⨂[ℂ] i, (reidx (f i) ρ).Y := (subsingletonEquiv (R := ℂ) (s := fun i => (reidx (f i) ρ).Y) (0 : Fin 1)).symm
  have hq : ∀ l p y, β.HasLeviComponent l p → q (ρ.π p y) = act β (fun i => reidx (f i) ρ) 0 l (q y) := fun l p y h => by
    obtain rfl : p = rx (f (0 : Fin 1)) (l (0 : Fin 1)) := Units.ext (Matrix.ext fun a b => h.2 (0 : Fin 1) ⟨a, rfl⟩ ⟨b, rfl⟩)
    have : ∀ i, β.rho i = 0 := fun i => by simp [Blocks.rho, β, Subsingleton.elim (α := Fin 1) i 0]
    refine q.symm.injective ?_
    simp [act, this, q, subsingletonEquiv]; rfl
  have al : ∀ p : GLv (Fin n) x.v, ∃ l, β.HasLeviComponent l p := fun p => β.exists_hasLeviComponent fun a b h => (lt_irrefl _ h).elim
  let T : ρ.Y →ₗ[ℂ] ParabolicInducedSpace β (fun i => reidx (f i) ρ) 0 := (LinearMap.pi fun g => q.toLinearMap ∘ₗ ρ.π g).codRestrict _ fun y =>
    mem_I.2 ⟨smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 g.1 y).mono fun j hj => funext fun g => by simp [rt, hj]),
      fun l p g e => by simp [hq l p _ e]⟩
  refine ⟨β, f, rfl, T, fun g y _ => Subtype.ext (funext fun h => by simp [T, rt]), fun a b e => q.injective (by
    simpa [T] using congrFun (congrArg Subtype.val e) 1), fun φ => ⟨q.symm (φ.1 1), Subtype.ext (funext fun p => ?_)⟩⟩
  obtain ⟨l, hl⟩ := al p
  simpa [T, hq l p _ hl] using ((mem_I.1 φ.2).2 l p 1 hl).symm
theorem sq_iso {H : Type} [Group H] [TopologicalSpace H] {a b : Rp H} (ga : a.Good) (gb : b.Good) : SubQ a.π b.π → AutomorphicRepresentationsGL.IsIsomorphicRep a b :=
  fun ⟨A, T, h, e, k⟩ => by
  obtain ⟨y, hy⟩ := @exists_ne _ gb.2.1 0
  obtain ⟨y, m, rfl⟩ := e.ge (Submodule.mem_top (x := y))
  obtain rfl := (ga.2.2 A h).resolve_left fun z => hy (by simp [show y = 0 from z.le m])
  exact repIso_of_intertwiner_ne_zero ga gb k fun z => hy (by simp [z])
variable (P : Rc x r)
include P
theorem dim_reciprocity_eq_card {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : parameterDim (r _ ρ) = Fintype.card ι := P.dim _ ρ g
theorem iso_of_reciprocity_eq {ρ ρ' : Rp (GLv ι x.v)} (g : ρ.Good) (g' : ρ'.Good) (e : r _ ρ = r _ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' :=
  P.inj _ ρ ρ' g g' e
variable {β β' : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {L : List (Par x)} {φ : Par x}
theorem Dat.sum (h : Dat r β π L) : (L.map parameterDim).sum = n := by
  rw [← h.2, List.map_ofFn, List.sum_ofFn]; exact (Finset.sum_congr rfl fun i _ => dim_reciprocity_eq_card P (h.1 i)).trans (sum_card β)
theorem Dat.pos (h : Dat r β π L) : ∀ a ∈ L, 0 < parameterDim a := by
  rw [← h.2, List.forall_mem_ofFn_iff]; intro i; rw [dim_reciprocity_eq_card P (h.1 i)]; exact Fintype.card_pos_iff.2 (ne_B β i)
theorem exists_dat (h : ∀ a ∈ L, 0 < parameterDim a) (hn : (L.map parameterDim).sum = n) : ∃ (β : Blocks n) (π : _), Dat r β π L := by
  obtain ⟨β, a, e, c⟩ := blocks_list L parameterDim h hn
  choose π g hπ using fun i => P.surj (β.B i) (a i) (c i).symm
  exact ⟨β, π, g, by simp only [hπ, e]⟩
theorem Dat.le (h : Dat r β π L) (h' : Dat r β' π' L) : EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace β' π' 0) := by
  have e := h.2.trans h'.2.symm
  obtain ⟨r, b, m, s⟩ := β
  obtain ⟨r', b', m', s'⟩ := β'
  obtain rfl : r = r' := by simpa using congrArg List.length e
  have e := congrFun (List.ofFn_injective e)
  have f := fun i => Fintype.equivOfCardEq ((dim_reciprocity_eq_card P (h.1 i)).symm.trans (e i ▸ dim_reciprocity_eq_card P (h'.1 i)))
  have k : b = b' ∘ Equiv.ofFiberEquiv f := funext fun a => (Equiv.ofFiberEquiv_map f a).symm
  obtain rfl : b = b' := k.trans (Tuple.unique_monotone (τ := 1) (k ▸ m) m')
  exact le_iso fun i => iso_of_reciprocity_eq P (h.1 i) (h'.1 i) (e i)
theorem InducedParameterRelation.dim {q} : InducedParameterRelation r q φ L → parameterDim φ = (L.map parameterDim).sum ∧ ∀ a ∈ L, 0 < parameterDim a := fun ⟨n, ρ, β, π, a, b, c, _⟩ =>
  ⟨by rw [← b, dim_reciprocity_eq_card P a, c.sum P, Fintype.card_fin], c.pos P⟩
theorem EmbedsInInducedParameters.any {ρ} (g : Rp.Good ρ) (d : Dat r β π L) : EmbedsInInducedParameters r (r _ ρ) L → Emb (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum P).symm.trans (d.sum P)
  exact emb_iso (emb_le (c.le P d) e) (iso_of_reciprocity_eq P a g b)
theorem SubquotientOfInducedParameters.any {ρ} (g : Rp.Good ρ) (d : Dat r β π L) : SubquotientOfInducedParameters r (r _ ρ) L → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β π 0) ρ := fun ⟨m, ρ', β', π', a, b, c, e⟩ => by
  obtain rfl : m = n := (c.sum P).symm.trans (d.sum P)
  exact subquotient_of_iso ((c.le P d).subquotient_mono e) (iso_of_reciprocity_eq P a g b)
theorem exists_embedsInInduced (h : ∀ a ∈ L, 0 < parameterDim a) : ∃ φ, EmbedsInInducedParameters r φ L :=
  let ⟨β, π, d⟩ := exists_dat P h rfl
  let ⟨ρ, a, b⟩ := exists_sub d.1
  ⟨_, _, ρ, β, π, a, rfl, d, b⟩
theorem self_aux (h : 0 < parameterDim φ) : EmbedsInInducedParameters r φ [φ] ∧ ∀ φ', SubquotientOfInducedParameters r φ' [φ] → φ' = φ := by
  obtain ⟨ρ, g, e⟩ := P.surj (Fin (parameterDim φ)) φ (by simp)
  obtain ⟨β, f, hr, T, a, b⟩ := one_blk h g
  have d : Dat r β (fun i => reidx (f i) ρ) [φ] := ⟨fun i => good_reidx _ g, by
    simp only [P.rx _ g, e, List.ofFn_const, hr]; rfl⟩
  refine ⟨⟨_, ρ, β, _, g, e, d, (emb_of _).2 ⟨T, a, b.1⟩⟩, ?_⟩
  rintro _ ⟨m, ρ', β', π', g', rfl, c, s⟩
  obtain rfl : m = parameterDim φ := by simpa using (c.sum P).symm
  exact ((P.reciprocity_eq_of_iso g (sq_iso g g' (SubQ.trans ⟨⊤, T, inv_top, by simpa [LinearMap.range_eq_top] using b.2, a⟩
    ((sq_iff _).1 ((c.le P d).subquotient_mono s))))).symm).trans e
omit P in
theorem Ref.flat {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o f} (R : Ref e β' γ o f)
    {α : Type} (g : ∀ i, Fin (β' i).r → α) : List.ofFn (fun k => g (o k).1 (o k).2) = (List.ofFn fun i => List.ofFn (g i)).flatten := by
  classical
  have : List.ofFn o = (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i, Fin (β' i).r)).flatten := by
    have p2 : (List.ofFn fun i => List.ofFn fun j => (⟨i, j⟩ : Σ i, Fin (β' i).r)).flatten.Pairwise fun a b => o.symm a < o.symm b := by
      simp only [List.pairwise_flatten, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
      exact ⟨fun i a b h => by rw [R.h2, o.apply_symm_apply, o.apply_symm_apply]; exact .inr ⟨rfl, h⟩,
        fun i j h _ _ => by rw [R.h2, o.apply_symm_apply, o.apply_symm_apply]; exact .inl h⟩
    have p1 : (List.ofFn o).Pairwise fun a b => o.symm a < o.symm b := List.pairwise_ofFn.2 fun i j h => by simpa using h
    refine List.Perm.eq_of_pairwise (fun a b _ _ h k => (h.not_gt k).elim) p1 p2 ((List.perm_ext_iff_of_nodup
      (p1.imp fun h e => by simp [e] at h) (p2.imp fun h e => by simp [e] at h)).2 fun a => ?_)
    simp only [List.mem_flatten, List.mem_ofFn]
    exact iff_of_true (o.surjective a) ⟨_, ⟨a.1, rfl⟩, by simp⟩
  have := congrArg (List.map fun k => g k.1 k.2) this
  simpa [List.map_ofFn, List.map_flatten, Function.comp_def] using this
theorem Ref.dat {m : Fin β.r → ℕ} {e : ∀ i, Fin (m i) ≃o β.B i} {β' : ∀ i, Blocks (m i)} {γ : Blocks n} {o f} (R : Ref e β' γ o f)
    {σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)} {M : Fin β.r → List (Par x)} (h : ∀ i, Dat r (β' i) (σ i) (M i)) :
    Dat r γ (fl f σ) (List.ofFn M).flatten := ⟨fun k => good_reidx _ ((h _).1 _), by
  simp only [P.rx _ ((h _).1 _)]
  rw [R.flat fun i j => r _ (σ i j)]; simp only [(h _).2]⟩
theorem fam (g : ∀ i, (π i).Good) {M : Fin β.r → List (Par x)} (h : ∀ i, EmbedsInInducedParameters r (r _ (π i)) (M i)) :
    ∃ (β' : ∀ i, Blocks (Fintype.card (β.B i))) (σ : ∀ i j, Rp (GLv ((β' i).B j) x.v)), (∀ i, Dat r (β' i) (σ i) (M i)) ∧
      ∀ i, Emb (ParabolicInducedSpace (β' i) (σ i) 0) (reidx (monoEquivOfFin (β.B i) rfl).toEquiv (π i)) := by
  choose β' σ d using fun i => exists_dat P ((h i).dim P).2 (((h i).dim P).1.symm.trans (dim_reciprocity_eq_card P (g i)))
  exact ⟨β', σ, d, fun i => EmbedsInInducedParameters.any P (good_reidx _ (g i)) (d i) (by rw [P.rx _ (g i)]; exact h i)⟩
theorem Dat.stage (d : Dat r β π L) {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) :
    ∃ (γ : Blocks n) (σ : _), Dat r γ σ Ms.flatten ∧ EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ σ 0) := by
  obtain ⟨g, rfl⟩ := d
  obtain ⟨M, rfl⟩ : ∃ M : Fin β.r → _, List.ofFn M = Ms := ⟨fun i => Ms[i.val]'(by simp [← h.length_eq]), List.ext_getElem
    (by simp [← h.length_eq]) (by simp)⟩
  obtain ⟨β', σ, d, e⟩ := fam P g (M := M) fun i => by simpa using h.get (i := i) (by simp) (by simp)
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨Q, Q0, hQ⟩ := R.stage σ g e
  obtain ⟨S, a, -, c⟩ := R.le g Q0 hQ
  exact ⟨γ, _, R.dat P d, Q.compLeft _, fun φ h => (show Q.compLeft _ φ = S ⟨φ, h⟩ from funext fun g => (a ⟨φ, h⟩ g).symm) ▸ (S _).2,
    fun φ h e => congrArg Subtype.val (c (a₁ := ⟨φ, h⟩) (a₂ := 0) (Subtype.ext (funext fun g => (a _ g).trans (by simpa using congrFun e g)))),
    fun _ _ => rfl⟩
theorem EmbedsInInducedParameters.stage {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) : EmbedsInInducedParameters r φ L → EmbedsInInducedParameters r φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stage P h; ⟨n, ρ, γ, σ, a, b, d, emb_le l e⟩
theorem SubquotientOfInducedParameters.stage {Ms} (h : List.Forall₂ (EmbedsInInducedParameters r) L Ms) : SubquotientOfInducedParameters r φ L → SubquotientOfInducedParameters r φ Ms.flatten := fun ⟨n, ρ, _, _, a, b, c, e⟩ =>
  let ⟨γ, σ, d, l⟩ := c.stage P h; ⟨n, ρ, γ, σ, a, b, d, l.subquotient_mono e⟩
theorem EmbedsInInducedParameters.coarsen {Ms : List (List (Par x))} (ne : ∀ M ∈ Ms, M ≠ []) (h : EmbedsInInducedParameters r φ Ms.flatten) : ∃ L, List.Forall₂ (SubquotientOfInducedParameters r) L Ms ∧ EmbedsInInducedParameters r φ L := by
  have p := (h.dim P).2
  obtain ⟨n, ρ, γ', π', g, rfl, d, e⟩ := id h
  obtain ⟨β, M, rfl, c⟩ := blocks_list (n := n) Ms (fun M => (M.map parameterDim).sum) (fun M hM => by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (ne M hM)
    exact (p a (List.mem_flatten.2 ⟨M, hM, ha⟩)).trans_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem ha)))
    (by rw [← d.sum P, List.map_flatten, List.sum_flatten, List.map_map]; rfl)
  choose β' σ d' using fun i => exists_dat P (L := M i) (fun a ha => p a (List.mem_flatten.2 ⟨_, by simp, ha⟩)) (c i).symm
  obtain ⟨γ, o, f, R⟩ := exists_blocks_refinement (fun i => monoEquivOfFin (β.B i) rfl) β'
  obtain ⟨α, gα, a, b⟩ := R.coarsen (fun i => (d' i).1) g (EmbedsInInducedParameters.any P g (R.dat P d') h)
  refine ⟨_, List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩, n, ρ, β, α, g, rfl, ⟨gα, rfl⟩, a⟩
  simp only [List.get_ofFn]
  exact ⟨_, _, _, _, good_reidx _ (gα _), P.rx _ (gα _), d' _, b _⟩
theorem forall_embeds_in_singleton (h : ∀ a ∈ L, 0 < parameterDim a) : List.Forall₂ (EmbedsInInducedParameters r) L (L.map fun a => [a]) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a ha => (self_aux P (h a ha)).1)
theorem EmbedsInInducedParameters.ins {A B M : List (Par x)} {ψ} (h : EmbedsInInducedParameters r φ (A ++ ψ :: B)) (k : EmbedsInInducedParameters r ψ M) : EmbedsInInducedParameters r φ (A ++ M ++ B) := by
  have p := (h.dim P).2
  have := h.stage P (List.rel_append (forall_embeds_in_singleton P fun a ha => p a (by simp [ha])) (.cons k (forall_embeds_in_singleton P fun a ha => p a (by simp [ha]))))
  simpa [← List.flatMap_def] using this
theorem EmbedsInInducedParameters.grp {A B M : List (Par x)} (h : EmbedsInInducedParameters r φ (A ++ M ++ B)) (ne : M ≠ []) : ∃ ψ, SubquotientOfInducedParameters r ψ M ∧ EmbedsInInducedParameters r φ (A ++ ψ :: B) := by
  have p := (h.dim P).2
  obtain ⟨L, a, b⟩ := EmbedsInInducedParameters.coarsen P (φ := φ) (Ms := A.map (fun a => [a]) ++ M :: B.map fun a => [a]) (by simp [ne]; grind)
    (by simpa [← List.flatMap_def] using h)
  have k : ∀ {L A : List (Par x)}, (∀ a ∈ A, 0 < parameterDim a) → List.Forall₂ (SubquotientOfInducedParameters r) L (A.map fun a => [a]) → L = A := fun {L A} p h =>
    List.forall₂_eq_eq_eq.le _ _ ((List.forall₂_and_left _ _).2 ⟨p, (List.forall₂_map_right_iff.1 h).flip⟩ |>.imp
      (fun a b h => ((self_aux P h.1).2 _ h.2).symm)) |>.symm
  have a1 := List.forall₂_take_append _ _ _ a
  have a2 := List.forall₂_drop_append _ _ _ a
  rw [← List.take_append_drop (A.map fun a => [a]).length L, k (fun a ha => p a (by simp [ha])) a1] at b
  obtain ⟨ψ, L', c, d, e⟩ := List.forall₂_cons_right_iff.1 a2
  exact ⟨ψ, c, by rwa [e, k (fun a ha => p a (by simp [ha])) d] at b⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {r : RecFun x}
abbrev Sg (x : Pt) := IrrF x × ℝ
abbrev SegmentPrecedes (a b : Sg x) : Prop := ZelevinskySegmentPrecedes (l := locOf x) a b
abbrev ml (l : List (Sg x)) : Par x := Multiset.ofList l
def s1 (a : Sg x) : Par x := {a}
def dl1 (a : Sg x) : Sg x := ((locOf x).dual a.1, -a.2)
def du0 (a : BoundedIrreducibleWeilCharacter x.k x.P) : BoundedIrreducibleWeilCharacter x.k x.P := ((locOf x).dual (a, 0)).1
def sg (a : BoundedIrreducibleWeilCharacter x.k x.P) (y : ℝ) (k : ℕ) : Sg x := ((a, k), y - k / 2)
def dec (a : BoundedIrreducibleWeilCharacter x.k x.P) (y : ℝ) (k : ℕ) : List (Sg x) := (List.range k).map fun i : ℕ => ((a, 0), y - i)
def Cu (L : List (Par x)) : Prop := ∀ c ∈ L, ∃ a t, c = {((a, 0), t)}
theorem exists_eq_segment (c : Sg x) : ∃ a y k, c = sg a y k := ⟨c.1.1, c.2 + c.1.2 / 2, c.1.2, by simp [sg]⟩
theorem segmentPrecedes_iff_exponents {a b : BoundedIrreducibleWeilCharacter x.k x.P} {j k : ℕ} {s t : ℝ} : SegmentPrecedes ((a, j), s) ((b, k), t) ↔
    a = b ∧ ∃ m : ℕ, 1 ≤ m ∧ m ≤ j + 1 ∧ t - k / 2 = s - j / 2 + m ∧ j < m + k := by
  simp [ZelevinskySegmentPrecedes, locOf, ← add_assoc]
theorem cuspidalSupport_segment (a : BoundedIrreducibleWeilCharacter x.k x.P) (y k) : sup (l := locOf x) {sg a y k} = ml (dec a y (k + 1)) := by
  refine (Multiset.singleton_bind _ _).trans ?_
  rw [dec, ml, ← Multiset.map_coe]
  exact Multiset.map_congr rfl fun j _ => Prod.ext rfl (by simp [sg, locOf])
theorem sup_add (φ φ' : Par x) : sup (φ + φ') = sup φ + sup φ' := Multiset.add_bind _ _ _
theorem sum_s1 (l : List (Sg x)) : (l.map s1).sum = ml l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
theorem isCuspidalParameterList_decreasing (a : BoundedIrreducibleWeilCharacter x.k x.P) (y k) : Cu ((dec a y k).map s1) := by
  simp only [Cu, dec, List.forall_mem_map]; exact fun i _ => ⟨_, _, rfl⟩
theorem sup_list (L : List (Par x)) : sup L.sum = (L.map sup).sum := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.sum_cons, sup_add, ih]
theorem Dat.fn {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {α : Type} {l : List α} {f} (d : Dat r β π (l.map f)) :
    ∃ a : Fin β.r → α, List.ofFn a = l ∧ ∀ i, r _ (π i) = f (a i) := by
  have : l.length = β.r := by simpa using (congrArg List.length d.2).symm
  obtain ⟨a, rfl⟩ : ∃ a : Fin β.r → α, List.ofFn a = l := ⟨fun i => l[i.val], List.ext_getElem (by simp [this]) (by simp)⟩
  exact ⟨a, rfl, congrFun (List.ofFn_injective (d.2.trans (List.map_ofFn ..)))⟩
variable (W : WeilGroupTheorems) (P : Rc x r) {φ φ' : Par x} {L : List (Par x)} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)}
include W
theorem segmentDual_segmentDual (a : Sg x) : dl1 (dl1 a) = a := Prod.ext ((W.laws x).dual_dual _) (neg_neg _)
theorem irreducibleDual_irreducibleDual (a : BoundedIrreducibleWeilCharacter x.k x.P) : du0 (du0 a) = a := congrArg (·.1) ((W.laws x).dual_dual (a, 0))
theorem dual_dual (φ : Par x) : dualP (dualP φ) = φ :=
  (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun a _ => segmentDual_segmentDual W a).trans (Multiset.map_id' _))
theorem segmentPrecedes_of_segmentDual {a b : Sg x} (h : SegmentPrecedes (dl1 a) (dl1 b)) : SegmentPrecedes b a := by
  obtain ⟨⟨a, j⟩, s⟩ := a; obtain ⟨⟨b, k⟩, t⟩ := b
  obtain ⟨e, m, m1, m2, m3, m4⟩ := (segmentPrecedes_iff_exponents (a := du0 a) (b := du0 b) (j := j) (k := k) (s := -s) (t := -t)).1 h
  obtain ⟨m', e'⟩ : ∃ m', m + k = m' + j := ⟨m + k - j, by omega⟩
  have : (m : ℝ) + k = m' + j := by exact_mod_cast e'
  exact segmentPrecedes_iff_exponents.2 ⟨by rw [← irreducibleDual_irreducibleDual W a, e, irreducibleDual_irreducibleDual W], m', by omega, by omega, by linarith, by omega⟩
theorem dim_segmentParameter_pos (a : Sg x) : 0 < parameterDim (s1 a) := by simpa [parameterDim, s1] using (W.laws x).dim_pos a.1
theorem dims (l : List (Sg x)) : ∀ a ∈ l.map s1, 0 < parameterDim a := List.forall_mem_map.2 fun a _ => dim_segmentParameter_pos W a
include P
theorem exists_dual_quotient_of_embedding {ρ} (g : Rp.Good ρ) (d : ∀ i, (π i).Good) (e : Emb (ParabolicInducedSpace β π 0) ρ) : ∃ (π' : ∀ i, Rp (GLv (β.B i) x.v)) (ρ' : _),
    (∀ i, (π' i).Good ∧ r _ (π' i) = dualP (r _ (π i))) ∧ Rp.Good ρ' ∧ Quo (ParabolicInducedSpace β π' 0) ρ' ∧
      r _ ρ = dualP (r _ ρ') := by
  choose π' g' d' using fun i => exists_dual (d i)
  obtain ⟨ρ', a, b, c⟩ := emb_dual d g' d' g e
  exact ⟨π', ρ', fun i => ⟨g' i, P.dual _ _ _ (d i) (g' i) (d' i)⟩, a, c, P.dual _ _ _ a g (dual_symm b)⟩
theorem EmbedsInInducedParameters.lang {l : List (Sg x)} (h : l.Pairwise fun a b => ¬ SegmentPrecedes b a) : EmbedsInInducedParameters r φ (l.map s1) → φ = ml l := by
  rintro ⟨n, ρ, β, π, g, rfl, d, e⟩
  obtain ⟨a, rfl, ha⟩ := d.fn
  obtain ⟨π', ρ', h1, h2, h3, h4⟩ := exists_dual_quotient_of_embedding W P g d.1 e
  rw [h4, P.lang n β π' (fun i => dl1 (a i)) ρ' (fun i => ⟨(h1 i).1, by rw [(h1 i).2, ha]; rfl⟩)
    (fun i j l k => List.pairwise_ofFn.1 h l (segmentPrecedes_of_segmentDual W k)) h2 h3, AutomorphicComparison.sum_sing]
  exact ((Multiset.map_map dl1 (fun i => dl1 (a i)) _).trans (Multiset.map_congr rfl fun i _ => segmentDual_segmentDual W (a i))).trans (Fin.univ_val_map a)
theorem tw_eq_singleton_add_of_good {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a} (h : r _ ρ = {a}) (t : ℝ) : r _ (ρ.tw t) = {(a.1, a.2 + t)} := by
  rw [P.twr _ _ _ g, h]; rfl
theorem EmbedsInInducedParameters.seg {a y k} : EmbedsInInducedParameters r φ ((dec a y (k + 1)).map s1) → φ = {sg a y k} := by
  rintro ⟨n, ρ, β, π, g, rfl, d, e⟩
  have hr : β.r = k + 1 := by simpa [dec] using congrArg List.length d.2
  have ha : ∀ i, r _ (π i) = {((a, 0), y - i.val)} := fun i => by
    have := congrArg (·[i.val]?) d.2
    simpa [dec, s1, show i.val < k + 1 from hr ▸ i.2] using this
  obtain ⟨π', ρ', h1, h2, h3, h4⟩ := exists_dual_quotient_of_embedding W P g d.1 e
  have rb : ∀ i, rhoB β.r i = ((k / 2 - i.val : ℝ) : ℂ) := fun i => by simp [rhoB, hr]
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  rw [h4, P.seg n β (fun i => (π' i).tw (rhoB β.r i)) (du0 a) (-(y - k / 2)) ρ' b.pos (fun i => ⟨good_tw (h1 i).1 _, by
    rw [rb, tw_eq_singleton_add_of_good W P (h1 i).1 (a := ((du0 a, 0), -(y - i.val))) (by rw [(h1 i).2, ha]; rfl)]; congr 2; ring⟩) h2
    (by rw [ind_tw]; exact (show (fun i => rhoB β.r i) + (fun i => -rhoB β.r i) = 0 from funext fun i => add_neg_cancel _) ▸ h3), hr]
  exact congrArg s1 (segmentDual_segmentDual W (sg a y k))
theorem langlands_embedsInInduced_of_pairwise_not_precedes {l : List (Sg x)} (h : l.Pairwise fun a b => ¬ SegmentPrecedes b a) : EmbedsInInducedParameters r (ml l) (l.map s1) :=
  let ⟨_, e⟩ := exists_embedsInInduced P (dims W l); e.lang W P h ▸ e
theorem segment_embedsInInduced_decreasing (a : BoundedIrreducibleWeilCharacter x.k x.P) (y k) : EmbedsInInducedParameters r (s1 (sg a y k)) ((dec a y (k + 1)).map s1) :=
  by
  obtain ⟨φ, e⟩ := exists_embedsInInduced P (dims W (dec a y (k + 1)))
  obtain rfl := e.seg W P; exact e
omit W P in
theorem sorted (φ : Par x) : ∃ l : List (Sg x), φ = ml l ∧ l.Pairwise fun a b => a.2 ≤ b.2 := by
  classical
  refine ⟨List.mergeSort (α := Sg x) φ.toList fun a b => decide (a.2 ≤ b.2), ?_, ?_⟩
  · rw [ml, Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
  · simpa using List.pairwise_mergeSort (le := fun a b : Sg x => decide (a.2 ≤ b.2))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2) (fun a b => by simpa using le_total _ _) φ.toList
omit W P in
theorem flat {L : List (Par x)} (h : ∀ a ∈ L, ∃ M, Cu M ∧ EmbedsInInducedParameters r a M ∧ M.sum = sup a) :
    ∃ Ms, List.Forall₂ (EmbedsInInducedParameters r) L Ms ∧ Cu Ms.flatten ∧ Ms.flatten.sum = (L.map sup).sum := by
  induction L with
  | nil => exact ⟨[], .nil, by simp [Cu], rfl⟩
  | cons a L ih =>
    obtain ⟨M, a1, a2, a3⟩ := h a (by simp)
    obtain ⟨Ms, b1, b2, b3⟩ := ih fun b hb => h b (by simp [hb])
    exact ⟨M :: Ms, .cons a2 b1, List.forall_mem_append.2 ⟨a1, b2⟩, by simp [a3, ← b3]⟩
theorem cs (φ : Par x) : ∃ M, Cu M ∧ EmbedsInInducedParameters r φ M ∧ M.sum = sup φ := by
  obtain ⟨l, rfl, h⟩ := sorted φ
  obtain ⟨Ms, a, b, c⟩ := flat (L := l.map s1) (List.forall_mem_map.2 fun a _ => by
    obtain ⟨a, y, k, rfl⟩ := exists_eq_segment a
    exact ⟨_, isCuspidalParameterList_decreasing _ _ _, segment_embedsInInduced_decreasing W P a y k, (sum_s1 _).trans (cuspidalSupport_segment a y k).symm⟩)
  exact ⟨_, b, (langlands_embedsInInduced_of_pairwise_not_precedes W P (h.imp fun h k => (prec_lt k).not_ge h)).stage P a, by rw [c, ← sup_list, sum_s1]⟩
omit W in
theorem Dat.cusp (d : Dat r β π L) (c : Cu L) (i) : SCusp (π i) :=
  (P.sc _ _ (ne_B _ i) (d.1 i)).2 (c _ (d.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩))
theorem SubquotientOfInducedParameters.supp (h : SubquotientOfInducedParameters r φ L) : sup φ = (L.map sup).sum := by
  have k : ∀ {M M'}, Cu M → Cu M' → SubquotientOfInducedParameters r φ M → SubquotientOfInducedParameters r φ M' → M.sum = M'.sum := by
    rintro _ _ c c' ⟨n, ρ, β, σ, g, rfl, d, s⟩ ⟨n', ρ', β', σ', g', e, d', s'⟩
    obtain rfl : n' = n := by simpa [e, dim_reciprocity_eq_card P g] using (dim_reciprocity_eq_card P g').symm
    obtain ⟨o, ho⟩ := AutomorphicRepresentationsGL.bernsteinZelevinsky_cuspidal_support x _ ρ β β' σ σ' g (fun i => ⟨d.1 i, d.cusp P c i⟩) (fun i => ⟨d'.1 i, d'.cusp P c' i⟩) s
      (subquotient_of_iso s' (iso_of_reciprocity_eq P g' g e))
    rw [← d.2, ← d'.2, List.sum_ofFn, List.sum_ofFn, ← Equiv.sum_comp o]
    exact Finset.sum_congr rfl fun i _ => let ⟨f, hf⟩ := ho i; P.iso _ _ f _ _ (d.1 i) hf
  obtain ⟨Ms, a, b, c⟩ := flat (L := L) fun a _ => cs W P a
  obtain ⟨M, a', b', c'⟩ := cs W P φ
  rw [← c, ← c']
  exact k a' b b'.sq (h.stage P a)
variable {ψ : AddChar x.K Circle}
def IsGenericParameter (r : RecFun x) (ψ : AddChar x.K Circle) (φ : Par x) : Prop := ∃ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), ρ.Good ∧ r _ ρ = φ ∧ IsGenericRepresentation ψ ρ.π
omit W in
theorem generic_iff_isGenericParameter [LinearOrder ι] {ρ : Rp (GLv ι x.v)} (g : ρ.Good) : IsGenericRepresentation ψ ρ.π ↔ IsGenericParameter r ψ (r _ ρ) := by
  let e := monoEquivOfFin ι rfl
  refine ⟨fun ⟨l, a, b⟩ => ⟨_, _, good_reidx e.toEquiv g, P.rx _ g, l, a, fun u hu y =>
    (b _ ((LocalHarmonicAnalysis.GelfandKazhdan.rI_unitriangular_iff_uniT e u).2 hu) y).trans (by rw [LocalHarmonicAnalysis.GelfandKazhdan.supA_rI]; rfl)⟩, ?_⟩
  rintro ⟨n, ρ', g', h, l, a, b⟩
  obtain rfl : n = Fintype.card ι := by simpa [h, dim_reciprocity_eq_card P g] using (dim_reciprocity_eq_card P g').symm
  obtain ⟨T, hT⟩ := iso_of_reciprocity_eq P (good_reidx e.toEquiv g) g' ((P.rx _ g).trans h.symm)
  refine ⟨l ∘ₗ T.toLinearMap, fun z => a (LinearMap.ext fun y => (congrArg l (T.apply_symm_apply y)).symm.trans (LinearMap.congr_fun z (T.symm y))), fun u hu y => ?_⟩
  obtain ⟨u, rfl⟩ := (LocalHarmonicAnalysis.GelfandKazhdan.rI x.v e.toEquiv).surjective u
  rw [LocalHarmonicAnalysis.GelfandKazhdan.supA_rI]
  exact (congrArg l (hT u y)).trans (b u ((LocalHarmonicAnalysis.GelfandKazhdan.rI_unitriangular_iff_uniT e u).1 hu) _)
variable (G : GoodPsi x ψ)
include G
omit W in
theorem SubquotientOfInducedParameters.gp : SubquotientOfInducedParameters r φ L → IsGenericParameter r ψ φ → ∀ a ∈ L, IsGenericParameter r ψ a := by
  rintro ⟨n, ρ, β, π, g, rfl, ⟨d, rfl⟩, s⟩ h
  obtain ⟨l, a, b⟩ := ((generic_iff_isGenericParameter P g).2 h).generic_of_generic_subquotient G.1 smooth_induced_rep ((sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 s)
  exact List.forall_mem_ofFn_iff.2 fun i => (generic_iff_isGenericParameter P (d i)).1 (exists_whittakerFunctional_factor_of_blockInduced G.1 G.2 d b a i)
omit W in
theorem Dat.gn (d : Dat r β π L) (h : ∀ a ∈ L, IsGenericParameter r ψ a) : IsGenericRepresentation ψ (BlockInducedRepresentation π) :=
  exists_whittakerFunctional_blockInduced G.1 G.2 d.1 fun i => (generic_iff_isGenericParameter P (d.1 i)).2 (h _ (d.2 ▸ List.mem_ofFn.2 ⟨i, rfl⟩))
omit W in
theorem exists_isGenericParameter_subquotient (p : ∀ a ∈ L, 0 < parameterDim a) (h : ∀ a ∈ L, IsGenericParameter r ψ a) : ∃ φ, IsGenericParameter r ψ φ ∧ SubquotientOfInducedParameters r φ L :=
  let ⟨β, π, d⟩ := exists_dat P p rfl
  let ⟨ρ, a, b, c⟩ := gen_sq (admissible_IX_of_good d.1) (d.gn P G h)
  ⟨_, ⟨_, ρ, a, rfl, b⟩, _, ρ, β, π, a, rfl, d, (sq_iff _).2 c⟩
theorem Dat.w1 (d : Dat r β π L) : W1 ψ (BlockInducedRepresentation π) := by
  obtain ⟨Ms, a, b, -⟩ := flat (L := L) fun a _ => cs W P a
  obtain ⟨γ, σ, d', l⟩ := d.stage P a
  obtain ⟨S, s1, s2⟩ := le_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) l
  exact W1.inj G.1 smooth_induced_rep s1 s2 fun l l' => whittakerFunctional_blockInduced_unique G.1 G.2 d'.1 fun i =>
    (w1_cusp G.1 G.2 (d'.1 i) (cusp_of (d'.cusp P b i))).1
theorem isGenericParameter_unique_of_embedsInInduced (h : EmbedsInInducedParameters r φ L) (h' : EmbedsInInducedParameters r φ' L) (a : IsGenericParameter r ψ φ) (a' : IsGenericParameter r ψ φ') : φ = φ' := by
  obtain ⟨n, ρ, β, π, g, rfl, d, e⟩ := h
  obtain ⟨m, ρ', β', π', g', rfl, d', e'⟩ := id h'
  obtain rfl : m = n := (d'.sum P).symm.trans (d.sum P)
  obtain ⟨T, t1, t2⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 e
  obtain ⟨T', t1', t2'⟩ := (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 (h'.any P g' d)
  exact P.reciprocity_eq_of_iso g (gen_uniq G.1 smooth_induced_rep (d.w1 W P G) g g' ((generic_iff_isGenericParameter P g).2 a) ((generic_iff_isGenericParameter P g').2 a') t1 t1' t2 t2')
theorem GP_of_mem_of_Cu (c : Cu L) : ∀ a ∈ L, IsGenericParameter r ψ a := fun a ha => by
  obtain ⟨b, t, rfl⟩ := c a ha
  obtain ⟨ρ, g, e⟩ := P.surj (Fin (parameterDim (s1 ((b, 0), t)))) (s1 ((b, 0), t)) (by simp)
  exact ⟨_, ρ, g, e, (w1_cusp G.1 G.2 g (cusp_fin ((P.sc _ _ ⟨⟨0, dim_segmentParameter_pos W _⟩⟩ g).2 ⟨_, _, e⟩))).2⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
end
end
