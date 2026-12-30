import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Weights.CoproductDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.BracketOfLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.LowDegreeStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Module Module.End TensorProduct LinearMap Submodule Filter Topology ProPGrothendieck.SO.F ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
theorem weightCoproduct_ev {K X Q : Type} [Field K] [AddCommGroup X] [Module K X] [FiniteDimensional K X] (F : X →ₗ[K] Q → K) (i : Function.Injective F) : ∃ ι : X ⊗[K] X →ₗ[K] Q × Q → K, Function.Injective ι ∧ (∀ x y z, ι (x ⊗ₜ y) z = F x z.1 * F y z.2) ∧
    (∀ l : Dual K X, ∃ a : Q →₀ K, ∀ x, l x = a.sum fun q c => c * F x q) ∧ ∀ D : Q × Q → K, (∀ y, (fun z => D (y, z)) ∈ range F ∧ (fun z => D (z, y)) ∈ range F) → D ∈ range ι := by
  have ev : ∀ l : Dual K X, ∃ a : Q →₀ K, ∀ x, l x = a.sum fun q c => c * F x q := fun l => by
    obtain ⟨a, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun q => (proj q : (Q → K) →ₗ[K] K) ∘ₗ F) (K := l) fun x m => by
      simp [i ((funext ((mem_iInf _).1 m) : F x = 0).trans F.map_zero.symm)])
    exact ⟨a, fun x => by simp [← e, Finsupp.sum]⟩
  let b := finBasis K X
  choose a ha using fun j => ev (b.coord j)
  obtain ⟨ι, h⟩ : ∃ ι : X ⊗[K] X →ₗ[K] Q × Q → K, ∀ x y z, ι (x ⊗ₜ y) z = F x z.1 * F y z.2 := ⟨lift ((LinearMap.mul K _).compl₁₂ (funLeft K K Prod.fst ∘ₗ F) (funLeft K K Prod.snd ∘ₗ F)), fun _ _ _ => rfl⟩
  refine ⟨ι, (injective_iff_map_eq_zero _).2 fun t o => ?_, h, ev, fun D d => ?_⟩
  · obtain ⟨c, rfl⟩ := eq_repr_basis_left b t
    rw [show c = 0 from Finsupp.ext fun j => i (funext fun z => by
      have := Fintype.linearIndependent_iff.1 (b.linearIndependent.map' F (ker_eq_bot.2 i)) (fun j => F (c j) z) (funext fun y => by simpa [Finsupp.sum_fintype, h, mul_comm] using congrFun o (y, z)) j
      simpa using this), Finsupp.sum_zero_index]
  choose u hu using fun y => (d y).1
  choose v hv using fun y => (d y).2
  refine ⟨∑ j, b j ⊗ₜ (a j).sum fun q c => c • u q, funext fun z => ?_⟩
  rw [show D z = F (v z.2) z.1 by rw [hv], ← b.sum_repr (v z.2)]
  simp [h, Finsupp.sum, hu, show ∀ j, b.repr (v z.2) j = _ from fun j => ha j _, hv, mul_comm, -tmul_smul]
set_option maxHeartbeats 600000 in
theorem highCochainsStayHigh_holds : HighCochainsStayHigh := by
  rintro p _ Y G s q U mo ju sm ss hq nm fl cr φ c r H V ⟨Lκ, hL, gc⟩ mv hH hV cH cV sy t tG f fV a b ab
  obtain rfl | ⟨c, rfl⟩ := c.eq_zero_or_eq_succ_pred.imp_right fun e => show ∃ n, c = n + 1 from ⟨_, e⟩
  · obtain rfl : f = 0 := (span_le (p := ⊥)).2 (fun g m => m.1.2.2.2 [] rfl (by simp)) (hV fV)
    simp [lg]
  have vu : IsVirtuallyUnipotentOnLayers G := by apply bracketOfLogarithms_of_Ju <;> first | exact ju | exact fun k m => (sm k m).1 | exact mo.1
  obtain ⟨⟨iG, E, _, _, _, _, κ, ct, rfl⟩, -⟩ := mo
  obtain ⟨d, F, L, i, hF, td, ad, n, nil⟩ := exists_logarithms_on_level_span_nilpotent (C.proP_surfaceGroup Y) Y.sf ct (fun e => (sm _ ⟨e, rfl⟩).1) ss nm cr (c + 1) (exists_pow_unipotent_on_lgP iG (fun k m => (sm k m).1) vu cr c)
  generalize κ.range = G at *
  have lF : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x, lg k (F x) = F (L k x) := fun k m x => funext fun y => (td k m x y).limUnder_eq
  obtain ⟨ι, ii, hι, ev, rι⟩ := weightCoproduct_ev F i
  have nU := C.normal_of_Cr cr
  have cU : IsClopen (U : Set Y.Q) := ⟨U.isClosed_of_isOpen cr.1, cr.1⟩
  have tr : ∀ x u v e, (fun z => if z ∈ U then F x (u * z * v) - F x z - e else 0) ∈ range F := fun x u v e => have ⟨m, w⟩ := (hF _).2 ⟨x, rfl⟩; (hF _).1 ⟨.if (by simp [cU.frontier_eq]) (by fun_prop) continuous_const, fun l l1 l2 => funext fun y => by
    have : ∀ (l : List Y.Q), (∀ z ∈ l, z ∈ U) → ∀ y, SurfaceGroupOuterActions.IteratedDifference₂ l (fun z => if z ∈ U then F x (u * z * v) - F x z - e else 0) y = if y ∈ U then SurfaceGroupOuterActions.IteratedDifference₂ (l.map fun z => u * z * u⁻¹) (F x) (u * y * v) - SurfaceGroupOuterActions.IteratedDifference₂ l (F x) y - if l = [] then e else 0 else 0 := fun l => by
      induction l with
      | nil => exact fun _ _ => rfl
      | cons z l ih => intro o y; simp only [SurfaceGroupOuterActions.IteratedDifference₂, ih fun _ m => o _ (.tail _ m)]; simp only [SurfaceGroupOuterActions.IteratedDifference₂, List.map_cons, mul_mem_cancel_left (o z (.head _)), mul_assoc, inv_mul_cancel_left, reduceCtorEq, if_false]; split_ifs <;> ring
    simp [this l l2, w l l1 l2, w _ (by simpa using l1) (List.forall_mem_map.2 fun z m => nU.conj_mem z (l2 z m) u), List.ne_nil_of_length_eq_add_one l1]⟩
  choose D hD using fun x => rι (fun z => if z.1 ∈ U ∧ z.2 ∈ U then F x (z.1 * z.2) - F x z.1 - F x z.2 else 0) fun y => by
    by_cases m : y ∈ U
    · exact ⟨by simpa [m, sub_right_comm] using tr x y 1 (F x y), by simpa [m] using tr x 1 y (F x y)⟩
    simp only [m, false_and, and_false, if_false]
    exact ⟨zero_mem _, zero_mem _⟩
  obtain ⟨Δ, rfl⟩ : ∃ Δ : _ →ₗ[ℂ_[p]] _, ⇑Δ = D := ⟨⟨⟨D, fun x y => ii (funext fun z => by simp only [map_add, hD, Pi.add_apply]; split_ifs <;> ring)⟩, fun x y => ii (funext fun z => by
    simp only [map_smul, hD, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring)⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Submodule ℂ_[p] (Fin d → ℂ_[p]), ∀ x, x ∈ P ↔ ∀ y, y ∉ U ∨ y = 1 → F x y = 0 := ⟨⨅ y : {y // y ∉ U ∨ y = 1}, ker ((proj y.1 : _ →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ F), fun x => (mem_iInf _).trans Subtype.forall⟩
  have jP : ∀ x, x ∈ P ↔ IsLowDegreeFunction U (c + 1) (F x) := fun x => (hP x).trans ⟨fun m => ⟨((hF _).2 ⟨x, rfl⟩).1, fun y o => m y (.inl o), m 1 (.inr rfl), ((hF _).2 ⟨x, rfl⟩).2⟩, fun m y o => o.elim (m.2.1 y) (· ▸ m.2.2.1)⟩
  have gw : ∀ ω x, x ∈ (L s).maxGenEigenspace ω ↔ HasGeneralizedWeight s ω (F x) := fun ω x => (mem_maxGenEigenspace ..).trans (exists_congr fun m => by
    rw [← (Function.Semiconj.iterate_right (f := F) (ga := (L s - ω • 1 : End ℂ_[p] _)) (gb := fun f => lg s f - ω • f) (fun x => by simp [lF s ss]) m x), map_eq_zero_iff F i, Module.End.pow_apply])
  have T0 : Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have co : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x, Δ (L k x) = ((L k).rTensor (Fin d → ℂ_[p]) + (L k).lTensor (Fin d → ℂ_[p])) (Δ x) ∧ (x ∈ P → L k x ∈ P) := fun k m x => by
    have ku : ∀ n y, (k ^ p ^ n) y ∈ U ↔ y ∈ U := fun n => (C.Ke_of_Cr cr (continuous_mulAut_pow m.1 _)).2
    refine ⟨ii (funext fun z => tendsto_nhds_unique (f := fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (ι (Δ x) ((k ^ p ^ n) z.1, (k ^ p ^ n) z.2) - ι (Δ x) z)) (l := atTop) ?_ ?_), fun o => (hP _).2 fun y u =>
      tendsto_nhds_unique (td k m x y) (by simp [(hP x).1 o y u, fun n => (hP x).1 o ((k ^ p ^ n) y) (u.imp (mt (ku n y).1) fun e => by simp [e])])⟩
    · simp only [hD, ku]
      split_ifs
      · exact (((td k m x _).sub (td k m x z.1)).sub (td k m x z.2)).congr fun n => by rw [map_mul]; ring
      simp
    induction Δ x with
    | zero => simp
    | add u v a b => simp only [map_add, Pi.add_apply]; exact (a.add b).congr fun n => by ring
    | tmul u v =>
      have := ((td k m u z.1).mul ((T0.mul (td k m v z.2)).add_const (F v z.2))).add ((td k m v z.2).const_mul (F u z.1))
      simp only [LinearMap.add_apply, rTensor_tmul, lTensor_tmul, map_add, Pi.add_apply, hι, zero_mul, zero_add] at this ⊢
      exact this.congr fun n => by rw [mul_inv_cancel_left₀ (pow_ne_zero _ (NeZero.ne _))]; ring
  have hi : ∀ ρ, HighWeightSpan s U (c + 1) φ ρ = (P ⊓ weightAtLeastSubmodule φ (L s) ρ).map F := fun ρ => le_antisymm (span_le.2 fun g ⟨u, ω, v, w⟩ => by
      obtain ⟨x, rfl⟩ := (hF g).1 ⟨u.1, u.2.2.2⟩
      exact ⟨x, ⟨(jP x).2 u, mem_iSup_of_mem (⟨ω, v⟩ : {ω // ρ ≤ φ ω}) ((gw _ _).2 w)⟩, rfl⟩) (map_le_iff_le_comap.2 (le_of_forall_maxGenEigenspace_mem₂ (Θ := L s) (fun x m => ⟨(co s ss x).2 m.1, apply_mem_weightAtLeastSubmodule m.2⟩)
      fun ω x m o => (lt_or_ge (φ ω) ρ).elim (fun e => eq_zero_of_mem_weightAtLeast_of_weight_lt m.2 o e ▸ zero_mem _) fun e => subset_span ⟨(jP x).1 m.1, ω, e, (gw _ _).1 o⟩))
  have pb : ∀ {W : Set _} {ρ}, W ⊆ HighWeightSpan s U (c + 1) φ ρ → CoproductMapsInto U H W → F ⁻¹' W ⊆ P ⊓ weightAtLeastSubmodule φ (L s) ρ ⊓ (Submodule.map₂ (TensorProduct.mk _ _ _) (span ℂ_[p] (F ⁻¹' H)) (span ℂ_[p] (F ⁻¹' W))).comap Δ := fun {W ρ} w k x m => ⟨let ⟨_, u, e⟩ := (hi ρ).le (w m); i e ▸ u, by
    obtain ⟨T, ⟨u, v⟩, e⟩ := (span_le (p := (Submodule.map₂ (TensorProduct.mk _ _ _) (span ℂ_[p] (F ⁻¹' H)) (span ℂ_[p] (F ⁻¹' W)) ⊓ ⨅ z : {z : Y.Q × Y.Q // ¬ (z.1 ∈ U ∧ z.2 ∈ U)}, ker ((proj z.1 : _ →ₗ[ℂ_[p]] ℂ_[p]) ∘ₗ ι)).map (funLeft _ _ (fun z : U × U => (z.1.1, z.2.1)) ∘ₗ ι))).2 (by
      rintro _ ⟨g, u, h, v, rfl⟩
      obtain ⟨g, g1, rfl⟩ := (hi 1).le (hH u)
      obtain ⟨h, h1, rfl⟩ := (hi ρ).le (w v)
      exact ⟨g ⊗ₜ h, ⟨apply_mem_map₂ (TensorProduct.mk _ _ _) (subset_span u) (subset_span v), (mem_iInf _).2 fun z => (hι ..).trans (mul_eq_zero.2 ((not_and_or.1 z.2).imp (fun o => (hP g).1 g1.1 _ (.inl o)) fun o => (hP h).1 h1.1 _ (.inl o)))⟩, funext fun z => hι ..⟩) (k _ m)
    rwa [← show Δ x = T from ii (funext fun z => by
      simp only [hD]
      split_ifs with o
      exacts [(congrFun e (⟨_, o.1⟩, ⟨_, o.2⟩)).symm, ((mem_iInf _).1 v ⟨z, o⟩).symm])] at u⟩
  have sw : ∀ T z, ι (TensorProduct.comm _ _ _ T) z = ι T z.swap := fun T z => by induction T <;> simp [*, mul_comm]
  have lG := fun k m => lF k (sm k m).1
  obtain ⟨x, -, rfl⟩ := (hi r).le (hV fV)
  obtain ⟨v, h, e, v1, h1⟩ := exists_add_coproduct_weight_cocommutative (φ := φ) (Θ := L s) Δ P (span _ (L '' G)) (span _ (Set.range fun u : U => L (MulAut.conj u.1))) r (by
      rintro N (m | rfl) x
      · induction m using span_induction with
        | mem _ m => obtain ⟨k, m, rfl⟩ := m; exact co k (sm k m).1 x
        | zero => simp
        | add _ _ _ _ u v => exact ⟨by simp only [LinearMap.add_apply, map_add, u.1, v.1, rTensor_add, lTensor_add]; abel, fun o => add_mem (u.2 o) (v.2 o)⟩
        | smul e _ _ u => exact ⟨by simp [u.1], fun o => P.smul_mem e (u.2 o)⟩
      exact co s ss x) (fun N m => sub_mem_comm_iff.1 (ad N m).1) nil (fun N m β x o z w y => (span_le (p := ker (applyₗ x))).2 (by
      rintro _ ⟨k, m, rfl⟩
      refine by_contra fun e => ?_
      have := mv k m β _ ⟨((jP x).1 o).1, ((jP x).1 o).2.1, fun u u1 v v1 => by simpa [z, u1, v1, sub_sub, eq_comm (a := (0 : ℂ_[p])), sub_eq_zero] using congrFun (hD x) (u, v)⟩ ((gw _ _).1 w)
        (lG k m x ▸ mt (map_eq_zero_iff F i).1 e)
      exact y.elim this.1.not_gt this.2.not_ge) m) (span_mono (by rintro _ ⟨u, rfl⟩; exact ⟨_, iG ⟨u, rfl⟩, rfl⟩)) (fun N m W le w => (span_le (p := W.compatibleMaps W)).2 (by
      rintro _ ⟨u, rfl⟩ x o
      have k : ∀ x ∈ W, ∀ y, (fun z => ι (Δ x) (y, z)) ∈ W.map F ∧ (fun z => ι (Δ x) (z, y)) ∈ W.map F := fun x o y => (map₂_le (r := (W.map F).comap (funLeft _ _ (y, ·) ∘ₗ ι) ⊓ (W.map F).comap (funLeft _ _ (·, y) ∘ₗ ι))).2
        (fun g u h v => ⟨⟨F g y • h, W.smul_mem _ v, funext fun z => by simp [hι]⟩, F h y • g, W.smul_mem _ u, funext fun z => by simp [hι, mul_comm]⟩) (w ⟨x, o, rfl⟩)
      obtain ⟨_, y, e⟩ := (W.map F).closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 (td _ (sm _ (iG ⟨u, rfl⟩)).1 x)) (.of_forall fun n => (W.map F).smul_mem _ (show (fun y => F x ((MulAut.conj u.1 ^ p ^ n) y) - F x y) ∈ W.map F by
        rw [← map_pow, ← Subgroup.coe_pow]
        generalize u ^ p ^ n = u
        obtain ⟨y, y1, y2⟩ := (k x o u).1
        convert add_mem (mem_map_of_mem y1) (k _ (add_mem o y1) u⁻¹).2 using 2 with z
        by_cases g : z ∈ U
        · simp [hD, y2, g, mul_mem g (inv_mem u.2), (hP x).1 (le o) 1 (.inr rfl), mul_assoc]; ring
        simp [hD, y2, g, (hP x).1 (le o) _ (.inl g), (hP x).1 (le o) (u.1 * z * u.1⁻¹) (.inl (by rwa [mul_mem_cancel_right (inv_mem u.2), mul_mem_cancel_left u.2]))]))
      exact mem_comap.2 (by rw [← i e]; exact y)) m) Lκ hL (fun N m => by
      obtain ⟨π, hπ⟩ : ∃ π : End ℂ_[p] (End ℂ_[p] (Fin d → ℂ_[p])), ∀ N, Lκ.foldr (fun κ A => A * L s - L s * A - κ • A) N = π N := Lκ.rec ⟨1, fun _ => rfl⟩ fun κ _ ⟨π, e⟩ => ⟨(mulRight _ (L s) - mulLeft _ (L s) - κ • 1) * π, fun N => by simp [e]⟩
      induction m using span_induction with
      | zero => exact ⟨0, zero_mem _, by simp [hπ]⟩
      | add _ _ _ _ u v => obtain ⟨_, u, u'⟩ := u; obtain ⟨_, v, v'⟩ := v; exact ⟨_, add_mem u v, fun x o => by simp only [hπ] at *; simp [u' x o, v' x o]⟩
      | smul e _ _ u => obtain ⟨_, u, u'⟩ := u; exact ⟨_, smul_mem _ e u, fun x o => by simp only [hπ] at *; simp [u' x o]⟩
      | mem _ m =>
        obtain ⟨k, m, rfl⟩ := m
        obtain ⟨g, h, e⟩ := gc k m
        have l : ∀ k : G, L k ∈ span ℂ_[p] (L '' G) := fun k => subset_span ⟨k, k.2, rfl⟩
        refine ⟨_, add_mem_sup (sum_mem (t := g.support) fun z _ => smul_mem _ (g z) (sub_mem (mul_mem_mul (l z.1) (l z.2)) (mul_mem_mul (l z.2) (l z.1)))) (sum_mem (t := h.support) fun z _ => smul_mem _ (h z) (subset_span ⟨z, rfl⟩)), fun x o => i ?_⟩
        rw [← (Lκ.rec (lG k m) fun κ _ ih x => by simp [br, lF s ss, ih] : ∀ x, Lκ.foldr (fun κ A => br A (lg s) - κ • A) (lg k) (F x) = F (Lκ.foldr (fun κ A => A * L s - L s * A - κ • A) (L k) x)), e _ ((jP x).1 o).1 ((jP x).1 o).2.1 ((jP x).1 o).2.2.2]
        simp [Finsupp.sum, br, fun k : G => lG k k.2, fun u => lG _ (iG ⟨u, rfl⟩)])
    (span_le.2 fun x m => ⟨⟨(pb hH cH m).1, ii (funext fun z => (sw _ _).trans (by
      simp only [hD, Prod.fst_swap, Prod.snd_swap, and_comm (a := z.2 ∈ U)]
      split_ifs with o
      exacts [by rw [sy _ m ⟨_, o.2⟩ ⟨_, o.1⟩]; ring, rfl]))⟩, (pb hH cH m).2⟩) (span_le.2 (pb hV cV)) (subset_span ⟨t, tG, rfl⟩) (subset_span fV)
  have : ∀ y z : U, lg t (F x) (y * z) - lg t (F x) (z * y) = ι (Δ v) (y, z) - ι (Δ v) (z, y) := fun y z => by
    have := sw (Δ h) (y, z)
    simp only [h1, hD, lG t tG, e, map_add, Pi.add_apply, y.2, z.2, Prod.swap, and_self, if_true] at this ⊢
    linear_combination this
  simp only [this]
  refine (map₂_le (r := ker (a.sum fun y u => b.sum fun z w => (u * w) • (((proj (y.1, z.1) : (Y.Q × Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) - proj (z.1, y.1)) ∘ₗ ι)))).2 (fun g _ h m => ?_) v1 |>.symm.trans (by simp [Finsupp.sum]) |>.symm
  obtain ⟨u, w⟩ := ab _ ((hi r).ge (mem_map_of_mem m))
  have : (a.sum fun y u => u * F g y) * (b.sum fun y u => u * F h y) - (a.sum fun y u => u * F h y) * (b.sum fun y u => u * F g y) = 0 := by rw [u, w]; ring
  simp only [Finsupp.sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib] at this
  simpa [Finsupp.sum, hι, mul_sub, mul_comm, mul_left_comm, mul_assoc] using this
end ProPGrothendieck.SO.A.U
