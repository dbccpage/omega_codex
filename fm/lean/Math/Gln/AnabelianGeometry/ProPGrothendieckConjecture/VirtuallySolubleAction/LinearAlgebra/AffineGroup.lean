import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology
open scoped Classical
variable {U M N W T J : Type} [Group U] [Ring M] [Ring N] [AddCommGroup W] [Module N W]
theorem cocycle_apply_one_eq_zero {ψ : U → N} (e : ψ 1 = 1) {b : U → W} (h : ∀ s t, b (s * t) = b s + ψ s • b t) : b 1 = 0 := by simpa [e] using h 1 1
section
variable [Fintype J] (ρ : U →* M) (φ : T → M →+* N) (B : T → U → W) (x : J → U) (A : AddSubgroup M) (h0 : 1 ∈ A) (h1 : ∀ y, ∀ a ∈ A, ρ y * a ∈ A) (hB : ∀ τ s t, B τ (s * t) = B τ s + φ τ (ρ s) • B τ t)
include h0 h1 hB
theorem exists_subgroup_mem_iff_sum_smul : ∃ D : Subgroup U, (∀ j, x j ∈ D) ∧ ∀ y, y ∈ D ↔ ∃ α : J → A, ∀ τ, B τ y = ∑ j, φ τ (α j) • B τ (x j) := by
  have b1 := fun τ => cocycle_apply_one_eq_zero (ψ := fun s => φ τ (ρ s)) (by simp) (hB τ)
  refine ⟨⟨⟨⟨{y | ∃ α : J → A, ∀ τ, B τ y = ∑ j, φ τ (α j) • B τ (x j)}, fun {s t} ⟨α, a⟩ ⟨β, b⟩ => ⟨fun j => α j + ⟨_, h1 s _ (β j).2⟩, fun τ => ?_⟩⟩, 0, fun τ => by simp [b1]⟩,
    fun {s} ⟨α, a⟩ => ⟨fun j => -⟨_, h1 s⁻¹ _ (α j).2⟩, fun τ => ?_⟩⟩, fun j => ⟨Pi.single j ⟨1, h0⟩, fun τ => ?_⟩, fun _ => .rfl⟩
  · rw [hB, a, b]
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  · have := hB τ s⁻¹ s
    rw [inv_mul_cancel, b1, a] at this
    rw [eq_neg_of_add_eq_zero_left this.symm]
    simp [Finset.smul_sum, mul_smul]
  · rw [Finset.sum_eq_single j (fun i _ n => by simp [n]) (by simp)]
    simp
theorem exists_sum_smul_of_topologically_generates [TopologicalSpace U] [TopologicalSpace M] [TopologicalSpace W] [T2Space W] [ContinuousAdd W] (c : IsCompact (A : Set M)) (c1 : ∀ τ, Continuous (B τ)) (c2 : ∀ τ (w : W), Continuous fun m => φ τ m • w)
    (dn : ∀ D : Subgroup U, IsClosed (D : Set U) → (∀ j, x j ∈ D) → ∀ y, y ∈ D) (y : U) : ∃ α : J → A, ∀ τ, B τ y = ∑ j, φ τ (α j) • B τ (x j) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 c
  obtain ⟨D, m, e⟩ := exists_subgroup_mem_iff_sum_smul ρ φ B x A h0 h1 hB
  refine (e y).1 (dn D ?_ m y)
  rw [show (D : Set U) = Prod.fst '' ⋂ τ, {z : U × (J → A) | B τ z.1 = ∑ j, φ τ (z.2 j) • B τ (x j)} from Set.ext fun y => (e y).trans (by simp)]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_iInter fun τ => isClosed_eq ((c1 τ).comp continuous_fst) (continuous_finsetSum _ fun j _ => (c2 τ _).comp (by fun_prop)))
end
theorem exists_compact_addSubgroup_mul_stable [TopologicalSpace M] [IsTopologicalRing M] [T2Space M] (ρ : U →* M) (K : AddSubgroup M) (c : IsCompact (K : Set M)) (m : ∀ y, ρ y ∈ K) :
    ∃ A ≤ K, IsCompact (A : Set M) ∧ 1 ∈ A ∧ ∀ y, ∀ a ∈ A, ρ y * a ∈ A := by
  have l : (AddSubgroup.closure (Set.range ρ)).topologicalClosure ≤ K := AddSubgroup.topologicalClosure_minimal _ ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 m)) c.isClosed
  have i : ∀ y, ρ y ∈ (AddSubgroup.closure (Set.range ρ)).topologicalClosure := fun y => AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨y, rfl⟩)
  refine ⟨_, l, c.of_isClosed_subset isClosed_closure l, map_one ρ ▸ i 1, fun y a o => ?_⟩
  generalize hA : (AddSubgroup.closure (Set.range ρ)).topologicalClosure = A at i ⊢
  have : IsClosed (A : Set M) := hA ▸ isClosed_closure
  exact AddSubgroup.topologicalClosure_minimal (t := A.comap (AddMonoidHom.mulLeft (ρ y))) _
    ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z => show ρ y * ρ z ∈ A from map_mul ρ y z ▸ i _)) (this.preimage (continuous_const_mul (ρ y))) o
section
variable {ψ : U →* N} {A : AddSubgroup W} (hA : ∀ v, ∀ a ∈ A, ψ v • a ∈ A)
def affineSemidirectGroup (_ : ∀ v, ∀ a ∈ A, ψ v • a ∈ A) : Type := A × U
instance vkG : Group (affineSemidirectGroup hA) where
  mul a b := (a.1 + ⟨_, hA a.2 _ b.1.2⟩, a.2 * b.2)
  one := (0, 1)
  inv a := (-⟨_, hA a.2⁻¹ _ a.1.2⟩, a.2⁻¹)
  mul_assoc a b c := Prod.ext (Subtype.ext (show a.1.1 + ψ a.2 • b.1.1 + ψ (a.2 * b.2) • c.1.1 = a.1.1 + ψ a.2 • (b.1.1 + ψ b.2 • c.1.1) by rw [map_mul, mul_smul, smul_add, add_assoc])) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Subtype.ext (show 0 + ψ 1 • a.1.1 = a.1.1 by simp)) (one_mul a.2)
  mul_one a := Prod.ext (Subtype.ext (show a.1.1 + ψ a.2 • (0 : W) = a.1.1 by simp)) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (neg_add_cancel _) (inv_mul_cancel a.2)
variable [TopologicalSpace U] [TopologicalSpace W]
instance vkT : TopologicalSpace (affineSemidirectGroup hA) := inferInstanceAs (TopologicalSpace (A × U))
variable [IsTopologicalAddGroup W] [IsTopologicalGroup U] [CompactSpace U] [TotallyDisconnectedSpace U] [CompactSpace A] [TotallyDisconnectedSpace W]
include hA in
theorem exists_continuous_cocycle_with_values₂ {p g : ℕ} [Fact p.Prime] (cψ : Continuous fun z : U × W => ψ z.1 • z.2) (hp : ∀ a : W, Tendsto (fun n => p ^ n • a) atTop (𝓝 0)) (hV : ProP p U) {x : Fin g ⊕ Fin g → U} (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
    (w : Fin g ⊕ Fin g → A) (hw : ∀ B : FreeGroup _ → W, (∀ s t, B (s * t) = B s + ψ (FreeGroup.lift x s) • B t) → (∀ i, B (.of i) = w i) → B (rel (.of ∘ .inl) (.of ∘ .inr)) = 0) :
    ∃ b : U → W, Continuous b ∧ (∀ s t, b (s * t) = b s + ψ s • b t) ∧ b ∘ x = fun i => (w i).1 := by
  have c1 : Continuous fun a : affineSemidirectGroup hA => a.1 := continuous_fst
  have c2 : Continuous fun a : affineSemidirectGroup hA => a.2 := continuous_snd
  have : IsTopologicalGroup (affineSemidirectGroup hA) :=
    { continuous_mul := ((c1.comp continuous_fst).add ((cψ.comp ((c2.comp continuous_fst).prodMk (continuous_subtype_val.comp (c1.comp continuous_snd)))).subtype_mk _)).prodMk
        ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := ((cψ.comp (c2.inv.prodMk (continuous_subtype_val.comp c1))).subtype_mk _).neg.prodMk c2.inv }
  have : CompactSpace (affineSemidirectGroup hA) := inferInstanceAs (CompactSpace (A × U))
  have : TotallyDisconnectedSpace (affineSemidirectGroup hA) := inferInstanceAs (TotallyDisconnectedSpace (A × U))
  let π : affineSemidirectGroup hA →* U := .mk' (·.2) fun _ _ => rfl
  let ι : U →* affineSemidirectGroup hA := .mk' (fun v => (0, v)) fun u v => Prod.ext (Subtype.ext (show (0 : W) = 0 + ψ u • 0 by simp)) rfl
  let κ : Multiplicative A →* affineSemidirectGroup hA := .mk' (fun a => (a.toAdd, 1)) fun u v => Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 • v.toAdd.1 by simp)) (mul_one _).symm
  have hG : ProP p (affineSemidirectGroup hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨e, he⟩ := hV (N.comap ι) (o.preimage (continuous_const.prodMk continuous_id)) inferInstance
    have a : ι (π (q ^ p ^ e)) ∈ N := map_pow π q _ ▸ he ▸ (N.comap ι).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * ι (π (q ^ p ^ e)) :=
      ⟨.ofAdd (q ^ p ^ e).1, Prod.ext (Subtype.ext (show _ = (q ^ p ^ e).1.1 + ψ 1 • (0 : W) by simp)) (one_mul _).symm⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (hp b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N (ι _) = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  have co : ∀ u v : affineSemidirectGroup hA, (u * v).1.1 = u.1.1 + ψ (π u) • v.1.1 := fun _ _ => rfl
  let z : _ → affineSemidirectGroup hA := fun i => (w i, x i)
  have l : π.comp (FreeGroup.lift z) = FreeGroup.lift x := FreeGroup.ext_hom _ _ fun i => by simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]; rfl
  have r := hw (fun s => (FreeGroup.lift z s).1.1) (fun s t => by rw [map_mul, co, ← l]; rfl) fun i => by rw [FreeGroup.lift_apply_of]
  rw [← ProSigmaSurfaceGroups.rel_comp_map] at r
  simp only [Function.comp_def, FreeGroup.lift_apply_of] at r
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) hs (z ∘ .inl) (z ∘ .inr) (Prod.ext (Subtype.ext r) ((ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans hs.2.1))
  have s3 : ∀ i, s (x i) = z i := by
    rintro (i | i)
    exacts [congrFun s2 (.inl i), congrFun s2 (.inr i)]
  have s4 : π.comp s = .id U := (HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hV) hs _ _ hs.2.1).unique ⟨c2.comp s1, funext (by rintro (i | i) <;> exact congrArg π (s3 _))⟩ ⟨continuous_id, rfl⟩
  exact ⟨fun v => (s v).1.1, continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have := co (s u) (s v)
    rwa [← map_mul, show π (s u) = u from DFunLike.congr_fun s4 u] at this, funext fun i => congrArg (·.1.1) (s3 i)⟩
end
theorem exists_tensor_extension_matrix_hom {R I : Type} [CommRing R] [Fintype I] (θ : I → U →* R) (ω : U →* R) (g : I → U → R) (h : ∀ i s t, g i (s * t) = g i s + θ i s * g i t) :
    ∃ ρ : U →* Matrix (Finset I) (Finset I) R, ∀ y S K, ρ y S K = if K ⊆ S then ω y * (∏ i ∈ K, θ i y) * ∏ i ∈ S \ K, g i y else 0 := by
  let m : U → Matrix (Finset I) (Finset I) R := fun y => .of fun S K => ω y * ∏ i, if i ∈ K then if i ∈ S then θ i y else 0 else if i ∈ S then g i y else 1
  have e : ∀ y S K, m y S K = if K ⊆ S then ω y * (∏ i ∈ K, θ i y) * ∏ i ∈ S \ K, g i y else 0 := fun y S K => by
    show ω y * _ = _
    split_ifs with o
    · rw [mul_assoc, ← Fintype.prod_ite_mem K, ← Fintype.prod_ite_mem (S \ K), ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      by_cases a : i ∈ K
      · simp [a, o a]
      · simp [a]
    · obtain ⟨i, a, b⟩ := Finset.not_subset.1 o
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a, b]), mul_zero]
  refine ⟨⟨⟨m, Matrix.ext fun S K => ?_⟩, fun s t => Matrix.ext fun S K => ?_⟩, e⟩
  · rw [e, Matrix.one_apply]
    by_cases o : S = K
    · simp [o]
    rw [if_neg o, ite_eq_right_iff]
    intro l
    obtain ⟨i, a⟩ := Finset.sdiff_nonempty.2 fun l' => o (l'.antisymm l)
    rw [Finset.prod_eq_zero a (twistedCocycle_one (h i)), mul_zero]
  have k : ∀ f f' : I → R, ∑ L : Finset I, ∏ i, (if i ∈ L then f i else f' i) = ∏ i, (f i + f' i) := fun f f' => by
    rw [Fintype.prod_add]
    exact Finset.sum_congr rfl fun L _ => by rw [← Finset.prod_mul_prod_compl L]; congr 1 <;> exact Finset.prod_congr rfl fun i o => by simp_all
  have := k (fun i => (if i ∈ S then θ i s else 0) * if i ∈ K then θ i t else g i t) fun i => (if i ∈ S then g i s else 1) * if i ∈ K then 0 else 1
  simp only [m, Matrix.mul_apply, Matrix.of_apply, mul_mul_mul_comm (ω s), ← Finset.prod_mul_distrib, ← Finset.mul_sum, map_mul ω]
  refine congrArg _ (((Finset.prod_congr rfl fun i _ => ?_).trans this.symm).trans (Finset.sum_congr rfl fun L _ => Finset.prod_congr rfl fun i _ => ?_))
  · split_ifs <;> simp [h, add_comm]
  · split_ifs <;> rfl
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
set_option maxHeartbeats 800000 in
theorem tensorExtensionFoxMatrices_holds : TensorExtensionFoxMatrices := by
  intro p hp Q _ _ _ _ _ _ _ _ _ _ _ hQ _ _ _ U h x χ V _ _ _ uv fv I _ θ ω g hθ hω
  have ub := ub_of_uv hQ uv
  have := ub.1
  obtain ⟨a1, a2, a3, n, x', χ', a4⟩ := id fv
  let θ₀ : V →* Br p V := ⟨⟨fun y => ⟨fun Ψ => Ψ.1 y, Algebra.subset_adjoin ⟨fun ψ => ψ y, Submodule.subset_span ⟨fun _ => .single y 1, fun ψ _ => by simp⟩, rfl⟩⟩, boundedFunctionRing_ext fun Ψ => map_one Ψ.1⟩,
    fun s t => boundedFunctionRing_ext fun Ψ => map_mul Ψ.1 s t⟩
  obtain ⟨e, ce, he⟩ := exists_continuous_ringHom_comp_eq (θ := θ₀) (j := id) (ζ := 1) ⟨a1, a2, a3, a4⟩ fv continuous_id (IsLocallyConstant.const 1) fun Ψ y => (mul_one _).symm
  have : IsTopologicalRing (Br p V) := inferInstanceAs (IsTopologicalRing (Br p V).toSubring)
  let _ := e.toAlgebra
  have : ContinuousSMul (MvPowerSeries (Fin n) ℤ_[p]) (Br p V) := ⟨(ce.comp continuous_fst).mul continuous_snd⟩
  have : CompactSpace (MvPowerSeries (Fin n) ℤ_[p]) := Pi.compactSpace
  let Bd : (U → Br p V) → Prop := fun f => Continuous f ∧ ∃ P : Submodule (MvPowerSeries (Fin n) ℤ_[p]) (Br p V), P.FG ∧ ∀ y, f y ∈ P
  have b0 : ∀ c, Bd fun _ => c := fun c => ⟨continuous_const, _, Submodule.fg_span_singleton c, fun _ => Submodule.mem_span_singleton_self c⟩
  have b1 : ∀ f f', Bd f → Bd f' → Bd (f * f') := fun f f' ⟨c, P, a, b⟩ ⟨c', P', a', b'⟩ => ⟨c.mul c', _, a.mul a', fun y => Submodule.mul_mem_mul (b y) (b' y)⟩
  have ct : ∀ f : U → Br p V, (∀ Ψ, Continuous (vl Ψ ∘ f)) → Continuous f := fun f c => continuous_induced_rng.2 (continuous_pi c)
  have b2 : ∀ θ : U →* Br p V, (∃ (j : U → V) (ζ : Pt p U), Continuous j ∧ ζ ∈ FiniteOrderCharacters₂ p U ∧ ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) * ζ y) → Bd θ := fun θ ⟨j, ζ, c, z, o⟩ => by
    have f := IsLocallyConstant.range_finite z
    have := f.to_subtype
    choose a r using fun t : Set.range ζ => exists_padicAlgCl_eq_of_mem_finite_range f t.2
    refine ⟨ct _ fun Ψ => ((Ψ.2.comp c).mul (IsLocallyConstant.continuous z)).congr fun y => (o Ψ y).symm, _, Submodule.fg_span (Set.finite_range fun t => algebraMap _ (Br p V) (a t)), fun y => ?_⟩
    rw [show θ y = χ' (j y) • algebraMap _ (Br p V) (a ⟨_, y, rfl⟩) from boundedFunctionRing_ext fun Ψ => (o Ψ y).trans (congrArg₂ _ (congrArg (vl Ψ) (DFunLike.congr_fun he (j y))).symm (r ⟨_, y, rfl⟩).symm)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have zc := fun i => continuous_and_cocycle_of_mem_Zc₂ (show g i ∈ ContinuousTwistedCocycles (θ i) from Submodule.span_le.2 (fun s o => by exact Submodule.subset_span ⟨ct s fun Ψ => (continuous_and_cocycle_of_mem_Zc₂ (o Ψ)).1, fun u v => boundedFunctionRing_ext fun Ψ => (continuous_and_cocycle_of_mem_Zc₂ (o Ψ)).2 u v⟩) (hθ i).2)
  have b3 : ∀ i, Bd (g i) := fun i => by
    obtain ⟨-, P, a, b⟩ := b2 _ (hθ i).1
    obtain ⟨A, l, c, o, s⟩ := exists_compact_addSubgroup_mul_stable (θ i) P.toAddSubgroup (Submodule.isCompact_of_fg a) b
    refine ⟨(zc i).1, _, a.mul (Submodule.fg_span (Set.finite_range (g i ∘ x))), fun y => ?_⟩
    obtain ⟨α, q⟩ := exists_sum_smul_of_topologically_generates (θ i) (fun _ : Unit => .id _) (fun _ => g i) x A o s (fun _ => (zc i).2) c (fun _ => (zc i).1) (fun _ w => continuous_mul_const w) (mem_closed_subgroup_of_generators_mem₄ ub) y
    rw [q ()]
    exact sum_mem fun j _ => Submodule.mul_mem_mul (l (α j).2) (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, hρ⟩ := exists_tensor_extension_matrix_hom θ ω g fun i => (zc i).2
  have b4 : ∀ S K, Bd (ρ · S K) := fun S K => by
    simp only [hρ]
    split_ifs
    · simp only [← Finset.prod_apply]
      exact b1 _ _ (b1 _ _ (b2 _ hω) (Finset.prod_induction _ Bd b1 (b0 1) fun i _ => b2 _ (hθ i).1)) (Finset.prod_induction _ Bd b1 (b0 1) fun i _ => b3 i)
    · exact b0 0
  choose cρ P P1 P2 using b4
  obtain ⟨A, -, c, o, s⟩ := exists_compact_addSubgroup_mul_stable ρ (AddSubgroup.pi Set.univ fun S => AddSubgroup.pi Set.univ fun K => (P S K).toAddSubgroup) (by exact isCompact_univ_pi fun S => isCompact_univ_pi fun K => Submodule.isCompact_of_fg (P1 S K))
    (by exact fun y S _ K _ => P2 S K y)
  obtain ⟨φ, hφ⟩ : ∃ φ : ContinuousCharacterPoint p V → Matrix (Finset I) (Finset I) (Br p V) →+* Module.End ℂ_[p] (Finset I → ℂ_[p]), ∀ Ψ m w, φ Ψ m • w = (m.map (vl Ψ)).mulVec w :=
    ⟨fun Ψ => Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (vl Ψ).mapMatrix, fun _ _ _ => rfl⟩
  have cφ : ∀ Ψ, Continuous fun z : _ × (Finset I → ℂ_[p]) => φ Ψ z.1 • z.2 := fun Ψ => by
    simp only [hφ]
    exact (continuous_fst.matrix_map (continuous_boundedFunctionRing_value Ψ)).matrix_mulVec continuous_snd
  have zv : ∀ Ψ b, IsTensorCocycle (fun i => (vl Ψ).toMonoidHom.comp (θ i)) (fun i => vl Ψ ∘ g i) ((vl Ψ).toMonoidHom.comp ω) b ↔ Continuous b ∧ ∀ s t, b (s * t) = b s + φ Ψ (ρ s) • b t := fun Ψ b =>
    and_congr_right' (forall₂_congr fun s t => Eq.congr_right (congrArg _ (funext fun S => by
      rw [hφ, tv, ← Fintype.sum_ite_mem]
      refine Finset.sum_congr rfl fun K _ => ?_
      simp only [Matrix.map_apply, hρ, Finset.mem_powerset]
      split_ifs <;> simp)))
  choose α hα using exists_sum_smul_of_topologically_generates ρ (fun τ : {τ : ContinuousCharacterPoint p V × (U → Finset I → ℂ_[p]) // Continuous τ.2 ∧ ∀ s t, τ.2 (s * t) = τ.2 s + φ τ.1 (ρ s) • τ.2 t} => φ τ.1.1) (·.1.2) x A o s (·.2.2) c (·.2.1)
    (fun τ w => (cφ _).comp (Continuous.prodMk_left w)) (mem_closed_subgroup_of_generators_mem₄ ub)
  obtain ⟨D, d1, d2⟩ := exists_subgroup_mem_iff_sum_smul (ρ.comp (FreeGroup.lift x)) (fun τ : {τ : ContinuousCharacterPoint p V × (_ → Finset I → ℂ_[p]) // ∀ s t, τ.2 (s * t) = τ.2 s + φ τ.1 (ρ (FreeGroup.lift x s)) • τ.2 t} => φ τ.1.1) (·.1.2) .of ⊤ trivial
    (fun _ _ _ => trivial) (·.2)
  obtain ⟨δ, hδ⟩ := (d2 (rel (.of ∘ .inl) (.of ∘ .inr))).1 (((FreeGroup.closure_range_of _).ge.trans ((Subgroup.closure_le D).2 (Set.range_subset_iff.2 d1))) trivial)
  refine ⟨fun y j => α y j, fun j => δ j, ?_⟩
  rintro Ψ _ rfl
  simp only [zv, ← hφ]
  refine ⟨fun b q y => hα y ⟨(Ψ, b), q⟩, fun w => ⟨fun q => ?_, ?_⟩⟩
  · have : CompactSpace A := isCompact_iff_compactSpace.1 c
    let L : (_ → A) →+ Finset I → ℂ_[p] := .mk' (fun β => ∑ j, φ Ψ (β j) • w j) fun β γ => by simp only [Pi.add_apply, AddSubgroup.coe_add, map_add, add_smul, Finset.sum_add_distrib]
    have hL : ∀ β, L β = ∑ j, φ Ψ (β j) • w j := fun _ => rfl
    have cL : Continuous L := show Continuous fun β : _ → A => ∑ j, φ Ψ (β j) • w j from continuous_finsetSum _ fun j _ => (cφ Ψ).comp ((continuous_subtype_val.comp (continuous_apply j)).prodMk continuous_const)
    have : CompactSpace L.range := isCompact_iff_compactSpace.1 (isCompact_range cL)
    obtain ⟨b, q1, q2, q3⟩ := exists_continuous_cocycle_with_values₂ (ψ := (φ Ψ).toMonoidHom.comp ρ) (A := L.range) (by
        rintro y _ ⟨β, rfl⟩
        exact ⟨fun j => ⟨_, s y _ (β j).2⟩, by rw [hL, hL, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_smul]; rfl⟩)
      ((cφ Ψ).comp ((continuous_matrix cρ).prodMap continuous_id)) (fun a => by
        simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, zero_smul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (by
          rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one)).smul_const a) ub.2.2.1 uv.2.1
      (fun j => ⟨w j, Pi.single j ⟨1, o⟩, by rw [hL, Finset.sum_eq_single j (fun i _ n => by simp [n]) (by simp)]; simp⟩) fun B k1 k2 => (hδ ⟨(Ψ, B), k1⟩).trans (by simpa only [k2] using q)
    exact ⟨b, ⟨q1, q2⟩, q3⟩
  rintro ⟨b, q, rfl⟩
  have := hδ ⟨(Ψ, b ∘ FreeGroup.lift x), fun s t => (congrArg b (map_mul _ s t)).trans (q.2 _ _)⟩
  simp only [Function.comp_apply, ← ProSigmaSurfaceGroups.rel_comp_map, FreeGroup.lift_apply_of] at this ⊢
  rw [← this, ← cocycle_apply_one_eq_zero (ψ := fun s => φ Ψ (ρ s)) (by simp) q.2, ← uv.2.1.2.1]
  simp only [Function.comp_def, FreeGroup.lift_apply_of]
theorem tensorExtensionFoxMatrices_of (_ : SectionsFoxVectorsFibres) : TensorExtensionFoxMatrices := tensorExtensionFoxMatrices_holds
end ProPGrothendieck.VirtuallySolubleAction
