import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FiniteOrderCharacterKernel

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open scoped Pointwise Matrix

theorem finrank_submodule_le_of_le {C V : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] {S T : Submodule C V} (h : S ≤ T) :
    Module.finrank C S ≤ Module.finrank C T := Submodule.finrank_mono h

theorem finrank_prod_top_eq_add_one {C V : Type} [Field C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] (S : Submodule C V) :
    Module.finrank C (S.prod (⊤ : Submodule C C)) = Module.finrank C S + 1 := by
  have e : LinearMap.range (S.subtype.prodMap (LinearMap.id : C →ₗ[C] C)) = S.prod ⊤ := by simp
  rw [← e, LinearMap.finrank_range_of_inj (Subtype.val_injective.prodMap Function.injective_id), Module.finrank_prod, Module.finrank_self]

section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E} {h : ℕ}

theorem zc_one_of_mem_wk {O : Subgroup Y.Q} {k : ℕ} {l : Y.Q → ℂ_[p]} (hl : l ∈ Z.WeightHomSpan₂ A O k) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l :=
  (Submodule.span_le (p := characterCocycles O 1 (cocycle_trivial_character O))).2 (fun _ h => h.1) hl

theorem continuous_kappa_apply₂ (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  rw [this]
  have := Z.con.1
  fun_prop

theorem kappa_j_apply_eq_mul_mul_inv (o u : Y.Q) : Z.κ (Z.j o) u = o * u * o⁻¹ := Z.con.2.1 (by rw [(Z.inn _ _).1]; simp)

theorem sy_eq_zero_of_mem_weight_one (sh : SystemActionOnSecondHomology) (wk : WeightSpaceProperties) (lo : Z.Lo A) (h2 : Z.HoldsNearOne A Z.H2) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x)
    (l : Y.Q → ℂ_[p]) (hl : l ∈ Z.WeightHomSpan₂ A O 1) (m : Y.Q → ℂ_[p]) (hm : m ∈ Z.WeightHomSpan₂ A O 1) : sy (l ∘ x) (m ∘ x) = 0 := by
  have xo : ∀ i, x i ∈ O := fun i => by obtain ⟨z, hz, -⟩ := hx.2; rw [hz]; exact (z i).2
  let B := (symplecticPairingBilin ℂ_[p] h).compl₁₂ (LinearMap.funLeft ℂ_[p] ℂ_[p] x) (LinearMap.funLeft ℂ_[p] ℂ_[p] x)
  change B l m = 0
  induction hl using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]
  | mem l hl =>
  induction hm using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]
  | mem m hm =>
  change sy (l ∘ x) (m ∘ x) = 0
  obtain ⟨U1, h1⟩ := hl.2
  obtain ⟨U2, h3⟩ := hm.2
  obtain ⟨U3, h4⟩ := h2
  refine inv_eq_zero.1 ((wk p Y Z A lo).1 _ ⟨U1 ⊓ U2 ⊓ U3, fun e he hU u hu => ?_⟩)
  have e1 : e ∈ U1 := hU.1.1
  have e2 : e ∈ U2 := hU.1.2
  have hs := (sh p Y O h x hx).2 (Z.κ e) _ (continuous_kappa_apply₂ e) (fun v => ⟨fun hv => by
    simpa using (h1 e⁻¹ (A.inv_mem he) (inv_mem e1) _ hv).1, fun hv => (h1 e he e1 v hv).1⟩) (h4 e he hU.2) l m hl.1 hm.1
  have u0 : u ≠ 0 := by rw [hu]; exact ((Units.isUnit _).map (zC p)).ne_zero
  have : sy (l ∘ Z.κ e ∘ x) (m ∘ Z.κ e ∘ x) = u * u * Z.pr e • sy (l ∘ x) (m ∘ x) := by
    simp only [sy, Function.comp, padicAbsGalois_smul_def, map_sum, Finset.mul_sum, map_sub, map_mul, (h1 e he e1 _ (xo _)).2, (h3 e he e2 _ (xo _)).2, ← hu]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← hu, mul_assoc] at hs
  have hs' := mul_left_cancel₀ u0 hs
  rw [padicAbsGalois_smul_def] at hs' ⊢
  rw [map_inv₀]
  conv_rhs => rw [← hs', mul_inv, mul_inv_cancel_left₀ u0]

theorem mem_wk_zero_of_mem_wk_zero_openSubgroup (wk : WeightSpaceProperties) (lo : Z.Lo A) (we : Z.HasWeightsZeroOne₂ A) (O N : OpenSubgroup Y.Q) {l : Y.Q → ℂ_[p]} (hl : NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l)
    (hN : l ∈ Z.WeightHomSpan₂ A N 0) : l ∈ Z.WeightHomSpan₂ A O 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (we O l hl)
  have w := (wk p Y Z A lo).2
  refine add_mem ha ((w O).2.1 _ _ fun u hu => ?_)
  have z := (w (N ⊓ O)).1 b ⟨by simpa using sub_mem ((w N).2.2.1 _ inf_le_left 0 hN) ((w O).2.2.1 _ inf_le_right 0 ha), (w O).2.2.1 _ inf_le_right 1 hb⟩
  obtain ⟨n, n0, -, hn⟩ := (N ⊓ O).toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite u
  have := z hn
  rw [cocycle_one_apply_pow (zc_one_of_mem_wk hb) hu] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0.ne')

theorem comp_conj_mem_wk (wk : WeightSpaceProperties) (lo : Z.Lo A) (N : OpenSubgroup Y.Q) (o : Y.Q) (ho : ∀ u, o * u * o⁻¹ ∈ N.toSubgroup ↔ u ∈ N.toSubgroup) (k : ℕ) (l : Y.Q → ℂ_[p])
    (hl : l ∈ Z.WeightHomSpan₂ A N k) : l ∘ MulAut.conj o ∈ Z.WeightHomSpan₂ A N k := by
  have := ((wk p Y Z A lo).2 N).2.2.2 (Z.j o⁻¹) k l hl
  have m : Z.j o⁻¹ ∈ A := lo.2.1 ⟨_, rfl⟩
  have e1 : A.map (MulAut.conj (Z.j o⁻¹)).toMonoidHom = A := by
    ext e
    refine ⟨?_, fun he => ⟨(Z.j o⁻¹)⁻¹ * e * Z.j o⁻¹, A.mul_mem (A.mul_mem (A.inv_mem m) he) m, by simp [mul_assoc]⟩⟩
    rintro ⟨e, he, rfl⟩
    exact A.mul_mem (A.mul_mem m he) (A.inv_mem m)
  have e2 : N.toSubgroup.map (Z.κ (Z.j o⁻¹)).toMonoidHom = N.toSubgroup := by
    ext e
    refine ⟨?_, fun he => ⟨o * e * o⁻¹, (ho e).2 he, (kappa_j_apply_eq_mul_mul_inv _ _).trans (by group)⟩⟩
    rintro ⟨e, he, rfl⟩
    refine (ho _).1 ?_
    change o * Z.κ (Z.j o⁻¹) e * o⁻¹ ∈ _
    rw [kappa_j_apply_eq_mul_mul_inv]
    simpa [mul_assoc] using he
  rw [e1, e2, (Z.inn 1 _).2, ← map_inv, inv_inv] at this
  convert this using 1
  ext u
  rw [kappa_j_apply_eq_mul_mul_inv]
  exact (instMulSemiringActionAbsGaloisPadicComplex.one_smul _).symm

theorem zc_one_of_comp_eq_one (sy : SystemsCocyclesSecondHomology) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) {ψ c : Y.Q → ℂ_[p]} (hc : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (h1 : ψ ∘ x = 1) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c :=
  cocycle_restrict_ker_character hc fun _ hu => ⟨hu, (((sy p Y O).2 h x hx).2.2.1 _ _ _ _ hc (cocycle_trivial_character O) h1).1 hu⟩

theorem exists_continuous_hom_comp_eq (sy : SystemsCocyclesSecondHomology) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (w : Ix h → ℂ_[p]) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = w := by
  obtain ⟨ψ, c, hc, h1, rfl⟩ := (((sy p Y O).2 h x hx).2.1 1 0 (by simp) w).1 (by simp [SeriesGrowthTranscendence.sy])
  exact ⟨c, zc_one_of_comp_eq_one sy hx hc h1, rfl⟩

theorem continuous_hom_comp_conj {N : Subgroup Y.Q} {o : Y.Q} (ho : ∀ u, o * u * o⁻¹ ∈ N ↔ u ∈ N) {l : Y.Q → ℂ_[p]} (hl : NodalCurveWithGroup.IsCharacterCocyclePair N 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair N 1 (l ∘ MulAut.conj o) :=
  ⟨hl.1, hl.2.1.comp (f := fun u => o * u * o⁻¹) (by fun_prop) fun u hu => (ho u).2 hu, rfl, fun u hu v hv => ⟨by simp, by
    simp only [Function.comp, map_mul]
    exact (hl.2.2.2 _ ((ho u).2 hu) _ ((ho v).2 hv)).2⟩⟩

theorem finrank_wk_zero_inf_eigenspace_add (sy : SystemsCocyclesSecondHomology) (sh : SystemActionOnSecondHomology) (wk : WeightSpaceProperties) (lg : EigenspacesIsotropicComplement) (lo : Z.Lo A) (we : Z.HasWeightsZeroOne₂ A) (h2 : Z.HoldsNearOne A Z.H2) (N : OpenSubgroup Y.Q) {y : Ix h → Y.Q}
    (hy : Y.IsSurfaceSystemOf N y) (o : Y.Q) (ho : ∀ u, o * u * o⁻¹ ∈ N.toSubgroup ↔ u ∈ N.toSubgroup) (n : ℕ) (hn : n ≠ 0) (hon : o ^ n ∈ N.toSubgroup) :
    ∃ γ : Module.End ℂ_[p] (Ix h → ℂ_[p]), (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → γ (l ∘ y) = (l ∘ MulAut.conj o) ∘ y) ∧ ∀ z, z ^ n = 1 →
      Module.finrank ℂ_[p] (γ.eigenspace z) ≤ Module.finrank ℂ_[p] ((Z.WeightHomSpan₂ A N 0).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y) ⊓ γ.eigenspace z : Submodule ℂ_[p] _) +
        Module.finrank ℂ_[p] ((Z.WeightHomSpan₂ A N 0).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y) ⊓ γ.eigenspace z⁻¹ : Submodule ℂ_[p] _) := by
  have xo : ∀ i, y i ∈ N.toSubgroup := fun i => by obtain ⟨z, hz, -⟩ := hy.2; rw [hz]; exact (z i).2
  choose M hM using fun i => ((sy p Y N).2 h y hy).2.2.2 _ ((ho _).2 (xo i))
  obtain ⟨γ, hγ⟩ : ∃ γ : Module.End ℂ_[p] (Ix h → ℂ_[p]), ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → γ (l ∘ y) = (l ∘ MulAut.conj o) ∘ y :=
    ⟨Matrix.toLin' (Matrix.of fun i j => zC p (M i j)), fun l hl => funext fun i => (hM i l hl).symm⟩
  have st : ∀ k, ((Z.WeightHomSpan₂ A N k).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y)).map γ ≤ (Z.WeightHomSpan₂ A N k).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y) := by
    rintro k _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨_, comp_conj_mem_wk wk lo N o ho k l hl, (hγ l (zc_one_of_mem_wk hl)).symm⟩
  refine ⟨γ, hγ, fun z hz => lg _ h γ n z _ ((Z.WeightHomSpan₂ A N 1).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y)) hn ?_ hz (fun a b => ?_) ?_ (st 0) (st 1) ?_⟩
  · have : ∀ (i : ℕ) l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → (γ ^ i) (l ∘ y) = (l ∘ MulAut.conj (o ^ i)) ∘ y := by
      intro i
      induction i with
      | zero => intro l _; simp
      | succ i ih =>
        intro l hl
        rw [pow_succ, Module.End.mul_apply, hγ l hl, ih _ (continuous_hom_comp_conj ho hl), pow_succ', map_mul]
        rfl
    refine LinearMap.ext fun w => ?_
    obtain ⟨l, hl, rfl⟩ := exists_continuous_hom_comp_eq sy hy w
    rw [this n l hl]
    ext i
    exact ((cocycle_apply_conj_of_character_eq_one hl hon (xo i) rfl).2).trans (one_mul _)
  · obtain ⟨l, hl, rfl⟩ := exists_continuous_hom_comp_eq sy hy a
    obtain ⟨m, hm, rfl⟩ := exists_continuous_hom_comp_eq sy hy b
    have := (sh p Y N h y hy).2 (MulAut.conj o) 1 (show Continuous fun u => o * u * o⁻¹ by fun_prop) ho ((sh p Y N h y hy).1 o) l m hl hm
    rw [map_one, one_mul] at this
    rw [hγ l hl, hγ m hm]
    exact this
  · rw [← Submodule.map_sup, eq_top_iff]
    intro w _
    obtain ⟨l, hl, rfl⟩ := exists_continuous_hom_comp_eq sy hy w
    exact ⟨l, we N l hl, rfl⟩
  · rintro _ ⟨l, hl, rfl⟩ _ ⟨m, hm, rfl⟩
    exact sy_eq_zero_of_mem_weight_one sh wk lo h2 hy l hl m hm

theorem finrank_eigenspace_add_one_le_finrank_w0 [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (sy : SystemsCocyclesSecondHomology) (wk : WeightSpaceProperties) (lo : Z.Lo A) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (N : OpenSubgroup Y.Q) {k : ℕ} {y : Ix k → Y.Q}
    (hy : Y.IsSurfaceSystemOf N y) {ψ : Y.Q → ℂ_[p]} (hψ : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hζ : ψ ∘ x = algebraMap SeriesGrowthTranscendence.Ab _ ∘ ζ) (hN : ∀ u, u ∈ N.toSubgroup ↔ u ∈ O ∧ ψ u = 1)
    {o : Y.Q} (ho : o ∈ O) (h1 : ψ o ≠ 1) (hg : ∀ u ∈ O, ∃ i : ℕ, ψ u = ψ o ^ i) (hc : ∀ u, o * u * o⁻¹ ∈ N.toSubgroup ↔ u ∈ N.toSubgroup)
    (γ : Module.End ℂ_[p] (Ix k → ℂ_[p])) (hγ : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l → γ (l ∘ y) = (l ∘ MulAut.conj o) ∘ y) :
    Module.finrank ℂ_[p] ((Z.WeightHomSpan₂ A N 0).map (LinearMap.funLeft ℂ_[p] ℂ_[p] y) ⊓ γ.eigenspace (ψ o) : Submodule ℂ_[p] _) + 1 ≤ Module.finrank ℂ_[p] (Z.W0 A O x ζ) := by
  have xo : ∀ i, y i ∈ N.toSubgroup := fun i => by obtain ⟨z, hz, -⟩ := hy.2; rw [hz]; exact (z i).2
  have w := ((wk p Y Z A lo).2 N).2.1 0
  have r := finrank_map_le_finrank_map_of_ker_le (characterCocycles O ψ hψ ⊓ Z.WeightHomSpan₂ A N 0) ((LinearMap.funLeft ℂ_[p] ℂ_[p] y).prod (LinearMap.proj o)) (LinearMap.funLeft ℂ_[p] ℂ_[p] x) fun c hc h0 => by
    have := (((sy p Y O).2 h x hx).2.2.1 _ _ _ _ hc.1 hψ rfl).2 h0
    exact Prod.ext (funext fun i => this ((hN _).1 (xo i)).1) (this ho)
  refine le_trans ?_ (r.trans (finrank_submodule_le_of_le ?_))
  · rw [← finrank_prod_top_eq_add_one]
    refine finrank_submodule_le_of_le ?_
    rintro ⟨_, a⟩ ⟨⟨⟨l, hl, rfl⟩, he⟩, -⟩
    have hl' := zc_one_of_mem_wk hl
    have he' : γ (l ∘ y) = ψ o • (l ∘ y) := Module.End.mem_eigenspace_iff.1 he
    have eq := (((sy p Y N).2 k y hy).2.2.1 _ _ _ _ (continuous_hom_comp_conj hc hl') (zc_one_of_mem_wk (Submodule.smul_mem _ (ψ o) hl)) rfl).2 ((hγ l hl').symm.trans he')
    obtain ⟨c, c1, c2, c3⟩ := exists_cocycle_extending_eigen_hom hψ hN ho h1 hg hl' fun n hn => eq hn
    have m1 : c ∈ characterCocycles O ψ hψ ⊓ Z.WeightHomSpan₂ A N 0 := ⟨c1, by simpa using add_mem hl (w (c - l) fun u hu => sub_eq_zero.2 (c2 hu))⟩
    have m2 : ψ - 1 ∈ characterCocycles O ψ hψ ⊓ Z.WeightHomSpan₂ A N 0 := ⟨cocycle_character_sub_one hψ, w _ fun u hu => sub_eq_zero.2 ((hN u).1 hu).2⟩
    refine ⟨_, add_mem m1 (Submodule.smul_mem _ (a / (ψ o - 1)) m2), Prod.ext (funext fun i => ?_) ?_⟩
    · change c (y i) + a / (ψ o - 1) * (ψ (y i) - 1) = l (y i)
      rw [c2 (xo i), ((hN _).1 (xo i)).2]; ring
    · change c o + a / (ψ o - 1) * (ψ o - 1) = a
      rw [c3, div_mul_cancel₀ _ (sub_ne_zero.2 h1), zero_add]
  · rintro _ ⟨c, hc, rfl⟩
    exact Submodule.subset_span ⟨ψ, c, hc.1, hζ, rfl, N, hc.2⟩
end

theorem dw_of_weightSpaceProperties_of_nodalCurveReduction : SystemsCocyclesSecondHomology → SystemActionOnSecondHomology → WeightSpaceProperties → EigenspacesIsotropicComplement → WeightSpaceDimension := by
  intro sy sh wk lg p _ Y Z A lo _ O h x hx we h2
  obtain ⟨O, rfl⟩ : ∃ O' : OpenSubgroup Y.Q, O'.toSubgroup = O := ⟨⟨O, hx.1⟩, rfl⟩
  have S := (sy p Y O).2 h x hx
  have xo : ∀ i, x i ∈ O.toSubgroup := fun i => by obtain ⟨z, hz, -⟩ := hx.2; rw [hz]; exact (z i).2
  have a1 : algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ (1 : Ix h → SeriesGrowthTranscendence.Ab) = 1 := funext fun i => map_one _
  have W1 : Z.W0 A O x 1 = (Z.WeightHomSpan₂ A O 0).map (LinearMap.funLeft ℂ_[p] ℂ_[p] x) := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨ψ, c, hc, h1, rfl, N, hN⟩
      exact ⟨c, mem_wk_zero_of_mem_wk_zero_openSubgroup wk lo we O N (zc_one_of_comp_eq_one sy hx hc (h1.trans a1)) hN, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact Submodule.subset_span ⟨1, c, zc_one_of_mem_wk hc, a1.symm, rfl, O, hc⟩
  refine ⟨fun m ζ hζ z1 => ?_, ?_, fun l hl => ?_⟩
  · have hp : ∀ i, (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ) i ^ p ^ m = 1 := fun i => by rw [Function.comp, ← map_pow, hζ i, map_one]
    have S2 := S.2.1 _ m hp
    refine ⟨fun v hv => (Submodule.span_le (p := LinearMap.ker (symplecticPairingBilin ℂ_[p] h (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ - 1)))).2 ?_ hv, ?_⟩
    · rintro w ⟨ψ, c, hc, h1, h3, -⟩
      exact (S2 w).2 ⟨ψ, c, hc, h1, h3⟩
    obtain ⟨ψ, c, hψ, h1, -⟩ := (S2 0).1 (by simp [SeriesGrowthTranscendence.sy])
    replace hψ := cocycle_zero_of_cocycle hψ
    have q0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hq : ∀ u ∈ O.toSubgroup, ψ u ^ p ^ m = 1 := fun u hu =>
      (S.2.2.1 _ _ _ _ (cocycle_zero_pow_character hψ (p ^ m)) (cocycle_trivial_character _) (funext fun i => (congrArg (· ^ p ^ m) (congrFun h1 i)).trans (hp i))).1 hu
    obtain ⟨⟨N, hN⟩, o, ho, hg⟩ := exists_ker_and_generator_of_finite_order_character hψ hx.1 _ q0 hq
    have o1 : ψ o ≠ 1 := fun e => z1 (funext fun i => by
      obtain ⟨j, hj⟩ := hg _ (xo i)
      rw [e, one_pow] at hj
      exact (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p]).injective (((congrFun h1 i).symm.trans hj).trans (map_one _).symm))
    have cj : ∀ u ∈ O.toSubgroup, ∀ n ∈ N.toSubgroup, u * n * u⁻¹ ∈ N.toSubgroup := fun u hu n hn =>
      (hN _).2 ⟨mul_mem (mul_mem hu ((hN _).1 hn).1) (inv_mem hu), (cocycle_apply_conj_of_character_eq_one hψ hu ((hN _).1 hn).1 ((hN _).1 hn).2).1⟩
    have hc : ∀ u, o * u * o⁻¹ ∈ N.toSubgroup ↔ u ∈ N.toSubgroup := fun u => ⟨fun hu => by
      simpa [mul_assoc] using cj _ (inv_mem ho) _ hu, cj o ho u⟩
    obtain ⟨k, y, hy⟩ := (sy p Y N).1 N.isOpen
    have yo : ∀ i, y i ∈ N.toSubgroup := fun i => by obtain ⟨z, hz, -⟩ := hy.2; rw [hz]; exact (z i).2
    obtain ⟨γ, hγ, L⟩ := finrank_wk_zero_inf_eigenspace_add sy sh wk lg lo we h2 N hy o hc _ q0 ((hN _).2 ⟨pow_mem ho _, (cocycle_character_map_pow hψ ho _).trans (hq o ho)⟩)
    have L1 := L _ (hq o ho)
    have L2 := finrank_eigenspace_add_one_le_finrank_w0 sy wk lo hx N hy hψ h1 hN ho o1 hg hc γ hγ
    have L3 := finrank_eigenspace_add_one_le_finrank_w0 sy wk lo hx N hy (zc_inv_zero hψ) (ζ := ζ⁻¹) (funext fun i => (congrArg (·⁻¹) (congrFun h1 i)).trans (map_inv₀ _ _).symm)
      (fun u => by rw [hN, Pi.inv_apply, inv_eq_one]) ho (by simpa using o1) (fun u hu => (hg u hu).imp fun i hi => by simp [hi]) hc γ hγ
    rw [Pi.inv_apply] at L3
    have r := finrank_map_le_finrank_map_of_ker_le (characterCocycles _ ψ hψ) (LinearMap.funLeft ℂ_[p] ℂ_[p] x) ((LinearMap.funLeft ℂ_[p] ℂ_[p] y).prod (LinearMap.proj o)) fun c hc h0 =>
      funext fun i => cocycle_eq_zero_of_eqOn_ker_of_generator hc hN ho o1 ((((sy p Y N).2 k y hy).2.2.1 _ _ _ _ (cocycle_restrict_ker_character hc fun u hu => (hN u).1 hu) (cocycle_trivial_character _) rfl).2 (congrArg Prod.fst h0))
        (congrArg Prod.snd h0) (xo i)
    have r1 : Module.finrank ℂ_[p] (LinearMap.ker (symplecticPairingBilin ℂ_[p] h (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ - 1))) ≤ Module.finrank ℂ_[p] (γ.eigenspace (ψ o)) + 1 := by
      rw [← finrank_prod_top_eq_add_one]
      refine (finrank_submodule_le_of_le fun w hw => ?_).trans (r.trans (finrank_submodule_le_of_le ?_))
      · obtain ⟨ψ', c, hc, h3, rfl⟩ := (S2 w).1 hw
        have e := (S.2.2.1 _ _ _ _ hc hψ (h3.trans h1.symm)).1
        exact ⟨c, ⟨hψ.1, hc.2.1, hψ.2.2.1, fun a ha b hb => ⟨(hψ.2.2.2 a ha b hb).1, e ha ▸ (hc.2.2.2 a ha b hb).2⟩⟩, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨Module.End.mem_eigenspace_iff.2 ((hγ c (cocycle_restrict_ker_character hc fun u hu => (hN u).1 hu)).trans
          (funext fun i => (cocycle_apply_conj_of_character_eq_one hc ho ((hN _).1 (yo i)).1 ((hN _).1 (yo i)).2).2)), trivial⟩
    have r2 := (symplecticPairingBilin ℂ_[p] h (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ - 1)).finrank_range_add_finrank_ker
    have r3 := (LinearMap.range (symplecticPairingBilin ℂ_[p] h (algebraMap SeriesGrowthTranscendence.Ab ℂ_[p] ∘ ζ - 1))).finrank_le
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Module.finrank_self] at r2 r3
    omega
  · obtain ⟨γ, hγ, L⟩ := finrank_wk_zero_inf_eigenspace_add sy sh wk lg lo we h2 O hx 1 (by simp) 1 one_ne_zero (by simp)
    have e : γ.eigenspace 1 = ⊤ := eq_top_iff.2 fun w _ => by
      obtain ⟨l, hl, rfl⟩ := exists_continuous_hom_comp_eq sy hx w
      exact Module.End.mem_eigenspace_iff.2 (by rw [hγ l hl]; simp)
    have L1 := L 1 (by simp)
    rw [inv_one, e, inf_top_eq, ← W1, finrank_top] at L1
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at L1
    omega
  · rw [W1]
    refine ⟨fun ⟨c, hc, e⟩ => ?_, fun hl => ⟨l, hl, rfl⟩⟩
    have := (S.2.2.1 _ _ _ _ hl (zc_one_of_mem_wk hc) rfl).2 e.symm
    simpa using add_mem hc (((wk p Y Z A lo).2 O).2.1 0 (l - c) fun u hu => sub_eq_zero.2 (this hu))
end ProPGrothendieck.SurfaceActionWeightCriterion
