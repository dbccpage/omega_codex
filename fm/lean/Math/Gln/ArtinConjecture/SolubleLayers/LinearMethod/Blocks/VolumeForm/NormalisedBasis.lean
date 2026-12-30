import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.ChangeAtUniformiser
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.AlternatingForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.IwasawaVolume
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.SpectralNorms
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type} {F : Frame K} {Φ : weil K}

theorem exists_near_of_near_ofChar (hp : p ≠ 2) (U : InertiaSubgroupWithElement K) (c : ℕ) : ∃ c', ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {δ : Kˣ →ₜ* Rˣ} {T : R},
    U.Near c' T (ofChar δ) → Near c δ := (BlockBoundary.near_and_at_centre_of_tip hp U c).imp fun c' h R _ _ _ δ T n => by
  rcases subsingleton_or_nontrivial R with s | s
  exacts [⟨isUnit_of_subsingleton _, (Set.toFinite _).isBounded⟩, (@h (.mk δ) s T n).1]

theorem frob_unif (h : IsFrob Φ) : ‖(recip Φ : K)‖ ≠ 1 ∧ ∀ u : Kˣ, ∃ n : ℤ, ‖(u : K)‖ = ‖(recip Φ : K)‖ ^ n := by
  refine ⟨fun e => ?_, recip_surjective.forall.2 fun w => (h.2 w).imp fun n e => ?_⟩
  · exact (zpow_lt_one_of_neg₀ (a := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).one_lt) (neg_neg_of_pos h.1)).ne (by rw [← norm_recip, e, one_pow])
  · rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', norm_recip, e, ← neg_mul, zpow_mul,
      ← norm_recip, ← zpow_natCast, ← zpow_natCast, zpow_comm]

theorem noH2_of_near {A : Fam K} {c} (h : Near c A.δ) (hc : 2 ≤ c) : AvoidsH2Collisions A.δ := fun m _ => ((h.mono hc).avoids m).2

variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Sˣ} {f : R →+* S} (I : IwasawaVolumeForm K) (B : Bd₀ F)

theorem map_subEps (k : Spec f δ η) (w) : f (subEps δ w) = subEps η w := by rw [subEps, map_sub, k.eq, k.hom.2]; rfl

theorem IwasawaVolumeForm.span_off {A : Fam K} (g : IsGal A.δ) (o : Off A.δ) : Ideal.span (Set.range (I.vol A.δ)) = ⊤ :=
  I.span g (noEps_of_noH2 o.2) (by simpa [Avoids, Blk.mono] using o.1 0)

theorem IwasawaVolumeForm.map_vol (k : Spec f δ η) (g : IsGal δ) (h : NoEps δ) (h' : NoEps η) (x) : I.vol η (k.map ∘ x) = f (I.vol δ x) := cancel h' fun w => by
  obtain ⟨v, e⟩ := I.mero g w x
  rw [e k h', ← map_subEps k, ← map_mul]
  exact congrArg f (by simpa [comp_def] using (e (.refl δ) h).symm)

theorem IwasawaVolumeForm.map_h (hc : 2 ≤ B.c) (k : Spec f δ η) (g : IsGal δ) (n : Near B.c δ) : f (I.vol δ (B.h δ)) = I.vol η (B.h η) :=
  (I.map_vol k g (noEps_of_near (n.mono hc)) (noEps_of_near ((n.mono hc).map k.hom.cont fun u _ => k.eq u)) _).symm.trans
    (congrArg _ (funext (B.map_h k n)))

theorem IwasawaVolumeForm.unit_h (hc : 2 ≤ B.c) (g : IsGal δ) (n : Near B.c δ) : IsUnit (I.vol δ (B.h δ)) := by
  rw [← Ideal.span_singleton_eq_top, eq_top_iff,
    ← I.span g (noEps_of_near (n.mono hc)) (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_, rfl⟩) n.unit), Ideal.span_le]
  exact Set.forall_mem_range.2 fun x => Ideal.mem_span_singleton.2 ⟨_, B.eq_mul_det n _ x⟩

def raise (hp : p ≠ 2) {c} (h : B.c ≤ c) : Bd₀ F where
  c := c
  h := B.h
  basis n := B.basis (n.mono h)
  map_h k n := B.map_h k (n.mono h)
  span_far n := B.span_far (n.mono h)
  exp_eq n := B.exp_eq (n.mono h)
  span_h U := by
    obtain ⟨a, ha⟩ := B.span_h U
    obtain ⟨b, hb⟩ := exists_near_of_near_ofChar hp U c
    refine ⟨a + b, fun {R _ _ _ δ T} n => ?_⟩
    have m c (h : c ≤ a + b) : U.Near c T (ofChar δ) :=
      have e := pow_le_pow_of_le_one (norm_nonneg T) n.scale.lt.le h
      ⟨n.scale, n.prime.trans e, fun w a b i j => (n.ker w a b i j).trans e, fun i j => (n.gen i j).trans e⟩
    exact ⟨hb (m _ (by omega)), (ha (m _ (by omega))).2⟩

theorem isGal_one (hΦ : IsFrob Φ) (h : δ (recip Φ) = 1) : IsGal δ := isGal_of_frob hΦ .one (by simpa [h] using IsTopologicallyNilpotent.zero)

structure Normal (Φ : weil K) : Prop where
  frob : IsFrob Φ
  two : 2 ≤ B.c
  one : ∀ A : Fam K, Near B.c A.δ → A.δ (recip Φ) = 1 → I.vol A.δ (B.h A.δ) = 1

theorem exists_normal (hΦ : IsFrob Φ) (hc : 2 ≤ B.c) : ∃ B' : Bd₀ F, Normal I B' Φ := by
  classical
  obtain ⟨O⟩ := nonempty_ord (frob_unif hΦ).1 (frob_unif hΦ).2
  choose! u hu using fun (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ) (n : Near B.c δ) =>
    (I.unit_h B hc (isGal_one hΦ (O.reset_unif δ 1))
      (n.map (f := .id R) continuous_id fun u h => by rw [O.reset_unit _ _ (Pow.norm_of_sub_one h)]; rfl) : ∃ _, _)
  have nat {R S : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {f : R →+* S}
      {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Sˣ} (k : IsHom p f) (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → f (δ u) = η u) (n : Near B.c δ) (m : ℤ) :
      f (u R δ ^ m).1 = (u S η ^ m).1 := by
    suffices Units.map f.toMonoidHom (u R δ) = u S η by rw [← this, ← map_zpow]; rfl
    refine Units.ext ((congrArg f (hu R δ n)).trans (.trans ?_ (hu S η (n.map k.cont fun u h => e u (Pow.norm_of_sub_one h))).symm))
    exact I.map_h B hc ⟨k, fun u => by simp [O.reset_apply, e _ (O.norm_unitPart u)]⟩ (isGal_one hΦ (O.reset_unif δ 1))
      (n.map (f := .id R) continuous_id fun u h => by rw [O.reset_unit _ _ (Pow.norm_of_sub_one h)]; rfl)
  let m (σ : Emb p K) : ℤ := if σ = K.val then 1 else 0
  have sp {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (a : Emb p K → Rˣ) (h : Emb p K → M) (s) :
      Submodule.span R ((fun σ => (a σ).1 • h σ) '' s) = .span R (h '' s) := by
    simp only [Set.image_eq_iUnion, Submodule.span_iUnion, Submodule.span_singleton_smul_eq (Units.isUnit _)]
  refine ⟨⟨B.c, fun δ σ => (u _ δ ^ (-m σ)).1 • B.h δ σ, fun {R _ _ _ δ} n => ?_, fun k n σ => ?_, ?_, ?_, ?_⟩, hΦ, hc, fun A n e => ?_⟩
  · obtain ⟨b, e⟩ := B.basis n
    exact ⟨b.unitsSMul fun σ => u R δ ^ (-m σ), funext fun σ => by rw [b.unitsSMul_apply, e]; rfl⟩
  · rw [LinearMap.map_smulₛₗ, nat k.hom (fun u _ => k.eq u) n, B.map_h k n]
  · simp only [sp]; exact B.span_h
  · simp only [sp]; exact B.span_far
  · intro R _ _ _ _ _ χ l t n lv pos
    obtain ⟨μ, h⟩ := B.exp_eq n lv pos
    refine ⟨μ * ∏ σ : cmType K t, u R χ ^ m σ, fun {S _ _ _ _ _ f} δ hf lin e => ?_⟩
    obtain ⟨A, a, b⟩ := h δ hf lin e
    refine ⟨A * .diagonal fun σ => (u S δ ^ m σ.1).1, ?_, fun σ => (b σ).trans (Finset.sum_congr rfl fun τ _ => ?_)⟩
    · simp only [Matrix.det_mul, a, Matrix.det_diagonal, Units.val_mul, Units.coe_prod, map_mul, map_prod, nat (lin.isHom hf) e n]; ring
    · rw [Matrix.mul_diagonal, smul_smul, zpow_neg, Units.mul_inv_cancel_right]
  · have := hu _ _ n
    rw [← e, O.reset_self] at this
    refine (I.vol A.δ).map_smul_univ _ _ |>.trans ?_
    rw [← this, Fintype.prod_eq_single (K.val : Emb p K) fun σ h => by simp [m, h]]; simp [m]

end ArtinSoluble.L.Blk.BlockVolumeForm
