import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part07

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem ucls_refl {A : Type} [TopologicalSpace A] (z : A) : discretePathClass (Path.refl z) = 1 := by
  have := ucls_path_trans (Path.refl z) (Path.refl z)
  rw [Path.refl_trans_refl] at this
  exact left_eq_mul.1 this
theorem ucls_symm_eq_inv {A : Type} [TopologicalSpace A] {a b : A} (p : Path a b) :
    discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), ucls_refl]
theorem isDeckRelated_right_unique {K : Type} {x y z : X K} {g s t} (h : IsDeckRelated x y g s t) (h' : IsDeckRelated x z g s t) : y = z :=
  Subtype.ext (Prod.ext (MulAction.injective g (h.2.1.symm.trans h'.2.1))
    (funext fun i => (h.2.2 i).trans (h'.2.2 i).symm))

theorem idx_of {A F : Type} [Group A] [Finite F] (H : Subgroup A) (f : A → F)
    (h : ∀ a b, f a = f b → a⁻¹ * b ∈ H) : H.index ≠ 0 :=
  @Subgroup.index_ne_zero_of_finite _ _ _ (Finite.of_injective (fun c => f c.out) fun c d E => by
    rw [← c.out_eq', ← d.out_eq']; exact QuotientGroup.eq.2 (h _ _ E))

theorem J1_of_K0_J0_ZD (L : BaseFacts) (k0 : K0) (_j0 : J0) (_zd : ProfiniteRingProperties) : J1 := by
  intro e K _ x hq
  let j : Empty ↪ K := ⟨Empty.elim, fun a => a.elim⟩
  let F := (e.Wm Empty).comp (sx j)
  have hF : ∀ z, F z = fg (sb j) (e.Wm K z) := fun z =>
    (DFunLike.congr_fun ((k0 e K).2.2.2.1 _ j) z).symm
  have dk : ∀ a b : X K, e.Wm K a = e.Wm K b → ∃ h : C(X K, X K), h a = b ∧
      (∀ z, z.1.2 = a.1.2 → (h z).1.2 = b.1.2) ∧ ∀ c d c' d' (p : Path c d) (q : Path c' d'),
      (∀ s, q s = h (p s)) → e.Wm K d' = e.Wm K d ∧
        (e.w (cls q), umap F (discretePathClass q)) = (e.w (cls p), umap F (discretePathClass p)) := fun a b E => by
    obtain ⟨g, s, t, D⟩ := (e.cov.fib K a b).1 E
    obtain ⟨h, h1, h2⟩ := (k0 e K).1 g s t D.1
    have h3 : ∀ z, e.Wm K (h z) = e.Wm K z := DFunLike.congr_fun h2
    refine ⟨h, isDeckRelated_right_unique (h1 a) D, fun z hz => funext fun i => by rw [(h1 z).2.2, D.2.2, hz],
      fun c d c' d' p q hp => ⟨by rw [← q.target, hp, h3, p.target], Prod.ext ?_ ?_⟩⟩
    · simp only [El.w, gmap_cls_eq_cls_map]; exact cls_congr _ _ fun s => by simp [hp, h3]
    · simp only [umap_ucls_eq_ucls_map]; exact ucls_eq_of_forall_eq _ _ fun s => by simp [hp, hF, h3]
  let ι : C(ℍ, X K) := ⟨fun τ => ⟨(τ, x.1.2), x.2⟩, by fun_prop⟩
  refine ⟨⟨⟨⟨e.RestLoopClasses x, ?_⟩, ⟨x, .refl x, fun _ => rfl, rfl, ?_⟩⟩, ?_⟩, rfl, ?_, ?_⟩
  · rintro _ _ ⟨y, p, hp, hy, rfl⟩ ⟨y', p', hp', hy', rfl⟩
    obtain ⟨h, h1, h2, h3⟩ := dk x y' hy'.symm
    have := h3 _ _ _ _ p ((p.map h.continuous).cast h1.symm rfl) fun _ => rfl
    refine ⟨h y, p'.trans ((p.map h.continuous).cast h1.symm rfl), fun a => ?_, this.1.trans hy, ?_⟩
    · rw [Path.trans_apply]
      split_ifs
      exacts [hp' _, (h2 _ (hp _)).trans (p'.target ▸ hp' 1)]
    · rw [cls_trans, ucls_path_trans, map_mul, ← this.2]
      exact Prod.ext (map_mul (profinitePathMap _) _ _).symm rfl
  · rw [cls_refl, ucls_refl, map_one, El.w, map_one]; rfl
  · rintro _ ⟨y, p, hp, hy, rfl⟩
    obtain ⟨h, h1, h2, h3⟩ := dk y x hy
    have := h3 _ _ _ _ p.symm ((p.symm.map h.continuous).cast h1.symm rfl) fun _ => rfl
    refine ⟨h x, _, fun a => h2 _ ((hp _).trans (p.target ▸ hp 1).symm), this.1, .trans ?_ this.2.symm⟩
    rw [cls_symm, ucls_symm_eq_inv, map_inv, El.w, El.w, map_inv]; rfl
  · rintro b ⟨y, p, hp, hy, E⟩
    have u := (L.ta.hCovD _ _ (e.Wm Empty) (e.cov.cov _).1 (sx j x) (F x) 1
      ⟨.refl _, ucls_refl _⟩).unique (y₁ := (sx j y, discretePathClass (p.map (sx j).continuous)))
      (y₂ := (sx j x, 1)) ⟨by show F y = F x; rw [hF, hF, hy], ⟨_, rfl⟩, 
        (umap_ucls_eq_ucls_map _ _).trans ((Prod.ext_iff.1 E).2.trans (umap_ucls_eq_ucls_map _ _)).symm⟩
      ⟨rfl, ⟨.refl _, ucls_refl _⟩, map_one _⟩
    have e1 : y.1.1 = x.1.1 := congrArg (fun z => z.1.1.1) u
    let q : Path x.1.1 x.1.1 := (p.map (f := fun z : X K => z.1.1) (by fun_prop)).cast rfl e1.symm
    have : cls p = profinitePathMap ι (cls q) := by
      rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ fun s => Subtype.ext (Prod.ext rfl (hp s))
    refine (Prod.ext_iff.1 E).1.trans ?_
    rw [this, cls_hom (SimplyConnectedSpace.paths_homotopic q (.refl _)), cls_refl, map_one]
    exact map_one (profinitePathMap _)
  · choose q hq using hq
    have := Fintype.ofFinite K
    let N : ℕ := ∏ i, ∏ n, (q i n).den
    have N0 : NeZero (2 * N) := ⟨mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ =>
      Finset.prod_ne_zero_iff.2 fun n _ => (q i n).den_nz)⟩
    have hN : ∀ i n, ∃ m : ℤ, x.1.2 i n * N = m := fun i n => by
      obtain ⟨c, hc⟩ : (q i n).den ∣ N := (Finset.dvd_prod_of_mem (fun n => (q i n).den)
        (Finset.mem_univ n)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      refine ⟨(q i n).num * c, ?_⟩
      rw [hq, hc, Nat.cast_mul, ← mul_assoc, Int.cast_mul]
      congr 1
      exact_mod_cast Rat.mul_den_eq_num _
    choose m hm using hN
    have lf : ∀ a : T.DiscreteFundamentalGroup (F x), ∃ (y : X Empty) (p : Path (sx j x) y) (g : SL(2, ℤ)), G2 g ∧
        x.1.1 = g • y.1.1 ∧ umap (e.Wm _) (discretePathClass p) = a.1⁻¹ := fun a => by
      obtain ⟨⟨y, _⟩, h1, ⟨p, hp⟩, h3⟩ := (L.ta.hCovD _ _ (e.Wm Empty) (e.cov.cov _).1 (sx j x)
        (F x) a.1⁻¹ ((Set.ext_iff.1 ((L.ta.hUBas _).1 _) _).1 (inv_mem a.2))).exists
      obtain ⟨g, s, t, D⟩ := (e.cov.fib _ (sx j x) y).1 h1.symm
      exact ⟨y, p, g, D.1, D.2.1, (congrArg _ hp).trans h3⟩
    choose y p g h1 h2 h3 using lf
    let ρ : SL(2, ℤ) →* SL(2, ZMod (2 * N)) := SpecialLinearGroup.map (Int.castRingHom _)
    refine idx_of _ (fun a => ρ (g a)) fun a b E => ?_
    have k1 : ρ (g a * (g b)⁻¹) = 1 := by rw [map_mul, map_inv, mul_inv_eq_one]; exact E
    have k2 : ∀ i k, ∃ c : ℤ, (g a * (g b)⁻¹).1 i k = (1 : Matrix _ _ ℤ) i k + 2 * N * c :=
      fun i k => by
        have : (((g a * (g b)⁻¹).1 i k : ℤ) : ZMod (2 * N)) = ((1 : Matrix _ _ ℤ) i k : ℤ) := by
          refine (congrFun (congrFun (congrArg Subtype.val k1) i) k).trans ?_
          simp [Matrix.one_apply]
        obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
        exact ⟨c, by push_cast at hc; linarith⟩
    choose c hc using k2
    let r := (p b).symm.trans (p a)
    have ct : Continuous fun z : X Empty => ι (g b • z.1.1) :=
      ι.continuous.comp ((continuous_const_smul ((g b : SL(2, ℤ)) : GL (Fin 2) ℝ)).comp (by fun_prop))
    refine ⟨_, ⟨_, (r.map ct).cast (Subtype.ext (Prod.ext (h2 b) rfl)) rfl, fun _ => rfl,
      ((e.cov.fib K _ _).2 ⟨g a * (g b)⁻¹, 1, fun i => -(m i ᵥ* c), gammaTwo_mul (h1 a)
        (gammaTwo_inv (h1 b)), ?_, fun i => ?_⟩).symm, rfl⟩, ?_⟩
    · show _ = _ • g b • _
      rw [mul_smul, inv_smul_smul, ← h2]
    · show x.1.2 i = _
      generalize g a * (g b)⁻¹ = k at hc
      ext n
      fin_cases n <;> simp [rm, Matrix.vecMul, dotProduct, hc, ← hm] <;> ring
    · refine Eq.trans (umap_ucls_eq_ucls_map F _) (Eq.trans ?_ (rfl : a.1⁻¹ * b.1 = _))
      rw [← inv_inv b.1, ← h3, ← h3, ← map_inv, ← map_mul, ← ucls_symm_eq_inv, ← ucls_path_trans, umap_ucls_eq_ucls_map]
      exact ucls_eq_of_forall_eq _ _ fun s => (e.cov.fib _ _ _).2 ⟨g b, 1, 0, h1 b, rfl, fun i => i.elim⟩

end PadicSections.GrothendieckTeichmullerTheory.R
