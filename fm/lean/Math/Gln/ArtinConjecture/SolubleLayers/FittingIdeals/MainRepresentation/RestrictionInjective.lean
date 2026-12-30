import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.PresentedModule
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Representability.FlatComplexes

namespace ArtinSoluble.R.Main

open TensorProduct LinearMap IsLocalRing RelFitting

variable {A G : Type} [CommRing A] [Group G] {F : Frame G} {𝔫 : Ideal A}

theorem span_eq_top_of_no_solution [IsLocalRing A] (hne : 𝔫 ≠ ⊤) (hnil : maximalIdeal A ≤ 𝔫.radical) {n : ℕ}
    {s : Set (Fin n → A)} (hs : s.Finite) (h : ∀ f : (Fin n → A) →ₗ[A] A ⧸ 𝔫, (∀ r ∈ s, f r = 0) → f = 0) :
    Submodule.span A s = ⊤ := by
  by_contra hs'
  obtain ⟨N, hN, hle⟩ := (eq_top_or_exists_le_coatom (Submodule.span A s)).resolve_left hs'
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
  obtain rfl := eq_maximalIdeal hI
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (Submodule.mkQ (maximalIdeal A)) (e.toLinearMap ∘ₗ N.mkQ)
    (Submodule.mkQ_surjective _)
  have hfN (r) : f r ∈ maximalIdeal A ↔ r ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.Quotient.mk_eq_zero N, ← e.map_eq_zero_iff]
    exact Eq.congr_left congr($hf r)
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hN.lt_top
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ideal.span (f '' s)) (J := 𝔫)
    (Ideal.span_le.2 (by rintro _ ⟨r, hr, rfl⟩; exact hnil ((hfN r).2 (hle (Submodule.subset_span hr)))))
    (Submodule.fg_span (hs.image f))
  induction k with
  | zero => exact hne (by simpa using hk)
  | succ k ih =>
    refine ih fun c hc => ?_
    have := h (Submodule.mkQ 𝔫 ∘ₗ (c • f)) fun r hr => (Submodule.Quotient.mk_eq_zero _).2
      (hk (by rw [pow_succ]; exact Ideal.mul_mem_mul hc (Ideal.subset_span ⟨r, hr, rfl⟩)))
    exact (Ideal.mul_unit_mem_iff_mem 𝔫 (notMem_maximalIdeal.1 (mt (hfN v).1 hv))).1
      ((Submodule.Quotient.mk_eq_zero _).1 congr($this v))

def ResInj {ι : Type} [Preorder ι] (S : Cplx A G ι) {L L' : ι} (h : L ≤ L') : Prop :=
  ∀ x, S.d1.app L x = 0 → (∃ y, S.d0.app L' y = S.C1.res h x) → ∃ y, S.d0.app L y = x

def Unipotent {W : Type} [AddCommGroup W] [Module A W] (ρ : Representation A G W) (H : Subgroup G) : Prop :=
  ∀ T S : Submodule A W, (∀ g, ∀ w ∈ T, ρ g w ∈ T) → (∀ g, ∀ w ∈ S, ρ g w ∈ S) →
    (∀ w ∈ T, (∀ g ∈ H, ρ g w - w ∈ S) → w ∈ S) → T ≤ S

theorem resInj_of_bottom (S : Cplx A G F.ι) (D0 : S.C0.Descends F) (D1 : S.C1.Descends F) (D2 : S.C2.Descends F)
    (hd : ∀ L, Function.Injective (S.d0.app L)) {B B' L L' : F.ι} (b : F.Bot B L) (b' : F.Bot B' L') (l : B ≤ L)
    (l' : B' ≤ L') (hB : B ≤ B') (hL : L ≤ L') (hfix : ∀ L, ∀ g ∈ F.grp L, ∀ x, S.C1.ρ L g x = x)
    (hu : Unipotent (S.C1.ρ L) (F.grp B)) (h : ResInj S hB) : ResInj S hL := by
  intro z hz hy
  refine hu (ker (S.d1.app L) ⊓ (range (S.d0.app L')).comap (S.C1.res hL)) (range (S.d0.app L)) ?_ ?_ ?_ ⟨hz, hy⟩
  · rintro g w ⟨hw : _ = _, y, hy⟩
    exact ⟨mem_ker.2 (by rw [S.d1.app_ρ, hw, map_zero]), S.C0.ρ L' g y, by rw [S.d0.app_ρ, hy, S.C1.res_ρ]⟩
  · rintro g _ ⟨y, rfl⟩
    exact ⟨_, S.d0.app_ρ g y⟩
  rintro w ⟨hw : _ = _, y', hy'⟩ hinv
  let c g := Function.invFun (S.d0.app L) (S.C1.ρ L g w - w)
  have hc (g) (hg : g ∈ F.grp B) : S.d0.app L (c g) = S.C1.ρ L g w - w := Function.invFun_eq (hinv g hg)
  obtain ⟨y, hy⟩ := D0.h1 b c (fun g hg => by
    simpa only [c, hfix L g hg, sub_self, map_zero] using Function.leftInverse_invFun (hd L) 0) fun g hg k hk =>
    hd L (by
      rw [map_add, S.d0.app_ρ, hc _ (mul_mem hg hk), hc g hg, hc k hk, map_mul, map_sub, Module.End.mul_apply]; abel)
  obtain ⟨x, hx⟩ := D1.inv l b (w - S.d0.app L y) fun g hg => by
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← hc g hg, hy g hg, map_sub, S.d0.app_ρ]
  have e : S.d0.app L' (y' - S.C0.res hL y) = S.C1.res l' (S.C1.res hB x) := by
    rw [map_sub, hy', S.d0.app_res, ← map_sub, ← hx, S.C1.res_res, S.C1.res_res]
  obtain ⟨y₁, hy₁⟩ := D0.inv l' b' (y' - S.C0.res hL y) fun g hg =>
    hd L' (by rw [S.d0.app_ρ, e, ← S.C1.res_ρ, hfix B' g hg])
  obtain ⟨y₂, hy₂⟩ := h x (D2.inj l b (by rw [← S.d1.app_res, hx, map_sub, hw, S.dd, sub_self, map_zero]))
    ⟨y₁, D1.inj l' b' (by rw [← S.d0.app_res, hy₁, e])⟩
  exact ⟨S.C0.res l y₂ + y, by rw [map_add, S.d0.app_res, hy₂, hx, sub_add_cancel]⟩

theorem eq_zero_of_res [IsLocalRing A] (hne : 𝔫 ≠ ⊤) (hnil : maximalIdeal A ≤ 𝔫.radical) {ι : Type} [Preorder ι]
    {S : Cplx A G ι} {L L' : ι} (M : S.Matrix L) (M' : S.Matrix L') (l : L ≤ L') (h : ResInj (S.tensor (A ⧸ 𝔫)) l)
    {E : Type} [AddCommGroup E] [Module A E] {x : Fin M.n1 → E} (hx : mvec M.dMat x = 0)
    (hy : ∃ y, (S.d0.app L').rTensor E y = (S.C1.res l).rTensor E (M.cyc x)) : x = 0 := by
  let s : Set (Fin M.n1 → A) := Set.range fun k => M.dMat k
  have h0 : mvec M.dMat (gen s) = 0 := funext fun k => solves_gen s _ ⟨k, rfl⟩
  obtain ⟨x', y', hx', e⟩ := M'.exists_cyc (z := (S.C1.res l).rTensor _ (M.cyc (gen s)))
    (((S.d1.tensor _).app_res l _).trans ((congrArg _ (M.d1_cyc h0)).trans (map_zero _)))
  have nat {E : Type} [AddCommGroup E] [Module A E] (f : Pres s →ₗ[A] E) :
      (S.C1.res l).rTensor E (M.cyc (f ∘ gen s)) = M'.cyc (f ∘ x') + (S.d0.app L').rTensor E (f.lTensor _ y') := by
    rw [← M.lTensor_cyc, Lift.rl, e, map_add, M'.lTensor_cyc, Lift.rl]
  choose r hr using fun i => Submodule.mkQ_surjective _ (x' i)
  have top : Submodule.span A (s ∪ Set.range r) = ⊤ := by
    refine span_eq_top_of_no_solution hne hnil ((Set.finite_range _).union (Set.finite_range _)) fun f hf => ?_
    let φ := (Submodule.span A s).liftQ f (Submodule.span_le.2 fun r hr => hf r (.inl hr))
    have h1 : φ ∘ x' = 0 := funext fun i => by rw [Function.comp_apply, ← hr]; exact hf _ (.inr ⟨i, rfl⟩)
    obtain ⟨y, hy⟩ := h (M.cyc (φ ∘ gen s)) (M.d1_cyc (M.d_comp h0 φ))
      ⟨φ.lTensor _ y', Eq.trans (by simp [h1, Cplx.Matrix.cyc]) (nat φ).symm⟩
    have := M.eq_zero_of_cyc (M.d_comp h0 φ) hy.symm
    ext i
    exact congrFun this i
  let f := Fintype.linearCombination A x
  have hf : ∀ r ∈ s, f r = 0 := by rintro _ ⟨k, rfl⟩; exact congrFun hx k
  let φ := (Submodule.span A s).liftQ f (Submodule.span_le.2 hf)
  have h1 : φ ∘ gen s = x := funext fun i => by simp [φ, gen, f]
  obtain ⟨y, hy⟩ := hy
  have h2 := M'.eq_zero_of_cyc (M'.d_comp hx' φ) (y := y - φ.lTensor _ y') (by
    rw [map_sub, eq_sub_iff_add_eq, ← nat, h1, hy])
  have h3 : f = 0 := LinearMap.ext_on top (by
    rintro a (ha | ⟨i, rfl⟩)
    · exact hf a ha
    · exact (congrArg φ (hr i)).trans (congrFun h2 i))
  ext i
  simpa [f] using congr($h3 (Pi.single i 1))

end ArtinSoluble.R.Main
