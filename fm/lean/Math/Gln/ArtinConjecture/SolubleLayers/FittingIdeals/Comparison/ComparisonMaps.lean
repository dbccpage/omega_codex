import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.ResidualModels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.Hartogs

namespace ArtinSoluble.R.ModelComparison₂
open Function ArtinSoluble.Cech Matrix IsLocalRing

variable {S k : Type} [CommRing S] [AddCommGroup k] [Module S k]

theorem exists_realises {G Ω : Type} [Group G] (F : Frame G) (Y : Glue.CubeSys S G F.ι) (Φ : T2.Fn S) (act : G → Ω → Ω)
    {dom : F.ι → Ω → Prop} {ok : F.ι → (Ω → k) → Prop} {b c : F.ι → Type} [∀ a, Fintype (b a)]
    {A : ∀ a, Matrix (c a) (b a) S} {J : ∀ a, Matrix Ω (b a) S} {null : ∀ a, (b a → k) → Prop}
    (rd : ∀ a, F.Bot a a → Reads k (A a) (J a) (null a) (dom a) (ok a))
    (t : ∀ a, F.Bot a a → LinearMap.ker (matVecLin k (A a)) →ₗ[S] Φ.obj (Y.two.obj a))
    (surj : ∀ a ha, Surjective (t a ha)) (ker : ∀ a ha x, t a ha x = 0 ↔ null a x.1)
    (one : ∀ a, F.Lam a 1 1) (act_one : ∀ ω, act 1 ω = ω)
    (congr : ∀ a (f g : Ω → k), (∀ ω, dom a ω → g ω = f ω) → ok a f → ok a g)
    (hdom : ∀ {a a'}, a ≤ a' → ∀ g ∈ F.M, ∀ ω, dom a' ω → dom a (act g ω))
    (nat : ∀ {a a'} (h : a ≤ a') ha ha', ∀ g ∈ F.M, ∀ g', F.Lam a g g' → ∀ x, ∃ x',
      t a' ha' x' = Φ.map (truncMap (Y.map h g').cech) (t a ha x) ∧
      ∀ ω, dom a' ω → mvec (J a') x'.1 (act g ω) = mvec (J a) x.1 ω) :
    ∃ R : Realises F (Y.two.sys Φ) (fun _ x => x = 0) k act dom ok,
      ∀ a ha x ω, dom a ω → R.j a (t a ha x) ω = mvec (J a) x.1 ω := by
  have ex : ∀ a ω, ∃ j : Φ.obj (Y.two.obj a) →ₗ[S] k, ∀ ha x, dom a ω → j (t a ha x) = mvec (J a) x.1 ω := fun a ω => by
    by_cases h : F.Bot a a ∧ dom a ω
    · refine ⟨(LinearMap.ker (t a h.1)).liftQ (dot (J a ω) ∘ₗ Submodule.subtype _)
        (fun x hx => ((rd a h.1).null_iff x.1 x.2).1 ((ker a h.1 x).1 hx) ω h.2) ∘ₗ
        ((t a h.1).quotKerEquivOfSurjective (surj a h.1)).symm.toLinearMap, fun _ x _ => ?_⟩
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]; rfl
    · exact ⟨0, fun ha _ hω => (h ⟨ha, hω⟩).elim⟩
  choose j hj using ex
  refine ⟨⟨fun a => LinearMap.pi (j a), fun {a} ha z => ?_, fun {a} ha g hg => ?_, fun {a} ha z => ?_,
    fun {a a'} h ha ha' z ω hω => ?_, fun {a} ha g hg g' hl z ω hω => ?_⟩, fun a ha x ω => hj a ω ha x⟩
  · obtain ⟨x, rfl⟩ := surj a ha z
    exact congr a _ _ (fun ω => hj a ω ha x) ((rd a ha).condition_apply_j x.1 x.2)
  · obtain ⟨x, hx, e⟩ := (rd a ha).surj g hg
    exact ⟨t a ha ⟨x, hx⟩, fun ω hω => (hj a ω ha _ hω).trans (e ω hω)⟩
  · obtain ⟨x, rfl⟩ := surj a ha z
    exact (ker a ha x).trans (((rd a ha).null_iff x.1 x.2).trans (forall₂_congr fun ω hω => by rw [← hj a ω ha x hω]; rfl))
  · obtain ⟨x, rfl⟩ := surj a ha z
    obtain ⟨x', e, H⟩ := nat h ha ha' 1 (one_mem _) 1 (one a) x
    have := H ω hω
    rwa [act_one, ← hj a' ω ha' x' hω, ← hj a ω ha x (act_one ω ▸ hdom h 1 (one_mem _) ω hω), e] at this
  · obtain ⟨x, rfl⟩ := surj a ha z
    obtain ⟨x', e, H⟩ := nat le_rfl ha ha g hg g' hl x
    have := H ω hω
    rwa [← hj a _ ha x' (hdom le_rfl g hg ω hω), ← hj a ω ha x hω, e] at this

theorem two_nat {G ι : Type} [Group G] [Preorder ι] {Y Y' : Glue.CubeSys S G ι} (φ : Y.Hom Y') {a b : ι} (h : a ≤ b) (g : G) :
    (φ.two.app b).comp (truncMap (Y.map h g).cech) = (truncMap (Y'.map h g).cech).comp (φ.two.app a) :=
  T2.Hom.ext (φ.cech_nat h g 1) fun x => Subtype.ext (φ.cech_nat h g 2 x.1)

theorem charOn_congr {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G} {f g : G → k} (e : ∀ x ∈ H, g x = f x)
    (h : IsCharOn H f) : IsCharOn H g :=
  ⟨fun x hx y hy => by rw [e x hx, e y hy, e _ (mul_mem hx hy), h.mul x hx y hy],
    h.smooth.imp fun _ h => ⟨h.1, fun x hx hu => (e x hx).trans (h.2 x hx hu)⟩⟩

theorem exists_generalizedInverse_mod_maximalIdeal {R b c : Type} [CommRing R] [IsLocalRing R] [Fintype b] [Fintype c] (A : Matrix c b R) :
    ∃ C : Matrix b c R, ∀ i j, (A - A * (C * A)) i j ∈ maximalIdeal R := by
  classical
  let f := (A.map (residue R)).mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, rfl⟩ := s.exists_extend
  choose C hC using fun i j => residue_surjective (LinearMap.toMatrix' g i j)
  have : (A * (Matrix.of C * A)).map (residue R) = A.map (residue R) := by
    rw [Matrix.map_mul, Matrix.map_mul, show (Matrix.of C).map (residue R) = LinearMap.toMatrix' g from Matrix.ext hC]
    refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  exact ⟨.of C, fun i j => Ideal.Quotient.eq.1 (congrFun₂ this i j).symm⟩

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} (V : Small X) [X.Principal] [Algebra (Iwasawa X.Λ D.Γ) S]
  {𝔫 : Ideal S}

theorem Small.lift_mem (h : (maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ S) ≤ 𝔫) {r} (hr : r ∈ maximalIdeal V.R) :
    V.lift S r ∈ 𝔫 := h (Ideal.mem_map_of_mem _ fun hu => hr (V.loc.1 r (by
  have := hu.map (X.reduction D.Γ).π
  rwa [surjInv_eq (X.reduction D.Γ).surj] at this)))

theorem Small.reads_lift (hM : ∀ x : k, uS X S • x = 0) {b c Ω : Type} [Fintype b] {A : Matrix c b V.R} {J : Matrix Ω b V.R}
    {null dom ok} (h : letI := V.mod hM; Reads k A J null dom ok) :
    Reads k (A.map (V.lift S)) (J.map (V.lift S)) null dom ok := letI := V.mod hM; ⟨h.1, h.2, h.3⟩

theorem Small.spans {ν I0 I κ : Type} [Fintype ν] [Fintype I0] [Fintype κ] {T : FunctorComplex V.R ν I0 I κ} {f Θ Y}
    (C : Cmp f (V.mat3 S T) Θ Y) (hb : Base (uS X S) f 𝔫) (h : (maximalIdeal (Iwasawa X.Λ D.Γ)).map (algebraMap _ S) ≤ 𝔫)
    {N : T2 S} {r : N.Hom (trunc (cech Y))} (hr : r.IsRed (uS X S)) : N.free.Spans 𝔫 := by
  obtain ⟨G, hG⟩ := exists_generalizedInverse_mod_maximalIdeal T.D1
  refine C.spans hb hr ((1 - G * T.D1).map (V.lift S)) fun E _ _ hE x => ?_
  let := V.mod (M := E) fun x => @hE x ⟨_, hb.mem⟩
  change mvec T.D1 (mvec (1 - G * T.D1) x) = 0 ∧ (mvec T.D1 x = 0 → mvec (1 - G * T.D1) x = x)
  refine ⟨?_, fun hx => by rw [sub_mv, matVec_mul, hx, mv_zero, matVec_one, sub_zero]⟩
  rw [← matVec_mul, Matrix.mul_sub, Matrix.mul_one]
  exact funext fun i => Finset.sum_eq_zero fun j _ => @hE _ ⟨_, V.lift_mem h (hG i j)⟩

end ArtinSoluble.R.ModelComparison₂
