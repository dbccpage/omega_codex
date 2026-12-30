import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.RankOnePolynomial
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.DiscontinuousPoints
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.HeckeCentral
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.ProjectorDescent
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing
open Function (Injective Surjective)
open Pat (OO)
open MC.GeneralisedEigenspace₂ (hm)
variable {p n : ℕ} [Fact p.Prime] {W R G K L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing G] [Field K] [Field L] {D : Setting p} {S : D.K.Lev}
  {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {Z : Set (𝔣.Ops 𝔫)} {Y 𝔰 : Ideal (𝒰 (OO W) D.K n)} {u : 𝒰 (OO W) D.K n →+* G} {θ : 𝔣.polys Z →+* G} {j : ℤ}

theorem exists_ext {J : Ideal R} (s : R →+* L) (k : RingHom.ker s = J) : ∃ ι : FractionRing (R ⧸ J) →+* L, ι.comp (gen J) = s := by
  subst k
  have := RingHom.ker_isPrime s
  exact ⟨IsFractionRing.lift (K := FractionRing (R ⧸ RingHom.ker s)) s.kerLift_injective, RingHom.ext fun a => IsFractionRing.lift_algebraMap s.kerLift_injective (Ideal.Quotient.mk _ a)⟩

variable (G) in
theorem exists_field [IsDomain G] : ∃ (Ω : Type) (_ : Field Ω) (ω : G →+* Ω), Injective ω := ⟨_, _, _, IsFractionRing.injective G (FractionRing G)⟩

theorem commute_homologyMap_of_mem_centralizer {X : ArtinAllFields.OperatorCalculus.Cx R} {f h : End X} (m : f ∈ Sh.AutomorphicLocus.homotopyCentralizer h) : Commute (hm j f) (hm j h) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact congrArg ModuleCat.Hom.hom ((Nonempty.some m).homologyMap_eq j).symm

theorem line_aux {M T : Type*} [Ring M] [Ring T] {X : ArtinAllFields.OperatorCalculus.Cx L} (ρ : M →+* End X) (g : T →+* L) (s : Set (M × T)) {c : Vec X j} {e : M →₀ L} {val : M → L}
    (pr : c.IsProj (∑ U ∈ e.support, e U • ρ U : End X)) (hv : ∀ U, c.val (ρ U) = val U) (one : ∑ U ∈ e.support, e U * val U = 1)
    (su : ∀ U ∈ e.support, ∃ t, (U, t) ∈ Subring.closure s ∧ val U = g t) : ∃ v : X.homology j, v ≠ 0 ∧ (∀ y, (∀ x ∈ s, hm j (ρ x.1) y = g x.2 • y) → ∃ r : L, y = r • v) ∧
      ∀ V, (∀ U ∈ e.support, ρ V ∈ Sh.AutomorphicLocus.homotopyCentralizer (ρ U)) → hm j (ρ V) v = val V • v := by
  obtain ⟨v, ne, sp, k⟩ := RankOnePolynomial.of_proj pr
  have E : hm j (∑ U ∈ e.support, e U • ρ U) = ∑ U ∈ e.support, e U • hm j (ρ U) := by simp only [map_sum, map_smul]
  refine ⟨v, ne, fun y h => (sp y).imp fun r q => .trans ?_ q, fun V h => hv V ▸ k _ (E ▸ .sum_right _ _ _ fun U m => (commute_homologyMap_of_mem_centralizer (h U m)).smul_right _)⟩
  have K (x) (m : x ∈ Subring.closure s) : hm j (ρ x.1) y = g x.2 • y := by
    induction m using Subring.closure_induction with
    | mem x m => exact h x m
    | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_smul]; rfl
    | one => simp only [Prod.fst_one, Prod.snd_one, map_one, one_smul]; rfl
    | add _ _ _ _ a b => simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, a, b, add_smul]
    | neg _ _ a => simp only [Prod.fst_neg, Prod.snd_neg, map_neg, LinearMap.neg_apply, a, neg_smul]
    | mul _ _ _ _ a b => simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Module.End.mul_apply, map_smul, a, b, smul_smul, mul_comm]
  conv_lhs => rw [← one_smul L y, ← one, Finset.sum_smul]
  rw [E, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun U m => (su U m).elim fun t ⟨a, b⟩ => by rw [LinearMap.smul_apply, K _ a, b, mul_smul]

theorem pol_eq_zero_of_eigenvector {A 𝓔 : Type} {P : Type*} [Monoid P] [CommRing A] [Ring 𝓔] {X : ArtinAllFields.OperatorCalculus.Cx K} {X' : ArtinAllFields.OperatorCalculus.Cx L} {f₁ : A →+* K} {g₁ : A →+* L} {r : 𝓔 →+* Module.End K (X.homology j)}
    {σ : 𝓔 →+* Module.End L (X'.homology j)} (sp : MC.GeneralisedEigenspace₂.Spec f₁ g₁ r σ) (a : P →* End X) (a' : P →* End X') {o : P → 𝓔} {s : R → 𝓔} {f : R →+* K} {g : R →+* L} (su : Surjective g)
    (ho : ∀ T, r (o T) = hm j (a T) ∧ σ (o T) = hm j (a' T)) (hs : ∀ c, r (s c) = f c • 1 ∧ σ (s c) = g c • 1) {t : P → R} {θ : P →* L} (ht : ∀ T, g (t T) = θ T)
    {v} (ne : v ≠ 0) (ei : ∀ T, hm j (a T) v = f (t T) • v) (m : FreeAlgebra L P) (z : hm j (RankOnePolynomial.pol a' m) = 0) : RankOnePolynomial.pol θ m = 0 := by
  obtain ⟨ι, _, c, T, e⟩ := RankOnePolynomial.exists_sum m
  obtain ⟨c, rfl⟩ := su.comp_left c
  obtain ⟨y, k⟩ := (sp.singular (T := ∑ l, s (c l) * o (T l) - s (∑ l, c l * t (T l)))
    ((Submodule.ne_bot_iff _).2 ⟨v, by simp [ho, hs, ei, Finset.sum_smul, mul_smul], ne⟩)).exists_hasEigenvector
  simp only [e a', e θ, map_sum, map_smul, Function.comp] at z ⊢
  simpa [ho, hs, z, k.2, ht] using k.apply_eq_smul

variable (Z) in
def opP (g : 𝕋 (OO W) D.K n →+* R) : 𝔣.polys Z →* End (𝔣.cx (𝔣.ord 𝔫) g) := ((MC.LValueAlgebra.ρ 𝔣 𝔫 g).comp (𝔣.polys Z).subtype).toMonoidHom
theorem ordinaryFrameOperator_apply (g : 𝕋 (OO W) D.K n →+* R) (T) : opP Z g T = 𝔣.op (𝔣.ord 𝔫) g T.1 := rfl
variable (Z) in
def hkP (i : HIx S) : 𝔣.polys Z := ⟨𝔫.hecke _ S _ i.1.1.1 i.2, Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩))⟩

theorem graph_polys : ThetaCoefficients.graph 𝔣 𝔫 ≤ (𝔣.polys ∅).comap (.fst _ _) := Subring.closure_le.2 <| by
  rintro _ (⟨v, k, -, rfl⟩ | ⟨a, rfl⟩)
  exacts [Subring.subset_closure (.inr (.inl ⟨_, _, rfl⟩)), Subring.subset_closure (.inr (.inr ⟨a, rfl⟩))]

variable (Y u θ) in
structure IsTh : Prop where
  letter : ∀ T ∈ Z, 𝔣.IsLetter T
  spec : ∀ (T : 𝔣.polys Z) a c, 𝔣.ThU Y T.1 a c → u c * θ T = u a
  frac : ∀ T : 𝔣.polys Z, ∃ a c, IsUnit (u c) ∧ 𝔣.ThU Y T.1 a c
  on : ∀ {Ω : Type} [Field Ω] {ω : G →+* Ω}, Injective ω → ∃ e val, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) ((ω.comp u).comp (data (OO W) D.K n).toRingHom) e val ∧ (∀ T ∈ e.support, T ∈ 𝔣.polys ∅) ∧
    ∀ T : 𝔣.polys Z, val T.1 = ω (θ T)

theorem exists_on (h : 𝔣.IsLine 𝔫 (hecke Y)) (s : 𝒰 (OO W) D.K n →+* L) (k : RingHom.ker s = Y) : ∃ e val, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) (s.comp (data (OO W) D.K n).toRingHom) e val ∧
    (∀ T ∈ e.support, T ∈ 𝔣.polys ∅) ∧ ∀ T a c, 𝔣.ThU Y T a c → s c * val T = s a := by
  obtain ⟨pr, -, e, su, on⟩ := h
  obtain ⟨ι, eι⟩ := exists_ext (J := hecke Y) (s.comp (data (OO W) D.K n).toRingHom) (k ▸ rfl)
  replace on := on.map ι
  rw [eι] at on
  refine ⟨_, _, on, fun T m => su T (Finsupp.support_mapRange m), fun T a c th => ?_⟩
  obtain ⟨x, y, ny, e⟩ := ThetaCoefficients.exists_frac (𝔣.theta (hecke Y) T)
  have z : s _ = 0 := k.ge (th x y e)
  replace eι (r) : ι (gen _ r) = s (data _ _ n r) := RingHom.congr_fun eι r
  replace e := congrArg ι e
  rw [ι.map_mul, eι, eι] at e
  rw [s.map_sub, s.map_mul, s.map_mul] at z
  refine mul_left_cancel₀ (a := s (data _ _ n y)) (fun h => ny (k.le h)) ?_
  rw [Function.comp_apply]; linear_combination s c * e - z

theorem exists_th [IsDomain G] (dp : S.IsDeep) (le : Cond.all (OO W) n {} S ≤ Y) (h : 𝔣.IsLine 𝔫 (hecke Y)) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (r : RegAt Y 𝔰) (k : RingHom.ker u = Y)
    (un : ∀ a ∉ 𝔰, IsUnit (u a)) : ∃ θ : 𝔣.polys Z →+* G, IsTh Y u θ := by
  choose a c nc th using fun T : 𝔣.polys Z => (h.defAtU dp (k ▸ RingHom.ker_isPrime u) le hZ r T.2).2
  choose t ht using fun T => (un _ (nc T)).dvd (a := u (a T))
  have K {Ω : Type} [Field Ω] {ω : G →+* Ω} {val : 𝔣.Ops 𝔫 → Ω} (sp : ∀ T a c, 𝔣.ThU Y T a c → ω (u c) * val T = ω (u a)) (T : 𝔣.polys Z) : val T.1 = ω (t T) :=
    ((un _ (nc T)).map ω).mul_left_cancel (by rw [sp _ _ _ (th T), ht, ω.map_mul])
  have E {Ω : Type} [Field Ω] {ω : G →+* Ω} (inj : Injective ω) := exists_on h (ω.comp u) ((RingHom.ker_comp_of_injective u inj).trans k)
  obtain ⟨Ω, _, ω, inj⟩ := exists_field G
  obtain ⟨e, val, on, su, sp⟩ := E inj
  have V := K (ω := ω) sp
  obtain ⟨θ, rfl⟩ : ∃ θ : 𝔣.polys Z →+* G, ⇑θ = t := ⟨.mk' ⟨⟨t, inj (by rw [← V, ω.map_one]; exact ThetaCoefficients.val_one on.has)⟩, fun x y => inj (show ω (t _) = ω (t x * t y) by
    rw [ω.map_mul, ← V, ← V, ← V]; exact ThetaCoefficients.val_mul on su hZ _ y.2 _)⟩ fun x y => inj (show ω (t _) = ω (t x + t y) by
    rw [ω.map_add, ← V, ← V, ← V]; exact (ThetaCoefficients.valAdd on.has).map_add _ _), rfl⟩
  exact ⟨θ, hZ, fun T a c h => inj (by rw [ω.map_mul, ← V]; exact sp _ _ _ h), fun T => ⟨_, _, un _ (nc T), th T⟩, fun inj => (E inj).imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, K h.2.2⟩⟩

theorem on_of_proj (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) {g : 𝕋 (OO W) D.K n →+* R} {τ : 𝔣.Tower 𝔫} {e} (m : e ∈ Submodule.span R (Set.range fun T : 𝔣.polys Z => 𝔣.op τ g T.1))
    {v : Vec _ (Sh.top (n + 1) 𝔫.K)} (pr : v.IsProj e) (val : ∀ i, v.val (𝔣.op τ g (hkP Z i).1) = g ((uT _ _ n).rev i.1.1 i.2)) :
    ∃ e, 𝔣.CutsOutRankOneEigenmodule τ g e (fun T => v.val (𝔣.op τ g T)) ∧ ∀ T ∈ e.support, T ∈ 𝔣.polys Z := by
  obtain ⟨e, su, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R (v := 𝔣.op τ g) (s := 𝔣.polys Z) (x := e)).1 (by rw [Set.image_eq_range]; exact m)
  replace su : ∀ T ∈ e.support, T ∈ 𝔣.polys Z := su
  refine ⟨e, ⟨fun w hw i T => ?_, v, pr, fun _ => rfl⟩, su⟩
  simp only [ThetaCoefficients.op_mul]
  rw [← val (⟨w, hw⟩, i)]
  exact (Sh.AutomorphicLocus.eig_of_comm pr ((Sh.AutomorphicLocus.homotopyCentralizer _).sum_mem fun U m => Subalgebra.smul_mem _ (Sh.AutomorphicLocus.central hZ (su U m) (hkP ∅ (⟨w, hw⟩, i)).2) (e U))).2 _

namespace IsTh
variable (h : IsTh Y u θ)
include h

theorem vec {ω : G →+* L} (inj : Injective ω) : letI a T := hm (Sh.top (n + 1) 𝔫.K) (opP Z ((ω.comp u).comp (data (OO W) D.K n).toRingHom) T)
    (∃ v, v ≠ 0 ∧ ∀ T, a T v = ω (θ T) • v) ∧ ∀ c, (∀ i, a (hkP Z i) c = ω (u (data _ _ n ((uT _ _ n).rev i.1.1 i.2))) • c) → ∀ T, a T c = ω (θ T) • c := by
  obtain ⟨e, val, on, su, V⟩ := h.on inj
  obtain ⟨c, pr, hv⟩ := on.2
  obtain ⟨v, ne, sp, k⟩ := line_aux (MC.LValueAlgebra.ρ 𝔣 𝔫 _) _ _ (e := e) pr hv (ThetaCoefficients.sum_one on) fun U m => (ThetaCoefficients.exists_graph (su U m)).imp fun t m => ⟨m, ThetaCoefficients.val_graph on.has m⟩
  replace k (T : 𝔣.polys Z) := (k T.1 fun U m => Sh.AutomorphicLocus.central h.letter T.2 (su U m)).trans (congrArg (· • v) (V T))
  refine ⟨⟨v, ne, k⟩, fun y ei T => ?_⟩
  obtain ⟨r, rfl⟩ := sp y <| by
    rintro _ (⟨w, i, hw, rfl⟩ | ⟨a, rfl⟩)
    · exact ei (⟨w, hw⟩, i)
    · exact LinearMap.congr_fun ((congrArg (hm _) (Sh.AutomorphicLocus.frame_scalar a)).trans ((hm _).commutes _)) y
  exact (LinearMap.map_smul _ r v).trans ((congrArg (r • ·) (k T)).trans (smul_comm ..))

variable [IsDomain G]
theorem graph {T : 𝔣.polys Z} {t} (m : (T.1, t) ∈ ThetaCoefficients.graph 𝔣 𝔫) : θ T = u (data _ _ n t) := by
  obtain ⟨Ω, _, ω, inj⟩ := exists_field G
  obtain ⟨e, val, on, -, V⟩ := h.on inj
  exact inj ((V T).symm.trans (ThetaCoefficients.val_graph on.has m))
theorem hecke (i) : θ (hkP Z i) = u (data _ _ n ((uT _ _ n).rev i.1.1 i.2)) := h.graph (Subring.subset_closure (.inl ⟨_, _, i.1.2, rfl⟩))

theorem values (dp : S.IsDeep) (ku : rel₀ _ n S ≤ RankInduction₂.hecke (RingHom.ker u)) [Algebra R L] [IsLocalHom (algebraMap R L)] {g : 𝕋 (OO W) D.K n →+* R} {t : 𝔣.polys Z →* L} {χ : 𝔣.polys Z →* R} {I}
    (top : RankOnePolynomial.Top (hm (Sh.top (n + 1) 𝔫.K)) (opP Z g) t I χ) (res : ∀ T, algebraMap R L (χ T) = t T) {val} (has : 𝔣.Has (𝔣.ord 𝔫) g val)
    (rv : ∀ T : 𝔣.polys Z, algebraMap R L (val T.1) = t T) (kg : rel₀ _ n S ≤ RingHom.ker g) :
    (∀ r, ∃ T, θ T = u (data _ _ n r) ∧ χ T = g r) ∧ ∀ e, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e val → (∀ T ∈ e.support, T ∈ 𝔣.polys Z) → ∀ T, χ T = 0 → val T.1 = 0 := by
  have K (c : Vec (𝔣.cx (𝔣.ord 𝔫) g) (Sh.top (n + 1) 𝔫.K)) (hv : ∀ T, c.val (𝔣.op (𝔣.ord 𝔫) g T) = val T) := top.values c (fun T => by rw [ordinaryFrameOperator_apply, hv]; exact rv T) res
  refine ⟨fun r => ?_, fun e on su T z => ?_⟩
  · obtain ⟨Ω, _, ω, inj⟩ := exists_field G
    obtain ⟨_, _, on, -⟩ := h.on inj
    obtain ⟨x, m, a, b⟩ := exists_poly dp has on.has kg (fun r m => (congrArg ω (ku m)).trans ω.map_zero) r
    obtain ⟨c, hv⟩ := has.2
    have m' : x.1 ∈ 𝔣.polys ∅ := graph_polys m
    exact ⟨⟨x.1, ThetaCoefficients.polys_mono m'⟩, (h.graph (t := x.2) m).trans (inj b), (K c hv).1 _ _ (fun U => commute_homologyMap_of_mem_centralizer (Sh.AutomorphicLocus.central h.letter U.2 m'))
      fun U => by rw [ordinaryFrameOperator_apply, ordinaryFrameOperator_apply, hv, hv, ← a]; exact ThetaCoefficients.val_right has x m U.1⟩
  · obtain ⟨c, pr, hv⟩ := on.2
    rw [← hv, ← ordinaryFrameOperator_apply]
    exact ((K c hv).2 (∑ U ∈ e.support, e U • MC.LValueAlgebra.ρ 𝔣 𝔫 g U) (Submodule.sum_mem _ fun U m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨U, su U m⟩, rfl⟩)) pr T z)

theorem occurs (dp : S.IsDeep) [IsDomain R] {l : G →+* R} (il : Injective l) {π : R →+* L} (su : Surjective π) {g : 𝕋 (OO W) D.K n →+* L} (e : ∀ r, π (l (u (data _ _ n r))) = g r)
    {t : 𝔣.polys Z →* L} (ht : ∀ T, π (l (θ T)) = t T) : ∀ m : FreeAlgebra L (𝔣.polys Z), hm (Sh.top (n + 1) 𝔫.K) (RankOnePolynomial.pol (opP Z g) m) = 0 → RankOnePolynomial.pol t m = 0 := by
  obtain ⟨Ω, _, ω, inj⟩ := exists_field R
  obtain ⟨v, ne, ei⟩ := (h.vec (ω := ω.comp l) (inj.comp il)).1
  obtain ⟨A, 𝓔, _, _, f₁, g₁, r, σ, o, s, sp, ho, hs, -⟩ := MC.LValueAlgebra.spec 𝔣 𝔫 dp ((l.comp u).comp (data (OO W) D.K n).toRingHom) (f := ω) (g := π)
    (((RingHom.injective_iff_ker_eq_bot ω).1 inj).trans_le bot_le) (f' := ((ω.comp l).comp u).comp (data (OO W) D.K n).toRingHom) rfl (RingHom.ext e) (Sh.top (n + 1) 𝔫.K)
  exact pol_eq_zero_of_eigenvector sp (opP Z _) (opP Z g) su (fun T => ho T.1) hs ht ne ei

theorem line (dp : S.IsDeep) [CharZero K] {s : G →+* L} {φ : K →+* L} {s₀ : 𝒰 (OO W) D.K n →+* K} (e : ∀ a, φ (s₀ a) = s (u a)) {g : 𝕋 (OO W) D.K n →+* K} (eg : ∀ r, g r = s₀ (data _ _ n r))
    {m : FreeAlgebra L (𝔣.polys Z)} {c : Vec _ (Sh.top (n + 1) 𝔫.K)} (pr : c.IsProj (RankOnePolynomial.pol (opP Z (φ.comp g)) m)) (hv : ∀ T, c.val (opP Z _ T) = s (θ T)) :
    ∃ val, (∃ e, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) g e val ∧ ∀ T ∈ e.support, T ∈ 𝔣.polys Z) ∧ ∀ T ∈ 𝔣.polys Z, ∀ a c, 𝔣.ThU Y T a c → s₀ c * val T = s₀ a := by
  have (T : 𝔣.polys Z) : ∃ t, φ t = s (θ T) := by
    obtain ⟨a, c, un, th⟩ := h.frac T
    exact ⟨s₀ a / s₀ c, by rw [map_div₀, e, e, ← h.spec T a c th, s.map_mul, mul_div_cancel_left₀ _ (un.map s).ne_zero]⟩
  choose t ht using this
  obtain ⟨t, rfl⟩ : ∃ t' : 𝔣.polys Z →* K, ⇑t' = t := ⟨⟨⟨t, φ.injective (by rw [ht, θ.map_one, s.map_one, φ.map_one])⟩,
    fun x y => φ.injective (show φ (t _) = φ (t x * t y) by rw [φ.map_mul, ht, ht, ht, θ.map_mul, s.map_mul])⟩, rfl⟩
  obtain ⟨r, be⟩ := (MC.LValueAlgebra.same 𝔣 𝔫 g fun X _ => ∃ r, Sh.Betti 1 X r).mp (MC.LValueAlgebra.betti 𝔣 𝔫 dp (MC.LValueAlgebra.ae' 𝔣 g))
  obtain ⟨k, rk⟩ := be (Sh.top (n + 1) 𝔫.K)
  rw [one_pow, one_smul] at rk
  obtain ⟨ι, _, d, T, sum⟩ := RankOnePolynomial.exists_sum m
  obtain ⟨f, mem, w, pr, hw⟩ := Sh.AutomorphicLocus.descend (c := d) (T := T) (a := fun T : 𝔣.polys Z => 𝔣.op (𝔣.ord 𝔫) g T.1) (b := fun T => opP Z (φ.comp g) T) rk ⟨opP Z g, rfl⟩ t
    ((𝔣.exists_iso _ g φ).imp fun _ c T => c T.1) ((congrArg c.IsProj (sum (opP Z (φ.comp g)))).mp pr) fun U => (hv U).trans (ht U).symm
  refine ⟨_, on_of_proj h.letter mem pr fun i => (hw _).trans (φ.injective ?_), fun T m a c th => (congrArg _ (hw ⟨T, m⟩)).trans (φ.injective ?_)⟩
  · rw [ht, eg, e, h.hecke]
  · rw [φ.map_mul, e, e, ht, ← s.map_mul, h.spec ⟨T, m⟩ a c th]

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.IsTh
