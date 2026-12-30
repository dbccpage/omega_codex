import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CharacterComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

namespace CharacterBoundary
variable {Fr : Blk.Frame K} {D : Blk.Bd Fr} (V : Vec.Vectors F .one) (S : Vec.Site K E) {A : C.Rec.Ab K 𝒢}

instance : IsAdicComplete (IsLocalRing.maximalIdeal (C.Rec.CompletedUnramifiedIntegers p K)) (C.Rec.CompletedUnramifiedIntegers p K) := PluckerOverconvergence.complete _

local notation "ι" => Subring.subtype (C.Rec.CompletedUnramifiedIntegers p K)

def U (t : Bool) (x : Vec.Pt K) : ℂ_[p] := V.u t 1 x.n x.χ * x.χ Blk.primeUnit₂ ^ (x.n / 2)

def fac (κ : Emb p K → ℂ_[p]ˣ) (t : Bool) (k : Emb p K → ℤ) : ℂ_[p] := ∏ σ : cmType K t, (k σ.1 - 1).toNat.factorial * (κ σ.1 : ℂ_[p]) ^ k σ.1

variable (𝔈) in
theorem ev_isFar : ∀ᶠ y in S.far 𝔈 ℂ_[p], ∃ j, Vec.IsFar 𝔈 j y.1 :=
  S.of_far (P := fun x => ∃ j, Vec.IsFar 𝔈 j x) (Vec.eventually_far.2 fun j => ⟨0, fun _ _ h => ⟨j, h⟩⟩)

theorem exists_det (hp : 7 ≤ p) (hs : IsList K s) (hS : S.π = A.art) (t : Bool) (c : Fin a → K.fixingSubgroup →₀ E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K))
    (ov : ∀ i g, (c i g).IsOver) (comm : ∀ i, ∀ g ∈ (c i).support, g ∈ commutator K.fixingSubgroup) : ∃ β : E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K), β.IsOver ∧
    ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ χ k e, IsGalPt A y χ k → A.IsExps 𝔈.toRoots χ k (s t) e → U V t y.1 * E.val ι β y.2 =
      (∏ i, ((k (C.Rec.emb K (s t i)) - 1).toNat.factorial : ℂ_[p])) * (Matrix.of fun i j => C.Gal.val (chainAt ι (c i) y.2) fun g => e j g.1).det := by
  classical
  have (g : K.fixingSubgroup) : ∃ x : C.Rec.comm K, g ∈ commutator _ → x.1 = g := by
    by_cases h : g ∈ commutator _
    exacts [⟨⟨g, K.fixingSubgroup.map_subtype_commutator.le ⟨g, h, rfl⟩⟩, fun _ => rfl⟩, ⟨1, fun k => (h k).elim⟩]
  choose r hr using this
  choose X oX hX using fun g : Fin a → _ => exists_plucker hp hs V S hS t (r ∘ g)
  have H := HasBoundaryChainValues.app (pt K) (fun i => hasC ι (ov i)) fun g => has_val ι (oX g)
  refine ⟨_, H.1, ?_⟩
  filter_upwards [S.of_near H.2, (Fintype.piFinset fun i => (c i).support).eventually_all.2 fun g _ => hX g] with y v h χ k e hy he
  have sub i : (chainAt ι (c i) y.2).support ⊆ (c i).support := Finsupp.support_finset_sum.trans
    (Finset.biUnion_subset.2 fun g m => Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 m))
  rw [v, ← WedgeDagger.app_wedge, C.Gal.app_eq_sum _ _ sub, C.Gal.app_eq_sum _ _ sub, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g m => ?_
  have := h g m χ k e hy he
  simp only [Function.comp_apply, fun i => hr _ (comm i _ (Fintype.mem_piFinset.1 m i))] at this
  rw [mul_left_comm, mul_left_comm _ _ (Matrix.det _), ← this, U, hy.on]; rfl

theorem wedge_eq (hs : IsList K s) (H : Halves D E A.gal (unr K)) (loc : Blk.IsLocal E (onUnits A.gal)) :
    ∃ (d : _) (u : (Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢)ˣ), IsDet₀ (a := a) A d ∧ ∀ᶠ η : Chars 𝒢 ℂ_[p] in E.near ℂ_[p], ∀ (χ : C.Rec.Char p 𝒢) e h x,
      (∀ g, (η g : ℂ_[p]) = χ.toC g) → IsWedge₀ A d χ e h x → (∀ i j, C.Gal.val (chainAt ι (H.c (resEmb K (s false i))) η) (fun g => e j g.1) = 0) →
      (Matrix.of fun i j => C.Gal.val (chainAt ι (H.c (resEmb K (s true i))) η) fun g => e j g.1).det *
        (Matrix.of fun i j => C.Gal.val (chainAt ι (H.c (resEmb K (s false i))) η) (h j)).det = x * (pt K).evHom η u := by
  obtain ⟨d, hd, u, vol⟩ := H.exists_det (pt K) hs true
  obtain ⟨d₀, u₀, h₀, e₀⟩ := exists_det₀ A hs hd
  obtain ⟨g, ne⟩ := exists_tau ℂ_[p] loc
  refine ⟨d₀, u₀ * u, h₀, ?_⟩
  filter_upwards [vol g, ne] with η vol ne χ e h x hη w kill
  have k := WedgeDagger.det_three (e := fun j (g : K.fixingSubgroup) => e j g.1) h (c := fun i => chainAt ι (H.c (hs.sumEquiv true i)) η) (fun _ => H.val_tau η _) kill g
  have τ : (fun g => χ.toC (A.gal g)) - 1 = Halves.tau ℂ_[p] A.gal η := funext fun g => congrArg (· - 1) (hη _).symm
  simp only [IsWedge₀, IsWedge, τ, e₀ χ η hη, ← mul_assoc] at w
  refine mul_left_cancel₀ ne (((mul_assoc ..).symm.trans k.symm).trans ?_)
  rw [← WedgeDagger.app_wedge, funext w, C.Gal.app_mul, Units.val_mul, map_mul]
  rw [Function.comp_def] at vol
  rw [vol]; ring

variable (D) in
theorem exists_gal (hp : 7 ≤ p) (hs : IsList K s) (hS : S.π = A.art) (loc : Blk.IsLocal E (onUnits A.gal)) {κ} (hκ : Scales Fr 𝔈.toRoots κ) :
    ∃ (β : Bool → E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K)) (u : (Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢)ˣ), (∀ t, (β t).IsOver) ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p], ∀ χ k, IsGalPt A y χ k →
      (∀ t x, (∀ σ, side σ = t → 1 ≤ integerWeights y.1.χ σ) → Ratio D t y.1.χ x → U V t y.1 * E.val ι (β t) y.2 = fac κ t (integerWeights y.1.χ) * x) ∧
      (k = 1 → y.1.η = 1 → ∀ x, Ratio D true y.1.χ x → E.val ι (β true) y.2 * E.val ι (β false) y.2 = (pt K).evHom y.2 u) := by
  have := hs.quad
  obtain ⟨H⟩ := nonempty_halves A.odd D loc (unr K) (pt K) Subtype.val_injective fun _ => rfl
  choose β ov hβ using fun t => exists_det V S hp hs hS t (fun i => H.c (resEmb K (s t i))) (fun _ => H.over_c _) fun _ => H.comm _
  choose γ hγ using H.exists_spans (pt K) (fun _ => rfl) loc A.odd hκ hs
  obtain ⟨d, u, hd, hu⟩ := wedge_eq hs H loc
  obtain ⟨_, ⟨δ, rfl⟩, pr⟩ := exists_product hp hs V S hS hd 1
  have has t := (has_ev E (pt K) (γ t)⁻¹.1).mul (pt K) (has_val ι (ov t))
  refine ⟨_, (γ true)⁻¹ * (γ false)⁻¹ * (δ * u), fun t => (has t).1, ?_⟩
  filter_upwards [eventually_all.2 hβ, S.of_near (eventually_all.2 hγ), S.of_near hu, pr, S.of_near (eventually_all.2 fun t => (has t).2), ev_isFar 𝔈 S,
    S.of_far (eventually_all.2 fun t => V.isScalars.ne_zero t 1 .one)] with y hβ hγ hu pr has ⟨j, far⟩ ne χ k hy
  have w := hasWts hy far.isAlg
  have kk (s) : k (C.Rec.emb K s) = integerWeights y.1.χ (resEmb K s) := hy.wts (resEmb K s)
  have ex t (pos : ∀ σ, side σ = t → 1 ≤ integerWeights y.1.χ σ) : ∃ e, A.IsExps 𝔈.toRoots χ k (s t) e := by
    choose e he using fun i => A.exists_isExp 𝔈.toRoots w ((pos _ (hs.side t i)).trans (kk _).ge)
    exact ⟨e, w, he⟩
  have eχ : onUnits (y.2.comp A.gal) = y.1.χ := ContinuousMonoidHom.ext fun x => Units.ext (by rw [hy.fst, ← hy.snd, ← onUnits_gal]; rfl)
  rw [eχ] at hγ
  replace hγ t := hγ t (A.toGal χ) fun g => by rw [hy.snd, C.Rec.Ab.toGal, dif_pos g.2]; rfl
  constructor
  · intro t x pos hx
    obtain ⟨e, he⟩ := ex t pos
    have det := (hγ t _ e he.exp x hx).det
    simp only [Algebra.algebraMap_self_apply] at det
    rw [has, mul_left_comm, hβ t χ k e hy he, det, mul_left_comm, ← mul_assoc ((pt K).evHom _ _), ← map_mul, Units.inv_mul,
      map_one, one_mul, fac, ← (hs.equiv t).prod_comp, Finset.prod_mul_distrib, mul_assoc]
    simp only [kk]; rfl
  · rintro rfl η x hx
    have pos σ : 1 ≤ integerWeights y.1.χ σ := (hy.wts σ).le
    choose e he using fun t => ex t fun σ _ => pos σ
    have k := hu χ _ _ _ hy.snd (pr η χ e hy he) (hγ true _ _ (he true).exp x hx).kill
    replace hβ t := hβ t χ 1 _ hy (he t)
    simp only [Pi.one_apply, sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, one_mul] at hβ
    have U0 t : U V t y.1 ≠ 0 := mul_ne_zero (ne t (posOn_iff.2 ⟨far.isAlg, fun σ _ => pos σ⟩)) (pow_ne_zero _ (Units.ne_zero _))
    have pp : χ.on A.art p ^ y.1.n = ((y.1.χ Blk.primeUnit₂ : ℂ_[p]) ^ (y.1.n / 2)) ^ 2 := by rw [← pow_mul, Nat.div_two_mul_two_of_even far.even, hy.on]; rfl
    rw [← hβ, ← hβ, pp, val_eq hy.snd] at k
    rw [has, has, mul_mul_mul_comm]
    simp only [Units.val_mul, map_mul]
    refine congrArg _ (mul_left_cancel₀ (mul_ne_zero (U0 true) (U0 false)) ?_)
    unfold U at k ⊢
    linear_combination k

theorem exists_ratio {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {χ : Kˣ →ₜ* Rˣ} {n t} (nr : Blk.Near D.c χ) (lv : Blk.Level n χ) (ev : Even n) (pos : ∀ σ ∈ cmType K t, Blk.Pos χ σ) :
    ∃ μ : R, ∀ δ : Kˣ →ₜ* Rˣ, (∀ u : Kˣ, ‖(u : K)‖ = 1 → δ u = χ u) → Ratio D t δ (μ * δ Blk.primeUnit₂ ^ (n / 2)) := by
  obtain ⟨μ, h⟩ := D.exp_eq (n := n / 2) nr (by rwa [Nat.two_mul_div_two_of_even ev]) pos
  exact ⟨μ, fun δ e => h (f := .id R) δ continuous_id (fun _ => rfl) fun u k => congrArg Units.val (e u k).symm⟩

variable (D) in
theorem exists_univ (hp : 7 ≤ p) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (hs : IsList K s) {κ} (hκ : Scales Fr 𝔈.toRoots κ) (hS : S.IsUniv) :
    ∃ (β : Bool → E.𝔸 (C.Rec.CompletedUnramifiedIntegers p K)) (u : (Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢)ˣ), (∀ t, (β t).IsOver) ∧ ∀ᶠ y in S.far 𝔈 ℂ_[p],
      (∀ t, F.PosOn t .one y.1.χ → ∃ x, Ratio D t y.1.χ x ∧ U V t y.1 * E.val ι (β t) y.2 = fac κ t (integerWeights y.1.χ) * x) ∧
      (integerWeights y.1.χ = 1 → y.1.η = 1 → E.val ι (β true) y.2 * E.val ι (β false) y.2 = (pt K).evHom y.2 u) := by
  have odd : p ≠ 2 := by omega
  obtain ⟨G, _, _, _, ⟨A⟩⟩ := C.Rec.exists_ab K odd mu
  obtain ⟨f, hf⟩ := onUnits_surjective S.π
  obtain ⟨ψ, rfl⟩ := A.gal_univ _ f
  have e u : ψ (A.art u) = S.π u := by rw [← hf, ← onUnits_gal]; rfl
  obtain ⟨E', eℓ, eD⟩ : ∃ E' : Edge p G, (∀ g, E'.ℓ g = E.ℓ (ψ g)) ∧ ∀ g, g ∈ E'.D := by
    obtain ⟨u, -, h⟩ := hS.surj E.γ
    exact ⟨.of (E.ℓ.comp ψ) ⊤ (.of_equiv ⟨Subgroup.topEquiv, continuous_subtype_val, continuous_id.subtype_mk _⟩)
      ⟨A.art u, trivial, by simpa [e, h] using E.ℓ_γ⟩, fun _ => rfl, fun _ => trivial⟩
  let S' : Vec.Site K E' := ⟨A.art, fun _ _ => eD _, fun u h => by rw [eℓ, e]; exact S.ker u h⟩
  have k : E'.IsHom E ψ := ⟨fun _ _ => hS.D_eq ▸ trivial, fun _ _ => by rw [eℓ]⟩
  have loc := isLocal S 1 fun u h => by simpa using hS.ℓ_π u h
  obtain ⟨β, u, ov, H⟩ := exists_gal (A := A) D V S' hp hs rfl (onUnits_gal A ▸ isLocal S' 1 fun u h => by simpa [S', eℓ, e] using hS.ℓ_π u h) hκ
  have has t := Has.map (pt K) k (.id _) (has_val ι (ov t))
  refine ⟨_, Units.map (Iwasawa.push _ ψ).toMonoidHom u, fun t => (has t).1, ?_⟩
  filter_upwards [far_pull (S' := S) k (fun u _ => e u) H, S.ev_lifts, ev_isFar 𝔈 S, level 𝔈 odd hS loc,
    S.of_near (loc.near (C := ℂ_[p]) (R := ℂ_[p]) 1 D.c), S.of_near (eventually_all.2 fun t => (has t).2)] with y H l ⟨j, far⟩ lv nr has
  have un (u : Kˣ) h : y.2.comp S.π u = y.1.χ u := Units.ext (l u h)
  have w := (isAlg_of_wt fun σ => (wt_eq un σ).trans (far.isAlg σ)).2
  have alg g : ∃ x, (y.2 g : ℂ_[p]) = algebraMap (PadicAlgCl p) _ x := by
    obtain ⟨u, h, rfl⟩ := hS.exists_unit g
    rw [l u h]; exact algebraic far.isAlg h
  choose f hf using alg
  obtain ⟨χ, hχ⟩ := exists_algChar y.2 f hf
  have snd g : (y.2 (ψ g) : ℂ_[p]) = C.Rec.Char.toC (χ.comp ψ) g := by rw [hf, hχ]; rfl
  replace H k h := H _ un (χ.comp ψ) k ⟨snd, fun x => by rw [← snd, e]; rfl, h⟩
  dsimp only at H
  rw [w] at H
  have R t (pos : ∀ σ, side σ = t → 1 ≤ integerWeights y.1.χ σ) := exists_ratio (t := t) (nr y.1.χ fun u h => ((mul_one _).trans (l u (norm_of_near h))).symm) lv far.even
    fun σ m => by
      have := pos σ (by simpa [cmType] using m)
      exact ⟨(integerWeights y.1.χ σ).toNat, by omega, by rw [far.isAlg σ, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]⟩
  constructor
  · intro t pos
    replace pos := (posOn_iff.1 pos).2
    obtain ⟨μ, hμ⟩ := R t pos
    have inj : Function.Injective (cEmb (p := p) (K := K)) := fun σ τ h => AlgHom.ext fun x => (algebraMap _ ℂ_[p]).injective (AlgHom.congr_fun h x)
    have := (H _ (inj.extend_apply (integerWeights y.1.χ) 0)).1 t _ pos (hμ _ un)
    refine ⟨_, hμ _ fun _ _ => rfl, mul_right_cancel₀ (pow_ne_zero (y.1.n / 2) (y.2.comp S.π Blk.primeUnit₂).ne_zero) ?_⟩
    dsimp only [U] at this ⊢
    rw [has, ← V.isScalars.congr t 1 _ _ _ un]
    linear_combination (y.1.χ Blk.primeUnit₂ : ℂ_[p]) ^ (y.1.n / 2) * this
  · intro one η
    obtain ⟨μ, hμ⟩ := R true fun σ _ => (congrFun one σ).ge
    rw [has, has, (H 1 fun σ => (congrFun one σ).symm).2 rfl η _ (hμ _ un)]
    exact ((pt K).ev_push ψ _ _).symm

variable (F) in
include F in
theorem exists_list [HasQuad K] : ∃ a > 0, ∃ s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p, IsList K s := by
  choose r hr using fun σ : Emb p K => show ∃ s : PadicAbsoluteGaloisGroup₂ p, s.toAlgHom.comp K.val = σ from C.Rec.ClassFieldTheory₂.embeddingOfGalois_surjective σ
  exact ⟨_, (F.emb.symm K.val).2.pos, fun t i => r (F.emb (t, i)), ‹_›, by simpa only [hr] using F.emb.bijective, fun t i => by rw [hr, F.side_emb]⟩

end CharacterBoundary

open CharacterBoundary in
theorem exists_pair [HasQuad K] (hp : 7 ≤ p) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) {Fr : Blk.Frame K} (D : Blk.Bd Fr) {κ} (hκ : Scales Fr 𝔈.toRoots κ)
    (V : Vec.Vectors F .one) (S : Vec.Site K E) : ∃ b, IsPair D κ V S b := by
  obtain ⟨a, -, s, hs⟩ := exists_list F
  obtain ⟨G, _, _, _, E₀, S₀, h₀⟩ := Vec.exists_isUniv K
  obtain ⟨β, u, ov, H⟩ := exists_univ D V S₀ hp mu hs hκ h₀
  have hv t := has_val (C.Rec.CompletedUnramifiedIntegers p K).subtype (ov t)
  have hm := (hv true).mul (pt K) (hv false)
  have hu := has_ev E₀ (pt K) u.1
  have prod : β true * β false = algebraMap _ _ u.1 := by
    obtain ⟨z, hz⟩ := h₀.exists_tendsto 𝔈
    obtain ⟨δ, hδ⟩ := h₀.exists_character_weights_eq 1
    refine sub_eq_zero.1 (E₀.eq_zero (pt K) z Subtype.val_injective (hm.1.sub hu.1) δ fun ξ fin => frequently_atTop.2 fun N => ?_)
    obtain ⟨n, le, h⟩ := ((eventually_ge_atTop N).and (eventually_inf_principal.1 ((hz (δ * ξ)).eventually
      (H.and (S₀.of_near (hm.2.and (hu.2.and (E₀.val_sub (pt K) hm.1 hu.1)))))))).exists
    obtain ⟨⟨-, h⟩, a, b, c⟩ := h (hδ ξ fin z _).1
    exact ⟨2 * n, by omega, c.trans (sub_eq_zero.2 (a.trans ((h (hδ ξ fin z _).2 rfl).trans b.symm)))⟩
  obtain ⟨φ, k, e⟩ := h₀.exists_hom S
  have un : ∀ t, IsUnit (β t) := Bool.forall_bool.2 (IsUnit.mul_iff.1 (prod ▸ u.isUnit.map _)).symm
  choose b hb using fun t => (un t).exists_right_inv
  have vb t := has_val (C.Rec.CompletedUnramifiedIntegers p K).subtype ((ov t).of_mul_eq_one (hb t))
  have has t := Has.map (pt K) k (.id _) (vb t)
  refine ⟨_, fun t => (has t).1, ?_, fun t => ?_⟩
  · have : b true * b false = algebraMap _ _ u⁻¹.1 := ((un true).mul (un false)).mul_left_cancel
      (by rw [mul_mul_mul_comm, hb, hb, prod, ← map_mul, u.mul_inv, map_one, one_mul])
    rw [← map_mul, this, Edge.map_algebraMap]
    exact ⟨_, (u⁻¹.isUnit.map _).map _, rfl⟩
  filter_upwards [far_pull k e (H.and (S₀.of_near (((hv t).mul (pt K) (vb t)).eq (has_one (pt K)) (hb t)))), S.of_near (has t).2] with y h v pos
  obtain ⟨⟨h, -⟩, one⟩ := h y.1.χ fun _ _ => rfl
  obtain ⟨x, r, h⟩ := h t pos
  refine ⟨x, r, ?_⟩
  dsimp only [U, fac] at h one
  rw [v, mul_assoc, ← h, mul_comm (E₀.val _ _ _), mul_assoc _ (E₀.val _ _ _), one, mul_one]

end ArtinSoluble.L.CharacterCase
