import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A R X ι : Type} [CommRing A] [IsCNL A]
  [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra A R] [AddCommGroup X] [Module A X] {v : F.Prime}

theorem mem_Dec {g : F.G} : g ∈ Dec v ↔ (g : 𝔾 p) • v.place = v.place := Place.mem_D

theorem up_prime {w : Place p} : up (F.prime w) = true ↔ w ∈ E.P := by
  simp only [up, decide_eq_true_eq]
  rw [← F.mover_smul]
  exact (E.isPrimeSet_P (K := F.G) F.le).stable.smul_mem_iff (F.mover_mem w)

theorem reps (S : F.Lev) : IsReps F.G S.set fun v : S.primes => v.1.place :=
  ⟨fun v => S.mem_primes.1 v.2, fun w h => ⟨⟨_, S.prime_mem_primes.2 h⟩, F.prime_eq_iff.1 (F.prime_place _).symm⟩,
    fun i j g hg e => Subtype.ext (by simpa using (F.prime_eq_iff.2 ⟨g, hg, e⟩).symm)⟩

theorem exists_desc (hp : (p : A) ∈ nonunits A) {K : Subgroup (𝔾 p)} (T) {f : K → X} (hm : ∀ g h, f (g * h) = f g + f h)
    (hc : IsCont A f) (hu : ∀ g ∈ inertiaOff K T, f g = 0) : ∃ χ : Cl K T →* Multiplicative X, ∀ g, f g = (χ (toCl K T g)).toAdd := by
  let χ : K →* Multiplicative X := .mk' (fun g => .ofAdd (f g)) hm
  refine ⟨QuotientGroup.lift (clKer K T) χ fun g hg => ?_, fun _ => rfl⟩
  obtain ⟨N, fg, m, c⟩ := hc
  refine IsCont.krull (x := f g) fg fun n => ?_
  have f1 : f 1 = 0 := map_one χ
  refine Subgroup.mem_sInf.1 hg ((Ring.jacobson A ^ n • N).toAddSubgroup.toSubgroup.comap χ)
    ⟨Subgroup.isOpen_of_mem_nhds _ ((c n 1).mono fun g h => by rwa [f1, sub_zero] at h),
    (Abelianization.commutator_subset_ker χ).trans (Subgroup.ker_le_comap _ _), ⟨n, fun x => ?_⟩, fun w hw x hx => ?_⟩
  · rw [Subgroup.mem_comap, _root_.map_pow]
    show p ^ n • f x ∈ Ring.jacobson A ^ n • N
    rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, ringJacobson_eq_maximalIdeal]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) (m x)
  · show f x ∈ Ring.jacobson A ^ n • N
    simp [hu x ⟨w, hw, hx⟩]

theorem locRep_mem (a : S.H) (v : S.primes) : locRep S a v ∈ Dec v.1 :=
  (Function.surjInv (toCl_surjective v.1.D Set.univ) (S.proj v a)).2.1
theorem cl_locRep (a : S.H) (v : S.primes) : cl v.1.D Set.univ (locRep S a v) = S.proj v a :=
  (cl_coe _).trans (Function.surjInv_eq (toCl_surjective v.1.D Set.univ) _)
theorem prod_locRep (a : S.H) : ∏ v : S.primes, S.loc v.1.place (locRep S a v) = a := by
  simp only [S.loc_place, cl_locRep, S.prod_incl_proj]

theorem sum_global (hp : (p : A) ∈ nonunits A) {f : F.G → X} (hm : ∀ g h, f (g * h) = f g + f h) (hc : IsCont A f)
    (hu : ∀ g ∈ inertiaOff F.G S.set, f g = 0) {a} (ha : a ∈ S.U) : ∑ v, f (locRep S a v) = 0 := by
  obtain ⟨χ, h⟩ := exists_desc hp _ hm hc hu
  have : (χ (S.art a)).toAdd = 0 := by simp [S.mem_U.1 ha]
  rw [← prod_locRep a, map_prod, map_prod, toAdd_prod] at this
  refine (Finset.sum_congr rfl fun v _ => ?_).trans this
  rw [h, S.artin_loc (S.mem_primes.1 v.2) _ (locRep_mem a v)]

variable {ρ : MatRep F.G ι R} {b c : F.G → ι → R} {s s' : F.Prime → ι → R} {e e' : F.G → R} {side : Bool}

theorem dual_dot (g) (x y : ι → R) : (ρ.dual g *ᵥ y) ⬝ᵥ x = y ⬝ᵥ ρ g⁻¹ *ᵥ x := by
  rw [MatRep.dual_apply, mulVec_transpose, dotProduct_mulVec]
theorem cont_dot {T : Type} [TopologicalSpace T] {x y : T → ι → R} (a : IsCont A x) (b : IsCont A y) : IsCont A fun t => x t ⬝ᵥ y t :=
  .sum _ fun i _ => (a.apply i).mul (b.apply i)
theorem isContCocycle_inertiaOff (hb : IsArrow A S ρ b s side) : IsContCocycle A ρ.lin (inertiaOff F.G S.set) b := hb.mem
theorem col_mul (hb : IsArrow A S ρ b s side) (g h) : b (g * h) = b g + ρ g *ᵥ b h := (isContCocycle_inertiaOff hb).mul g h
theorem row_mul (hc : IsArrow A S ρ.dual c s side) (g h x) : c (g * h)⁻¹ ⬝ᵥ x = c h⁻¹ ⬝ᵥ x + c g⁻¹ ⬝ᵥ ρ h *ᵥ x := by
  rw [_root_.mul_inv_rev, col_mul hc, add_dotProduct, dual_dot, inv_inv]
theorem inv_off {g} (h : g ∈ inertiaOff F.G S.set) : g⁻¹ ∈ inertiaOff F.G S.set := let ⟨w, a, c⟩ := h; ⟨w, a, inv_mem c⟩
theorem row_split (hc : IsArrow A S ρ.dual c s' side) (hv : v ∈ S.primes) (u : up v = side) {g} (hg : g ∈ Dec v) (x) :
    c g⁻¹ ⬝ᵥ x = s' v ⬝ᵥ ρ g *ᵥ x - s' v ⬝ᵥ x := by
  rw [hc.split v hv u _ (inv_mem hg), sub_dotProduct, dual_dot, inv_inv]

variable (b c s s' v) in
def lc (g : F.G) : R := if up v then s' v ⬝ᵥ b g else c g⁻¹ ⬝ᵥ s v
theorem thetaAt_eq (g) : thetaAt b c s s' e v g = e g - lc v b c s s' g := rfl

variable (hρ : ρ.IsRep A S.set) (hb : IsArrow A S ρ b s false) (hc : IsArrow A S ρ.dual c s' true) (he : IsCorner A S b c e)
include hb hc

theorem lc_cont (v) : IsCont A (lc v b c s s') := by
  unfold lc; cases up v
  exacts [cont_dot ((isContCocycle_inertiaOff hc).cont.comp continuous_inv) (.const _), cont_dot (.const _) (isContCocycle_inertiaOff hb).cont]
theorem lc_mul (hv : v ∈ S.primes) {g h} (hg : g ∈ Dec v) (hh : h ∈ Dec v) :
    lc v b c s s' (g * h) = lc v b c s s' g + lc v b c s s' h + c g⁻¹ ⬝ᵥ b h := by
  unfold lc; split_ifs with u
  · rw [row_split hc hv u hg, col_mul hb, dotProduct_add]; ring
  · rw [row_mul hc, hb.split v hv (by simpa using u) h hh, dotProduct_sub]; ring

include he
theorem theta_cont (v) : IsCont A (thetaAt b c s s' e v) := he.cont.sub (lc_cont hb hc v)
theorem theta_mul (hv : v ∈ S.primes) {g h} (hg : g ∈ Dec v) (hh : h ∈ Dec v) :
    thetaAt b c s s' e v (g * h) = thetaAt b c s s' e v g + thetaAt b c s s' e v h := by
  simp only [thetaAt_eq, he.mul, lc_mul hb hc hv hg hh]; ring
theorem theta_inv (hv : v ∈ S.primes) {g} (hg : g ∈ Dec v) : thetaAt b c s s' e v g⁻¹ = -thetaAt b c s s' e v g := by
  have h1 := theta_mul hb hc he hv hg (inv_mem hg)
  have h2 := theta_mul hb hc he hv hg (one_mem _)
  rw [mul_inv_cancel] at h1; rw [mul_one] at h2
  linear_combination -h1 - h2

include hρ
theorem triple_hom : ∃ T : S.H →* Multiplicative R, (∀ a, triple S b c s s' e a = (T a).toAdd) ∧
    ∀ v ∈ S.primes, ∀ g ∈ Dec v, (T (S.loc v.place g)).toAdd = thetaAt b c s s' e v g := by
  have K (v : S.primes) : ∃ χ : v.1.H →* Multiplicative R, ∀ g ∈ Dec v.1, thetaAt b c s s' e v g = (χ (cl _ _ g)).toAdd := by
    obtain ⟨χ, h⟩ := exists_desc hρ.p_mem (K := v.1.D) .univ (f := Tate.loc v.1.place (thetaAt b c s s' e v))
      (fun g h => theta_mul hb hc he v.2 (g := Tate.toK g) (h := Tate.toK h) g.2.1 h.2.1)
      ((theta_cont hb hc he _).comp (continuous_subtype_val.subtype_mk _)) (by simp [inertiaOff])
    exact ⟨χ, fun g hg => by rw [cl_of_mem (K := v.1.D) (g := g) ⟨hg, g.2⟩, ← h]; rfl⟩
  choose χ h using K
  refine ⟨∏ v, (χ v).comp (S.proj v : S.H →* _), fun a => ?_, fun v hv g hg => ?_⟩
  · rw [MonoidHom.finset_prod_apply, toAdd_prod]
    exact Finset.sum_congr rfl fun v _ => by rw [h v _ (locRep_mem a v), cl_locRep]; rfl
  · lift v to S.primes using hv
    rw [MonoidHom.finset_prod_apply, S.loc_place, Fintype.prod_eq_single v, h v g hg]
    · simp
    · intro u n; simp [S.proj_incl_of_ne (Subtype.coe_ne_coe.2 n)]

theorem congr (x y : ι → R) {s₁ s₁' : F.Prime → ι → R} (h₁ : ∀ v ∈ S.primes, if up v then s₁' v = s' v + y else s₁ v = s v + x)
    (he' : IsCorner A S (fun g => b g + (ρ g *ᵥ x - x)) (fun g => c g + (ρ.dual g *ᵥ y - y)) e') {a} (ha : a ∈ S.U) :
    triple S (fun g => b g + (ρ g *ᵥ x - x)) (fun g => c g + (ρ.dual g *ᵥ y - y)) s₁ s₁' e' a = triple S b c s s' e a := by
  rw [← sub_eq_zero, triple, triple, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun v _ => ?_).trans (sum_global hρ.p_mem
    (f := fun g => e' g - e g - c g⁻¹ ⬝ᵥ x - y ⬝ᵥ (b g + (ρ g *ᵥ x - x))) (fun g h => ?_) ?_ (fun g h => ?_) ha)
  · have h := h₁ v v.2
    unfold thetaAt; split_ifs at h ⊢ with u
    · simp only [h, row_split hc v.2 u (locRep_mem a v), add_dotProduct, dotProduct_add, dotProduct_sub]; ring
    · simp only [h, hb.split v v.2 (by simpa using u) _ (locRep_mem a v), add_dotProduct, dotProduct_add, dotProduct_sub,
        sub_dotProduct, dual_dot, inv_inv]; ring
  · simp only [he.mul, he'.mul, row_mul hc, col_mul hb, add_dotProduct, dotProduct_add, dotProduct_sub,
      sub_dotProduct, dual_dot, inv_inv, _root_.map_mul, mulVec_mulVec]; ring
  · exact ((he'.cont.sub he.cont).sub (cont_dot ((isContCocycle_inertiaOff hc).cont.comp continuous_inv) (.const _))).sub
      (cont_dot (.const _) ((isContCocycle_inertiaOff hb).cont.add (hρ.cobd x).cont))
  · simp [he.unr g h, he'.unr g h, (isContCocycle_inertiaOff hb).unr g h, (isContCocycle_inertiaOff hc).unr _ (inv_off h), hρ.unr g h]

theorem indep (he' : IsCorner A S b c e') {a} (ha : a ∈ S.U) : triple S b c s s' e' a = triple S b c s s' e a := by
  simpa using congr hρ hb hc he 0 0 (s₁ := s) (s₁' := s') (e' := e') (by simp) (by simpa using he') ha

theorem pull {F' : Fld E} {S' : F'.Lev} (γ : 𝔾 p) (hγ : ∀ x ∈ F'.G, γ * x * γ⁻¹ ∈ F.G) (π : F'.G →* F.G)
    (hπ : ∀ x, (π x : 𝔾 p) = γ * x * γ⁻¹) (hS : ∀ w, w ∈ S' ↔ γ • w ∈ S) (hE : γ ∈ E.E) (h : F'.Prime → F.G)
    (hh : ∀ v, (h v : 𝔾 p) • (F.prime (γ • v.place)).place = γ • v.place) :
    let s₁ v := ρ (h v) *ᵥ s (F.prime (γ • v.place)) - b (h v)
    let s₁' v := ρ.dual (h v) *ᵥ s' (F.prime (γ • v.place)) - c (h v)
    IsArrow A S' (ρ.comp π) (b ∘ π) s₁ false ∧ IsArrow A S' (MatRep.dual (ρ.comp π)) (c ∘ π) s₁' true ∧ IsCorner A S' (b ∘ π) (c ∘ π) (e ∘ π) ∧
      ∀ a, triple S' (b ∘ π) (c ∘ π) s₁ s₁' (e ∘ π) a = triple S b c s s' e (S'.levelConjugationHom S γ hγ a) := by
  have cπ : Continuous π := continuous_induced_rng.2 (by simp only [Function.comp_def, hπ]; fun_prop)
  have off : ∀ g ∈ inertiaOff F'.G S'.set, π g ∈ inertiaOff F.G S.set := fun g ⟨w, a, c⟩ =>
    ⟨γ • w, mt (hS w).2 a, by rw [hπ]; exact Place.conj_mem_I_smul.2 c⟩
  have mem : ∀ v ∈ S'.primes, F.prime (γ • v.place) ∈ S.primes := fun v hv => S.prime_mem_primes.2 ((hS _).1 (S'.mem_primes.1 hv))
  have hu (v : F'.Prime) : up (F.prime (γ • v.place)) = up v := by
    rw [Bool.eq_iff_iff, up_prime, (E.isPrimeSet_P le_rfl).stable.smul_mem_iff hE, ← up_prime (F := F'), F'.prime_place]
  have st (v) (g) (hg : g ∈ Dec v) : (π g : 𝔾 p) • (h v : 𝔾 p) • (F.prime (γ • v.place)).place = (h v : 𝔾 p) • (F.prime (γ • v.place)).place := by
    rw [hh, hπ, mul_smul, mul_smul, inv_smul_smul, mem_Dec.1 hg]
  have K {ρ : MatRep F.G ι R} {b s side} (hb : IsArrow A S ρ b s side) :
      IsArrow A S' (ρ.comp π) (b ∘ π) (fun v => ρ (h v) *ᵥ s (F.prime (γ • v.place)) - b (h v)) side :=
    ⟨(isContCocycle_inertiaOff hb).transport (π' := MatRep.lin (ρ.comp π)) π cπ off .id fun _ _ => rfl, fun v hv u g hg =>
      (isContCocycle_inertiaOff hb).trivial_smul (z := (F.prime (γ • v.place)).place) (fun d hd => hb.split _ (mem v hv) ((hu v).trans u) d (mem_Dec.2 hd))
        (h v) (π g) (st v g hg)⟩
  refine ⟨K hb, ?_, ⟨fun g h => by simp [he.mul], he.cont.comp cπ, fun g h => he.unr _ (off g h)⟩, fun a => ?_⟩
  · rw [show MatRep.dual (ρ.comp π) = ρ.dual.comp π by ext1; simp]; exact K hc
  obtain ⟨T, t1, t2⟩ := triple_hom hρ hb hc he
  conv_rhs => rw [t1, ← prod_locRep a, map_prod, map_prod, toAdd_prod]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hg := locRep_mem a v
  generalize locRep S' a v = g at hg
  obtain ⟨d, hd, k⟩ : ∃ d ∈ Dec (F.prime (γ • v.1.place)), π g = h v * d * (h v)⁻¹ :=
    ⟨(h v)⁻¹ * π g * h v, mem_Dec.2 (by push_cast; rw [mul_smul, mul_smul, st _ g hg, inv_smul_smul]), by group⟩
  have l := S.loc_smul (w := (F.prime (γ • v.1.place)).place) (a := d) (h v).2
  rw [hh] at l
  rw [S'.levelConjugationHom_loc S hγ (S'.mem_primes.1 v.2) g.2, ← hπ, k]
  push_cast
  rw [l, t2 _ (mem _ v.2) d hd]
  simp only [thetaAt, ← hu v, Function.comp]
  have hw := mem _ v.2
  generalize F.prime (γ • v.1.place) = w at hw hd
  split_ifs with u
  · have q := congrArg (fun g => e g - s' w ⬝ᵥ b g) (show (h v)⁻¹ * π g = d * (h v)⁻¹ by rw [k]; group)
    simp only [he.mul, col_mul hb, row_split hc hw u hd, inv_inv, dotProduct_add] at q
    rw [sub_dotProduct, dual_dot]; linear_combination q
  · have q := congrArg (fun g => e g - c g⁻¹ ⬝ᵥ s w) (show π g * h v = h v * d by rw [k]; group)
    simp only [he.mul, row_mul hc, hb.split w hw (by simpa using u) d hd, dotProduct_sub] at q
    rw [dotProduct_sub, map_inv]; linear_combination q

end ArtinAllFields.Gal.Mx
