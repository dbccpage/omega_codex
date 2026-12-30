import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {R κ σ : Type} [CommRing R] [IsCNL R] [Field κ] [Algebra R κ]
  [Fintype σ] {v : σ → Place p} {w : Place p}

theorem exists_cocycle_ne_zero_loc_eq_zero {ρ : MatRep K.toSubgroup Unit κ} (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
    (hρ : ρ.IsRep R S) (J : Finset σ) (hJ : ∀ i ∈ J, v i ∉ pPlaces p ∧ localInv (ρ.tate R).lin (v i) = ⊤)
    (many : 2 * K.toSubgroup.index < J.card) (g₀ : K.toSubgroup) :
    ∃ h ∈ ρ.cocycles R S, h ≠ 0 ∧ h g₀ = 0 ∧ ∀ i, v i ∈ pPlaces p → loc (v i) h = 0 := by
  classical
  have fd (i) : FiniteDimensional κ (ρ.localOneCocycles R (v i)) := (hρ.isTate (v i)).finrank_contCocycles.1
  let Φ : ρ.cocycles R S →ₗ[κ] κ × ∀ i : {i // v i ∈ pPlaces p}, ρ.localOneCocycles R (v i) :=
    ⟨⟨fun h => (h.1 g₀ (), fun i => locAll S R v ρ h i), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  by_contra no
  have d1 := Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun h e => Subtype.ext (by_contra fun n =>
    no ⟨h, h.2, n, funext fun _ => congr(($e).1), fun i m => congr((($e).2 ⟨i, m⟩).1)⟩))
  have d2 := (Nat.le_add_left _ _).trans_eq (finrank_condition hK hS hv hρ ⊤ fun _ _ => trivial).symm
  rw [Submodule.comap_top, finrank_top, finrank_top, finrank_pi_fintype, Fintype.card_unit] at d2
  rw [finrank_prod, finrank_self, finrank_pi_fintype, ← Finset.sum_subtype {i | v i ∈ pPlaces p} (by simp)
    fun i => finrank κ (ρ.localOneCocycles R (v i)), Finset.sum_filter] at d1
  have d3 : ∑ i, ((if v i ∈ pPlaces p then finrank κ (ρ.localOneCocycles R (v i)) else 0) + 1 + if i ∈ J then 1 else 0) ≤
      ∑ i, (finrank κ (ρ.localOneCocycles R (v i)) + Dual.pDeg K (v i)) := Finset.sum_le_sum fun i _ => by
    have e : finrank κ (ρ.localOneCocycles R (v i)) = _ := (hρ.isTate (v i)).finrank_contCocycles.2
    rw [invariants_loc, Fintype.card_unit] at e
    split_ifs with a b b
    · exact ((hJ i b).1 a).elim
    · have : Dual.pDeg K (v i) ≠ 0 := by
        rw [Dual.pDeg, if_pos a]; exact Subgroup.FiniteIndex.index_ne_zero (H := K.toSubgroup.subgroupOf _)
      omega
    · rw [(hJ i b).2, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_unit] at e; omega
    · omega
  have d4 : (∑ i, if i ∈ J then 1 else 0) = J.card := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Selmer.sum_pDeg_level hS hv, d4,
    ← Fintype.card_eq_sum_ones] at d3
  have : K.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  omega

theorem tame_line (pm : (p : R) ∈ nonunits R) (hw : w ∉ pPlaces p) {E t : Loc K.toSubgroup w → κ} (cE : IsCont R E) (ct : IsCont R t)
    (aE : ∀ g h, E (g * h) = E g + E h) (ad : ∀ g h, t (g * h) = t g + t h) {τ x : Loc K.toSubgroup w} (hτ : τ.1 ∈ w.I) (hx : x.1 ∈ w.I)
    (ne : t τ ≠ 0) (e : t x = 0) : E x = 0 := by
  by_contra n
  let ρ : MatRep K.toSubgroup Unit κ := 1
  have hρ : ρ.IsRep R ∅ := .one pm
  obtain ⟨fd, d⟩ := (hρ.isTate w).finrank_contCocycles
  obtain ⟨u, u0, u1⟩ := w.exists_unramChar K
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  obtain ⟨ψ⟩ := padicHom_nonempty (p := p) (A := R) pm
  let mk (f : Loc K.toSubgroup w → κ) (c : IsCont R f) (a : ∀ g h, f (g * h) = f g + f h) : contCocycles R (ρ.loc w).lin ∅ :=
    ⟨fun g _ => f g, fun g h => by ext; simp [a, ρ], .pi fun _ => c, by simp⟩
  have : LinearIndependent κ ![mk E cE aE, mk t ct ad, mk (fun g => algebraMap R κ (ψ (u g).toAdd))
      ((IsCont.padic pm ψ (continuous_toAdd.comp u.continuous)).algebraMap κ) (by simp only [map_mul]; simp)] := by
    refine Fintype.linearIndependent_iff.2 fun c h => ?_
    rw [Fin.sum_univ_three] at h
    have k (g) : c 0 * E g + c 1 * t g + c 2 * algebraMap R κ (ψ (u g).toAdd) = 0 := congr(($h).1 g ())
    have c0 : c 0 = 0 := by simpa [e, u0 x hx, n] using k x
    have c1 : c 1 = 0 := by simpa [c0, u0 τ hτ, ne] using k τ
    have c2 : c 2 = 0 := by simpa [c0, c1, u1 ⟨φ, hφ.mem_D, hφ.mem⟩ hφ] using k ⟨φ, hφ.mem_D, hφ.mem⟩
    intro i; fin_cases i <;> assumption
  have l := this.fintype_card_le_finrank
  have m := Submodule.finrank_le ((ρ.tate R).loc w).lin.invariants
  rw [finrank_fintype_fun_eq_card, Fintype.card_unit] at m
  rw [d, Dual.pDeg, if_neg hw, Fintype.card_unit, Fintype.card_fin] at l
  omega

variable [IsDomain R] (𝔮 : Ideal R) [pr : 𝔮.IsPrime] [ValuationRing (Localization.AtPrime 𝔮)]

omit [IsCNL R] in
theorem total (a b : FractionRing R) : (∃ s ∉ 𝔮, ∃ r : R, s • a = r • b) ∨ ∃ s ∉ 𝔮, ∃ r : R, s • b = r • a := by
  by_cases ha : a = 0; · exact .inl ⟨1, pr.one_notMem, 0, by simp [ha]⟩
  by_cases hb : b = 0; · exact .inr ⟨1, pr.one_notMem, 0, by simp [hb]⟩
  have k {a b : FractionRing R} (hb : b ≠ 0) : IsLocalization.IsInteger (Localization.AtPrime 𝔮) (a / b) → ∃ s ∉ 𝔮, ∃ r : R, s • a = r • b := by
    rintro ⟨x, h⟩
    obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj 𝔮.primeCompl x
    replace e := congrArg (algebraMap _ (FractionRing R)) e
    simp only [map_mul, h, ← IsScalarTower.algebraMap_apply] at e
    exact ⟨s, s.2, r, by rw [Algebra.smul_def, Algebra.smul_def, ← e]; field_simp⟩
  exact (ValuationRing.isInteger_or_isInteger (Localization.AtPrime 𝔮) (a / b)).imp (k hb) fun h => k ha (inv_div a b ▸ h)

omit [IsCNL R] in
theorem exists_gen {N : Submodule R (FractionRing R)} (h : N.FG) : ∃ a ∈ N, ∃ s ∉ 𝔮, ∀ x ∈ N, ∃ r : R, s • x = r • a := by
  induction N, h using Submodule.fg_induction with
  | singleton a =>
    exact ⟨a, Submodule.mem_span_singleton_self a, 1, pr.one_notMem, fun x m => (Submodule.mem_span_singleton.1 m).imp fun r e => by simp [e]⟩
  | sup M N f₁ f₂ h k =>
    obtain ⟨a, ma, s, hs, h⟩ := h
    obtain ⟨b, mb, t, ht, k⟩ := k
    clear f₁ f₂
    wlog l : ∃ s ∉ 𝔮, ∃ r : R, s • a = r • b generalizing M N a b s t
    · rw [sup_comm]; exact this N M b mb t ht k a ma s hs h ((total 𝔮 a b).resolve_left l)
    obtain ⟨u, hu, r, e⟩ := l
    refine ⟨b, Submodule.mem_sup_right mb, s * t * u, pr.mul_notMem (pr.mul_notMem hs ht) hu, fun x m => ?_⟩
    obtain ⟨x, mx, y, my, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨c, hc⟩ := h x mx
    obtain ⟨d, hd⟩ := k y my
    exact ⟨t * c * r + s * u * d, by linear_combination (norm := module) (t * u) • hc + (s * u) • hd + (t * c) • e⟩

omit [IsCNL R] in
theorem exists_scale {T : Type} {h : T → FractionRing R} (fg : (Submodule.span R (.range h)).FG) (ne : h ≠ 0) :
    ∃ (c : FractionRing R) (E : T → R), (∀ t, algebraMap R _ (E t) = c * h t) ∧ ∃ t, E t ∉ 𝔮 := by
  obtain ⟨a, m, s, hs, k⟩ := exists_gen 𝔮 fg
  choose E e using fun t => k _ (Submodule.subset_span ⟨t, rfl⟩)
  have s0 : s ≠ 0 := fun e => hs (e ▸ 𝔮.zero_mem)
  have a0 : a ≠ 0 := fun z => ne (funext fun t => by simpa [z, s0] using e t)
  refine ⟨algebraMap R _ s / a, E, fun t => ?_, not_forall.1 fun all => hs ?_⟩
  · have := e t
    simp only [Algebra.smul_def] at this
    rw [div_mul_eq_mul_div, this, mul_div_cancel_right₀ _ a0]
  · have : Submodule.span R (.range h) ≤ (Submodule.map (LinearMap.toSpanSingleton R _ a) 𝔮).comap (LinearMap.lsmul R _ s) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun t => ⟨E t, all t, (e t).symm⟩)
    obtain ⟨r, hr, e⟩ := this m
    exact smul_left_injective R a0 e ▸ hr

variable (S) in
structure IsPrim (χ : K.toSubgroup →* Rˣ) (g₀ : K.toSubgroup) (E : K.toSubgroup → R) : Prop where
  mul : ∀ g h, E (g * h) = E g + χ g * E h
  cont : IsCont R E
  unr : ∀ g ∈ inertiaOff K.toSubgroup S, E g = 0
  zero : E g₀ = 0
  ne : ∃ g, E g ∉ 𝔮

variable {χ : K.toSubgroup →* Rˣ}

omit [Fact p.Prime] [IsCNL R] [IsDomain R] pr [ValuationRing (Localization.AtPrime 𝔮)] in
variable {𝔮} in
theorem IsPrim.conj {g₀ E} (h : IsPrim S 𝔮 χ g₀ E) (g x) : E x = χ g * E (g⁻¹ * x * g) - (χ x - 1) * E g := by
  have := h.mul g (g⁻¹ * x * g)
  rw [show g * (g⁻¹ * x * g) = x * g by group, h.mul x] at this
  linear_combination this

variable (p0 : (p : R) = 0) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hc : IsCont R fun g => (χ g : R))
  (hu : ∀ g ∈ inertiaOff K.toSubgroup S, χ g = 1) {I : Finset (Place p)} (many : 2 * K.toSubgroup.index < I.card) (inj : (I : Set (Place p)).InjOn (·.prime K))
  (hI : ∀ w ∈ I, w ∈ S ∧ w ∉ pPlaces p ∧ ∀ g : K.toSubgroup, g.1 ∈ w.D → χ g = 1 ∧ (p : ℤ_[p]) ∣ eps p g - 1) (g₀ : K.toSubgroup)
include p0 hK hS hc hu many inj hI

theorem exists_prim₀ (hv : IsReps K S v) : ∃ E, IsPrim S 𝔮 χ g₀ E ∧ ∀ i, v i ∈ pPlaces p → ∀ g : K.toSubgroup, g.1 ∈ (v i).D → E g = 0 := by
  classical
  have hρ := (MatRep.IsRep.ofChar (A := R) (by simp [p0]) hc hu).base (FractionRing R)
  choose j g mg eg using fun w : I => hv.surj w (hI w w.2).1
  have ij : j.Injective := fun a b e => Subtype.ext (inj a.2 b.2 ((Place.prime_eq_of_mem ⟨_, mg a, eg a⟩).trans
    (e ▸ (Place.prime_eq_of_mem ⟨_, mg b, eg b⟩).symm)))
  obtain ⟨h, m, ne, h0, hw⟩ := exists_cocycle_ne_zero_loc_eq_zero hK hS hv hρ (Finset.univ.image j) (Finset.forall_mem_image.2 fun w _ => by
    obtain ⟨-, a, b⟩ := hI w w.2
    rw [← eg w] at a b
    refine ⟨by simpa using a, eq_top_iff.2 fun x _ d e => ?_⟩
    obtain ⟨b, c⟩ := b (⟨_, mg w⟩ * d * ⟨_, mg w⟩⁻¹) (Place.conj_mem_D_smul.2 e)
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at b
    have : epsChar K.toSubgroup R (FractionRing R) d = 1 := epsChar_eq_one_of_char (by rw [← map_natCast (algebraMap R _), p0, map_zero]) (by
      rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at c)
    ext; simp [MatRep.tate_apply, this, Matrix.mulVec, dotProduct, b]) (by rwa [Finset.card_image_of_injective _ ij, Finset.card_univ, Fintype.card_coe]) g₀
  obtain ⟨c, E, e, n⟩ := exists_scale 𝔮 (m.cont.apply ()).fg_span fun e => ne (funext fun g => funext fun _ => congrFun e g)
  have i := IsFractionRing.injective R (FractionRing R)
  have z {g} (k : h g = 0) : E g = 0 := i (by rw [e, k]; simp)
  refine ⟨E, ⟨fun x y => i ?_, .of_injective (Algebra.linearMap R (FractionRing R)) i (((IsCont.const c).mul (m.cont.apply ())).congr fun t => (e t).symm),
    fun g k => z (m.unr g k), z h0, n⟩, fun i k g d => z (congrFun (hw i k) ⟨g, d, g.2⟩)⟩
  simp [e, m.mul, Matrix.mulVec, dotProduct]; ring

theorem exists_prim : ∃ E, IsPrim S 𝔮 χ g₀ E ∧ ∀ w ∈ S, (w ∈ pPlaces p ∨ w.IsDeep K ∧ ∃ g : K.toSubgroup, g.1 ∈ w.D ∧ (χ g : R) - 1 ∉ 𝔮) →
    ∃ z, ∀ g : K.toSubgroup, g.1 ∈ w.D → E g = (χ g - 1) * z := by
  obtain ⟨n, v, hv⟩ := hS.toIsPrimeSet.exists_reps
  obtain ⟨E, h, hw⟩ := exists_prim₀ 𝔮 p0 hK hS hc hu many inj hI g₀ hv
  let C (w : Place p) := w ∈ pPlaces p ∨ w.IsDeep K ∧ ∃ g : K.toSubgroup, g.1 ∈ w.D ∧ (χ g : R) - 1 ∉ 𝔮
  have this (i) : ∃ r ∉ 𝔮, C (v i) → ∃ z, ∀ g : K.toSubgroup, g.1 ∈ (v i).D → r * E g = (χ g - 1) * z := by
    rcases em (C (v i)) with (k | ⟨d, φ, m, k⟩) | k
    · exact ⟨1, pr.one_notMem, fun _ => ⟨0, fun g m => by simp [hw i k g m]⟩⟩
    · refine ⟨_, k, fun _ => ⟨E φ, fun g n => ?_⟩⟩
      have : E (g * φ) = E (φ * g) := congrArg E (Subtype.ext (d.commute ⟨n, g.2⟩ ⟨m, φ.2⟩).eq)
      rw [h.mul, h.mul] at this
      linear_combination -this
    · exact ⟨1, pr.one_notMem, fun c => (k c).elim⟩
  choose r hr k using this
  refine ⟨fun g => (∏ i, r i) * E g, ⟨fun x y => by rw [h.mul]; ring, (IsCont.const _).mul h.cont, fun g m => by rw [h.unr g m, mul_zero],
    by rw [h.zero, mul_zero], h.ne.imp fun g => pr.mul_notMem (𝔮.primeCompl.prod_mem fun i _ => hr i)⟩, fun w m c => ?_⟩
  obtain ⟨i, g, mg, rfl⟩ := hv.surj w m
  lift g to K.toSubgroup using mg
  have cj (x) : χ (g⁻¹ * x * g) = χ x := by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  obtain ⟨z, e⟩ := k i (c.imp (by simp) fun ⟨d, x, m, n⟩ =>
    ⟨by simpa using d.smul (inv_mem g.2), g⁻¹ * x * g, Place.mem_D_smul.1 m, by rwa [cj]⟩)
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  refine ⟨t * (χ g * z - r i * E g), fun x m => ?_⟩
  have := e (g⁻¹ * x * g) (Place.mem_D_smul.1 m)
  rw [cj] at this
  beta_reduce
  rw [ht, h.conj g x]
  linear_combination t * χ g * this

end ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
