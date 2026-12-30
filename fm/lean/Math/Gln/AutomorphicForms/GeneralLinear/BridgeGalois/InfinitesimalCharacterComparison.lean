import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.CapelliDeterminant

open Matrix Filter Topology RamanujanSelberg
open scoped Classical ContDiff

noncomputable section
namespace GeneralLinearForms.InfinitesimalCharacterComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.RamanujanBridge.AdelicTransport

variable {T C 𝕜 R : Type} [CommRing T] [CommRing C] [TopologicalSpace C] [RCLike 𝕜] [CommRing R] {Ψ : C ≃+* ℂ} {n : ℕ} {Φ : T ≃+* R} {ι : 𝕜 →ₙ+* R} {i h : C} {κ : C → T}

theorem sgn_eq (σ : Equiv.Perm (Fin n)) : (sgn σ : C) = (σ.sign : ℤ) := by
  simp only [sgn, AdelicTransferComparison.prod_eq, σ.sign_eq_prod_prod_Iio, Units.coe_prod, Int.cast_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Finset.filter_gt_eq_Iio, Finset.prod_filter]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases p : a < b <;> by_cases q : σ a < σ b <;> simp [p, q, ← not_lt]

theorem perms_iff {r : ℕ} {p : Fin r → Fin n → Fin n} : Perms p ↔ ∃ e : Fin r ≃ Equiv.Perm (Fin n), p = fun k a => e k a := by
  constructor
  · rintro ⟨a, b⟩
    refine ⟨.ofBijective (fun k => .ofBijective (p k) (Finite.injective_iff_bijective.1 ((b _).2 ⟨k, rfl⟩))) ⟨fun x y e => a x y (congrArg DFunLike.coe e), fun σ => ?_⟩, rfl⟩
    exact ((b σ).1 σ.injective).imp fun k e => DFunLike.coe_injective e
  · rintro ⟨e, rfl⟩
    refine ⟨fun x y q => e.injective (DFunLike.coe_injective q), fun σ => ⟨fun q => ?_, fun ⟨k, q⟩ => q ▸ (e k).injective⟩⟩
    exact ⟨e.symm (.ofBijective σ (Finite.injective_iff_bijective.1 q)), by simp⟩

theorem cap (j : GL (Fin n) 𝕜 →* GL (Fin n) R) (hi : Ψ i = Complex.I) (hh : Ψ h = (Module.finrank ℝ 𝕜 : ℂ)⁻¹) {S : (Mat n T → C) → Prop}
    {D D' : Fin n → Fin n → (Mat n T → C) → Mat n T → C} (hS : ∀ ψ, S ψ → ∀ a b (x y z : C), S fun g => x * D a b ψ g + y * D' a b ψ g + z * ψ g)
    (hD : ∀ ψ, S ψ → ∀ a b, down Ψ Φ (D a b ψ) = lie j (single a b 1) (down Ψ Φ ψ) ∧ down Ψ Φ (D' a b ψ) = lie j (single a b RCLike.I) (down Ψ Φ ψ))
    {φ : Mat n T → C} (hφ : S φ) (l : Fin n → C) :
    (∀ (r : Nat) (p : Fin r → Fin n → Fin n) (η u : C) g, Perms p → η + η = 1 → RamanujanBridge.Inv g →
      sum (List.ofFn fun k => sgn (p k) * word (fun a b f x => h * (D a b f x + -(i * D' a b f x))) (fun b => u + η * (nat n + -1) + -nat b.val) (p k) φ g) =
        (prod fun j => u + l j) * φ g) ↔ ∀ u g, capelli j u (down Ψ Φ φ) g = ((ms Ψ l).map (u + ·)).prod * down Ψ Φ φ g := by
  have w (s : Fin n → C) (σ : Fin n → Fin n) (L : List (Fin n)) :
      (fun f : Mat n T → C => S f ∧ down Ψ Φ f = L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then Ψ (s b) * f x else 0) (down Ψ Φ φ))
      (List.rec φ (fun b _ f x => h * (D (σ b) b f x + -(i * D' (σ b) b f x)) + if σ b = b then s b * f x else 0) L) := by
    induction L with
    | nil => exact ⟨hφ, rfl⟩
    | cons b L ih =>
      constructor
      · refine Eq.mp (congrArg S (funext fun x => ?_)) (hS _ ih.1 (σ b) b h (-(h * i)) (if σ b = b then s b else 0))
        rw [ite_mul, zero_mul]
        exact congrArg₂ _ (by ring) rfl
      · funext x
        rw [List.foldr_cons, ← ih.2, elementaryLieDerivative, ← (hD _ ih.1 _ _).1, ← (hD _ ih.1 _ _).2, div_eq_inv_mul, ← hh, ← hi]
        simp only [down, map_add, map_mul, map_neg, apply_ite Ψ, map_zero, sub_eq_add_neg]
  have e {r : ℕ} (e : Fin r ≃ Equiv.Perm (Fin n)) (η u : C) (q : η + η = 1) (g : GL (Fin n) R) :
      sum (List.ofFn fun k => sgn (e k) * word (fun a b f x => h * (D a b f x + -(i * D' a b f x))) (fun b => u + η * (nat n + -1) + -nat b.val) (e k) φ (M Φ.symm g.val)) =
        (prod fun j => u + l j) * φ (M Φ.symm g.val) ↔ capelli j (Ψ u) (down Ψ Φ φ) g = ((ms Ψ l).map (Ψ u + ·)).prod * down Ψ Φ φ g := by
    have q' : Ψ η + Ψ η = 1 := by rw [← map_add, q, map_one]
    rw [← Ψ.injective.eq_iff]
    refine Eq.congr ?_ ?_
    · rw [sum_ofFn, map_sum]
      refine Fintype.sum_equiv e _ _ fun k => ?_
      rw [map_mul, sgn_eq, map_intCast]
      refine congrArg _ ((congrFun (w _ _ _).2 g).trans ?_)
      have s (b : Fin n) : Ψ (u + η * (nat n + -1) + -nat b.val) = Ψ u + ((n : ℂ) - 1) / 2 - b.val := by
        simp only [map_add, map_mul, map_neg, map_one, nat_eq, map_natCast]
        linear_combination ((n : ℂ) - 1) / 2 * q'
      simp only [s]
      rfl
    · rw [map_mul, AdelicTransferComparison.prod_eq, _root_.map_prod, ms, Multiset.map_map]
      simp only [map_add]
      rfl
  constructor
  · intro H u g
    obtain ⟨u, rfl⟩ := Ψ.surjective u
    have q : Ψ.symm 2⁻¹ + Ψ.symm 2⁻¹ = 1 := by rw [← map_add, ← map_one Ψ.symm]; norm_num
    exact (e (Fintype.equivFin _).symm _ u q g).1 (H _ _ _ u _ (perms_iff.2 ⟨_, rfl⟩) q ((inv_M Φ.symm).2 ((inv_iff _).2 g.isUnit)))
  · intro H r p η u g hp q hg
    obtain ⟨p, rfl⟩ := perms_iff.1 hp
    obtain ⟨g, rfl⟩ := M_surj Φ.symm g
    obtain ⟨g, rfl⟩ := (inv_iff _).1 ((inv_M Φ.symm).1 hg)
    exact (e p η u q g).2 (H _ g)

theorem down_surj (f : GL (Fin n) R → ℂ) : ∃ ψ : Mat n T → C, down Ψ Φ ψ = f :=
  ⟨Function.extend (fun g : GL (Fin n) R => M Φ.symm g.val) (fun g => Ψ.symm (f g)) 0, funext fun g =>
    (congrArg Ψ (Function.Injective.extend_apply (f := fun g : GL (Fin n) R => M Φ.symm g.val) (fun _ _ e => Units.ext ((M_inj Φ.symm).1 e)) _ _ g)).trans (Ψ.apply_symm_apply _)⟩

theorem infAt_iff (k : Iso Ψ) (hi : Ψ i = Complex.I) (hh : Ψ h = (Module.finrank ℝ 𝕜 : ℂ)⁻¹) (hκ : ∀ a b : ℝ, Φ (κ (Ψ.symm (a + b * Complex.I))) = ι (a + b * RCLike.I))
    (φ : Mat n T → C) (l : Fin n → C) : InfAt i h κ φ l ↔ RamanujanSelberg.InfAt (emb ι) (down Ψ Φ φ) (ms Ψ l) := by
  constructor
  · rintro ⟨S, D, D', p, q, r⟩
    have d (ψ : Mat n T → C) (s : S ψ) (g : GL (Fin n) R) := (der_down k hi hκ ψ g _ _).1 ((q ψ s).1 _ ((inv_M Φ.symm).2 ((inv_iff _).2 g.isUnit)))
    have hD (ψ : Mat n T → C) (s : S ψ) (a b : Fin n) :
        down Ψ Φ (D a b ψ) = lie (emb ι) (single a b 1) (down Ψ Φ ψ) ∧ down Ψ Φ (D' a b ψ) = lie (emb ι) (single a b RCLike.I) (down Ψ Φ ψ) :=
      ⟨funext fun g => let ⟨_, u, v⟩ := d ψ s g; (v a b).1.trans (lie_eq _ u _).symm, funext fun g => let ⟨_, u, v⟩ := d ψ s g; (v a b).2.trans (lie_eq _ u _).symm⟩
    refine ⟨by simp [ms], smooth_of _ (fun f => ∃ ψ, S ψ ∧ down Ψ Φ ψ = f) ?_ ⟨φ, p, rfl⟩, (cap _ hi hh (fun ψ s => (q ψ s).2) hD p l).1 r⟩
    rintro _ ⟨ψ, s, rfl⟩
    refine ⟨fun g => (d ψ s g).imp fun _ u => u.1, fun a b => ⟨⟨_, ?_, (hD ψ s a b).1⟩, _, ?_, (hD ψ s a b).2⟩⟩
    · exact Eq.mp (congrArg S (funext fun x => by ring)) ((q ψ s).2 a b 1 0 0)
    · exact Eq.mp (congrArg S (funext fun x => by ring)) ((q ψ s).2 a b 0 1 0)
  · rintro ⟨-, p, r⟩
    choose up hup using down_surj (Ψ := Ψ) (Φ := Φ) (n := n)
    have hS (ψ : Mat n T → C) (s : SmoothAt (emb ι) (down Ψ Φ ψ)) (a b : Fin n) (x y z : C) : SmoothAt (emb ι) (down Ψ Φ fun g =>
        x * up (lie (emb ι) (single a b 1) (down Ψ Φ ψ)) g + y * up (lie (emb ι) (single a b RCLike.I) (down Ψ Φ ψ)) g + z * ψ g) := by
      have := smooth_comb _ (smooth_lie _ s (single a b 1)) (smooth_lie _ s (single a b RCLike.I)) s (Ψ x) (Ψ y) (Ψ z)
      rw [← hup (lie (emb ι) (single a b 1) _), ← hup (lie (emb ι) (single a b RCLike.I) _)] at this
      exact Eq.mp (congrArg _ (funext fun g => by simp only [down, map_add, map_mul])) this
    refine ⟨fun ψ => SmoothAt (emb ι) (down Ψ Φ ψ), fun a b ψ => up (lie (emb ι) (single a b 1) (down Ψ Φ ψ)),
      fun a b ψ => up (lie (emb ι) (single a b RCLike.I) (down Ψ Φ ψ)), p, fun ψ s => ⟨fun g hg => ?_, hS ψ s⟩, (cap _ hi hh hS (fun ψ _ a b => ⟨hup _, hup _⟩) p l).2 r⟩
    obtain ⟨g, rfl⟩ := M_surj Φ.symm g
    obtain ⟨g, rfl⟩ := (inv_iff _).1 ((inv_M Φ.symm).1 hg)
    have u := SmoothAt.has _ s g 1
    exact (der_down k hi hκ ψ g _ _).2 ⟨_, u, fun a b => ⟨(congrFun (hup _) g).trans (lie_eq _ u _), (congrFun (hup _) g).trans (lie_eq _ u _)⟩⟩

end GeneralLinearForms.InfinitesimalCharacterComparison
