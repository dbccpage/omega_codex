import Gln.AutomorphicForms.GeneralLinear.NumberFields.EllipticCurves.Modularity.Steps
open NumberField Filter Matrix
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Reciprocity.Curve
open ArithmeticRepresentations₂ GaussianFoundations.SlidingFunctions.Systems
open FiniteCoverTheory.FrobeniusIntegralMatrices.Reps (irreducible_map)
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
namespace Schur

theorem isIrr_iff {G : Type} [Group G] {H : Subgroup G} {f : G → ℂ} (hf : IsChar H f) : IsIrr H f ↔ mult H (f * dual f) (unit H) = 1 := by
  refine ⟨fun h => by rw [Products.mult_mul_dual hf h, h.mult_eq]; simp, fun h => ?_⟩
  have e := hf.pieces_bind (H' := H) (fun x => f * dual x) (fun x y => mul_add f (dual x) (dual y)) fun x hx => hf.mul hx.dual
  replace h : ((pieces H f).map (mult H f)).sum = 1 := by
    rw [← h, mult, e, Multiset.count_bind]
    exact congrArg _ (Multiset.map_congr rfl fun u hu => (Products.mult_mul_dual hf (isIrr_of_mem hu)).symm)
  have le := Multiset.card_nsmul_le_sum (s := (pieces H f).map (mult H f)) (a := 1) (Multiset.forall_mem_map_iff.2 fun u hu => mult_pos.2 hu)
  have ne : (pieces H f).card ≠ 0 := fun z => by rw [Multiset.card_eq_zero.1 z] at h; simp at h
  rw [h, Multiset.card_map, smul_eq_mul, mul_one] at le
  obtain ⟨u, hu⟩ := Multiset.card_eq_one.1 (show (pieces H f).card = 1 by omega)
  have := hf.sum_pieces
  rw [hu, Multiset.sum_singleton] at this
  exact this ▸ isIrr_of_mem (f := f) (hu ▸ Multiset.mem_singleton_self u)

variable (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ}
theorem isChar (r : LAdicRep K ℓ d) : IsChar C.H (C.ch j r) := isChar_char _

theorem ext {f f' : GaussianFoundations.Motives.GalQ → ℂ} (hf : IsChar C.H f) (hf' : IsChar C.H f') (h : ∀ σ, f (C.g σ) = f' (C.g σ)) : f = f' := by
  funext σ
  by_cases m : σ ∈ C.H
  · obtain ⟨τ, e⟩ := C.g.surjective ⟨σ, m⟩
    simpa [e] using h τ
  · rw [hf.eq_zero m, hf'.eq_zero m]

theorem irreducible_iff (h : St_chart C j) (r : LAdicRep K ℓ d) : Irreducible r ↔ IsIrr C.H (C.ch j r) := by
  constructor
  · intro hr
    have := irreducible_map j (ρ := fun σ => (r σ).val) hr
    refine ⟨d, _, ⟨this.1, fun V hV => this.2 V fun σ => ?_⟩, rfl⟩
    have := hV (C.g σ)
    rwa [Back.carry_apply] at this
  · rintro ⟨e, ρ, hρ, c⟩
    have := irreducible_map j.symm hρ
    let u : _ →* GL (Fin e) (PadicAlgCl ℓ) := (((j.symm : ℂ →+* PadicAlgCl ℓ).mapMatrix.toMonoidHom.comp ρ).comp C.g.toMulEquiv.toMonoidHom).toHomUnits
    refine (brauer_nesbitt₂ _ _ e u).2.1 d r.toMonoidHom ⟨this.1, fun V hV => this.2 V fun σ => ?_⟩ fun σ => j.injective ?_
    · obtain ⟨τ, rfl⟩ := C.g.surjective σ
      exact hV τ
    · refine Eq.trans ?_ (h.val d r σ).1
      rw [← c, char_coe]
      change j ((ρ (C.g σ)).map j.symm).trace = _
      simp [trace]
end Schur
open Schur

theorem s_schur (G : Given K ℓ) (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_schur C j := by
  intro d r
  have h := G.chart C j
  refine ⟨irreducible_iff C j h r, (irreducible_iff C j h r).trans (isIrr_iff (isChar C j r)), fun m a n ar pu po => ?_⟩
  obtain ⟨s, ss, as, e⟩ := G.closed.semisimple d r ar
  have ps : PureOf j s (2 * m) a := ⟨pu.1, (h.mat d s _).2 ⟨as.1, ((h.mat d r _).1 pu.2).2.mono fun v ⟨σ, f, x⟩ => ⟨σ, f, by rw [← x, eig, eig, e]⟩⟩⟩
  obtain ⟨n', po', -, hn⟩ := (G.zeros j d s as).2 _ a ps
  have c : C.ch j r = C.ch j s := ext C (isChar C j r) (isChar C j s) fun σ => by
    rw [(h.val d r σ).1, (h.val d s σ).1, trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff, e]
  rw [G.pole.uniq a n n' po po', hn (.inl ss), ← (G.inv C j d s m _ rfl).2 ss, ← (isChar C j s).mult_twist (cycloPow (emb j) (-m)), c]
  congr 1
  funext σ
  simp only [Pi.mul_apply, cycloPow_apply]
  rw [mul_left_comm, ← zpow_add₀ cyclo_ne_zero, neg_add_cancel, zpow_zero, mul_one]
end GeneralLinearForms.Reciprocity.Curve
