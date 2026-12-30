import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.SizeTwoMatrix
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.LiftingArrow
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Units
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Defs
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p] {P : Type} [CommRing P] [Algebra k P] {X : Dat F k} {o : P →ₐ[k] k} {D : (F.G → k) →ₗ[k] Derivation k P P}
local notation "𝛔" => cst k (Fld.σ F)

theorem cramer {x y : Fin 2 → k} (h : wedge x y ≠ 0) (z) : ∃ a b : k, z = a • x + b • y := by
  refine ⟨wedge z y / wedge x y, wedge x z / wedge x y, funext fun i => ?_⟩
  fin_cases i <;> simp <;> field_simp <;> simp only [wedge] <;> ring

theorem exists_det {ι : Type} (f : ι → Fin 3 → k) (h : ⊤ ≤ Submodule.span k (.range f)) : ∃ τ : Fin 3 → ι, (of fun i => f (τ i)).det ≠ 0 := by
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' k f
  have e := (Pi.basisFun k (Fin 3)).indexEquiv (.mk li (h.trans s.ge))
  exact ⟨a ∘ e, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (li.comp e e.injective))).ne_zero⟩

variable (H : Coll S A X) (W : Two S A X o D)
include H

theorem Coll.exists_unit : ∃ a ∈ S.U₀, ∃ x ≠ 0, Invt A X.v (fun g h => cst k (S.kummerClass a) g * X.c h) x := by
  obtain ⟨g, m, e, ne⟩ := H.nc
  obtain ⟨u, hu⟩ := exists_proj H.full H.wild (cl _ _ g)
  obtain ⟨x, x0, K⟩ := exists_invt_kummer_mul k H.hp H.full
  replace K {c} (h : LHom A X.v c) : Invt A X.v (fun g h => cst k (S.kummerClass u) g * c h) (x * c g) := by
    obtain ⟨χ, hχ⟩ := h.desc H.hp
    have := K u u.2 ⟨_, H.wild.mem S⟩ c h
    rwa [hχ _ (Mx.locRep_mem u.1 ⟨_, H.wild.mem S⟩), Mx.cl_locRep u.1 ⟨_, H.wild.mem S⟩, hu, ← hχ g m] at this
  have σ := cst_hom A k S.σ_mem
  have η := cst_hom A k (kummer_mem_homs H.full u.2)
  have I := invt_sym (v := X.v) H.hp (.of σ) (.of η)
  have z := I.unique (((K (.of σ)).add (invt_cob _ H.hp (σ.cont.mul η.cont))).mul (-1)) fun g _ h _ => by simp only [σ.mul, η.mul]; ring
  obtain ⟨c, -, -, c1, c2, -⟩ := F.exists_cyc
  rw [z, show 𝛔 g = 0 by simp [cst, ← c1, (c2 g).2 e]] at I
  obtain ⟨φ, hφ⟩ : ∃ φ : k →+ ZMod p, φ 1 = 1 :=
    let _ := ZMod.algebra k p
    let ⟨φ, h⟩ := Projective.exists_dual_eq_one (ZMod p) (one_ne_zero' k)
    ⟨φ, h⟩
  obtain ⟨a, ha, e⟩ := exists_extend H.full H.wild H.hp (.of η) ((invt_sigma H.hp H.full H.f1 H.deep (H.wild.mem S) (.of η)).1 (by simpa using I) H.wild) φ
  have J := invt_sym H.hp (.of (cst_hom A k (kummer_mem_homs H.full ha.1))) H.lhom
  refine ⟨a, ha, _, (J.unique (K H.lhom) fun g m _ _ => ?_).trans_ne (mul_ne_zero x0 ne), J⟩
  have := fn_cst (η := S.kummerClass u) φ 1 g
  rw [hφ, one_mul, one_mul, ← e g m] at this
  simp only [cst, this]

theorem Two.omega : ∃ a : k, W.col 1 𝛔 = a • W.col 0 𝛔 :=
  exists_smul (W.y_ne H (cst_mem S.σ_mem) (.inl rfl) fun _ _ => rfl) <| by_contra fun h => by
    obtain ⟨a, ha, x, ne, I⟩ := H.exists_unit
    obtain ⟨s, t, e⟩ := cramer h (W.col 0 (cst k (S.kummerClass a)))
    exact ne (I.2.symm.trans (W.orth H (cst_mem (kummer_mem_homs H.full ha.1)) s t e).2)

theorem Two.y_two : ∃ a ∈ S.U₀, wedge (W.col 0 𝛔) (W.col 0 (cst k (S.kummerClass a))) ≠ 0 ∧
    ∃ x, ∀ u ∈ S.U, X.c (locRep S u ⟨_, H.wild.mem S⟩) = x * wedge (W.col 0 𝛔) (W.col 0 (cst k (S.kummerClass u))) := by
  obtain ⟨a, ha, x, ne, I⟩ := H.exists_unit
  obtain ⟨y, y0, K⟩ := exists_invt_kummer_mul k H.hp H.full
  have m := cst_mem (k := k) (kummer_mem_homs H.full ha.1)
  have n : wedge (W.col 0 𝛔) (W.col 0 (cst k (S.kummerClass a))) ≠ 0 := fun h => by
    obtain ⟨t, e⟩ := exists_smul (W.y_ne H (cst_mem S.σ_mem) (.inl rfl) fun _ _ => rfl) h
    exact ne (I.2.symm.trans (W.orth H m t 0 (by simpa)).2)
  refine ⟨a, ha, n, x / y / wedge (W.col 0 𝛔) (W.col 0 (cst k (S.kummerClass a))), fun u hu => ?_⟩
  obtain ⟨s, t, e⟩ := cramer n (W.col 0 (cst k (S.kummerClass u)))
  have := (K u hu ⟨_, H.wild.mem S⟩ _ H.lhom).unique ((W.orth H (sub_mem (cst_mem (kummer_mem_homs H.full hu)) (Submodule.smul_mem _ t m)) s 0
    (by simp [e])).add (I.mul t)) fun _ _ _ _ => by simp; ring
  rw [(eq_inv_mul_iff_mul_eq₀ y0).2 this, e]; field_simp; simp [wedge]; ring

theorem Two.isJet (mv : Moves S A X) {w : P} (w0 : o w ≠ 0) {s : k} (s0 : s ≠ 0) {M : P → (F.G → ZMod p) → k} (M1 : ∀ μ, M μ 1 = o μ)
    (MD : ∀ η ∈ S.homs (ZMod p), ∀ f, Fn S f → ∀ μ, M μ (η * f) = s * M (D (cst k η) μ) f) : IsJet ⟨X.v, H.wild.mem S⟩ (M (W.C.det * w)) := by
  obtain ⟨c, ω⟩ := W.omega H
  obtain ⟨a, ha, n, x, hx⟩ := W.y_two H
  have M2 {η} (h : η ∈ S.homs (ZMod p)) (μ) : M μ η = s * o (D (cst k η) μ) := by rw [← M1, ← MD η h 1 .one, mul_one]
  obtain ⟨r, hr⟩ : ∃ r : (F.G → k) → Fin 2 → k, ∀ ξ, W.col 1 ξ = c • W.col 0 ξ + r ξ := ⟨_, fun _ => (add_sub_cancel _ _).symm⟩
  have rσ : r 𝛔 = 0 := by simpa [ω] using hr 𝛔
  generalize hζ : W.C.det * w = ζ
  rw [det_fin_two] at hζ
  have d2 (ξ ξ') : o (D ξ' (D ξ ζ)) = o w * (wedge (W.col 0 ξ') (r ξ) + wedge (W.col 0 ξ) (r ξ')) := by
    simp [← hζ, W.zero, W.col_eq, hr, wedge, w0]; ring
  have km (a : S.U₀) := kummer_mem_homs H.full a.2.1
  have m2 (τ : {a : S.U₀ // S.proj ⟨_, H.wild.mem S⟩ a = 1}) {η} (h : η ∈ S.homs (ZMod p)) :
      M ζ (S.kummerClass τ.1 * η) = s * s * o w * wedge (W.col 0 (cst k η)) (r (cst k (S.kummerClass τ.1))) := by
    have z := (BaseChange₃.van_kummerClass_iff_of_hypU (BaseChange₃.hypU_of_full H.full) τ.1.2.1 ⟨_, H.wild.mem S⟩).2 ⟨1, by rw [τ.2, one_pow]⟩
    rw [MD _ (km _) _ (.hom h), M2 h, d2, W.y_zero H (cst_mem (km τ)) fun g m => by simp [cst, z g m]]
    simp only [wedge, Pi.zero_apply]; ring
  have top : ⊤ ≤ Submodule.span k (.range fun (τ : {a : S.U₀ // S.proj ⟨_, H.wild.mem S⟩ a = 1}) l => M ζ (S.kummerClass τ.1 * ![F.σ, S.kummerClass a, F.σ * F.σ] l)) := by
    obtain ⟨R, hR⟩ : ∃ R : (F.G → k) →ₗ[k] Fin 3 → k, ∀ ξ, R ξ = s • s • ![o (D 𝛔 (D ξ ζ)), o (D (cst k (S.kummerClass a)) (D ξ ζ)), s * o (D 𝛔 (D 𝛔 (D ξ ζ)))] :=
      ⟨IsLinearMap.mk' _ ⟨fun _ _ => by simp [mul_add], fun _ _ => by simp [mul_left_comm]⟩, IsLinearMap.mk'_apply _⟩
    obtain ⟨ξ, hξ⟩ := mv
    have inj : Function.Injective (R ∘ₗ ξ) := (injective_iff_map_eq_zero _).2 fun t z => by
      obtain ⟨m, v, K⟩ := hξ t
      have y0 := W.y_zero H m (v _ H.wild)
      simp [hR, s0, d2, w0, y0, wedge] at z
      have r0 : r (ξ t) = 0 := funext fun i => mul_left_cancel₀ n <| by
        have := congr(W.col 0 (cst k (S.kummerClass a)) i * $(z.1) - W.col 0 𝛔 i * $(z.2.1))
        fin_cases i <;> simp only [wedge, Pi.zero_apply, Fin.zero_eta, Fin.mk_one] at this ⊢ <;> linear_combination this
      have two : (2 : k) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two F.odd
      obtain ⟨b, e⟩ := exists_smul (y := fun i => o (D 𝛔 (D (ξ t) (W.C i 1))) - c * o (D 𝛔 (D (ξ t) (W.C i 0))))
        (W.y_ne H (cst_mem S.σ_mem) (.inl rfl) fun _ _ => rfl) <| (mul_eq_zero_iff_left (mul_ne_zero two w0)).1 <| .trans (by
          simp [← hζ, W.zero, W.col_eq, hr, wedge, rσ, y0, r0]; ring) z.2.2
      exact K fun _ _ => W.all_lift H ω m (by simp [hr, y0, r0]) (congrFun e)
    intro y _
    obtain ⟨t, rfl⟩ := LinearMap.surjective_of_injective inj y
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span R (mem_span_kummerClass_of_wild_eq_zero H.full H.wild H.deep (hξ t).1 (hξ t).2.1))
    rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    have σ := Fn.hom S.σ_mem
    have := kummer_mem_homs H.full ha.1
    refine ⟨τ, funext fun l => ?_⟩
    fin_cases l <;> simp [hR, MD _ (km τ) _ σ, MD _ (km τ) _ (.hom this), MD _ (km τ) _ (σ.mul σ), MD _ S.σ_mem _ σ, M2 this, M2 S.σ_mem]
  have N (q) (h : q ≠ 0) : ∃ τ : {a : S.U₀ // S.proj ⟨_, H.wild.mem S⟩ a = 1}, wedge q (r (cst k (S.kummerClass τ.1))) ≠ 0 := by
    by_contra! z
    obtain ⟨i, j, rfl⟩ := cramer n q
    have : ⊤ ≤ LinearMap.ker (i • .proj 0 + j • .proj 1 : (Fin 3 → k) →ₗ[k] k) := top.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun τ => by
      have := z τ
      simp [m2 τ S.σ_mem, m2 τ (kummer_mem_homs H.full ha.1), wedge] at this ⊢
      linear_combination s * s * o w * this
    simp [show i = 0 by simpa using @this ![1, 0, 0] trivial, show j = 0 by simpa using @this ![0, 1, 0] trivial] at h
  obtain ⟨τ, hτ⟩ := exists_det _ top
  refine ⟨by simp [M1, ← hζ, W.zero], fun η h => by simp [M2 h, ← hζ, W.zero], by simp [MD _ S.σ_mem _ (.hom S.σ_mem), M2 S.σ_mem, d2, rσ, wedge],
    ⟨⟨a, ha⟩, fun i => τ i, fun i => (τ i).2, hτ⟩, fun h η u g hu dual => ?_⟩
  obtain ⟨τ, hτ⟩ := N _ <| W.y_ne H (ξ := ∑ i, X.c (g i) • cst k (S.kummerClass (η i))) (sum_mem fun i _ => Submodule.smul_mem _ _ (cst_mem (km _))) (.inr rfl)
    fun y m => fn_ext p fun φ => by
      obtain ⟨b, hb, e⟩ := exists_extend H.full H.wild H.hp H.lhom H.tors φ
      simp [fn_cst, ← e y m, dual b hb y m, e _ (g _).2]
  obtain ⟨τ', hτ'⟩ := N (r (cst k (S.kummerClass τ.1))) fun z => hτ (by simp [z, wedge])
  refine ⟨![τ, τ, τ'], fun i => by fin_cases i; exacts [τ.2, τ.2, τ'.2], fun z =>
    mul_ne_zero (pow_ne_zero 3 (mul_ne_zero (mul_ne_zero s0 s0) w0)) (mul_ne_zero hτ' hτ) (.trans ?_ (mul_eq_zero_of_right x z))⟩
  have e (i) : X.c (g i) = X.c (locRep S (u i) ⟨_, H.wild.mem S⟩) := by
    obtain ⟨χ, hχ⟩ := H.lhom.desc H.hp
    have := congrArg (S.proj ⟨_, H.wild.mem S⟩) (hu i)
    rw [S.proj_part, if_pos (Set.mem_singleton _), S.loc_place, S.proj_incl, ← Mx.cl_locRep] at this
    rw [hχ _ (g i).2, hχ _ (Mx.locRep_mem (u i).1 ⟨_, H.wild.mem S⟩), this]
  have ws (f : Fin h → Fin 2 → k) (q) : wedge (∑ i, f i) q = ∑ i, wedge (f i) q := by simp [wedge, Finset.sum_mul]
  simp only [map_sum, ws, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [m2 _ (km _), m2 _ S.σ_mem, m2 _ (kummer_mem_homs H.full (u i).2), e, hx _ (u i).2, wedge]; ring

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
