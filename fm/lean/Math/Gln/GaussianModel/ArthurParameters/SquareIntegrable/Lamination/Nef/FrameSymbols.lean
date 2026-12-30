import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Nef.Operators
import Gln.GaussianModel.Ramanujan.Laminations.ColouredModule.RationalSymbols

noncomputable section

namespace ArthurParameters.Nef

open RamanujanBound Start

open CategoryTheory TensorProduct Variety Covering

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω}
  [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p}

abbrev zeroForm (c : X.Form) : X.Form := ⟨c.deg, 0, zero_mem _⟩

structure Framed (E : C.Operands 𝒞) (c c' : X.Form) (d : X.G) (ι : k →+* k) (w : ℝ) (D : LenCat k) (F : Fld p)
    extends Standard E.blank (zeroForm c) c' d ι w D F where
  σ : E.N →ₗ[X.A] C.Germs (X.A ⊗[k] R)
  σ_q (v) : σ (E.letters.q v) = C.toGerms (op.liftBaseChange X.A v)
  σ_e (B : 𝒞) : C.bind σ (E.e B) = c.val • (coord * C.toGerms (1 ⊗ₜ col B) * frame)

private theorem map_blank {V : Type} [AddCommGroup V] [Module X.A V] (E : C.Operands 𝒞) (c : X.Form) (l : _ →ₗ[X.A] V) (φ : C.Germs V) (B) :
    C.mapGerms l (E.blank.e B) = (zeroForm c).val • φ := (map_zero _).trans (zero_smul X.A φ).symm

theorem exists_symbols {R : Type} [Ring R] [Algebra k R] {c : X.Form} {ι : k →+* k} {D : LenCat k} {E : C.Operands 𝒞} (O : E.Symbols c ι D F) (j : O.R →ₗ[k] R) :
    ∃ σ : E.N →ₗ[X.A] C.Germs (X.A ⊗[k] R), (∀ u, σ (E.letters.q (1 ⊗ₜ u)) ∈ C.formal (X.const R) (-E.letters.deg + c.deg)) ∧
    (∀ B, C.bind σ (E.e B) = C.toGerms (c.val ⊗ₜ j (O.col B))) ∧
    (∀ γ m {g g'}, (∀ r, j (O.move γ r) = g * j r * g') → C.shift γ (σ m) = C.toGerms (1 ⊗ₜ g) * σ m * C.toGerms (1 ⊗ₜ g')) ∧
    ∀ m {t}, (∀ r, t * j r = j r * t) → C.toGerms (1 ⊗ₜ t) * σ m = σ m * C.toGerms (1 ⊗ₜ t) := by
  refine ⟨C.mapGerms (j.baseChange X.A) ∘ₗ O.σ, ?_⟩
  simp only [LinearMap.comp_apply]
  refine ⟨fun u => mapGerms_const_mem j (O.σ_mem (E.letters.q.map_mem (tmul_mem_constDeg (by simpa using X.one_mem) u))),
    fun B => by rw [← mapGerms_bind, O.σ_e]; rfl, fun γ u g g' h => ?_, fun u t h => ?_⟩
  · rw [shift_mapGerms, O.σ_shift, mapGerms_mapGerms, ← LinearMap.baseChange_comp]; exact mapGerms_conj h _
  · rw [toGerms_mul_right, toGerms_mul_left, mapGerms_mapGerms, mapGerms_mapGerms]
    congr 2; ext; simp [h]

private theorem exists_letters {S R : Type} [Ring S] [Algebra X.A S] [Algebra k S] [IsScalarTower k X.A S] [Ring R] [Algebra k R] (E : C.Operands 𝒞)
    (i : X.A ⊗[k] R →ₗ[X.A] S) (σ : E.N →ₗ[X.A] S) (a b : S) (x : X.A) {g : X.G} (h : ∀ u, ∃ m ∈ X.constDeg R g, x • (a * σ (E.letters.q (1 ⊗ₜ u)) * b) = i m) :
    ∃ op : E.letters.U →ₗ[k] X.A ⊗[k] R, (∀ u, op u ∈ X.constDeg R g ∧ i (op u) = x • (a * σ (E.letters.q (1 ⊗ₜ u)) * b)) ∧
      ∀ v, i (op.liftBaseChange X.A v) = x • a * σ (E.letters.q v) * b := exists_op i (σ ∘ₗ E.letters.q.hom) a b x h

private theorem exists_conj {S : Type} [Ring S] [Algebra X.A S] {N : X.Mod} (σ : N →ₗ[X.A] C.Germs S) (a b : C.Germs S) :
    ∃ τ : N →ₗ[X.A] C.Germs S, ∀ m, τ m = a * σ m * b :=
  ⟨(C.mulGerms (.mul X.A S)).flip b ∘ₗ C.mulGerms (.mul X.A S) a ∘ₗ σ, fun _ => by rw [mul_eq_mulGerms, mul_eq_mulGerms]; rfl⟩

theorem exists_framed [X.Projective] (w : X.WeakLefschetz₃ C.I) (Λ : C.Laminates 𝒞 F) : ∃ (s : X.Form) (x : X.Point), s.val ∉ x.ideal ∧
    ∀ ι, ∀ w ≥ 0, ∀ D : LenCat k, D.Over F → Nonempty (Framed Λ.toOperands (s * Λ.c) Λ.c' Λ.frameDeg ι w D F) := by
  obtain ⟨x, z⟩ := w.nonempty
  obtain ⟨s, hs, lef⟩ := exists_rational w (Λ.c'.deg + (-Λ.letters.deg + Λ.c.deg)) z
  refine ⟨s, x, hs, fun ι w l D o => ?_⟩
  obtain ⟨D₀, o, ⟨S⟩⟩ := o.exists_scale l
  obtain ⟨L, d⟩ := Λ.label ι D₀ o
  obtain ⟨O⟩ := Λ.symbols ι L.D' L.lies
  obtain ⟨T, R, _, _, ρ, j, j', alg, top, inf, sup, rk, col, same, move⟩ := exists_ring S L O.toRandomOps
  obtain ⟨a, ha, b, hb, ba, ab, shift⟩ := exists_frame L j
  obtain ⟨σ, mem, σe, σs, σc⟩ := exists_symbols O j'
  obtain ⟨op, key, all⟩ := exists_letters Λ.toOperands C.toGerms σ a b s.val fun u =>
      lef R _ (mul_mem_formal (mul_mem_formal ha (mem u) rfl) hb) fun γ => by
    rw [shift_mul, shift_mul, (shift γ).1, (shift γ).2, σs γ _ (g := j (L.g γ)) (g' := j (L.g γ⁻¹)) fun r => by simp [move, mul_assoc, ← map_mul]]
    refine conj_cancel ?_ ..
    rw [← toGerms_mul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul]; rfl
  obtain ⟨τ, e⟩ : ∃ τ : Λ.N →ₗ[X.A] C.Germs (X.A ⊗[k] R), ∀ m, τ m = s.val • a * σ m * b := exists_conj σ (s.val • a) b
  have deg (u) : op u ∈ X.constDeg R ((zeroForm (s * Λ.c) * Λ.c').deg - Λ.letters.deg) := by convert (key u).1 using 2; simp; abel
  have comm (u B) : Commute (C.toGerms (op u)) (a * C.toGerms (1 ⊗ₜ j (L.col B)) * b) := by rw [(key u).2]; exact commute_conj ba (σc _ (col B)) _
  have colour (B) : C.bind τ (Λ.e B) = (s * Λ.c).val • (a * C.toGerms (1 ⊗ₜ j (L.col B)) * b) := by rw [mul_bind e, σe, same]; exact smul_conj ..
  have letter (v) : τ (Λ.letters.q v) = C.toGerms (op.liftBaseChange X.A v) := (e _).trans (all v).symm
  rw [d] at ha hb
  exact ⟨⟨⟨O.D', O.lies, T, R, ρ, alg, fun B => j (L.col B), top, inf, sup, rk, b, a, hb, ha, ba, ab, op, deg, fun B => map_blank .., comm⟩, τ, letter, colour⟩⟩

end ArthurParameters.Nef
