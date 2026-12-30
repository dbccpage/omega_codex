import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue.ComplementaryConstituents
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue.UnitDeterminant
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
open IsLocalRing Polynomial
open MonoidAlgebra (single)
variable {P : Type*} [Ring P] {T U R R' : Type} [CommRing T] [CommRing U] [CommRing R] [CommRing R']

theorem closure_mem {s : Set P} (H : Subring (Subring.closure s)) (h : ∀ f : Subring.closure s, f.1 ∈ s → f ∈ H) (f) : f ∈ H := by
  obtain ⟨g, m, e⟩ := (Subring.closure_le (t := H.map (Subring.subtype _))).2 (fun f m => ⟨⟨f, Subring.subset_closure m⟩, h _ m, rfl⟩) f.2
  exact (Subtype.ext e : g = f) ▸ m

theorem exists_both {G : Subring P} {Φ Ψ : P → Prop} (a : ∃ f ∈ G, ∀ g : P, ∀ᶠ k : ℕ in .atTop, Φ (f + k • g))
    (b : ∃ f ∈ G, ∀ g : P, ∀ᶠ k : ℕ in .atTop, Ψ (f + k • g)) : ∃ f ∈ G, Φ f ∧ Ψ f := by
  obtain ⟨⟨f, i, a⟩, g, j, b⟩ := And.intro a b
  obtain ⟨k, a, b⟩ := (((Filter.tendsto_add_atTop_nat 1).eventually (a (g - f))).and (b (g - f))).exists
  rw [succ_nsmul', ← add_assoc, add_sub_cancel] at a
  exact ⟨_, add_mem j (nsmul_mem (sub_mem j i) k), a, b⟩

theorem nat_comap {F : Type} [FunLike F T U] [RingHomClass F T U] {f : F} {I : Ideal U} {p : ℕ} : (p : T) ∈ I.comap f ↔ (p : U) ∈ I := by simp

theorem slim_of_apply_mul_mul [Algebra R P] {v : P →ₗ[R] R} {e} (o : v 1 = 1) (pr : ∀ x y, v (x * e * y) = v x * v y) : IsRankOneElement v e := by
  have a := pr 1; have b := (pr · 1); have c := pr 1 1
  simp only [o, one_mul, mul_one] at a b c
  exact ⟨c ▸ isUnit_one, fun x y => by rw [pr, a, b, c, mul_one]⟩

variable [IsLocalRing R] [IsLocalRing R']

theorem exists_pow [IsArtinianRing R] {x : U →+* R} {Y} (e : (maximalIdeal R).comap x = Y) : ∃ j : ℕ, Y ^ j ≤ RingHom.ker x :=
  ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›).imp fun _ h => e ▸ (Ideal.le_comap_pow ..).trans (Ideal.comap_mono h.le)

def Disc (y : T →+* R) (v : P → R) (f : P) (Δ : ResidueField R) : Prop := Whole ((residue R).comp y) Δ ∧ ∃ χ : (ResidueField R)[X],
  χ.eval (residue R (v f)) = Δ ∧ (∀ i, Whole ((residue R).comp y) (χ.coeff i)) ∧ ∃ (Q : T[X]) (u : T) (N : ℕ), IsUnit (y u) ∧
    Q.map ((residue R).comp y) = C (residue R (y u)) * χ ∧ IsRankOneElement (ev v) (aeval (single f 1) (Q.map y ^ N))

variable {y : T →+* R} {v v' : P → R}

theorem Disc.akin {f Δ} (h : Disc y v f Δ) (c : IsCoef (ev v)) (k : Akin (ev v) (ev v')) (o : ev v' 1 = 1) : Disc y v' f Δ := by
  obtain ⟨wh, χ, rfl, co, Q, u, N, un, e, sl⟩ := h
  exact ⟨wh, χ, congrArg χ.eval (by simpa using k.res c o (single f 1)), co, Q, u, N, un, e, (k.isRankOneElement_and_form_eq c o sl).1⟩

section
variable [IsArtinianRing R] {d : T →+* U} {x : U →+* R} {f : P} {Δ : ResidueField R} {𝔭 𝔯 : Ideal U} (h : Disc (x.comp d) v f Δ) (c : IsCoef (ev v))
  (r : RegAt (RingHom.ker ((residue R).comp x)) 𝔭) (n : ¬ Van ((residue R).comp x) 𝔭 Δ)
include h c r n

theorem Disc.exists_isRankOneElement_single : ∃ Q : U[X], IsRankOneElement (ev v) (mp x (aeval (single f 1) Q)) ∧ IsUnitAtPrime ((residue R).comp x) 𝔭 (residue R (ev v (mp x (aeval (single f 1) Q)))) := by
  obtain ⟨wh, χ, rfl, co, Q₀, u₀, N, un, e₀, sl⟩ := h
  have q := r.1
  have nil (r) (m : r ∈ maximalIdeal R) : IsNilpotent r := ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›).imp fun j h => h.le (Ideal.pow_mem_pow m j)
  obtain ⟨u, mu, a, ma, E⟩ := Whole.un (f := d) (x := (residue R).comp x) wh r n
  obtain ⟨b, mb, Q, eQ⟩ := exists_num q χ fun i => Whole.defAt (f := d) (x := (residue R).comp x) (co i) r
  rw [← Polynomial.map_map] at e₀ eQ
  generalize Q₀.map (x.comp d) = Q₁ at e₀ sl
  generalize x.comp d u₀ = u₁ at un e₀
  obtain ⟨j, z⟩ : IsNilpotent (C u₁ * Q.map x - C (x b) * Q₁) := Polynomial.isNilpotent_iff.2 fun i => nil _ <| by
    have : (C u₁ * Q.map x - C (x b) * Q₁).map (residue R) = 0 := by simp [eQ, e₀]; ring
    rw [← residue_eq_zero_iff, ← coeff_map, this, coeff_zero]
  have dv := (Commute.all _ (C (x b) * Q₁)).pow_dvd_add_pow_of_pow_eq_zero_left (m := N) (p := j + N) (by omega) z
  rw [sub_add_cancel, mul_pow, mul_pow] at dv
  obtain ⟨H, eH⟩ := ((un.map C).pow _).dvd_mul_left.1 (dvd_of_mul_left_dvd dv)
  have k : (residue R).comp x (u ^ (j + N)) * residue R (ev v (aeval (single f 1) (Q.map x ^ (j + N)))) = (residue R).comp x ((b * a) ^ (j + N)) := by
    rw [c.res_aeval, ev_single, one_mul, ← eval₂_at_apply, ← eval_map, Polynomial.map_pow, eQ, eval_pow, eval_mul, eval_C, map_pow, map_pow, map_mul, ← E]; ring
  have nm : (b * a) ^ (j + N) ∉ 𝔭 := mt (q.mem_of_pow_mem _) (q.mul_notMem mb ma)
  refine ⟨Q ^ (j + N), ?_⟩
  rw [mp_aeval, mp_single, map_one, Polynomial.map_pow]
  refine ⟨?_, _, mt (q.mem_of_pow_mem _) mu, _, nm, k⟩
  have := (residue_ne_zero_iff_isUnit _).1 (right_ne_zero_of_mul (k.trans_ne fun z => nm (r.le z)))
  rw [eH, map_mul (aeval _), ← one_mul (aeval _ (Q₁ ^ N))] at this ⊢
  exact isRankOneElement_mul sl _ _ this

theorem Disc.exists_under (q : 𝔯.IsPrime) (ke : RingHom.ker ((residue R).comp x) ≤ 𝔯) (l : 𝔯 ≤ 𝔭) (r' : RegAt (RingHom.ker ((residue R).comp (x.comp d))) (𝔯.comap d)) :
    ∃ Q : T[X], IsRankOneElement (ev v) (mp (x.comp d) (aeval (single f 1) Q)) ∧
      IsUnitAtPrime ((residue R).comp (x.comp d)) (𝔯.comap d) (residue R (ev v (mp (x.comp d) (aeval (single f 1) Q)))) :=
  Disc.exists_isRankOneElement_single (d := .id T) (x := x.comp d) h c r' fun z => (Whole.un (f := d) (x := (residue R).comp x) h.1 r n).not_van q ke l (Van.map (f := d) z)
end

variable {r : ℕ} {ρ : MonoidAlgebra R P →ₐ[R] Matrix (Fin r) (Fin r) (ResidueField R)} (φ : R →+* R') [IsLocalHom φ] (h : Rest (ev v) ρ) (c : IsCoef (ev v))
include h c

theorem Rest.disc (su : ∀ t, ∃ a b, IsUnit (y b) ∧ y b * t = y a) {f : P} (int : ∃ Q : T[X], Q.Monic ∧ aeval (single f 1) (Q.map y) ∈ SimpleEigenvalueOperator.ann (ev v)) {Δ} (ne : Δ ≠ 0)
    (e : (residue R' (φ (v f)) • 1 - (ResidueField.map φ).mapMatrix (ρ (single f 1))).det = Δ) : Disc (φ.comp y) (φ ∘ v) f Δ := by
  let := y.toAlgebra
  have wh {z : ResidueField R} (i : IsIntegral T z) : Whole ((residue R').comp (φ.comp y)) (ResidueField.map φ z) := by
    refine ⟨RingHom.IsIntegralElem.map i (ResidueField.map φ), ?_⟩
    obtain ⟨t, rfl⟩ := residue_surjective z
    obtain ⟨a, b, u, e⟩ := su t
    exact ⟨a, b, ((u.map φ).map (residue R')).ne_zero, by simp [← e, ResidueField.map_residue]⟩
  obtain ⟨G, mo, an⟩ := int
  have co := charpoly_integral (U := T) (M := ρ (single f 1)) ⟨G, mo, by rw [← aeval_def, ← aeval_map_algebraMap R, aeval_algHom_apply]; exact h.ann _ an⟩
  have iθ : IsIntegral T (residue R (v f)) := ⟨G, mo, by
    have := congrArg (residue R) (an 1 1)
    rwa [one_mul, mul_one, c.res_aeval, ev_single, one_mul, eval_map, hom_eval₂] at this⟩
  have ch := (ρ (single f 1)).aeval_self_charpoly
  rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly, RingHom.mapMatrix_apply, Matrix.charpoly_map] at e
  generalize (ρ (single f 1)).charpoly = χ at *
  have e' : ResidueField.map φ (χ.eval (residue R (v f))) = Δ := by rw [← e, ← eval₂_at_apply, eval_map]; rfl
  refine ⟨e' ▸ wh (by rw [eval_eq_sum]; exact IsIntegral.sum _ fun i _ => (co i).mul (iθ.pow i)), _, e, fun i => by rw [coeff_map]; exact wh (co i), ?_⟩
  obtain ⟨u, mu, Q, eQ⟩ := exists_num (x := (residue R).comp y) (Ideal.comap_isPrime y (maximalIdeal R)) χ fun i => by
    obtain ⟨t, e⟩ := residue_surjective (χ.coeff i)
    obtain ⟨a, b, u, E⟩ := su t
    exact ⟨b, fun m => m u, a, by simp [← e, ← E]⟩
  have un : IsUnit (y u) := not_not.1 mu
  obtain ⟨N, sl⟩ := h.slim (aeval (single f 1) (Q.map y))
    (by rw [← aeval_algHom_apply, ← aeval_map_algebraMap (ResidueField R), Polynomial.map_map, ResidueField.algebraMap_eq, eQ, map_mul, ch, mul_zero]) (by
      rw [← residue_ne_zero_iff_isUnit, c.res_aeval, ev_single, one_mul, eval_map, hom_eval₂, ← eval_map, eQ, eval_mul, eval_C]
      exact mul_ne_zero (un.map (residue R)).ne_zero ((_root_.map_ne_zero _).1 (e'.trans_ne ne)))
  refine ⟨Q, u, N, un.map φ, ?_, ?_⟩
  · have := congrArg (Polynomial.map (ResidueField.map φ)) eQ
    rwa [Polynomial.map_map, Polynomial.map_mul, map_C] at this
  · simpa only [map_pow, mp_aeval, mp_single, map_one, Polynomial.map_map] using sl.map φ

theorem Rest.exists_word (su : ∀ t, ∃ a b, IsUnit (y b) ∧ y b * t = y a) (int : ∀ f : P, ∃ Q : T[X], Q.Monic ∧ aeval (single f 1) (Q.map y) ∈ SimpleEigenvalueOperator.ann (ev v))
    (ba : Module.Baer R R) (inj : Function.Injective φ) (c' : IsCoef (ev (φ ∘ v))) (add : ∀ a b, v (a + b) = v a + v b) {G : Subring P}
    (gen : ∀ H : Subring P, G ≤ H → (∀ f t, (∀ a b, v (a * f * b) = y t * v (a * b)) → f ∈ H) → ∀ f, f ∈ H) {x : U →+* R'} (ra : ∀ t, ∃ a, x a = φ (y t))
    {𝔮 : Ideal U} (q : 𝔮.IsPrime) (ke : RingHom.ker ((residue R').comp x) ≤ 𝔮) (ch : ∀ s : ℕ, (s : U) ∈ 𝔮 → s = 0) {F} (sl : IsRankOneElement (ev (φ ∘ v)) (mp x F))
    (un : ∃ u ∉ 𝔮, residue R' (ev (φ ∘ v) (mp x F)) = residue R' (x u)) :
    ∃ f ∈ G, ∀ g : P, ∀ᶠ s : ℕ in .atTop, ∃ Δ, ¬ Van ((residue R').comp x) 𝔮 Δ ∧ Disc (φ.comp y) (φ ∘ v) (f + s • g) Δ := by
  let := x.toAlgebra
  obtain ⟨σ, hσ⟩ : ∃ σ : P →+* Matrix (Fin r) (Fin r) (ResidueField R'), ∀ f, σ f = (ResidueField.map φ).mapMatrix (ρ (single f 1)) :=
    ⟨(ResidueField.map φ).mapMatrix.comp <| .mk' (ρ.toRingHom.toMonoidHom.comp (MonoidAlgebra.of R P)) fun a b => by
      have := h.ann (single (a + b) 1 - (single a 1 + single b 1)) (mem_ann.2 fun _ _ => by simp [mul_add, add_mul, add])
      rwa [map_sub, map_add, sub_eq_zero] at this, fun _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : P →+* ResidueField R', ∀ f, θ f = residue R' (φ (v f)) :=
    ⟨.mk' (c'.hom.toMonoidHom.comp (MonoidAlgebra.of R' P)) (by simp [IsCoef.hom, add]), fun _ => congrArg (residue R') ((ev_single ..).trans (one_mul _))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : P →+ Matrix (Fin r) (Fin r) (ResidueField R'), ∀ f, δ f = θ f • 1 - σ f :=
    ⟨.mk' (fun f => θ f • 1 - σ f) fun a b => by simp only [map_add, add_smul]; abel, fun _ => rfl⟩
  have sp (f) : δ f ∈ Submodule.span U (SetLike.coe (G.toAddSubgroup.map δ)) := by
    have : θ.prod σ f ∈ (Algebra.adjoin U (SetLike.coe (G.toSubmonoid.map (θ.prod σ)))).toSubmodule := by
      refine gen ((Algebra.adjoin U (SetLike.coe (G.toSubmonoid.map (θ.prod σ)))).toSubring.comap (θ.prod σ)) (fun f m => Algebra.subset_adjoin ⟨f, m, rfl⟩) (fun f t e => ?_) f
      obtain ⟨a, ha⟩ := ra t
      have z := h.ann (single f 1 - y t • 1) (mem_ann.2 fun _ _ => by simp [e])
      rw [map_sub, map_smul, map_one, sub_eq_zero] at z
      have o : v f = y t := by simpa [ev_one.symm.trans c.one] using e 1 1
      have k : algebraMap U (ResidueField R') a = residue R' (φ (y t)) := congrArg (residue R') ha
      rw [Subring.mem_comap, show θ.prod σ f = algebraMap U _ a from Prod.ext (by simp [hθ, o, k]) (by
        ext i j; by_cases e : i = j <;> simp [hσ, z, e, Matrix.algebraMap_matrix_apply, k, Algebra.smul_def, ResidueField.map_residue])]
      exact Subalgebra.algebraMap_mem _ a
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at this
    rw [hδ]
    refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
      ((LinearMap.fst U (ResidueField R') _).smulRight 1 - LinearMap.snd U _ (Matrix (Fin r) (Fin r) (ResidueField R'))) this)
    rintro _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
    exact ⟨f, m, hδ f⟩
  obtain ⟨f, m, n⟩ : ∃ f ∈ G, ¬ Van ((residue R').comp x) 𝔮 (δ f).det := by
    by_contra! no
    obtain ⟨u, mu, e⟩ := un
    have := van_span (k := ResidueField R') q ke ch (G.toAddSubgroup.map δ) (by rintro _ ⟨f, m, rfl⟩; exact no f m)
      (M := (mp x F).coeff.sum fun f a => a • δ f) (Submodule.sum_mem _ fun f _ => by rw [coeff_mp]; exact Submodule.smul_mem _ (F.coeff f) (sp f))
    have E : ((mp x F).coeff.sum fun f a => a • δ f) = residue R' (x u) • 1 := by
      simp only [hδ, smul_sub, Finsupp.sum_sub, hσ, h.kill ba φ inj c' sl, sub_zero, ← e, ev_apply, map_finsuppSum, hθ, ← smul_assoc]
      exact Finset.sum_smul.symm
    exact IsUnitAtPrime.not_van (x := (residue R').comp x) ⟨1, q.one_notMem, u ^ r, mt (q.mem_of_pow_mem _) mu, by simp [E]⟩ q ke le_rfl this
  refine ⟨f, m, fun g => ?_⟩
  have : ∀ᶠ s : ℕ in .atTop, ¬ Van ((residue R').comp x) 𝔮 (δ f + s • δ g).det := Filter.not_frequently.1 fun H => n <| by
    have := van_line (k := ResidueField R') q ke ch H 0
    rwa [zero_smul, add_zero] at this
  exact this.mono fun s n => ⟨_, n, h.disc φ c su (int _) (fun z => n ⟨1, q.one_notMem, 0, zero_mem _, by rw [z, mul_zero, map_zero]⟩)
    (by rw [← hθ, ← hσ, ← hδ, map_add, map_nsmul])⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
