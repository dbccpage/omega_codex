import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.Tilt
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.IsometryExtension
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.OrthogonalLattices

open Filter Topology Polynomial

set_option linter.unusedSectionVars false
namespace ArtinSoluble.P.Bdry.Closure
open Phase
variable {p : ℕ} [hp : Fact p.Prime] {k C F : Type} [Field k] [CharP k p] [PerfectRing k p] [NormedField C] [NormedField F]

variable (p k) in
noncomputable def ofPadic : ℤ_[p] →+* WittVector p k := (WittVector.map (ZMod.castHom dvd_rfl k)).comp (WittVector.equiv p).symm.toRingHom

section
variable [IsUltrametricDist C] [IsUltrametricDist F] {j : WittVector p k →+* C}

theorem emb_inj (h : Emb j) : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x e => by
  by_contra n
  obtain ⟨n, hn⟩ := h.exists_norm n
  exact (pow_pos (q0 (p := p)) n).ne (by rw [← hn, e, norm_zero])

theorem emb_norm (h : Emb j) {f : WittVector p k →+* F} (hf : Emb f) (x) : ‖f x‖ = ‖j x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain ⟨n, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' x hx
  rw [h.pow_mul, h.unit, hf.pow_mul, hf.unit]

theorem emb_extend [CompleteSpace C] [CompleteSpace F] [IsAlgClosed F] (h : Emb j) {f : WittVector p k →+* F} (hf : Emb f)
    (d : Dense {c : C | IsAlgebraic j.range c}) : ∃ g : C →+* F, (∀ c, ‖g c‖ = ‖c‖) ∧ ∀ x, g (j x) = f x :=
  extend j f (emb_inj h) (emb_norm h hf) p (by rw [map_natCast, ← norm_pos_iff, h.norm_p]; exact q0)
    (by rw [map_natCast, h.norm_p]; exact q1.ne) (by rwa [algs_eq_setOf_isAlgebraic_range])

theorem norm_eval_le (h : Emb j) {f : WittVector p k →+* C} (hf : Emb f) {ζ : C} {n : ℕ} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (P : (WittVector p k)[X]) : ‖P.eval₂ f ζ‖ ≤ ‖P.eval₂ j ζ‖ := by
  have p0 := pow_pos hp.out.pos (n + 1)
  have z1 : ‖ζ‖ ≤ 1 := (hζ.isOfFinOrder p0.ne').norm_eq_one.le
  have l1 : ∀ P : (WittVector p k)[X], ‖P.eval₂ f ζ‖ ≤ 1 := fun P => by
    rw [eval₂_eq_sum_range]; exact norm_sum_le_of_le_ultrametric zero_le_one fun i _ => nmul (hf.le _) (npow z1 _)
  have lt : ‖ζ - 1‖ < 1 := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (X - 1 : (WittVector p k)[X]) 1 (n + 1)
    have e := congrArg (eval₂ f ζ) e
    simp [eval₂_pow, hζ.pow_eq_one] at e
    rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) p0.ne', ← norm_pow,
      show (ζ - 1) ^ p ^ (n + 1) = p * ((1 - X) * r).eval₂ f ζ by simp; linear_combination -e]
    exact (nmul' h.norm_p.le (l1 _)).trans_lt q1
  suffices ∀ N : ℕ, ‖P.eval₂ f ζ‖ ≤ ‖P.eval₂ j ζ‖ + ‖ζ - 1‖ ^ N by
    simpa using ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).const_add _) this
  have dv : ∀ P : (WittVector p k)[X], ∃ Q : (WittVector p k)[X], ∀ f : _ →+* C, P.eval₂ f ζ - f (P.eval 1) = (ζ - 1) * Q.eval₂ f ζ := fun P =>
    (X_sub_C_dvd_sub_C_eval (a := 1) (p := P)).imp fun Q e f => by simpa using congrArg (eval₂ f ζ) e
  intro N
  induction N generalizing P with
  | zero => exact (l1 P).trans (by simp)
  | succ N ih =>
  obtain ⟨Q, hQ⟩ := dv P
  by_cases u : IsUnit (P.eval 1)
  · have e : ‖j (P.eval 1)‖ = 1 := h.unit u.unit
    refine (l1 P).trans (le_add_of_le_of_nonneg ((neq ?_).trans e).ge (by positivity))
    rw [hQ, e, eval₂_eq_sum_range]
    exact (nmul' le_rfl (norm_sum_le_of_le_ultrametric zero_le_one fun i _ => nmul (h.le _) (npow z1 _))).trans_lt lt
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 ((WittVector.irreducible p (k := k)).maximalIdeal_eq.le u)
  obtain ⟨U, hU⟩ := dv (cyclotomic (p ^ (n + 1)) _)
  have e : ∀ f : _ →+* C, P.eval₂ f ζ = (ζ - 1) * (Q - .C w * U).eval₂ f ζ := fun f => by
    have a := hU f
    have b := hQ f
    rw [← eval_map, map_cyclotomic, (hζ.isRoot_cyclotomic p0).eq_zero, eval_one_cyclotomic_prime_pow, map_natCast] at a
    rw [hw, map_mul, map_natCast] at b
    rw [eval₂_sub, eval₂_mul, eval₂_C]
    linear_combination b - f w * a
  rw [e f, e j, norm_mul, norm_mul, pow_succ', ← mul_add]
  exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

theorem exists_ς [CompleteSpace C] [IsAlgClosed C] (h : Emb j) (d : Dense {c : C | IsAlgebraic j.range c}) :
    ∃ ς : C ≃+* C, (∀ c, ‖ς c‖ = ‖c‖) ∧ (∀ x, ς (j x) = j (WittVector.frobenius x)) ∧ ∀ (c : C) (n : ℕ), c ^ p ^ n = 1 → ς c = c := by
  rw [← algs_eq_setOf_isAlgebraic_range] at d
  have p0 : (p : C) ≠ 0 := norm_pos_iff.1 (h.norm_p ▸ q0)
  have hf : Emb (j.comp WittVector.frobenius) := ⟨fun _ => h.le _, h.norm_p⟩
  have : NeZero (p : C) := ⟨p0⟩
  choose ζ hζ using fun n : ℕ => HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ (n + 1))
  let S (n : ℕ) : Subring (C × C) := ((eval₂RingHom j (ζ n)).prod (eval₂RingHom (j.comp WittVector.frobenius) (ζ n))).range
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by
    rintro _ ⟨P, rfl⟩
    obtain ⟨i, -, e⟩ := (hζ (n + 1)).eq_pow_of_pow_eq_one (ξ := ζ n) (by rw [pow_succ, pow_mul, (hζ n).pow_eq_one, one_pow])
    exact ⟨P.comp (X ^ i), by simp [eval₂_comp, e]⟩
  obtain ⟨R, le, nm⟩ : ∃ R : Subring (C × C), (∀ n, S n ≤ R) ∧ ∀ x ∈ R, ‖x.2‖ = ‖x.1‖ := ⟨⨆ n, S n, le_iSup S, fun x hx => by
    obtain ⟨n, P, rfl⟩ := (Subring.mem_iSup_of_directed mono.directed_le).1 hx
    exact (norm_eval_le h hf (hζ n) P).antisymm (norm_eval_le hf h (hζ n) P)⟩
  let w (x : WittVector p k) : R := ⟨(j x, j (WittVector.frobenius x)), le 0 ⟨.C x, by simp⟩⟩
  obtain ⟨g, n, e⟩ := extend ((RingHom.fst C C).comp R.subtype) ((RingHom.snd C C).comp R.subtype)
    ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (Prod.ext z (norm_eq_zero.1 ((nm _ x.2).trans (norm_eq_zero.2 z)))))
    (fun x => nm _ x.2) p (by rwa [map_natCast]) (by rw [map_natCast, h.norm_p]; exact q1.ne) (d.mono (algs_subset_of_range_subset fun x => ⟨w x, rfl⟩))
  refine ⟨.ofBijective g ⟨g.injective, surjective g n (d.mono (algs_subset_of_range_subset fun x => ?_))⟩, n, fun x => e (w x), fun c n hc => ?_⟩
  · obtain ⟨y, rfl⟩ := (WittVector.frobenius_bijective p k).2 x
    exact ⟨_, e (w y)⟩
  · obtain ⟨i, -, hi⟩ := (hζ n).eq_pow_of_pow_eq_one (ξ := c) (by rw [pow_succ, pow_mul, hc, one_pow])
    exact e ⟨(c, c), le n ⟨X ^ i, by simp [hi]⟩⟩
end

theorem norm_p_of (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] : ‖(p : C)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

variable (p k) in
theorem exists_C : ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra (PadicAlgCl p) C) (j : WittVector p k →+* C),
    CompleteSpace C ∧ IsAlgClosed C ∧ (∀ x, ‖j x‖ ≤ 1) ∧ Dense {c : C | IsAlgebraic j.range c} := by
  obtain ⟨K, _, _, _, _, h⟩ : ∃ (K : Type) (_ : NormedField K) (_ : Algebra (WittVector p k) K),
      IsFractionRing (WittVector p k) K ∧ IsUltrametricDist K ∧ Emb (algebraMap (WittVector p k) K) := by
    obtain ⟨K, _, a, fr⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (WittVector p k) K), IsFractionRing (WittVector p k) K :=
      ⟨FractionRing (WittVector p k), inferInstance, inferInstance, inferInstance⟩
    let v := IsDiscreteValuationRing.maximalIdeal (WittVector p k)
    have hb : (1 : NNReal) < p := mod_cast hp.out.one_lt
    let n := (v.adicAbv (K := K) hb).toNormedField
    refine ⟨K, n, a, fr, IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (v.isNonarchimedean_adicAbv hb),
      v.adicAbv_coe_le_one hb, show v.adicAbv hb (p : K) = _ from ?_⟩
    rw [← map_natCast (algebraMap (WittVector p k) K), v.adicAbv_of_algebraMap]
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (v.intValuation p) : NNReal) : ℝ) = _
    rw [v.intValuation_singleton (WittVector.irreducible p).ne_zero (WittVector.irreducible p).maximalIdeal_eq]
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change (((p : NNReal) ^ (-1 : ℤ) : NNReal) : ℝ) = _
    simp
  have : CharZero K := (RingHom.charZero_iff (ϕ := (algebraMap _ K).comp (ofPadic p k)) ((emb_inj h).comp
    ((WittVector.map_injective _ (RingHom.injective _)).comp (WittVector.equiv p).symm.injective))).1 inferInstance
  obtain ⟨C, _, _, c, a, d⟩ := exists_closure K ⟨p, norm_pos_iff.1 (h.norm_p ▸ q0), h.norm_p ▸ q1.ne⟩
  have : IsUltrametricDist C := .of_normedAlgebra K
  let j := (algebraMap K C).comp (algebraMap (WittVector p k) K)
  have e : Emb j := ⟨fun x => (norm_algebraMap' C _).trans_le (h.le x), by rw [← map_natCast (algebraMap K C), norm_algebraMap', h.norm_p]⟩
  have n : ∀ x, ‖j.comp (ofPadic p k) x‖ = ‖x‖ := fun x => by
    obtain ⟨x, rfl⟩ := (WittVector.equiv p).surjective x
    exact emb_norm (j := PadicInt.Coe.ringHom.comp (WittVector.equiv p).toRingHom) ⟨fun _ => PadicInt.norm_le_one _, Padic.norm_p⟩
      (f := (j.comp (ofPadic p k)).comp (WittVector.equiv p).toRingHom) ⟨fun _ => e.le _, e.norm_p⟩ x
  obtain ⟨g, ng, -⟩ := extend_complete (algebraMap ℚ_[p] (PadicAlgCl p)) (IsFractionRing.lift (AddMonoidHomClass.isometry_of_norm _ n).injective)
    (norm_algebraMap' _) (fun x => by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
      simp only [map_div₀, IsFractionRing.lift_algebraMap, norm_div, n]; rfl)
    (by rw [algs_algebraMap_eq_setOf_isAlgebraic (RingHom.injective _)]; exact fun x => subset_closure (Algebra.IsAlgebraic.isAlgebraic x))
  refine ⟨C, _, normedAlgebraOfIsometry g ng, j, c, a, e.le, d.mono fun x hx => (algs_eq_setOf_isAlgebraic_range j).le ?_⟩
  let _ := j.toAlgebra
  have : IsScalarTower (WittVector p k) K C := .of_algebraMap_eq' rfl
  exact (algs_algebraMap_eq_setOf_isAlgebraic (R := WittVector p k) (emb_inj e)).ge ((IsFractionRing.isAlgebraic_iff _ K C).2 hx)

theorem exists_boundary [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C] [IsAlgClosed C] [IsAlgClosed k] (z : Roots p)
    (j : WittVector p k →+* C) (hj : ∀ x, ‖j x‖ ≤ 1) (d : Dense {c : C | IsAlgebraic j.range c}) :
    ∃ B : Boundary p C, B.toRoots = z ∧ B.j.range = j.range ∧ ∃ e : k ≃+* B.k, ∀ x, B.j (WittVector.map e.toRingHom x) = j x := by
  have : IsUltrametricDist C := .of_normedAlgebra (PadicAlgCl p)
  have h : Emb j := ⟨hj, norm_p_of C⟩
  obtain ⟨T, _, _, _, s, ns, a, su⟩ := Tilting.exists_tilt h.norm_p
  obtain ⟨jT, hT⟩ := a.lift su (m := j.toMonoidWithZeroHom.comp { WittVector.teichmuller p with map_zero' := WittVector.teichmuller_zero p }) fun (x y : k) => by
    obtain rfl | y0 := eq_or_ne y 0
    · simp only [add_zero, sub_self, map_zero, norm_zero]; positivity
    refine le_trans ?_ (le_mul_of_one_le_right q0.le (le_max_of_le_right (h.unit (y0.isUnit.map (WittVector.teichmuller p)).unit).ge))
    change ‖j (WittVector.teichmuller p _) - j (WittVector.teichmuller p _) - j (WittVector.teichmuller p _)‖ ≤ _
    rw [← map_sub, ← map_sub, ← pow_one (p : ℝ)⁻¹, ← h.dvd_iff, pow_one, ← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff,
      RingHom.mem_ker, map_sub, map_sub]
    simp
  obtain ⟨ς, nς, ςj, ςζ⟩ := exists_ς h d
  obtain ⟨f, hf⟩ := a.exists_equiv su ς.symm fun c => by rw [← nς, ς.apply_symm_apply]
  obtain ⟨F, _, i, w, _, _, nw, -⟩ := exists_C p T
  have : IsUltrametricDist F := .of_normedAlgebra (PadicAlgCl p)
  obtain ⟨g, ng, e⟩ := emb_extend h (f := w.comp (WittVector.map jT)) ⟨fun _ => nw _, norm_p_of F⟩ d
  clear i
  let _ := normedAlgebraOfIsometry g ng
  let _ := normedAlgebraOfIsometry (g.comp (algebraMap (PadicAlgCl p) C)) (by simp [ng])
  have : IsScalarTower (PadicAlgCl p) C F := .of_algebraMap_eq' rfl
  exact ⟨{
    toRoots := z, complete := ‹_›, algClosed := ‹_›, k, j, norm_j := hj, dense := d, T, sharp := s, norm_sharp := ns
    sharp_add := fun x y => by simpa only [ns] using a x y
    sharp_surj := su, jT, sharp_tiltMap_eq_teichmuller := hT, ς, norm_ς := nς, ς_j := ςj, ς_ζ := ςζ, fr := (frobeniusEquiv T p).trans f
    sharp_fr := fun x => by simp [hf, frobenius_def]
    F, wit := w, norm_witt_le_one := nw, witt_map_eq_algebraMap := fun x => (e x).symm }, rfl, rfl, .refl k, fun _ => rfl⟩

theorem nonempty_boundary (z : Roots p) :
    ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra (PadicAlgCl p) C) (B : Boundary p C), B.toRoots = z :=
  let ⟨C, _, a, j, _, _, n, d⟩ := exists_C p (AlgebraicClosure (ZMod p))
  ⟨C, _, a, (exists_boundary z j n d).imp fun _ h => h.1⟩

end ArtinSoluble.P.Bdry.Closure
