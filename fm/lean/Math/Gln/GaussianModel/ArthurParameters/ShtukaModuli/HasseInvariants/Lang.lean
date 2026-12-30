import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IdentityTheorem

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

section
variable (J : Ideal R) [c : IsAdicComplete J R]

variable (𝔊) in
abbrev modulo (N : ℕ) : 𝔊.Δ R →+* 𝔊.Δ (R ⧸ J ^ (N + 1)) := Δ.map (Ideal.Quotient.mkₐ 𝔊.k _)

theorem modulo_eq {N} {x y : 𝔊.Δ R} : modulo 𝔊 J N x = modulo 𝔊 J N y ↔ ∀ i, x.digit i - y.digit i ∈ J ^ (N + 1) := by
  simp only [← Δ.digit_bijective.1.eq_iff, funext_iff, Δ.digit_map]; exact forall_congr' fun _ => Ideal.Quotient.eq

theorem eq_of_modulo {x y : 𝔊.Δ R} (h : ∀ N, modulo 𝔊 J N x = modulo 𝔊 J N y) : x = y := Δ.ext fun i => (IsHausdorff.eq_iff_smodEq (I := J)).2 fun N => by
  simpa [SModEq.sub_mem] using Ideal.pow_le_pow_right N.le_succ ((modulo_eq J).1 (h N) i)

theorem exists_limit {x : ℕ → 𝔊.Δ R} (h : ∀ N, modulo 𝔊 J N (x N) = modulo 𝔊 J N (x (N + 1))) : ∃ y, ∀ N, modulo 𝔊 J N (x (N + 1)) = modulo 𝔊 J N y := by
  choose y e using fun i => c.prec (f := fun N => (x N).digit i) ((AdicCompletion.isAdicCauchy_iff J R _).2 fun N => by
    simpa [SModEq.sub_mem] using Ideal.pow_le_pow_right N.le_succ ((modulo_eq J).1 (h N) i))
  obtain ⟨y, rfl⟩ := Δ.digit_bijective.2 y
  exact ⟨y, fun N => (modulo_eq J).2 fun i => by simpa [SModEq.sub_mem] using e i (N + 1)⟩

theorem exists_equation (ω : GL n (𝔊.L R)) (P) : ∃ Q : MvPolynomial (n × n) (𝔊.Δ R), ∀ g : GL n (𝔊.Δ R),
    ev (ω * 𝔊.incl g * ω⁻¹).1 P = 0 ↔ Q.eval (fun p => g p.1 p.2) = 0 := by
  let := MvPolynomial.algebraMvPolynomial (σ := n × n) (R := 𝔊.Δ R) (S := 𝔊.L R)
  obtain ⟨A, eA⟩ : ∃ A : MvPolynomial (n × n) (𝔊.L R), ∀ g : GL n (𝔊.L R), A.eval (fun p => g p.1 p.2) = ev (ω * g * ω⁻¹).1 P := by
    refine ⟨ev (ω.1.map MvPolynomial.C * mvPolynomialX n n (𝔊.L R) * ω⁻¹.1.map MvPolynomial.C) P, fun g => ?_⟩
    rw [map_ev, Matrix.map_mul, Matrix.map_mul]
    exact congrArg (ev · P) (congrArg₂ _ (congrArg₂ _ (Matrix.ext fun _ _ => MvPolynomial.eval_C _) (Matrix.ext fun _ _ => MvPolynomial.eval_X _))
      (Matrix.ext fun _ _ => MvPolynomial.eval_C _))
  obtain ⟨⟨Q, d⟩, h⟩ := IsLocalization.surj ((Submonoid.powers (𝔊.t R)).map (MvPolynomial.C (σ := n × n))) A
  refine ⟨Q, fun g => ?_⟩
  rw [← map_eq_zero_iff _ (𝔊.disc R).injective, MvPolynomial.map_eval, ← MvPolynomial.algebraMap_def, ← h, map_mul (MvPolynomial.eval _),
    ((IsLocalization.map_units _ d).map _).mul_left_eq_zero, ← eA]
  rfl

theorem mem_of_modulo (ω : GL n (𝔊.L R)) {g} {s : ℕ → GL n (𝔊.Δ R)} (mem : ∀ N, ω * 𝔊.incl (s N) * ω⁻¹ ∈ G.scheme _)
    (e : ∀ N i j, modulo 𝔊 J N ((g : GL n (𝔊.Δ R)) i j) = modulo 𝔊 J N (s N i j)) : ω * 𝔊.incl g * ω⁻¹ ∈ G.scheme _ := G.mem_scheme.2 fun P m => by
  obtain ⟨Q, key⟩ := exists_equation ω P
  refine (key g).2 (eq_of_modulo J fun N => ?_)
  rw [← (key _).1 (G.mem_scheme.1 (mem N) P m), MvPolynomial.map_eval, MvPolynomial.map_eval]; simp only [Function.comp_def, e]

theorem map_eq_iff {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {a b : GL n A} :
    GeneralLinearGroup.map f a = .map f b ↔ ∀ i j, f (a i j) = f (b i j) := GeneralLinearGroup.ext_iff ..

theorem exists_limit_unit {s : ℕ → GL n (𝔊.Δ R)} (h : ∀ N, GeneralLinearGroup.map (modulo 𝔊 J N) (s N) = .map (modulo 𝔊 J N) (s (N + 1))) :
    ∃ g, ∀ N, GeneralLinearGroup.map (modulo 𝔊 J N) g = .map (modulo 𝔊 J N) (s N) := by
  have key {s : ℕ → GL n (𝔊.Δ R)} (h : ∀ N, GeneralLinearGroup.map (modulo 𝔊 J N) (s N) = .map (modulo 𝔊 J N) (s (N + 1))) :
      ∃ g : Matrix n n (𝔊.Δ R), ∀ N, g.map (modulo 𝔊 J N) = (s N).1.map (modulo 𝔊 J N) := by
    choose g e using fun i j => exists_limit J (x := fun N => s N i j) fun N => map_eq_iff.1 (h N) i j
    exact ⟨of g, fun N => Matrix.ext fun i j => ((map_eq_iff.1 (h N) i j).trans (e i j N)).symm⟩
  obtain ⟨⟨g, e⟩, g', e'⟩ := And.intro (key h) (key (s := fun N => (s N)⁻¹) fun N => by rw [map_inv, map_inv, h])
  obtain ⟨g, rfl⟩ : IsUnit g := .of_mul_eq_one g' <| Matrix.ext fun i j => eq_of_modulo J fun N => by
    rw [← map_apply (f := modulo 𝔊 J N), Matrix.map_mul, e, e', ← Matrix.map_mul, Units.mul_inv, map_apply]
  exact ⟨g, fun N => Units.ext (e N)⟩

theorem modulo_σ {N} {x y : 𝔊.Δ R} (e : modulo 𝔊 J N x = modulo 𝔊 J N y) : modulo 𝔊 J (N + 1) x.σ = modulo 𝔊 J (N + 1) y.σ := (modulo_eq J).2 fun v => by
  have := Ideal.pow_mem_pow ((modulo_eq J).1 e v) 𝔊.q
  rw [← pow_mul, ← frob_apply, map_sub] at this
  simpa using Ideal.pow_le_pow_right (m := N + 1 + 1) (by have := 𝔊.F₀.one_lt_q; nlinarith) this

theorem incl_σ (g : GL n (𝔊.Δ R)) : 𝔊.incl (.map Δ.σ g) = 𝔊.σ (𝔊.incl g) := (hom_σ.integral g).symm

theorem exists_lang (ω : GL n (𝔊.L R)) (fix : 𝔊.σ ω = ω) {a b : GL n (𝔊.Δ R)} (ma : ω * 𝔊.incl a * ω⁻¹ ∈ G.scheme _) (mb : ω * 𝔊.incl b * ω⁻¹ ∈ G.scheme _)
    (e : GeneralLinearGroup.map (modulo 𝔊 J 0) (a * b) = 1) :
    ∃ g, ω * 𝔊.incl g * ω⁻¹ ∈ G.scheme _ ∧ GeneralLinearGroup.map (modulo 𝔊 J 0) g = 1 ∧ a * .map Δ.σ g * b = g := by
  obtain ⟨s, zero, succ⟩ : ∃ s : ℕ → GL n (𝔊.Δ R), s 0 = 1 ∧ ∀ N, s (N + 1) = a * .map Δ.σ (s N) * b :=
    ⟨fun N => (a * GeneralLinearGroup.map Δ.σ · * b)^[N] 1, Function.iterate_zero_apply .., fun _ => Function.iterate_succ_apply' ..⟩
  have mem (N) : ω * 𝔊.incl (s N) * ω⁻¹ ∈ G.scheme _ := by
    induction N with
    | zero => simp [zero]
    | succ N ih =>
      have : 𝔊.σ (ω * 𝔊.incl (s N) * ω⁻¹) ∈ G.scheme _ := G.map_mem_scheme L.σ ih
      rw [map_mul, map_mul, map_inv, fix, ← incl_σ] at this
      rw [succ, map_mul, map_mul, ← conj_mul, ← conj_mul]; exact mul_mem (mul_mem ma this) mb
  have near (N) : GeneralLinearGroup.map (modulo 𝔊 J N) (s N) = .map (modulo 𝔊 J N) (s (N + 1)) := by
    induction N with
    | zero => rw [succ, zero, map_one, map_one, mul_one, e]
    | succ N ih =>
      rw [succ (N + 1)]; nth_rw 1 [succ N]; simp only [map_mul, mul_left_inj, mul_right_inj]
      exact map_eq_iff.2 fun i j => modulo_σ J (map_eq_iff.1 ih i j)
  obtain ⟨g, eq⟩ := exists_limit_unit J near
  refine ⟨g, mem_of_modulo J ω mem fun N => map_eq_iff.1 (eq N), by rw [eq, zero, map_one], GeneralLinearGroup.ext fun i j => eq_of_modulo J fun N => map_eq_iff.1 ?_ i j⟩
  have : GeneralLinearGroup.map (modulo 𝔊 J N) (.map Δ.σ g) = .map (modulo 𝔊 J N) (.map Δ.σ (s N)) := map_eq_iff.2 fun i j => by
    rw [GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, Δ.map_σ, Δ.map_σ]; exact congrArg _ (map_eq_iff.1 (eq N) i j)
  rw [eq, near, succ, map_mul, map_mul, this, map_mul, map_mul]

end

theorem exists_stable (G : Chevalley C n) (y : (ι → ℤ) →+ ℝ) : ∃ c, ∀ (𝔊 : Ground) (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsReduced R], ∃ ω,
    𝔊.σ ω = ω ∧ (𝔊.disc R).Within c ω ∧ ∀ p ∈ G.group ((𝔊.disc R).ge y), ∃ k, ω * 𝔊.incl k * ω⁻¹ = p := by
  obtain ⟨c, hc⟩ := Finite.exists_le fun a => ⌈y (G.wt a)⌉.natAbs
  refine ⟨c, fun 𝔊 R _ _ _ => ?_⟩
  obtain ⟨ω, e, e'⟩ : ∃ ω : GL n (𝔊.L R), ω.1 = diagonal (fun a => ((𝔊.disc R).τ ^ ⌈y (G.wt a)⌉).1) ∧ ω⁻¹.1 = diagonal fun a => ((𝔊.disc R).τ ^ (-⌈y (G.wt a)⌉)).1 :=
    ⟨⟨diagonal _, diagonal _, (diagonal_mul_diagonal _ _).trans (by simp), (diagonal_mul_diagonal _ _).trans (by simp)⟩, rfl, rfl⟩
  refine ⟨ω, Units.ext (Matrix.ext fun a b => ?_), ?_, fun p m => ?_⟩
  · show L.σ (ω a b) = _; rw [e, diagonal_apply, apply_ite L.σ, (𝔊.maps_σ R).zpow, map_zero]
  · constructor <;> intro a b <;> simp only [e, e', diagonal_apply] <;> split <;>
      first | exact zero_mem _ | exact Disc.pow_anti _ (by have := hc a; omega) (Disc.zpow_mem _ _)
  have this (a b) : (ω⁻¹ * p * ω) a b ∈ (𝔊.disc R).pow 0 := by
    rw [Units.val_mul, Units.val_mul, e, e', mul_diagonal, diagonal_mul]
    refine Disc.mul_mem _ (Disc.mul_mem _ (Disc.zpow_mem _ _) (((G.mem_group (by simpa [Disc.ge, Disc.gauge] using (𝔊.disc R).one_mem)).1 m).2 a b) le_rfl) (Disc.zpow_mem _ _) ?_
    have := Int.ceil_add_le (y (G.wt a - G.wt b)) (y (G.wt b))
    rw [← map_add, sub_add_cancel] at this; dsimp only; omega
  choose k ek using fun a b => (Disc.mem_pow _).1 (this a b)
  replace ek : (of k).map (algebraMap _ _) = (ω⁻¹ * p * ω).1 := Matrix.ext fun a b => (one_mul _).symm.trans (ek a b)
  obtain ⟨k, rfl⟩ : IsUnit (of k) := (isUnit_iff_isUnit_det _).2 <| .of_mul_eq_one 1 <| (𝔊.disc R).injective <| by
    rw [mul_one, RingHom.map_det, RingHom.mapMatrix_apply, ek, map_one]; exact (det_units_conj' ω _).trans (G.det_eq_one m.1)
  exact ⟨k, by rw [show 𝔊.incl k = ω⁻¹ * p * ω from Units.ext ek]; group⟩

theorem exists_trivial (G : Chevalley C n) {y : (ι → ℤ) →+ ℝ} (alcove : ∀ a : C.AffRoot, a.Pos → 0 ≤ a.eval y) : ∃ N, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w), N ≤ 𝔖.radius →
    ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (π : R →ₐ[𝔊.k] 𝔊.k) (x : Family R 𝔖), x.J = RingHom.ker π →
      (∀ j : Fin w.length, x.moves j ≠ 0 → w[j].aff.eval y = 0) → ∃ z : Path R 𝔖, z.μ = x.μ ∧ ∀ e f, IsSection e f → f z.family = 0 → f x = 0 := by
  obtain ⟨c, h⟩ := exists_stable G y
  refine ⟨4 * c, fun 𝔊 𝔖 large R _ _ _ π x eJ wall => ?_⟩
  obtain ⟨ω, fix, bound, int⟩ := h 𝔊 R
  have torus (z) : G.affTorus (𝔊.disc R) z ∈ G.group ((𝔊.disc R).ge y) := (G.affTorus_mem_gauge _ 0 (by simp)).2 (by simp)
  have le : G.I (𝔊.disc R) ≤ G.group ((𝔊.disc R).ge y) := fun g m => by
    obtain ⟨u, p, z, rfl⟩ := (G.mem_I _).1 m
    refine mul_mem (G.gauge_le _ (by simp) (fun z _ => torus z) (fun α => G.upper_mem _ _ (Int.ceil_le.2 (sub_nonneg.1 (alcove _ ?_)))) p) (torus z)
    split; exacts [.inr ⟨rfl, ‹_›⟩, .inl one_pos]
  have mem (j) (l : j ≤ w.length) : 𝔊.σ (x.rel j) ∈ G.group ((𝔊.disc R).ge y) := by
    induction j with
    | zero => simpa [Shtuka.rel] using le (σ_mem x.mem)
    | succ j ih =>
      rw [Shtuka.rel, G.chain_succ _ _ _ l, ← mul_assoc, map_mul]
      refine mul_mem (ih (by omega)) (Set.mem_of_eq_of_mem (hom_σ.generalLinearGroup_map_affineRootSL2 ..) ?_)
      by_cases z : x.moves j = 0
      · obtain ⟨v, e⟩ := (x.μ j 1 0).exists_sub (n := 1) (by rw [pow_one, PowerSeries.X_dvd_iff]; exact (res_both ⟨(x.μ j 1 0, (x.μ j 1 0).series), (x.μ j 1 0).trunc_eq⟩).symm.trans z)
        exact le ((G.affineRootSL2_mem_iwahori_iff ..).2 ((dvd_sub_left (dvd_mul_right _ v.σ)).1 ((dvd_pow_self _ (NeZero.ne 𝔊.r)).trans (by simpa using Δ.dvd_σ _ e))))
      · have e : y w[j].aff.root.wt = w[j].aff.level := (sub_eq_zero.1 (wall ⟨j, l⟩ z)).symm
        refine G.sl_mem_group _ (by simpa [Disc.ge, Disc.gauge] using (𝔊.disc R).one_mem) (by simp [Disc.ge, Disc.gauge, Disc.map_mem]) ?_ ?_ <;>
          simp [Disc.ge, Disc.gauge, Disc.mem_pow, e, Int.ceil_neg]
  let o := (x.at π eJ.le).map (Algebra.ofId _ R)
  obtain ⟨a, ea⟩ := int (𝔊.σ (o.rel w.length))⁻¹ (inv_mem (by
    simpa [o] using show 𝔊.map ((Algebra.ofId _ R).comp π) _ ∈ G.group ((𝔊.disc R).ge y) from (maps _).mem_group G (mem _ le_rfl)))
  obtain ⟨b, eb⟩ := int _ (mem _ le_rfl)
  have zero (g : GL n (𝔊.Δ R)) : GeneralLinearGroup.map (modulo 𝔊 x.J 0) g = 1 ↔ 𝔊.map π (ω * 𝔊.incl g * ω⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, conj_eq_one_iff, ← incl_map, map_eq_one_iff _ incl_injective, ← map_one (GeneralLinearGroup.map (Δ.map π)),
      ← map_one (GeneralLinearGroup.map (modulo 𝔊 x.J 0)), GeneralLinearGroup.ext_iff, GeneralLinearGroup.ext_iff]
    refine forall₂_congr fun i j => (modulo_eq _).trans ?_
    simp only [← Δ.digit_bijective.1.eq_iff, funext_iff, GeneralLinearGroup.map_apply, Δ.digit_map, eJ, zero_add, pow_one, RingHom.sub_mem_ker_iff]
  obtain ⟨g, mg, one, lang⟩ := exists_lang x.J ω fix (ea ▸ inv_mem (G.map_mem_scheme _ (o.rel_mem _))) (eb ▸ (mem _ le_rfl).1)
    ((zero _).2 (by rw [map_mul 𝔊.incl, ← conj_mul, ea, eb]; simp [o, ← AlgHom.comp_assoc]))
  rw [zero] at one
  replace lang : (𝔊.σ (o.rel w.length))⁻¹ * 𝔊.σ (ω * 𝔊.incl g * ω⁻¹) * 𝔊.σ (x.rel w.length) = ω * 𝔊.incl g * ω⁻¹ := by
    nth_rw 2 [← lang]; simp [← ea, ← eb, fix, mul_assoc, incl_σ]
  have small := (bound.mul (c' := 0) (h := 𝔊.incl g) ⟨fun _ _ => Disc.map_mem _ _, fun _ _ => Disc.map_mem _ _⟩).mul bound.inv
  generalize ω * 𝔊.incl g * ω⁻¹ = g at mg one lang small
  have frob : 𝔊.σ o.frame * o.rel w.length = o.frame := o.frob
  let z : Path R 𝔖 := ⟨⟨x.h, x.mem, x.μ, 𝔊.σ o.frame * g * x.rel w.length, mul_mem (mul_mem (G.map_mem_scheme _ o.scheme) mg) (x.rel_mem _),
    (show o.Inner from (Path.inner _).map _).imp fun γ p => ⟨p.1, by
      simpa [mul_assoc] using (((within_σ p.2).mul small).mul (x.within_rel w.length)).mono (c' := 4 * (G.stride * 𝔖.radius))
        (by have := 𝔖.short le_rfl; have := Nat.le_mul_of_pos_left 𝔖.radius G.stride_pos; omega)⟩⟩, congrArg (· * x.rel w.length) (by
      dsimp only; nth_rw 2 [← lang, ← frob]; simp [mul_assoc])⟩
  let x' : Family R 𝔖 := { toShtuka := z.toShtuka, J := x.J, radical := x.radical, frob := congrArg _ z.frob }
  obtain ⟨i, -⟩ := Shtuka.exists_iso (x := z.toShtuka) (y := x.toShtuka) (J := x.J) 1 (by simp; rfl) (by simp [Shtuka.rel, z, mul_assoc])
    ⟨1, one_mem _, map_eq_of_le (a := π) (fun c => ⟨_, π.commutes c⟩) (fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (eJ.ge h))
      (by simpa [z, o, one, ← AlgHom.comp_assoc] using congr(𝔊.map π $frob.symm))⟩
  refine ⟨z, rfl, fun e f p h => IsNilpotent.eq_zero ⟨𝔊.q, ?_⟩⟩
  rw [p.iso (x := x') i rfl, p.map (.id ..) (x := z.family) (y := x') congr(($z.map_id).1) bot_le]; simp [h, q_pos.ne']

end ArthurParameters.Carrier
