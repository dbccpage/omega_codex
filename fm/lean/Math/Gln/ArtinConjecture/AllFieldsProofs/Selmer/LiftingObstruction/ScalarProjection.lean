import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

variable {E₁ : ImagQuad p} {F : Fld E₁}

theorem jac_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (hφ : Function.Surjective φ) :
    Ideal.map φ (Ring.jacobson R) ≤ Ring.jacobson R' := by
  rw [← Ideal.jacobson_bot, ← Ideal.jacobson_bot, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨z, rfl⟩ := hφ y
  have := (Ideal.mem_jacobson_bot.1 hx) z
  simpa using this.map φ

theorem isCont_ringHom {R R' T : Type} [CommRing R] [CommRing R'] [TopologicalSpace T] (φ : R →+* R')
    (hφ : Function.Surjective φ) {g : T → R} (hg : IsCont R g) : IsCont R' fun t => φ (g t) := by
  obtain ⟨N, -, -, hloc⟩ := hg
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun k t => (hloc k t).mono fun t' h => ?_⟩
  have h1 : g t' - g t ∈ Ring.jacobson R ^ k := by
    have : Ring.jacobson R ^ k • N ≤ Ring.jacobson R ^ k := by
      intro x hx
      refine Submodule.smul_induction_on hx (fun a ha b _ => Ideal.mul_mem_right b _ ha) fun _ _ => add_mem
    exact this h
  have h2 : φ (g t') - φ (g t) ∈ Ring.jacobson R' ^ k := by
    rw [← map_sub]
    have : φ (g t' - g t) ∈ Ideal.map φ (Ring.jacobson R ^ k) := Ideal.mem_map_of_mem φ h1
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono (jac_map φ hφ) k this
  rw [Ideal.smul_top_eq_map]
  simpa using h2

theorem isCont_mapMatrix {R R' T : Type} [CommRing R] [CommRing R'] [TopologicalSpace T] (φ : R →+* R')
    (hφ : Function.Surjective φ) {h : T → Mat n R} (hh : IsCont R h) : IsCont R' fun t => (h t).map φ := by
  refine IsCont.pi fun i => IsCont.pi fun k => ?_
  have : IsCont R fun t => h t i k :=
    hh.map ((LinearMap.proj k).comp (LinearMap.proj (R := R) (φ := fun _ : Fin (n + 1) => Fin (n + 1) → R) i))
  exact isCont_ringHom φ hφ this

theorem chartLin_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (A : Mat n R) (ηv δη : Fin (n + 1) → R)
    (δA : Mat n R) :
    chartLin (A.map φ) (fun i => φ (ηv i)) (fun i => φ (δη i)) (δA.map φ) = (chartLin A ηv δη δA).map φ := by
  have hs : ∀ (r : R) (M : Mat n R), φ.mapMatrix (r • M) = φ r • φ.mapMatrix M := fun r M => by ext; simp
  show chartLin (φ.mapMatrix A) (fun i => φ (ηv i)) (fun i => φ (δη i)) (φ.mapMatrix δA) = φ.mapMatrix (chartLin A ηv δη δA)
  simp only [chartLin, map_add, map_sum, hs, map_mul, map_pow, map_sub, map_one]

theorem IsLiftObstruction.map {R R' : Type} [CommRing R] [CommRing R'] {S : F.Lev} {b : Base F n R}
    {f : F.G → F.G → Mat n R} {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S b f w e)
    (φ : R →+* R') (hφ : Function.Surjective φ) :
    IsLiftObstruction S (b.map φ) (fun g h => (f g h).map φ) (fun v g => (w v g).map φ) (fun v => (e v).map φ) := by
  have e : ∀ M : Mat n R, M.map φ = φ.mapMatrix M := fun M => rfl
  refine ⟨isCont_mapMatrix φ hφ ho.cont, fun v => isCont_mapMatrix φ hφ (ho.contW v), fun h a u hu => ?_, fun g a u hu => ?_, fun g h l => ?_, fun v g h => ?_,
    fun v hv => ?_⟩
  · exact congrArg (fun M => Matrix.map M φ) (ho.unrL h a u hu)
  · exact congrArg (fun M => Matrix.map M φ) (ho.unrR g a u hu)
  · have := congrArg φ.mapMatrix (ho.mul g h l)
    simp only [map_add, map_mul] at this
    simpa only [e, Base.map] using this
  · have := congrArg φ.mapMatrix (ho.frame v g h)
    simp only [map_add, map_mul, map_sub] at this
    simpa only [e, Base.map] using this
  · obtain ⟨m, δη, hm, h1, h2⟩ := ho.tame v hv
    refine ⟨fun g => (m g).map φ, fun i => φ (δη i), isCont_mapMatrix φ hφ hm, fun g h => ?_, ?_⟩
    · have := congrArg φ.mapMatrix (h1 g h)
      simp only [map_add, map_mul, map_sub] at this
      simpa only [e, Base.map] using this
    · have := congrArg φ.mapMatrix h2
      simp only [map_add, map_sub, map_zero] at this
      have hc := chartLin_map φ (b.ρ (frob v.1)) (b.ηb v) δη (m (frob v.1))
      simp only [Base.map]
      rw [hc]
      simpa only [e] using this

theorem chartLin_sub {R : Type} [CommRing R] (A : Mat n R) (ηv δη δη' : Fin (n + 1) → R) (δA δA' : Mat n R) :
    chartLin A ηv (δη - δη') (δA - δA') = chartLin A ηv δη δA - chartLin A ηv δη' δA' := by
  simp only [chartLin, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, mul_sub, sub_mul, smul_sub]
  abel

theorem IsLiftObstruction.sub {R : Type} [CommRing R] {S : F.Lev} {b : Base F n R}
    {f f' : F.G → F.G → Mat n R} {w w' : WildPrime F → F.G → Mat n R} {e e' : TamePrime F → Mat n R}
    (ho : IsLiftObstruction S b f w e) (ho' : IsLiftObstruction S b f' w' e') : IsLiftObstruction S b (f - f') (w - w') (e - e') := by
  refine ⟨(ho.cont.sub ho'.cont).congr fun _ => rfl, fun v => ((ho.contW v).sub (ho'.contW v)).congr fun _ => rfl,
    fun h a u hu => ?_, fun g a u hu => ?_, fun g h l => ?_,
    fun v g h => ?_, fun v hv => ?_⟩
  · simp only [Pi.sub_apply]
    rw [show f (a * u) h = f a h from ho.unrL h a u hu, show f' (a * u) h = f' a h from ho'.unrL h a u hu]
  · simp only [Pi.sub_apply]
    rw [show f g (a * u) = f g a from ho.unrR g a u hu, show f' g (a * u) = f' g a from ho'.unrR g a u hu]
  · simp only [Pi.sub_apply, sub_mul, mul_sub]
    have h1 := ho.mul g h l
    have h2 := ho'.mul g h l
    rw [← sub_eq_zero] at h1 h2 ⊢
    calc _ = (f (g * h) l + f g h * b.ρ l - (b.ρ g * f h l + f g (h * l))) -
        (f' (g * h) l + f' g h * b.ρ l - (b.ρ g * f' h l + f' g (h * l))) := by abel
      _ = 0 := by rw [h1, h2, sub_zero]
  · simp only [Pi.sub_apply, sub_mul, mul_sub]
    rw [ho.frame v g h, ho'.frame v g h]
    abel
  · obtain ⟨m, δη, hm, h1, h2⟩ := ho.tame v hv
    obtain ⟨m', δη', hm', h1', h2'⟩ := ho'.tame v hv
    refine ⟨m - m', δη - δη', (hm.sub hm').congr fun _ => rfl, fun g h => ?_, ?_⟩
    · simp only [Pi.sub_apply, h1 g h, h1' g h, mul_sub, sub_mul]; abel
    · simp only [Pi.sub_apply, chartLin_sub]
      calc _ = (e v + m (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (m (frob v.1))) -
          (e' v + m' (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη' (m' (frob v.1))) := by abel
        _ = 0 := by rw [h2, h2', sub_zero]

theorem res1_det_unit {R : Type} [CommRing R] [IsLocalRing R] {y : Mat n R} (hy : IsResiduallyTrivial y) : IsUnit y.det := by
  have h : (IsLocalRing.residue R).mapMatrix y = 1 := by
    ext i k
    have hm : (y - 1) i k ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hy i k))
    have := (IsLocalRing.residue_eq_zero_iff _).2 hm
    simp only [Matrix.sub_apply, map_sub] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [sub_eq_zero] at this
    rw [this]
    by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
  by_contra hn
  have h2 := congrArg Matrix.det h
  rw [← RingHom.map_det, Matrix.det_one] at h2
  have hm : y.det ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn)
  have := (IsLocalRing.residue_eq_zero_iff _).2 hm
  rw [h2] at this; exact one_ne_zero this

theorem pow_mem_span {R : Type} [CommRing R] [Nontrivial R] (B : Mat n R) (k : ℕ) :
    B ^ k ∈ Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ a.1) := by
  set V := Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ a.1) with hV
  have low : ∀ a < n + 1, B ^ a ∈ V := fun a ha => Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
  have top : B ^ (n + 1) ∈ V := by
    have hc := Matrix.aeval_self_charpoly B
    have hdeg : B.charpoly.natDegree = n + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at hc
    have hm : B.charpoly.coeff (n + 1) = 1 := by
      have := (Matrix.charpoly_monic B).leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at this
    rw [hm, one_smul] at hc
    have : B ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), B.charpoly.coeff i • B ^ i := eq_neg_of_add_eq_zero_right hc
    rw [this]
    exact neg_mem (sum_mem fun i hi => Submodule.smul_mem _ _ (low i (Finset.mem_range.1 hi)))
  have shift : ∀ x ∈ V, B * x ∈ V := fun x hx => by
    refine Submodule.span_induction (fun y hy => ?_) (by simp) (fun x y _ _ hx hy => by rw [mul_add]; exact add_mem hx hy)
      (fun r x _ hx => by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx) hx
    obtain ⟨a, rfl⟩ := hy
    rw [← pow_succ']
    rcases Nat.lt_or_ge (a.1 + 1) (n + 1) with h | h
    · exact low _ h
    · have : a.1 + 1 = n + 1 := le_antisymm (by omega) h
      rw [this]; exact top
  induction k with
  | zero => exact low 0 (Nat.succ_pos n)
  | succ k ih => rw [pow_succ']; exact shift _ ih

theorem adjoin_mem_span {R : Type} [CommRing R] [Nontrivial R] (B : Mat n R) :
    ∀ x ∈ Algebra.adjoin R {B}, x ∈ Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ a.1) := by
  set V := Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ a.1) with hV
  have mulV : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
    intro x hx y hy
    refine Submodule.span_induction (fun x' hx' => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul]; exact add_mem ha hb)
      (fun r a _ ha => by rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ ha) hx
    obtain ⟨a, rfl⟩ := hx'
    refine Submodule.span_induction (fun y' hy' => ?_) (by simp) (fun a' b' _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
      (fun r b _ hb => by rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hb) hy
    obtain ⟨b, rfl⟩ := hy'
    rw [← pow_add]; exact pow_mem_span B _
  intro x hx
  refine Algebra.adjoin_induction (fun y hy => ?_) (fun r => ?_) (fun a b _ _ ha hb => add_mem ha hb)
    (fun a b _ _ ha hb => mulV a ha b hb) hx
  · rw [Set.mem_singleton_iff.1 hy]; simpa using pow_mem_span B 1
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (by simpa using pow_mem_span B 0)

theorem split_scalar {R : Type} [CommRing R] [IsLocalRing R] (S : F.Lev) (P : Sol F n R) (hP : IsSol S P)
    (hN : IsUnit ((n + 1 : ℕ) : R))
    (f : F.G → F.G → Mat n R) (w : WildPrime F → F.G → Mat n R) (e : TamePrime F → Mat n R) (ho : IsLiftObstruction S (Base.of P) f w e) :
    ∃ (f' : F.G → F.G → Mat n R) (w' : WildPrime F → F.G → Mat n R) (e' : TamePrime F → Mat n R),
      IsLiftObstruction S (Base.of P) f' w' e' ∧ IsScal (Base.of P) f' w' e' ∧ IsLiftObstruction S (Base.of P) (f - f') (w - w') (e - e') ∧
      (∀ g h, ((f - f') g h * P.x (g * h)⁻¹).trace = 0) ∧
      (∀ v (g : Dec v.1), ((w - w') v ↑g * (P.x ↑g * P.j v)⁻¹).trace = 0) ∧
      ∀ v, ((e - e') v * P.x (tau v.1)⁻¹).trace = 0 := by
  classical
  have mulX : ∀ g h, P.x (g * h) = P.x g * P.x h := hP.rep.mul
  have x1 : P.x 1 = 1 := by
    have hu : IsUnit (P.x 1).det := res1_det_unit (hP.rep.res 1)
    have h11 : P.x 1 = P.x 1 * P.x 1 := by rw [← mulX, mul_one]
    calc P.x 1 = (P.x 1)⁻¹ * (P.x 1 * P.x 1) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = 1 := by rw [← h11, Matrix.nonsing_inv_mul _ hu]
  have xr : ∀ g, P.x g * P.x g⁻¹ = 1 := fun g => by rw [← mulX, mul_inv_cancel, x1]
  have xl : ∀ g, P.x g⁻¹ * P.x g = 1 := fun g => by rw [← mulX, inv_mul_cancel, x1]
  have xinv : ∀ g, (P.x g)⁻¹ = P.x g⁻¹ := fun g => Matrix.inv_eq_right_inv (xr g)
  have xdet : ∀ g, IsUnit (P.x g).det := fun g => Matrix.isUnit_det_of_right_inverse (xr g)
  have jdet : ∀ v : WildPrime F, IsUnit (P.j v).det := fun v => res1_det_unit (hP.j_res v)
  have Mdet : ∀ (v : WildPrime F) (g : F.G), IsUnit (P.x g * P.j v).det := fun v g => by rw [Matrix.det_mul]; exact (xdet g).mul (jdet v)
  have Minv : ∀ (v : WildPrime F) (g : F.G), (P.x g * P.j v)⁻¹ = (P.j v)⁻¹ * P.x g⁻¹ := fun v g => by rw [Matrix.mul_inv_rev, xinv]
  have jj : ∀ v : WildPrime F, P.j v * (P.j v)⁻¹ = 1 := fun v => Matrix.mul_nonsing_inv _ (jdet v)
  have jj' : ∀ v : WildPrime F, (P.j v)⁻¹ * P.j v = 1 := fun v => Matrix.nonsing_inv_mul _ (jdet v)
  have cbj : ∀ (v : WildPrime F) (h : Dec v.1), P.c v h * (P.j v)⁻¹ = (P.j v)⁻¹ * P.x h := fun v h => by
    have fr := hP.frame v h
    calc P.c v h * (P.j v)⁻¹ = (P.j v)⁻¹ * (P.j v * P.c v h) * (P.j v)⁻¹ := by
          rw [← Matrix.mul_assoc, jj', Matrix.one_mul]
      _ = (P.j v)⁻¹ * P.x h := by rw [← fr, Matrix.mul_assoc, Matrix.mul_assoc, jj, Matrix.mul_one]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : R, c₀ * ((n + 1 : ℕ) : R) = 1 := ⟨_, hN.val_inv_mul⟩
  have tr1 : (1 : Mat n R).trace = ((n + 1 : ℕ) : R) := by simp [Matrix.trace_one]
  obtain ⟨s, hs⟩ : ∃ s : F.G → F.G → R, ∀ g h, s g h = c₀ * (f g h * P.x (g * h)⁻¹).trace := ⟨_, fun _ _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : WildPrime F → F.G → R, ∀ (v : WildPrime F) (g : F.G), σ v g = c₀ * (w v g * (P.x g * P.j v)⁻¹).trace :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : TamePrime F → R, ∀ v : TamePrime F, ε v = c₀ * (e v * P.x (tau v.1)⁻¹).trace := ⟨_, fun _ => rfl⟩
  have ho' : IsLiftObstruction S (Base.of P) (fun g h => s g h • P.x (g * h)) (fun v g => σ v g • (P.x g * P.j v))
      (fun v => ε v • P.x (tau v.1)) := by
    have xu : ∀ u ∈ inertiaOff F.G S.set, P.x u = 1 := hP.unr
    have key_mul : ∀ g h l : F.G, s (g * h) l + s g h = s h l + s g (h * l) := by
      intro g h l
      have H := congrArg (fun M => (M * P.x (g * h * l)⁻¹).trace) (ho.mul g h l)
      simp only [Matrix.add_mul, Matrix.trace_add] at H
      have e1 : f g h * (Base.of P).ρ l * P.x (g * h * l)⁻¹ = f g h * P.x (g * h)⁻¹ := by
        show f g h * P.x l * P.x (g * h * l)⁻¹ = _
        rw [Matrix.mul_assoc, ← mulX]; congr 2; group
      have e2 : ((Base.of P).ρ g * f h l * P.x (g * h * l)⁻¹).trace = (f h l * P.x (h * l)⁻¹).trace := by
        show (P.x g * f h l * P.x (g * h * l)⁻¹).trace = _
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← mulX]; congr 3; group
      have e3 : P.x (g * h * l)⁻¹ = P.x (g * (h * l))⁻¹ := by rw [mul_assoc]
      rw [e1, e2] at H
      rw [e3] at H
      rw [hs, hs, hs, hs, e3]
      linear_combination c₀ * H
    have key_frame : ∀ (v : WildPrime F) (g h : Dec v.1), σ v (↑g * ↑h) = σ v ↑h + σ v ↑g - s ↑g ↑h := by
      intro v g h
      have H := congrArg (fun M => (M * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace) (ho.frame v g h)
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub] at H
      have e1 : ((Base.of P).ρ ↑g * w v ↑h * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = (w v ↑h * (P.x ↑h * P.j v)⁻¹).trace := by
        show (P.x ↑g * w v ↑h * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = _
        rw [Minv, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← mulX]; congr 4; group
      have e2 : (w v ↑g * (Base.of P).cb v h * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = (w v ↑g * (P.x ↑g * P.j v)⁻¹).trace := by
        show (w v ↑g * P.c v h * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = _
        rw [Minv, Matrix.mul_assoc, ← Matrix.mul_assoc (P.c v h), cbj, Matrix.mul_assoc, ← mulX]; congr 4; group
      have e3 : (f ↑g ↑h * (Base.of P).jb v * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = (f ↑g ↑h * P.x (↑g * ↑h)⁻¹).trace := by
        show (f ↑g ↑h * P.j v * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = _
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (P.j v), jj, Matrix.one_mul]
      have e0 : (w v (↑g * ↑h) * ((P.j v)⁻¹ * P.x (↑g * ↑h)⁻¹)).trace = (w v (↑g * ↑h) * (P.x (↑g * ↑h) * P.j v)⁻¹).trace := by
        rw [Minv]
      rw [e0, e1, e2, e3] at H
      rw [hσ, hσ, hσ, hs]
      linear_combination c₀ * H
    have hXc : IsCont R P.x := hP.rep.cont
    have c1 : Continuous fun gh : F.G × F.G => (gh.1 * gh.2)⁻¹ := (continuous_fst.mul continuous_snd).inv
    have c2 : Continuous fun gh : F.G × F.G => gh.1 * gh.2 := continuous_fst.mul continuous_snd
    refine ⟨?_, fun v => ?_, fun h a u hu => ?_, fun g a u hu => ?_, fun g h l => ?_, fun v g h => ?_, fun v hv => ?_⟩
    · have hsC : IsCont R fun gh : F.G × F.G => s gh.1 gh.2 := by
        have := ((ho.cont.mul (hXc.comp c1)).map (Matrix.traceLinearMap (Fin (n + 1)) R R)).const_smul c₀
        refine this.congr fun gh => ?_
        simp [hs, smul_eq_mul]
      exact (hsC.smul (hXc.comp c2)).congr fun _ => rfl
    · have c3 : Continuous fun g : Dec v.1 => ((g : F.G))⁻¹ := continuous_subtype_val.inv
      have c4 : Continuous fun g : Dec v.1 => (g : F.G) := continuous_subtype_val
      have hσC : IsCont R fun g : Dec v.1 => σ v ↑g := by
        have := (((ho.contW v).mul ((hXc.comp c3).map (LinearMap.mulLeft R (P.j v)⁻¹))).map
          (Matrix.traceLinearMap (Fin (n + 1)) R R)).const_smul c₀
        refine this.congr fun g => ?_
        simp [hσ, Minv, smul_eq_mul]
      exact (hσC.smul ((hXc.comp c4).map (LinearMap.mulRight R (P.j v)))).congr fun _ => rfl
    · have xa : P.x (a * u * h) = P.x (a * h) := by rw [mulX, mulX, xu u hu, Matrix.mul_one, ← mulX]
      have sa : s (a * u) h = s a h := by
        rw [hs, hs, show f (a * u) h = f a h from ho.unrL h a u hu, ← xinv, ← xinv, xa]
      show s (a * u) h • P.x (a * u * h) = s a h • P.x (a * h)
      rw [sa, xa]
    · have xa : P.x (g * (a * u)) = P.x (g * a) := by rw [mulX, mulX, xu u hu, Matrix.mul_one, ← mulX]
      have sa : s g (a * u) = s g a := by
        rw [hs, hs, show f g (a * u) = f g a from ho.unrR g a u hu, ← xinv, ← xinv, xa]
      show s g (a * u) • P.x (g * (a * u)) = s g a • P.x (g * a)
      rw [sa, xa]
    · show s (g * h) l • P.x (g * h * l) + s g h • P.x (g * h) * P.x l = P.x g * (s h l • P.x (h * l)) + s g (h * l) • P.x (g * (h * l))
      rw [Matrix.smul_mul, Matrix.mul_smul, ← mulX, ← mulX, ← mul_assoc, ← add_smul, ← add_smul, key_mul g h l]
    · show σ v (↑g * ↑h) • (P.x (↑g * ↑h) * P.j v) = P.x ↑g * (σ v ↑h • (P.x ↑h * P.j v)) + σ v ↑g • (P.x ↑g * P.j v) * P.c v h -
        s ↑g ↑h • P.x (↑g * ↑h) * P.j v
      have t1 : P.x ↑g * (σ v ↑h • (P.x ↑h * P.j v)) = σ v ↑h • (P.x (↑g * ↑h) * P.j v) := by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← mulX]
      have t2 : σ v ↑g • (P.x ↑g * P.j v) * P.c v h = σ v ↑g • (P.x (↑g * ↑h) * P.j v) := by
        rw [Matrix.smul_mul, Matrix.mul_assoc, ← hP.frame v h, ← Matrix.mul_assoc, ← mulX]
      have t3 : s ↑g ↑h • P.x (↑g * ↑h) * P.j v = s ↑g ↑h • (P.x (↑g * ↑h) * P.j v) := Matrix.smul_mul _ _ _
      rw [t1, t2, t3, ← add_smul, ← sub_smul, key_frame v g h]
    · obtain ⟨m, δη, hm, h1, h2⟩ := ho.tame v hv
      obtain ⟨μ, hμ⟩ : ∃ μ : F.G → R, ∀ g, μ g = c₀ * (m g * P.x g⁻¹).trace := ⟨_, fun _ => rfl⟩
      have key_t : ∀ g h : Dec v.1, s ↑g ↑h = μ (↑g * ↑h) - μ ↑h - μ ↑g := by
        intro g h
        have H := congrArg (fun M => (M * P.x (↑g * ↑h)⁻¹).trace) (h1 g h)
        simp only [Matrix.sub_mul, Matrix.trace_sub] at H
        have e1 : ((Base.of P).ρ ↑g * m ↑h * P.x (↑g * ↑h)⁻¹).trace = (m ↑h * P.x (↑h)⁻¹).trace := by
          show (P.x ↑g * m ↑h * P.x (↑g * ↑h)⁻¹).trace = _
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← mulX]; congr 3; group
        have e2 : (m ↑g * (Base.of P).ρ ↑h * P.x (↑g * ↑h)⁻¹).trace = (m ↑g * P.x (↑g)⁻¹).trace := by
          show (m ↑g * P.x ↑h * P.x (↑g * ↑h)⁻¹).trace = _
          rw [Matrix.mul_assoc, ← mulX]; congr 3; group
        rw [e1, e2] at H
        rw [hs, hμ, hμ, hμ]
        linear_combination c₀ * H
      obtain ⟨A, hA⟩ : ∃ A, A = P.x (frob v.1) := ⟨_, rfl⟩
      obtain ⟨B, hB⟩ : ∃ B, B = A - 1 := ⟨_, rfl⟩
      have hAB : A = B + 1 := by rw [hB]; abel
      have memV : ∀ x ∈ Algebra.adjoin R {B}, x ∈ Submodule.span R (Set.range fun a : Fin (n + 1) => B ^ a.1) :=
        adjoin_mem_span B
      have hBa : B ∈ Algebra.adjoin R {B} := Algebra.subset_adjoin (Set.mem_singleton B)
      have hAa : A ∈ Algebra.adjoin R {B} := by rw [hAB]; exact add_mem hBa (one_mem _)
      have hτ : P.x (tau v.1) = 1 + ∑ i, P.η v i • B ^ i.1 := by rw [hB, hA]; exact hP.chart v
      have hτa : P.x (tau v.1) ∈ Algebra.adjoin R {B} := by
        rw [hτ]; exact add_mem (one_mem _) (sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem hBa _) _)
      obtain ⟨T, hT⟩ : ∃ T, T = (ε v + μ (tau v.1)) • P.x (tau v.1) -
          ∑ a : Fin (n + 1), P.η v a • ∑ i ∈ Finset.range a.1, B ^ i * (μ (frob v.1) • A) * B ^ (a.1 - 1 - i) :=
        ⟨_, rfl⟩
      have hTa : T ∈ Algebra.adjoin R {B} := by
        rw [hT]
        refine sub_mem (Subalgebra.smul_mem _ hτa _) (sum_mem fun a _ => Subalgebra.smul_mem _ (sum_mem fun i _ => ?_) _)
        exact mul_mem (mul_mem (pow_mem hBa _) (Subalgebra.smul_mem _ hAa _)) (pow_mem hBa _)
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (memV T hTa)
      refine ⟨fun g => μ g • P.x g, c, ?_, fun g h => ?_, ?_⟩
      · have c3 : Continuous fun g : Dec v.1 => ((g : F.G))⁻¹ := continuous_subtype_val.inv
        have c4 : Continuous fun g : Dec v.1 => (g : F.G) := continuous_subtype_val
        have hμC : IsCont R fun g : Dec v.1 => μ ↑g := by
          have := ((hm.mul (hXc.comp c3)).map (Matrix.traceLinearMap (Fin (n + 1)) R R)).const_smul c₀
          refine this.congr fun g => ?_
          simp [hμ, smul_eq_mul]
        exact (hμC.smul (hXc.comp c4)).congr fun _ => rfl
      · show s ↑g ↑h • P.x (↑g * ↑h) = μ (↑g * ↑h) • P.x (↑g * ↑h) - P.x ↑g * (μ ↑h • P.x ↑h) - μ ↑g • P.x ↑g * P.x ↑h
        rw [Matrix.mul_smul, Matrix.smul_mul, ← mulX, ← sub_smul, ← sub_smul, key_t g h]
      · show ε v • P.x (tau v.1) + μ (tau v.1) • P.x (tau v.1) - chartLin (P.x (frob v.1)) (P.η v) c (μ (frob v.1) • P.x (frob v.1)) = 0
        rw [← hA, chartLin, ← hB, hc, hT, add_smul]
        abel
  refine ⟨fun g h => s g h • P.x (g * h), fun v g => σ v g • (P.x g * P.j v), fun v => ε v • P.x (tau v.1), ho',
    ⟨s, σ, ε, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩, ho.sub ho', fun g h => ?_, fun v g => ?_, fun v => ?_⟩
  · simp only [Pi.sub_apply, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, xr, tr1,
      smul_eq_mul, hs]
    linear_combination (-(f g h * P.x (g * h)⁻¹).trace) * hc₀
  · simp only [Pi.sub_apply, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      Matrix.mul_nonsing_inv _ (Mdet v g), tr1, smul_eq_mul, hσ]
    linear_combination (-(w v ↑g * (P.x ↑g * P.j v)⁻¹).trace) * hc₀
  · simp only [Pi.sub_apply, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, xr, tr1,
      smul_eq_mul, hε]
    linear_combination (-(e v * P.x (tau v.1)⁻¹).trace) * hc₀

end ArtinAllFieldsProofs.SquareZeroLiftDefects
