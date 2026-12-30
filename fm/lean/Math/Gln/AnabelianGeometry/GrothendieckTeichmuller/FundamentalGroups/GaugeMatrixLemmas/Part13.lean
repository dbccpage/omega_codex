import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
section
variable {Y Y' A B A' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace A']

theorem discretePathClass_congr₂ {x y x' y' : Y} (p : Path x y) (q : Path x' y') (h : ∀ s, p s = q s) :
    discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  exact congrArg discretePathClass (Path.ext (funext h))

theorem umap_ucls_path (f : C(Y, A)) {x y : Y} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

theorem discretePathClass_refl₃ (x : Y) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem discretePathClass_symm₂ {x y : Y} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl₃]

theorem profinitePathMap_of₂ (f : C(Y, A)) (g : PathGroupoidUniversalGroup Y) : profinitePathMap f (Hat.of g) = Hat.of (umap f g) := by
  rw [profinitePathMap, Hat.lift_of]; rfl

theorem exists_subgroup_path_pairs (f : C(Y, A)) (m : C(Y, B)) (y0 : Y)
    (hD : ∀ y y', m y = m y' → ∃ D : C(Y, Y), D y = y' ∧ (∀ z, f (D z) = f z) ∧
      ∀ z, m (D z) = m z) :
    ∃ Γ : Subgroup (G A × PathGroupoidUniversalGroup B), ∀ q, q ∈ Γ ↔ ∃ (y : Y) (p : Path y0 y), m y = m y0 ∧
      q = (profinitePathMap f (cls p), umap m (discretePathClass p)) := by
  let φ : PathGroupoidUniversalGroup Y →* G A × PathGroupoidUniversalGroup B := (Hat.of.comp (umap f)).prod (umap m)
  have hφ : ∀ {x y : Y} (p : Path x y), (profinitePathMap f (cls p), umap m (discretePathClass p)) = φ (discretePathClass p) :=
    fun p => Prod.ext (profinitePathMap_of₂ f _) rfl
  have hφD : ∀ D : C(Y, Y), (∀ z, f (D z) = f z) → (∀ z, m (D z) = m z) →
      ∀ {x y x' y' : Y} (p : Path x y) (q : Path x' y'), (∀ s, q s = D (p s)) →
      φ (discretePathClass q) = φ (discretePathClass p) := by
    intro D h1 h2 x y x' y' p q h
    refine Prod.ext ?_ ?_
    · change Hat.of (umap f _) = Hat.of (umap f _)
      rw [umap_ucls_path, umap_ucls_path]
      exact congrArg _ (discretePathClass_congr₂ _ _ fun s => by simp [h, h1])
    · change umap m _ = umap m _
      rw [umap_ucls_path, umap_ucls_path]
      exact discretePathClass_congr₂ _ _ fun s => by simp [h, h2]
  simp only [hφ]
  refine ⟨{ carrier := {q | ∃ (y : Y) (p : Path y0 y), m y = m y0 ∧ q = φ (discretePathClass p)}
            mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ }, fun q => Iff.rfl⟩
  · rintro _ _ ⟨y, p, hy, rfl⟩ ⟨z, q, hz, rfl⟩
    obtain ⟨D, rfl, h1, h2⟩ := hD _ _ hz.symm
    refine ⟨D y, q.trans (p.map D.continuous), (h2 _).trans hy, ?_⟩
    rw [ucls_path_trans, map_mul, hφD D h1 h2 p (p.map D.continuous) fun _ => rfl]
  · exact ⟨y0, Path.refl _, rfl, by rw [discretePathClass_refl₃, map_one]⟩
  · rintro _ ⟨y, p, hy, rfl⟩
    obtain ⟨D, h0, h1, h2⟩ := hD _ _ hy
    refine ⟨D y0, (p.symm.map D.continuous).cast h0.symm rfl, h2 _, ?_⟩
    rw [hφD D h1 h2 p.symm ((p.symm.map D.continuous).cast h0.symm rfl) fun _ => rfl, discretePathClass_symm₂,
      map_inv]

theorem qn5_core (hU : T.UBas) (hK : FiniteIndexRelationClosure) (f : C(Y, A)) (i : C(Y, Y')) (l : C(Y', B))
    (n : C(B, A')) (y0 : Y) (hi : Function.Injective i)
    (hD : ∀ y y', l (i y) = l y' → ∃ D : C(Y, Y), i (D y) = y' ∧ (∀ z, f (D z) = f z) ∧
      ∀ z, l (i (D z)) = l (i z))
    (hs : ∀ y, Set.SurjOn (umap i) (T.DiscretePathClasses y0 y) (T.DiscretePathClasses (i y0) (i y)))
    (hn : Set.InjOn (profinitePathMap n) (P (l (i y0)) (l (i y0))))
    (hl : ∀ y b (γ : Path (l y) b), ∃ (y' : Y') (p : Path y y'), ∀ s, l (p s) = γ s)
    (hf : ∀ y y', ∀ g ∈ T.DiscretePathClasses y y', umap l g = 1 → y = y' ∧ g = 1)
    (S : Set (G A × G A')) (hS : ∀ q, q ∈ S ↔ ∃ (y : Y) (p : Path y0 y), l (i y) = l (i y0) ∧
      q = (profinitePathMap f (cls p), profinitePathMap n (profinitePathMap l (profinitePathMap i (cls p))))) :
    (∃ H : Subgroup (G A × G A'), S = H) ∧ ∀ a, (a, 1) ∈ closure S →
      a ∈ closure {a | ∃ g ∈ P y0 y0, profinitePathMap i g = 1 ∧ a = profinitePathMap f g} := by
  obtain ⟨Γ, hΓ⟩ := exists_subgroup_path_pairs f (l.comp i) y0 (fun y y' h => by
    obtain ⟨D, h0, h1, h2⟩ := hD y (i y') h
    exact ⟨D, hi h0, h1, h2⟩)
  have hc : ∀ {x y : Y} (p : Path x y), umap (l.comp i) (discretePathClass p) = umap l (umap i (discretePathClass p)) :=
    fun p => by rw [umap_ucls_path, umap_ucls_path, umap_ucls_path]; rfl
  have hc' : ∀ {x y : Y} (p : Path x y),
      profinitePathMap l (profinitePathMap i (cls p)) = Hat.of (umap (l.comp i) (discretePathClass p)) :=
    fun p => by rw [hc, cls, profinitePathMap_of₂, profinitePathMap_of₂]
  have hSΓ : S = Prod.map id (profinitePathMap n) '' (Prod.map id Hat.of '' (Γ : Set (G A × PathGroupoidUniversalGroup B))) := by
    ext q
    rw [hS]
    constructor
    · rintro ⟨y, p, h, rfl⟩
      exact ⟨_, ⟨_, (hΓ _).2 ⟨y, p, h, rfl⟩, rfl⟩, by rw [hc']; rfl⟩
    · rintro ⟨_, ⟨_, k, rfl⟩, rfl⟩
      obtain ⟨y, p, h, rfl⟩ := (hΓ _).1 k
      exact ⟨y, p, h, by rw [hc']; rfl⟩
  have hin : ∀ q ∈ Γ, q.2 ∈ T.DiscretePathClasses (l (i y0)) (l (i y0)) := by
    intro q k
    obtain ⟨y, p, h, rfl⟩ := (hΓ _).1 k
    refine ⟨(p.map (l.comp i).continuous).cast rfl h.symm, ?_⟩
    simp only [umap_ucls_path]
    exact discretePathClass_congr₂ _ _ fun _ => rfl
  have hsh : Γ.map (MonoidHom.snd _ _) = T.DiscreteFundamentalGroup (l (i y0)) := by
    apply SetLike.coe_injective
    rw [(hU B).1]
    apply Set.Subset.antisymm
    · rintro _ ⟨q, h, rfl⟩
      exact hin q h
    · rintro _ ⟨γ, rfl⟩
      obtain ⟨y', p', h⟩ := hl _ _ γ
      have e : l (i y0) = l y' := by simpa using (h 1).symm
      obtain ⟨D, rfl, -, -⟩ := hD _ _ e
      obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hs (D y0) ⟨p', rfl⟩
      refine ⟨_, (hΓ _).2 ⟨_, p, e.symm, rfl⟩, ?_⟩
      change umap (l.comp i) (discretePathClass p) = _
      rw [hc, hp, umap_ucls_path]
      exact discretePathClass_congr₂ _ _ h
  refine ⟨⟨Γ.map ((MonoidHom.id _).prodMap ((profinitePathMap n).toMonoidHom.comp Hat.of)), ?_⟩, ?_⟩
  · rw [hSΓ, Set.image_image]; rfl
  intro a ha
  have hcont : Continuous (Prod.map id (profinitePathMap n) : G A × G B → G A × G A') :=
    continuous_id.prodMap (profinitePathMap n).continuous
  rw [hSΓ, hcont.isClosedMap.closure_image_eq_of_continuous hcont] at ha
  obtain ⟨⟨a', b⟩, hb, e⟩ := ha
  obtain ⟨rfl, e2⟩ : a' = a ∧ profinitePathMap n b = 1 := Prod.ext_iff.1 e
  have hbP : b ∈ P (l (i y0)) (l (i y0)) := by
    refine closure_minimal (t := Prod.snd ⁻¹' P (l (i y0)) (l (i y0))) ?_
      ((P.closed _ _).preimage continuous_snd) hb
    rintro _ ⟨q, h, rfl⟩
    obtain ⟨γ, e⟩ := hin q h
    change Hat.of q.2 ∈ P _ _
    rw [← e]; exact cls_mem γ
  obtain rfl : b = 1 := hn hbP (P.one _) (by rw [e2, map_one])
  refine closure_mono ?_ (hK (G A) B (l (i y0)) Γ hsh.le (by rw [hsh]; simp) a' hb)
  intro c h
  obtain ⟨y, p, h, e⟩ := (hΓ _).1 h
  obtain ⟨rfl, e2⟩ : c = profinitePathMap f (cls p) ∧ 1 = umap (l.comp i) (discretePathClass p) := Prod.ext_iff.1 e
  obtain ⟨h1, h2⟩ := hf (i y0) (i y) (umap i (discretePathClass p)) ⟨_, (umap_ucls_path i p).symm⟩ (by rw [← hc, ← e2])
  obtain rfl := hi h1
  exact ⟨cls p, cls_mem p, by rw [cls, profinitePathMap_of₂, h2, map_one], rfl⟩
end

theorem dvd_of_profinite_dvd (L : ℕ) (n : ℤ) (h : (L : ProfiniteIntegerRing₂) ∣ (n : ProfiniteIntegerRing₂)) : (L : ℤ) ∣ n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  rw [← Int.natCast_dvd]
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := h
  have h1 : (n : ℤ_[p]) = (L : ℤ_[p]) * c ⟨p, hp⟩ := congrFun hc ⟨p, hp⟩
  have h2 : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) := by
    rw [h1]
    refine Dvd.dvd.mul_right ?_ _
    exact_mod_cast Nat.cast_dvd_cast (α := ℤ_[p]) hk
  exact_mod_cast (PadicInt.pow_p_dvd_int_iff k n).1 h2

theorem lattice_one_iff_exists_intVector (v : V) : Lat 1 v ↔ ∃ q, v = rv q := by
  constructor
  · intro h
    choose q hq using h
    exact ⟨q, funext fun k => by simpa [rv] using hq k⟩
  · rintro ⟨q, rfl⟩ k
    exact ⟨q k, by simp [rv]⟩

theorem lattice_two_sub_or_add_iff (v w : V) : (Lat 2 (v - w) ∨ Lat 2 (v + w)) ↔
    ∃ (s : ℤˣ) (t : Fin 2 → ℤ), v = ((s : ℤ) : ℝ) • w + (2 : ℝ) • rv t := by
  constructor
  · rintro (h | h)
    · choose q hq using h
      refine ⟨1, q, funext fun k => ?_⟩
      have := hq k
      simp [rv] at this ⊢
      linarith
    · choose q hq using h
      refine ⟨-1, q, funext fun k => ?_⟩
      have := hq k
      simp [rv] at this ⊢
      linarith
  · rintro ⟨s, t, rfl⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact .inl fun k => ⟨t k, by simp [rv]⟩
    · exact .inr fun k => ⟨t k, by simp [rv]⟩

theorem lattice_two_neg {v : V} (h : Lat 2 v) : Lat 2 (-v) := fun k => by
  obtain ⟨m, e⟩ := h k
  exact ⟨-m, by simp [e]⟩

theorem not_pole_of_not_lattice {v : V} (h : ¬ Lat 1 v) : ¬ Pole v := fun c => h fun k => by
  obtain ⟨m, e⟩ := c k
  fin_cases k
  · exact ⟨2 * m, by simpa using e⟩
  · refine ⟨2 * m + 1, ?_⟩
    simp at e ⊢
    linarith

variable {K : Type}
def admissiblePlace (x : X K) (u : K) (v : V) : Prop := (∀ q, v ≠ rv q) ∧ ∀ j ≠ u, ∀ (s : ℤˣ) (t : Fin 2 → ℤ),
  v ≠ ((s : ℤ) : ℝ) • x.1.2 j + (2 : ℝ) • rv t

theorem admissiblePlace_fibre {x : X K} {u : K} (y : MovingPointFibre x u) : admissiblePlace x u (y.1.1.2 u) := by
  refine ⟨fun q h => y.1.2.1 u ((lattice_one_iff_exists_intVector _).2 ⟨q, h⟩), fun j hj s t h => ?_⟩
  rw [← y.2.2 j hj] at h
  exact ((lattice_two_sub_or_add_iff _ _).2 ⟨s, t, h⟩).elim (y.1.2.2 u j hj.symm).1 (y.1.2.2 u j hj.symm).2

theorem ok_update_of_admissiblePlace {x : X K} {u : K} {v : V} (h : admissiblePlace x u v) : IsAdmissibleTuple (Function.update x.1.2 u v) := by
  have h2 : ∀ j ≠ u, ¬ Lat 2 (v - x.1.2 j) ∧ ¬ Lat 2 (v + x.1.2 j) := fun j hj => by
    rw [← not_or, lattice_two_sub_or_add_iff]
    rintro ⟨s, t, e⟩
    exact h.2 j hj s t e
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = u
    · subst hi
      rw [Function.update_self, lattice_one_iff_exists_intVector]
      rintro ⟨q, e⟩
      exact h.1 q e
    · rw [Function.update_of_ne hi]; exact x.2.1 i
  · by_cases hi : i = u
    · subst hi
      rw [Function.update_self, Function.update_of_ne hij.symm]
      exact h2 j hij.symm
    · rw [Function.update_of_ne hi]
      by_cases hj : j = u
      · subst hj
        rw [Function.update_self]
        exact ⟨fun c => (h2 i hi).1 (by simpa using lattice_two_neg c), fun c => (h2 i hi).2 (by rwa [add_comm])⟩
      · rw [Function.update_of_ne hj]; exact x.2.2 i j hij

def fibrePointOfAdmissible {x : X K} {u : K} (v : V) (h : admissiblePlace x u v) : MovingPointFibre x u :=
  ⟨⟨(x.1.1, Function.update x.1.2 u v), ok_update_of_admissiblePlace h⟩, rfl, fun _ hi => Function.update_of_ne hi _ _⟩

theorem fibrePointOfAdmissible_coord {x : X K} {u : K} (v : V) (h : admissiblePlace x u v) : (fibrePointOfAdmissible v h).1.1.2 u = v :=
  by simp [fibrePointOfAdmissible]

theorem fb_eq_update {x : X K} {u : K} (y z : MovingPointFibre x u) :
    z.1.1.2 = Function.update y.1.1.2 u (z.1.1.2 u) := by
  funext i
  by_cases hi : i = u
  · subst hi; rw [Function.update_self]
  · rw [Function.update_of_ne hi, y.2.2 i hi, z.2.2 i hi]

theorem fibre_ext_coord {x : X K} {u : K} {y z : MovingPointFibre x u} (h : y.1.1.2 u = z.1.1.2 u) : y = z := by
  refine Subtype.ext (Subtype.ext (Prod.ext (y.2.1.trans z.2.1.symm) ?_))
  rw [fb_eq_update y y, fb_eq_update y z, h]

theorem exists_fibre_deckMap (x : X K) (u : K) (s : ℤˣ) (t : Fin 2 → ℤ) : ∃ D : C(MovingPointFibre x u, MovingPointFibre x u),
    ∀ y, (D y).1.1.2 u = ((s : ℤ) : ℝ) • y.1.1.2 u + (2 : ℝ) • rv t := by
  have hs : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h : ∀ y : MovingPointFibre x u, admissiblePlace x u (((s : ℤ) : ℝ) • y.1.1.2 u + (2 : ℝ) • rv t) := fun y => by
    refine ⟨fun q e => (admissiblePlace_fibre y).1 (fun k => s * (q k - 2 * t k)) (funext fun k => ?_),
      fun j hj s' t' e => (admissiblePlace_fibre y).2 j hj (s * s') (fun k => s * (t' k - t k)) (funext fun k => ?_)⟩
    all_goals
      have := congrFun e k
      simp only [rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Units.val_mul] at this ⊢
      push_cast
      linear_combination ((s : ℤ) : ℝ) * this - y.1.1.2 u k * hs
  refine ⟨⟨fun y => fibrePointOfAdmissible _ (h y), ?_⟩, fun y => fibrePointOfAdmissible_coord _ (h y)⟩
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk ?_) _) _
  exact continuous_const.update u (by fun_prop)

theorem exists_fibre_divisionMap {L : ℕ} {x x' : X K} (u : K) (h : Sc L x x') : ∃ i : C(MovingPointFibre x u, MovingPointFibre x' u),
    ∀ y, Sc L y.1 (i y).1 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast h.1.pos.ne'
  have e : ∀ A : K → V, (L : ℝ) • (L : ℝ)⁻¹ • A = A := fun A => smul_inv_smul₀ hL A
  refine ⟨⟨fun y => ⟨⟨(y.1.1.1, (L : ℝ)⁻¹ • y.1.1.2), Ok_of_natCast_smul L (by rw [e]; exact y.1.2)⟩,
    y.2.1.trans h.2.1, fun j hj => ?_⟩, ?_⟩, fun y => ⟨h.1, rfl, (e _).symm⟩⟩
  · change (L : ℝ)⁻¹ • y.1.1.2 j = _
    rw [y.2.2 j hj, h.2.2]
    exact inv_smul_smul₀ hL _
  · exact Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _

theorem coordValue_eq_of_valueMap_eq (e : El) [Finite K] {x : X K} {u : K} {y z : MovingPointFibre x u}
    (h : e.Wm K y.1 = e.Wm K z.1) : e.W x.1.1 (y.1.1.2 u) = e.W x.1.1 (z.1.1.2 u) := by
  obtain ⟨a, ha, ea⟩ := e.cov.rep K y.1
  obtain ⟨b, hb, eb⟩ := e.cov.rep K z.1
  rw [ea, eb] at h
  obtain ⟨c, d, -, hcd⟩ := Quotient.exact h
  have hne : a.1 (.inl 0) ≠ a.1 (.inl 1) := a.2.ne (by simp)
  have h0 := hcd (.inl 0)
  have h1 := hcd (.inl 1)
  have h2 := hcd (.inr u)
  simp only [ha, hb, Sum.elim_inl, Sum.elim_inr, y.2.1, z.2.1] at h0 h1 h2 hne
  have hc : c = 1 := by
    have : (c - 1) * (e.W x.1.1 (ep 0) - e.W x.1.1 (ep 1)) = 0 := by linear_combination h1 - h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne))
  subst hc
  linear_combination h0 - h2

theorem coordValue_eq_iff_signedTranslate (e : El) {x : X K} {u : K} (y z : MovingPointFibre x u) :
    e.W x.1.1 (y.1.1.2 u) = e.W x.1.1 (z.1.1.2 u) ↔ ∃ (s : ℤˣ) (t : Fin 2 → ℤ),
      y.1.1.2 u = ((s : ℤ) : ℝ) • z.1.1.2 u + (2 : ℝ) • rv t := by
  rw [e.pillowcaseCoordinate₂.eq_iff _ _ _ (not_pole_of_not_lattice (y.1.2.1 u)) (not_pole_of_not_lattice (z.1.2.1 u)), lattice_two_sub_or_add_iff]

theorem eq_of_zz_I_eq {v w : V} (h : zz Complex.I v = zz Complex.I w) : v = w := by
  have h0 := congrArg Complex.im h
  have h1 := congrArg Complex.re h
  simp [zz] at h0 h1
  funext k
  fin_cases k
  · exact h0
  · exact h1

theorem periodCoord_I_sub_eq (v w : V) : zz Complex.I (v - w) = zz Complex.I v - zz Complex.I w := by
  simp only [zz, Pi.sub_apply]; push_cast; ring

theorem periodCoord_I_add_rot_sub (s : ℝ) (q v : V) : zz Complex.I (q + rot ((2 : ℕ) * Real.pi * s) (v - q)) =
    zz Complex.I q + unitCirclePoint₂ s * (zz Complex.I v - zz Complex.I q) := by
  have : unitCirclePoint₂ s = Real.cos ((2 : ℕ) * Real.pi * s) + Real.sin ((2 : ℕ) * Real.pi * s) * Complex.I := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, unitCirclePoint₂]
    congr 1; push_cast; ring
  rw [this]
  simp only [zz, rot, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize Real.cos _ = c
  generalize Real.sin _ = d
  push_cast
  linear_combination (-(d : ℂ) * (v 0 - q 0)) * Complex.I_mul_I

theorem meridian_two_of_fibre_circle (e : El) [Finite K] {x : X K} {u : K} (q : V) (w : MovingPointFibre x u) (γ : Path w w)
    (t : Path (fb0 x u) w)
    (h1 : ∀ z, z ≠ zz Complex.I q → ‖z - zz Complex.I q‖ ≤ ‖zz Complex.I (w.1.1.2 u) - zz Complex.I q‖ →
      z ∈ Set.range fun y : MovingPointFibre x u => zz Complex.I (y.1.1.2 u))
    (h2 : ∀ s, zz Complex.I ((γ s).1.1.2 u) =
      zz Complex.I q + unitCirclePoint₂ s * (zz Complex.I (w.1.1.2 u) - zz Complex.I q)) :
    e.IsMeridian 2 u q x (e.w (profinitePathMap (fb x u) ((cls t)⁻¹ * cls γ * cls t))) := by
  refine ⟨w, t, e.w (profinitePathMap (fb x u) (cls γ)), ⟨fun v hv hn => ?_,
    (fb x u).comp γ.toContinuousMap, fun s => ⟨(γ s).2.1.trans w.2.1.symm, ?_⟩, ?_⟩, ?_⟩
  · rw [periodCoord_I_sub_eq, periodCoord_I_sub_eq] at hn
    obtain ⟨y, hy⟩ := h1 _ (fun c => hv (eq_of_zz_I_eq c)) hn
    rw [← eq_of_zz_I_eq hy, ← fb_eq_update w y]
    exact y.1.2
  · rw [← eq_of_zz_I_eq ((h2 s).trans (periodCoord_I_add_rot_sub s q _).symm)]
    exact fb_eq_update w (γ s)
  · rw [gmap_cls_eq_cls_map]
    exact congrArg e.w (cls_congr _ _ fun _ => rfl)
  · simp only [El.w, map_mul, map_inv]

theorem exists_intVector_eq_smul_of_divisible {L : ℕ} {t : Fin 2 → ℤ} (h : IsDivisibleVector L (zv t)) : ∃ t', rv t = (L : ℝ) • rv t' := by
  choose t' ht using fun k => dvd_of_profinite_dvd L (t k) (h k)
  exact ⟨t', funext fun k => by simp [rv, ht k]⟩

theorem meridian_mem_of_not_admissiblePlace (hC1 : C1) (hQN1 : TwistNameFact1) (e : El) [Finite K] {L : ℕ} {x x' : X K} {u : K}
    (h : Sc L x x') {v : V} (h1 : admissiblePlace x' u v) (h2 : ¬ admissiblePlace x u ((L : ℝ) • v)) {m}
    (hm : e.IsMeridian 2 u ((L : ℝ) • v) x m) : m ∈ e.FalseMeridians L x u := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast h.1.pos.ne'
  rw [admissiblePlace, not_and_or] at h2
  push Not at h2
  rcases h2 with ⟨q, hq⟩ | ⟨j, hj, s, t, ht⟩
  · rw [hq] at hm
    obtain ⟨⟨w, hw⟩, -, c3, c4⟩ := hC1 e K x u q
    obtain ⟨m', hm', rfl⟩ := c4 m hm
    refine .inl ⟨w, m', _, c3 m' w hm' hw, fun c => ?_, rfl⟩
    obtain ⟨q', e'⟩ := exists_intVector_eq_smul_of_divisible c
    exact h1.1 q' (smul_right_injective V hL (hq.trans e'))
  · rw [ht] at hm
    refine .inr ⟨j, s, _, hQN1 e K x u j s t m hj hm, fun c => ?_⟩
    obtain ⟨t', e'⟩ := exists_intVector_eq_smul_of_divisible c
    refine h1.2 j hj s t' (smul_right_injective V hL ?_)
    change (L : ℝ) • v = (L : ℝ) • _
    rw [ht, e', h.2.2, Pi.smul_apply]
    module

theorem isPointPushingLoop_of_mem (l : BaseFacts) (e : El) [Finite K] {L : ℕ} {x : X K} {u : K} {m}
    (hm : m ∈ e.FalseMeridians L x u) : IsPointPushingLoop (e.Wm K x) (.inr u) m := by
  suffices c : m ∈ PadicSections.GrothendieckTeichmullerTheory.PointPushingSubgroup (.inr u) (e.Wm K x) from
    ⟨(Subgroup.mem_inf.1 c).1, MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 c).2⟩
  rcases hm with ⟨w, m, q, ⟨hw, hm, -⟩, -, rfl⟩ | ⟨j, s, t, ⟨hj, hm, -⟩, -⟩
  · have : m ∈ PadicSections.GrothendieckTeichmullerTheory.PointPushingSubgroup (.inr u) (e.Wm K x) := by
      rcases hw with rfl | ⟨k, rfl⟩
      · exact ((l.p3.cu (Fin 3 ⊕ K) (e.Wm K x) (Sum.inr u) none (by simp)).1 m
          (by simpa only [cuspCondition₂, IsPairTwist, Option.elim] using hm)).1
      · exact ((l.p3.cu (Fin 3 ⊕ K) (e.Wm K x) (Sum.inr u) (some (Sum.inl k)) (by simp)).1 m
          (by simpa only [cuspCondition₂, IsPairTwist, Option.elim] using hm)).1
    exact mul_mem this this
  · exact ((l.p3.cu (Fin 3 ⊕ K) (e.Wm K x) (Sum.inr u) (some (Sum.inr j)) (by simpa using hj)).1 m
          (by simpa only [cuspCondition₂, IsPairTwist, Option.elim] using hm)).1

theorem qn5_of_ql1_qn3_finiteIndexRelationClosure (l : BaseFacts) (hQL1 : DivisionFact1) (hQN3 : TwistNameFact3) (hK1 : K1) (hDF : DiscreteSetFilling) (hKRF : FiniteIndexRelationClosure) (hC1 : C1)
    (hQN1 : TwistNameFact1) : TwistNameFact5 := by
  intro e K _ L x x' u y h
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast h.1.pos.ne'
  have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast h.1.pos.ne'
  obtain ⟨i, hi⟩ := exists_fibre_divisionMap u h
  have hiu : ∀ z, z.1.1.2 u = (L : ℝ) • (i z).1.1.2 u := fun z => congrFun (hi z).2.2 u
  have hun : ∀ (z : MovingPointFibre x u) (z' : MovingPointFibre x' u), Sc L z.1 z'.1 → i z = z' := fun z z' c =>
    fibre_ext_coord (smul_right_injective V hL ((hiu z).symm.trans (congrFun c.2.2 u)))
  have h0 : i (fb0 x u) = fb0 x' u := hun _ _ h
  have hinj : Function.Injective i := fun a b c => fibre_ext_coord (by rw [hiu, hiu, c])
  obtain ⟨em, dis, a, m, n, -, hm, hn, -⟩ := hK1 e K x u
  obtain ⟨em', -, a', m', n', -, hm', hn', bij, lif, fai⟩ := hK1 e K x' u
  have hz : ∀ v, zz Complex.I ((L : ℝ) • v) = L * zz Complex.I v := fun v => by
    simp only [zz, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  obtain ⟨-, df⟩ := hDF _ _ _ (fun z : MovingPointFibre x' u => (L : ℂ) * zz Complex.I (z.1.1.2 u)) i em
    ((Homeomorph.mulLeft₀ (L : ℂ) hLc).isEmbedding.comp em') (fun z => by rw [hiu z, hz]) dis
  obtain ⟨sur, ker⟩ := df (fb0 x u)
  have hw : ∀ g, profinitePathMap ((e.Wm K).comp (fb x u)) g = e.w (profinitePathMap (fb x u) g) := fun g => profinitePathMap_comp _ _ g
  have hw' : ∀ g, profinitePathMap n' (profinitePathMap m' g) = e.w (profinitePathMap (fb x' u) g) := fun g => by
    rw [← profinitePathMap_comp, hn', profinitePathMap_comp]; rfl
  have hD : ∀ z z', m' (i z) = m' z' → ∃ D : C(MovingPointFibre x u, MovingPointFibre x u), i (D z) = z' ∧
      (∀ r, ((e.Wm K).comp (fb x u)) (D r) = ((e.Wm K).comp (fb x u)) r) ∧
      ∀ r, m' (i (D r)) = m' (i r) := by
    intro z z' c
    have c' := congrArg Subtype.val c.symm
    rw [hm', hm', coordValue_eq_iff_signedTranslate] at c'
    obtain ⟨s, t, c'⟩ := c'
    obtain ⟨D, hD⟩ := exists_fibre_deckMap x u s fun k => L * t k
    have hD' : ∀ r, (i (D r)).1.1.2 u = ((s : ℤ) : ℝ) • (i r).1.1.2 u + (2 : ℝ) • rv t := fun r => by
      refine smul_right_injective V hL ?_
      change (L : ℝ) • _ = (L : ℝ) • _
      rw [← hiu, hD, hiu r]
      funext k
      simp only [rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    refine ⟨D, fibre_ext_coord ((hD' z).trans c'.symm), fun r => ?_, fun r => Subtype.ext ?_⟩
    · rw [← hn]
      refine congrArg n (Subtype.ext ?_)
      rw [hm, hm, coordValue_eq_iff_signedTranslate]
      exact ⟨_, _, hD r⟩
    · rw [hm', hm', coordValue_eq_iff_signedTranslate]
      exact ⟨_, _, hD' r⟩
  have hq := hQL1 e K L x x' u h
  generalize hS : {q | ∃ (y : MovingPointFibre x u) (y' : MovingPointFibre x' u) (p : Path (fb0 x u) y) (p' : Path (fb0 x' u) y'),
      (∀ s, Sc L (p s).1 (p' s).1) ∧ e.Wm K y'.1 = e.Wm K x' ∧
      q = (e.w (profinitePathMap (fb x u) (cls p)), e.w (profinitePathMap (fb x' u) (cls p')))} = S at hq
  obtain ⟨⟨H, rfl⟩, core⟩ := qn5_core l.ta.hUBas hKRF _ i m' n' (fb0 x u) hinj hD sur
    (bij _).injOn lif fai S (fun q => by
      rw [← hS]
      simp only [hw, hw', h0]
      constructor
      · rintro ⟨z, z', p, p', c, d, rfl⟩
        have e1 : i z = z' := hun _ _ (by simpa using c 1)
        refine ⟨z, p, Subtype.ext ?_, ?_⟩
        · rw [e1, hm', hm']
          exact coordValue_eq_of_valueMap_eq e (z := fb0 x' u) d
        · rw [gmap_cls_eq_cls_map i, cls_congr (p.map i.continuous) p' fun s => hun _ _ (c s)]
      · rintro ⟨z, p, d, rfl⟩
        refine ⟨z, i z, p, (p.map i.continuous).cast h0.symm rfl, fun s => hi _, ?_, ?_⟩
        · exact (DFunLike.congr_fun hn' (i z)).symm.trans
            ((congrArg n' d).trans (DFunLike.congr_fun hn' (fb0 x' u)))
        · rw [cls_cast, gmap_cls_eq_cls_map i])
  have hcl : IsClosed (cl (e.FalseMeridians L x u) : Set (G (MM K))) := Subgroup.isClosed_topologicalClosure _
  have key : ∀ y, (IsPointPushingLoop (e.Wm K x) (.inr u) y ∧ (y, 1) ∈ e.DivisionRelation L x x') ↔
      (y, 1) ∈ H.topologicalClosure := fun y =>
    and_comm.trans (Set.ext_iff.1 hq (y, 1))
  rw [key]
  constructor
  · intro hy
    refine closure_minimal ?_ hcl (core y hy)
    rintro _ ⟨g, hg, g1, rfl⟩
    refine ker ((cl (e.FalseMeridians L x u)).comap (profinitePathMap ((e.Wm K).comp (fb x u))).toMonoidHom)
      (hcl.preimage (profinitePathMap _).continuous) ?_ g hg g1
    rintro _ ⟨z', rfl⟩ hout w γ t c1 c2
    simp only [← hz] at hout c1 c2
    change profinitePathMap ((e.Wm K).comp (fb x u)) _ ∈ cl _
    rw [hw]
    refine Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)
    exact meridian_mem_of_not_admissiblePlace hC1 hQN1 e h (admissiblePlace_fibre z') (fun c => hout ⟨fibrePointOfAdmissible _ c, by simp only [fibrePointOfAdmissible_coord]⟩)
      (meridian_two_of_fibre_circle e _ w γ t c1 c2)
  · intro hy
    refine Subgroup.topologicalClosure_minimal _
      (t := H.topologicalClosure.comap (MonoidHom.inl (G (MM K)) (G (MM K)))) ?_
      (by exact H.isClosed_topologicalClosure.preimage (Continuous.prodMk_left 1)) hy
    rw [Subgroup.closure_le]
    intro r hr
    exact (key r).1 ⟨isPointPushingLoop_of_mem l e hr, (hQN3 e K L x x' u r h).2.2 hr⟩
end PadicSections.GrothendieckTeichmullerTheory.R
