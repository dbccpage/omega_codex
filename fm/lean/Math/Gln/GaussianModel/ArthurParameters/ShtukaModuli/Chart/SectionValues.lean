import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.SmoothHull
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.ConeShtuka
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.MonomialIdeals
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.UniversalGerm
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorCompletion

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Twisted RamanujanBound
variable {R' σ : Type} [CommRing R'] [Algebra 𝔊.k R'] [IsReduced R'] [Fintype σ] [DecidableEq σ] (φ : MvPolynomial σ 𝔊.k →ₐ[𝔊.k] T)

instance [Algebra.FiniteType 𝔊.k R] [IsNoetherianRing R] (a : R →ₐ[𝔊.k] T) : IsReduced (Hull a) := by
  refine Hull.isReduced a (frob 𝔊) (RingHom.IsIntegral.to_finite (fun x => ⟨_, Polynomial.monic_X_pow_sub_C x (q_pos (𝔊 := 𝔊)).ne', by simp⟩)
    (.of_comp_finiteType (f := algebraMap 𝔊.k R) ?_)) 𝔊.F₀.one_lt_q frob_apply
  rw [show (frob 𝔊).comp (algebraMap 𝔊.k R) = (algebraMap 𝔊.k R).comp (frob 𝔊) by ext; simp]
  exact (RingHom.finiteType_algebraMap.2 ‹_›).comp (.of_surjective _ fun x => by simpa using IsAlgClosed.exists_pow_nat_eq x q_pos)

theorem isNilpotent_of_points [Algebra.FiniteType 𝔊.k T] {t : T} (h : ∀ b : T →ₐ[𝔊.k] 𝔊.k, b t = 0) : IsNilpotent t :=
  have := (Ideal.isRadical_iff_quotient_reduced (nilradical T)).1 (Ideal.radical_isRadical _)
  (Ideal.Quotient.eq_zero_iff_mem (I := nilradical T)).1 (Monomials.eq_zero_of_points fun b => h (b.comp (Ideal.Quotient.mkₐ ..)))

theorem Family.le_order {d N : ℕ} (x : Family (MvPowerSeries (Fin d) 𝔊.k) 𝔖)
    (near : ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc _).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const _ γ)⁻¹ * x.frame)) {e f} (h : IsSection e f)
    (order : ∀ z : Path 𝔊.k 𝔖, N ≤ (f z.deform).order) : N ≤ (f x).order := by
  obtain ⟨y, u, ψ, p, q⟩ := x.exists_classify origin (x.at _ (x.le_ker origin)) (one_mem _) near (by simp) (N * 𝔊.q)
  have : ψ (f (x.at _ (x.le_ker origin)).deform) ∈ (RingHom.ker (origin (k := 𝔊.k))).map (Ideal.Quotient.mk _) ^ N :=
    Ideal.le_comap_pow ψ N (Ideal.pow_right_mono (ker_constantCoeff.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun j =>
      Ideal.mem_comap.2 (by rw [(p j).2.1]; exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (p j).1))))) N (Monomials.mem_pow_iff.2 (order _)))
  replace this := Ideal.pow_mem_pow this 𝔊.q
  rw [← pow_mul, ← Ideal.map_pow, q e f h, Ideal.mem_quotient_iff_mem le_rfl, Ideal.unit_mul_mem_iff_mem _ (Units.isUnit _)] at this
  have pow (i : ℕ) : (f x ^ i).order = (f x).order * i := by
    induction i with
    | zero => simpa using MvPowerSeries.order_monomial_of_ne_zero (d := (0 : Fin d →₀ ℕ)) (one_ne_zero' 𝔊.k)
    | succ i ih => simp [pow_succ, MvPowerSeries.order_mul, ih, mul_add]
  exact (ENat.mul_le_mul_right_iff (Nat.cast_ne_zero.2 (q_pos (𝔊 := 𝔊)).ne') (by simp)).1 (pow _ ▸ Monomials.mem_pow_iff.1 this)

theorem Family.exists_order [Algebra.FiniteType 𝔊.k T] (x : Family (Hull φ) 𝔖) (J : x.J ≤ Hull.J φ)
    (near : ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc _).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const _ γ)⁻¹ * x.frame)) :
    ∃ N : ℕ, ∀ e f, IsSection e f → (∀ z : Path 𝔊.k 𝔖, N ≤ (f z.deform).order) → Hull.proj φ (f x) = 0 := by
  obtain ⟨j, nil⟩ := Hull.nilpotent φ
  have basis := Hull.isPBasis φ 𝔊.p
  refine ⟨Fintype.card σ * 𝔊.p ^ j + 1, fun e f h order => ?_⟩
  obtain ⟨c, eq⟩ := (basis.pow 𝔊.k j).2 (f x)
  rw [← eq, map_sum]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [map_mul, map_pow]
  refine mul_eq_zero_of_left (pow_eq_zero_of_le (Nat.lt_pow_self 𝔊.F₀.p_prime.one_lt).le (nil.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _
    (Hull.mem_J.2 (isNilpotent_of_points fun b => basis.coeff_eq_zero (b.comp (Hull.proj φ)) (Set.mem_of_eq_of_mem eq ?_) α))) j))) _
  obtain ⟨s, taylor, const, -⟩ := basis.exists_taylor (b.comp (Hull.proj φ))
  have max := IsLocalRing.ker_eq_maximalIdeal (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card σ)) (R := 𝔊.k)) fun c => ⟨.C c, by simp⟩
  have le : x.J ≤ (RingHom.ker MvPowerSeries.constantCoeff).comap s := fun r m => (const r).trans ((Hull.mem_J.1 (J m)).map b).eq_zero
  let y := x.push s _ (RingHom.ker_isPrime _).isRadical le
  have := y.le_order (near.imp fun _ p => ⟨p.1, by simpa [y] using within_map s p.2⟩) h order
  rw [h.map s (x := x) (y := y) rfl le, ← Monomials.mem_pow_iff, max] at this
  exact Ideal.pow_right_mono (fun r m => (const r).symm.trans (max.ge m)) _ (taylor.mem_pow this)

theorem Shtuka.exists_close_pos (x : Shtuka R 𝔖) {j} (l : j ≤ w.length) : ∃ g, Close G 𝔊 (2 * (G.stride * 𝔖.radius)) (x.pos j) g := by
  obtain ⟨⟨g, p⟩, ν, q⟩ := And.intro (exists_close x.mem) (exists_close_chain_bend G w x.μ)
  have this (j) : Close G 𝔊 (G.stride * j) (x.rel j) (g * G.chain (loop R) w ν j) := by simpa [rel] using p.mul (q 0 j)
  exact ⟨_, (((this _).inv.mul (this _)).σ.mul (this _)).mono (by have := 𝔖.short l; have := 𝔖.short le_rfl; omega)⟩

theorem Path.exists_rational (z : Path 𝔊.k 𝔖) {j} (h : z.pos j ∈ G.I (𝔊.disc 𝔊.k)) : ∃ γ ∈ G.points 𝔊.F.K, (𝔊.const _ γ)⁻¹ * z.ch j ∈ G.I (𝔊.disc 𝔊.k) := by
  have : (z.ch j)⁻¹ * 𝔊.σ (z.ch j) ∈ G.I (𝔊.disc 𝔊.k) := by simpa [Shtuka.pos, eq_inv_mul_of_mul_eq z.frob, Shtuka.ch, mul_assoc] using inv_mem h
  obtain ⟨γ, m, i, p, e⟩ := (𝔊.isFrobenius 𝔊.k).exists_chamber G (mul_mem (G.map_mem_scheme _ z.scheme) (z.rel_mem j)) this
  exact ⟨γ, m, Set.mem_of_eq_of_mem (inv_mul_eq_of_eq_mul e) p⟩

namespace Side
variable (S : Side G 𝔊 w)

@[simp] theorem rescale_one (m : Gal T) : rescale S.F 1 m = m := by funext; apply SL2.ext <;> simp [scale]

theorem coords_eq_iff {m m' : Gal T} {χ} : S.coords m' = Variety.scale (S.coords m) χ ↔ S.F.tower.Same S.word.length (rescale S.F χ m) m' := by
  rw [show Variety.scale (S.coords m) χ = S.coords (rescale S.F χ m) from AlgHom.ext <| DirectSum.Decomposition.inductionOn S.F.cone.B.deg (by simp)
    (fun f => (Variety.scale_apply _ _ f.2).trans (f.2 T χ m).symm) (by simp +contextual)]
  exact ⟨fun e => S.F.model.same fun f => congr($e f).symm, fun h => AlgHom.ext fun f => (S.F.model.le f.2 T _ _ h).symm⟩

def nearHull {A : Type} [CommRing A] [Algebra 𝔊.k A] [IsNoetherianRing A] (φ : A →ₐ[𝔊.k] T) (m : Gal (Hull φ)) {l : Gal T} (e : ∀ j < S.word.length, m.map (Hull.proj φ) j = l j) (h : ∀ f ∈ S.F.cone.core, IsNilpotent (S.coords l f)) :
    S.Near (Hull φ) where
  m := m
  J := Hull.J φ
  radical _ := fun ⟨_, h⟩ => Hull.mem_J.2 (map_pow (Hull.proj φ) .. ▸ Hull.mem_J.1 h).of_pow
  core f mem := Hull.mem_J.2 (by convert h f mem; exact (map_value ..).trans (S.F.model.le f.2 T _ _ (.of_eq e)))

theorem exists_near (onto : Function.Surjective φ) {l : Gal T} (h : ∀ f ∈ S.F.cone.core, IsNilpotent (S.coords l f)) :
    ∃ x : S.Near (Hull φ), x.J = Hull.J φ ∧ x.m.map (Hull.proj φ) = l := by
  choose X e using onto
  choose m p using fun d => exists_normalise (d := d + 1) (fun i => Hull.of φ (X (l i.1 i.2.1 i.2.2))) (Hull.proj φ) (fun _ => Hull.isUnit φ) l (by simp [e])
  have this (j) := p j (Hull.proj φ) l (by simp [e]) j j.lt_succ_self
  exact ⟨S.nearHull φ (fun j => m j j) (fun j _ => this j) h, rfl, funext this⟩

def entries (m : Gal T) : MvPolynomial (Fin S.word.length × Fin 2 × Fin 2) 𝔊.k →ₐ[𝔊.k] T := MvPolynomial.aeval fun i => m i.1 i.2.1 i.2.2

theorem exists_universal : ∃ (T : Type) (_ : CommRing T) (_ : Algebra 𝔊.k T) (φ : MvPolynomial (Fin S.word.length × Fin 2 × Fin 2) 𝔊.k →ₐ[𝔊.k] T)
    (u : S.Near (Hull φ)), u.J = Hull.J φ ∧
    ∀ {R : Type} [CommRing R] [Algebra 𝔊.k R] (x : S.Near R), ∃ g : Hull φ →ₐ[𝔊.k] R, (∀ P, g (Hull.of φ P) = S.entries x.m P) ∧ u.J ≤ x.J.comap g ∧
      S.F.tower.Same S.word.length (rescale S.F 1 (u.m.map g)) x.m := by
  let π := Ideal.Quotient.mkₐ 𝔊.k (S.F.cone.core.map (S.coords (univ 𝔊.k)))
  let φ := π.comp (S.entries (univ 𝔊.k))
  have e (j : Fin S.word.length) (a b) : Hull.proj φ (Hull.of φ (.X (j, a, b))) = (univ 𝔊.k).map π j a b := by rw [Hull.proj_of]; simp [φ, entries]
  obtain ⟨m, p⟩ := exists_normalise (fun i => Hull.of φ (.X i)) (Hull.proj φ).toRingHom (fun _ => Hull.isUnit φ) ((univ 𝔊.k).map π) e
  refine ⟨_, _, _, φ, S.nearHull φ m (p _ _ e) fun f m => ⟨1, ?_⟩, rfl, fun x => ?_⟩
  · rw [pow_one, ← comp_coords]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)
  obtain ⟨g, e, le⟩ := Hull.exists_lift φ 𝔊.p x.J (S.entries x.m) fun P ⟨i, h⟩ => x.radical ⟨i, by
    have := (Ideal.map_le_iff_le_comap (K := x.J.comap (value x.m))).2 (fun f m => by simpa [coords] using x.core m)
      (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow π ..).trans h))
    simpa [entries, MvPolynomial.comp_aeval_apply] using this⟩
  exact ⟨g, e, le, by rw [S.rescale_one]; exact .of_eq (p _ _ (by simp [e, entries]))⟩

namespace Near
variable {S} [𝔖.Wide] (γ : G.points 𝔊.F.K) {e : Fin w.length → ℤ} {f : Value 𝔖} (h : IsSection e f) {x : S.Near R} {y : S.Near R'}
  {a : R →ₐ[𝔊.k] T} {b : R' →ₐ[𝔊.k] T} (nil : ∀ r ∈ x.J, IsNilpotent (a r))

include h nil in
theorem value_congr (same : ∀ j < S.word.length, y.m.map b j = x.m.map (a : R →+* T) j) : a (f (x.family 𝔖 γ)) = b (f (y.family 𝔖 γ)) := by
  obtain ⟨_, _, _, φ, u, J, all⟩ := S.exists_universal
  obtain ⟨⟨g, e, l, s⟩, g', e', l', s'⟩ := And.intro (all x) (all y)
  rw [u.value_map γ h g x l s, u.value_map γ h g' y l' s', AddChar.one_apply, AddChar.one_apply, one_mul, one_mul]
  exact congr($(Hull.hom_ext φ (a := a.comp g) (b := b.comp g') (fun _ m => nil _ (l (J.ge m))) fun i => by
    simpa [e, e', entries] using congr($(same _ i.1.2) i.2.1 i.2.2).symm) _)

include h nil in
theorem value_scale [Algebra.FiniteType 𝔊.k T] (nil' : ∀ r ∈ y.J, IsNilpotent (b r)) {χ} (eq : b.comp (S.coords y.m) = Variety.scale (a.comp (S.coords x.m)) χ) :
    b (f (y.family 𝔖 γ)) = χ (S.turn e) * a (f (x.family 𝔖 γ)) := by
  rw [comp_coords, comp_coords, coords_eq_iff] at eq
  obtain ⟨N, φ, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType 𝔊.k T›
  obtain ⟨X, J, p⟩ := S.exists_near φ onto (l := x.m.map a) fun _ m => S.comp_coords a _ ▸ nil _ (x.core m)
  replace onto : Function.Surjective (Hull.proj φ) := onto.forall.2 fun _ => ⟨_, Hull.proj_of ..⟩
  have this (t : Tˣ) : ∃ u, Units.map (Hull.proj φ : Hull φ →* T) u = t :=
    have ⟨⟨r, p⟩, s, q⟩ := And.intro (onto t) (onto t⁻¹.1)
    ⟨(isUnit_of_mul_isUnit_left (Hull.isUnit φ (r := r * s) (by simp [p, q]))).unit, Units.ext p⟩
  choose u q using fun j => this (χ.val_isUnit (Pi.single (S.rotate j) 1 : _ → ℤ)).unit
  obtain ⟨ψ, q⟩ : ∃ ψ : AddChar (Fin S.word.length → ℤ) (Hull φ), ∀ g, Hull.proj φ (ψ g) = χ g :=
    ⟨⟨fun g => (∏ j, u j ^ g (S.rotate j)).1, by simp, by simp [_root_.zpow_add, Finset.prod_mul_distrib]⟩, fun g =>
      (Units.coe_map (Hull.proj φ : Hull φ →* T) _).symm.trans (by simp only [map_prod, map_zpow, q]; exact (S.prod_rotate χ _).trans (by simp [turn, Function.comp_def]; rfl))⟩
  obtain ⟨m, same, r⟩ := lift_same onto (m := rescale S.F ψ X.m) (Tower.Same.trans (.of_eq fun j _ => by
    rw [← p]; apply SL2.ext <;> rw [Gal.map_apply] <;> simp [scale, q] <;> rfl) eq)
  let Y := S.nearHull φ m r fun _ m => S.comp_coords b _ ▸ nil' _ (y.core m)
  rw [value_congr γ h nil' (y := Y) r, value_congr γ h nil fun j _ => congrFun p j, X.value_map γ h (.id _ _) Y J.le same, map_mul, q]; rfl

variable (S 𝔖) in
theorem exists_seshadri {A : System 𝔖} {c N} (hodge : A.IsHodge S.front.length c N) : ∃ P : Set A.σ,
    (∀ z : Path 𝔊.k 𝔖, (∀ i ∈ P, A.val i z.family = 0) → ∃ γ ∈ G.points 𝔊.F.K, (𝔊.const _ γ)⁻¹ * z.ch S.front.length ∈ G.I (𝔊.disc 𝔊.k)) ∧ ∀ γ, ∃ M : ℕ,
    ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (x : S.Near R), (∀ i ∈ P, A.val i (x.family 𝔖 γ) ∈ S.F.cone.core.map (S.coords x.m) ^ N) ∧
      ∀ I : Ideal R, (∀ i ∈ P, A.val i (x.family 𝔖 γ) ∈ I) → S.F.cone.core ^ M ≤ I.comap (S.coords x.m) := hodge.seshadri.imp fun P spec => by
  refine ⟨fun z h => ?_, fun γ => ?_⟩
  · obtain ⟨g, close⟩ := z.exists_close_pos (j := S.front.length) (by have := S.lengths; omega)
    have := (Loop.maps (RingEquiv.quotientBot 𝔊.k).toRingHom).mem_group G ((spec _ z.family g ⊥ close).2 (.id _ _) (by simp) Ideal.isPrime_bot h)
    exact z.exists_rational ((close.mem_iff (by rw [mul_left_comm]; exact 𝔖.lt (by omega))).2 this)
  have pos {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (x : S.Near R) : ∃ g, Close G 𝔊 (2 * (G.stride * 𝔖.radius)) ((x.family 𝔖 γ).pos S.front.length) g ∧
      ∀ I : Ideal R, S.F.cone.core ≤ I.comap (S.coords x.m) ↔ GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk I)) g ∈ G.I (loop _) := by
    have l : S.front.length ≤ w.length := by have := S.lengths; omega
    have close := x.bases.close_chamber₂ l
    rw [show (x.family 𝔖 γ).pos S.front.length = 𝔊.σ ((x.bases.ch S.front.length)⁻¹ * x.β 𝔖) * x.bases.ch S.front.length by
      simp [Shtuka.pos, Shtuka.rel, Bases.incl_h, Bases.ch, mul_assoc, lift]]
    refine ⟨_, ((close.inv.mul (x.β_spec 𝔖).2.1).σ.mul close).mono (by have := 𝔖.short le_rfl; omega), fun I => ?_⟩
    have m := x.bases.scaled.mem l
    rw [S.rotated_chamber_eq_of_le_front_length le_rfl, ← S.lengths.2.1] at m
    generalize S.ch x.m x.p 0 * _ = g at m
    have mem {T : Type} [CommRing T] (f : R →+* T) {g} : g ∈ G.I (loop R) → GeneralLinearGroup.map (Loop.map f) g ∈ G.I (loop T) := (Loop.maps f).mem_group G
    rw [S.core_iff, map_mul _ _ g, mul_mem_cancel_left (mem _ (mem _ (g := g⁻¹ * x.p) (by simpa [mul_assoc] using inv_mem (mul_mem x.birkhoff.plus m)))),
      ← mul_mem_cancel_right (mem (Ideal.Quotient.mk I) m), ← map_mul, mul_inv_cancel_left]
  obtain ⟨_, _, _, φ, u, J, all⟩ := S.exists_universal
  obtain ⟨M, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := S.F.cone.core) (J := (Ideal.span ((A.val · (u.family 𝔖 γ)) '' P)).comap (S.coords u.m)) (by
    rw [← Ideal.comap_radical, Ideal.radical_eq_sInf, Ideal.comap_sInf]
    refine le_iInf₂ fun I ⟨le, prime⟩ => ?_
    obtain ⟨⟨g, close, iff⟩, m, _, l⟩ := And.intro (pos u) (I.exists_le_maximal prime.ne_top)
    obtain ⟨l', _⟩ := Hull.finiteType φ m
    obtain ⟨π, -⟩ := @Monomials.exists_point (Hull φ ⧸ m) 𝔊.k _ _ _ _ _ ⊥ (Ideal.bot_quotient_isMaximal_iff m |>.2 ‹_›)
    exact (iff I).2 ((spec _ _ g I close).2 (π.comp (Ideal.Quotient.mkₐ ..)) (fun r h => by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 (sup_le (J.le.trans l') l h)]) prime fun i m => le (Ideal.subset_span ⟨i, m, rfl⟩))) (IsNoetherian.noetherian _)
  refine ⟨M, fun R _ _ _ x => ⟨have ⟨g, close, iff⟩ := pos x; (spec _ _ g _ close).1 ((iff _).1 Ideal.le_comap_map), fun I h s m => ?_⟩⟩
  obtain ⟨g, -, l, same⟩ := all x
  rw [Ideal.mem_comap, ← show g (S.coords u.m s) = S.coords x.m s from (map_value ..).trans (S.F.model.le s.2 R _ _ (by simpa using same))]
  refine (Ideal.span_le (I := I.comap g)).2 (Set.image_subset_iff.2 fun i m => ?_) (le m)
  simpa [u.value_map γ (A.isSection i) g x l same] using h i m

end Near
end Side
end ArthurParameters.Carrier
