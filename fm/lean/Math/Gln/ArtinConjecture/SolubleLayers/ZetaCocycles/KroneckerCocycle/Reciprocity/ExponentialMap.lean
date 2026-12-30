import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.ConjugateTaylorSeries
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.ThetaNullstellensatz
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic
noncomputable section
open Matrix Filter Topology
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Recip
variable {s : ℂ ≃+* ℂ} {J J' : Type} [Fintype J] [Fintype J'] {L : Submodule ℤ (J → ℂ)} {L' : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ}
  {f g θ θ₀ : (J → ℂ) → ℂ} {x y z v w : J → ℂ} {c d : ℂ}

theorem pair_mem (h : f ∈ theta L H) (h' : g ∈ theta L H) (y) : (fun z => f (z + y) * g (z - y)) ∈ theta L (2 • H) := by
  refine Variety.mem_theta_iff.2 ⟨fun z => ((h.1 _).comp (analyticAt_id.add analyticAt_const)).mul
    ((h'.1 _).comp (analyticAt_id.sub analyticAt_const)), fun a ha z => ?_⟩
  rw [add_right_comm, add_sub_right_comm, theta_add_period h ha, theta_add_period h' ha, mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; simp only [sub_eq_add_neg, herm_nsmul, herm_add_left, herm_neg_left]; push_cast; ring

theorem neg_mem_theta (h : f ∈ theta L H) : (fun z => f (-z)) ∈ theta L H :=
  Variety.mem_theta_iff.2 ⟨fun z => (h.1 _).comp analyticAt_id.neg, fun a ha z => by
    rw [neg_add, theta_add_period h (neg_mem ha)]; simp⟩

theorem nsmul_mem_theta (h : f ∈ theta L H) (m : ℕ) : (fun z => f ((m : ℂ) • z)) ∈ theta L ((m * m) • H) :=
  Variety.mem_theta_iff.2 ⟨fun z => (h.1 _).comp (by fun_prop), fun a ha z => by
    simp only [Nat.cast_smul_eq_nsmul, smul_add, theta_add_period h (nsmul_mem ha m), herm_nsmul, herm_nsmul_left,
      herm_nsmul_right, Nat.cast_mul, mul_assoc]⟩

theorem exists_one (h : IsPol L H) (z) : ∃ θ ∈ theta L H, θ z = 1 := by simpa using Variety.exists_one h 1 z

variable (L H) in
structure IsVeryAmpleNormallyGenerated : Prop where
  four : ∃ H₀, IsPol L H₀ ∧ H = 4 • H₀
  gen : ∀ j : ℕ, theta L (j • H) ≤ theta L H ^ j

theorem IsVeryAmpleNormallyGenerated.pol (h : IsVeryAmpleNormallyGenerated L H) : IsPol L H := by obtain ⟨_, k, rfl⟩ := h.four; exact k.nsmul (by simp)

theorem IsVeryAmpleNormallyGenerated.separate (h : IsVeryAmpleNormallyGenerated L H) (hz : z - w ∉ L) : ∃ θ ∈ theta L H, θ z ≠ 0 ∧ θ w = 0 := by
  obtain ⟨_, k, rfl⟩ := h.four; exact k.separate hz

theorem IsVeryAmpleNormallyGenerated.tangent (h : IsVeryAmpleNormallyGenerated L H) (j : J) : ∃ θ ∈ theta L H, θ 0 = 0 ∧ fderiv ℂ θ 0 = ContinuousLinearMap.proj j := by
  obtain ⟨_, k, rfl⟩ := h.four; exact k.tangent _ _

theorem gen_nsmul (h : ∀ j : ℕ, theta L (j • H) ≤ theta L H ^ j) (m j : ℕ) : theta L (j • m • H) ≤ theta L (m • H) ^ j := by
  rw [smul_smul]; refine (h _).trans ?_
  rw [pow_mul']; refine pow_le_pow_left' ?_ _
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact Submodule.one_le.2 one_mem_theta
  | succ m ih => rw [pow_succ, succ_nsmul]; exact Submodule.mul_le.2 fun a ha b hb => mul_mem_theta (ih ha) hb

theorem IsVeryAmpleNormallyGenerated.nsmul (h : IsVeryAmpleNormallyGenerated L H) {m : ℕ} (hm : m ≠ 0) : IsVeryAmpleNormallyGenerated L (m • H) :=
  ⟨by obtain ⟨_, k, rfl⟩ := h.four; exact ⟨_, k.nsmul hm, smul_comm _ _ _⟩, gen_nsmul h.gen m⟩

theorem exists_isVeryAmpleNormallyGenerated_nsmul (h : IsPol L H) : ∃ m : ℕ, m ≠ 0 ∧ IsVeryAmpleNormallyGenerated L (m • H) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := Variety.exists_emb h
  refine ⟨4 * N, by omega, ?_⟩
  rw [← smul_smul]
  refine ⟨⟨_, h.nsmul hN, rfl⟩, gen_nsmul (fun j f hf => ?_) 4⟩
  obtain ⟨P, hP, eq⟩ := e.gen j f hf
  have : f ∈ (MvPolynomial.homogeneousSubmodule _ ℂ j).map (MvPolynomial.aeval e.θ).toLinearMap :=
    ⟨P, hP, funext fun v => by rw [eq]; simpa using MvPolynomial.comp_aeval_apply e.θ (Pi.evalAlgHom ℂ (fun _ => ℂ) v) P⟩
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X] at this
  exact pow_le_pow_left' ((Submodule.map_span_le _ _ _).2 (by rintro _ ⟨i, rfl⟩; simpa using e.mem i)) j this

theorem IsVeryAmpleNormallyGenerated.induction (h : IsVeryAmpleNormallyGenerated L H) (P : ℕ → ((J → ℂ) → ℂ) → Prop) (const : ∀ c, P 0 (algebraMap ℂ _ c))
    (add : ∀ j f g, P j f → P j g → P j (f + g)) (mul : ∀ θ ∈ theta L H, ∀ j f, P j f → P (j + 1) (θ * f)) (j : ℕ) :
    ∀ f ∈ theta L (j • H), P j f := fun _ hf =>
  Submodule.pow_induction_on_left' _ (C := fun j f _ => P j f) const (fun f g j _ _ => add j f g)
    (fun θ hθ j f _ => mul θ hθ j f) (h.gen j hf)

theorem IsVeryAmpleNormallyGenerated.nice (h : IsVeryAmpleNormallyGenerated L H) (s) (hf : f ∈ theta L H) : Nice s f := by
  obtain ⟨B, hB⟩ := Module.Finite.iff_fg.1 h.pol.finite
  have m : ∀ f ∈ B, f ∈ theta L H := fun f hf => hB ▸ Submodule.subset_span hf
  have a : ∀ f ∈ theta L H, f ∈ Algebra.adjoin ℂ (B : Set ((J → ℂ) → ℂ)) := fun f hf => Algebra.span_le_adjoin ℂ _ (hB.ge hf)
  exact nice_of_mem_adjoin_of_duplication s B (fun f hf => (m f hf).1) (fun f hf => h.induction (fun _ f => f ∈ Algebra.adjoin ℂ _)
    (Subalgebra.algebraMap_mem _) (fun _ _ _ => add_mem) (fun θ hθ _ _ => mul_mem (a θ hθ)) _ _ (nsmul_mem_theta (m f hf) 2))
    (a f hf) hf.1

theorem IsVeryAmpleNormallyGenerated.ok (h : IsVeryAmpleNormallyGenerated L H) {j : ℕ} (hf : f ∈ theta L (j • H)) : f ∈ ok s :=
  h.induction (fun _ f => f ∈ Recip.ok s) (Subalgebra.algebraMap_mem _) (fun _ _ _ => add_mem)
    (fun _ hθ _ _ => mul_mem (h.nice s hθ).ok) j f hf

theorem mem_ok_of_mem_theta (h : IsPol L H) (hf : f ∈ theta L H) : f ∈ ok s := by
  obtain ⟨m, hm, a⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
  have := comp_linearMap_mem_conjugable (a.ok (s := s) (j := m) (smul_smul m m H ▸ nsmul_mem_theta hf m)) (LinearMap.lsmul ℂ (J → ℂ) (m : ℂ)⁻¹)
  convert this using 1; ext z; simp [hm]

theorem exists_point (h : IsPol L H) (h0 : θ₀ ∈ theta L H) (l : ((J → ℂ) → ℂ) → ℂ)
    (hl : ∀ (m : ℕ) (t : Finset (theta L H)) (g : theta L H → _), (∀ i, g i ∈ theta L (m • H)) →
      θ₀ ^ (m + 1) ≠ ∑ i ∈ t, g i * (i.1 + (-l i) • θ₀)) : ∃ z, θ₀ z ≠ 0 ∧ ∀ θ ∈ theta L H, θ z = l θ * θ₀ z := by
  by_contra! n
  obtain ⟨m, t, g, hg, e⟩ := h.nullstellensatz h0 (fun _ => H) (fun i : theta L H => i.1 + (-l i) • θ₀)
    (fun i => ⟨h, add_mem i.2 (Submodule.smul_mem _ _ h0)⟩) fun z hz => by simpa [add_neg_eq_zero] using n z hz
  exact hl m t (θ₀ * g ·) (fun i => by simpa using mul_mem_theta h0 (hg i)) (by simp only [pow_succ', e, Finset.mul_sum, mul_assoc])

variable (s L H) in
def IsConjugateThetaMultiple (z v : J → ℂ) (c : ℂ) : Prop := ∀ θ ∈ theta L H, cj s θ v = c * θ z

variable (s L) in
def Rel (z v : J → ℂ) : Prop := ∀ H, IsPol L H → ∃ c ≠ 0, IsConjugateThetaMultiple s L H z v c

theorem IsConjugateThetaMultiple.pow (r : IsConjugateThetaMultiple s L H z v c) (h : IsVeryAmpleNormallyGenerated L H) (j : ℕ) : IsConjugateThetaMultiple s L (j • H) z v (c ^ j) := fun f hf =>
  (h.induction (fun j f => f ∈ ok s ∧ cj s f v = c ^ j * f z) (fun a => ⟨Subalgebra.algebraMap_mem _ _, by simp [conjugateSeries_const]⟩)
    (fun _ _ _ a b => ⟨add_mem a.1 b.1, by simp [conjugateSeries_add a.1 b.1, a.2, b.2, mul_add]⟩)
    (fun θ hθ _ _ a => ⟨mul_mem (h.nice s hθ).ok a.1, by rw [conjugateSeries_mul (h.nice s hθ).ok a.1, a.2, r θ hθ, Pi.mul_apply]; ring⟩) j f hf).2

theorem IsConjugateThetaMultiple.nsmul (r : IsConjugateThetaMultiple s L H z v c) (h : IsVeryAmpleNormallyGenerated L H) (m : ℕ) : IsConjugateThetaMultiple s L H ((m : ℂ) • z) ((m : ℂ) • v) (c ^ (m * m)) :=
  fun _ hf => (conjugateSeries_comp_linearMap (LinearMap.lsmul ℂ (J → ℂ) m) v).symm.trans (r.pow h _ _ (nsmul_mem_theta hf m))

theorem exists_isConjugateThetaMultiple (h : IsPol L H) (hd : d ≠ 0) (e : ∀ θ ∈ theta L H, c * cj s θ v = d * θ z) : ∃ c ≠ 0, IsConjugateThetaMultiple s L H z v c := by
  obtain ⟨θ, hθ, n⟩ := h.exists_ne_zero z
  have hc : c ≠ 0 := left_ne_zero_of_mul (e θ hθ ▸ mul_ne_zero hd n)
  exact ⟨c⁻¹ * d, by simp [hc, hd], fun θ hθ => by rw [mul_assoc, ← e θ hθ, inv_mul_cancel_left₀ hc]⟩

theorem IsConjugateThetaMultiple.map (r : IsConjugateThetaMultiple s L H z v c) (h : IsVeryAmpleNormallyGenerated L H) (hc : c ≠ 0) (A : (J → ℂ) →ₗ[ℂ] J' → ℂ) (hA : ∀ a ∈ L, A a ∈ L') :
    Rel s L' (A z) (A v) := fun H' h' => by
  classical
  obtain ⟨A, rfl⟩ := Matrix.toLin'.surjective A
  obtain ⟨m, hm⟩ := Variety.exists_posDef_sub (H' := pullbackHermitianForm A H') h.pol.pos (isHermitian_mul_mul_conjTranspose _ h'.pos.1)
  have P : IsPol L (m • H - pullbackHermitianForm A H') := ⟨h.pol.lat, hm, fun a ha b hb => by
    obtain ⟨i, hi⟩ := h.pol.even a ha b hb
    obtain ⟨j, hj⟩ := h'.even (A *ᵥ a) (hA a ha) (A *ᵥ b) (hA b hb)
    refine ⟨m * i - j, ?_⟩
    rw [eq_sub_of_add_eq (herm_add (H := m • H - pullbackHermitianForm A H') (H' := pullbackHermitianForm A H')).symm, sub_add_cancel, herm_nsmul]
    simp [hi, hj]; ring⟩
  obtain ⟨η, hη, e⟩ := exists_one P z
  refine exists_isConjugateThetaMultiple (c := cj s η v) h' (pow_ne_zero m hc) fun θ hθ => ?_
  rw [← conjugateSeries_comp_linearMap, ← conjugateSeries_mul (mem_ok_of_mem_theta P hη) (comp_linearMap_mem_conjugable (mem_ok_of_mem_theta h' hθ) _),
    r.pow h m _ (by simpa using mul_mem_theta hη (comp_mem_theta hθ A hA)), Pi.mul_apply, e, one_mul]

theorem Rel.map (r : Rel s L z v) (h : IsPol L H) (A : (J → ℂ) →ₗ[ℂ] J' → ℂ) (hA : ∀ a ∈ L, A a ∈ L') : Rel s L' (A z) (A v) :=
  let ⟨_, _, a⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h; let ⟨_, hc, r⟩ := r _ a.pol; r.map a hc A hA

theorem para (h : IsPol L H) (r : IsConjugateThetaMultiple s L (2 • H) x v c) (r' : IsConjugateThetaMultiple s L (2 • H) y w d) (hf : f ∈ theta L H) (hg : g ∈ theta L H) :
    cj s f (v + w) * cj s g (v - w) = c * d * (f (x + y) * g (x - y)) := by
  have h2 := h.nsmul two_ne_zero
  obtain ⟨n, u, b, hb, -, e⟩ := h2.tensor
  obtain ⟨a, ha, e⟩ : ∃ a : Fin n → (J → ℂ) → ℂ, (∀ i, a i ∈ theta L (2 • H)) ∧ ∀ x y, f (x + y) * g (x - y) = ∑ i, a i y * b i x :=
    ⟨_, fun i => Submodule.smul_mem _ (normalisedValue (2 • H) 1 (u i)) (pair_mem hf (neg_mem_theta hg) (u i)), fun x y => by
      simpa [normalisedValue, add_comm y] using congrFun (e _ (pair_mem hf hg y)) x⟩
  let p := LinearMap.fst ℂ (J → ℂ) (J → ℂ); let q := LinearMap.snd ℂ (J → ℂ) (J → ℂ)
  have k : (fun z => f ((p + q) z)) * (fun z => g ((p - q) z)) = ∑ i, (fun z => a i (q z)) * fun z => b i (p z) := by
    ext z; simp [e]
  have oa := fun i => comp_linearMap_mem_conjugable (mem_ok_of_mem_theta (s := s) h2 (ha i)) q
  have ob := fun i => comp_linearMap_mem_conjugable (mem_ok_of_mem_theta (s := s) h2 (hb i).2) p
  replace k := congrFun (congrArg (cj s) k) (v, w)
  rw [conjugateSeries_mul (comp_linearMap_mem_conjugable (mem_ok_of_mem_theta h hf) _) (comp_linearMap_mem_conjugable (mem_ok_of_mem_theta h hg) _), conjugateSeries_comp_linearMap, conjugateSeries_comp_linearMap, conjugateSeries_sum _ fun i => mul_mem (oa i) (ob i)] at k
  rw [e, Finset.mul_sum]
  refine k.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [conjugateSeries_mul (oa i) (ob i), conjugateSeries_comp_linearMap, conjugateSeries_comp_linearMap]
  exact (congrArg₂ (· * ·) (r' _ (ha i)) (r _ (hb i).2)).trans (by ring)

theorem rel_of_mem (hz : z ∈ L) : Rel s L z 0 := fun _ h =>
  exists_isConjugateThetaMultiple h one_ne_zero fun θ hθ => by rw [conjugateSeries_apply_zero, ← theta_add_period hθ hz 0, one_mul, zero_add]

theorem Rel.zero : Rel s L 0 0 := rel_of_mem (zero_mem _)

theorem Rel.sub (r : Rel s L x v) (r' : Rel s L y w) : Rel s L (x - y) (v - w) := fun H h => by
  obtain ⟨c, hc, r⟩ := r _ (h.nsmul two_ne_zero)
  obtain ⟨d, hd, r'⟩ := r' _ (h.nsmul two_ne_zero)
  obtain ⟨f, hf, e⟩ := exists_one h (x + y)
  exact exists_isConjugateThetaMultiple h (mul_ne_zero hc hd) fun g hg => (para h r r' hf hg).trans (by rw [e, one_mul])

theorem Rel.neg (r : Rel s L x v) : Rel s L (-x) (-v) := by simpa using Rel.zero.sub r
theorem Rel.add (r : Rel s L x v) (r' : Rel s L y w) : Rel s L (x + y) (v + w) := by simpa using r.sub r'.neg

variable (s L) in
def rel : AddSubgroup ((J → ℂ) × (J → ℂ)) := ⟨⟨⟨{a | Rel s L a.1 a.2}, Rel.add⟩, Rel.zero⟩, Rel.neg⟩

theorem Rel.nsmul (r : Rel s L x v) (m : ℕ) : Rel s L (m • x) (m • v) := (rel s L).nsmul_mem (x := (x, v)) r m

theorem Rel.mem (r : Rel s L z 0) (h : IsPol L H) : z ∈ L := by
  obtain ⟨_, -, a⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
  obtain ⟨c, hc, r⟩ := r _ a.pol
  by_contra n
  obtain ⟨θ, hθ, e, e'⟩ := a.separate (z := z) (w := 0) (by simpa)
  simpa [conjugateSeries_apply_zero, e, e', hc] using r θ hθ

theorem exists_rel (s) (h : IsPol L H) (v) : ∃ z, Rel s L z v := by
  obtain ⟨_, -, a⟩ := exists_isVeryAmpleNormallyGenerated_nsmul h
  obtain ⟨θ₀, h0, e⟩ := exists_one a.pol 0
  obtain ⟨n, v, rfl, hv⟩ : ∃ (n : ℕ) (w : J → ℂ), n • w = v ∧ cj s θ₀ w ≠ 0 := by
    obtain ⟨n, hn, n0⟩ := (((((a.nice s h0).conj 0).continuousAt.tendsto.comp
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).zero_smul_const (vs s.symm v))).eventually_ne
      (show _ ≠ (0 : ℂ) by simp [conjugateFunction_apply_zero, e])).and (eventually_ne_atTop 0)).exists
    exact ⟨n, (n : ℂ)⁻¹ • v, by ext; simp [n0], by simpa [cjs, conjugateVector_smul] using hn⟩
  have o := (a.nice s h0).ok
  obtain ⟨z, hz, e⟩ := exists_point a.pol h0 (cj s · v / cj s θ₀ v) fun m t g hg e => pow_ne_zero (m + 1) hv (by
    rw [← conjugateSeries_pow o, e, conjugateSeries_sum _ fun i => mul_mem (a.ok (hg i)) (add_mem (a.nice s i.2).ok (Subalgebra.smul_mem _ o _))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [conjugateSeries_mul (a.ok (hg i)) (add_mem (a.nice s i.2).ok (Subalgebra.smul_mem _ o _)),
      conjugateSeries_add (a.nice s i.2).ok (Subalgebra.smul_mem _ o _), conjugateSeries_smul o]
    simp [hv])
  exact ⟨_, (IsConjugateThetaMultiple.map (z := z) (v := v) (fun θ hθ => by rw [e θ hθ]; field_simp) a (div_ne_zero hv hz) .id fun _ h => h).nsmul n⟩

end ArtinSoluble.Z.K.Recip
