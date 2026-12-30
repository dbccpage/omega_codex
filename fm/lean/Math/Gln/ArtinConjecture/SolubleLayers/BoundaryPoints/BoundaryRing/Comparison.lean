import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.BoundaryFunction

noncomputable section
namespace ArtinSoluble.D.BoundaryPointRing
open Lines Filter Topology
open PadicHodge (Qp)
open P (Chars ev coord)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {C σ ι : Type} [NormedField C] [NormedAlgebra (Qp p) C]
  [Fintype σ] {Z : Zeta Y C} {𝒯 𝒯' : Torus Y L} {η : L.G →* (Qp p)ˣ} {T : Set (Place p)} {F : L.G → ℤ_[p]}
  {J : Finset (Marked p)} {q : Marked p} {w : Place p}

theorem homs_D {l} (hl : l ∈ Homs L.K T) (hw : w ∉ T) {φ g : L.G} (hφ : w.IsFrob L.K φ) (h : l φ = 0) (hg : ↑g ∈ w.D) : l g = 0 :=
  let ⟨_, c, k⟩ := Homs.exists_ker hl
  (k g).1 (hφ.D_le c (fun a ha => (k ⟨a, ha.2⟩).2 (hl.2.2 w hw _ ha.1)) ((k φ).2 h) ⟨hg, g.2⟩)

theorem sys_root (I : Imports Z) (hη : L.IsCyc η) (hq : q ∈ 𝒯.Lines) (τ x ξ) : ((Z.sys L τ x (𝒯.twist ξ * η)).H q.w).eval 1 = 0 := by
  have half {R : Type} [CommRing R] (f : ℤ_[p] →+* R) {g : L.G} (h : eps p g = 1) : L.half f g = 1 := by
    simp [Fields.TotallyRealLayer.half, D.sqrtEps_eq_one (g := Subgroup.inclusion L.le g) h]
  have hφ : q.w.IsFrob L.K (inK L.K.toSubgroup q.φ) := hq.1.coe_φ.symm ▸ hq.1.isFrob
  have e1 := ((isFrob_frob L.K q.w).isDeep_iff fun h => hq.2.1 (𝒯.modulus.level.pPlaces_subset h)).1 hq.1.deep
  have e2 : 𝒯.π (frob L.K q.w) = 1 := congrArg Multiplicative.ofAdd (a₂ := 0)
    (funext fun i => homs_D (𝒯.coord i).hom hq.2.1 hφ (hq.2.2.1 i) (isFrob_frob _ _).mem_D)
  have tw : 𝒯.IsTwist (L.half (algebraMap ℤ_[p] Y.Loc)) 1 := by
    refine ⟨fun g => ?_, by simp, fun g h _ => half _ (L.mem_of_Ω g.2.1 h).2⟩
    have := (𝒯.isTwist 1 L.isReal_one).conj g
    rw [twist_apply, twist_apply, show algebraMap ℤ_[p] (Qp p) = zq from rfl] at this
    have inj : Function.Injective (zq (p := p)) := (algebraMap ℚ_[p] (Qp p)).injective.comp Subtype.val_injective
    have : (D.sqrtEps (Subgroup.inclusion L.le g)).1 * D.sqrtEps (Subgroup.inclusion L.le (L.isConj.θ g)) = eps p g :=
      inj (by simpa using this)
    simp [Fields.TotallyRealLayer.half, ← this]
  have ex : Y.Extends (algebraMap Y.𝕋 Y.Loc) := IsLocalization.map_units _
  have z := (tw.line ex hq).2.2.1
  rw [← I.euler_line ex tw hq] at z
  have z : (Z.H L q.w).eval 1 = 0 := IsLocalization.injective Y.Loc (denoms_le.trans Y.𝔓.primeCompl_le_nonZeroDivisors)
    (by rw [← Polynomial.eval_one_map, map_zero, ← z, Zeta.euler, half _ e1]; simp)
  simp [Zeta.sys, Zeta.euler, Torus.twist, half _ e1, e2, hη.cyc _ e1, z]

theorem onTame_prod {u} (h : IsDual L.K T J u) : L.OnTame (lev L.K T J) (∏ q ∈ J, u q) := by
  rw [Finset.prod_fn]
  exact ⟨continuous_finsetProd _ fun q hq => (h.tame q hq).1.2.1, fun a b e =>
    Finset.prod_congr rfl fun q hq => e _ (Tame.mono (add_subset_lev hq) (h.tame q hq))⟩

theorem onTame_dual (h : 𝒯.Full) (hJ : Y.Probes L J) : L.OnTame (lev L.K 𝒯.S J) (dualFn L.K 𝒯.S J) :=
  onTame_prod (Classical.epsilon_spec (h J hJ))

theorem sys_shift (I : Imports Z) (le : 𝒯.S ⊆ 𝒯'.S) (hη : L.IsCyc η) (hJ : Y.Probes L J) {u} (hu : IsDual L.K 𝒯'.S J u) {τ ξ} (hξ : ξ ∈ 𝒯.X τ)
    (x) {G} (hG : G ∈ Fn (Flat L.K 𝒯'.S J)) (a) :
    (Z.sys L τ x (𝒯.twist ξ * η)).m (lev L.K 𝒯'.S J) (G * fun g => up (∏ q ∈ J, u q) (a * g)) =
      (Z.sys L τ x (𝒯.twist ξ * η)).m (lev L.K 𝒯'.S J) (G * up (∏ q ∈ J, u q)) := by
  rw [map_prod]
  exact (((I.point τ x).norm L 𝒯 ξ hξ η hη.toIsReal).mono 𝒯'.modulus.level ((hη.union 𝒯).le.trans le)).shift (𝒯'.new hJ)
    (fun q h => sys_root I hη (𝒯.testPrime_mem_lines (hJ.1 q h)) _ _ _) hG hu a

theorem size_boundaryRing_eq_gauss {φ : ℕ → Chars p (Fin 𝒯.k) → Z.bd.F} {u : ℕ → ℕ → ℕ → C} (h : ∀ j, φ j ∈ ringA _ Z.bd)
    (t : ∀ j i, Z.bd.Takes (P.ofType D.f Z.τ₀ Y.τ₁) (φ j (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots i)) (u j i)) :
    HasSequenceValuation p (Lim.mk fun t => u t.1 t.2.1 (Z.n t)) fun j => gauss (φ j) :=
  sz_takes t (fun j _ => le_gauss (h j) _) fun j => (boundarySubring_gauss_spec (h j) (base_steep 𝒯 _)).2.2

theorem gauss_nonneg (φ : Chars p σ → C) : 0 ≤ gauss φ := Real.iSup_nonneg fun _ => norm_nonneg _

variable (Z 𝒯 η) in
def cst : Lim C := Lim.mk fun t => Z.const L (𝒯.twist (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1) * η) (Z.n t) / Z.scale L t

theorem scale_ne (t) : Z.scale L t ≠ 0 :=
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (Qp p) C).injective
  pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)

theorem cst_le {a b : Lim C} (h : (Val p C).valuation (cst Z 𝒯 η * a) ≤ (Val p C).valuation (cst Z 𝒯 η * b)) :
    (Val p C).valuation a ≤ (Val p C).valuation b := by
  rw [map_mul, map_mul] at h
  exact le_of_mul_le_mul_left h ((Valuation.pos_iff _).2
    ((Pi.isUnit_iff.2 fun t => (div_ne_zero (Units.ne_zero _) (scale_ne t)).isUnit).map Lim.mk).ne_zero)

theorem cst_mul (s : Seq Y) (G) : cst Z 𝒯 η * (Z.flat 𝒯 s η).m T G = Lim.mk fun t =>
    Z.const L (𝒯.twist (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1) * η) (Z.n t) * (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).m T G := by
  rw [Z.flat_m, cst, ← map_mul]
  exact congrArg _ (funext fun t => by rw [Pi.mul_apply, ← mul_assoc, div_mul_cancel₀ _ (scale_ne t)])

theorem θ_apply (z : P.Roots p) (ℓ : σ → ℚ_[p]) (n g) : z.θ ℓ n g = z.e (.ofAdd ((∑ i, ℓ i * (g.toAdd i : ℚ_[p])) / (p : ℚ_[p]) ^ n)) := rfl

theorem cst_eq (I : Imports Z) (h : 𝒯.IsTorusEnlargement 𝒯') : cst Z 𝒯' η = cst Z 𝒯 η := by
  refine congrArg Lim.mk (funext fun t => ?_)
  rw [I.const_eq L _ (𝒯.twist (𝒯.ξ₀ * 𝒯.ξ Z.bd.toRoots t.2.1) * η) fun w hw g hg => ?_]
  have e (𝒯 : Torus Y L) (ξ) : 𝒯.twist (𝒯.ξ₀ * ξ) g = Y.χ₀ (Subgroup.inclusion L.le g) * ξ (.ofAdd (𝒯.l · g)) := by
    rw [← 𝒯.ξ₀_eq, mul_assoc]; rfl
  simp only [MonoidHom.mul_apply, e, Torus.ξ, θ_apply, toAdd_ofAdd]
  rw [Fintype.sum_of_injective _ (Fin.castLE_injective h.k)]
  · exact fun i hi => by simp [(h.tame i (not_lt.1 fun k => hi ⟨⟨i, k⟩, rfl⟩)).2 w hw g hg]
  · simp [h.l]

theorem mB_eq_mB_comp_first (h : 𝒯.IsTorusEnlargement 𝒯') (x χ) : mB Z 𝒯 η T F x χ = mB Z 𝒯' η T F x (χ.comp (Torus.first h.k)) := by
  rw [mB, mB, h.twist, h.ell, h.l]

variable (Z) in
theorem exists_twistFunction_takes (x : Y.Pt) (r : 𝒯.Λ) : ∃ φ ∈ ringA (Fin 𝒯.k) Z.bd,
    ∀ χ, Z.bd.Takes atTop (φ χ) fun n => ev ((ser r).map (ptC C x)) (𝒯.θ Z.bd.toRoots n * χ) :=
  let ⟨u, u1, u2⟩ := pt_gen' Z.bd x
  let ⟨_, a1, a2⟩ := Z.bd.exists_tw (Pi.single 𝒯.ell 1) u u1 ((ser r).map (ptC C x)) fun _ => u2 _
  ⟨_, ev_mem_boundarySubring ⟨u, u1, a2⟩, a1.2⟩

variable (Z) in
def twistDatum₃ (x : Y.Pt) (r : 𝒯.Λ) : Chars p (Fin 𝒯.k) → Z.bd.F := (exists_twistFunction_takes Z x r).choose

variable (Z) in
theorem takes_twistFunction (x : Y.Pt) (r : 𝒯.Λ) (χ) : Z.bd.Takes atTop (twistDatum₃ Z x r χ) fun n => ev ((ser r).map (ptC C x)) (𝒯.θ Z.bd.toRoots n * χ) :=
  (exists_twistFunction_takes Z x r).choose_spec.2 χ

theorem twistFunction_proj (h : 𝒯.IsTorusEnlargement 𝒯') (x r χ) : twistDatum₃ Z x (h.proj r) χ = twistDatum₃ Z x r (χ.comp (Torus.first h.k)) := by
  refine takes_unique (takes_twistFunction Z x _ χ) (mem_takes le_rfl (takes_twistFunction Z x r _)) fun n => ?_
  obtain ⟨f, -, f1, f2⟩ := exists_point x (𝒯.θ Z.bd.toRoots n * χ)
  rw [← eval_eq C x f1 f2]
  refine eval_eq C x (f := f.comp h.proj.toRingHom) (by simp [f1]) (fun g => ?_) r
  have : 𝒯.θ Z.bd.toRoots n (Torus.first h.k g) = 𝒯'.θ Z.bd.toRoots n g := by
    simp only [Torus.θ, θ_apply, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h.ell]; rfl
  simp [Torus.IsTorusEnlargement.proj, f2, this]

variable (Z 𝒯 η T J) in
def boundaryCoefficientWithFactors := mB Z 𝒯 η (lev L.K T J) (dualFn L.K T J)

section
variable (Z 𝒯 T) (W : Finset ι) (K : ι → Finset (Marked p)) (b : ι → 𝒯.Λ)

def ΦB (x : Y.Pt) : Chars p (Fin 𝒯.k) → Z.bd.F := ∑ i ∈ W, twistDatum₃ Z x (b i) * boundaryCoefficientWithFactors Z 𝒯 1 T (K i) x ^ 2

def Φτ (τ : ZMod D.f) (x : Y.Pt) (χ : Chars p (Fin 𝒯.k)) : C :=
  ∑ i ∈ W, ev ((ser (b i)).map (ptC C x)) χ * (Z.sys L τ x (𝒯.twist χ * 1)).raw T (K i) ^ 2

def Φ (s : Seq Y) (f : 𝒯.Λ →+* Val p C) : Lim C := ∑ i ∈ W, f (b i) * (cst Z 𝒯 1 * (Z.flat 𝒯 s 1).raw T (K i)) ^ 2
end

variable (I : Imports Z) {W : Finset ι} {K : ι → Finset (Marked p)} (s : Seq Y)
include I

theorem size_boundaryMoment_eq_gauss (hT : IsLevel L.K T) (le : 𝒯.S ⊆ T) (hη : L.IsCyc η) (hF : L.OnTame T F)
    (h : ∀ᶠ t : Idx in U3, ∀ a, ((Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).m T fun g => up F (a * g)) =
      (Z.sys L Y.τ₁ (s.x t.1) (𝒯.twist (Z.crit 𝒯 t) * η)).m T (up F)) :
    HasSequenceValuation p (cst Z 𝒯 η * (Z.flat 𝒯 s η).m T (up F)) fun j => gauss (mB Z 𝒯 η T F (s.x j)) := by
  rw [cst_mul]
  refine (size_boundaryRing_eq_gauss (fun j => mB_mem_ringA I hT le hη hF (s.x j)) fun j i => takes_boundaryMoment I hT le hη hF (s.x j) (base_mem 𝒯 _ i)).congr
    (h.mono fun t h => ?_)
  rw [norm_mul, norm_mul, norm_fac hη.toIsReal, ← h (Z.b L (Z.n t)), Zeta.crit]

theorem sz_prod (le : 𝒯.S ⊆ 𝒯'.S) (hη : L.IsCyc η) (hJ : Y.Probes L J) {u} (hu : IsDual L.K 𝒯'.S J u) :
    HasSequenceValuation p (cst Z 𝒯 η * (Z.flat 𝒯 s η).m (lev L.K 𝒯'.S J) (up (∏ q ∈ J, u q))) fun j => gauss (mB Z 𝒯 η (lev L.K 𝒯'.S J) (∏ q ∈ J, u q) (s.x j)) :=
  size_boundaryMoment_eq_gauss I s (isLevel_lev 𝒯'.modulus.level J) (le.trans subset_lev) hη (onTame_prod hu) (.of_forall fun t a => by
    simpa only [one_mul] using sys_shift I le hη hJ hu (Z.crit_mem 𝒯 t) (s.x t.1) (one_mem _) a)

section
variable (le : 𝒯.S ⊆ 𝒯'.S) (full : 𝒯'.Full)
include le full

theorem sz_cst_mul_flat_raw (hη : L.IsCyc η) (hJ : Y.Probes L J) :
    HasSequenceValuation p (cst Z 𝒯 η * (Z.flat 𝒯 s η).raw 𝒯'.S J) fun j => gauss (boundaryCoefficientWithFactors Z 𝒯 η 𝒯'.S J (s.x j)) :=
  sz_prod I s le hη hJ (Classical.epsilon_spec (full J hJ))

theorem rawB_mem_ringA (hη : L.IsCyc η) (hJ : Y.Probes L J) (x) : boundaryCoefficientWithFactors Z 𝒯 η 𝒯'.S J x ∈ ringA _ Z.bd :=
  mB_mem_ringA I (isLevel_lev 𝒯'.modulus.level J) (le.trans subset_lev) hη (onTame_dual full hJ) x

variable (hK : ∀ i ∈ W, Y.Probes L (K i)) (b : ι → 𝒯.Λ)
include hK

theorem ΦB_mem (x) : ΦB Z 𝒯 𝒯'.S W K b x ∈ ringA _ Z.bd :=
  sum_mem fun i hi => mul_mem (exists_twistFunction_takes Z x _).choose_spec.1 (pow_mem (rawB_mem_ringA I le full L.isCyc_one (hK i hi) x) 2)

theorem takes_ΦB (x) {τ ξ} (hξ : ξ ∈ 𝒯.X τ) : Z.bd.Takes (P.ofType D.f Z.τ₀ τ) (ΦB Z 𝒯 𝒯'.S W K b x ξ) fun n =>
    fac Z 𝒯 1 x ξ n ^ 2 * Φτ Z 𝒯 𝒯'.S W K b τ x (𝒯.θ Z.bd.toRoots n * ξ) := by
  have l := P.ofType_le D.f Z.τ₀ τ
  have out {z a u} (h : z ∈ takes Z.bd l) (e : z.1 = a) (e' : ∀ n, z.2 n = u n) : Z.bd.Takes (P.ofType D.f Z.τ₀ τ) a u := e ▸ funext e' ▸ h
  refine out (sum_mem (t := W) fun i hi => mul_mem (mem_takes l ((takes_twistFunction Z x (b i) ξ).imp id (l ·))) (pow_mem (mem_takes l
    (takes_boundaryMoment I (isLevel_lev 𝒯'.modulus.level (K i)) (le.trans subset_lev) L.isCyc_one (onTame_dual full (hK i hi)) x hξ)) 2)) ?_ fun n => ?_
  · simp [Prod.fst_sum, ΦB, boundaryCoefficientWithFactors]
  simp only [Prod.snd_sum, Finset.sum_apply, Φτ, Finset.mul_sum, Prod.snd_mul, Prod.pow_snd, Pi.mul_apply, Pi.pow_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := sys_shift I le L.isCyc_one (hK i hi) (Classical.epsilon_spec (full _ (hK i hi)))
    (mul_mem_X (θ := 𝒯.θ Z.bd.toRoots n) (P.Roots.isOfFinOrder_θ _ _ _) hξ) x (one_mem _) (Z.b L n)
  rw [one_mul, one_mul] at this
  rw [Sys.raw, dualFn, this]
  ring

theorem sz_Φ {f} (hf : Z.IsBd 𝒯 s f) : HasSequenceValuation p (Φ Z 𝒯 𝒯'.S W K b s f) fun j => gauss (ΦB Z 𝒯 𝒯'.S W K b (s.x j)) := by
  simp only [Φ, Sys.raw, cst_mul, hf.coe, ← map_pow, ← map_mul, ← map_sum]
  refine (size_boundaryRing_eq_gauss (fun j => ΦB_mem I le full hK b (s.x j)) fun j i => takes_ΦB I le full hK b (s.x j) (base_mem 𝒯 _ i)).congr
    (.of_forall fun t => ?_)
  rw [norm_mul, norm_pow, norm_fac L.isReal_one, ← norm_pow, ← norm_mul, Φτ, Finset.mul_sum, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply, Pi.pow_apply, Zeta.crit, Sys.raw]; ring)
end

theorem exists_raise (full : 𝒯.Full) (h : 𝒯.IsTorusEnlargement 𝒯') (o : 𝒯.S = 𝒯'.S ∨ 𝒯.k = 𝒯'.k) (hη : L.IsCyc η) :
    ∃ u, (Val p C).valuation u = 1 ∧ ∀ J, Y.Probes L J → (Z.flat 𝒯 s η).raw 𝒯'.S J = u * (Z.flat 𝒯 s η).raw 𝒯.S J := by
  rcases o with e | e
  · exact ⟨1, by simp [e]⟩
  refine ⟨_, ?_, fun J hJ => (hη.union 𝒯 ▸ I.flat_norm 𝒯 s hη.toIsReal :).kuriharaNumber_eq_eulerFactor_mul 𝒯'.modulus.level h.S (𝒯'.new hJ)
    (fun q hq => (I.flat_line 𝒯 s hη.toIsReal q (𝒯.testPrime_mem_lines (hJ.1 q hq))).1) (full J hJ).choose_spec⟩
  obtain ⟨V, hV, eV⟩ := prodPrimes_eq (𝒯'.modulus.level.toIsPrimeSet.diff 𝒯.modulus.level.stable)
  rw [Sys.eul, eV, map_prod]
  refine Finset.prod_eq_one fun w hw => ?_
  obtain ⟨w1, w2⟩ := hV w hw
  have w3 : w ∈ 𝒯'.S \ pPlaces p := ⟨w1, fun h => w2 (𝒯.modulus.level.pPlaces_subset h)⟩
  obtain ⟨i, -, g, hg, ne⟩ := 𝒯'.deep w w3
  obtain ⟨i, rfl⟩ : ∃ j, Fin.castLE h.k j = i := ⟨⟨i, i.2.trans_eq e.symm⟩, rfl⟩
  rw [h.l] at ne
  rw [Z.flat_H _ _ hη.toIsReal, Polynomial.eval_one_map, I.euler_aux s.extends _ (fun h => w2 (𝒯.modulus.R_subset h))
    (𝒯'.modulus.good w w3).1 (𝒯'.modulus.good w w3).2]
  exact ((Val p C).valuation_eq_one_iff _).1
    (Z.isUnit_det 𝒯 s hη.toIsReal (i := i) fun z => ne (homs_D (𝒯.coord i).hom w2 (isFrob_frob _ _) z hg)).1

theorem valuation_kuriharaNumber_le (full : 𝒯.Full) (h : 𝒯.TorusEnlargement 𝒯') (hJ : Y.Probes L J) (hη : L.IsCyc η) :
    (Val p C).valuation ((Z.flat 𝒯 s η).raw 𝒯.S J) ≤ (Val p C).valuation ((Z.flat 𝒯' s η).raw 𝒯'.S J) := by
  induction h with
  | refl => rfl
  | @tail 𝒯₁ 𝒯₂ h k ih =>
    have f1 := full.mono (Torus.TorusEnlargement.le h).S
    have f2 := f1.mono k.1.S
    obtain ⟨u, u1, u2⟩ := exists_raise I s f1 k.1 k.2 hη
    have := (sz_cst_mul_flat_raw I s k.1.S f2 hη hJ).le (sz_cst_mul_flat_raw I s subset_rfl f2 hη hJ) (fun _ => gauss_nonneg _) fun j => ciSup_le fun χ => by
      rw [boundaryCoefficientWithFactors, mB_eq_mB_comp_first k.1]; exact le_gauss (rawB_mem_ringA I subset_rfl f2 hη hJ _) _
    rw [cst_eq I k.1] at this
    have := cst_le this
    rw [u2 J hJ, map_mul, u1, one_mul] at this
    exact ih.trans this

theorem Φ_le (full : 𝒯.Full) (h : 𝒯.TorusEnlargement 𝒯') (hK : ∀ i ∈ W, Y.Probes L (K i)) {f} (hf : Z.IsBd 𝒯 s f) :
    ∀ (le : 𝒯.IsTorusEnlargement 𝒯') f' b, Z.IsBd 𝒯' s f' →
      (Val p C).valuation (Φ Z 𝒯 𝒯.S W K (le.proj ∘ b) s f) ≤ (Val p C).valuation (Φ Z 𝒯' 𝒯'.S W K b s f') := by
  induction h with
  | refl =>
    intro le f' b hf'
    rw [show le.proj ∘ b = b from funext fun _ => Iwasawa.push_id _]
    simp only [Φ, hf.coe, hf'.coe, le_rfl]
  | @tail 𝒯₁ 𝒯₂ h k ih =>
    intro le f' b hf'
    have f1 := full.mono (Torus.TorusEnlargement.le h).S
    have f2 := f1.mono k.1.S
    obtain ⟨g, hg⟩ := Z.exists_bd 𝒯₁ s
    obtain ⟨u, u1, u2⟩ := exists_raise I s f1 k.1 k.2 L.isCyc_one
    rw [← show (Torus.TorusEnlargement.le h).proj ∘ k.1.proj ∘ b = le.proj ∘ b from funext fun _ => Iwasawa.push_push _ _ _]
    refine (ih _ g _ hg).trans (le_trans ?_ ((sz_Φ I s k.1.S f2 hK (k.1.proj ∘ b) hg).le (sz_Φ I s subset_rfl f2 hK b hf')
      (fun _ => gauss_nonneg _) fun j => ciSup_le fun χ =>
        (congrArg norm ?_).trans_le (le_gauss (ΦB_mem I subset_rfl f2 hK b _) (χ.comp (Torus.first k.1.k)))))
    · rw [show Φ Z 𝒯₁ 𝒯₂.S W K (k.1.proj ∘ b) s g = u ^ 2 * Φ Z 𝒯₁ 𝒯₁.S W K (k.1.proj ∘ b) s g by
        rw [Φ, Φ, Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => by rw [u2 _ (hK i hi)]; ring,
        map_mul, map_pow, u1, one_pow, one_mul]
    · simp only [ΦB, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Function.comp, twistFunction_proj, boundaryCoefficientWithFactors, mB_eq_mB_comp_first k.1]

theorem choose_mem {M : Submodule ℤ_[p] (L.G → ℤ_[p])} {l} (h : l ∈ M) (n : ℕ) : (up fun g => Ring.choose (l g) n) ∈ Fn M := by
  convert Subalgebra.smul_mem _ (prod_mem (t := Finset.range n) fun j _ => sub_mem (Fn.mem h) (natCast_mem _ j)) (n.factorial : Qp p)⁻¹ using 1
  ext g
  have := Ring.descPochhammer_eq_factorial_smul_choose (l g) n
  rw [← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap, descPochhammer_map, descPochhammer_eval_eq_prod_range] at this
  have := congrArg zq this
  simp at this
  simp [this, n.factorial_ne_zero]

theorem coeff_le (h : 𝒯.IsTorusEnlargement 𝒯') (hJ : Y.Probes L J) (hη : L.IsCyc η) {u} (hu : IsDual L.K 𝒯'.S J u) {i : Fin 𝒯'.k} {c : ℕ → Lim C}
    (hc : ∀ n, c n = (Z.flat 𝒯 s η).m (lev L.K 𝒯'.S J) ((∏ q ∈ J, up (u q)) * up fun g => Ring.choose (𝒯'.l i g) n)) (hi : 𝒯.k ≤ i)
    {n : ℕ} (h0 : ∀ j < n, c j = 0) : (Val p C).valuation (c n) ≤ (Val p C).valuation ((Z.flat 𝒯' s η).raw 𝒯'.S J) := by
  have hT := isLevel_lev 𝒯'.modulus.level J
  have hl : 𝒯'.l i ∈ Flat L.K 𝒯'.S J := ⟨h.tame i hi, fun q hq => (𝒯'.testPrime_mem_lines (hJ.1 q hq)).2.2.1 i⟩
  have hF := onTame_prod hu
  have s2 := sz_prod I s subset_rfl hη hJ hu
  have sh (t : Idx) (k) := sys_shift I h.S hη hJ hu (Z.crit_mem 𝒯 t) (s.x t.1) (choose_mem I hl k)
  rw [cst_eq I h] at s2
  rw [← map_prod] at hc
  rw [(hη.union 𝒯' ▸ I.flat_norm 𝒯' s hη.toIsReal :).kuriharaNumber_eq_moment (𝒯'.new hJ)
    (fun q hq => (I.flat_line 𝒯' s hη.toIsReal q (𝒯'.testPrime_mem_lines (hJ.1 q hq))).1) hu, ← map_prod, hc, ← map_mul]
  generalize ∏ q ∈ J, u q = F at *
  refine cst_le ((size_boundaryMoment_eq_gauss I s hT (h.S.trans subset_lev) hη (F := F * fun g => Ring.choose (𝒯'.l i g) n)
    ⟨hF.1.mul ((PadicInt.continuous_choose n).comp' hl.1.1.2.1), fun a b e => by
      simp only [Pi.mul_apply, hF.2 a b e, e _ (Tame.mono subset_lev hl.1)]⟩ ?_).le s2 (fun _ => gauss_nonneg _) fun j =>
    ciSup_le fun χ => by rw [mB_eq_mB_comp_first h]; exact norm_mB_choose_le_gauss I hT subset_lev hη hF _ _ i n)
  simp only [hc, Z.flat_m, ← map_zero Lim.mk, Lim.mk_eq, Pi.zero_apply, mul_eq_zero_iff_left (scale_ne _), ← Finset.mem_range,
    ← eventually_all_finset] at h0
  filter_upwards [h0] with t h0 a
  have e : (fun g => up (F * fun g => Ring.choose (𝒯'.l i g) n) (a * g)) = ∑ k ∈ .range (n + 1),
      zq (Ring.choose (𝒯'.l i a) (n - k)) • ((up fun g => Ring.choose (𝒯'.l i g) k) * fun g => up F (a * g)) := by
    ext g
    simp only [up_apply, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hl.1.1.1, add_comm, Ring.add_choose_eq _ (.all _ _), Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [map_mul]; ring
  rw [e, map_sum]
  simp only [LinearMap.map_smul, sh, mul_comm _ (up F)]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => by rw [h0 k hk, smul_zero], Nat.sub_self, Ring.choose_zero_right, map_one,
    one_smul, zero_add, map_mul up]

end ArtinSoluble.D.BoundaryPointRing
