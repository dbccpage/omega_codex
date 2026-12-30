import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.Germ
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Matrix PowerSeries TensorProduct ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinSoluble.L.Blk
open ArtinSoluble.P (padicLogarithm)
open Companions₂.RigidExponentials (AffinoidBanachRing)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K} {t : Bool} {C : Companions₂.CompleteFieldOverPadicComplex p}
  {𝔈 : L.Loc.Curve p} {m k : Emb p K → ℤ} {T : Finset (Emb p K)} {S ν ι : Type} [CommRing S] [Algebra C S] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι]
open ArtinSoluble.L.Blk.Sen (xz)
attribute [local instance] Companions₂.RigidExponentials.AffinoidBanachRing.i₆
set_option maxHeartbeats 800000
variable {γ : Companions₂.Path 𝒯 t C m} {D D' : Def K C S ν}

variable (𝔈 γ) in
def IsGoodPosition (first : Bool) (ρ : S →ₐ[C] C) (U : K.fixingSubgroup → Matrix ν ν S) : Prop :=
  ∃ (d r o : ℕ) (β : Module.Basis (Fin d) C S) (V : MatRep K.fixingSubgroup (ν × Fin d) C)
    (z : Fin r → Chars 𝒯.G C → BoundedContinuousFunction K.fixingSubgroup (ν × Fin d → C)) (f : cmType K t × ν → Fin r → Chars 𝒯.G C → C),
    (∀ g a a', V g a a' = Algebra.leftMulMatrix β (U g a.1 a'.1) a.2 a'.2) ∧ (first ∨ o = 0) ∧
    (∀ l, An.HolOn .univ (z l) ∧ ∀ χ, ⇑(z l χ) ∈ Blk.cocycles fun g => (χ (𝒯.π g) : C) • V g) ∧
    (∀ j l, An.HolOn (𝒯.hyp t C m) (f j l) ∧ .X ^ o ∣ γ.jet (f j l)) ∧
    (∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ j, Companions₂.InPos t V y.2 ⇑(∑ l, f j l y.2 • z l y.2)) ∧
    ∀ (a : _ → C) (y : ν → C), (∀ g x, ∑ j, ∑ l, ∑ s, a j * (γ.jet (f j l)).coeff o * ρ (β s) * z l γ.χ g (x, s) =
      ((γ.χ (𝒯.π g) : C) • (U g).map ρ *ᵥ y - y) x) → a = 0

def big (β : Module.Basis ι C S) : Matrix ν ν S →ₐ[C] Matrix (ν × ι) (ν × ι) C := (Matrix.compAlgEquiv ν ι C C).toAlgHom.comp (Algebra.leftMulMatrix β).mapMatrix

theorem red_vec (β : Module.Basis ι C S) (v x) : (D.red β *ᵥ v) x = ∑ s, D.r (β s) * v (x, s) := by
  simp [Def.red, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

theorem red_big (β : Module.Basis ι C S) (J : Matrix ν ν S) : D.red β * big β J = J.map D.r * D.red β := by
  ext x ⟨y, s⟩
  refine (red_vec β (fun a => Algebra.leftMulMatrix β (J a.1 y) a.2 s) x).trans ?_
  have := congrArg D.r (β.sum_repr (J x y * β s))
  simp only [map_sum, map_smul] at this
  simpa [Def.red, Matrix.mul_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm] using this

theorem app_eq (X : Matrix ν ι C) (c : weil K → ι → Per p C) : app X c = fun w => X.map (algebraMap C _) *ᵥ c w := by
  ext; simp [app, Matrix.mulVec, dotProduct, Algebra.smul_def]

def cst : (K.fixingSubgroup → ι → C) →ₗ[C] weil K → ι → Per p C where
  toFun z w i := algebraMap C _ (z (weilToGalois w) i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Algebra.smul_def]
theorem cst_apply (z : K.fixingSubgroup → ι → C) (w i) : cst z w i = algebraMap C _ (z (weilToGalois w) i) := rfl

theorem IsGoodPosition.good {first} (h : IsGoodPosition 𝔈 γ first D.r D.U) (ty : OfType (γ.κ.comp 𝒯.S.π) k) (hT : T ≠ .univ) (sub : cmType K t ⊆ T) (hk : ∀ σ ∈ T, k σ = 0) :
    ∃ (G : LocalAtP.Germ K C t) (o : ℕ), (first ∨ o = 0) ∧ (∀ σ ∈ T, L.wt G.χ σ = 0) ∧ (∀ u, G.dir u = dlog C γ.toDir (𝒯.S.π u)) ∧ G.Good o D (γ.χ.comp 𝒯.S.π) := by
  obtain ⟨d, r, o, β, V, z, f, hV, fo, hz, hf, pos, ind⟩ := h
  obtain ⟨U, le, aff, mem, B, G, q, cq, hχ, w, jet, ctr, far⟩ := exists_germ γ (Q := fun χ => ∀ j, Companions₂.InPos t V χ ⇑(∑ l, f j l χ • z l χ)) pos ty hT sub hk
  refine ⟨G, o, fo, w, fun u => ?_, d, β, ?_⟩
  · rw [Germ.dir, hχ, map_smul, map_smul, jet _ _ fun χ m => B.ev_ψ χ m (𝒯.S.π u), map_smul, γ.jet_char]; simp [dlog]
  replace hV (g) : V g = big β (D.U g) := Matrix.ext (hV g)
  have hW (s) : LocalAtP.twist (D.on (Algebra.leftMulMatrix β)) (γ.χ.comp 𝒯.S.π) s = (γ.χ (𝒯.π (weilToGalois s)) : C) • V (weilToGalois s) := by rw [hV, ← 𝒯.π_recip]; rfl
  generalize LocalAtP.twist (D.on (Algebra.leftMulMatrix β)) (γ.χ.comp 𝒯.S.π) = W at hW ⊢
  have sm (χ) (a : C) (x) : B.ev χ (a • x) = a * B.ev χ x := by rw [Algebra.smul_def, RingHom.map_mul, ev_alg]
  have rep (s a b) : G.rep W s a b = q (V (weilToGalois s) a b • (B.ψ (𝒯.π (weilToGalois s)) : B.R)) := by
    show (G.χ (recip s) : G.R) * algebraMap C _ (W s a b) = _
    rw [mul_comm, ← Algebra.smul_def, hχ, ← map_smul, hW, 𝒯.π_recip, smul_comm, smul_smul]; simp
  choose y cy hy using fun l => lift_family B ((hz l).1 U (Set.subset_univ _) aff)
  choose F hF using fun j l => B.surj _ ((hf j l).1 U le aff)
  obtain ⟨Y, hY⟩ : ∃ Y : Fin r → weil K → _ → Per p G.R, ∀ l, Y l = fun s a => algebraMap G.R _ (q (y l a (weilToGalois s))) := ⟨_, fun _ => rfl⟩
  have Z (l) : Y l ∈ Z1 (G.rep W) := by
    have (g h : K.fixingSubgroup) (a) : y l a (g * h) = y l a g + ∑ b, V g a b • (B.ψ (𝒯.π g) : B.R) * y l b h := B.ext _ _ fun χ m => by
      simp only [map_add, map_sum, map_mul, sm, hy _ _ χ m, B.ev_ψ χ m, ((hz l).2 χ).2]; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hY]
    refine ⟨continuous_pi fun a => Per.isClosedEmbedding_algebraMap.continuous.comp (cq.comp ((cy l a).comp (map_continuous weilToGalois))), fun g h => funext fun a => ?_⟩
    simp only [Pi.add_apply, tw_apply, smul_algebraMap, rep]
    simp only [map_mul, this, map_add, map_sum, Algebra.smul_def]
  have alg (e : G.R →A[C] C) (a) : Kinds.dn G e (algebraMap G.R _ a) = algebraMap C _ (e a) := by simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨fun j => ∑ l, q (F j l) • Y l, fun j => cst (∑ l, (γ.jet (f j l)).coeff o • ⇑(z l γ.χ)),
    fun j => ⟨⟨Submodule.sum_smul_mem _ _ fun l _ => Z l, fun e he => ?_⟩, ?_⟩, Fintype.linearIndependent_iff.2 fun a rel => ?_⟩
  · obtain ⟨χ, m, pos, ev⟩ := far e he
    have : G.ev e (∑ l, q (F j l) • Y l) = cst ⇑(∑ l, f j l χ • z l χ) := by
      ext s a; simp only [Kinds.ev_apply, cst_apply, Finset.sum_apply, Pi.smul_apply, hY, map_sum, Kinds.dn_smul, alg, ev, hy _ _ χ m, hF _ _ χ m,
        BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul]
      simp [Algebra.smul_def]
    beta_reduce; rw [this]
    refine (pos j).2 _ fun s => Matrix.ext fun a b => .symm ?_
    rw [← (Kinds.over_fib G e W).eq, rep]; exact (ev _).trans (by rw [sm, B.ev_ψ χ m, mul_comm]; rfl)
  · beta_reduce; rw [Germ.Lead, map_sum, prod_mk_sum]
    refine AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.subset_closure ⟨q (F j l), ?_⟩
    have : G.ev G.centre (Y l) = cst (z l γ.χ) := by ext s a; simp only [Kinds.ev_apply, cst_apply, hY, alg, ctr, hy _ _ _ mem]
    rw [jet _ _ (hF j l)]; exact ⟨(hf j l).2, _, Z l, by rw [this, LinearMap.map_smul]⟩
  have lk : Companions₂.RigidExponentials.Link (fun g => (γ.χ (𝒯.π g) : C) • (D.U g).map D.r) (LocalAtP.twist D.res (γ.χ.comp 𝒯.S.π)) :=
    ⟨(Companions₂.RigidExponentials.cont γ.χ).smul (continuous_matrix (f := fun g => (D.U g).map D.r) fun i j => D.cts i j D.r.toLinearMap), fun s => by simp only [← 𝒯.π_recip]; rfl⟩
  have down {x} (h : x ∈ Blk.cocycles fun g => (γ.χ (𝒯.π g) : C) • V g) : (fun g => D.red β *ᵥ x g) ∈ Blk.cocycles fun g => (γ.χ (𝒯.π g) : C) • (D.U g).map D.r :=
    ⟨continuous_const.matrix_mulVec h.1, fun g k => by simp [h.2, Matrix.mulVec_add, hV, red_big]⟩
  have coc (j) := down (Submodule.sum_smul_mem (t := .univ) _ (fun l => (γ.jet (f j l)).coeff o) fun l _ => (hz l).2 γ.χ)
  have e (x : K.fixingSubgroup → _ → C) : app (D.red β) (cst x) = cst fun g => D.red β *ᵥ x g := by ext; simp [app_eq, cst_apply, Matrix.mulVec, dotProduct]
  have mm {x} (h : x ∈ Blk.cocycles _) : cst x ∈ Z1 _ := lk.mem h
  simp only [e] at rel
  obtain ⟨x, hx⟩ := (Companions₂.RigidExponentials.rel_cls (a := a) fun j => mm (coc j)).1 rel
  simp only [← cst.map_smul, ← map_sum cst] at hx
  obtain ⟨v, -, hv⟩ := lk.const (x := x) (Submodule.sum_smul_mem (t := .univ) _ a fun j _ => coc j) fun s i => by rw [hx, cst_apply]
  refine congrFun (ind a v fun g i => ?_)
  rw [← Matrix.smul_mulVec, ← hv]
  simp only [Finset.sum_apply, Pi.smul_apply, red_vec, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem good_conj {G : LocalAtP.Germ K C t} {o δ δ'} (h : G.Good o D' δ') (r : D'.r = D.r) (J : (Matrix ν ν S)ˣ)
    (e : ∀ s, SemiconjBy J.1 ((δ' (recip s) : C) • D'.U (weilToGalois s)) (((δ : Kˣ →ₜ* Cˣ) (recip s) : C) • D.U (weilToGalois s))) : G.Good o D δ := by
  obtain ⟨d, β, c, v, h, ind⟩ := h
  have P := Kinds.period_const (V := LocalAtP.twist (D'.on (Algebra.leftMulMatrix β)) δ') (U := LocalAtP.twist (D.on (Algebra.leftMulMatrix β)) δ) (X := big β J.1) fun s => by
    have := (e s).map (big β); rw [map_smul, map_smul] at this; exact this
  have Q := Kinds.period_const (V := LocalAtP.twist D.res δ) (U := LocalAtP.twist D'.res δ') (X := J⁻¹.1.map D.r) fun s => by
    have := (e s).units_inv_symm_left.map D.r.mapMatrix; rw [map_smul, map_smul] at this; exact this.trans (by rw [← r]; rfl)
  have Q' := Kinds.period_const (U := LocalAtP.twist D.res δ) (V := LocalAtP.twist D'.res δ') (X := J.1.map D.r) fun s => by
    have := (e s).map D.r.mapMatrix; rw [map_smul, map_smul] at this; exact Eq.trans (by rw [← r]; rfl) this
  refine ⟨d, β, _, _, fun j => ⟨Kinds.inPos_mul P (h j).1, Kinds.lead_mul P (h j).2⟩, .of_comp Q.mul ?_⟩
  rw [show D'.red β = D.red β by rw [Def.red, r]; rfl] at ind
  refine (congrArg (fun f : _ → Coh (LocalAtP.twist D'.res δ') => LinearIndependent C f) (funext fun j => ?_)).mp ind
  have m : app (D.red β) (v j) ∈ Z1 (LocalAtP.twist D'.res δ') := by_contra fun n => ind.ne_zero j (dif_neg n)
  have := Q.mul_cls (Q'.mem m)
  have one : J⁻¹.1.map D.r * J.1.map D.r = 1 := map_mul_eq_one D.r.mapMatrix J.inv_mul
  simpa only [Function.comp, app_eq, Matrix.mulVec_mulVec, ← Matrix.map_mul (f := algebraMap C (Per p C)), red_big, ← Matrix.mul_assoc, one, Matrix.one_mul] using this.symm

variable (𝒯) in
theorem exists_dir {a b : Emb p K} (ha : a ∉ cmType K t) (hb : b ∉ cmType K t) (ne : a ≠ b) :
    ∃ (d : Companions₂.Dir 𝒯 t) (k : _), OfType (d.κ.comp 𝒯.S.π) k ∧ k a ≠ 0 ∧ ∀ σ ≠ a, σ ≠ b → k σ = 0 := by
  obtain ⟨κ, k, e, ka, z⟩ : ∃ (κ : Chars 𝒯.G ℂ_[p]) (k : Emb p K → ℤ), (∀ z, κ (𝒯.S.π z) = algebraMap _ ℂ_[p] (Blk.mono k z)) ∧ k a ≠ 0 ∧ ∀ σ ≠ a, σ ≠ b → k σ = 0 := by
    obtain ⟨n, pos, h⟩ := 𝒯.exists_mono ⟨ℂ_[p]⟩
    obtain ⟨κ, e⟩ := h (Pi.single a 1 - Pi.single b 1) (by simp)
    exact ⟨κ, _, e, by simp [ne, pos.ne'], by simp +contextual⟩
  have ty : OfType (κ.comp 𝒯.S.π) k := fun u _ => e u
  refine ⟨⟨κ, 𝒯.onto.forall.2 fun g => ⟨?_, (CriticalPoints₂.norm_eq_one κ _).le⟩, fun f => ka ?_, k, ty, fun σ m => z σ (ne_of_mem_of_not_mem m ha) (ne_of_mem_of_not_mem m hb)⟩, k, ty, ka, z⟩
  · refine denseRange_weilToGalois.induction_on (p := fun g => (κ (𝒯.π g)).1 ∈ ArtinSoluble.C.Rec.CompletedUnramifiedField p K) g ((Subring.isClosed_topologicalClosure _).preimage (Companions₂.RigidExponentials.cont κ)) fun s => ?_
    rw [← 𝒯.π_recip, e, Blk.mono, map_prod]
    exact prod_mem fun σ _ => by rw [← map_zpow₀ σ]; exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp σ, _, rfl⟩))
  exact Int.cast_eq_zero.1 ((ty.wt_eq a).symm.trans (wt_of_finOrder _ ((Chars.pull 𝒯.S.π).isOfFinOrder f) a))

variable (𝒯 C) in
theorem exists_big (a : T.Nonempty) (b : Tᶜ.Nonempty) (B : ℕ) : ∃ (χ : Chars 𝒯.G C) (k : Emb p K → ℤ), χ.comp 𝒯.S.π = xz C k ∧ (∀ σ ∈ T, B ≤ k σ) ∧ ∀ σ ∉ T, k σ ≤ -B := by
  obtain ⟨n, pos, h⟩ := 𝒯.exists_mono C
  obtain ⟨χ, e⟩ := h (fun σ => if σ ∈ T then Tᶜ.card * B else -(T.card * B)) (by simp [Finset.sum_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]; ring)
  have le {c : ℕ} (h : 0 < c) : (B : ℤ) ≤ n * (c * B) := mod_cast (Nat.le_mul_of_pos_left B h).trans (Nat.le_mul_of_pos_left _ pos)
  exact ⟨χ, _, Chars.ext_val fun u => (e u).trans (Sen.xz_apply ..).symm, fun σ m => by simpa [m] using le b.card_pos, fun σ m => by simpa [m] using le a.card_pos⟩

theorem abs_eq_one_of_norm_eq_one {u : Kˣ} (h : ‖(u : K)‖ = 1) : absK u = 1 := by
  obtain ⟨s, rfl⟩ := recip_surjective u
  have v (a : ℤ_[p]ˣ) : a.1.valuation = 0 := by have := PadicInt.valuation_mul a.ne_zero a⁻¹.ne_zero; rw [a.mul_inv, PadicInt.valuation_one] at this; omega
  simp [absK, algNorm_recip, (Sen.norm_recip_eq_one s).1 h, v]

variable (𝒯 t C 𝔈) in
theorem exists_directions_hasPeriod (six : 6 ≤ Module.finrank ℚ_[p] K) (ε : Chars 𝒯.G C) (hε : ∀ u, ε (𝒯.S.π u) = algebraMap _ C (Blk.mono 1 u * absK u)) : ∃ dirs : Finset (Companions₂.Dir 𝒯 t),
    ∀ {S : Type} [CommRing S] [Algebra C S] [Module.Finite C S] [IsLocalRing S] (D D' : Def K C S ν) (w : ν → ℤ) (i) (b : ℤ) (ξ : ν → Chars 𝒯.G C) (J : (Matrix ν ν S)ˣ),
    D'.r = D.r → (∀ g, SemiconjBy J.1 (D'.U g) ((ξ i (𝒯.π g) : C) • D.U g)) → (Pairwise fun i j => (2 : ℤ) ≤ |w i - w j|) → (∀ g i j, w i < w j → D.V g i j = 0) →
    (∀ j, OfType ((ξ j).comp 𝒯.S.π) fun _ => w j) → (∀ g j, D.V g j j = ξ j (𝒯.π g) / ξ i (𝒯.π g)) →
    (∀ m (γ : Companions₂.Path 𝒯 t C m) (first : Bool), γ.toDir ∈ dirs → (∀ x ∈ cmType K t, b ≤ m x) →
      (if first then ∀ x ∉ cmType K t, m x ≤ -b else ∃ x ∉ cmType K t, b ≤ m x) → ∀ j, (first → j = i) →
      (∀ u, (γ.χ (𝒯.S.π u) : C) * ξ j (𝒯.S.π u) = algebraMap _ C (Blk.mono (m · + w j) u * if first then 1 else absK u)) → IsGoodPosition 𝔈 γ first D'.r D'.U) →
    HasPeriod C D.U := by
  obtain ⟨x, hx, y, hy, z, hz, xy, xz', yz⟩ := (Finset.two_lt_card (s := (cmType K t)ᶜ)).1 (by have := MC.CohomologyPosition.BoundarySplittingRank.two_card K t; rw [Finset.card_compl, BlockBundleRank.card_emb]; omega)
  rw [Finset.mem_compl] at hx hy hz
  obtain ⟨d₁, k₁, t₁, n₁, z₁⟩ := exists_dir 𝒯 hx hz xz'
  obtain ⟨d₂, k₂, t₂, n₂, z₂⟩ := exists_dir 𝒯 hy hz yz
  refine ⟨{d₁, d₂}, fun {S} _ _ _ _ D D' w i b ξ J r cj gap tri ty dg H => ?_⟩
  have o : IsOrd D.V (w · - w i) := ⟨continuous_matrix fun i j => D.cts i j D.r.toLinearMap, by simpa using gap, by simpa only [sub_lt_sub_iff_right] using tri, fun s h j => by
    have e (j) : (ξ j (𝒯.S.π (recip s)) : C) = nrm C s ^ w j := (ty j _ ((Sen.norm_recip_eq_one s).2 h)).trans (by simp [nrm, Blk.mono, Finset.prod_zpow])
    rw [dg, ← 𝒯.π_recip, e, e, zpow_sub₀]; rw [nrm, ← Sen.xz_apply]; exact Units.ne_zero _⟩
  have conj {G : LocalAtP.Germ K C t} {o} {χ : Chars 𝒯.G C} (h : G.Good o D' (χ.comp 𝒯.S.π)) : G.Good o D ((χ * ξ i).comp 𝒯.S.π) := good_conj h r J fun s => by
    have := (cj (weilToGalois s)).smul_right (χ (𝒯.π (weilToGalois s)) : C)
    rwa [smul_smul, ← 𝒯.π_recip] at this
  have type {χ : Chars 𝒯.G C} {k} (h : OfType (χ.comp 𝒯.S.π) k) (j) : OfType ((χ * (ξ j)⁻¹).comp 𝒯.S.π) fun σ => k σ + -w j := LinearDevissage.ofType_mul h (LinearDevissage.ofType_inv (ty j))
  have can (χ : Chars 𝒯.G C) (j g) : ((χ * (ξ j)⁻¹) g : C) * ξ j g = χ g := by simp
  have val {χ : Chars 𝒯.G C} {k : Emb p K → ℤ} (e : χ.comp 𝒯.S.π = xz C k) (u) : χ (𝒯.S.π u) = algebraMap _ C (Blk.mono k u) := by rw [← Sen.xz_apply, ← e]; rfl
  have ne {σ τ} (h : σ ∈ cmType K t) (k : τ ∉ cmType K t) : σ ≠ τ := ne_of_mem_of_not_mem h k
  refine criterion (t := t) Companions₂.RigidExponentials.odd o (i := i) (by simp [dg]) (fun j B => ?_) fun B => ?_
  · obtain ⟨χ, k, e, hi, lo⟩ := exists_big 𝒯 C (T := {y}ᶜ) ⟨x, by simpa⟩ (by simp) (B + b.natAbs + (w j).natAbs + 1)
    simp only [Finset.mem_compl, Finset.mem_singleton, not_not, forall_eq] at hi lo
    have v (u) : (χ * ε) (𝒯.S.π u) = algebraMap _ C (Blk.mono (k · + 1) u * absK u) := by
      rw [Chars.mul_apply, Units.val_mul, val e, hε, ← map_mul, ← mul_assoc]; congr 2
      simp only [Blk.mono, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun σ _ => (zpow_add₀ (by simp) _ _).symm
    have tt : OfType ((χ * ε).comp 𝒯.S.π) (k · + 1) := fun u h => (v u).trans (by rw [abs_eq_one_of_norm_eq_one h, mul_one])
    obtain ⟨G, o, fo, wz, -, g⟩ := (H _ ⟨d₁, _, type tt j⟩ false (by simp) (fun σ m => by have := hi σ (ne m hy); omega)
      ⟨x, hx, by have := hi x xy; omega⟩ j (by simp) fun u => by simp only [can, v, neg_add_cancel_right]; rfl).good (T := insert y (cmType K t)) t₁
      (fun h => by simpa [hx, xy] using Finset.eq_univ_iff_forall.1 h x) (Finset.subset_insert ..)
      ((Finset.forall_mem_insert ..).2 ⟨z₁ y xy.symm yz, fun σ m => z₁ σ (ne m hx) (ne m hz)⟩)
    obtain rfl : o = 0 := by simpa using fo
    refine ⟨y, hy, (k · + 1), G, _, conj g, wz y (by simp), by beta_reduce; omega, fun σ n => by have := hi σ n; beta_reduce; omega, fun s => ?_⟩
    rw [← v, dg, ← 𝒯.π_recip]; simp; field_simp
  obtain ⟨χ, k, e, hi, lo⟩ := exists_big 𝒯 C (Finset.nonempty_coe_sort.1 (Companions₂.RigidExponentials.rigid K t)) ⟨x, Finset.mem_compl.2 hx⟩ (B + b.natAbs + (w i).natAbs)
  have pg (d m) := H _ ⟨d, _, type (χ := χ) (k := k) (fun u _ => val e u) i⟩ true m (fun σ m => by have := hi σ m; omega)
    (by rw [if_pos rfl]; exact fun σ m => by have := lo σ m; omega) i (fun _ => rfl) fun u => by simp only [can, val e, neg_add_cancel_right, if_true, mul_one]
  have nu : cmType K t ≠ .univ := fun h => hx (Finset.eq_univ_iff_forall.1 h x)
  obtain ⟨G, o, -, -, e₁, g⟩ := (pg d₁ (by simp)).good t₁ nu subset_rfl fun σ m => z₁ σ (ne m hx) (ne m hz)
  obtain ⟨G', o', -, -, e₂, g'⟩ := (pg d₂ (by simp)).good t₂ nu subset_rfl fun σ m => z₂ σ (ne m hy) (ne m hz)
  rw [← inv_mul_cancel_right χ (ξ i)] at e
  refine ⟨k, G, G', ⟨o, e ▸ conj g⟩, ⟨o', e ▸ conj g'⟩, LinearIndependent.pair_iff.2 fun a c rel => ?_,
    fun σ m => by have := hi σ m; omega, fun σ m => by have := lo σ m; omega⟩
  have key (σ) : a * k₁ σ + c * k₂ σ = 0 := (wt_eq_of_units (1 : Kˣ →ₜ* Cˣ) (fun σ => a * k₁ σ + c * k₂ σ) fun u h => by
    have := congrFun rel u
    simp only [Pi.add_apply, Pi.smul_apply, e₁, e₂, dlog_unit t₁ h, dlog_unit t₂ h] at this
    simpa [Finset.mul_sum, Finset.sum_add_distrib] using this.symm).symm.trans (L.wt_one σ)
  have := Sen.char0 p C
  exact ⟨by simpa [z₂ x xy xz', n₁] using key x, by simpa [z₁ y xy.symm yz, n₂] using key y⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
