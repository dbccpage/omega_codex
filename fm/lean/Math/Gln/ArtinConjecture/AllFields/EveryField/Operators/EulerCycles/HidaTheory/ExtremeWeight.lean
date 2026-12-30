import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernelDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.TranslationTwist
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues.Integers
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Matrix ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
open ArtinSoluble.L.Loc (Curve Model Weight algHom embIn)

section
variable {N : ℕ} (𝒱 : Weight N) {C : Type} [Field C] [CharZero C] (w : ℤ)

def cf (A : Matrix 𝒱.d 𝒱.d C) (g : Matrix (Fin N) (Fin N) C) : C := g.det ^ (𝒱.shift + w) * (A * 𝒱.ρ g).trace

variable (C) in
theorem exists_high : ∃ A : Matrix 𝒱.d 𝒱.d C, cf 𝒱 w A 1 = 1 ∧
    (∀ b g : Matrix (Fin N) (Fin N) C, b.det ≠ 0 → (∀ i j, i < j → b i j = 0) → cf 𝒱 w A (b * g) = (∏ i, b i i ^ (𝒱.wt i + i + w)) * cf 𝒱 w A g) ∧
    ∀ u g : Matrix (Fin N) (Fin N) C, (∀ i j, j ≤ i → u i j = (1 : Matrix (Fin N) (Fin N) C) i j) → cf 𝒱 w A (g * u) = cf 𝒱 w A g := by
  obtain ⟨u, z, h⟩ := 𝒱.exists_covec
  obtain ⟨A, hA⟩ : ∃ A : Matrix 𝒱.d 𝒱.d C, ∀ M : Matrix 𝒱.d 𝒱.d C, (A * M).trace = ((u ⬝ᵥ 𝒱.vec : ℤ) : C)⁻¹ * (fun i => (u i : C)) ⬝ᵥ M *ᵥ fun i => (𝒱.vec i : C) :=
    ⟨((u ⬝ᵥ 𝒱.vec : ℤ) : C)⁻¹ • vecMulVec (fun i => (𝒱.vec i : C)) fun i => (u i : C), fun M => by
      rw [Matrix.smul_mul, trace_smul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (M *ᵥ _)]; rfl⟩
  refine ⟨A, ?_, fun b g n lo => ?_, fun x g up => ?_⟩
  · rw [cf, hA, h]; simp [submatrix_one _ (Fin.castLE_injective _), z]
  · have mi (i : Fin N) : ((b * g).submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det =
        (∏ j, if j ≤ i then b j j else 1) * (g.submatrix (Fin.castLE i.2) (Fin.castLE i.2)).det := by
      have out (j) (n : j ∉ Set.range (Fin.castLE i.2)) : i < j := not_le.1 fun l => n ⟨⟨j, Nat.lt_succ_of_le l⟩, rfl⟩
      have le (j) : Fin.castLE i.2 j ≤ i := Nat.le_of_lt_succ j.2
      rw [← Fintype.prod_of_injective _ (Fin.castLE_injective i.2) (fun j => b.submatrix (Fin.castLE i.2) (Fin.castLE i.2) j j) _
        (fun j n => if_neg (out j n).not_ge) fun j => (if_pos (le j)).symm, ← det_of_lowerTriangular _ (by exact fun _ _ l => lo _ _ l), ← det_mul]
      congr 1; ext x y
      simp only [submatrix_apply, Matrix.mul_apply]
      exact (Fintype.sum_of_injective _ (Fin.castLE_injective i.2) _ _ (fun j n => by rw [lo _ _ ((le x).trans_lt (out j n)), zero_mul]) fun _ => rfl).symm
    have tel (m) (le : m ≤ N) : (∑ i : Fin N, if m ≤ i.1 then 𝒱.hw i - (if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0) else 0) = if h : m < N then 𝒱.hw ⟨m, h⟩ else 0 := by
      induction le using Nat.decreasingInduction with
      | self => simp [fun i : Fin N => i.2.not_ge]
      | of_succ m l ih =>
        have e (i : Fin N) (x : ℕ) : (if m ≤ i.1 then x else 0) = (if i = ⟨m, l⟩ then x else 0) + if m + 1 ≤ i.1 then x else 0 := by
          simp only [Fin.ext_iff]; split_ifs <;> omega
        simp only [e, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, if_true, dif_pos l]
        split_ifs with l'
        · have a := 𝒱.highestWeightEq ⟨m, l⟩; have b := 𝒱.highestWeightEq ⟨_, l'⟩; have := 𝒱.anti (a := ⟨m, l⟩) (b := ⟨_, l'⟩) m.lt_succ_self
          simp only at a b; omega
        · rfl
    have e : ∏ i : Fin N, (∏ j, if j ≤ i then b j j else 1) ^ (𝒱.hw i - if h : i.1 + 1 < N then 𝒱.hw ⟨_, h⟩ else 0) = ∏ j, b j j ^ 𝒱.hw j := by
      simp only [← Finset.prod_pow]
      refine Finset.prod_comm.trans (Finset.prod_congr rfl fun j _ => ?_)
      rw [← (tel j j.2.le).trans (dif_pos j.2), ← Finset.prod_pow_eq_pow_sum]; simp
    have dt := det_of_lowerTriangular b fun _ _ l => lo _ _ l
    rw [show ∏ i, b i i ^ (𝒱.wt i + i + w) = b.det ^ (𝒱.shift + w) * ∏ j, b j j ^ 𝒱.hw j by
      rw [dt, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i m => ?_
      rw [← zpow_natCast, ← zpow_add₀ (Finset.prod_ne_zero_iff.1 (dt.symm.trans_ne n) i m), ← 𝒱.highestWeightEq, Weight.shift]; congr 1; ring]
    simp only [cf, hA, h, mi, mul_pow, Finset.prod_mul_distrib, e, det_mul, mul_zpow]; ring
  · have t : x.BlockTriangular id := fun i j l => (up i j l.le).trans (one_apply_ne l.ne')
    simp only [cf, hA, map_mul, ← mulVec_mulVec, det_mul, det_of_upperTriangular t, show 𝒱.ρ x *ᵥ _ = _ from 𝒱.poly_vec C x t]; simp [up]

def expo (c : Prop) (i : Fin N) : ℤ := if c then 𝒱.wt i + i + w else 𝒱.wt i.rev + i.rev + w

variable (C) in
theorem exists_extreme (c : Prop) : ∃ (A : Matrix 𝒱.d 𝒱.d C) (H : GL (Fin N) C → C), (∀ a, cf 𝒱 w A (if c then inverseTranspose₇ a else a)⁻¹.val = H a) ∧
    (∀ a b : GL (Fin N) C, b.val.BlockTriangular id → H (a * b) = (∏ i, (if c then (b.val i i)⁻¹ else b.val i i) ^ (-expo 𝒱 w c i)) * H a) ∧
    ∀ l : GL (Fin N) C, (∀ i j, i ≤ j → l.val i j = (1 : Matrix (Fin N) (Fin N) C) i j) → H l = 1 := by
  obtain ⟨A, one, lo, up⟩ := exists_high 𝒱 C w
  by_cases h : c <;> simp only [expo, h, if_true, if_false]
  · refine ⟨A, fun a => cf 𝒱 w A a.valᵀ, fun a => by rw [← map_inv, val_inverseTranspose, inv_inv], fun a b t => ?_, fun l t => ?_⟩
    · simpa [-neg_add_rev] using lo b.valᵀ a.valᵀ (by simpa using b.det_ne_zero) fun _ _ l => t l
    · simpa [one] using up l.valᵀ 1 fun i j c => (t j i c).trans (congrFun₂ transpose_one i j)
  let r := reindexAlgEquiv C C (Fin.revPerm (n := N))
  let W : Matrix (Fin N) (Fin N) C := Fin.revPerm.toPEquiv.toMatrix
  have dt (g) : (r g).det = g.det := det_reindexAlgEquiv ..
  have e (g) : r g = W * g * W := by rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; rfl
  refine ⟨𝒱.ρ W * A * 𝒱.ρ W, fun a => cf 𝒱 w A (r a⁻¹.val), fun a => ?_, fun a b t => ?_, fun l t => ?_⟩
  · simp only [cf, dt]; simp only [e, map_mul, mul_assoc, trace_mul_comm (𝒱.ρ W)]
  · have := lo (r b.val) (r (a * b)⁻¹.val) ((dt _).trans_ne b.det_ne_zero) fun _ _ l => t (Fin.rev_lt_rev.2 l)
    rw [← map_mul, ← Units.val_mul, show b * (a * b)⁻¹ = a⁻¹ by group, ← Equiv.prod_comp Fin.revPerm] at this
    simp only [this, ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_eq_one, one_mul]
    intro i m
    rw [show r b.val (Fin.revPerm i) (Fin.revPerm i) = b.val i i by simp [r]]
    exact zpow_neg_mul_zpow_self _ (Finset.prod_ne_zero_iff.1 ((det_of_upperTriangular t).symm.trans_ne b.det_ne_zero) i m)
  · refine (up (r l.val) _ fun i j c => (t _ _ (Fin.rev_le_rev.2 c)).trans (by simp [one_apply])).symm.trans ?_
    rw [← map_mul, l.inv_mul, map_one, one]
end

open ArtinSoluble.L.Op (Quad AllEmbeddings)
open MC (𝕆 Ints)
open scoped MC PowerSeries
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra ℤ_[p] O] [ι : Ints p O] (X : Side p K) {T S : Set (Pl K)} {𝒱 : Weight N}
  {δ : Fin N → (Af K)ˣ →* Oˣ}

def em (v : P) (σ : ArtinSoluble.L.Emb p (𝒦 v)) : Af K →+* ℂ_[p] := (embIn ℂ_[p] σ).comp (𝔰.X.π v)

theorem em_eq (v σ) : ∃ f : _ →+* ℂ_[p], em 𝔰 v σ = f.comp (ev (𝔰.X.pl v)) :=
  ⟨(embIn ℂ_[p] σ).comp (𝔰.X.iso v).toRingHom, RingHom.ext fun _ => congrArg (embIn ℂ_[p] σ) (LocallyAlgebraicSpan.π_eq ..)⟩

def nv (v : P) : (Af K)ˣ →* ℂ_[p] := ∏ σ, (em 𝔰 v σ).toMonoidHom.comp (Units.coeHom _)

theorem localNorm_eq_prod_embeddings (v y) : nv 𝔰 v y = ∏ σ, em 𝔰 v σ y.val := MonoidHom.finset_prod_apply ..

theorem localNorm_part (v y) : nv 𝔰 v (part S y) = if 𝔰.X.pl v ∈ S then nv 𝔰 v y else 1 := by
  split_ifs with h <;> simp [localNorm_eq_prod_embeddings, em, LocallyAlgebraicSpan.π_eq, ev_part, h]

theorem e_int (x : ℤ_[p]) : ι.e (algebraMap _ O x) = algebraMap ℚ_[p] ℂ_[p] x := by
  refine congrFun (PadicInt.denseRange_natCast.equalizer (AddMonoidHomClass.continuous_of_bound (ι.e.comp (algebraMap ℤ_[p] O)) 1 fun x => ?_)
    (h := fun x : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] x) ((continuous_algebraMap ..).comp continuous_subtype_val) (funext fun n => by simp)) x
  by_cases z : x = 0
  · simp [z]
  rw [PadicInt.unitCoeff_spec z, map_mul, norm_mul, norm_mul, PadicInt.norm_units, one_mul, map_pow, map_natCast, norm_pow, norm_pow,
    ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact mul_le_mul_of_nonneg_right (MC.Val.norm_le p _) (by positivity)

def eu : Oˣ →* ℂ_[p] := ι.e.toMonoidHom.comp (Units.coeHom O)

include X in
theorem eps_near (S) : ∀ᶠ y in 𝓝 1, eu (eps p S O y) = ∏ v, if 𝔰.X.pl v ∈ S then nv 𝔰 v y else 1 := by
  have := X.totallyComplex
  have nm := congrFun <| (ArtinSoluble.Z.K.Ad.denseRange_algebraMap (k := K)).equalizer ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp EpsilonCharacter.continuous_adelicPadicNorm) (h := fun x => ∏ σ : AllEmbeddings 𝒦, em 𝔰 σ.1 σ.2 x)
    (continuous_finset_prod _ fun σ _ => (ArtinSoluble.L.Loc.cEmb σ.2).toLinearMap.continuous_of_finiteDimensional.comp (𝔰.X.cont _)) <| funext fun a => by
      simp only [Function.comp_apply, em, RingHom.comp_apply, ← ArtinSoluble.L.Op.Cl.ι_emb, EpsilonCharacter.adelicPadicNorm_algebraMap]
      simpa using congrArg Q.ι ((Algebra.norm_eq_prod_embeddings ℚ ℂ a).trans
        (Fintype.prod_equiv (𝔰.X.emb.trans (RingHom.equivRatAlgHom ..)) (𝔰.X.emb · a) _ fun _ => rfl).symm)
  filter_upwards [(EpsilonCharacter.isLocallyConstant_absv.comp_continuous (continuous_part S)).eventually_eq 1] with y e
  simp only [Function.comp_apply, map_one] at e nm
  simp only [← localNorm_part]
  change ι.e (eps p S O y).val = _
  rw [EpsilonCharacter.val_eps, e_int, EpsilonCharacter.eps_eq, e, Rat.cast_one, mul_one, nm, Fintype.prod_sigma]; simp only [localNorm_eq_prod_embeddings]

theorem wt_near {w} (lev : IsLev p T) (cls : IsClassical 𝔰 X T δ 𝒱 w) :
    ∀ᶠ t in 𝓝 1, eu (X.wt T δ t) = ∏ i, ∏ v, nv 𝔰 v (t i) ^ (-expo 𝒱 (w v) (𝔰.X.pl v ∈ X.P) i) := by
  have inc (v) (y : (Af K)ˣ) : 𝔰.X.inc v (y.map (𝔰.X.π v).toMonoidHom) = part {𝔰.X.pl v} y := Units.ext <| ArtinSoluble.Z.K.Ad.ev_ext fun u => by
    rw [𝔰.X.inc_eq, ev_part]; split_ifs with h
    · obtain rfl : u = _ := h
      exact (ArtinSoluble.L.Op.AdelicRules.ev_idele _).trans ((𝔰.X.iso v).symm_apply_eq.2 (LocallyAlgebraicSpan.π_eq ..))
    · exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne h _
  have sp (y : (Af K)ˣ) : part T y = part (T \ wild p K) y * ∏ v, part {𝔰.X.pl v} y := idele_ext fun u => by
    by_cases h : u ∈ wild p K
    · obtain ⟨v, rfl⟩ := (LocallyAlgebraicSpan.mem_wild_iff 𝔰).1 h
      simp [h, lev.wild h]
    · simp [h, show ∀ v, u ≠ 𝔰.X.pl v from fun v e => h (e ▸ LocallyAlgebraicSpan.place_mem_wild 𝔰 v)]
  have tp := (continuous_part (B := Af K) T).tendsto' 1 1 (map_one _)
  have key (i) : ∀ᶠ y in 𝓝 1, eu (δ i (part T y) * eps p X.P O (part T y) ^ i.1 * eps p X.Pᶜ O (part T y) ^ i.rev.1)⁻¹ =
      ∏ v, nv 𝔰 v y ^ (-expo 𝒱 (w v) (𝔰.X.pl v ∈ X.P) i) := by
    filter_upwards [tp.eventually (eps_near (O := O) 𝔰 X X.P), tp.eventually (eps_near (O := O) 𝔰 X X.Pᶜ), (cls.tame i).eventually_eq 1,
      eventually_all.2 fun v => ((Continuous.units_map (𝔰.X.π v).toMonoidHom (𝔰.X.cont v)).tendsto' 1 1 (map_one _)).eventually (cls.wild v i),
      eventually_all.2 fun v => eps_near (O := O) 𝔰 X {𝔰.X.pl v}] with y a b c d e
    have e (v) : eu (eps p .univ O (part {𝔰.X.pl v} y)) = nv 𝔰 v y := by simpa [eps] using e v
    simp only [inc, Function.comp_apply, map_one] at c d
    simp only [map_inv, map_mul, map_pow, a, b, localNorm_part, fun v => lev.wild (LocallyAlgebraicSpan.place_mem_wild 𝔰 v), if_true]
    simp only [sp, map_mul, c, one_mul, map_prod, d, map_zpow, e, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : 𝔰.X.pl v ∈ X.P <;> simp only [expo, h, Set.mem_compl_iff, not_true, not_false_iff, if_true, if_false, _root_.zpow_neg,
      zpow_add₀ ((Group.isUnit y).map (nv 𝔰 v)).ne_zero, one_pow, mul_one, zpow_natCast] <;> ring
  filter_upwards [eventually_all.2 fun i => ((continuous_apply i).tendsto (1 : Fin N → (Af K)ˣ)).eventually (key i)] with t e
  simp only [wt_apply, map_prod, e]

theorem wildPlacesProduct_val (f : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]) (g : GA K N) : wildPlacesProduct 𝔰 f g.val = ∏ v, f v (g.map (𝔰.X.π v)) :=
  Finset.prod_congr rfl fun v _ => ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_val _ (g.map (𝔰.X.π v))

variable (𝒱) in
theorem exists_top (w : P → ℤ) (lev : IsLev p T) : ∃ α ∈ auxiliaryInstance 𝔰 𝒱 (w ·.1),
    (∀ a b t, X.IsTri (part T b) t → α (X.nat (a * b)).val = (∏ i, ∏ v, nv 𝔰 v (t i) ^ (-expo 𝒱 (w v) (𝔰.X.pl v ∈ X.P) i)) * α (X.nat a).val) ∧
    ∀ l : GA K N, (∀ i j, i ≤ j → l.val i j = (1 : Mat K N N) i j) → α (X.nat l).val = 1 := by
  choose A H eq mul one using fun v => exists_extreme 𝒱 ℂ_[p] (w v) (𝔰.X.pl v ∈ X.P)
  have e (v) (g) : mc 𝒱 (w ·.1) v (𝒱.tens fun _ => A v) g = ∏ σ : ArtinSoluble.L.Emb p (𝒦 v), cf 𝒱 (w v) (A v) (g.map (embIn ℂ_[p] σ))⁻¹.val := by
    have tr (B : ArtinSoluble.L.Emb p (𝒦 v) → Matrix 𝒱.d 𝒱.d ℂ_[p]) : (𝒱.tens B).trace = ∏ σ, (B σ).trace := (Fintype.prod_sum fun σ u => B σ u u).symm
    simp only [mc, ← map_inv (GeneralLinearGroup.map _)]
    generalize g⁻¹ = g
    rw [show 𝒱.loc (algHom fun _ => w v) g = (algHom (fun _ => w v) g.det).val • 𝒱.tens fun σ => 𝒱.rep (g.map (embIn ℂ_[p] σ)) from rfl,
      Matrix.mul_smul, trace_smul, ← map_mul, tr, ArtinSoluble.L.Loc.algHom_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [show embIn ℂ_[p] σ g.det.val = (g.map (embIn ℂ_[p] σ)).val.det from RingHom.map_det .., Pi.mul_apply]
    generalize g.map (embIn ℂ_[p] σ) = g
    simp [cf, Weight.rep, zpow_add₀ g.det_ne_zero]; ring
  have e (a : GA K N) : wildPlacesProduct 𝔰 (fun v => mc 𝒱 (w ·.1) v (𝒱.tens fun _ => A v)) (X.nat a).val = ∏ v, ∏ σ, H v (a.map (em 𝔰 v σ)) := by
    simp only [wildPlacesProduct_val, e, ← eq]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun σ _ => congrArg (fun g : GL (Fin N) ℂ_[p] => cf 𝒱 (w v) (A v) g⁻¹.val) ?_
    obtain ⟨f, e⟩ := em_eq 𝔰 v σ
    change (X.nat a).map (em 𝔰 v σ) = _
    rw [e]
    refine (congrArg (GeneralLinearGroup.map f) (evalGL_nat X _ a)).trans ?_
    split_ifs; exacts [map_inverseTranspose₃ .., rfl]
  refine ⟨_, ⟨fun v => 𝒱.tens fun _ => A v, rfl⟩, fun a b t tri => ?_, fun l lo => ?_⟩
  · rw [Finset.prod_comm]; simp only [e, localNorm_eq_prod_embeddings, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    obtain ⟨f, e⟩ := em_eq 𝔰 v σ
    obtain ⟨up, dg⟩ := (isTri_iff X).1 tri
    have pt (i j) : (GeneralLinearGroup.map (em 𝔰 v σ) b).val i j = em 𝔰 v σ ((part T b).val i j) := by
      rw [e]; exact congrArg f (congrFun₂ ((map_part T _ b).trans (if_pos (lev.wild (LocallyAlgebraicSpan.place_mem_wild 𝔰 v)))) i j).symm
    rw [map_mul, mul _ _ _ fun i j l => by rw [pt, up l, map_zero]]
    simp only [pt, dg]
    simp only [e, RingHom.comp_apply, ← val_evalUnits, evalUnits_mix]
    split_ifs <;> simp
  · exact (e l).trans (Finset.prod_eq_one fun v _ => Finset.prod_eq_one fun σ _ => one v _ fun i j c => (congrArg (em 𝔰 v σ) (lo i j c)).trans (by simp [one_apply]))

variable (𝒱) in
def coefficientSpan (w : AllEmbeddings 𝒦 → ℤ) : Submodule ℂ_[p] (GA K N → ℂ_[p]) := (Submodule.span ℂ_[p] (auxiliaryInstance 𝔰 𝒱 w)).map (LinearMap.funLeft _ _ Units.val)

variable {w : AllEmbeddings 𝒦 → ℤ}

theorem coefficientSpan_fg : (coefficientSpan 𝔰 𝒱 w).FG := by
  refine (Submodule.fg_span (Set.finite_range fun (i : (∀ v, ArtinSoluble.L.Emb p (𝒦 v) → 𝒱.d) × ∀ v, ArtinSoluble.L.Emb p (𝒦 v) → 𝒱.d) (g : GA K N) => ∏ v, 𝒱.loc (algHom (w ⟨v, ·⟩)) (g.map (𝔰.X.π v))⁻¹ (i.1 v) (i.2 v))).of_le
    ((Submodule.map_span_le ..).2 ?_)
  rintro _ ⟨C, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => ∏ v, C v (i.2 v) (i.1 v), funext fun g => ?_⟩
  simp only [LinearMap.funLeft_apply, wildPlacesProduct_val, mc, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Fintype.sum_prod_type_right,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem coefficientSpan_le_comap_translate (g g' : GA K N) : coefficientSpan 𝔰 𝒱 w ≤ (coefficientSpan 𝔰 𝒱 w).comap (LinearMap.funLeft _ _ (g * · * g')) :=
  (Submodule.map_span_le ..).2 fun _ m => ⟨_, Submodule.subset_span (translate_mem_matrixCoeffs 𝔰 m g g'), rfl⟩

theorem coefficientSpan_le_continuousSubmodule : coefficientSpan 𝔰 𝒱 w ≤ continuousSubmodule _ _ _ := (Submodule.map_span_le ..).2 <| by
  rintro _ ⟨C, rfl⟩
  refine Continuous.congr (continuous_finset_prod _ fun v _ => ?_) fun g => (wildPlacesProduct_val 𝔰 _ g).symm
  have c {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing B] (f : A →+* B) (c : Continuous f) :
    Continuous fun g : GL (Fin N) A => (g.map f)⁻¹ := (Continuous.units_map (f.mapMatrix (m := Fin N)).toMonoidHom (continuous_id.matrix_map c)).inv
  have := ((continuous_const (y := C v)).matrix_mul ((𝒱.continuous_loc (algHom (w ⟨v, ·⟩))).comp' (c _ (𝔰.X.cont v)))).matrix_trace
  simpa only [mc] using this

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
