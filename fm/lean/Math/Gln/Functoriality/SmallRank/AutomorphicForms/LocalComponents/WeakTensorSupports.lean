import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalSupports
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem sat_one (gl : BaseChangeAndInduction.Glob) (v : AutomorphicTensorProduct.Pl k) : sat ((Hecke.one k).cusp.loc v) = {1} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cl2, -⟩ := gl k 1 (Hecke.one k).cusp v one_pos
  have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
  have e : localComponentClass (Hecke.one k).cusp v = ch 1 := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ v (Hecke.isLoc (Hecke.one k) v)]
    have := tw_cl (x := ptV k v) (lch (Hecke.one k) v) (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) v))
    refine this.symm.trans ?_
    rw [l1, tw_one]; exact AutomorphicTensorProduct.Ar.cl_triv1
  have := cl2 {0} (by rw [e, Multiset.map_singleton, BaseChangeAndInduction.nu_zero]; exact (cuspidal_charClass continuous_const).supp) (by simp)
  simpa using this.2

theorem satake_isobaric_one (gl : BaseChangeAndInduction.Glob) (v : AutomorphicTensorProduct.Pl k) : satI (oneI k) v = {1} := by
  simp only [satI, oneI, Multiset.singleton_bind]; exact sat_one gl v

theorem sup (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (gl : BaseChangeAndInduction.Glob) {X Z A : Isob k} (uX : Unit X) (uZ : Unit Z)
    (uA : Unit A) (h : IsWeakTensorProduct₂ X Z A) (r3 : rank A = rank X * rank Z) (u : AutomorphicTensorProduct.Pl k)
    {P Q : Multiset (Chr (ptV k u))} (hP : ∀ χ ∈ P, Continuous χ) (hQ : ∀ χ ∈ Q, Continuous χ)
    (eP : isobaricSupport X u = P.map ch) (eQ : isobaricSupport Z u = Q.map ch) : isobaricSupport A u = prC P Q := by
  obtain ⟨c, S, c0, -, hc, -⟩ := hL k A (oneI k) X Z uA AutomorphicTensorProduct.Ar.unit_one uX uZ
    (h.mono fun v e => by rw [satake_isobaric_one gl, AutomorphicTensorProduct.Ar.tens_one]; exact e)
  have G := psi_good u
  have H : ∀ χ : Chr (ptV k u), Continuous χ → MeromorphicEq (multisetGammaFactor ((isobaricSupport A u).map (tw χ)) {ch 1} (ψv u))
      fun s => c u * multisetGammaFactor ((isobaricSupport X u).map (tw χ)) (isobaricSupport Z u) (ψv u) s := fun χ kχ => by
    have := hc u χ kχ
    unfold isobaricTwistedLocalGamma at this
    rwa [isobaricSupport_one] at this
  have key := hC (ptV k u) (ψv u) (isobaricSupport A u) (isobaricSupport X u) (isobaricSupport Z u) (c u) G (cus_supI_isobaric _ _) (cus_supI_isobaric _ _)
    (cus_supI_isobaric _ _) (c0 u) H
  have cnt : ∀ μ : Chr (ptV k u), Continuous μ → (isobaricSupport A u).count (ch μ) = (prC P Q).count (ch μ) := fun μ kμ => by
    have := key μ⁻¹ (TensorLocalData.cont_inv' kμ)
    have e0 : (μ⁻¹)⁻¹ = μ := inv_inv μ
    rw [e0, eP, eQ, FF_map_ch_eq_sum_card_filter] at this
    rw [this, count_charProduct]
  have mem : ∀ d ∈ prC P Q, ∃ μ : Chr (ptV k u), Continuous μ ∧ d = ch μ := fun d m => by
    obtain ⟨α, a, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨β, b, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨_, (hP α a).mul (hQ β b), rfl⟩
  have le : prC P Q ≤ isobaricSupport A u := Multiset.le_iff_count.2 fun d => by
    by_cases m : d ∈ prC P Q
    · obtain ⟨μ, kμ, rfl⟩ := mem d m
      exact (cnt μ kμ).ge
    · simp [Multiset.count_eq_zero_of_notMem m]
  obtain ⟨R, eR⟩ := Multiset.le_iff_exists_add.1 le
  have r1 := AutomorphicTensorProduct.rk_isobaricSupport A u
  have r2 := rk_charProduct hP hQ
  have r4 := AutomorphicTensorProduct.rk_isobaricSupport X u
  have r5 := AutomorphicTensorProduct.rk_isobaricSupport Z u
  rw [eP, rk_map_ch_eq_card hP] at r4
  rw [eQ, rk_map_ch_eq_card hQ] at r5
  have r6 : rk (isobaricSupport A u) = rk (prC P Q) + rk R := by rw [eR]; simp [rk]
  have r7 : rk R = 0 := by rw [r1, r3, r2, ← r4, ← r5] at r6; omega
  have r8 : R = 0 := Multiset.eq_zero_of_forall_notMem fun c m => by
    have p : 0 < dm c := (cus_supI_isobaric A u c (by rw [eR]; exact Multiset.mem_add.2 (.inr m))).pos
    have := Multiset.sum_eq_zero_iff.1 r7 _ (Multiset.mem_map_of_mem _ m)
    omega
  rw [eR, r8, add_zero]

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]

theorem sph_exp (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary)
    (v : AutomorphicTensorProduct.Pl k) (hs : (π.loc v).Sph) : ∃ Z : Multiset ℂ, supp (localComponentClass π v) = Z.map (fun z => ch (nu _ z)) ∧
      sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, sph, -⟩ := gl k n π v hn
  obtain ⟨-, Z, hsat, hsupp⟩ := sph hs
  have hb := ((ex k n π v hn u).1 hs).1
  exact ⟨Z, hsupp, hsat, fun z hz => kb.re_bound (SymplecticTransfer.one_lt_residueCard₇ v) (hb _ (hsat ▸ Multiset.mem_map_of_mem _ hz))⟩

theorem sph_of (gl : BaseChangeAndInduction.Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl k) (Z : Multiset ℂ)
    (e : supp (localComponentClass π v) = Z.map fun z => ch (nu _ z)) (d : ∀ z ∈ Z, ∀ z' ∈ Z, |(z - z').re| < 1) :
    (π.loc v).Sph := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, sph', -⟩ := gl k n π v hn
  exact (sph' Z e d).1

theorem charProducts_normPower {x : WeilDeligneTheory.Pt} (Z₁ Z₂ : Multiset ℂ) :
    prC (Z₁.map (nu x)) (Z₂.map (nu x)) = (Z₁.bind fun a => Z₂.map fun b => a + b).map fun z => ch (nu x z) := by
  simp only [prC, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, nu_add]

theorem map_nu {x : WeilDeligneTheory.Pt} (Z : Multiset ℂ) : (Z.map (nu x)).map ch = Z.map fun z => ch (nu x z) := by
  rw [Multiset.map_map]; rfl

theorem nu_cont' {x : WeilDeligneTheory.Pt} (Z : Multiset ℂ) : ∀ χ ∈ Z.map (nu x), Continuous χ := fun χ h => by
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 h; exact nu_cont z

theorem re_of_nu {x : WeilDeligneTheory.Pt} {z z' : ℂ} (h : ch (nu x z) = ch (nu x z')) : z.re = z'.re :=
  kb.re_eq x fun a => by rw [charClass_injective h]

theorem weakBaseChange_one₂ {K K' : Fld} [NumberField K] [NumberField K'] (gl : BaseChangeAndInduction.Glob) (h : K ≤ K') :
    WBC h (oneI K) (oneI K') := Eventually.of_forall fun w => by
  rw [satake_isobaric_one gl, satake_isobaric_one gl]; simp

theorem support_characters_baseChange_tower {K K' : Fld} [NumberField K] [NumberField K'] (S : da.Sp) (t : FieldTower₃ K K') (h : K ≤ K')
    {A : Isob K} {A' : Isob K'} (uA : Unit A) (uA' : Unit A') (b : WBC h A A') (w : AutomorphicTensorProduct.Pl K') {v : AutomorphicTensorProduct.Pl K}
    (hv : und h w = v) {X : Multiset (Chr (ptV K v))} (hX : ∀ χ ∈ X, Continuous χ) (e : isobaricSupport A v = X.map ch) :
    isobaricSupport A' w = X.map fun χ => ch (cN h w χ) := by
  obtain ⟨F, f1, f2⟩ := da.support_baseChange_tower_determined S t h w v hv
  have F1 : F (ch 1) = {ch 1} := by
    have := f1 (oneI K) (oneI K') AutomorphicTensorProduct.Ar.unit_one AutomorphicTensorProduct.Ar.unit_one (weakBaseChange_one₂ S.glob h)
    rw [isobaricSupport_one, isobaricSupport_one, Multiset.singleton_bind] at this
    exact this.symm
  rw [f1 A A' uA uA' b, e, Multiset.bind_map]
  refine (Multiset.bind_congr fun χ hχ => ?_).trans (Multiset.bind_singleton _ _)
  have c1 : Cu (ch (1 : Chr (ptV K v))) := cuspidal_charClass continuous_const
  have := (f2 _ c1).2 χ (hX χ hχ)
  rw [twist_charClass, F1, Multiset.map_singleton, twist_charClass] at this
  have e1 : ∀ {x : WeilDeligneTheory.Pt} (ψ : Chr x), ψ * 1 = ψ := fun ψ => MonoidHom.ext fun _ => mul_one _
  rwa [e1, e1] at this

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K : Fld} [NumberField K] {m n : ℕ}

theorem re_zero {q : ℝ} (hq : 1 < q) {z : ℂ} (h : ‖(q : ℂ) ^ (-z)‖ = 1) : z.re = 0 := by
  have q0 : 0 < q := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Complex.neg_re] at h
  have := congrArg Real.log h
  rw [Real.log_rpow q0, Real.log_one] at this
  have := (mul_eq_zero.1 this).resolve_right (Real.log_pos hq).ne'
  linarith

theorem unr_Z {x : WeilDeligneTheory.Pt} {S : Multiset (Cl x)} (h : UnrS S) : ∃ Z : Multiset ℂ, S = Z.map fun z => ch (nu x z) := by
  choose! f hf using h
  refine ⟨S.map f, ?_⟩
  rw [Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id S]
  exact Multiset.map_congr rfl fun a ha => hf a ha

theorem support_singleton_eq_support_class {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport {cf π hn} v = supp (localComponentClass π v) := by
  simp [isobaricSupport]

theorem support_weakTensor_eq_sum_exponents (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (gl : BaseChangeAndInduction.Glob) {π : Cusp K (Fin m)} {π' : Cusp K (Fin n)}
    {A : Cusp K (Fin (m * n))} (hm : 0 < m) (hn : 0 < n) (hmn : 0 < m * n) (uπ : π.Unitary) (uπ' : π'.Unitary)
    (uA : A.Unitary) (W : IsWeakTensorProduct₂ {cf π hm} {cf π' hn} {cf A hmn}) (v : AutomorphicTensorProduct.Pl K) {Z₁ Z₂ : Multiset ℂ}
    (e1 : supp (localComponentClass π v) = Z₁.map fun z => ch (nu _ z)) (e2 : supp (localComponentClass π' v) = Z₂.map fun z => ch (nu _ z)) :
    supp (localComponentClass A v) = (Z₁.bind fun a => Z₂.map fun b => a + b).map fun z => ch (nu _ z) := by
  rw [← support_singleton_eq_support_class A hmn, ← charProducts_normPower]
  refine sup hL hC gl (AutomorphicTensorProduct.Ar.unit_one' uπ) (AutomorphicTensorProduct.Ar.unit_one' uπ') (AutomorphicTensorProduct.Ar.unit_one' uA) W (by simp [rank]) v
    (nu_cont' Z₁) (nu_cont' Z₂) ?_ ?_
  · rw [support_singleton_eq_support_class, e1, map_nu]
  · rw [support_singleton_eq_support_class, e2, map_nu]

theorem bind_re {Z₁ Z₂ : Multiset ℂ} {p : ℂ → Prop} (h : ∀ a ∈ Z₁, ∀ b ∈ Z₂, p (a + b)) :
    ∀ z ∈ Z₁.bind (fun a => Z₂.map fun b => a + b), p z := fun z hz => by
  obtain ⟨a, ha, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
  exact h a ha b hb

theorem lg1 (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) {π : Cusp K (Fin m)}
    {π' : Cusp K (Fin n)} {A : Cusp K (Fin (m * n))} {P : Ideal Zb} (uπ : π.Unitary) (uπ' : π'.Unitary)
    (uA : A.Unitary) (W : IsWeakTensorProduct₃ π π' A) : Sph π P → Sph π' P → (IsTemperedSpherical π P ∨ IsTemperedSpherical π' P) → Sph A P := by
  obtain ⟨hm, hn, hmn, W⟩ := W
  rintro ⟨hP, s1⟩ ⟨hP2, s2⟩ T
  obtain ⟨Z₁, e1, t1, b1⟩ := sph_exp gl ex π hm uπ _ s1
  obtain ⟨Z₂, e2, t2, b2⟩ := sph_exp gl ex π' hn uπ' _ s2
  refine ⟨hP, sph_of gl A hmn _ _ (support_weakTensor_eq_sum_exponents hL hC gl hm hn hmn uπ uπ' uA W _ e1 e2) ?_⟩
  have q1 := SymplecticTransfer.one_lt_residueCard₇ (pt K P hP).v
  have z1 : IsTemperedSpherical π P → ∀ a ∈ Z₁, a.re = 0 := fun ⟨_, h⟩ a ha =>
    re_zero q1 (h hP _ (t1 ▸ Multiset.mem_map_of_mem _ ha))
  have z2 : IsTemperedSpherical π' P → ∀ a ∈ Z₂, a.re = 0 := fun ⟨_, h⟩ a ha =>
    re_zero q1 (h hP _ (t2 ▸ Multiset.mem_map_of_mem _ ha))
  refine bind_re fun a ha b hb => bind_re fun a' ha' b' hb' => ?_
  have x1 := abs_lt.1 (b1 a ha); have x2 := abs_lt.1 (b1 a' ha')
  have y1 := abs_lt.1 (b2 b hb); have y2 := abs_lt.1 (b2 b' hb')
  simp only [Complex.sub_re, Complex.add_re]
  rcases T with T | T
  · rw [z1 T a ha, z1 T a' ha']; rw [abs_lt]; constructor <;> linarith
  · rw [z2 T b hb, z2 T b' hb']; rw [abs_lt]; constructor <;> linarith

theorem lg2 (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (gl : BaseChangeAndInduction.Glob) {π : Cusp K (Fin m)}
    {π' : Cusp K (Fin n)} {A : Cusp K (Fin (m * n))} {P : Ideal Zb} (uπ : π.Unitary) (uπ' : π'.Unitary)
    (uA : A.Unitary) (W : IsWeakTensorProduct₃ π π' A) : HasIwahoriFixedVector π P → HasIwahoriFixedVector π' P → HasIwahoriFixedVector A P := by
  obtain ⟨hm, hn, hmn, W⟩ := W
  rintro ⟨hP, s1⟩ ⟨hP2, s2⟩
  have g := fun {r : ℕ} (ρ : Cusp K (Fin r)) (hr : 0 < r) => (gl K r ρ (pt K P hP).v hr).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Z₁, e1⟩ := unr_Z ((g π hm).2 s1)
  obtain ⟨Z₂, e2⟩ := unr_Z ((g π' hn).2 s2)
  refine ⟨hP, (g A hmn).1 ?_⟩
  rw [support_weakTensor_eq_sum_exponents hL hC gl hm hn hmn uπ uπ' uA W _ e1 e2]
  intro a ha
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨z, rfl⟩

theorem lg3 (S : da.Sp) (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) {π : Cusp K (Fin m)}
    {π' : Cusp K (Fin n)} {A : Cusp K (Fin (m * n))} {P : Ideal Zb} (uπ : π.Unitary) (uπ' : π'.Unitary)
    (uA : A.Unitary) (W : IsWeakTensorProduct₃ π π' A) (K' : Fld) [NumberField K'] (A' : Cusp K' (Fin (m * n))) (t : FieldTower₃ K K')
    (uA' : A'.Unitary) (B : IsWeakBaseChangeOf A A') : Sph π P → Sph π' P → Sph A' P → Sph A P := by
  obtain ⟨hm, hn, hmn, W⟩ := W
  obtain ⟨h, hmn', b⟩ := B
  rintro ⟨hP, s1⟩ ⟨hP2, s2⟩ ⟨hP3, s3⟩
  have gl := S.glob
  obtain ⟨Z₁, e1, -, -⟩ := sph_exp gl S.exp π hm uπ _ s1
  obtain ⟨Z₂, e2, -, -⟩ := sph_exp gl S.exp π' hn uπ' _ s2
  obtain ⟨Z₃, e3, -, b3⟩ := sph_exp gl S.exp A' hmn uA' _ s3
  have eA := support_weakTensor_eq_sum_exponents hL hC gl hm hn hmn uπ uπ' uA W _ e1 e2
  set Zs := Z₁.bind fun a => Z₂.map fun b => a + b
  have hv := ke.under_place_point_of_le K K' P hP h
  have eA' := support_characters_baseChange_tower S t h (AutomorphicTensorProduct.Ar.unit_one' uA) (AutomorphicTensorProduct.Ar.unit_one' uA') b _ hv (nu_cont' Zs)
    ((support_singleton_eq_support_class A hmn' _).trans (by rw [eA, map_nu]))
  replace eA' := (support_singleton_eq_support_class A' hmn' _).symm.trans eA'
  rw [e3, Multiset.map_map] at eA'
  have bd : ∀ z ∈ Zs, |z.re| < 1 / 2 := fun z hz => by
    have : ch (cN h (pt K' P hP).v (nu (ptV K (pt K P hP).v) z)) ∈
        Z₃.map fun z => ch (nu (ptV K' (pt K' P hP).v) z) := by
      rw [eA']; exact Multiset.mem_map_of_mem (fun z => ch (cN h (pt K' P hP).v (nu (ptV K (pt K P hP).v) z))) hz
    obtain ⟨z', hz', e⟩ := Multiset.mem_map.1 this
    rw [characterCompNorm_nu hv] at e
    rw [← re_of_nu e]; exact b3 z' hz'
  refine ⟨hP, sph_of gl A hmn _ _ eA fun z hz z' hz' => ?_⟩
  have a1 := abs_lt.1 (bd z hz); have a2 := abs_lt.1 (bd z' hz')
  rw [Complex.sub_re, abs_lt]; constructor <;> linarith

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

theorem exists_meromorphicOrderAt_eq_nat_of_analytic {F : ℂ → ℂ} {s : ℂ} (an : AnalyticAt ℂ F s) (m : meromorphicOrderAt F s ≠ ⊤) :
    ∃ p : ℕ, meromorphicOrderAt F s = ((p : ℤ) : WithTop ℤ) ∧ (F s ≠ 0 → p = 0) := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 m
  have h1 := an.meromorphicOrderAt_nonneg
  rw [← hk] at h1
  have k0 : 0 ≤ k := by exact_mod_cast h1
  lift k to ℕ using k0
  refine ⟨k, hk.symm, fun h0 => ?_⟩
  rw [an.meromorphicOrderAt_eq, an.analyticOrderAt_eq_zero.2 h0] at hk
  simpa using hk

variable {x : WeilDeligneTheory.Pt} {ψ : AddChar x.K Circle} {a b : Cl x} {P Pd : ℂ[X]} {ε : ℂ → ℂ}

theorem exists_meromorphicOrderAt_gamma_eq_sub (G : GoodPsi x ψ) (d : IsClassRankinSelbergData ψ a b P Pd ε) (s : ℂ) : ∃ p q : ℕ,
    meromorphicOrderAt (BaseChangeAndInduction.gam a b ψ) s = (((p : ℤ) - q : ℤ) : WithTop ℤ) ∧ (evq x.v P s ≠ 0 → p = 0) ∧
      (evq x.v Pd (1 - s) ≠ 0 → q = 0) := by
  have mo := IsClassRankinSelbergData.mono G d
  have mε := meromorphic_of_mono mo
  have mP := isMeromorphicNowhereLocallyZero_evalQPow (x := x) d.one.1
  have mPd := (isMeromorphicNowhereLocallyZero_evalQPow (x := x) d.one.2).refl 1
  obtain ⟨e, he, he0⟩ := exists_meromorphicOrderAt_eq_nat_of_analytic ((mono_diff mo).analyticAt s) (mε.2 s)
  obtain ⟨p, hp, hp0⟩ := exists_meromorphicOrderAt_eq_nat_of_analytic ((differentiable_evalQPow (x := x) P).analyticAt s) (mP.2 s)
  obtain ⟨q, hq, hq0⟩ := exists_meromorphicOrderAt_eq_nat_of_analytic (((differentiable_evalQPow (x := x) Pd).comp ((differentiable_const 1).sub differentiable_id)).analyticAt s)
    (mPd.2 s)
  have e0 := he0 (mo.ne s)
  refine ⟨p, q, ?_, hp0, hq0⟩
  rw [IsClassRankinSelbergData.gam G d, show (fun s => ε s * evq x.v P s / evq x.v Pd (1 - s)) =
    fun s => (ε s * evq x.v P s) * (evq x.v Pd (1 - s))⁻¹ from funext fun _ => div_eq_mul_inv _ _,
    (mε.mul mP).order_mul mPd.inv, mε.order_mul mP]
  have hi : meromorphicOrderAt (fun z => (evq x.v Pd (1 - z))⁻¹) s =
    -meromorphicOrderAt (fun z => evq x.v Pd (1 - z)) s := meromorphicOrderAt_inv
  rw [hi, he, hp, e0]
  erw [hq]
  norm_cast
  simp only [Int.subNatNat_eq_coe]
  push_cast
  ring

theorem twistMultiplicity_eq_zero {S : Multiset (Cl x)} {s : ℂ} (h : ∀ c ∈ S, tw (nu x s) c ≠ mirrorClass b) : FF S {b} s = 0 := by
  unfold FF ip
  rw [Multiset.map_singleton]
  refine Multiset.sum_eq_zero fun n hn => ?_
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hn
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hc'
  exact Multiset.count_eq_zero.2 (by simpa using h c hc)

theorem twistMultiplicity_pos {S : Multiset (Cl x)} {s : ℂ} {c : Cl x} (hc : c ∈ S) (e : tw (nu x s) c = mirrorClass b) :
    0 < FF S {b} s := by
  unfold FF ip
  rw [Multiset.map_singleton]
  refine Nat.pos_of_ne_zero fun hz => ?_
  have := Multiset.sum_eq_zero_iff.1 hz _ (Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hc))
  exact Multiset.count_eq_zero.1 this (by simp [e])

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]

theorem mul_one' {x : WeilDeligneTheory.Pt} (ψ : Chr x) : ψ * 1 = ψ := MonoidHom.ext fun _ => mul_one _

theorem chr_ext {x : WeilDeligneTheory.Pt} {χ χ' : Chr x} (h : ∀ a, (χ a : ℂ) = χ' a) : χ = χ' :=
  MonoidHom.ext fun a => Units.ext (h a)

theorem nu_pt (x : WeilDeligneTheory.Pt) (z w : ℂ) (a : x.Kˣ) : (nu x (z + w) a : ℂ) = nu x z a * nu x w a := by
  rw [nu_add]; rfl

theorem tw_back {x : WeilDeligneTheory.Pt} {c : Cl x} {χ : Chr x} {s : ℂ} (e : tw (nu x s) c = ch χ) : c = ch (χ * nu x (-s)) := by
  have := congrArg (tw (nu x (-s))) e
  rw [tw_tw, ← nu_add, neg_add_cancel, BaseChangeAndInduction.nu_zero, tw_one, twist_charClass] at this
  rw [this]; congr 1; exact chr_ext fun a => mul_comm _ _

theorem exp_bd (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (hD : BaseChangeAndInduction.DivLoc) {π : CF k} (u : π.f.Unitary) {v : AutomorphicTensorProduct.Pl k}
    {μ : Chr (ptV k v)} (cμ : Continuous μ) (hm : ch μ ∈ supp (localComponentClass π.f v))
    (h1 : ch (μ * nu _ 1) ∉ supp (localComponentClass π.f v)) (h2 : ch (μ * nu _ (-1)) ∉ supp (localComponentClass π.f v)) :
    ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(μ a : ℂ)‖ = ‖(nu _ z a : ℂ)‖ := by
  obtain ⟨s₀, ξ, N, N0, cξ, hN, rfl⟩ := BaseChangeAndInduction.SupportCharacterSeparation.fin_char cμ
  have uξ : ∀ a, ‖(ξ a : ℂ)‖ = 1 := fun a => Complex.norm_eq_one_of_pow_eq_one (n := N)
    (by rw [← Units.val_pow_eq_pow_val, hN]; rfl) N0.ne'
  have uξi : ∀ a, ‖((ξ⁻¹ : Chr (ptV k v)) a : ℂ)‖ = 1 := fun a => by
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv, uξ, inv_one]
  refine ⟨s₀, ?_, fun a => by rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, uξ, one_mul]⟩
  obtain ⟨a1, a2, G⟩ := BaseChangeAndInduction.SupportCharacterSeparation.pos gl π v
  have cξi : Continuous (ξ⁻¹ : Chr (ptV k v)) := TensorLocalData.cont_inv' cξ
  have cb := cuspidal_charClass cξi
  obtain ⟨P, Pd, ε, d⟩ := exists_classRankinSelbergData G a1 cb.pos a2 (cb.gp G)
  have d' : IsClassRankinSelbergData (ψv v) (localComponentClass π.f v) (ch (ξ⁻¹ * nu _ 0)) P Pd ε := by rwa [BaseChangeAndInduction.nu_zero, mul_one']
  have Z := BaseChangeAndInduction.SupportCharacterSeparation.zeros gl ex u cξi uξi d'
  have O : ∀ s, meromorphicOrderAt (BaseChangeAndInduction.gam (localComponentClass π.f v) (ch ξ⁻¹) (ψv v)) s =
      (((FF (supp (localComponentClass π.f v)) {ch ξ⁻¹} s : ℤ) - (FF (supp (localComponentClass π.f v)) {ch ξ⁻¹} (s - 1) : ℤ) : ℤ) : WithTop ℤ) :=
    fun s => by
      rw [(gam_supp G a1 cb.pos a2 (cb.gp G)).order s, cb.supp]
      exact (hD _ _ _ _ G (allCuspidal_support a1) (fun c hc => (Multiset.mem_singleton.1 hc) ▸ cb)).1 s
  have tb : mirrorClass (ch (ξ⁻¹ : Chr (ptV k v))) = ch ξ := by
    rw [classDual_character]; congr 1
  set S := supp (localComponentClass π.f v)
  have A : 0 < FF S {ch ξ⁻¹} (-s₀) := twistMultiplicity_pos hm (by
    rw [tb, twist_charClass]; congr 1
    refine chr_ext fun a => ?_
    have h := nu_pt (ptV k v) (-s₀) s₀ a
    rw [neg_add_cancel, BaseChangeAndInduction.nu_zero] at h
    simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.one_apply, Units.val_one] at h ⊢
    linear_combination (-(ξ a : ℂ)) * h)
  have B : FF S {ch ξ⁻¹} (-s₀ - 1) = 0 := twistMultiplicity_eq_zero fun c hc e => by
    rw [tb] at e
    refine h1 ?_
    rw [tw_back e] at hc
    convert hc using 2
    refine chr_ext fun a => ?_
    simp only [MonoidHom.mul_apply, Units.val_mul]
    rw [show -(-s₀ - 1) = s₀ + 1 by ring, nu_pt]; ring
  have C : FF S {ch ξ⁻¹} (1 - s₀) = 0 := twistMultiplicity_eq_zero fun c hc e => by
    rw [tb] at e
    refine h2 ?_
    rw [tw_back e] at hc
    convert hc using 2
    refine chr_ext fun a => ?_
    simp only [MonoidHom.mul_apply, Units.val_mul]
    rw [show -(1 - s₀) = s₀ + -1 by ring, nu_pt]; ring
  obtain ⟨p, q, hpq, hp0, -⟩ := exists_meromorphicOrderAt_gamma_eq_sub G d (-s₀)
  obtain ⟨p', q', hpq', -, hq0'⟩ := exists_meromorphicOrderAt_gamma_eq_sub G d (1 - s₀)
  rw [O, B] at hpq
  rw [O, C, show 1 - s₀ - 1 = -s₀ by ring] at hpq'
  have e1 := WithTop.coe_inj.1 hpq
  have e2 := WithTop.coe_inj.1 hpq'
  have p0 : p ≠ 0 := by omega
  have q0 : q' ≠ 0 := by omega
  have z1 : evq (ptV k v).v P (-s₀) = 0 := by_contra fun h => p0 (hp0 h)
  have z2 : evq (ptV k v).v Pd (1 - (1 - s₀)) = 0 := by_contra fun h => q0 (hq0' h)
  have r1 : ¬ (1 / 2 - (0 : ℂ).re ≤ (-s₀).re) := fun h => (Z (-s₀)).1 h z1
  have r2 : ¬ ((1 - s₀).re ≤ 1 / 2 - (0 : ℂ).re) := fun h => (Z (1 - s₀)).2 h z2
  simp only [Complex.zero_re, Complex.neg_re, Complex.sub_re, Complex.one_re, not_le] at r1 r2
  rw [abs_lt]; constructor <;> linarith

end PolarisedDeformation.kd2
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem pow_eq_pow_of_zmod_eq (x : ℂˣ) {e a b : ℕ} (hx : x ^ e = 1) (h : (a : ZMod e) = b) : x ^ a = x ^ b :=
  pow_eq_pow_iff_modEq.2 (Nat.ModEq.of_dvd (orderOf_dvd_of_pow_eq_one hx) ((ZMod.natCast_eq_natCast_iff _ _ _).1 h))

theorem zmod_eq_of_pow_eq_pow (x : ℂˣ) {e a b : ℕ} (hx : orderOf x = e) (h : x ^ a = x ^ b) : (a : ZMod e) = b :=
  (ZMod.natCast_eq_natCast_iff _ _ _).2 (hx ▸ pow_eq_pow_iff_modEq.1 h)

theorem idx {q e m i j : ℕ} (hc : q.Coprime e) (hq : orderOf (q : ZMod e) = m) (hi : i < m) (hj : j < m)
    (h : (q : ZMod e) ^ i = (q : ZMod e) ^ j) : i = j := by
  set u := ZMod.unitOfCoprime q hc
  have hu : (u : ZMod e) = q := ZMod.coe_unitOfCoprime q hc
  have h' : u ^ i = u ^ j := Units.ext (by push_cast; rw [hu]; exact h)
  have := pow_eq_pow_iff_modEq.1 h'
  rw [← orderOf_units, hu, hq] at this
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem prod_idx {H : Subgroup G} {ϑ ϑ' : G → ℂˣ} {e e' q m n i i' j j' : ℕ} (he : ∀ g ∈ H, ϑ g ^ e = 1)
    (he' : ∀ g ∈ H, ϑ' g ^ e' = 1) {g₀ g₀' : G} (h₀ : g₀ ∈ H) (h₀' : g₀' ∈ H) (o : orderOf (ϑ g₀) = e)
    (o' : orderOf (ϑ' g₀') = e') (c : e.Coprime e') (hc : q.Coprime e) (hc' : q.Coprime e') (hq : orderOf (q : ZMod e) = m)
    (hq' : orderOf (q : ZMod e') = n) (hi : i < m) (hi' : i' < m) (hj : j < n) (hj' : j' < n)
    (h : ∀ g ∈ H, ϑ g ^ q ^ i * ϑ' g ^ q ^ j = ϑ g ^ q ^ i' * ϑ' g ^ q ^ j') : i = i' ∧ j = j' := by
  have a := congrArg (· ^ e') (h g₀ h₀)
  simp only [mul_pow, ← pow_mul] at a
  rw [mul_comm (q ^ j) e', mul_comm (q ^ j') e', pow_mul (ϑ' g₀) e', pow_mul (ϑ' g₀) e', he' g₀ h₀, one_pow,
    one_pow, mul_one, mul_one] at a
  have b := zmod_eq_of_pow_eq_pow _ o a
  push_cast at b
  have ii : i = i' := idx hc hq hi hi' ((ZMod.unitOfCoprime e' c.symm).isUnit.mul_right_cancel
    (by rw [ZMod.coe_unitOfCoprime]; exact b))
  subst ii
  refine ⟨rfl, ?_⟩
  have d := mul_left_cancel (h g₀' h₀')
  have b' := zmod_eq_of_pow_eq_pow _ o' d
  push_cast at b'
  exact idx hc' hq' hj hj' b'

def rs (H : Subgroup G) (f : G → ℂ) : H → ℂ := fun g => f g

theorem nodup_orb {H : Subgroup G} {ϑ : G → ℂˣ} {e q m : ℕ} {g₀ : G} (h₀ : g₀ ∈ H) (o : orderOf (ϑ g₀) = e)
    (hc : q.Coprime e) (hq : orderOf (q : ZMod e) = m) : ((PolarisedDeformation.charPowerOrbit m q ϑ).map (rs H)).Nodup := by
  rw [PolarisedDeformation.charPowerOrbit, Multiset.map_map]
  refine Multiset.Nodup.map_on (fun i hi j hj hij => ?_) (Multiset.nodup_range m)
  have := congrFun hij ⟨g₀, h₀⟩
  simp only [Function.comp_apply, rs] at this
  have b := zmod_eq_of_pow_eq_pow _ o (Units.ext this)
  push_cast at b
  exact idx hc hq (Multiset.mem_range.1 hi) (Multiset.mem_range.1 hj) b

theorem tameType_mul_of_coprime {K : Fld} {P : Ideal Zb} {e e' : ℕ} {ϑ ϑ' : G → ℂˣ} (t : PolarisedDeformation.Tm K P e ϑ) (t' : PolarisedDeformation.Tm K P e' ϑ')
    (c : e.Coprime e') : PolarisedDeformation.Tm K P (e * e') (ϑ * ϑ') := by
  obtain ⟨h1, ⟨N, fN, sN⟩, p1, g₀, hg₀, o⟩ := t
  obtain ⟨h1', ⟨N', fN', sN'⟩, p1', g₀', hg₀', o'⟩ := t'
  refine ⟨fun a ha b hb => ?_, ⟨N ⊔ N', ?_, fun g hg hN => ?_⟩, fun g hg => ?_, g₀ ^ e' * g₀' ^ e,
    mul_mem (pow_mem hg₀ _) (pow_mem hg₀' _), ?_⟩
  · simp only [Pi.mul_apply]; rw [h1 a ha b hb, h1' a ha b hb]; exact mul_mul_mul_comm _ _ _ _
  · haveI := fN; haveI := fN'; infer_instance
  · rw [BaseChangeAndInduction.Q.gal_sup] at hN
    simp only [Pi.mul_apply, sN g hg hN.1, sN' g hg hN.2, mul_one]
  · rw [Pi.mul_apply, mul_pow, pow_mul, p1 g hg, one_pow, mul_comm e e', pow_mul, p1' g hg, one_pow, mul_one]
  · have hx := pow_mem hg₀ e'
    have hy := pow_mem hg₀' e
    rw [Pi.mul_apply, h1 _ hx _ hy, h1' _ hx _ hy, ke.hom_pow h1 hg₀, ke.hom_pow h1 hg₀', ke.hom_pow h1' hg₀,
      ke.hom_pow h1' hg₀', p1 _ hg₀', p1' _ hg₀, mul_one, one_mul]
    have ox : orderOf (ϑ g₀ ^ e') = e := by rw [Nat.Coprime.orderOf_pow (by rw [o]; exact c), o]
    have oy : orderOf (ϑ' g₀' ^ e) = e' := by rw [Nat.Coprime.orderOf_pow (by rw [o']; exact c.symm), o']
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ox, oy]; exact c), ox, oy]

theorem orderOf_mul_of_coprime {q e e' m n : ℕ} (c : e.Coprime e') (cm : m.Coprime n) (hq : orderOf (q : ZMod e) = m)
    (hq' : orderOf (q : ZMod e') = n) : orderOf (q : ZMod (e * e')) = m * n := by
  have e1 : ((ZMod.chineseRemainder c).toRingHom.toMonoidHom (q : ZMod (e * e'))) = ((q : ZMod e), (q : ZMod e')) :=
    (map_natCast (ZMod.chineseRemainder c) q).trans (Prod.ext (by simp) (by simp))
  rw [← orderOf_injective (ZMod.chineseRemainder c).toRingHom.toMonoidHom (ZMod.chineseRemainder c).injective, e1,
    Prod.orderOf_mk, hq, hq', cm.lcm_eq_mul]

end PolarisedDeformation.kd2
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing WeilDeligneTheory

theorem chineseRemainder_range_map_mod_eq_product_of_coprime {m n : ℕ} (cm : m.Coprime n) :
    (Multiset.range (m * n)).map (fun k => (k % m, k % n)) = Multiset.range m ×ˢ Multiset.range n := by
  have nd : ((Multiset.range (m * n)).map (fun k => (k % m, k % n))).Nodup := by
    refine Multiset.Nodup.map_on (fun a ha b hb e => ?_) (Multiset.nodup_range _)
    simp only [Prod.mk.injEq] at e
    have := (Nat.modEq_and_modEq_iff_modEq_mul cm).1 ⟨e.1, e.2⟩
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (Multiset.mem_range.1 ha), Nat.mod_eq_of_lt (Multiset.mem_range.1 hb)] at this
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset nd).2 fun p hp => ?_) ?_
  · obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hp
    have hk := Multiset.mem_range.1 hk
    have m0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hk
    exact Multiset.mem_product.2 ⟨Multiset.mem_range.2 (Nat.mod_lt _ m0), Multiset.mem_range.2 (Nat.mod_lt _ n0)⟩
  · simp

theorem rel_inj {α β γ : Type*} {r : α → β → Prop} {f : β → γ} {Y : Multiset α} {X : Multiset β}
    (h : Multiset.Rel r Y X) (hX : (X.map f).Nodup) {a a' : α} (ha : a ∈ Y) (ha' : a' ∈ Y)
    (hf : ∀ b b', r a b → r a' b' → f b = f b') : a = a' := by
  by_contra hne
  have h2 : a' ∈ Y.erase a := (Multiset.mem_erase_of_ne (Ne.symm hne)).2 ha'
  rw [← Multiset.cons_erase ha, ← Multiset.cons_erase h2] at h
  obtain ⟨b, X', rb, h', rfl⟩ := Multiset.rel_cons_left.1 h
  obtain ⟨b', X'', rb', -, rfl⟩ := Multiset.rel_cons_left.1 h'
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.nodup_cons] at hX
  exact hX.1 (by rw [hf b b' rb rb']; exact Multiset.mem_cons_self _ _)

theorem galoisChar_compNorm_on_inertia {K K₁ : Fld} [NumberField K] [NumberField K₁] (h : K ≤ K₁) (P : Ideal Zb) (hP : P.IsMaximal)
    (χ : BaseChangeAndInduction.Chr (pt K P hP)) : ∀ g ∈ Ine P ⊓ Gal K₁,
      chQ (pt K₁ P hP) (BaseChangeAndInduction.cN h (v := (pt K P hP).v) (pt K₁ P hP).v χ) g = chQ (pt K P hP) χ g := fun g hg => by
  lift g to (pt K₁ P hP).W using (weil.le (pt K₁ P hP)).1 hg
  have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  have hw : (g : G) ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := ((LocalCoefficients.wlf.weil.sub _ _ l).1.le g.2).1
  have n1 : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk K P hP) (AutomorphicRepresentationsGL.ptk K₁ P hP) h (weilReciprocityMap _ g) = weilReciprocityMap (AutomorphicRepresentationsGL.ptk K P hP) ⟨g, hw⟩ :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).trans (LocalCoefficients.wlf.rc.norm _ _ l ⟨g, hw⟩ g rfl).symm)
  exact (DefiniteUnitaryGroup.weilCharacter_apply (x := pt K₁ P hP) _ g).trans
    ((congrArg (fun z => ((χ z : ℂˣ) : ℂ)) n1).trans (DefiniteUnitaryGroup.weilCharacter_apply (x := pt K P hP) χ ⟨g, hw⟩).symm)

end PolarisedDeformation.kd2
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing WeilDeligneTheory

theorem chineseRemainder_orbX_bind_mul_eq_orbX_mul {H : Subgroup G} {ϑ ϑ' : G → ℂˣ} {e e' q m n : ℕ} (he : ∀ g ∈ H, ϑ g ^ e = 1)
    (he' : ∀ g ∈ H, ϑ' g ^ e' = 1) (hq : orderOf (q : ZMod e) = m) (hq' : orderOf (q : ZMod e') = n)
    (cm : m.Coprime n) :
    ((PolarisedDeformation.charPowerOrbit m q ϑ).bind fun ξ => (PolarisedDeformation.charPowerOrbit n q ϑ').map fun η g => ξ g * η g).map (rs H) =
      (PolarisedDeformation.charPowerOrbit (m * n) q (ϑ * ϑ')).map (rs H) := by
  set F : ℕ × ℕ → (H → ℂ) := fun p => rs H fun g => ((ϑ g ^ q ^ p.1 * ϑ' g ^ q ^ p.2 : ℂˣ) : ℂ)
  have L : ((PolarisedDeformation.charPowerOrbit m q ϑ).bind fun ξ => (PolarisedDeformation.charPowerOrbit n q ϑ').map fun η g => ξ g * η g).map (rs H) =
      (Multiset.range m ×ˢ Multiset.range n).map F := by
    simp only [PolarisedDeformation.charPowerOrbit, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, SProd.sprod, Multiset.product]
    refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, F, rs, Units.val_mul]
  have R : (PolarisedDeformation.charPowerOrbit (m * n) q (ϑ * ϑ')).map (rs H) =
      (Multiset.range (m * n)).map (F ∘ fun k => (k % m, k % n)) := by
    rw [PolarisedDeformation.charPowerOrbit, Multiset.map_map]
    refine Multiset.map_congr rfl fun k _ => funext fun g => ?_
    simp only [Function.comp_apply, F, rs, Pi.mul_apply, mul_pow]
    congr 2
    · refine pow_eq_pow_of_zmod_eq _ (he g g.2) ?_
      push_cast; rw [← hq, pow_mod_orderOf]
    · refine pow_eq_pow_of_zmod_eq _ (he' g g.2) ?_
      push_cast; rw [← hq', pow_mod_orderOf]
  rw [L, R, ← Multiset.map_map, chineseRemainder_range_map_mod_eq_product_of_coprime cm]

end PolarisedDeformation.kd2
end
end
section
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing WeilDeligneTheory

theorem mem_orb {m q : ℕ} {ϑ : G → ℂˣ} {ξ : G → ℂ} (h : ξ ∈ PolarisedDeformation.charPowerOrbit m q ϑ) :
    ∃ i < m, ξ = fun g => ((ϑ g ^ q ^ i : ℂˣ) : ℂ) := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 h; exact ⟨i, Multiset.mem_range.1 hi, rfl⟩

theorem galoisChar_mul_apply (x : WeilDeligneTheory.Pt) (χ χ' : BaseChangeAndInduction.Chr x) (g : G) : chQ x (χ * χ') g = chQ x χ g * chQ x χ' g := by
  rw [LocalCoefficients.Loc.chQ_mul]; rfl

theorem prod_data {x : WeilDeligneTheory.Pt} {H : Subgroup G} {Y₁ Y₂ : Multiset (BaseChangeAndInduction.Chr x)} {ϑ ϑ' : G → ℂˣ} {e e' q m n : ℕ}
    (r₁ : Multiset.Rel (fun χ ξ => ∀ g ∈ H, chQ x χ g = ξ g) Y₁ (PolarisedDeformation.charPowerOrbit m q ϑ))
    (r₂ : Multiset.Rel (fun χ ξ => ∀ g ∈ H, chQ x χ g = ξ g) Y₂ (PolarisedDeformation.charPowerOrbit n q ϑ'))
    (he : ∀ g ∈ H, ϑ g ^ e = 1) (he' : ∀ g ∈ H, ϑ' g ^ e' = 1) {g₀ g₀' : G} (h₀ : g₀ ∈ H) (h₀' : g₀' ∈ H)
    (o : orderOf (ϑ g₀) = e) (o' : orderOf (ϑ' g₀') = e') (c : e.Coprime e') (cm : m.Coprime n)
    (hc : q.Coprime e) (hc' : q.Coprime e') (hq : orderOf (q : ZMod e) = m) (hq' : orderOf (q : ZMod e') = n) :
    (∀ χ ∈ Y₁.bind (fun α => Y₂.map (α * ·)), ∀ χ' ∈ Y₁.bind (fun α => Y₂.map (α * ·)),
      (∀ g ∈ H, chQ x χ g = chQ x χ' g) → χ = χ') ∧
    Multiset.Rel (fun χ ξ => ∀ g ∈ H, chQ x χ g = ξ g) (Y₁.bind fun α => Y₂.map (α * ·))
      (PolarisedDeformation.charPowerOrbit (m * n) q (ϑ * ϑ')) := by
  refine ⟨fun χ hχ χ' hχ' heq => ?_, ?_⟩
  · obtain ⟨α, hα, hχ⟩ := Multiset.mem_bind.1 hχ
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hχ
    obtain ⟨α', hα', hχ'⟩ := Multiset.mem_bind.1 hχ'
    obtain ⟨β', hβ', rfl⟩ := Multiset.mem_map.1 hχ'
    obtain ⟨ξ, hξ, rξ⟩ := Multiset.exists_mem_of_rel_of_mem r₁ hα
    obtain ⟨i, hi, rfl⟩ := mem_orb hξ
    obtain ⟨ξ', hξ', rξ'⟩ := Multiset.exists_mem_of_rel_of_mem r₁ hα'
    obtain ⟨i', hi', rfl⟩ := mem_orb hξ'
    obtain ⟨η, hη, rη⟩ := Multiset.exists_mem_of_rel_of_mem r₂ hβ
    obtain ⟨j, hj, rfl⟩ := mem_orb hη
    obtain ⟨η', hη', rη'⟩ := Multiset.exists_mem_of_rel_of_mem r₂ hβ'
    obtain ⟨j', hj', rfl⟩ := mem_orb hη'
    have key : ∀ g ∈ H, ϑ g ^ q ^ i * ϑ' g ^ q ^ j = ϑ g ^ q ^ i' * ϑ' g ^ q ^ j' := fun g hg => Units.ext (by
      have := heq g hg
      rw [galoisChar_mul_apply, galoisChar_mul_apply, rξ g hg, rη g hg, rξ' g hg, rη' g hg] at this
      simpa only [Units.val_mul] using this)
    obtain ⟨rfl, rfl⟩ := prod_idx he he' h₀ h₀' o o' c hc hc' hq hq' hi hi' hj hj' key
    have ea : α = α' := rel_inj r₁ (f := rs H) (nodup_orb h₀ o hc hq) hα hα' fun b b' hb hb' =>
      funext fun g => ((hb g g.2).symm.trans (rξ g g.2)).trans ((rξ' g g.2).symm.trans (hb' g g.2))
    have eb : β = β' := rel_inj r₂ (f := rs H) (nodup_orb h₀' o' hc' hq') hβ hβ' fun b b' hb hb' =>
      funext fun g => ((hb g g.2).symm.trans (rη g g.2)).trans ((rη' g g.2).symm.trans (hb' g g.2))
    rw [ea, eb]
  · have r3 : Multiset.Rel (fun χ ξ => ∀ g ∈ H, chQ x χ g = ξ g) (Y₁.bind fun α => Y₂.map (α * ·))
        ((PolarisedDeformation.charPowerOrbit m q ϑ).bind fun ξ => (PolarisedDeformation.charPowerOrbit n q ϑ').map fun η g => ξ g * η g) :=
      Multiset.rel_bind (fun α ξ hαξ => Multiset.rel_map.2 (r₂.mono fun β _ η _ hβη g hg => by
        rw [galoisChar_mul_apply, hαξ g hg, hβη g hg])) r₁
    have r4 := Multiset.rel_map.1 (Multiset.rel_eq.2 (chineseRemainder_orbX_bind_mul_eq_orbX_mul (H := H) he he' hq hq' cm))
    exact kb.rel_comp (fun a b c h1 h2 g hg => (h1 g hg).trans (congrFun h2 ⟨g, hg⟩)) r3 r4

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem nu_ne (x : WeilDeligneTheory.Pt) {t : ℂ} (ht : t.re ≠ 0) (χ : BaseChangeAndInduction.Chr x) : χ * nu x t ≠ χ := fun h => by
  have a := congrArg (fun f : BaseChangeAndInduction.Chr x => ((f (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ)) h
  simp only [MonoidHom.mul_apply, Units.val_mul] at a
  have b : ((nu x t (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ) = 1 :=
    mul_left_cancel₀ (Units.ne_zero _) (a.trans (mul_one _).symm)
  have c := congrArg (‖·‖) b
  rw [AutomorphicTensorProduct.norm_nu, SymplecticTransfer.norm_unif, norm_one] at c
  have q1 := SymplecticTransfer.one_lt_residueCard₇ x.v
  have q0 : (0 : ℝ) < (SymplecticTransfer.qv x.v)⁻¹ := inv_pos.2 (by linarith)
  have := congrArg Real.log c
  rw [Real.log_rpow q0, Real.log_one, Real.log_inv] at this
  rcases mul_eq_zero.1 this with h | h
  · exact ht h
  · exact (Real.log_pos q1).ne' (neg_eq_zero.1 h)

theorem bound3 (gl : BaseChangeAndInduction.Glob) (ex : BaseChangeAndInduction.LocalExponentBounds) (hD : BaseChangeAndInduction.DivLoc) {K₃ : Fld} [NumberField K₃] {P : Ideal Zb}
    (hP : P.IsMaximal) {A₃ : Isob K₃} (u3 : AutomorphicTensorProduct.Unit A₃) {Y : Multiset (BaseChangeAndInduction.Chr (pt K₃ P hP))}
    (hY : ∀ χ ∈ Y, Continuous χ) (e : isobaricSupport A₃ (pt K₃ P hP).v = Y.map ch)
    (inj : ∀ χ ∈ Y, ∀ χ' ∈ Y, (∀ g ∈ Ine P ⊓ Gal K₃, chQ (pt K₃ P hP) χ g = chQ (pt K₃ P hP) χ' g) → χ = χ') :
    ∀ χ ∈ Y, ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu (pt K₃ P hP) z a : ℂ)‖ := by
  intro χ hχ
  have m : ch χ ∈ isobaricSupport A₃ (pt K₃ P hP).v := by rw [e]; exact Multiset.mem_map_of_mem ch hχ
  obtain ⟨ρ, hρ, hm⟩ := Multiset.mem_bind.1 m
  have nl : ∀ t : ℂ, t.re ≠ 0 → ch (χ * BaseChangeAndInduction.nu (pt K₃ P hP) t) ∉ supp (localComponentClass ρ.f (pt K₃ P hP).v) := fun t ht h => by
    have h' : ch (χ * BaseChangeAndInduction.nu (pt K₃ P hP) t) ∈ Y.map ch := by rw [← e]; exact Multiset.mem_bind.2 ⟨ρ, hρ, h⟩
    obtain ⟨χ', hχ', he⟩ := Multiset.mem_map.1 h'
    have e1 := charClass_injective he
    refine nu_ne _ ht χ ((e1.symm.trans (inj χ' hχ' χ hχ fun g hg => ?_)))
    rw [e1, kd2.galoisChar_mul_apply, kb.chQ_nu_inertia_eq_one (pt K₃ P hP) t g hg, mul_one]
  have n1 := nl 1 (by simp)
  have n2 := nl (-1) (by simp)
  rw [kb.nu_eq] at n1 n2
  obtain ⟨z, hz, hn⟩ := exp_bd gl ex hD (u3 ρ hρ) (hY χ hχ) hm n1 n2
  refine ⟨z, hz, fun a => (hn a).trans ?_⟩
  rw [kb.nu_eq]
  rfl

end PolarisedDeformation.kd2
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace PolarisedDeformation.kd2
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K : Fld} [NumberField K] {m n : ℕ}

theorem rk1 {k : Fld} [NumberField k] {r : ℕ} (π : Cusp k (Fin r)) (hr : 0 < r) : AutomorphicTensorProduct.rank {AutomorphicTensorProduct.cf π hr} = r := by
  simp [AutomorphicTensorProduct.rank]

theorem sup_pt (S : da.Sp) {K₁ K₃ : Fld} [NumberField K₁] [NumberField K₃] (t : FieldTower₃ K₁ K₃) (h : K₁ ≤ K₃)
    {A₁ : Isob K₁} {A₃ : Isob K₃} (u : AutomorphicTensorProduct.Unit A₁) (u' : AutomorphicTensorProduct.Unit A₃) (b : WBC h A₁ A₃) {P : Ideal Zb}
    (hP : P.IsMaximal) {Y : Multiset (BaseChangeAndInduction.Chr (pt K₁ P hP))} (c : ∀ χ ∈ Y, Continuous χ)
    (e : (A₁.bind fun π => supp (clP π.f P hP)) = Y.map BaseChangeAndInduction.ch) :
    isobaricSupport A₃ (pt K₃ P hP).v = (Y.map (BaseChangeAndInduction.cN h (v := (pt K₁ P hP).v) (pt K₃ P hP).v)).map BaseChangeAndInduction.ch := by
  rw [support_characters_baseChange_tower S t h u u' b _ (ke.under_place_point_of_le K₁ K₃ P hP h) c e]
  exact (Multiset.map_map BaseChangeAndInduction.ch _ Y).symm

theorem rel_pt {K₁ K₃ : Fld} [NumberField K₁] [NumberField K₃] (h : K₁ ≤ K₃) {P : Ideal Zb}
    (hP : P.IsMaximal) {Y : Multiset (BaseChangeAndInduction.Chr (pt K₁ P hP))} {X : Multiset (G → ℂ)}
    (r : Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K₁, chQ (pt K₁ P hP) χ g = ξ g) Y X) :
    Multiset.Rel (fun χ ξ => ∀ g ∈ Ine P ⊓ Gal K₃, chQ (pt K₃ P hP) χ g = ξ g)
      (Y.map (BaseChangeAndInduction.cN h (v := (pt K₁ P hP).v) (pt K₃ P hP).v)) X :=
  Multiset.rel_map_left.2 (r.mono fun χ _ ξ _ hr g hg =>
    (galoisChar_compNorm_on_inertia h P hP χ g hg).trans (hr g ⟨hg.1, Gal_anti h hg.2⟩))

theorem cont_pt {K₁ K₃ : Fld} [NumberField K₁] [NumberField K₃] (h : K₁ ≤ K₃) {P : Ideal Zb}
    (hP : P.IsMaximal) {Y : Multiset (BaseChangeAndInduction.Chr (pt K₁ P hP))} (c : ∀ χ ∈ Y, Continuous χ) :
    ∀ χ ∈ Y.map (BaseChangeAndInduction.cN h (v := (pt K₁ P hP).v) (pt K₃ P hP).v), Continuous χ := fun χ hχ => by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hχ
  exact BaseChangeAndInduction.continuous_compNorm (ke.under_place_point_of_le K₁ K₃ P hP h) (c a ha)

theorem lg4 (S : da.Sp) (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (hD : BaseChangeAndInduction.DivLoc) {π : Cusp K (Fin m)}
    {π' : Cusp K (Fin n)} {A : Cusp K (Fin (m * n))} {P : Ideal Zb} (hK : Fd K) (uπ : π.Unitary)
    (uπ' : π'.Unitary) (uA : A.Unitary) (W : IsWeakTensorProduct₃ π π' A) {e e' : ℕ} {ϑ ϑ' : G → ℂˣ} (c : e.Coprime e')
    (cm : m.Coprime n) (T1 : IsDepthZeroSupercuspidalType π P e ϑ) (T2 : IsDepthZeroSupercuspidalType π' P e' ϑ') : IsDepthZeroSupercuspidalType A P (e * e') (ϑ * ϑ') := by
  obtain ⟨hm, hn, hmn, W⟩ := W
  obtain ⟨tm1, cq1, oq1, K₁, i₁, h₁, hm', A₁, t1, in1, u1, b1, hP, Y₁, eY₁, bY₁, rY₁⟩ := T1
  obtain ⟨tm2, cq2, oq2, K₂, i₂, h₂, hn', A₂, t2, in2, u2, b2, hP2, Y₂, eY₂, bY₂, rY₂⟩ := T2
  refine ⟨tameType_mul_of_coprime tm1 tm2 c, Nat.Coprime.mul_left cq1 cq2, orderOf_mul_of_coprime c cm oq1 oq2, ?_⟩
  have eq : hP = hP2 := rfl
  subst eq
  have t13 : FieldTower₃ K₁ (K₁ ⊔ K₂) := ke.fieldTower_sup_of_towers hK t2 t1
  have t23 : FieldTower₃ K₂ (K₁ ⊔ K₂) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK t1 t2
  have t3 : FieldTower₃ K (K₁ ⊔ K₂) := t1.trans t13
  have i₃ : NumberField ↥(K₁ ⊔ K₂) := da.nf (ke.fieldTower_isUnramifiedCMField_and_le t3 hK).1
  have h13 : K₁ ≤ K₁ ⊔ K₂ := le_sup_left
  have h23 : K₂ ≤ K₁ ⊔ K₂ := le_sup_right
  have h3 : K ≤ K₁ ⊔ K₂ := h₁.trans h13
  obtain ⟨A13, u13, b13⟩ := da.exists_weakBaseChange_of_fieldTower S t13 h13 A₁ u1
  obtain ⟨A23, u23, b23⟩ := da.exists_weakBaseChange_of_fieldTower S t23 h23 A₂ u2
  obtain ⟨A3, u3, b3⟩ := da.exists_weakBaseChange_of_fieldTower S t3 h3 {AutomorphicTensorProduct.cf A hmn} (AutomorphicTensorProduct.Ar.unit_one' uA)
  have c13 := da.weakBaseChange_trans S b1 b13
  have c23 := da.weakBaseChange_trans S b2 b23
  have W3 : IsWeakTensorProduct₂ A13 A23 A3 := AutomorphicTensorProduct.wten_of_weak_base_change h3 W c13 c23 b3
  have r3 : AutomorphicTensorProduct.rank A3 = AutomorphicTensorProduct.rank A13 * AutomorphicTensorProduct.rank A23 := by
    rw [((S.wops K _ h3 {cf A hmn} {cf A hmn} A3 A3).2 b3).2.1,
      ((S.wops K _ _ {cf π hm'} {cf π hm'} A13 A13).2 c13).2.1,
      ((S.wops K _ _ {cf π' hn'} {cf π' hn'} A23 A23).2 c23).2.1]
    simp [AutomorphicTensorProduct.rank]
  set q := GaloisComparison.qq K P
  set x₃ := pt (K₁ ⊔ K₂) P hP
  have c1 : ∀ χ ∈ Y₁, Continuous χ := fun χ h => (bY₁ χ h).1
  have c2 : ∀ χ ∈ Y₂, Continuous χ := fun χ h => (bY₂ χ h).1
  have e13 := sup_pt S t13 h13 u1 u13 b13 hP c1 eY₁
  have e23 := sup_pt S t23 h23 u2 u23 b23 hP c2 eY₂
  have eA3 := sup hL hC S.glob u13 u23 u3 W3 r3 _ (cont_pt h13 hP c1) (cont_pt h23 hP c2) e13 e23
  obtain ⟨-, -, p1, g₀, hg₀, o⟩ := tm1
  obtain ⟨-, -, p1', g₀', hg₀', o'⟩ := tm2
  have in3 : ∀ g ∈ Ine P ⊓ Gal K, g ∈ Ine P ⊓ Gal (K₁ ⊔ K₂) := fun g hg =>
    ⟨hg.1, by rw [BaseChangeAndInduction.Q.gal_sup]; exact ⟨in1 hg, in2 hg⟩⟩
  have out3 : ∀ g ∈ Ine P ⊓ Gal (K₁ ⊔ K₂), g ∈ Ine P ⊓ Gal K := fun g hg => ⟨hg.1, Gal_anti h3 hg.2⟩
  obtain ⟨inj, rel⟩ := prod_data (rel_pt h13 hP rY₁) (rel_pt h23 hP rY₂) (fun g hg => p1 g (out3 g hg))
    (fun g hg => p1' g (out3 g hg)) (in3 _ hg₀) (in3 _ hg₀') o o' c cm cq1.symm cq2.symm oq1 oq2
  have eY3 : isobaricSupport A3 (pt (K₁ ⊔ K₂) P hP).v = ((Y₁.map (BaseChangeAndInduction.cN h13 (v := (pt K₁ P hP).v) (pt (K₁ ⊔ K₂) P hP).v)).bind
      fun α => (Y₂.map (BaseChangeAndInduction.cN h23 (v := (pt K₂ P hP).v) (pt (K₁ ⊔ K₂) P hP).v)).map (α * ·)).map BaseChangeAndInduction.ch := by
    rw [eA3, prC, Multiset.map_bind]
    simp only [Multiset.map_map]
    rfl
  have cY3 : ∀ χ ∈ (Y₁.map (BaseChangeAndInduction.cN h13 (v := (pt K₁ P hP).v) (pt (K₁ ⊔ K₂) P hP).v)).bind
      (fun α => (Y₂.map (BaseChangeAndInduction.cN h23 (v := (pt K₂ P hP).v) (pt (K₁ ⊔ K₂) P hP).v)).map (α * ·)), Continuous χ :=
    fun χ h => by
      obtain ⟨α, hα, h⟩ := Multiset.mem_bind.1 h
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 h
      exact (cont_pt h13 hP c1 α hα).mul (cont_pt h23 hP c2 β hβ)
  exact ⟨K₁ ⊔ K₂, i₃, h3, hmn, A3, t3, fun g hg => (in3 g hg).2, u3, b3, hP, _, eY3,
    fun χ hχ => ⟨cY3 χ hχ, bound3 S.glob S.exp hD hP u3 cY3 eY3 inj χ hχ⟩, rel⟩

end PolarisedDeformation.kd2
end
end
section
noncomputable section
namespace PolarisedDeformation

theorem K.lg (S : da.Sp) (hL : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (hC : AutomorphicTensorProduct.SupportCharsFromGamma) (hD : BaseChangeAndInduction.DivLoc) : K.WeakTensorLocalConsequences := by
  intro m n K _ π π' A P hK uπ uπ' uA W
  exact ⟨kd2.lg1 hL hC S.glob S.exp uπ uπ' uA W, kd2.lg2 hL hC S.glob uπ uπ' uA W,
    fun K' _ A' t uA' B => kd2.lg3 S hL hC uπ uπ' uA W K' A' t uA' B,
    fun e ϑ e' ϑ' c cm T1 T2 => kd2.lg4 S hL hC hD hK uπ uπ' uA W c cm T1 T2⟩

end PolarisedDeformation
end
end
