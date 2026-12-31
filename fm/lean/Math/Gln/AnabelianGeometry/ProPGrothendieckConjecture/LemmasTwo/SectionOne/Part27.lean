import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Assembly

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open scoped Classical Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem padic_one_parameter_eq_on_multiples {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {f g : ℤ_[p] → G} (fc : Continuous f) (gc : Continuous g)
    (fa : ∀ s t, f (s + t) = f s * f t) (ga : ∀ s t, g (s + t) = g s * g t) {a : ℤ_[p]} (h : f a = g a) (t : ℤ_[p]) : f (a * t) = g (a * t) := by
  have f0 : f 0 = 1 := by simpa using fa 0 0
  have g0 : g 0 = 1 := by simpa using ga 0 0
  refine congrFun (PadicInt.denseRange_natCast.equalizer (fc.comp (continuous_const_mul a)) (gc.comp (continuous_const_mul a)) (funext fun n => ?_)) t
  show f (a * n) = g (a * n)
  induction n with
  | zero => simp [f0, g0]
  | succ n ih => rw [Nat.cast_succ, mul_add_one, fa, ga, ih, h]
theorem continuous_additive_padicInt_linear {f : ℤ_[p] → ℤ_[p]} (fc : Continuous f) (fa : ∀ s t, f (s + t) = f s + f t) (u : ℤ_[p]ˣ) (t : ℤ_[p]) : f t = t * (u⁻¹ : ℤ_[p]ˣ) * f u := by
  have h : ofAdd (f (u * ((u⁻¹ : ℤ_[p]ˣ) * t))) = ofAdd (u * ((u⁻¹ : ℤ_[p]ˣ) * t) * (u⁻¹ : ℤ_[p]ˣ) * f u) :=
    padic_one_parameter_eq_on_multiples (G := Multiplicative ℤ_[p]) (f := fun s => ofAdd (f s)) (g := fun s => ofAdd (s * (u⁻¹ : ℤ_[p]ˣ) * f u)) (continuous_ofAdd.comp fc) (continuous_ofAdd.comp (by fun_prop))
      (fun s t => by rw [fa, ofAdd_add]) (fun s t => by rw [← ofAdd_add]; congr 1; ring) (a := u) (by simp) _
  rw [Units.mul_inv_cancel_left] at h
  exact ofAdd.injective h
theorem maxCyc_of_isUnit_character {G : Type} [Group G] [TopologicalSpace G] [Pf G] (pro : ∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) {φ : G → ℤ_[p]} (φc : Continuous φ)
    (φa : ∀ x y, φ (x * y) = φ x + φ y) {x : G} (ux : IsUnit (φ x)) : MaxCyc x := by
  let Φ : G →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun x => ofAdd (φ x)) fun x y => by rw [φa, ofAdd_add]
  have Φz : ∀ (c : G) (m : ℤ), φ (c ^ m) = m * φ c := fun c m => by
    have h2 : toAdd (Φ (c ^ m)) = toAdd (Φ c ^ m) := congrArg _ (map_zpow Φ c m)
    rw [toAdd_zpow, zsmul_eq_mul] at h2
    exact h2
  refine ⟨fun e => ?_, fun c h => ?_⟩
  · have : φ 1 = 0 := by simpa using φa 1 1
    rw [e, this] at ux
    exact not_isUnit_zero ux
  have xc : x ∈ closure ((Subgroup.zpowers c : Subgroup G) : Set G) := h (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x))
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ?_) (Subgroup.isClosed_topologicalClosure _)
  show c ∈ closure ((Subgroup.zpowers x : Subgroup G) : Set G)
  refine mem_closure_iff.2 fun W oW cW => ?_
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oW.preimage (continuous_const_mul c)) (by simpa using cW)
  obtain ⟨g, ⟨h1, h2⟩, m, hm⟩ := mem_closure_iff.1 xc _ ((U.isOpen.preimage (continuous_const_mul x⁻¹)).inter (Units.isOpen.preimage φc)) ⟨by simp [one_mem], ux⟩
  obtain rfl : c ^ m = g := hm
  replace h2 : IsUnit (φ (c ^ m)) := h2
  rw [Φz] at h2
  have nd : ¬ (p : ℤ) ∣ m := fun ⟨k, hk⟩ => PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit (x := (p : ℤ_[p])) (y := (m : ℤ_[p])) ⟨k, by rw [hk]; push_cast; rfl⟩ (isUnit_of_mul_isUnit_left h2))
  obtain ⟨e, he⟩ := pro U.toOpenSubgroup
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).irreducible.coprime_iff_not_dvd.2 nd).pow_left (m := e)
  have e1 : (c : G ⧸ U.toSubgroup) ^ m = x := (QuotientGroup.eq.2 h1).symm
  have e2 : (c : G ⧸ U.toSubgroup) ^ ((p : ℤ) ^ e) = 1 := by
    have : (c : G ⧸ U.toSubgroup) ^ (p ^ e) = 1 := by rw [← he]; exact pow_card_eq_one'
    rw [← this, ← zpow_natCast]; push_cast; rfl
  have e3 : (c : G ⧸ U.toSubgroup) = ((x ^ b : G) : G ⧸ U.toSubgroup) := by
    calc (c : G ⧸ U.toSubgroup) = (c : G ⧸ U.toSubgroup) ^ (a * (p : ℤ) ^ e + b * m) := by rw [hab, zpow_one]
      _ = ((c : G ⧸ U.toSubgroup) ^ ((p : ℤ) ^ e)) ^ a * ((c : G ⧸ U.toSubgroup) ^ m) ^ b := by rw [zpow_add, mul_comm a, zpow_mul, mul_comm b, zpow_mul]
      _ = _ := by rw [e2, e1, one_zpow, one_mul]; rfl
  exact ⟨x ^ b, by simpa using hU (QuotientGroup.eq.1 e3), b, rfl⟩
variable {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P}
theorem exists_transversal_superset {T₀ : Finset (AbsoluteGenusZero.Cusp₂ S)} (t : AbsoluteGenusZero.IsCuspTransversal O T₀) (A : Finset (AbsoluteGenusZero.Cusp₂ S)) (hA : ∀ a ∈ A, ∀ b ∈ A, AbsoluteGenusZero.SameCuspClass O a b → a = b) : ∃ T, AbsoluteGenusZero.IsCuspTransversal O T ∧ A ⊆ T := by
  refine ⟨A ∪ T₀.filter fun b => ∀ a ∈ A, ¬ AbsoluteGenusZero.SameCuspClass O b a, fun c => ?_, Finset.subset_union_left⟩
  by_cases h : ∃ a ∈ A, AbsoluteGenusZero.SameCuspClass O c a
  · obtain ⟨a, m, k⟩ := h
    refine ⟨a, ⟨Finset.mem_union_left _ m, k⟩, fun b hb => ?_⟩
    obtain ⟨hb, kb⟩ := hb
    rcases Finset.mem_union.1 hb with hb | hb
    · exact hA b hb a m (kb.symm.trans k)
    · exact absurd (kb.symm.trans k) ((Finset.mem_filter.1 hb).2 a m)
  · obtain ⟨b, ⟨m, k⟩, u⟩ := t c
    refine ⟨b, ⟨Finset.mem_union_right _ (Finset.mem_filter.2 ⟨m, fun a ha kk => h ⟨a, ha, k.trans kk⟩⟩), k⟩, fun b' hb' => ?_⟩
    obtain ⟨hb', kb'⟩ := hb'
    rcases Finset.mem_union.1 hb' with q | q
    · exact absurd ⟨b', q, kb'⟩ h
    · exact u b' ⟨(Finset.mem_filter.1 q).1, kb'⟩
theorem inv_mul_map_mem_normal_of_basis [Pf P] {I : Type} {x : I → P} (pro : ∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) (oO : IsOpen (O : Set P)) (fe : AbsoluteGenusZero.IsFreeProPOn p O x) (f : O →* O) (fc : Continuous f)
    (N : Subgroup O) [N.Normal] (cl : IsClosed (N : Set O)) (h : ∀ k (y : O), y = x k → y⁻¹ * f y ∈ N) (y : O) : y⁻¹ * f y ∈ N := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen O oO).isCompact
  by_contra hn
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (cl.isOpen_compl.preimage (continuous_const_mul (y⁻¹ * f y))) (by simpa using hn)
  let W : Subgroup O := N ⊔ V.toSubgroup
  have oW : IsOpen (W : Set O) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have : Finite (O ⧸ W) := Subgroup.quotient_finite_of_isOpen W oW
  have pg : IsPGroup p (O ⧸ W) := by
    obtain ⟨e, he⟩ := pro ⟨W.map O.subtype, oO.isOpenMap_subtype_val _ oW⟩
    have he' : W.index * O.index = p ^ e := by rw [← Subgroup.index_map_subtype]; exact he
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 (Dvd.intro _ he')
    exact IsPGroup.of_card hk
  have := QuotientGroup.discreteTopology oW
  have lc : IsLocallyConstant (QuotientGroup.mk' W) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  have e : QuotientGroup.mk' W = (QuotientGroup.mk' W).comp f := (fe.2 (O ⧸ W) pg fun k => QuotientGroup.mk' W ⟨x k, fe.1 k⟩).unique ⟨lc, fun k z hz => congrArg _ (Subtype.ext hz)⟩
    ⟨lc.comp_continuous fc, fun k z hz => (QuotientGroup.eq.2 ((le_sup_left : N ≤ W) (h k z hz))).symm.trans (congrArg _ (Subtype.ext hz))⟩
  have m : y⁻¹ * f y ∈ (N : Set O) * (V.toSubgroup : Set O) := by
    rw [← Subgroup.normal_mul]
    exact QuotientGroup.eq.1 (DFunLike.congr_fun e y)
  obtain ⟨n, hn', v, hv, ev⟩ := Set.mem_mul.1 m
  exact hV (V.toSubgroup.inv_mem hv) (by rw [← ev]; show n * v * v⁻¹ ∈ N; rw [mul_inv_cancel_right]; exact hn')
end
theorem endomorphism_eq_id_of_fixes_marks {p : ℕ} [Fact p.Prime] {l : ℕ} {D : Type} [Group D] [TopologicalSpace D] [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 (l + 3) D) (z : Fin (l + 3)) (f : D →* D) (fc : Continuous f)
    (h : ∀ k ≠ z, f (T.c k (ofAdd 1)) = T.c k (ofAdd 1)) (x : D) : f x = x := by
  have K : AbsoluteGenusZero.LayerProperties T ⊤ := (AbsoluteGenusZero.layersGenusZero_holds p l D T ⊤ .top).2.1
  have fe : AbsoluteGenusZero.IsFreeProPOn p ⊤ (fun b : ((Finset.univ.image (AbsoluteGenusZero.standardCusp T)).erase (AbsoluteGenusZero.standardCusp T z) : Finset (AbsoluteGenusZero.Cusp₂ T)) => AbsoluteGenusZero.gn ⊤ b.1) :=
    K.free _ (AbsoluteGenusZero.isCuspTransversal_standardCusp T) _ (Finset.mem_image_of_mem _ (Finset.mem_univ z))
  have uq := AbsoluteGenusZero.fp_holds p D D _ ⊤ _ (fun b => AbsoluteGenusZero.gn ⊤ b.1) T.pro fe
  have h1 : Continuous (f.comp (⊤ : Subgroup D).subtype) ∧ ∀ (b : ((Finset.univ.image (AbsoluteGenusZero.standardCusp T)).erase (AbsoluteGenusZero.standardCusp T z) : Finset (AbsoluteGenusZero.Cusp₂ T))) (y : (⊤ : Subgroup D)), y = AbsoluteGenusZero.gn ⊤ b.1 →
      f.comp (⊤ : Subgroup D).subtype y = AbsoluteGenusZero.gn ⊤ b.1 := ⟨fc.comp continuous_subtype_val, fun b y hy => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_erase.1 b.2).2
    have kz : k ≠ z := fun q => (Finset.mem_erase.1 b.2).1 (by rw [← hk, q])
    show f y.1 = _
    rw [hy, ← hk, AbsoluteGenusZero.generator_top_standardCusp, h k kz]⟩
  have e : f.comp (⊤ : Subgroup D).subtype = (⊤ : Subgroup D).subtype := uq.unique h1 ⟨continuous_subtype_val, fun b y hy => hy⟩
  exact DFunLike.congr_fun e ⟨x, trivial⟩
end ProPGrothendieck.MotivicMarkedExtensions
