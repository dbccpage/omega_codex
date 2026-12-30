import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.F.CyclotomicInductionSwitch
open PolarisedDeformation PolarisedDeformation.da
variable {l m : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M]

lemma c1v (θ : G → (Ol l)ˣ) (g : G) : (gen (c1 θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
  ext i j; rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]; exact congrArg Subtype.val (Matrix.diagonal_apply_eq _ _)

lemma trace_rank_one_character (θ : G → (Ol l)ˣ) (g : G) : (gen (c1 θ) g).val.trace = ((θ g : Ol l) : Ql l) := by
  rw [c1v]; simp [Matrix.trace]

lemma character_conj_eq_of_form_fixed (S : Sp) (N : Nor K M) {s : G} (hs : s ∈ Gal K) {θ : G → (Ol l)ˣ} {e : ℤ} {χ : Cusp M (Fin 1)}
    {ι : Ql l ≃+* ℂ} (a : IsAttachedIntegerExponent χ ι e (c1 θ)) (fix : cjI (rs M s) {cf χ one_pos} = {cf χ one_pos}) :
    ∀ g ∈ Gal M, ((θ (s * g * s⁻¹) : Ol l) : Ql l) = ((θ g : Ol l) : Ql l) := by
  obtain ⟨r, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 a
  have c0 : ContinuousOn (fun g : G => (gen (c1 θ) g).val.trace) (Gal M) := continuous_id.matrix_trace.comp_continuousOn r.2
  have c1' : ContinuousOn (fun g : G => (gen (c1 θ) (s * g * s⁻¹)).val.trace) (Gal M) :=
    c0.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun g hg => N s hs g hg
  intro g hg
  have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance c1' c0 ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.smul f s))
    (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj S.glob {cf χ one_pos} (rs M s))) s)).mono
      fun P hP ⟨⟨a1, a2⟩, a3⟩ φ hφ => ?_) hg
  · simpa [trace_rank_one_character] using this
  have hQ := WeilDeligneTheory.smul_max hP s
  have a3 : satI _ (AutomorphicTensorProduct.below _ (pt M _ hQ).v) = satI _ (pt M _ hQ).v := a3 hQ
  rw [below_restrictAut_smul_place N hs P hP, fix, ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at a3
  have := hP
  have := hQ
  have fr : IsFrob M (s • P) (s * φ * s⁻¹) := (N.tr hs).frob.2 (by simpa [mul_assoc] using hφ)
  have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) 1
  have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 _ fr) 1
  rw [show (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ by group] at t2
  rw [ka.tF, dif_pos hP] at t1
  rw [ka.tF, dif_pos hQ, (N.tr hs).qq, ← a3] at t2
  apply ι.toRingHom.injective
  simpa only [pow_one] using t2.trans t1.symm

lemma cyc_dec {d : ℕ} [NeZero d] {s : G} {σ' : M ≃+* M} {η : Hecke K} (C : CycExt K M d s σ' η) {g : G} (hg : g ∈ Gal K) :
    ∃ a : ℕ, (s ^ a)⁻¹ * g ∈ Gal M := by
  obtain ⟨ξ, hξ, h1⟩ := C.hom
  let sg : Gal K := ⟨s, C.mem⟩
  let gg : Gal K := ⟨g, hg⟩
  refine ⟨(Multiplicative.toAdd (ξ gg)).val, ?_⟩
  have e : ξ ((sg ^ (Multiplicative.toAdd (ξ gg)).val)⁻¹ * gg) = 1 := by
    rw [map_mul, map_inv, map_pow, h1]
    apply inv_mul_eq_one.2
    apply Multiplicative.toAdd.injective
    simp
  simpa [sg, gg] using (hξ _).1 e

lemma hom_conj' {H : Subgroup G} {A : Type} [CommGroup A] {θ : G → A} (h : IsHom H θ) {x y : G} (hx : x ∈ H) (hy : y ∈ H) :
    θ (x⁻¹ * y * x) = θ y := by
  have a := h _ (mul_mem (inv_mem hx) hy) _ hx
  have b := h _ (inv_mem hx) _ hy
  have c := h _ (inv_mem hx) _ hx
  rw [inv_mul_cancel] at c
  have o : θ 1 = 1 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  rw [a, b, mul_right_comm, ← c, o, one_mul]

lemma no_comm {H : Subgroup G} {r : Rep m (Ql l)} (m1 : 1 < m) (hr : IsHom H r) (irr : Irr H r)
    (cm : ∀ g ∈ H, ∀ x ∈ H, Commute (r g).val (r x).val) : False := by
  have b := AutomorphyLiftingStatement.burnside (by omega) hr irr
  have z : ∀ A : Matrix (Fin m) (Fin m) (Ql l), ∀ x ∈ H, Commute A (r x).val := fun A x hx => by
    have hA : A ∈ Submodule.span (Ql l) ((fun g => (r g).val) '' (H : Set G)) := b ▸ Submodule.mem_top
    induction hA using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg', rfl⟩ := hy
      exact cm g hg' x hx
    | zero => exact Commute.zero_left _
    | add y w _ _ hy hw => exact hy.add_left hw
    | smul c y _ hy => exact hy.smul_left c
  have z2 : ∀ A B : Matrix (Fin m) (Fin m) (Ql l), Commute A B := fun A B => by
    have hB : B ∈ Submodule.span (Ql l) ((fun g => (r g).val) '' (H : Set G)) := b ▸ Submodule.mem_top
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, hg', rfl⟩ := hy
      exact z A g hg'
    | zero => exact Commute.zero_right _
    | add y w _ _ hy hw => exact hy.add_right hw
    | smul c y _ hy => exact hy.smul_right c
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, m1⟩
  have ij : i ≠ j := fun e => by simpa [i, j] using congrArg Fin.val e
  have := congrFun (congrFun (z2 (Matrix.single i j 1) (Matrix.single j i 1)).eq i) i
  simp [Matrix.single, ij.symm, Matrix.mul_apply] at this


lemma not_irr {d : ℕ} [NeZero d] {s : G} {σ' : M ≃+* M} {η : Hecke K} (C : CycExt K M d s σ' η) (N : Nor K M)
    {σ : Fin m → G} {θ : G → (Ol l)ˣ} {W : Rep m (Ol l)} (m1 : 1 < m) (hmem : ∀ j, σ j ∈ Gal K)
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (hθ : IsHom (Gal M) θ) (hW : TensorProductLifting.IsInd K M σ θ W)
    (hWr : IsRep (Gal K) W) (irr : Irr (Gal K) (gen W))
    (fx : ∀ g ∈ Gal M, θ (s * g * s⁻¹) = θ g) : False := by
  have hs := C.mem
  have h := C.le
  have fx' : ∀ g ∈ Gal M, θ (s⁻¹ * g * s) = θ g := fun g hg => by
    have := fx _ (by simpa using N _ (inv_mem hs) _ hg)
    simpa [mul_assoc] using this.symm
  have fxa : ∀ a : ℕ, ∀ g ∈ Gal M, θ ((s ^ a)⁻¹ * g * s ^ a) = θ g := fun a => by
    induction a with
    | zero => intro g _; simp
    | succ a ih =>
      intro g hg
      rw [pow_succ', show (s * s ^ a)⁻¹ * g * (s * s ^ a) = (s ^ a)⁻¹ * (s⁻¹ * g * s) * s ^ a by group,
        ih _ (by simpa using N _ (inv_mem hs) _ hg), fx' g hg]
  have sc : ∀ g ∈ Gal M, ∀ j, θ ((σ j)⁻¹ * g * σ j) = θ g := fun g hg j => by
    obtain ⟨a, ha⟩ := cyc_dec C (hmem j)
    set x := (s ^ a)⁻¹ * σ j with hx
    have e : (σ j)⁻¹ * g * σ j = x⁻¹ * ((s ^ a)⁻¹ * g * s ^ a) * x := by rw [hx]; group
    have hsa : s ^ a ∈ Gal K := pow_mem hs a
    rw [e, hom_conj' hθ ha (by simpa using N _ (inv_mem hsa) _ hg), fxa a g hg]
  have gs : ∀ g ∈ Gal M, (gen W g).val = ((θ g : Ol l) : Ql l) • (1 : Matrix (Fin m) (Fin m) (Ql l)) := fun g hg => by
    rw [ind_diag N h hmem hcos hW hg]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [sc g hg i]
    · simp [hij]
  have hg := hWr.1.gen
  have form : ∀ g ∈ Gal K, ∃ (a : ℕ) (c : Ql l), (gen W g).val = c • ((gen W s).val ^ a) := fun g hgK => by
    obtain ⟨a, ha⟩ := cyc_dec C hgK
    refine ⟨a, ((θ ((s ^ a)⁻¹ * g) : Ol l) : Ql l), ?_⟩
    have e : g = s ^ a * ((s ^ a)⁻¹ * g) := by group
    have e2 : (gen W g).val = (gen W (s ^ a)).val * (gen W ((s ^ a)⁻¹ * g)).val := by
      conv_lhs => rw [e]
      rw [hg _ (pow_mem hs a) _ (Gal_anti h ha), Units.val_mul]
    rw [e2, gs _ ha, hg.pow hs, Units.val_pow_eq_pow_val, Matrix.mul_smul, mul_one]
  have cm : ∀ g ∈ Gal K, ∀ x ∈ Gal K, Commute (gen W g).val (gen W x).val := fun g hg' x hx => by
    obtain ⟨a, c, e⟩ := form g hg'
    obtain ⟨b, c', e'⟩ := form x hx
    rw [e, e']
    exact ((Commute.refl (gen W s).val).pow_pow a b).smul_left c |>.smul_right c'
  exact no_comm m1 hg irr cm

theorem automorphic_induction_of_character (S : Sp) (hD : BaseChangeAndInduction.Desc) {θ : G → (Ol l)ˣ} {e : ℤ} {σ : Fin m → G} (ι : Ql l ≃+* ℂ)
    (hs : Step m K M) (m1 : 1 < m) (hmem : ∀ j, σ j ∈ Gal K) (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M)
    (hθ : IsHom (Gal M) θ) {χ : Cusp M (Fin 1)} (hχc : IsUnitaryConjSelfDual χ) (hχa : IsAttachedIntegerExponent χ ι e (c1 θ)) {W : Rep m (Ol l)}
    (hW : TensorProductLifting.IsInd K M σ θ W) (hWr : IsRep (Gal K) W) (irr : Irr (Gal K) (gen W)) :
    ∃ π : Cusp K (Fin m), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ IsAttachedIntegerExponent π ι e W ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P := by
  have tKM : FieldTower₃ K M := .single ⟨m, hs⟩
  have N : Nor K M := hi.step_normal hs
  have h : K ≤ M := hs.2.2.2.1
  have fK := hs.1
  have hd := hs.2.2.1
  obtain ⟨⟨⟨i1, c1'⟩, ⟨i2, c2'⟩⟩, s, σ', η, C⟩ := PolarisedDeformation.step_cyc hs
  have uχ := hχc.1
  obtain ⟨T, J⟩ := exists_isAI_of_tower S tKM h N {cf χ one_pos} (unit_one uχ)
  have R := reps_inv hmem hcos
  have bc := J.wbc N R
  have : NeZero m := ⟨by omega⟩
  have es : σ' = rs M s := by
    ext a
    exact (C.res a).trans (coe_rs_apply N C.mem a).symm
  have ne : cjI σ' {cf χ one_pos} ≠ {cf χ one_pos} := fun e' => by
    rw [es] at e'
    refine not_irr C N m1 hmem hcos hθ hW hWr irr fun g hg => ?_
    exact Units.ext (Subtype.ext (character_conj_eq_of_form_fixed S N C.mem hχa e' g hg))
  have F := (hD K M m s σ' η C hd c1' c2').2.1 (cf χ one_pos) T (unit_one uχ) J.u J.ai
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (F.1 ne)
  have rk : b.rk = m := by
    have := ((S.wops K M h {b} {b} _ 0).2 bc).2.1
    have e1 : AutomorphicTensorProduct.rank ({b} : Isob K) = b.rk := by simp [AutomorphicTensorProduct.rank]
    rw [← e1, ← this, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp [cjI]
  obtain ⟨⟨m', π⟩, hm⟩ := b
  change m' = m at rk
  subst rk
  have uπ : π.Unitary := J.u _ (Multiset.mem_singleton_self _)
  have a1 : IsAttachedIntegerExponent π ι e W := by
    have f := fr_ind S N hmem hcos hW hWr hχa J.ai bc
    have eT : tI {cf π hm} e = ka.tF π e := funext fun P => by
      by_cases hP : P.IsMaximal
      · rw [tI, ka.tF, dif_pos hP, dif_pos hP, ka.satake_isobaric_singleton]
      · rw [tI, ka.tF, dif_neg hP, dif_neg hP]
    exact ka.isAttachedIntegerExponent_iff.2 ⟨hWr, ka.sph_AE π, eT ▸ f⟩
  refine ⟨π, uπ, ?_, a1, fun φ => ?_, fun P hP hI H => ⟨hP, J.sph P hP hI (fun g hg Q hQ e' π' m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · obtain ⟨_, -⟩ := fd_cm K fK
    obtain ⟨-, _, hκ⟩ := hχc
    obtain ⟨c, hc⟩ := ke.conj_ex
    obtain ⟨-, -, d, -, cj⟩ := (S.wops K M h _ 0 _ 0).1 J.ai
    have := cj (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj M).toRingEquiv fun x => Subtype.ext
      ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)
    have e' : cjI (IsCMField.complexConj M).toRingEquiv {cf χ one_pos} = AutomorphicTensorProduct.dualI {cf χ one_pos} :=
      congrArg (fun x => ({cf x one_pos} : Isob M)) hκ
    exact ⟨uπ, inferInstance, cusp_eq_of_isobaric_singleton_eq (hn := hm) (isWeakInduction_unique₂ S (unitary_isobaricConj _ (unit_one (hn := hm) uπ))
      (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (unit_one (hn := hm) uπ)) (e' ▸ this) d)⟩
  · have := J.inf (rsC K φ)
    rw [sum_emb h hmem hcos] at this
    exact ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => Multiset.singleton_bind _ _)
  · subst e'
    rw [Multiset.mem_singleton.1 m]
    exact (H g hg).2

end DworkFamily.F.CyclotomicInductionSwitch
