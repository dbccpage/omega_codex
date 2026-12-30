import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.GluingRelations

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] [Pf D]
def continuousConjHom (h : D) : D →ₜ* D where
  toMonoidHom := (MulAut.conj h).toMonoidHom
  continuous_toFun := by
    change Continuous fun x => h * x * h⁻¹
    fun_prop
theorem continuousConjHom_apply (h x : D) : continuousConjHom h x = h * x * h⁻¹ := rfl

theorem padicHom_eq_conj_of_one (c c' : Multiplicative ℤ_[p] →ₜ* D) (s : D) (h : c (ofAdd 1) = s * c' (ofAdd 1) * s⁻¹) (t) : c t = s * c' t * s⁻¹ :=
  DFunLike.congr_fun (continuous_hom_padicInt_ext_one c.toMonoidHom ((continuousConjHom s).comp c').toMonoidHom c.continuous_toFun ((continuousConjHom s).comp c').continuous_toFun h) t

theorem commutatorProd_eq_one_of_commGroup {A : Type} [CommGroup A] {g : ℕ} (a b : Fin g → A) : dbR a b = 1 := by simp [dbR]
end

theorem exists_double_embedding_extending_aut (K : SurfaceGroupBasicProperties) (X : EveryTypeOccurs) (M : ClosedSurfaceMapHasExponent) (p : ℕ) [Fact p.Prime] (g n N : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g (n + 1) F)
    (σ : F ≃ₜ* F) (u : ℤ_[p]) (hN : N = g + g + n) (h1 : 1 < N) (hE : S.HasCuspExponent σ u) (hc : ∀ i, IsConj (S.c i (ofAdd u)) (σ (S.c i (ofAdd 1)))) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (T : ProPSurfaceGroup p N 0 Q) (i : F →ₜ* Q) (τ : Q ≃ₜ* Q),
    Function.Injective i ∧ T.HasCuspExponent τ u ∧ ∀ x, τ (i x) = i (σ x) := by
  obtain ⟨dn, un, zp, -, hf, -⟩ := K
  obtain ⟨Q, _, _, _, ⟨T⟩⟩ := X p N 0
  have mu : ∀ τ : Q →ₜ* Q, ∃ v, T.HasCuspExponent τ v := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    exact M p k Q T
  subst hN
  obtain ⟨i, i', t, hG, ha, hb⟩ := exists_doubleGluingRelations_generators_eq S un T
  simp only [isConj_iff] at hc
  choose q hq using hc
  have gL : ∀ r, i (S.c (Fin.last n) r) = i' (S.c (Fin.last n) r) := fun r => by
    simpa using padicHom_eq_conj_of_one (i.comp (S.c _)) (i'.comp (S.c _)) 1 (by simpa using hG.1) r
  have gj : ∀ (j : Fin n) r, i (S.c j.castSucc r) = t j * i' (S.c j.castSucc r) * (t j)⁻¹ := fun j r =>
    padicHom_eq_conj_of_one (i.comp (S.c _)) (i'.comp (S.c _)) (t j) (hG.2 j) r
  obtain ⟨h, hh⟩ : ∃ h, h = i (q (Fin.last n)) * (i' (q (Fin.last n)))⁻¹ := ⟨_, rfl⟩
  obtain ⟨τ, t1, t2, t3⟩ := exists_lift_of_doubleGluingRelations un hG ha hb T.pro (i.comp σ) ((continuousConjHom h).comp (i'.comp σ))
    (fun j => i (q j.castSucc) * t j * (i' (q j.castSucc))⁻¹ * h⁻¹) (by
      constructor
      · change i (σ _) = h * i' (σ _) * h⁻¹
        rw [← hq, hh]; simp only [map_mul, map_inv, gL]; group
      · intro j
        change i (σ _) = _ * (h * i' (σ _) * h⁻¹) * _
        rw [← hq]; simp only [map_mul, map_inv, gj]; group)
  replace t1 : ∀ x, τ (i x) = i (σ x) := t1
  replace t2 : ∀ x, τ (i' x) = h * i' (σ x) * h⁻¹ := t2
  have r1 : ∀ x, i x ∈ τ.toMonoidHom.range := fun x => ⟨i (σ.symm x), (t1 _).trans (by simp)⟩
  have r2 : ∀ x, h * i' x * h⁻¹ ∈ τ.toMonoidHom.range := fun x => ⟨i' (σ.symm x), (t2 _).trans (by simp)⟩
  have r3 : h ∈ τ.toMonoidHom.range := by
    convert mul_mem (inv_mem (r2 (q (Fin.last n)))) (r1 (q (Fin.last n))) using 1
    rw [hh]; group
  have r4 : ∀ x, i' x ∈ τ.toMonoidHom.range := fun x => by
    convert mul_mem (mul_mem (inv_mem r3) (r2 x)) r3 using 1
    group
  have r5 : ∀ j, t j ∈ τ.toMonoidHom.range := fun j => by
    convert mul_mem (mul_mem (mul_mem (inv_mem (r1 (q j.castSucc))) ⟨t j, t3 j⟩) r3) (r4 (q j.castSucc)) using 1
    group
  obtain ⟨τ', hτ⟩ := hf p _ 0 Q T τ (surjective_of_double_generators_mem_range dn ha hb τ r1 r4 r5)
  obtain ⟨φ, hφ, -⟩ := exists_lift_of_doubleGluingRelations un hG ha hb S.pro (ContinuousMonoidHom.id F) (ContinuousMonoidHom.id F) 1 ⟨rfl, by simp⟩
  refine ⟨Q, _, _, ‹_›, T, i, τ', Function.LeftInverse.injective (g := φ) hφ, ?_, fun x => (hτ _).trans (t1 x)⟩
  rw [show (τ' : Q → Q) = τ from funext hτ]
  obtain ⟨v, hv⟩ := mu τ
  suffices ∃ l m : Q →ₜ* Multiplicative ℤ_[p], T.om l m = 1 ∧ T.om (l.comp τ) (m.comp τ) = u by
    obtain ⟨l, m, e1, e2⟩ := this
    have := hv.2 l m (fun k => k.elim0) (fun k => k.elim0)
    rw [e1, mul_one] at this
    rwa [← e2.symm.trans this] at hv
  obtain ⟨_, pz, -⟩ := zp p
  rcases n with _ | n
  · have k : Fin g := ⟨0, by omega⟩
    have A : ∀ a b : Fin g → Multiplicative ℤ_[p], ∃ (f : F →ₜ* Multiplicative ℤ_[p]) (l : Q →ₜ* Multiplicative ℤ_[p]), (∀ j, f (S.a j) = a j) ∧ (∀ j, f (S.b j) = b j) ∧
        (∀ j r, f (S.c j r) = 1) ∧ (∀ x, l (i x) = f x) ∧ ∀ x, l (i' x) = 1 := fun a b => by
      obtain ⟨f, f1, f2, -⟩ := exists_continuousHom_of_free_generators S un pz a b 1
      have f3 : f (S.c (Fin.last 0) (ofAdd 1)) = 1 := by rw [map_last_cusp_eq_inv, commutatorProd_eq_one_of_commGroup]; simp
      obtain ⟨l, l1, l2, -⟩ := exists_lift_of_doubleGluingRelations un hG ha hb pz f 1 1 ⟨f3, fun j => j.elim0⟩
      refine ⟨f, l, f1, f2, fun j r => ?_, l1, l2⟩
      rw [Subsingleton.elim (α := Fin 1) j (Fin.last 0)]
      simpa using padicHom_eq_conj_of_one (f.comp (S.c _)) 1 1 (by simpa using f3) r
    obtain ⟨f, l, f1, f2, f3, l1, l2⟩ := A (fun j => ofAdd (if j = k then 1 else 0)) 1
    obtain ⟨e, m, e1, e2, e3, m1, m2⟩ := A 1 fun _ => ofAdd 1
    have o : S.om f e = 1 := by simp [ProPSurfaceGroup.om, f1, f2, e2]
    have o' := hE.2 f e f3 e3
    rw [o, mul_one] at o'
    refine ⟨l, m, ?_, ?_⟩
    · rw [double_alternating_form_eq ha hb, ← o]; simp [ProPSurfaceGroup.om, l1, l2, m1]
    · rw [double_alternating_form_eq ha hb, ← o']; simp [ProPSurfaceGroup.om, l1, l2, m1, t1, t2]
  · obtain ⟨e, -, -, e3⟩ := exists_continuousHom_of_free_generators S un pz 1 1 fun _ => ofAdd 1
    have e4 : ∀ (j : Fin (n + 1)) r, e (S.c j.castSucc r) = r := fun j r => by
      simpa using padicHom_eq_conj_of_one (e.comp (S.c _)) (ContinuousMonoidHom.id _) 1 (by simpa using e3 j) r
    obtain ⟨l, l1, l2, l3⟩ := exists_lift_of_doubleGluingRelations un hG ha hb pz 1 1 (fun j => ofAdd (if j = 0 then 1 else 0)) ⟨rfl, by simp⟩
    obtain ⟨m, m1, m2, -⟩ := exists_lift_of_doubleGluingRelations un hG ha hb pz e e 1 ⟨rfl, by simp⟩
    have lh : l h = 1 := by simp [hh, l1, l2]
    refine ⟨l, m, ?_, ?_⟩
    · rw [double_alternating_form_eq ha hb]; simp [ProPSurfaceGroup.om, l1, l2, l3, m2, e4, -Fin.castSucc_zero]
    · rw [double_alternating_form_eq ha hb]; simp [ProPSurfaceGroup.om, l1, l2, l3, m2, e4, t1, t2, t3, lh, ← hq, -Fin.castSucc_zero]

theorem surfaceGroupDoubling_of_everyTypeOccurs : SurfaceGroupBasicProperties → EveryTypeOccurs → ClosedSurfaceMapHasExponent → SurfaceGroupDoubling := fun K X M p _ g n F _ _ _ S σ u h1 hE hc =>
  exists_double_embedding_extending_aut K X M p g n (2 * g + n) F S σ u (by omega) h1 hE hc
end ProPGrothendieck.CuspidalExtension
