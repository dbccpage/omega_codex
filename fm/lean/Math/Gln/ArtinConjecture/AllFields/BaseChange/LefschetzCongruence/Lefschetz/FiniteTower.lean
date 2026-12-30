import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.FiniteDimension
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Algebra.WittVectors
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.SmithTheorem
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.TruncatedHomology
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.TraceTheorem.Statements
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory HomologicalComplex

section
variable {A W R : Type} [CommGroup A] [CommRing W] [CommRing R] (χ : A →* W) (φ : W →+* R)

theorem red_map_smul {C : ChainComplex (ModuleCat.{0} W) ℕ} (c : W) (u : C ⟶ C) : (red φ).map (c • u) = φ c • (red φ).map u := by
  let _ := φ.toAlgebra
  refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext ?_
  exact (LinearMap.baseChange_smul (A := R) c (u.f i).hom).trans (algebraMap_smul R c _).symm

theorem homologyFunctor_smul {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] [Linear R 𝒜] {s : ComplexShape ℕ} {B : HomologicalComplex 𝒜 s}
    (i : ℕ) (c : R) (u : B ⟶ B) :
    (homologyFunctor _ _ i).map (c • u) = c • (homologyFunctor _ _ i).map u := by
  have := ShortComplex.homologyMap_smul (a := c) (φ := (shortComplexFunctor _ _ i).map u)
  exact this

theorem FiniteCoh.isLinearMap_lef {C : ChainComplex (ModuleCat.{0} R) ℕ} (h : FiniteCoh C) : IsLinearMap R (lefschetzNumber (C := C)) := by
  obtain ⟨d, hd⟩ := h.bounded
  have t {M : Type} [AddCommGroup M] [Module R M] (f : M →ₗ[R] M) : tr f = LinearMap.trace R _ (Module.Dual.transpose (R := R) f) := rfl
  have e (u : C ⟶ C) : lefschetzNumber u = ∑ i ∈ Finset.range d, (-1) ^ i * tr ((coh R i).map u.op).hom :=
    finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun i hi => by
      have := hd i (by simpa using hi)
      rw [Subsingleton.elim ((coh R i).map u.op).hom 0, t, map_zero, map_zero, mul_zero])
  refine ⟨fun u v => ?_, fun c u => ?_⟩
  · have h₁ : (cochains R).map (u + v).op = (cochains R).map u.op + (cochains R).map v.op := by
      ext i x; exact Preadditive.add_comp _ _ (ModuleCat.of R R) (u.f i) (v.f i) x
    have h₂ (i) : (coh R i).map (u + v).op = (coh R i).map u.op + (coh R i).map v.op :=
      (congrArg (homologyFunctor _ _ i).map h₁).trans (Functor.map_add _)
    simp only [e, h₂, t, ModuleCat.hom_add, map_add, mul_add, Finset.sum_add_distrib]
  · have h₁ : (cochains R).map (c • u).op = c • (cochains R).map u.op := by
      ext i x; exact Linear.smul_comp _ _ (ModuleCat.of R R) c (u.f i) x
    have h₂ (i) : (coh R i).map (c • u).op = c • (coh R i).map u.op :=
      (congrArg (homologyFunctor _ _ i).map h₁).trans (homologyFunctor_smul _ _ _)
    simp only [e, h₂, t, ModuleCat.hom_smul, map_smul, mul_smul_comm, Finset.smul_sum]

theorem exists_reduce_aux {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Preadditive ℬ] [Linear W ℬ] (C : 𝒜 ⥤ ℬ) (F : ℬ ⥤ ModuleCat.{0} R)
    [F.Additive] (G : 𝒜 ⥤ ModuleCat.{0} R) (ε : C ⋙ F ≅ G) (Y : 𝒜) (h : ∀ B (c : W) (u : B ⟶ B), F.map (c • u) = φ c • F.map u) :
    ∃ (e : F.obj (C.obj Y) ≃ₗ[R] G.obj Y) (Ψ : End (C.obj Y) →+* Module.End R (G.obj Y)), (∀ u, Ψ u = e.conjRingEquiv (F.map u).hom) ∧
      (∀ (c : W) u, Ψ (c • u) = φ c • Ψ u) ∧ ∀ f : End Y, Ψ (C.mapEnd Y f) = (G.map f).hom := by
  let e : F.obj (C.obj Y) ≃ₗ[R] _ := (ε.app Y).toLinearEquiv
  refine ⟨e, e.conjRingEquiv.toRingHom.comp ((ModuleCat.endRingEquiv _).toRingHom.comp (.mk' (F.mapEnd _) fun _ _ => F.map_add)),
    fun _ => rfl, fun c u => ?_, fun f => ?_⟩
  · have := congrArg (fun v => e.conj v.hom) (h _ c u)
    rw [ModuleCat.hom_smul, e.conj.map_smul] at this; exact this
  · rw [← NatIso.naturality_1 ε f]; rfl

theorem exists_reduce (Y : Space A) (i : ℕ) : ∃ (e : ((red φ).obj ((chains χ).obj Y)).homology i ≃ₗ[R] (Hmg ((φ : W →* R).comp χ) i).obj Y)
    (Ψ : End ((chains χ).obj Y) →+* Module.End R ((Hmg ((φ : W →* R).comp χ) i).obj Y)),
    (∀ u, Ψ u = e.conjRingEquiv (homologyMap ((red φ).map u) i).hom) ∧ (∀ (c : W) u, Ψ (c • u) = φ c • Ψ u) ∧
      ∀ f : End Y, Ψ ((chains χ).mapEnd Y f) = ((Hmg _ i).map f).hom := by
  have : (ModuleCat.extendScalars.{0, 0, 0} φ).Additive := (ModuleCat.extendRestrictScalarsAdj φ).left_adjoint_additive
  have := exists_reduce_aux φ (chains χ) (red φ ⋙ homologyFunctor _ _ i) (Hmg ((φ : W →* R).comp χ) i)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (chains_red χ φ).some (homologyFunctor _ _ i)) Y
    fun B c u => by rw [Functor.comp_map, red_map_smul]; exact homologyFunctor_smul _ _ _
  exact this

variable {Λ : Type} [CommGroup Λ] {Y : Space A}

def chainOp (ρ : Λ →* End Y) : MonoidAlgebra W Λ →ₐ[W] End ((chains χ).obj Y) := MonoidAlgebra.lift _ _ _ (((chains χ).mapEnd Y).comp ρ)

theorem exists_reduce' (ρ : Λ →* End Y) (i : ℕ) : ∃ e : ((red φ).obj ((chains χ).obj Y)).homology i ≃ₗ[R] (Hmg ((φ : W →* R).comp χ) i).obj Y,
    ∀ (g : End Y) h, e.conjRingEquiv (homologyMap ((red φ).map ((chains χ).mapEnd Y g * chainOp χ ρ h)) i).hom =
      ModuleCat.endRingEquiv _ ((Hmg _ i).mapEnd Y g) * (homologyRep _ ρ i).asAlgebraHom (MonoidAlgebra.mapRingHom Λ φ h) := by
  obtain ⟨e, Ψ, h₁, h₂, h₃⟩ := exists_reduce χ φ Y i
  refine ⟨e, fun g h => ?_⟩
  rw [← h₁, map_mul, h₃]
  refine congrArg _ ?_
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t c => rw [chainOp, MonoidAlgebra.lift_single, h₂, MonoidHom.comp_apply, h₃, MonoidAlgebra.mapRingHom_single,
      Representation.asAlgebraHom_single]; rfl

theorem twisted_pow {V : Type} [AddCommGroup V] [Module R V] (ρ : Representation R Λ V) {G : Module.End R V} {p e : ℕ} (hp : p ≠ 0)
    (hG : G ^ p = 1) (hn : ∀ t, ∃ t', ρ t * G = G * ρ t') {h} (he : ρ.asAlgebraHom (h ^ e) = 0) : (G * ρ.asAlgebraHom h) ^ (p * e) = 0 := by
  have h₁ : ∀ a, ∃ a', ρ.asAlgebraHom a * G = G * ρ.asAlgebraHom a' := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb => obtain ⟨⟨a', ha⟩, b', hb⟩ := ha, hb; exact ⟨a' + b', by simp only [map_add, add_mul, mul_add, ha, hb]⟩
    | single t c => obtain ⟨t', h⟩ := hn t; exact ⟨.single t' c, by simp [h]⟩
  have h₂ : ∀ k, ∃ a, (G * ρ.asAlgebraHom h) ^ (k + 1) = G ^ (k + 1) * ρ.asAlgebraHom (a * h) := fun k => by
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := h₁ (a * h)
      exact ⟨b, by rw [pow_succ, ha, mul_assoc, ← mul_assoc _ G, hb, map_mul, pow_succ G (k + 1)]; simp only [mul_assoc]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hp
  obtain ⟨a, ha⟩ := h₂ k
  rw [pow_mul, ha, hG, one_mul, ← map_pow, mul_pow, map_mul, he, mul_zero]

variable {χ φ} [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] {π : W} {j : ℕ}

theorem IsTrunc.finite_iff (hφ : IsTrunc φ π j) (hχ : Faithful χ) (hY : FinDim Y) :
    FiniteCoh ((chains χ).obj Y) ↔ ∀ i, Module.Finite R ((Hmg ((φ : W →* R).comp χ) i).obj Y) := by
  have : ∀ i, Module.Free W (((chains χ).obj Y).X i) := fun _ => hχ.free _
  choose e _ using exists_reduce χ φ Y
  exact ⟨fun h i => (hφ.finite h i).equiv (e i), fun h => hφ.finiteCoh (hY.coh_bounded χ) fun i => .equiv (e i).symm⟩

theorem IsTrunc.dvd_twisted (hφ : IsTrunc φ π j) (hχ : Faithful χ) (hY : FiniteCoh ((chains χ).obj Y)) (ρ : Λ →* End Y) {g : End Y}
    {p e k : ℕ} (hp : p ≠ 0) (hj : k * (p * e) ≤ j) (hg : g ^ p = 1) (hn : ∀ t, ∃ t', ρ t * g = g * ρ t') {h}
    (he : ∀ i, (homologyRep ((φ : W →* R).comp χ) ρ i).asAlgebraHom (MonoidAlgebra.mapRingHom Λ φ h ^ e) = 0) :
    π ^ k ∣ lefschetzNumber ((chains χ).mapEnd Y g * chainOp χ ρ h) := by
  have : ∀ i, Module.Free W (((chains χ).obj Y).X i) := fun _ => hχ.free _
  refine hφ.pow_dvd_lef_of_nilpotent hY _ hj fun i => ?_
  obtain ⟨ε, hε⟩ := exists_reduce' χ φ ρ i
  rw [← ε.conjRingEquiv.map_eq_zero_iff, map_pow, hε]
  refine twisted_pow _ hp (by rw [← map_pow, ← map_pow, hg, map_one, map_one]) (fun t => (hn t).imp fun t' h => ?_) (he i)
  exact (((SemiconjBy.map h.symm ((Hmg ((φ : W →* R).comp χ) i).mapEnd Y))).map (ModuleCat.endRingEquiv _)).symm

theorem IsTrunc.lef_chainOp_eq_trace (hφ : IsTrunc φ π j) (hχ : Faithful χ) (hY : FiniteCoh ((chains χ).obj Y)) (ρ : Λ →* End Y) {d : ℕ}
    (hd : ∀ i, i ≠ d → Subsingleton ((Hmg ((φ : W →* R).comp χ) i).obj Y)) (h) : φ (lefschetzNumber (chainOp χ ρ h)) =
      (-1) ^ d * LinearMap.trace R _ ((homologyRep ((φ : W →* R).comp χ) ρ d).asAlgebraHom (MonoidAlgebra.mapRingHom Λ φ h)) := by
  have : ∀ i, Module.Free W (((chains χ).obj Y).X i) := fun _ => hχ.free _
  choose e he using exists_reduce' χ φ ρ
  have h₁ := he d 1 h
  rw [map_one, map_one, map_one, one_mul, one_mul] at h₁
  rw [← h₁]
  exact (hφ.lef_eq_trace_of_single_degree hY (fun i hi => (e i).subsingleton_congr.2 (hd i hi)) _).trans (congrArg _ (LinearMap.trace_conj' _ (e d)).symm)

end

variable {p n j : ℕ} [hp : Fact p.Prime] {κ Λ R : Type} [Field κ] [CommGroup Λ] {σ : MulAut Λ} [CommRing R] {φ : WittVector p κ →+* R}

omit hp in
theorem Tower.norm_eq (T : Tower p κ n σ) {k : ℕ} (hk : k ≤ n) (t : Λ) : T.ρ (layerNorm p n σ k t) = (T.ρ t * T.g ^ p ^ k) ^ p ^ (n - k) := by
  have : ∀ q j : ℕ, (T.ρ t * T.g ^ q) ^ j = T.ρ (∏ i ∈ Finset.range j, ((σ ^ q) ^ i) t) * T.g ^ (q * j) := fun q j => by
    induction j with
    | zero => simp
    | succ j h =>
      rw [pow_succ, h, mul_assoc, ← mul_assoc (T.g ^ _), T.conj_pow, Finset.prod_range_succ, map_mul, Nat.mul_succ, pow_add, pow_mul σ]
      simp only [mul_assoc]
  rw [this, ← pow_add, Nat.add_sub_cancel' hk, T.g_pow]; simp [layerNorm]

def Tower.gen (T : Tower p κ n σ) (k : ℕ) : End (fix (T.g ^ p ^ k)) := fixMap (Commute.pow_self T.g _)

omit hp in
theorem Tower.gen_pow (T : Tower p κ n σ) (k : ℕ) : T.gen k ^ p ^ k = 1 := by
  have : ∀ (j : ℕ) m (x : (fix (T.g ^ p ^ k)).V.obj m), ((T.gen k ^ j).hom.app m x).1 = T.g ^ j • x.1 := fun j m x => by
    induction j with
    | zero => rfl
    | succ j h => rw [pow_succ', pow_succ' T.g j, mul_smul, ← h]; rfl
  exact hom_ext' fun m x => Subtype.ext ((this _ m x).trans x.2)

omit hp in
theorem Tower.act_gen (T : Tower p κ n σ) (k : ℕ) (t : Λ) : T.act k (σ t) * T.gen k = T.gen k * T.act k t := by
  have : T.ρ (layerNorm p n σ k (σ t)) * T.g = T.g * T.ρ (layerNorm p n σ k t) := by
    rw [T.conj]; simp only [layerNorm, MonoidHom.finsetProd_apply, map_prod σ]
    exact congrArg (T.ρ · * T.g) (Finset.prod_congr rfl fun i _ => DFunLike.congr_fun ((Commute.pow_self σ (p ^ k)).pow_left i).eq t)
  exact hom_ext' fun _ x => Subtype.ext (congrArg (· • x.1) this)

variable [CharP κ p] [PerfectRing κ p]

theorem faithful_teichRoot (k : ℕ) : Faithful (teichRoot p κ k) := fun b hb => by
  have := (faithful_teich (p := p) b hb).map ((WittVector.frobeniusEquiv p κ).symm ^ k)
  rwa [map_sub, map_one] at this

namespace Tower

theorem finiteCoh_layer (T : Tower p κ n σ) (h : FiniteCoh ((chains (teich p κ)).obj T.X)) (k l : ℕ) :
    FiniteCoh ((chains (teichRoot p κ l)).obj (fix (T.g ^ p ^ k))) :=
  (finiteCoh_twist _).2 (h.fix T.finDim (k := n) (by rw [pow_right_comm, T.g_pow, one_pow]))

theorem finiteCoh (T : Tower p κ n σ) (hφ : IsTrunc φ p j) (h : ∀ i, Module.Finite R (T.rep φ n i).asModule) :
    FiniteCoh ((chains (teich p κ)).obj T.X) :=
  (CohIso.finiteCoh (u := (chains _).map (fixOne T.g_pow).hom) fun _ => inferInstance).1
    ((finiteCoh_twist _).1 ((hφ.finite_iff (faithful_teichRoot (n - n)) (T.finDim.fix _)).2 h))

theorem dvd_lef_chainOp_sub_lef (H : TraceCongruence p κ) (T : Tower p κ (n + 1) σ) (hT : FiniteCoh ((chains (teich p κ)).obj T.X)) (h) :
    (p : WittVector p κ) ^ (n / 2) ∣ lefschetzNumber (chainOp (teichRoot p κ (n + 1)) (T.act 0) h) -
      lefschetzNumber ((chains _).mapEnd _ (T.gen 1) * chainOp (teichRoot p κ n) (T.act 1) h) := by
  let L (k l : ℕ) : End ((chains (teichRoot p κ l)).obj (fix (T.g ^ p ^ k))) →ₗ[WittVector p κ] WittVector p κ :=
    (T.finiteCoh_layer hT k l).isLinearMap_lef.mk'
  have key (k l : ℕ) {f : Aut T.X} (h : Commute (T.g ^ p ^ k) f) : L k l ((chains (teichRoot p κ l)).mapEnd _ (fixMap h)) =
      ((WittVector.frobeniusEquiv p κ).symm ^ l) (lefschetzOnFixed (teich p κ) (T.g ^ p ^ k) f) := by rw [lefschetzOnFixed, dif_pos h]; exact lefschetzNumber_chains_ringEquiv_comp _ _
  show _ ∣ L 0 (n + 1) _ - L 1 n _
  clear_value L
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, mul_zero, sub_zero, dvd_zero]
  | add a b ha hb => simpa only [map_add, mul_add, add_sub_add_comm] using dvd_add ha hb
  | single t c =>
    simp only [chainOp, MonoidAlgebra.lift_single, mul_smul_comm, map_smul, ← smul_sub, MonoidHom.comp_apply, ← MonoidHom.map_mul]
    refine Dvd.dvd.mul_left ?_ c
    rw [show T.act 0 t = fixMap (T.commute 0 t) from rfl,
      show T.gen 1 * T.act 1 t = fixMap ((Commute.pow_self T.g _).mul_right (T.commute 1 t)) from rfl, key, key,
      T.norm_eq (by omega), T.norm_eq (by omega)]
    have := map_dvd ((WittVector.frobeniusEquiv p κ).symm ^ (n + 1)) (H n T.X T.finDim hT T.g (T.ρ t) T.g_pow fun i => by
      rw [T.conj_pow, mul_inv_cancel_right]; exact (Commute.all _ _).map T.ρ)
    have e : ∀ w, ((WittVector.frobeniusEquiv p κ).symm ^ (n + 1)) (WittVector.frobenius w) = ((WittVector.frobeniusEquiv p κ).symm ^ n) w :=
      fun w => congrArg ((WittVector.frobeniusEquiv p κ).symm ^ n) ((WittVector.frobeniusEquiv p κ).symm_apply_apply w)
    simpa only [map_pow, map_natCast, map_sub, e, pow_zero, pow_one, Nat.sub_zero, Nat.add_sub_cancel] using this

theorem finite_congr (H : TraceCongruence p κ) (T : Tower p κ (n + 1) σ) (hφ : IsTrunc φ p j)
    (hT : FiniteCoh ((chains (teich p κ)).obj T.X)) {e d : ℕ} (hj : n / 2 * (p * e) ≤ j) {h : MonoidAlgebra R Λ}
    (one : ∀ i (x : T.H φ 1 i), h ^ e • x = 0) (zero : ∀ i, i ≠ d → Subsingleton (T.H φ 0 i)) :
    (p : R) ^ (n / 2) ∣ LinearMap.trace R _ ((T.rep φ 0 d).asAlgebraHom h) := by
  obtain ⟨h, rfl⟩ : h ∈ (MonoidAlgebra.mapRingHom Λ φ).range := by
    clear one
    induction h using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single t c => obtain ⟨c, rfl⟩ := hφ.surjective c; exact ⟨.single t c, by simp⟩
  have h₁ := hφ.dvd_twisted (faithful_teichRoot n) (T.finiteCoh_layer hT 1 n) (T.act 1) (g := T.gen 1) (h := h) hp.out.ne_zero hj
    ((congrArg _ (pow_one p).symm).trans (T.gen_pow 1)) (σ.surjective.forall.2 fun t => ⟨t, T.act_gen 1 t⟩) fun i => LinearMap.ext (one i)
  have h₂ := map_dvd φ ((dvd_sub_left h₁).1 (T.dvd_lef_chainOp_sub_lef H hT h))
  rwa [hφ.lef_chainOp_eq_trace (faithful_teichRoot (n + 1)) (T.finiteCoh_layer hT 0 _) (T.act 0) zero, map_pow, map_natCast,
    (isUnit_neg_one.pow d).dvd_mul_left] at h₂

end Tower
end ArtinAllFields.Tr
