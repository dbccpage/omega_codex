import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
@[ext] structure mu_H (R : Type) where
  x : R
  x' : R
  y : R
  y' : R
  z : R
section
variable {R : Type} [CommRing R]
instance mu_mul : Mul (mu_H R) := ⟨fun a b => ⟨a.x + b.x, a.x' + b.x', a.y + b.y, a.y' + b.y', a.z + b.z + a.x * b.y + a.x' * b.y'⟩⟩
instance mu_one : One (mu_H R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance mu_inv : Inv (mu_H R) := ⟨fun a => ⟨-a.x, -a.x', -a.y, -a.y', -a.z + a.x * a.y + a.x' * a.y'⟩⟩
theorem mu_m (a b : mu_H R) : a * b = ⟨a.x + b.x, a.x' + b.x', a.y + b.y, a.y' + b.y', a.z + b.z + a.x * b.y + a.x' * b.y'⟩ := rfl
theorem mu_o : (1 : mu_H R) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem mu_i (a : mu_H R) : a⁻¹ = ⟨-a.x, -a.x', -a.y, -a.y', -a.z + a.x * a.y + a.x' * a.y'⟩ := rfl
instance mu_grp : Group (mu_H R) := Group.ofLeftAxioms (fun a b c => by ext <;> simp only [mu_m] <;> ring)
  (fun a => by ext <;> simp only [mu_m, mu_o] <;> ring) (fun a => by ext <;> simp only [mu_m, mu_o, mu_i] <;> ring)
def mu_e : mu_H R ≃ R × R × R × R × R := ⟨fun a => (a.x, a.x', a.y, a.y', a.z), fun a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
def mu_c : Multiplicative R →* mu_H R := MonoidHom.mk' (fun r => ⟨0, 0, 0, 0, toAdd r⟩) fun a b => by ext <;> simp [mu_m]
def mu_p : mu_H R →* Multiplicative (R × R × R × R) := MonoidHom.mk' (fun a => ofAdd (a.x, a.x', a.y, a.y')) fun _ _ => rfl
theorem mu_rel {g : ℕ} (u v : Fin g → mu_H R) (w : Fin 0 → mu_H R) : rel u v w = 1 ↔
    ∑ i, ((u i).x * (v i).y - (v i).x * (u i).y) + ∑ i, ((u i).x' * (v i).y' - (v i).x' * (u i).y') = 0 := by
  have h (i) : u i * v i * (u i)⁻¹ * (v i)⁻¹ = mu_c (ofAdd ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y'))) := by
    change _ = mu_H.mk _ _ _ _ _
    ext <;> simp only [mu_m, mu_i, toAdd_ofAdd] <;> ring
  have : rel u v w = mu_c (ofAdd (∑ i, ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y')))) := by
    rw [rel, ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
    simp [h, Function.comp_def]
  rw [this, Finset.sum_add_distrib]
  exact ⟨fun h => congrArg mu_H.z h, fun h => by rw [h]; exact map_one _⟩
end
theorem mu_key {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p g 0 Q) (σ : Q →ₜ* Q)
    (l m l' m' : Q →ₜ* Multiplicative ℤ_[p]) (h : S.om l m + S.om l' m' = 0) : S.om (l ∘ σ) (m ∘ σ) + S.om (l' ∘ σ) (m' ∘ σ) = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r := PadicInt.toZModPow (p := p) k
  have : Finite (mu_H (ZMod (p ^ k))) := Finite.of_equiv _ mu_e.symm
  let f (q : Q) : mu_H (ZMod (p ^ k)) := ⟨r (toAdd (l q)), r (toAdd (l' q)), r (toAdd (m q)), r (toAdd (m' q)), 0⟩
  obtain ⟨t, ⟨t0, t1, t2, -⟩, -⟩ := S.univ (mu_H (ZMod (p ^ k))) (IsPGroup.of_card (n := k + (k + (k + (k + k)))) (by
    rw [Nat.card_congr mu_e]; simp [pow_add])) (fun i => f (S.a i)) (fun i => f (S.b i)) ![] (by
      rw [mu_rel]; simpa [ProPSurfaceGroup.om] using congrArg r h)
  let _ : TopologicalSpace (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))) := ⟨rfl⟩
  have lc (l : Q →ₜ* Multiplicative ℤ_[p]) : IsLocallyConstant fun q => r (toAdd (l q)) := (isLocallyConstant_toZModPow₉ k).comp_continuous (by fun_prop)
  have e := continuous_hom_ext_of_topological_generators S.dense (mu_p.comp t) (MonoidHom.mk' (fun q => mu_p (f q)) fun a b => by simp [mu_p, f, ← ofAdd_add])
    (t0.comp mu_p).continuous ((((lc l).prodMk ((lc l').prodMk ((lc m).prodMk (lc m')))).comp ofAdd).continuous) (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact congrArg mu_p (t1 i)
      · exact congrArg mu_p (t2 i)
      · exact i.elim0)
  have e' (q) : ((t q).x, (t q).x', (t q).y, (t q).y') = ((f q).x, (f q).x', (f q).y, (f q).y') := DFunLike.congr_fun e q
  simp only [Prod.mk.injEq] at e'
  have h2 := map_rel S.a S.b (fun i => S.c i (ofAdd 1)) (t.comp σ.toMonoidHom)
  rw [S.one, map_one, eq_comm, mu_rel] at h2
  simp only [MonoidHom.comp_apply, e'] at h2
  simpa [ProPSurfaceGroup.om] using h2
theorem surface_group_lemma_three : SurfaceGroupBasicProperties → ClosedSurfaceMapHasExponent := by
  classical
  rintro ⟨-, hU, hZ, -⟩ p _ g Q _ _ _ S σ
  have := (hZ p).1
  obtain ⟨l0, ⟨a1, a2, -⟩, -⟩ := hU p _ _ Q S (Multiplicative ℤ_[p]) (hZ p).2.1 (Pi.mulSingle 0 (ofAdd 1)) (fun _ => 1) ![] (by simp [rel])
  obtain ⟨m0, ⟨b1, b2, -⟩, -⟩ := hU p _ _ Q S (Multiplicative ℤ_[p]) (hZ p).2.1 (fun _ => 1) (fun _ => ofAdd 1) ![] (by simp [rel])
  have h0 : S.om l0 m0 = 1 := by simp [ProPSurfaceGroup.om, a1, a2, b1, b2, Fin.sum_univ_succ]
  refine ⟨S.om (l0 ∘ σ) (m0 ∘ σ), fun i => i.elim0, fun l m _ _ => ?_⟩
  let l' : Q →ₜ* Multiplicative ℤ_[p] :=
    { toFun t := ofAdd (-S.om l m * toAdd (l0 t)), map_one' := by simp, map_mul' s t := by rw [map_mul l0, toAdd_mul, mul_add, ofAdd_add], continuous_toFun := by fun_prop }
  have e (τ : Q → Q) : S.om (l' ∘ τ) (m0 ∘ τ) = -S.om l m * S.om (l0 ∘ τ) (m0 ∘ τ) := by
    generalize hc : -S.om l m = c
    rw [ProPSurfaceGroup.om, ProPSurfaceGroup.om, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change -S.om l m * _ * _ - -S.om l m * _ * _ = _
    rw [hc]; simp only [Function.comp]; ring
  have := mu_key S σ l m l' m0 (by have := e id; simp only [Function.comp_id] at this; rw [this, h0]; ring)
  rw [e] at this
  linear_combination this
end ProPGrothendieck.CuspidalExtension
