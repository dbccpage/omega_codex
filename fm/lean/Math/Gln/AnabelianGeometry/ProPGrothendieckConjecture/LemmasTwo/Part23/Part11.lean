import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {R : Type} [CommRing R]
theorem cuspidalExtension_conj_of_x_eq_zero (A B : CuspidalExtension.mu_H R) (h : B.x = 0) (h' : B.x' = 0) : A * B * A⁻¹ = ⟨0, 0, B.y, B.y', B.z + A.x * B.y + A.x' * B.y'⟩ := by
  ext <;> simp only [CuspidalExtension.mu_m, CuspidalExtension.mu_i, h, h'] <;> ring
def hf_d : Multiplicative (R × R) →* CuspidalExtension.mu_H R := MonoidHom.mk' (fun r => ⟨0, 0, (toAdd r).1, 0, (toAdd r).2⟩) fun a b => by ext <;> simp [CuspidalExtension.mu_m]
theorem hf_rel {g k : ℕ} (u v : Fin g → CuspidalExtension.mu_H R) (y z : Fin k → R) : CuspidalExtension.rel u v (fun i => (⟨0, 0, y i, 0, z i⟩ : CuspidalExtension.mu_H R)) =
    ⟨0, 0, ∑ i, y i, 0, ∑ i, ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y')) + ∑ i, z i⟩ := by
  have h (i) : u i * v i * (u i)⁻¹ * (v i)⁻¹ = CuspidalExtension.mu_c (ofAdd ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y'))) := by
    change _ = CuspidalExtension.mu_H.mk _ _ _ _ _
    ext <;> simp only [CuspidalExtension.mu_m, CuspidalExtension.mu_i, toAdd_ofAdd] <;> ring
  have h1 : (List.ofFn fun i => u i * v i * (u i)⁻¹ * (v i)⁻¹).prod =
      CuspidalExtension.mu_c (ofAdd (∑ i, ((u i).x * (v i).y - (v i).x * (u i).y + ((u i).x' * (v i).y' - (v i).x' * (u i).y')))) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
    simp [h, Function.comp_def]
  have h2 : (List.ofFn fun i => (⟨0, 0, y i, 0, z i⟩ : CuspidalExtension.mu_H R)).prod = hf_d (ofAdd (∑ i, (y i, z i))) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
    rfl
  rw [CuspidalExtension.rel, h1, h2]
  change CuspidalExtension.mu_H.mk _ _ _ _ _ * CuspidalExtension.mu_H.mk _ _ _ _ _ = _
  ext <;> simp [CuspidalExtension.mu_m, Prod.fst_sum, Prod.snd_sum]
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem hf_sum (S : CuspidalExtension.ProPSurfaceGroup p g n Q) {A : Type} [CommGroup A] (F : Q →* A) : ∏ i, F (S.c i (ofAdd 1)) = 1 := by
  have c1 : ∀ x y : A, x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]
  have := CuspidalExtension.map_rel S.a S.b (fun i => S.c i (ofAdd 1)) F
  rw [S.one, map_one, CuspidalExtension.rel] at this
  simpa [c1, List.prod_ofFn] using this.symm
variable [Pf Q]
theorem hf_key (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) Q) (σ : Q →* Q) (u : ℤ_[p]) (t : Fin (n + 1) → Q) (l m : Q →ₜ* Multiplicative ℤ_[p])
    (hσ : ∀ i, σ (S.c i (ofAdd 1)) = t i * S.c i (ofAdd u) * (t i)⁻¹) (hm : ∀ i, m (S.c i (ofAdd 1)) = 1) :
    ∑ i, (toAdd (m (σ (S.a i))) * toAdd (l (σ (S.b i))) - toAdd (m (σ (S.b i))) * toAdd (l (σ (S.a i)))) =
      u * (∑ i, (toAdd (m (S.a i)) * toAdd (l (S.b i)) - toAdd (m (S.b i)) * toAdd (l (S.a i))) - ∑ i, toAdd (m (t i)) * toAdd (l (S.c i (ofAdd 1)))) := by
  refine PadicInt.ext_of_toZModPow.1 fun k => ?_
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let r := PadicInt.toZModPow (p := p) k
  have : Finite (CuspidalExtension.mu_H (ZMod (p ^ k))) := Finite.of_equiv _ CuspidalExtension.mu_e.symm
  let f (q : Q) : CuspidalExtension.mu_H (ZMod (p ^ k)) := ⟨r (toAdd (m q)), 0, r (toAdd (l q)), 0, 0⟩
  let y (i : Fin (n + 1)) : ZMod (p ^ k) := r (toAdd (l (S.c i (ofAdd 1))))
  let w : ZMod (p ^ k) := ∑ i, (r (toAdd (m (S.a i))) * r (toAdd (l (S.b i))) - r (toAdd (m (S.b i))) * r (toAdd (l (S.a i))))
  let z : Fin (n + 1) → ZMod (p ^ k) := Pi.single 0 (-w)
  have hz : ∑ i, z i = -w := by simp [z]
  have hy : ∑ i, y i = 0 := by
    have := congrArg toAdd (hf_sum S l.toMonoidHom)
    rw [toAdd_prod, toAdd_one] at this
    change ∑ i, r _ = 0
    rw [← map_sum]
    exact (congrArg r this).trans (map_zero r)
  obtain ⟨T, ⟨T0, T1, T2, T3⟩, -⟩ := S.univ (CuspidalExtension.mu_H (ZMod (p ^ k))) (IsPGroup.of_card (n := k + (k + (k + (k + k)))) (by
    rw [Nat.card_congr CuspidalExtension.mu_e]; simp [pow_add])) (fun i => f (S.a i)) (fun i => f (S.b i)) (fun i => ⟨0, 0, y i, 0, z i⟩) (by
      rw [hf_rel, hy, hz, CuspidalExtension.mu_o]
      ext <;> simp [f, w])
  let _ : TopologicalSpace (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))) := ⟨rfl⟩
  let _ : TopologicalSpace (CuspidalExtension.mu_H (ZMod (p ^ k))) := ⊥
  have : DiscreteTopology (CuspidalExtension.mu_H (ZMod (p ^ k))) := ⟨rfl⟩
  have lc (l : Q →ₜ* Multiplicative ℤ_[p]) : IsLocallyConstant fun q => r (toAdd (l q)) := (isLocallyConstant_toZModPow₉ k).comp_continuous (by fun_prop)
  have e := continuous_hom_ext_of_topological_generators S.dense (CuspidalExtension.mu_p.comp T) (MonoidHom.mk' (fun q => CuspidalExtension.mu_p (f q)) fun a b => by simp [CuspidalExtension.mu_p, f, ← ofAdd_add])
    (T0.comp CuspidalExtension.mu_p).continuous ((((lc m).prodMk ((IsLocallyConstant.const (0 : ZMod (p ^ k))).prodMk ((lc l).prodMk (IsLocallyConstant.const (0 : ZMod (p ^ k)))))).comp ofAdd).continuous) (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact congrArg CuspidalExtension.mu_p (T1 i)
      · exact congrArg CuspidalExtension.mu_p (T2 i)
      · refine (congrArg CuspidalExtension.mu_p (T3 i)).trans ?_
        simp [CuspidalExtension.mu_p, f, y, hm])
  have e' (q) : ((T q).x, (T q).x', (T q).y, (T q).y') = (r (toAdd (m q)), 0, r (toAdd (l q)), 0) := DFunLike.congr_fun e q
  simp only [Prod.mk.injEq] at e'
  have hc (i) : T (S.c i (ofAdd u)) = ⟨0, 0, r u * y i, 0, r u * z i⟩ := by
    let G : Multiplicative ℤ_[p] →* CuspidalExtension.mu_H (ZMod (p ^ k)) := MonoidHom.mk' (fun s => ⟨0, 0, r (toAdd s) * y i, 0, r (toAdd s) * z i⟩) fun a b => by
      ext <;> simp [CuspidalExtension.mu_m, add_mul]
    exact DFunLike.congr_fun (continuous_hom_padicInt_ext_one (T.comp (S.c i).toMonoidHom) G (T0.continuous.comp (S.c i).continuous)
      ((((isLocallyConstant_toZModPow₉ k).comp_continuous continuous_toAdd).comp fun a => (⟨0, 0, a * y i, 0, a * z i⟩ : CuspidalExtension.mu_H (ZMod (p ^ k)))).continuous) (by
        refine (T3 i).trans ?_
        simp [G, r])) (ofAdd u)
  have hs (i) : T (σ (S.c i (ofAdd 1))) = ⟨0, 0, r u * y i, 0, r u * z i + r (toAdd (m (t i))) * (r u * y i)⟩ := by
    rw [hσ, map_mul, map_mul, map_inv, hc, cuspidalExtension_conj_of_x_eq_zero _ _ rfl rfl, (e' (t i)).1, (e' (t i)).2.1]
    simp
  have h2 := CuspidalExtension.map_rel S.a S.b (fun i => S.c i (ofAdd 1)) (T.comp σ)
  rw [S.one, map_one] at h2
  simp only [MonoidHom.comp_apply, hs] at h2
  rw [hf_rel] at h2
  have h3 : (0 : ZMod (p ^ k)) = _ := congrArg CuspidalExtension.mu_H.z h2
  simp only [(e' _).1, (e' _).2.1, (e' _).2.2.1, (e' _).2.2.2, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero, add_zero] at h3
  have h4 : ∑ i, r (toAdd (m (t i))) * (r u * y i) = r u * ∑ i, r (toAdd (m (t i))) * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h4] at h3
  change r _ = r _
  simp only [map_sum, map_sub, map_mul]
  linear_combination -h3
end ProPGrothendieck.MotivicMarkedExtensions.W
