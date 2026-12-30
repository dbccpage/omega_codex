import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.FiniteTypeModel

noncomputable section

namespace ArthurParameters.Ambient.Setup.Form

open RamanujanBound Legs RamanujanBound.Witt Matrix Gauge
open scoped MatrixGroups DualNumber

variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] {Γ : Subgroup SL(𝔖.N, 𝔖.F.K)} {n : ℕ}
  (f : Form Γ n) (J : Ideal S) (w : 𝔖.Window S) (g : 𝔖.Mat (𝔖.Frac S)) (r : S)

def IsFormValue : Prop := ∃ M : Model w g, M.value f = r

def Takes : Prop := ∀ ⦃S' : Type⦄ [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (l : ℕ), J.map a ^ l = ⊥ → f.IsFormValue (w.map a) (g.map (Frac.map a)) (a r)

variable {f J w g r}

theorem IsFormValue.map (a : S →ₐ[𝔖.k] S') : f.IsFormValue w g r → f.IsFormValue (w.map a) (g.map (Frac.map a)) (a r) := fun ⟨M, e⟩ => ⟨M.map a, e ▸ M.value_map f a⟩

theorem IsFormValue.eq {r'} : f.IsFormValue w g r → f.IsFormValue w g r' → r = r' := fun ⟨M, e⟩ ⟨M', e'⟩ => e ▸ e' ▸ M'.value_eq f Γ.one_mem (by simp) M

theorem map_pow_eq (l : ℕ) : J.map (Ideal.Quotient.mkₐ 𝔖.k (J ^ l)) ^ l = ⊥ := by rw [← Ideal.map_pow]; exact Ideal.map_quotient_self _

variable (f) in
theorem exists_takes [IsAdicComplete J S]
    (h : ∀ l : ℕ, IsQuasi (w.map (Ideal.Quotient.mkₐ 𝔖.k (J ^ l))) (g.map (Frac.map (Ideal.Quotient.mkₐ 𝔖.k (J ^ l))))) : ∃ r, f.Takes J w g r := by
  have (l : ℕ) : ∃ r, ∀ (S' : Type) [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S'), J ^ l ≤ RingHom.ker a →
      f.IsFormValue (w.map a) (g.map (Frac.map a)) (a r) := by
    obtain ⟨M⟩ := (h l).model
    obtain ⟨r, e⟩ := Ideal.Quotient.mk_surjective (M.value f)
    refine ⟨r, fun S' _ _ a le => ?_⟩
    obtain ⟨b, rfl⟩ : ∃ b : _ →ₐ[𝔖.k] S', b.comp (Ideal.Quotient.mkₐ 𝔖.k (J ^ l)) = a := ⟨_, Ideal.Quotient.liftₐ_comp _ a le⟩
    simpa [Function.comp_def] using IsFormValue.map b ⟨M, e.symm⟩
  choose r e using this
  obtain ⟨L, lim⟩ := IsPrecomplete.prec' (I := J) r fun {i j} l => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have k : J ^ i ≤ RingHom.ker (Ideal.Quotient.mkₐ 𝔖.k (J ^ i)) := fun _ => Ideal.Quotient.eq_zero_iff_mem.2
    exact Ideal.Quotient.eq.1 ((e i _ _ k).eq (e j _ _ ((Ideal.pow_le_pow_right l).trans k)))
  refine ⟨L, fun S' _ _ a l z => ?_⟩
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker] at z
  exact (RingHom.sub_mem_ker_iff a).1 (z (by simpa using SModEq.sub_mem.1 (lim l))) ▸ e l S' a z

namespace Takes

variable (t : f.Takes J w g r)
include t

theorem map (b : S →ₐ[𝔖.k] S') {J' : Ideal S'} (le : J ≤ J'.comap b) : f.Takes J' (w.map b) (g.map (Frac.map b)) (b r) := fun _ _ _ a l z => by
  have : J.map (a.comp b) ≤ J'.map a := Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem a (le m)
  simpa [Function.comp_def] using t (a.comp b) l (le_bot_iff.1 (z ▸ Ideal.pow_right_mono this l))

theorem eq [IsAdicComplete J S] {g' r' γ} {h : 𝔖.Gauge S} (t' : f.Takes J (h • w) g' r') (m : γ ∈ Γ)
    (e : ∀ ⦃S' : Type⦄ [CommRing S'] [Algebra 𝔖.k S'] (a : S →ₐ[𝔖.k] S') (l : ℕ), J.map a ^ l = ⊥ →
      (g' * (lin₀ h).1.map rat).map (Frac.map a) = (γ.1.map (algebraMap _ _) * g).map (Frac.map a)) : r' = (char h).1 ^ n * r := by
  suffices (char h⁻¹).1 ^ n * r' = r by rw [← this, ← mul_assoc, ← mul_pow]; simp
  refine (IsHausdorff.eq_iff_smodEq (I := J)).2 fun l => ?_
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
  obtain ⟨M, v⟩ := t _ l (map_pow_eq l)
  obtain ⟨M', v'⟩ := t' _ l (map_pow_eq l)
  replace e := e _ l (map_pow_eq l)
  have := M.value_eq f m (e.trans (by simp [Matrix.map_mul, Function.comp_def])) <| M'.smul (Gauge.map (Ideal.Quotient.mkₐ 𝔖.k (J ^ l)) h⁻¹)
    (by rw [← Window.map_smul, inv_smul_smul]) <| by
      have : g' * (lin₀ h).1.map rat * (lin₀ h⁻¹).1.map rat = g' := by rw [mul_assoc, ← Matrix.map_mul, map_inv, Units.mul_inv]; simp
      conv_lhs => rw [← this, Matrix.map_mul]
      congr 1; ext; exact Frac.map_rat ..
  rw [Model.value_smul, v, v', char_map] at this
  rwa [map_mul, map_pow]

end Takes

instance : Module.Finite 𝔖.k 𝔖.k[ε] := inferInstanceAs (Module.Finite 𝔖.k (𝔖.k × 𝔖.k))

variable (𝔖) in
def _root_.ArthurParameters.Ambient.Setup.flat : 𝔖.k[ε] →ₐ[𝔖.k] 𝔖.k[ε] := (Algebra.ofId _ _).comp (TrivSqZeroExt.fstHom 𝔖.k 𝔖.k 𝔖.k)

structure Embeds {ι : Type} (f : ι → Form Γ n) : Prop where
  exists_ne (x : 𝔖.Display 𝔖.k) : ∃ i, (f i).val x ≠ 0
  separates (x y : 𝔖.Display 𝔖.k) (c) : (∀ i, (f i).val x = c * (f i).val y) → ∃ γ ∈ Γ, ∃ h : 𝔖.Gauge 𝔖.k,
    h • x.window = y.window ∧ ∀ s, y.g s * (lin₀ h).1.map (𝔖.val s) = γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s
  immersion (x : 𝔖.Display 𝔖.k[ε]) (c) : (∀ i, (f i).val x = c * 𝔖.flat ((f i).val x)) → (x.V * (x.map 𝔖.flat).V⁻¹).1 ∈ ParahoricSubring _ 𝔖.Tᶜ

theorem exists_display [Algebra.FiniteType 𝔖.k S] {ι : Type} {f : ι → Form Γ n} {r : ι → S} (Q : IsQuasi w g) {l : ℕ} (nil : J ^ l = ⊥)
    (t : ∀ i, (f i).Takes J w g (r i)) : ∃ x : 𝔖.Display S, x.window = w ∧ (∀ s, x.g s = g.map (Frac.val s)) ∧ ∀ i, (f i).val x = r i := by
  obtain ⟨M⟩ := Q.model
  obtain ⟨x, a, b, c⟩ := M.exists_display (Γ := Γ) (n := n)
  exact ⟨x, a, b, fun i => IsFormValue.eq ⟨M, (c _).symm⟩ (by simpa [funext Frac.map_id] using t i (.id _ _) l (by rw [← Ideal.map_pow, nil, Ideal.map_bot]))⟩

end ArthurParameters.Ambient.Setup.Form
