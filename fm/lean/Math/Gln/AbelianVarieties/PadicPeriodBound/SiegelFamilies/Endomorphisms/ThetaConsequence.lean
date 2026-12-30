import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.AdditionFormula
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.SymmetricMatrixCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open B

theorem inRow_of (hS : Stk) : InRow := by
  intro K₀ n g Φ Z c l _ St Fm y hy
  have sy : ∀ τ, (Z τ).IsSymm := fun τ => ((St.rng.2 _).1 ⟨τ, rfl⟩).1
  let V := {τ | Sieg (Z τ)}
  have an : ∀ β, AnalyticOnNhd ℂ (fun τ => nul (Z τ) β) V := LevelRing.Z.analyticOnNhd_thetaNull₃ (LevelRing.Z.sieg_open sy) fun _ h => h
  have ap : ∀ P : MP (CharacteristicVector₂ (g + g)) K₀, AnalyticOnNhd ℂ (fun τ => MvPolynomial.aeval (nul (Z τ)) P) V := fun P => by
    simpa only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] using LevelRing.Z.analyticOnNhd_mvPolynomial_eval₂ an (MvPolynomial.map (algebraMap K₀ ℂ) P)
  let f : Option (Option (Fin n)) → RegK Φ K₀ := fun s => s.elim ⟨_, K.inv_mem_regularFunctions⟩ fun s => s.elim ⟨_, K.a_mem⟩ fun i => ⟨_, K.y_mem i⟩
  choose e F H _ hH h0 hq using fun s => St.gen (f s) ⟨y, hy⟩
  refine ⟨_, ∏ s, H s, .prod _ _ _ fun s _ => hH s, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => h0 s, fun τ₁ s₁ h₁ => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at h₁
  let Q := fun (f : BaseFunction Φ) (F G : Fn n) => AnalyticOnNhd ℂ F V ∧ AnalyticOnNhd ℂ G V ∧ ∀ τ : Φ.T, f τ * G τ = F τ
  have qa : ∀ {f F G f' F' G'}, Q f F G → Q f' F' G' → Q (f + f') (fun τ => F τ * G' τ + F' τ * G τ) fun τ => G τ * G' τ := fun a b =>
    ⟨(a.1.mul b.2.1).add (b.1.mul a.2.1), a.2.1.mul b.2.1, fun τ => by simp only [← a.2.2, ← b.2.2, Pi.add_apply]; ring⟩
  have qm : ∀ {f F G f' F' G'}, Q f F G → Q f' F' G' → Q (f * f') (fun τ => F τ * F' τ) fun τ => G τ * G' τ := fun a b =>
    ⟨a.1.mul b.1, a.2.1.mul b.2.1, fun τ => by simp only [← a.2.2, ← b.2.2, Pi.mul_apply]; ring⟩
  have qc : ∀ a : ℂ, Q (fun _ => a) (fun _ => a) fun _ => 1 := fun a => ⟨analyticOnNhd_const, analyticOnNhd_const, fun _ => mul_one a⟩
  let S : Subring (BaseFunction Φ) :=
    { carrier := {f | ∃ F G, Q f F G ∧ G τ₁ ≠ 0}
      mul_mem' := fun ⟨_, _, a, a'⟩ ⟨_, _, b, b'⟩ => ⟨_, _, qm a b, mul_ne_zero a' b'⟩
      one_mem' := ⟨_, _, qc 1, one_ne_zero⟩
      add_mem' := fun ⟨_, _, a, a'⟩ ⟨_, _, b, b'⟩ => ⟨_, _, qa a b, mul_ne_zero a' b'⟩
      zero_mem' := ⟨_, _, qc 0, one_ne_zero⟩
      neg_mem' := fun ⟨F, G, a, a'⟩ => ⟨-F, G, ⟨a.1.neg, a.2.1, fun τ => by simp [a.2.2]⟩, a'⟩ }
  have m : ∀ s, (f s).1 ∈ S := fun s => ⟨_, _, ⟨ap (F s), ap (H s), hq s⟩, h₁ s (Finset.mem_univ _)⟩
  choose A G hA G0 using fun f : RegK Φ K₀ => K.regK_le Fm.b_dvd.2.1 S (fun c _ => ⟨_, _, qc c, one_ne_zero⟩) (fun i => m (some (some i))) (m (some none))
    (fun _ => m none) f.2
  have key : ∀ (f : RegK Φ K₀) {F' G'}, Q f F' G' → A f τ₁ / G f τ₁ * G' τ₁ = F' τ₁ := fun f F' G' q => by
    rw [div_mul_eq_mul_div, div_eq_iff (G0 f)]
    refine ((hA f).1.mul q.2.1).eqOn_of_preconnected_of_eventuallyEq (q.1.mul (hA f).2.1) (LevelRing.Z.sieg_convex sy).isPreconnected (St.sieg y hy).1 ?_ s₁
    filter_upwards [Fm.dom.1.mem_nhds hy] with τ h
    linear_combination G f τ * q.2.2 ⟨τ, h⟩ - G' τ * (hA f).2.2 ⟨τ, h⟩
  let φ : RegK Φ K₀ →+* ℂ :=
    { toFun := fun f => A f τ₁ / G f τ₁
      map_one' := (mul_one _).symm.trans (key 1 (qc 1))
      map_zero' := (mul_one _).symm.trans (key 0 (qc 0))
      map_mul' := fun a b => by rw [div_mul_div_comm, eq_div_iff (mul_ne_zero (G0 a) (G0 b))]; exact key (a * b) (qm (hA a) (hA b))
      map_add' := fun a b => by rw [div_add_div _ _ (G0 a) (G0 b), eq_div_iff (mul_ne_zero (G0 a) (G0 b)), mul_comm (G a τ₁) (A b τ₁)]; exact key (a + b) (qa (hA a) (hA b)) }
  obtain ⟨τ', h'⟩ := St.full φ fun f a _ e => (mul_one _).symm.trans (key f (e ▸ qc a))
  obtain ⟨β, hβ⟩ := St.th
  obtain ⟨c₁, _, hc⟩ := Fm.zero
  let r : Φ.ι → RegK Φ K₀ := fun i => ⟨fun τ => (c₁ i).1 τ, (brgRow _ _ _ Φ Fm.b_dvd.2.1 _).2 ⟨_, (c₁ i).2, fun _ => rfl⟩⟩
  choose ν ν0 hν using hβ
  have hr : ∀ i (τ : Φ.T), (r i).1 τ = ν τ τ.2 * nul (Z τ) (β i) := fun i τ => by
    rw [← X0_zero, ← hν, LevelRing.Z.psi_zero, (hc τ τ.2).1]
  obtain ⟨a, ha⟩ := (prop_iff (v := nul (Z τ₁)) (w := nul (Z τ')) (by simpa only [X0_zero] using exists_thetaChar_ne_zero (hS.facts g).toFacts (St.sieg _ τ'.2).1 0)).2 fun i j => by
    obtain ⟨i, rfl⟩ := β.surjective i
    obtain ⟨j, rfl⟩ := β.surjective j
    have k := key (r i) ⟨(hA (r j)).1.mul (an (β i)), (hA (r j)).2.1.mul (an (β j)), fun τ => by rw [← (hA (r j)).2.2, hr, hr]; ring⟩
    have k' := key (r j) (hA _)
    rw [show A (r i) τ₁ / G (r i) τ₁ = _ from (h' _).trans (hr i τ')] at k
    rw [show A (r j) τ₁ / G (r j) τ₁ = _ from (h' _).trans (hr j τ')] at k'
    exact mul_left_cancel₀ (mul_ne_zero (ν0 _ τ'.2) (G0 (r j))) (by linear_combination nul (Z τ₁) (β i) * k' - k)
  exact St.sat _ τ'.2 τ₁ a s₁ ha

end MumfordTateTateForms.LG.LevelRing
