import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFive.Part02

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.G.LocalCurveModels
theorem obstructionBilinear_of (h1 : L1) (h3 : L3) (o2 : O2) (pa : ShortPathIntegrals) (dl : DL) : ObstructionBilinear := by
  intro l hl Ω κ _ _ b a ε k Λ r' S'
  have q0 : NormedRingCondition l ℂ_[l] := ⟨S'.C.ul, (Nat.cast_ne_zero.2 hl.1.ne_zero).isUnit, fun x => by
    rw [norm_mul, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.norm_p, inv_mul_eq_div]⟩
  have q' := bq_of_bq_of_l1 S'.C.toLr h1 hl.1.pos q0
  obtain ⟨d', e', D', -, c'⟩ := exists_addMonoidHom_derivative S'.C.toLr h1
  have P := fun x y e (s : IsModelMapWithOrders Λ.E S' x y e) u x₁ y₁ n n' => pa l S'.K _ x y x₁ y₁ hl.1 Λ.E.ok.1 q' ((norm_const_le₃ S'.C.toLr _).trans (Subring.closure_le (t := ShortPathIntegralLemmas.ob q0).2 (fun _ m => m.2) Λ.E.la.2)) s.2.2.1 s.2.2.2.1 u n n' s.2.2.2.2.1
  refine ⟨fun x y e s u => ?_, fun r S T W α₀ w u v u' v' al un ab ab' γ => ?_⟩
  · obtain ⟨x₁, y₁, μ, ω₁, m, n, n', e₁, f, g, -⟩ := dl l Ω κ b a ε k Λ r' S' x y e s u
    obtain ⟨α, β, h, -⟩ := P x y e s u x₁ y₁ n n' e₁
    refine ⟨-α, μ - β, fun ω o => ?_⟩
    rw [← e'] at f g o ⊢
    obtain ⟨i, j⟩ := h d' ω ω₁ D' (c' _) o f
    rw [map_neg, map_sub, i, j]
    exact ⟨by simpa using m, by convert g using 1; ring⟩
  obtain ⟨x₁, y₁, μ, ω₁, m, n, n', e₁, f, g, I⟩ := dl l Ω κ b a ε k Λ r' S' _ _ _ T.sh.1 un
  obtain ⟨i₁, i1, i2, i3, i4⟩ := I r S T W rfl rfl
  obtain ⟨α, β, h, H⟩ := P _ _ _ T.sh.1 un x₁ y₁ n n' e₁
  have q := bq_of_bq_of_l1 S.C.toLr h1 hl.1.pos q0
  have qW := bq_of_bq_of_l1 W.C.toLr h1 hl.1.pos q
  obtain ⟨d, e, D, dn, c⟩ := exists_addMonoidHom_derivative S.C.toLr h1
  obtain ⟨δ, δ1, δ2⟩ := exists_coefficientwise_extension W.C.toLr d dn
  obtain ⟨θ, θ1, -⟩ := exists_coefficientwise_extension W.C.toLr S.C.a fun x => (S.C.sp x).2.1
  have l3 := h3 _ _ _ _ _ S.C
  have ca := continuous_addHom_of_norm_le S.C.a fun x => (S.C.sp x).2.1
  obtain ⟨R, r1, r2, r3⟩ := exists_closed_subring_coeff_mem W.C.toLr S.C.A (by rw [show (S.C.A : Set S.K) = {x | S.C.a x = x} from Set.ext fun x => (S.C.sp x).2.2.2.1]; exact isClosed_eq ca continuous_id)
  have hψ : ∀ z, ‖W.ψ z‖ ≤ ‖z‖ ∧ W.ψ z ∈ R := fun z => ⟨(W.C.nr _ _ (norm_nonneg _)).2 fun j i => by rw [W.ok.2]; exact (norm_const_le₃ ..).trans (norm_coeff_le_norm₂ ..), (r3 _).2 fun j i => by rw [W.ok.2]; exact (l3.2.1 _ 0).1⟩
  obtain ⟨i, j1, j2, j3⟩ := exists_inverse_sub_mem_closed_subring qW.1 r1 i1 i2 ((r3 _).2 i3) ((hψ _).1.trans_lt n) (hψ _).2
  rw [map_sub, sub_sub_sub_cancel_left] at j3
  obtain ⟨-, -, cv, ⟨z, -, z1, -⟩, -⟩ := T.on 0
  have two : ∀ {r} (S : Sv Λ.P r) {y z : S.K}, y * z = 1 → 2 * y * Ring.inverse (2 * y) = 1 := fun S y z o => Ring.mul_inverse_cancel _ ((map_ofNat S.C.c 2 ▸ (two_ne_zero (α := ℂ_[l])).isUnit.map S.C.c :).mul (.of_mul_eq_one z o))
  have cc : ∀ s, W.ψ (S'.C.c s) = W.C.c (S.C.c s) := fun s => eq_of_forall_coeff_eq W.C.toLr fun j n => by rw [W.ok.2, S'.C.cs, W.C.cs]; split_ifs <;> simp
  have dc : ∀ s, δ (W.C.c s) = W.C.c (d s) := fun s => eq_of_forall_coeff_eq W.C.toLr fun j n => by rw [δ1, W.C.cs, W.C.cs]; split_ifs <;> simp
  obtain ⟨η1, η2, -⟩ := o2 _ _ _ _ _ _ _ _ _ _ _ _ _ Λ.E S S' T W α₀ w _ al (fun _ _ => rfl) γ
  generalize (_ : S.K) * Ring.inverse (2 * (T.p (Fin.castSucc 1)).2) = η at η1 η2
  rw [Tm.g, Fin.castSucc_zero, show Ring.inverse (_ - _) = i from (IsUnit.of_mul_eq_one _ j3).mul_left_cancel ((Ring.mul_inverse_cancel _ (.of_mul_eq_one _ j3)).trans j3.symm), mul_assoc] at η1
  obtain ⟨G, g1, g2⟩ := H W.K W.ψ R qW hψ r1 _ (r2 _ T.sh.2.1) _ (r2 _ T.sh.2.2.1) i j1 j2 j3 (by simpa [cc] using congrArg W.C.c cv)
  have t2 := two S z1
  have dt : d (T.p 0).1 = 2 * (T.p 0).2 * (d (T.p 0).1 * Ring.inverse (2 * (T.p 0).2)) := by linear_combination -d (T.p 0).1 * t2
  rw [ArePolarPartPrimitives, ← e] at ab
  rw [← e] at η1
  generalize d (T.p 0).1 * Ring.inverse _ = ω at η1 dt
  have dv := congrArg d cv
  simp only [sq, D.2, map_sub, c, dt, show d 1 = 0 from map_one S.C.c ▸ c 1] at dv
  replace dv : d (T.p 0).2 = (3 * (T.p 0).1 ^ 2 - 2 * (1 + S.C.c Λ.E.la.1) * (T.p 0).1 + S.C.c Λ.E.la.1) * ω := (IsUnit.of_mul_eq_one _ t2).mul_left_cancel (by linear_combination dv)
  replace g2 := congrArg (fun z => po (W.C.co (W.C.h z)) γ) (g2 δ (W.C.c ω) i₁ (δ2 D) (fun z => eq_of_forall_coeff_eq W.C.toLr fun j n => by rw [δ1, W.ok.2, c, map_zero]; rfl) (by simp only [dc, dt, map_mul, map_ofNat])
    (by simp only [dc, dv, cc, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat]) i1)
  have w3 := h3 _ _ _ _ _ W.C
  have ι1 : ∀ s, W.C.ι s = S.C.c s.1 := fun s => by rw [W.ok.1]; rfl
  have p1 := fun z => (w3.2.2.2 _ _ W.C d δ D.1 (fun s x => by rw [ι1, D.2, c, mul_zero, add_zero]) δ1 z).2
  have p2 := fun z => ((h3 _ _ _ _ _ S'.C).2.2.2 _ _ W.C S.C.c W.ψ (continuous_addHom_of_norm_le _ (norm_const_le₃ S.C.toLr)) (fun s x => by rw [ι1, S'.V.md.1]; exact map_mul S.C.c ..) W.ok.2 z).2
  have p3 := (w3.2.2.2 _ _ W.C S.C.a θ ca (fun s x => by rw [ι1]; exact projection_mul_of_mem_inter _ (l3.2.1 _ x).1 (l3.2.1 _ x).2.1 (l3.2.1 _ x).2.2) θ1 G).2
  rw [show θ G = G from eq_of_forall_coeff_eq W.C.toLr fun j n => (θ1 ..).trans ((S.C.sp _).2.2.2.1.1 ((r3 _).1 g1 j n))] at p3
  have p4 : S.C.h (po (W.C.co (W.C.h G)) γ) = 0 := h_eq_zero_of_mem_A _ ((S.C.sp _).2.2.2.1.2 ((θ1 ..).symm.trans (by rw [p3]; rfl)))
  have p5 := ((W.C.sp _).2.2.2.2.1.1 i4).1
  rw [map_sub, sub_eq_zero] at p5
  simp only [po, map_add, map_sub, (w3.2.1 _ _).2.2, p5, ← p1, ← p2, Pi.add_apply, Pi.sub_apply, coeff_const_mul₂, δ1 _ _ _, W.ok.2 _ _ _] at g2
  obtain ⟨y, -, y1, -⟩ := un
  have dx : d' T.x = 2 * T.y * (d' T.x * Ring.inverse (2 * T.y)) := by linear_combination -d' T.x * two S' y1
  rw [ArePolarPartPrimitives, ← e'] at ab'
  rw [← e'] at f g
  obtain ⟨a1, a2⟩ := h d' _ ω₁ D' (c' _) dx f
  have u1 := projection_eq_zero_of_derivative_mem S'.C (z := u' + α) (by rw [← e', map_add, a1]; convert add_mem (ab' _ dx).1 m using 1; ring)
  have u2 := projection_eq_zero_of_derivative_mem S'.C (z := v' - (μ - β)) (by rw [← e', map_sub, map_sub, a2]; convert sub_mem (ab' _ dx).2 g using 1; ring)
  rw [map_add, add_eq_zero_iff_eq_neg] at u1
  rw [map_sub, sub_eq_zero, map_sub] at u2
  have := projection_eq_zero_of_derivative_mem S.C (z := W.la w γ + S.C.c (po (S'.C.co (S'.C.h v')) γ) * u - S.C.c (po (S'.C.co (S'.C.h u')) γ) * v + po (W.C.co (W.C.h G)) γ) (by
    rw [← e, map_add, map_sub, map_add, D.2, D.2, c, c]
    convert sub_mem (sub_mem (mul_mem (l3.2.1 (po (S'.C.co (S'.C.h v')) γ) 0).2.1 (ab _ dt).1) (mul_mem (l3.2.1 (po (S'.C.co (S'.C.h u')) γ) 0).2.1 (ab _ dt).2)) η2 using 1
    simp only [po, u1, u2, map_neg, map_sub, Pi.neg_apply, Pi.sub_apply] at η1 ⊢
    linear_combination g2 - η1)
  rw [map_add, map_sub, map_add, p4, (l3.2.1 _ _).2.2, (l3.2.1 _ _).2.2] at this
  linear_combination this
end ProPGrothendieck.ProPGrothendieckLemmas
