import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.CoefficientNormalForm

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module Multiplicative
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ}
theorem exists_split_quotient_of_saturated {B : Submodule ℤ_[p] (Fin h → ℤ_[p])} (s : IsPSaturated B) : ∃ (m : ℕ) (π : _ →ₗ[ℤ_[p]] Fin m → ℤ_[p]) (r : _ →ₗ[ℤ_[p]] _), (∀ a, a ∈ B ↔ π a = 0) ∧ ∀ b, π (r b) = b := by
  have : IsTorsionFree ℤ_[p] (_ ⧸ B) := .of_smul_eq_zero fun c => B.mkQ_surjective.forall.2 fun a e => or_iff_not_imp_left.2 fun n => (Quotient.mk_eq_zero B).2 (mem_of_smul_mem_of_saturated s n ((Quotient.mk_eq_zero B).1 e))
  let e := (finBasis ℤ_[p] (_ ⧸ B)).equivFun
  obtain ⟨r, q⟩ := (e.toLinearMap ∘ₗ B.mkQ).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (e.surjective.comp B.mkQ_surjective))
  exact ⟨_, e.toLinearMap ∘ₗ B.mkQ, r, fun a => by simp, DFunLike.congr_fun q⟩
theorem exists_torsion_point_mul {h' h'' : ℕ} {e : padicIntMvPowerSeries p h' →+* ℂ_[p]} {e' : padicIntMvPowerSeries p h'' →+* ℂ_[p]} (t : Tq e) (t' : Tq e') (L : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] _) (L' : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] _) :
    ∃ ev, Tq ev ∧ ∀ a, ev (th p a) = e (th p (L a)) * e' (th p (L' a)) := by
  obtain ⟨n, t⟩ := t
  obtain ⟨n', t'⟩ := t'
  obtain ⟨ev, ⟨l, v⟩, -⟩ := existsUnique_point_of_character (n := n + n') ((e.toMonoidHom.comp (ktH p _)).comp L.toAddMonoidHom.toMultiplicative * (e'.toMonoidHom.comp (ktH p _)).comp L'.toAddMonoidHom.toMultiplicative) (MonoidHom.ext fun a =>
    (mul_pow _ _ _).trans ((congrArg₂ (· * ·) ((level_mono_of_le t (Nat.le_add_right _ _)).2 _) ((level_mono_of_le t' (Nat.le_add_left _ _)).2 _)).trans (mul_one _)))
  exact ⟨ev, ⟨_, l⟩, v⟩
theorem eq_of_continuous_additive_eq_on_th {S T : padicIntMvPowerSeries p h → ℂ_[p]} (s : Continuous S) (t : Continuous T) (a : ∀ x y, S (x + y) = S x + S y) (b : ∀ x y, T (x + y) = T x + T y) (e : ∀ a, S (th p a) = T (th p a)) (f) : S f = T f :=
  continuous_addMonoidHom_ext_groupElement (S := .mk' S a) (T := .mk' T b) s t e f
theorem sum_mul_eq_sum_mul_of_th {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {n m : ℕ} (l : IsPointOfLevel ev n) (π : (Fin h → ℤ_[p]) →ₗ[ℤ_[p]] Fin m → ℤ_[p]) (F : padicIntMvPowerSeries p h →₀ ℂ_[p]) : ∃ (k : ℕ) (β : Fin k → ℂ_[p]) (f : Fin k → padicIntMvPowerSeries p m), (∀ r : Fin k → ℤ_[p], ∑ b, β b * zC p (r b) = 0 → ∀ b, r b = 0) ∧
    ∀ (S : padicIntMvPowerSeries p h →+ ℂ_[p]) (T : padicIntMvPowerSeries p m →+ ℂ_[p]), Continuous S → Continuous T → (∀ (r : ℤ_[p]) f, T (r • f) = zC p r * T f) → (∀ a, S (th p a) = ev (th p a) * T (th p (π a))) → (F.sum fun f c => c * S f) = ∑ b, β b * T (f b) := by
  obtain ⟨φ, cφ, eφ⟩ := exists_continuous_algHom_th (p := p) (h := h) (p ^ n • .id)
  replace eφ : ∀ a, φ (th p a) = th p (p ^ n • a) := eφ
  obtain ⟨P, cP, eP⟩ := exists_continuous_algHom_th π
  choose g hg using exists_sum_th_mul_eq n cφ eφ
  obtain ⟨k, β, f, li, nf⟩ := exists_coefficient_normal_form (J := F.support × (Fin h → ZMod (p ^ n))) (fun j => F j.1 * ev (th p fun i => (j.2 i).val)) fun j => P (th p (fun i => (j.2 i).val) * φ (g j.1 j.2))
  refine ⟨k, β, f, li, fun S T cS cT sm q => ?_⟩
  · rw [← nf T sm, Fintype.sum_prod_type, Finsupp.sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun u _ => ?_
    conv_lhs => rw [← congrArg S (hg u), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => (congrArg _ ?_).trans (mul_assoc _ _ _).symm
    generalize (fun i => ((y i).val : ℤ_[p])) = y'
    refine eq_of_continuous_additive_eq_on_th (S := fun g => S (th p y' * φ g)) (T := fun g => ev (th p y') * T (P (th p y' * φ g))) (by fun_prop) (by fun_prop) (fun _ _ => by simp only [map_add, mul_add]) (fun _ _ => by simp only [map_add, mul_add]) (fun a => ?_) _
    rw [eφ, ← groupElement_add, q, eP, groupElement_add y', groupElement_nsmul, map_mul, map_pow, l.2, mul_one]
theorem exists_torsion_point_ne_one {I : Type} (S : Finset I) (b : I → Fin h → ℤ_[p]) (o : ∀ a ∈ S, b a ≠ 0) : ∃ ev, Tq ev ∧ ∀ a ∈ S, ev (th p (b a)) ≠ 1 := by
  obtain ⟨E, e, -⟩ := exists_dr_proj_eq_klD (p := p) (h := h)
  by_contra w
  obtain ⟨a, u, z⟩ := Finset.prod_eq_zero_iff.1 ((iwasawaAlgebraBasics_holds p h).2.2.1 (∏ a ∈ S, (th p (b a) - 1)) fun ev t => by_contra fun z => w ⟨ev, t, fun a u q => z (by
    rw [map_prod]; exact Finset.prod_eq_zero u (by rw [map_sub, q, map_one, sub_self]))⟩)
  refine o a u (funext fun i => ?_)
  have := (e (.proj i)).2 (b a)
  rw [sub_eq_zero.1 z] at this
  simpa using (congrArg constantCoeff this).symm
theorem jet_statement_holds : JetsDetectFlat := by
  refine fun p hp h => ⟨exists_dr_proj_eq_klD.imp fun _ => (·.1), fun D B ev d s ⟨n, l⟩ => ?_⟩
  obtain ⟨m, π, r, kb, pr⟩ := exists_split_quotient_of_saturated s
  obtain ⟨E, e, ek⟩ := exists_dr_proj_eq_klD (p := p) (h := m)
  have up : ∀ e', Tq e' → ∃ ev', IsTorsionPointOnFlat ev B ev' ∧ ∀ a, ev' (th p a) = ev (th p a) * e' (th p (π a)) := fun e' t => (exists_torsion_point_mul ⟨n, l⟩ t .id π).imp fun ev' q => ⟨⟨q.1, fun b m => by simp [q.2, (kb b).1 m, groupElement_zero]⟩, q.2⟩
  have dn : ∀ ev', IsTorsionPointOnFlat ev B ev' → ∃ e', Tq e' ∧ ∀ a, ev' (th p a) = ev (th p a) * e' (th p (π a)) := fun ev' f => (exists_torsion_point_mul ⟨n, l⟩ f.1 (-r) r).imp fun e' q => ⟨q.1, fun a => by
    rw [q.2, ← mul_assoc, ← map_mul, ← groupElement_add, ← f.2 _ ((kb _).2 (by simp [pr])), ← map_mul, ← groupElement_add]; simp⟩
  have pw : ∀ {ev' : padicIntMvPowerSeries p h →+* ℂ_[p]} {e' : padicIntMvPowerSeries p m →+* ℂ_[p]}, (∀ a, ev' (th p a) = ev (th p a) * e' (th p (π a))) → ∀ a, ev' (th p a) ^ p ^ n = e' (th p (π a)) ^ p ^ n := fun q a => by rw [q, mul_pow, l.2, one_mul]
  refine ⟨fun S o => ?_, fun F => ?_⟩
  · obtain ⟨e', t, z⟩ := exists_torsion_point_ne_one S (fun a => (p : ℤ_[p]) ^ n • π a) fun a u => smul_ne_zero (padicInt_prime_pow_ne_zero₃ n) (mt (kb a).2 (o a u))
    refine (up e' t).imp fun ev' q => ⟨q.1, fun a u w => z a u ?_⟩
    rw [ev_th_prime_pow_smul, ← pw q.2, w, one_pow]
  obtain ⟨k, β, f, li, tr⟩ := sum_mul_eq_sum_mul_of_th l π F
  have va : ∀ {ev' e'}, Tq ev' → Tq e' → (∀ a, ev' (th p a) = ev (th p a) * e' (th p (π a))) → jt ev' D [] F = ∑ b, β b * e' (f b) := fun {ev' e'} ⟨_, t⟩ ⟨_, t'⟩ q => tr ev'.toAddMonoidHom e'.toAddMonoidHom t.1 t'.1 (continuous_eval_smul t'.1) q
  have zc : Continuous ((zC p).comp (constantCoeff (σ := Fin m))) := (AddMonoidHomClass.isometry_of_norm _ (SenTheoryCharts.norm_zC₂ (p := p))).continuous.comp (WithPiTopology.continuous_constantCoeff (σ := Fin m) ℤ_[p])
  have je : ∀ L : List _, jt ev D (L.map (· ∘ₗ π)) F = ∑ b, β b * zC p (constantCoeff (L.foldr (E ·) (f b))) := fun L => tr (.mk' (fun f => ev ((L.map (· ∘ₗ π)).foldr (D ·) f)) fun _ _ => by rw [foldr_derivation_add, map_add])
    (.mk' (fun f => zC p (constantCoeff (L.foldr (E ·) f))) fun _ _ => by rw [foldr_derivation_add, map_add, map_add]) (l.1.comp' (continuous_foldr_of_dr d _)) (zc.comp' (continuous_foldr_of_dr e L))
    (fun c f => (congrArg (zC p <| constantCoeff ·) ((jtL E L).map_smul c f)).trans (by simp [jtL])) fun a => by
      have := (lv_of_one_add_X_pow_eq_one (ev := (zC p).comp constantCoeff) (n := 0) zc fun i => by simp).2 (π a)
      rw [pow_zero, pow_one] at this
      change ev (List.foldr _ _ _) = _ * ((zC p).comp constantCoeff) (List.foldr _ _ _)
      rw [foldr_th_eq_prod_smul d, foldr_th_eq_prod_smul e, continuous_eval_smul l.1, continuous_eval_smul zc, this, List.map_map, mul_one, mul_comm]; rfl
  have z1 : (∀ b, f b = 0) → ∀ ev', IsTorsionPointOnFlat ev B ev' → jt ev' D [] F = 0 := fun z ev' u => (dn ev' u).elim fun e' q => by simp [va u.1 q.1 q.2, z]
  refine ⟨⟨fun H => z1 fun b => eq_zero_of_constantCoeff_foldr_eq_zero ek fun L => li (fun b => constantCoeff (L.foldr (E ·) (f b))) ((je L).symm.trans (H _ (List.forall_mem_map.2 fun x _ a u => by simp [(kb a).1 u]))) b, fun H L u => ?_⟩, fun ⟨ev', u, o⟩ => ?_⟩
  · have z : ∀ b, f b = 0 := fun b => MvPowerSeries.ext fun d => li (fun b => coeff d (f b)) (seriesVanishingAtTorsionPoints_holds p _ _ f β (fun e' c t => (up e' (tq_iff_r4T.2 ⟨c, t⟩)).elim fun ev' q => (va q.1.1 (tq_iff_r4T.2 ⟨c, t⟩) q.2).symm.trans (H _ q.1)) d) b
    have := je (L.map (· ∘ₗ r))
    rw [List.map_map, List.map_congr_left (g := id) fun x v => LinearMap.ext fun a => sub_eq_zero.1 ((map_sub x (r (π a)) a).symm.trans (u x v ((kb _).2 (by simp [pr])))), List.map_id] at this
    simp [this, z, foldr_derivation_zero]
  obtain ⟨b, o⟩ := not_forall.1 fun z => o (z1 z ev' u)
  obtain ⟨d', o⟩ := not_forall.1 (mt MvPowerSeries.ext o)
  obtain ⟨S, s1, s2⟩ := mk_holds p _ _ f β d' fun z => o (li (fun b => coeff d' (f b)) z b)
  refine ⟨S.image fun y => (p : ℤ_[p]) ^ n • r y.toAdd, Finset.forall_mem_image.2 fun y v w => s1 y v ((pr _).symm.trans ((kb _).1 (mem_of_smul_mem_of_saturated s (padicInt_prime_pow_ne_zero₃ n) w))), fun ev' u w => ?_⟩
  obtain ⟨e', ⟨n', t⟩, q⟩ := dn ev' u
  rw [va u.1 ⟨n', t⟩ q]
  exact s2 (e'.toMonoidHom.comp (ktH p m)) ((primePowMultiples_le_eqLocus_iff n' (e'.toMonoidHom.comp (ktH p m))).1 fun x ⟨y, o⟩ => (congrArg (fun v => e' (th p v)) o).symm.trans ((ev_th_prime_pow_smul _ _).trans (t.2 _))).1 (by simp) (fun y v z => w _ (Finset.mem_image_of_mem _ v) (by
    rw [ev_th_prime_pow_smul, pw q, pr, show e' (th p y.toAdd) = 1 from z, one_pow])) e' t.1 fun i => by simp [ktH, groupElement_single_eq_one_add_X]
end ProPGrothendieck.CharacterVariety
