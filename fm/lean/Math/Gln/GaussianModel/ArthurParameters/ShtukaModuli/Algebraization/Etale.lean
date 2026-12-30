import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Normalisation

noncomputable section
namespace ArthurParameters.Carrier
open RamanujanBound Variety MvPowerSeries Germs
variable {k Z : Type} [Field k] {P X : Variety k} {d : ℕ} {T : Z → Germ P d} {γ : Germ X d} {s : X.Form} {f c : MvPowerSeries (Fin d) k}

theorem Germ.chart_normal [IsDomain X.A] (h : s.val ∉ γ.pt.ideal) (inj : ∀ a : X.Form, γ.eval a.val = 0 → a.val = 0)
    (dvd : ∀ {a b : X.Form}, b.val ≠ 0 → Under a.val b.val → b.val ∣ a.val) (int : IsIntegral (γ.chart s) f) (hc : c ∈ γ.chart s) (ne : c ≠ 0)
    (hf : c * f ∈ γ.chart s) : f ∈ γ.chart s := by
  obtain ⟨n, ⟨a, ha, ea⟩, b, hb, eb⟩ := ((eventually_chart hf).and (eventually_chart hc)).exists
  have nb : γ.eval b ≠ 0 := eb ▸ mul_ne_zero ((isUnit h).pow n).ne_zero ne
  have b0 : b ≠ 0 := fun z => nb (by simp [z])
  obtain ⟨L, _, _, _⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra X.A L), IsFractionRing X.A L := ⟨FractionRing X.A, inferInstance, inferInstance, inferInstance⟩
  have unit : IsUnit (algebraMap X.A L s.val) := by simpa using fun z : s.val = 0 => h (z ▸ zero_mem _)
  let : Algebra s.Away L := (IsLocalization.Away.lift s.val unit).toAlgebra
  have : IsScalarTower X.A s.Away L := .of_algebraMap_eq fun a => (IsLocalization.Away.lift_eq s.val unit a).symm
  have : IsFractionRing s.Away L := .isFractionRing_of_isDomain_of_isLocalization (.powers s.val) ..
  have : IsDomain s.Away := (IsFractionRing.injective s.Away L).isDomain
  let ψ := (s.Chart.val.comp (chartEquiv h inj).symm.toAlgHom).toRingHom
  have val (f : γ.chart s) {a} (ha : a ∈ X.deg (n • s.deg)) (e : γ.eval s.val ^ n * f = γ.eval a) :
      algebraMap _ L (ψ f) = algebraMap _ L a / algebraMap _ L s.val ^ n := by
    obtain rfl : chartEquiv h inj (s.frac n a) = f := Subtype.ext (((isUnit h).pow n).mul_left_cancel ((expand_frac h ha).trans e.symm))
    rw [eq_div_iff (unit.pow n).ne_zero]
    simpa [ψ, ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap _ L) (s.frac_spec ha)
  have u := ((under_iff (R := γ.chart s) (a := ⟨_, hf⟩) (b := ⟨c, hc⟩) (mt (congrArg Subtype.val) ne) rfl).2 int).map ψ
  have bL : algebraMap _ L b ≠ 0 := by simpa
  rw [under_iff (D := L) (φ := algebraMap _ L a / algebraMap _ L b)
    (fun z => div_ne_zero bL (unit.pow n).ne_zero (by rw [← val ⟨c, hc⟩ hb eb, z, map_zero]))
    (by rw [val ⟨c, hc⟩ hb eb, val ⟨_, hf⟩ ha ea]; field_simp)] at u
  obtain ⟨⟨_, m, rfl⟩, i⟩ := u.exists_multiple_integral_of_isLocalization (.powers s.val)
  have mem := X.mul_mem (X.pow_mem s.mem m) ha rfl
  obtain ⟨q, hq, e⟩ := exists_cofactor hb mem <| dvd (a := ⟨_, _, mem⟩) (b := ⟨_, b, hb⟩) b0 <|
    (under_iff b0 (by simp [Submonoid.smul_def, Algebra.smul_def]; field_simp)).2 i
  refine ⟨m, q, by simpa using hq, mul_left_cancel₀ nb ?_⟩
  rw [← map_mul, e, map_mul, map_pow, ← ea, ← eb]; ring

theorem Germ.mem_chart_mul {n : ℕ} {t : X.A} (ht : t ∈ X.deg (n • s.deg)) (e : γ.eval s.val ^ n * c = γ.eval t) :
    f ∈ γ.chart (s * ⟨_, t, ht⟩) ↔ ∃ m : ℕ, c ^ m * f ∈ γ.chart s := by
  refine ⟨fun ⟨m, a, ha, z⟩ => ⟨m, m * (1 + n), a, by convert ha using 2; dsimp; module, ?_⟩, fun ⟨m, l, a, ha, z⟩ =>
    ⟨l + m, _, X.mul_mem (X.mul_mem (X.pow_mem s.mem (m + n * m)) (X.pow_mem ht l) rfl) ha (by dsimp; module), ?_⟩⟩
  all_goals simp only [Form.val_mul, map_mul, map_pow, ← z, ← e]; ring

theorem Germs.Ext.IsNormal.isEtale (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] [P.Projective] (H : IsTube T) {E : Ext T} (N : E.IsNormal) (z : Z) :
    (E.germ z).IsEtale := by
  have := N.finite
  have := E.isDomain H
  have := E.integral H
  obtain ⟨u, hu, c⟩ := (T z).pt.exists_chart
  obtain ⟨y, hy, b⟩ := Germ.exists_coordinates hu p c.mem_irr
  obtain ⟨r, rel⟩ := H.related c.mem_irr hu hy b
  let s := E.map.form u
  have h : s.val ∉ (E.germ z).pt.ideal := (E.ι_mem_pt u).not.2 hu
  have c : s.IsChart := ⟨Ideal.mem_map_of_mem _ c.mem_irr, fun g =>
    let ⟨n, a, ha, m, d⟩ := c.unit g; ⟨n, _, E.ι_mem ha, m, (map_dvd E.ι d).trans (map_pow ..).dvd⟩⟩
  have : Algebra.FiniteType k E.X.A := Projective.finiteType
  have := s.finiteType_chart.equiv (Germ.chartEquiv h (E.injective H z))
  obtain ⟨r, ⟨n, t, ht, e⟩, unit, basis⟩ := exists_pBasis (C := (E.germ z).chart s) (n := r)
    (fun i => let ⟨n, a, ha, e⟩ := hy i; ⟨n, _, E.ι_mem ha, show E.val (E.ι u.val) z ^ n * _ = E.val _ z by simpa using e⟩)
    (fun f hf => by
      obtain ⟨n, hf⟩ := (Filter.eventually_all.2 fun i => Germ.eventually_chart (hf i)).exists
      choose a ha e using hf
      obtain ⟨c, m, ne, zero⟩ := rel _ _ fun i => E.val_mem (ha i)
      refine ⟨c, m, ne, ((Germ.isUnit h).pow n).mul_right_eq_zero.1 (.trans ?_ zero)⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, e]; rfl)
    b (fun _ i _ => Germ.chart_normal h (E.injective H z) N.dvd i) (IsLocalRing.maximalIdeal _)
  obtain ⟨y, b⟩ := basis _ fun _ => Germ.mem_chart_mul ht e
  have h : (s * ⟨_, t, ht⟩).val ∉ (E.germ z).pt.ideal :=
    (E.germ z).pt.isPrime.mul_notMem h (((E.germ z).isUnit_iff ht).1 (e ▸ ((Germ.isUnit h).pow n).mul (not_not.1 unit)))
  exact Germ.isEtale_of_pBasis h p (c.mul _) (b.map (Germ.chartEquiv h (E.injective H z)).symm.toRingEquiv)

end ArthurParameters.Carrier
