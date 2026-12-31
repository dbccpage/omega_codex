import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.AsaiIntegrandPeriods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPeriod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

theorem iff_v {k : Type} [Field k] [NumberField k] {n : ℕ} (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (v : Pl k)
    (y : GL (Fin n) (v.adicCompletion k)) :
    y ∈ KO v n ↔ ∀ a b, Valued.v (y.val a b) ≤ 1 ∧ Valued.v (y.inv a b) ≤ 1 := by
  have h : ∀ x : v.adicCompletion k, ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := fun x => (hb.nrm v x).1
  rw [hc.ko]
  simp only [h]

theorem ncard_T {α : Type} {n i : ℕ} (U : Finset (Fin n) → Finset α) :
    {x : Finset (Fin n) × α | x.1.card = i ∧ x.2 ∈ U x.1}.ncard =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = i), (U I).card := by
  have e : {x : Finset (Fin n) × α | x.1.card = i ∧ x.2 ∈ U x.1} =
      ↑((Finset.univ.filter (fun I : Finset (Fin n) => I.card = i)).biUnion
        fun I => (U I).map ⟨fun u => (I, u), fun a b h => (Prod.mk.inj h).2⟩) := by
    ext ⟨I, u⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_iUnion,
      Finset.coe_map, Set.mem_image, Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨I, h1, u, h2, rfl⟩
    · rintro ⟨J, hJ, x, hx, he⟩
      have he' : (J, x) = (I, u) := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact ⟨hJ, hx⟩
  rw [e, Set.ncard_coe_finset, Finset.card_biUnion]
  · simp
  · intro I _ J _ hIJ
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_map] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨b, _, hb⟩ := hx'
    exact hIJ (Prod.mk.inj hb).1.symm

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] {n : ℕ}

theorem map_mem_integralGL_iff (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k' n) {v : Pl k} {w : Pl k'}
    (L : v.adicCompletion k →+* w.adicCompletion k') (hL : ∀ x, Valued.v (L x) = Valued.v x)
    (y : GL (Fin n) (v.adicCompletion k)) : GeneralLinearGroup.map L y ∈ KO w n ↔ y ∈ KO v n := by
  rw [iff_v hb' hc', iff_v hb hc]
  have e1 : ∀ a b, (GeneralLinearGroup.map L y).val a b = L (y.val a b) := fun a b => rfl
  have e2 : ∀ a b, (GeneralLinearGroup.map L y).inv a b = L (y.inv a b) := fun a b => rfl
  simp only [e1, e2, hL]

theorem hecke_loc (hcos : St_cos) (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (hc : AdelicGLComponentProperties k n) (hc' : AdelicGLComponentProperties k' n)
    {v : Pl k} {w : Pl k'} (L : v.adicCompletion k →+* w.adicCompletion k') (hL : ∀ x, Valued.v (L x) = Valued.v x)
    (hq : q w = q v) {i : ℕ} (hi : i ≤ n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ)
    (f : GL (Fin n) (w.adicCompletion k') → ℂ) (hf : ∀ x ∈ KO w n, ∀ h, f (h * x) = f h) :
    Unif w (Units.map L.toMonoidHom ϖ) ∧
    ∑ᶠ y ∈ MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n),
        f (GeneralLinearGroup.map L y.out) =
      ∑ᶠ h ∈ MulAction.orbit (KO w n)
        ((blockScalarDiagonal i (Units.map L.toMonoidHom ϖ) : GL (Fin n) (w.adicCompletion k')) : _ ⧸ KO w n), f h.out := by
  set ϖ' := Units.map L.toMonoidHom ϖ with hϖ'def
  have hϖ' : Unif w ϖ' := by
    unfold Unif at hϖ ⊢
    show Valued.v (L ϖ.val) = _
    rw [hL, hϖ]
  refine ⟨hϖ', ?_⟩
  set Lg : GL (Fin n) (v.adicCompletion k) →* GL (Fin n) (w.adicCompletion k') := GeneralLinearGroup.map L with hLg
  have hko : ∀ y, Lg y ∈ KO w n ↔ y ∈ KO v n := map_mem_integralGL_iff hb hb' hc hc' L hL
  let Φ : GL (Fin n) (v.adicCompletion k) ⧸ KO v n → GL (Fin n) (w.adicCompletion k') ⧸ KO w n :=
    fun c => QuotientGroup.mk (Lg c.out)
  have hΦmk : ∀ y, Φ (QuotientGroup.mk y) = QuotientGroup.mk (Lg y) := by
    intro y
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO v n) y
    show QuotientGroup.mk (Lg (QuotientGroup.mk y : _ ⧸ KO v n).out) = _
    rw [hκ, map_mul]
    apply QuotientGroup.eq.2
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← map_inv]
    exact (hko _).2 (inv_mem κ.2)
  have hinj : Function.Injective Φ := by
    intro c1 c2 h
    have := QuotientGroup.eq.1 h
    rw [← map_inv, ← map_mul, hko] at this
    rw [← QuotientGroup.out_eq' c1, ← QuotientGroup.out_eq' c2]
    exact QuotientGroup.eq.2 this
  set Ov := MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n) with hOv
  set Ow := MulAction.orbit (KO w n) ((blockScalarDiagonal i ϖ' : GL (Fin n) (w.adicCompletion k')) : _ ⧸ KO w n) with hOw
  have hmaps : Φ '' Ov ⊆ Ow := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨κ, rfl⟩ := hc
    have e : κ • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n) = QuotientGroup.mk (κ.1 * (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k))) := rfl
    change Φ (κ • (QuotientGroup.mk (blockScalarDiagonal i ϖ) : _ ⧸ KO v n)) ∈ Ow
    rw [e, hΦmk]
    refine ⟨⟨Lg κ, (hko _).2 κ.2⟩, ?_⟩
    show QuotientGroup.mk (Lg κ.1 * (blockScalarDiagonal i ϖ' : GL (Fin n) (w.adicCompletion k'))) =
      QuotientGroup.mk (Lg (κ.1 * (blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k))))
    rw [map_mul, hLg, map_blockScalar₂]
  obtain ⟨U, hU1, hU2⟩ := hcos k v n i ϖ hϖ hi
  obtain ⟨U', hU1', hU2'⟩ := hcos k' w n i ϖ' hϖ' hi
  have hTf : ∀ {α : Type} (U : Finset (Fin n) → Finset α), {x : Finset (Fin n) × α | x.1.card = i ∧ x.2 ∈ U x.1}.Finite := by
    intro α U
    apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin n))).prod
      (Set.finite_iUnion (fun I : Finset (Fin n) => (U I).finite_toSet)))
    rintro ⟨I, u⟩ ⟨_, hu⟩
    exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hu⟩⟩
  have hfw : Ow.Finite := by rw [hOw, ← hU2'.image_eq]; exact (hTf U').image _
  have hcard : Ov.ncard = Ow.ncard := by
    rw [hOv, hOw, ← hU2.image_eq, ← hU2'.image_eq, hU2.injOn.ncard_image, hU2'.injOn.ncard_image,
      ncard_T, ncard_T]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h1 := (hU1 I).1
    have h2 := (hU1' I).1
    rw [hq] at h2
    exact_mod_cast h1.trans h2.symm
  have himg : Φ '' Ov = Ow := by
    refine Set.eq_of_subset_of_ncard_le hmaps ?_ hfw
    rw [Set.ncard_image_of_injective _ hinj, hcard]
  rw [← himg, finsum_mem_image hinj.injOn]
  refine finsum_mem_congr rfl fun c _ => ?_
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (KO w n) (Lg c.out)
  show f (Lg c.out) = f (QuotientGroup.mk (Lg c.out) : _ ⧸ KO w n).out
  rw [hκ, hf _ κ.2]
end

end GeneralLinearForms.Proofs₂.AsaiPeriod
